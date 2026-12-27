module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Interp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.RestrictionAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Slack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep.Tests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal
namespace BSD.P4
open P2 Log SharedCat


/-!
# Repleteness

The simple slot contains a unit via restriction when its charge exceeds
base width. So does the kernel of doubling: we move the unit to
width w using an auxiliary pin, where w is just below twice the
charge. Apply interpolation there (injectivity at the doubled band
and surjectivity onto the band even after subtracting a second pin).
Thus we can correct the image in the doubled slot to land in the kernel,
while still detecting the unit on that second pin.
-/

namespace WX

open LegTwist Real QSlot

variable {C : Context} (W : WX C)


namespace Repletion

open scoped Cut
variable (b : W.b.Bounded) (i : W.I)


abbrev Plenty (W : WX C) :=
  ∀ k, Set.Infinite {x : ℝ | x ∈ C.model.axes ∧ C.model.pool x ⊆ W.support k}

private abbrev arrow (p : Cut W.T) (d : W.T) :=
  (Γmap (QSlot.π W.sheet [p])).app d

variable (hs : Plenty W)
include hs in
private lemma pred (s : Bead.Spec) (m : ℕ) (P : Pole) (hP : 0 < C.R.b + P.width)
    (d : W.T) (hd : d = W.nominal i P) :
    let f := arrow W (W.beadCut b.light i s m) d
    (C.R.b + P.width < m * s.leg.charge → Mono f) ∧
    (m * s.leg.charge < C.R.b + P.width → IsSplitEpi f) := by
  have inter := W.interpolation b hs i (W.beadFibre b.light s m) _ _ s.lt.le m
    (fun _ => rfl) P hP d hd
  intro f
  rw [show s.leg.charge = _ from Leg.charge_band s.lo s.hi]
  refine ⟨fun h => ?_,inter.2⟩
  have : IsSplitMono f := inter.1 h
  infer_instance

variable (s : Bead.Spec) (hc : C.R.b < s.leg.charge)

private abbrev F (s : Bead.Spec) :=
  arrow W (W.beadCut b.light i s) (base W.ref)

include hs hc in
private lemma mono_F : Mono (F W b i s) :=
  (pred W b i hs s 1 0 (by simpa using C.R.b_pos) _ (by simp [nominal])).1 (by simpa)


private lemma moveMono {D : Type*} [Category* D] {X Y X₁ Y₁ : D}
    {f : X ⟶ Y} {g : X₁ ⟶ Y₁} {u : X ≅ X₁} {v : Y ≅ Y₁}
    (h : f ≫ v.hom = u.hom ≫ g) (m : Mono g) : Mono f := by
  have : Mono (f ≫ v.hom) := by rw [h]; infer_instance
  exact mono_of_mono _ v.hom

include hs hc in
private lemma hub :
    IsSplitMono ((W.beadStep b.light i).pull.map (Bead.restrictionVP C s 1)) := by
  let t := W.beadStep b.light i
  have hy := W.beadTray_blankG b.light i s 1 1 (W.loose_bounded (.clear _) b)
  have hx := Bead.hub_blank C s 1 1
  have k := t.slotTxnG_π hx hy (W.match_beadTray b.light i s 1 1) (base (Bead.hub C).ref)
  have : Mono ((Obj.change t.pull).map (Bead.restrictionDesk C s 1)) := by
    have m : Mono ((Γmap (W.beadTray b.light i s 1).π).app (t.tm (base (Bead.hub C).ref))) := by
      rw [Step.tm_base]; exact mono_F W b i hs s hc
    exact moveMono k m
  rw [Bead.restriction_access]
  exact ((RepBy.rel_send _ _ (Bead.restrictionDesk C s 1)).change t.pull).mono.mp this


private abbrev pin (p : Cut Pole) : Cut W.P :=
  ⟨Ctrl.const _ p.val, fun _ => p.prop⟩

private abbrev pointCut (p : Cut Pole) : Cut W.T := pinCut i (pin W p)

private lemma unit_pin (p : Cut Pole) (hp : p.val.ArchOnly) :
    UnitCut (QSlot W.sheet [W.beadCut b.light i s]) (pointCut W i p) :=
  (W.unpinned_arch (.clear _) (W.beadFibre b.light s) (pin W p)
    (fun _ => hp) (Leg.priced_bounded b _ _)).pin
    (W.loose_bounded _ b) W.seed_valid i

private lemma unit_cross (p q : Cut Pole) (hp : ∀ x, p.val x = 0 ∨ q.val x = 0) :
    UnitCut (QSlot W.sheet [pointCut W i q]) (pointCut W i p) :=
  ((W.isPMatG _ W.seed_valid).toIsSheaf.slot_increase_iff
    (regular_singleton.mpr (W.reg_pin _ W.seed_valid i (pin W q)))).mpr
    ((W.frameG _ W.seed_valid).sliced.cr i (p := pin W p) (q := pin W q) (fun _ => hp))

include b in
private lemma point_inj (p : Cut Pole) (hp : C.R.b < p.val.width) :
    Mono (arrow W (pointCut W i p) (base W.ref)) := by
  apply ((W.reg_pin (.clear _) W.seed_valid i (pin W p)).exact_sections _).mono_iff.mpr
  have e : base W.ref - (pointCut W i p).val = W.nominal i (-p.val) := by
    rw [sub_eq_add_neg,nominal,map_neg,map_neg]; rfl
  have k := (W.loose_bounded _ b).lower_scalar (ps := []) (vs := []) ⟨0,.nil⟩ _
    Away.nil (by simp) (W.nominal_width i (-p.val)) (by simp) (by simpa)

  rw [← e] at k
  exact (Γ_zero_iff.mpr k).eq_of_src _ _

include hs hc
private lemma layer_mono :
    ∃ a : (Γ W.sheet).obj (base W.ref) ⟶
      (Γ (QSlot W.sheet [W.beadCut b.light i s])).obj (base W.ref - (W.beadCut b.light i s).val),
      Mono a := by
  let P := W.beadCut b.light i s
  have htwo : P + P = W.beadCut b.light i s 2 := by
    apply Subtype.ext
    change (W.beadCut b.light i s).val + (W.beadCut b.light i s).val = _
    rw [coe_beadCut_one, coe_beadCut, two_smul, map_add, map_add]
  have hb := C.R.b_pos
  -- Detect reference sections at a point of mass just greater than b.
  -- Shift them by a disjoint point of mass just less than 2c−b.
  let ε := (s.leg.charge - C.R.b) / 3
  obtain ⟨p,r,⟨wp,hp⟩,⟨wr,hr⟩,hpr⟩ :=
    Sep.arch_pins (d := 2 * s.leg.charge - C.R.b - ε) (e := C.R.b + ε)
      (by unfold ε; linarith) (by unfold ε; linarith)
  let d := W.nominal i p.val
  have hbase : d - (pointCut W i p).val = base W.ref := add_sub_cancel_right ..
  rw [← hbase]
  apply Sep.kernel_embed
    ((W.loose_bounded _ b).reg_leg W.seed_valid i (W.beadFibre b.light s))
    (unit_pin W b i s r hr)
    (unit_pin W b i s p hp)
    (unit_cross W i p r hpr)

  · have w : s.leg.charge < C.R.b + (p.val - r.val).width := by
      rw [Pole.width_sub,wp,wr]; unfold ε; linarith
    exact (pred W b i hs s 1 (p.val - r.val) ((hb.trans hc).trans w) _
      (by rw [nominal, map_sub, map_sub, ← add_sub_assoc]; rfl)).2 (by simpa using w)
  · rw [hbase]
    exact point_inj W b i r (by rw [wr]; unfold ε; linarith)
  · change Mono (arrow W (P + P) d)
    rw [htwo]
    exact (pred W b i hs s 2 p.val (by rw [wp]; unfold ε; linarith) d rfl).1
      (by rw [wp]; unfold ε; norm_num; linarith)

lemma layer :
    ∃ f : vunit W.vp ⟶ W.beadVP b.light i s 1 (.clear _) 1 (-s.leg), IsSplitMono f := by
  obtain ⟨a,ha⟩ := layer_mono W b i hs s hc
  exact ⟨(W.unitRep (.clear _)).send
    (W.beadLayerRep b.light i s 1 (W.loose_bounded _ b)) a, inferInstance⟩

end Repletion
end WX

namespace Pool.Repletion
open WX.Repletion

variable (C : Context)

private abbrev headRoom : WX C where
  α := Pool C
  I := Unit
  b := Budget.basic 0
  B P := {
    k := ⟨fun _ => P.head, fun _ _ _ => Subsingleton.elim ..⟩
    s := P.supp
    mem _ := P.active_subset_supp P.head_mem_active }
  allows P := ⟨fun _ => P.head.prop, fun _ => P.head_subset⟩

private lemma plenty : Plenty (headRoom C) := by
  intro k
  let P : Pool C := k
  refine Set.infinite_range_of_injective
    (Subtype.val_injective.comp P.axis.injective) |>.mono ?_
  rintro _ ⟨n,rfl⟩
  exact ⟨(P.axis n).prop,P.pool_subset n⟩

private lemma b : (headRoom C).b.Bounded := Budget.bounded_basic_const _

variable (s : Bead.Spec) (hc : C.R.b < s.leg.charge)
include hc

private lemma retraction :
    ∃ r : ∀ P : Pool C, (s.on C P.head).S ⟶ Raw.unit _,
      C.R.plot.Shows (.basic 0) (fun P => C.R.palette.live P.supp) r ∧
      ∀ P, (s.on C P.head).restriction ≫ r P = 𝟙 _ := by
  obtain ⟨⟨⟨g,hg⟩⟩⟩ := hub (headRoom C) (b C) () (plenty C) s hc
  refine ⟨g.raw, g.shows ?_ ?_, fun P => congrArg (fun f => f.raw P) hg⟩
  · exact (headRoom C).beadVP_concrete ..
  · exact VP.unit_isConcrete


theorem replete : Replete C s := by
  obtain ⟨r,hr,e⟩ := retraction C s hc
  exact ⟨_,r,(s.shows_restriction C).pull Pool.head .rfl
    (fun P => C.R.palette.live.mono P.head_subset),hr,e⟩

theorem retract_head (P : Pool C) :
    ∃ r, (s.on C P.head).restriction ≫ r = 𝟙 _ ∧ r.over (C.R.palette.live P.supp) := by
  obtain ⟨r,hr,e⟩ := retraction C s hc
  exact ⟨_, e P, hr.over P⟩

theorem repleteH (P : Pool C) :
    ∃ (i : Raw.unit _ ⟶ (s.on C P.head).H) (r : (s.on C P.head).H ⟶ Raw.unit _),
      r.over (C.R.palette.live P.supp) ∧ i ≫ r = 𝟙 _ := by
  obtain ⟨a,⟨⟨⟨r,e⟩⟩⟩⟩ := layer (headRoom C) (b C) () (plenty C) s hc
  exact ⟨a.raw P, r.raw P, r.over P, congrArg (fun f => f.raw P) e⟩

end Pool.Repletion
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
