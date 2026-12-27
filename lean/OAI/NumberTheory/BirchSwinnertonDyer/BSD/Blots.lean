module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Frost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Glaze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpinControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.SailBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr

/-! # Denominator and width estimates on layouts

* Long enough old root pin kills a given marked later slot.
* Any denominator clears on an arbitrarily long marker down to a shorter one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX.Pose.Lays

open Filter
open P2 P3 SharedCat QSlot

variable {C : Context} {W : WX C}
variable {p q : W.Pose} {X Y : W.α → Ribbon}
variable (hx : p.Lays X) (hy : q.Lays Y)
variable (v : W.Plc)

section
variable (le : ∀ i, (X i).star ≤ (Y i).star)
include le

include hy in
lemma eventually_buys (u : W.Depth) :
    ∀ᶠ t : W.Depth in atTop,
      ∀ i, (X i).star.Buys (Y i).star (v i) (-t i) (-u i) := by
  let s : W.Depth := ⟨_, (hy.geo.connector le).shift_eval_back v.ctrl (-u).expLin⟩
  filter_upwards [eventually_ge_atTop (-s)] with t ht i
  apply P3.Stars.Aster.Buys.shift
  exact le_trans ((Wide.Toll.mono _) (neg_le.mp (ht i))) (Wide.Toll.back_le ..)

lemma eventually_restrict [Nonempty W.α] (u : W.Depth) :
    ∀ᶠ t : W.Depth in atTop, W.station.Restr (hx.frost v t) (hy.frost v u) := by
  filter_upwards [hy.eventually_buys v le u] with t pay
  exact Station.restr_cons.mpr
    ⟨hy.kills_old_pin hx le pay, ((show W.station.Restr hx.box.ps hy.box.ps
      from fun s => hx.spokes_restr_probe hy le s).trans
        (W.station.restr (List.subset_cons_of_subset _ (fun _ h => h))))⟩

end

open _root_.CategoryTheory CategoryTheory
open scoped Cut

lemma reg_sys {s P} (h : W.Pins s P) : Reg hx.sys P :=
  hx.reg hx.valid_word h

/-- Away regularity on a root-marked slot. -/
lemma reg_marker (c : W.Cap) (hc : v.get c = 0) (L : W.Depth) :
    Reg (hx.sysR v L) (W.poleCut p.root c) := by
  intro d
  have : IsIso (inc (hx.sysR v L) (W.poleCut p.root c) d) :=
    (hx.records.valid.blankR v 0 L).iso_away (List.mem_cons_self) (c ⊔ 0)
      (by simp [hc]) _ (by simp)
  infer_instance

lemma root_clear {P} (h : W.Pins p.seats P) :
    ∃ c : W.Cap, 0 ≤ c ∧ Sat.Credit hx.sys (W.pole p.root c - P) := by
  induction h with
  | zero => exact ⟨0,le_rfl,.nonneg _ (by simp)⟩
  | @poleCut k hk a =>
    rcases hk with e|l
    · subst k
      exact ⟨a ⊔ 0,le_sup_right,.nonneg _ (by simp)⟩
    let c : W.Cap := ⟨_, (hx.spoke l).shift_pay (a ⊔ 0).controlled⟩
    have e : 0 ≤ (a ⊔ 0) := le_sup_right
    refine ⟨c,fun i w => Spoke.shiftFee_nonneg _ _ (e i w),?_⟩
    rw [W.coe_poleCut]
    exact (hx.leaf_bank (W.edgeRules hx.valid_word) l
      (a := a ⊔ 0) (b := c) (fun _ _ => Spoke.buys_shiftFee ..)).credit_spokes hx.valid_word
  | add _ _ hp hq =>
    obtain ⟨a,ea,c⟩ := hp
    obtain ⟨b,eb,d⟩ := hq
    refine ⟨a+b, add_nonneg ea eb, ?_⟩
    have k := c.add d
    rw [← add_sub_add_comm, ← map_add] at k
    exact k

lemma marker_draining {P} (h : W.Pins p.seats P) :
    ∃ s : W.Depth, 0 ≤ s ∧ ∀ {L F d} {f : Sat F (hx.sysR v L) d},
      f.Dries P → f.Dries (W.pin p.root v s) := by
  obtain ⟨c,hc,credit⟩ := hx.root_clear h
  let s := v.get c
  let b := c - v.single s
  have hb : 0 ≤ b := by
    refine sub_nonneg.mpr fun i w => ?_
    rw [Places.single_apply]
    by_cases e : w = v i
    · subst w
      rw [Finsupp.single_eq_same]
      exact le_rfl
    · rw [Finsupp.single_eq_of_ne e]
      exact hc i w
  have hs : 0 ≤ s := fun i => hc i _
  refine ⟨s,hs,?_⟩
  intro L F d f hd
  let q := W.pin p.root v s + W.poleCut p.root b
  have eq : q.val = W.pole p.root c := by
    change (W.pin ..).val + (W.poleCut ..).val = _
    rw [coe_pin, coe_poleCut, sup_eq_left.mpr hs, sup_eq_left.mpr hb, ← map_add]
    congr 1
    dsimp [b]; abel
  apply Sat.Dries.sub _ (hx.reg_marker v b (by simp [b,s]) L)
  refine hd.slides (Sat.Slides.qslot ?_ _)
  apply Sat.Credit.slides
  · change Sat.Credit hx.sys (q.val - P)
    rwa [eq]
  · rw [sub_add_cancel]
    exact q.2

/-- A long enough marker has the property that an arrow into it,
if zero after increasing target twist by P, projects to zero
on the shorter marker. -/
lemma blots {P} (h : W.Pins p.seats P) (t : W.Depth) :
    ∃ (L : W.Depth) (le : t ≤ L),
      ∀ {F d} {f : Sat F (hx.sysR v L) d}, f.Dries P →
        f.append (shrink hx.sys (W.pin_mono p.root v le)) = 0 := by
  obtain ⟨s,hs,k⟩ := hx.marker_draining v h
  refine ⟨(t ⊔ 0)+s, le_sup_left.trans (le_add_of_nonneg_right hs), ?_⟩
  intro F d f h
  refine (k h).shrink (hx.reg_sys (.pin p.root_seats ..)) ?_ _
  rw [pin_add _ _ _ le_sup_right hs, pin_max_zero]

end BSD.P4.WX.Pose.Lays

/-! ## Proof seals on marked slots

Always in the full-cap convention. A seal is a Sat map at exact gain
that presents a band map there.
-/

namespace BSD.P4

open P2 SharedCat QSlot _root_.CategoryTheory CategoryTheory

namespace Places

variable {I : Type} {u : I → ℝ} (v : Places u)

abbrev fromCap (a) := -v.get a

abbrev capDur (a l) := (l : Ctrl u ℝ) - v.fromCap a

lemma fromCap_eq (a) : v.get a = -v.fromCap a := (neg_neg _).symm

lemma capDur_mono (a) : Monotone (v.capDur a) :=
  fun _ _ le => sub_le_sub_right le _

lemma capDur_tendsto (a) :
    Filter.Tendsto (v.capDur a) Filter.atTop Filter.atTop := by
  unfold capDur
  simpa only [sub_eq_add_neg,id_eq] using
    (Filter.tendsto_atTop_add_const_right Filter.atTop (-(v.fromCap a)) Filter.tendsto_id)

end Places

namespace WX.Pose.Lays

variable {C : Context} {W : WX C}
variable {p q r : W.Pose} {X Y Z : W.α → Ribbon}
variable (hx : p.Lays X) (hy : q.Lays Y) (hz : r.Lays Z)
variable (v : W.Plc)
variable {a b c : W.Cap} {l t u : W.Depth}

lemma gain_trans (a b c) : hx.gain hy a b + hy.gain hz b c ≤ hx.gain hz a c :=
  le_of_eq (by unfold gain; abel)

lemma gain_refl (a) : hx.gain hx a a = 0 := sub_self _

lemma gain_self (h : a ≤ b) : 0 ≤ hx.gain hx a b :=
  sub_nonneg.mpr (hx.top_mono h)

abbrev Seal (a b l t) :=
  Sat (hx.sysR v (v.capDur a l)) (hy.sysR v (v.capDur b t)) (hx.gain hy a b)

/-- OnR for the indicated Sat. -/
def Seals (a b l t) (m : LocalMoves X Y v) (f : hx.Seal hy v a b l t) : Prop :=
  hx.OnR hy v l t (v.fromCap_eq a) (v.fromCap_eq b) m
    (f.Γ.app (hx.top a) (hy.top b) (hx.gain_exact hy a b))

/-- Transition seal. -/
abbrev sealTr (h : a ≤ b) (e : v.capDur b t ≤ v.capDur a l) :
    hx.Seal hx v a b l t :=
  (Sat.ofNat (shrink hx.sys (W.pin_mono _ _ e))).relax (hx.gain_self h)

variable {hx hy hz v}

abbrev Seal.comp (f : hx.Seal hy v a b l t) (g : hy.Seal hz v b c t u) :
    hx.Seal hz v a c l u :=
  (Sat.comp f g).relax (hx.gain_trans hy hz ..)

namespace Seals
open WireBox.Records

attribute [local irreducible] Γ Γmap

variable (hx hy v) in
lemma zero (a b l t) : hx.Seals hy v a b l t (fun _ => 0) 0 := by
  refine (OnR.zero ..).congr (fun _ => rfl) ?_
  rw [Sat.Γ_zero, Sat.zero_app]

variable {m n : LocalMoves X Y v} {f f' : hx.Seal hy v a b l t}

lemma add (h : hx.Seals hy v a b l t m f) (k : hx.Seals hy v a b l t n f') :
    hx.Seals hy v a b l t (fun i => m i + n i) (f + f') := by
  unfold Seals
  rw [Sat.Γ_add,Sat.add_app]
  exact OnR.add h k

lemma neg (h : hx.Seals hy v a b l t m f) :
    hx.Seals hy v a b l t (fun i => -m i) (-f) := by
  unfold Seals
  rw [Sat.Γ_neg,Sat.neg_app]
  exact OnR.neg h

lemma comp {o g} (h : hx.Seals hy v a b l t m f) (k : hy.Seals hz v b c t u o g) :
    hx.Seals hz v a c l u (fun i => m i ≫ o i) (f.comp g) := by
  unfold Seals Seal.comp
  rw [Sat.Γ_relax, Sat.Γ_comp, Sat.relax_app, Sat.comp_app _ _
    (hx.gain_exact hy ..) (hy.gain_exact hz ..)]
  exact OnR.comp h k

attribute [local instance_reducible] QSlot

private lemma hom_shrink {g w ps p₁ p₂ d e}
    (h : Box.SendsG (⟨⟨w,p₁::ps⟩,d⟩ : W.Box) g ⟨⟨w,p₂::ps⟩,e⟩) (le : p₂ ≤ p₁) :
    h.hom = (Γmap (shrink (QSlot (W.XG g w) ps) le)).app d ≫
      (Γ (QSlot (QSlot (W.XG g w) ps) [p₂])).map (homOfLE (show d ≤ e from h.d)) := by
  have r : Restr (W.XG g w) (p₁::ps) (p₂::ps) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact (killed _ List.mem_cons_self).mono le
    · exact killed _ (List.mem_cons_of_mem _ m)
  rw [← Sat.Touches.res_cons₂ le r]
  exact h.hom_eq_res r

lemma tr (ab : a ≤ b) (tl : t ≤ l) (e : v.capDur b t ≤ v.capDur a l) :
    hx.Seals hx v a b l t (fun _ => 𝟙 _) (hx.sealTr v ab e) := by
  unfold Seals sealTr
  rw [Sat.Γ_relax, Sat.Γ_ofNat, Sat.relax_app, Sat.ofNat_app]
  exact (hx.records.onR_tr _ _ _ (v.fromCap_eq _) (v.fromCap_eq _) ab tl).congr (fun _ => rfl)
    (hom_shrink
      (hx.wireBox.refines_mark v ab (v.fromCap_eq _) (v.fromCap_eq _) tl).sends
      (W.pin_mono _ _ e))

lemma congr (h : hx.Seals hy v a b l t m f) (hm : ∀ i, m i = n i) (he : f = f') :
    hx.Seals hy v a b l t n f' :=
  funext hm ▸ he ▸ h

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.comp_relax_ofNat
    {T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* D]
    {F G H : T ⥤ D} {d e} (f : Sat F G d) (g : G ⟶ H) (p : 0 ≤ e) (q : d+e ≤ d) :
    (f.comp ((Sat.ofNat g).relax p)).relax q = f.append g := by
  ext i j k
  have ei : e ≤ 0 := (add_le_iff_nonpos_right _).mp q
  rw [Sat.relax_app, Sat.comp_app _ _ k ((add_le_iff_nonpos_right _).mpr ei),
    Sat.relax_app, Sat.ofNat_app, Sat.append_app]
  simp

lemma shorten (h : hx.Seals hy v a b l t m f) (le : u ≤ t) :
    hx.Seals hy v a b l u m
      (f.append (shrink _ (W.pin_mono _ _ (v.capDur_mono b le)))) := by
  refine (h.comp (tr (b := b) le_rfl le (v.capDur_mono b le))).congr
    (fun _ => Category.comp_id _) ?_
  exact Sat.comp_relax_ofNat ..

lemma allows (h : hx.Seals hy v a b l t m f) (e : f = 0) (i) :
    (m i).Allows (v.fromCap a i) (t i) := by
  have z := OnR.app_eq_zero h (by rw [e, Sat.Γ_zero, Sat.zero_app]) i
  exact ((m i).app_eq_zero ..).mp z

end Seals
end WX.Pose.Lays
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
