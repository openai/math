module
public import OAI.NumberTheory.BSD.C07.Melt.Reactor
public import OAI.NumberTheory.BSD.C07.Melt.Rank.API
public import OAI.NumberTheory.BSD.C07.Melt.Power

import OAI.NumberTheory.BSD.C04.LocalEval.PlacePoint
import OAI.NumberTheory.BSD.C04.Slot.Point
import OAI.NumberTheory.BSD.C07.Melt.Lift
import OAI.NumberTheory.BSD.C04.Packet.Slot

/-!
# Permanent contribution of every trial; then temporarily test any axis

We work with a `Depot` of named trial recipes, paired by thawing.
The offset of the permanent tests can be set to zero.

For the temporary test, we allow any offset at all (in particular the
one for the calibration proof). The needed foreign wing now just takes
a single thaw.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Trial
open AC OrderDual

private theorem drop_iso {L M N : Type*}
    [Lattice L] [Lattice M] [Lattice N] [BoundedOrder L]
    (e : M ≃o N) (f : L → M) {s : Set L} (h : FlatSpec (fun x => e (f x)) s) :
    FlatSpec f s :=
  ⟨h.distrib,
    fun hx hy => e.injective ((h.map_inf hx hy).trans (map_inf e _ _).symm),
    fun hx hy => e.injective ((h.map_sup hx hy).trans (map_sup e _ _).symm)⟩

variable [RFClosed]

structure Depot (S : ArithSys) (E : Geo) (ι : Type) [Finite ι] where
  cold : (i : Index) → Recipe S E i.1.1
  fridge : Fridge S E ι (fun i => (cold i).fuel)

variable {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]

namespace Depot

variable (D : Depot S E ι)

structure Valid (K : ℝ) : Prop where
  fridge : D.fridge.Valid K
  light (i) : (D.cold i).Light
  paired {i j} (hne : i ≠ j) : (D.cold i).Paired (D.cold j)

abbrev T := D.fridge.root
abbrev X := D.T.X
abbrev Y := D.T.Y

abbrev nook (a) (i) := (D.fridge.ice i).nook (D.cold i) 0 a

abbrev wv (a B w) (i) := (D.nook a i).wing B w

def s (a) : Samples (D.X a) where
  hit B w i e := D.wv a B w i e

abbrev slot (a B w) := (D.X a).slotCut B w
abbrev patch (a B w) := garden B (D.slot a B w) (D.wv a B w) Set.univ
abbrev omitPatch (a B w i) := garden B (D.slot a B w) (D.wv a B w) ({i}ᶜ)

theorem sub (a B w) : ((D.s a).ctx B w).gens ⊆ D.patch a B w :=
  garden_gens (B := B) (slot := D.slot a B w) (Z := D.wv a B w)

theorem except_sub (a B w i) : (D.s a).exceptGens B w i ⊆ D.omitPatch a B w i := by
  rintro _ (h|⟨j,hn,e,he,k,rfl⟩)
  · exact .inl h
  · exact garden_mem (i := j) hn (Dial.legal_some.mpr he) k

namespace Valid

variable {D} {K : ℝ} (h : D.Valid K)
include h

theorem flame (i) : (D.fridge.ice i).Flame (D.cold i) K :=
  ⟨h.light i, h.fridge.ice i, h.fridge.one i⟩

theorem peer {i j} (hne : i ≠ j) : (D.fridge.left hne).Flame (D.cold j) K :=
  ⟨h.light j, h.fridge.left hne, h.fridge.pair hne⟩

theorem root : D.T.Valid .axial 1 K := h.fridge.root

section
variable {a b : ι → ℚ}
  (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
include ha hb

theorem mark (i s) : (D.s a).Respects (D.s b) (D.T.mark i s a b) :=
  fun B w {j} _ _ _ =>
    (h.flame j).valid.mark_wing _ 0 (h.flame j).therm ha hb i s B w _ _

theorem wall {q} (hq : PktMode.axial.Active q) :
    (D.s a).Respects (D.s b) (D.T.wall q a b) :=
  fun B w {j} _ _ _ =>
    (h.flame j).valid.wall_wing _ 0 (h.flame j).therm ha hb hq B w _ _

end

variable {a : ι → ℚ} (ha : ∀ j, 0 < a j)
include ha

theorem power (i) : (D.nook a i).Power .full (h.flame i).norm K :=
  (h.flame i).power ha _

theorem wv_as_peer {i j} (hne : i ≠ j) (B w) :
    D.wv a B w j =
      (D.nook a i).peer (D.cold j) (D.fridge.left hne) 0 B w :=
  (h.fridge.peer_eq D.cold hne ha 0 0 B w).symm

variable [LocalPanel.TensorAPI]

theorem pkt_axis (B w i g r) :
    Insulates ((D.s a).ctx B w).gens (D.T.pktCut a B w i g r) := by
  refine insulates_pkt (P := h.root.panel ha B w i) ?_ g r
  rintro _ (⟨b,hb,rfl⟩|⟨j,e,_,k,rfl⟩)
  · exact (h.root.axes ha).stable_slotCut B w i b
  · exact (h.flame j).valid.stable_wing _ 0 (h.flame j).therm ha h.root B w i e k

theorem pkt (B w) (c : Cell (D.Y a B w).Cut)
    (hc : (D.s a).TailCell B w c) (v g r) :
    c.Preserves (ofDual (D.T.pkt.Y (.diag a) B w v g r)) := by
  by_cases haxis : PktMode.axial.Column v
  · obtain ⟨i,rfl⟩ := haxis
    induction i using SignedAxis.inductionOn
    · rw [SignedAxis.col_pos]
      exact (h.pkt_axis ha B w _ _ _).primal hc.1.1 hc.2.1
    · rw [SignedAxis.col_neg, SignedAxis.col_pos, ← neg_neg g, h.root.pkt.neg]
      exact (h.pkt_axis ha B w _ _ _).primal hc.1.1 hc.2.1
  · rw [h.root.pkt.off haxis]
    exact c.preserves_top

variable [RootRatioAPI] [BoardAPI] [SlotAPI]

theorem remember (B w i) :
    D.omitPatch a B w i ⊆ (D.nook a i).memory B w := by
  rintro _ (⟨_,hb,rfl⟩|⟨j,hn,e,he,k,rfl⟩)
  · exact (h.power ha i).slot hb w
  · have ne : i ≠ j := Ne.symm hn
    rw [h.wv_as_peer ha ne]
    exact (h.power ha i).peer_memory (h.peer ne) he 0 w k

theorem patch_flat {P : S.A.Point}
    (hp : P.Good (S.goodEnv E).place) (B w) :
    FlatSpec (P.dspec _) (D.patch a B w) :=
  (garden_flat (Z := D.wv a B w) (Z' := fun i => (D.nook a i).wingAt B w P)
    (slot' := fun b => P.dspec _ (D.slot a B w b))
    (dspec_scales P _) (fun _ _ => rfl) (slot_base (D.T.pre a) hp B w)
    (fun i => (h.power ha i).ready hp (h.remember ha B w i))).1

theorem patch_dist (B w) :
    FlatSpec id (D.patch a B w) :=
  (h.patch_flat ha (S.A.genPoint_good _) B w).id

theorem joint {i j : Index} (hne : i ≠ j)
    {B e e'} (he : i.1.1.Good B e) (he' : j.1.1.Good B e') {b} (hb : b ≤ B) (w) :
    PairEq i.1.1 e j.1.1 e' (total (D.Y a B w).DCut / B.m) b
      (fun k l => len (D.slot a B w b ⊓ (D.wv a B w i e k ⊓ D.wv a B w j e' l))) := by
  rw [h.wv_as_peer ha hne]
  exact (h.power ha i).pair (h.peer hne) (h.paired hne) he he' hb 0 w

theorem ctx (B w) :
    ((D.s a).ctx B w).OK where
  batch_inj := Function.injective_id
  dial_batch _ := rfl
  slot := (D.T.pre a).boxLaw B w
  dist := (h.patch_dist ha B w).subset (D.sub ..)
  J₁ {i} _ he _ hb := ((h.power ha i).roll w).single he hb
  pair hne he he' _ hb := h.joint ha hne he he' hb w

theorem place_flat [BarePlace.EvalGap] (p : goodPrimes E) {t} (ht : 0 < t) (B w) :
    FlatSpec (((S.goodEnv E).place p).dspec t _) ((D.s a).ctx B w).gens := by
  apply drop_iso (((S.goodEnv E).place p).dcutK t _)
  exact (h.patch_flat ha (Place.point_good _ p t ht) B w).subset (D.sub a B w)

private theorem trip [Horiz.PktPanelAPI] {L} (suit : ∀ i, (D.nook a i).Suit L)
    (p : goodPrimes E) {t} (ht : 0 < t)
    {B C W : Box} {j} (hbc : CrossAt p j t B C) (hcw : CrossAt p (-j) t C W)
    (w) (c : Cell (D.Y a C w).Cut) (hc : (D.s a).TailCell C w c) :
    let v := (S.goodEnv E).place p
    ∀ f, v.Sync t _ _ c.proj f → (D.s a).Trip v t B C W w f := by
  intro v f hf
  have guard (x) (hx : x ∈ D.patch a C w) : Guard v t _ f x :=
    (((h.patch_dist ha C w).insulates hx).subset (D.sub ..)).guard hc.1.1 hc.2.1 hf
  have tramp (i) : (D.nook a i).Trip v t B C W w f := by
    have shield (x) (hx : Insulates ((D.nook a i).memory C w) x) : Guard v t _ f x :=
      (hx.subset ((D.except_sub ..).trans (h.remember ha C w i))).guard (hc.1.2 i) (hc.2.2 i) hf
    have both := (h.power ha i).insulates C w
    exact (suit i).trip p ht hbc hcw w f
      (fun b hb => guard _ (garden_slot b hb))
      (fun k => guard _ (garden_mem (Set.mem_univ i) (Dial.legal_none _ C) k))
      (fun g r => shield _ (both.1 g r))
      (fun g r => shield _ (both.2 g r))
  let k : Index := index ⟨1,1,1,one_pos,one_pos⟩ ⟨1,Rat.cast_one⟩ 0
  exact ⟨(tramp k).band, fun i e e' hs hB hW _ => (tramp i).hit e e' hs hB hW⟩

theorem ok [BarePlace.EvalGap] [Horiz.PktPanelAPI] [Airlock] :
    (D.s a).OK (S.goodEnv E) := by
  obtain ⟨L,hL,f⟩ := Airlock.get S E K h.root.pkt.nonneg
  have suit (i) : (D.nook a i).Suit L :=
    f ((h.power ha i).armor (h.root.pkt.degree _))
  exact ⟨h.ctx ha,
    fun hb w i e _ _ => (h.power ha i).toBasic.wing_res hb w e,
    fun B p _ _ hw i e _ => (h.power ha i).toBasic.wing_srad B p hw e,
    h.place_flat ha,
    ⟨L,hL,fun B i => (suit i).billed B⟩,
    h.trip ha suit⟩

omit ha
variable {d : Dial} {R : Recipe S E d}

theorem augment {X : RDiag S.A (goodPrimes E)} {n : Nook D.T R X}
    (hn : n.Power .axial 1 K) (hp : ∀ i, R.Paired (D.cold i)) (B w) :
    (((D.s n.a).ctx B w).augment (n.push B w) d (fun e => n.wing B w e)).OK := by
  have hc := h.ctx hn.pos B w
  have emb := n.push_embed B w
  have slot {b} (hb : b ≤ B) :
      n.push B w (((D.s n.a).ctx B w).slot b) = X.slotCut B w b :=
    n.push_slot B w hb
  refine hc.augment (scales_of_embed emb) emb.inf ?_ ?_ ?_
  · rw [Ctx.gens_augment]
    let s := n.push B w '' ((D.s n.a).ctx B w).gens
    have hs : s ⊆ n.memory B w := by
      rintro _ ⟨_,(⟨b,hb,rfl⟩ | ⟨i,e,he,k,rfl⟩),rfl⟩
      · rw [slot hb]
        exact hn.slot hb w
      · exact hn.peer_memory (h.flame i) (Dial.legal_some.mpr he) 0 w k
    have slots : ∀ b ≤ B, Gen s (X.slotCut B w b) := fun _ hb =>
      .base ⟨_, Ctx.slot_gen _ hb, slot hb⟩
    have hr := hn.ready (S.A.genPoint_good _) hs
    have flat := (hr.adjoin (dspec_scales S.A.genPoint _) (fun _ _ => rfl)
      (Set.Subset.refl _) slots (hc.dist.image_embed emb)).1.id
    apply flat.subset
    rintro _ (hx | ⟨e,he,k,rfl⟩)
    · exact .inl hx
    · exact .inr (mem_levels (Dial.legal_some.mpr he) k)
  · intro e he b hb q
    rw [slot hb]
    exact (hn.roll w).single he hb q
  · intro j e e' he he' b hb
    rw [slot hb]
    exact hn.pair (h.flame j) (hp j) he he' hb 0 w

include ha in
theorem temp (hl : R.Light) (hp : ∀ i, R.Paired (D.cold i))
    (i) (hi : a i = d.aq) (τ B w) :
    (((D.s a).ctx B w).augment (fun x => x ⊗ᵈ ⊤) d
      (fun e => R.hit D.T i τ a B w e)).OK := by
  let n := Nook.bare D.T R i τ a
  have push : n.push B w = fun x => x ⊗ᵈ ⊤ := funext fun _ => Point.tug_refl ..
  have wing : n.wing B w = R.hit D.T i τ a B w :=
    funext fun _ => funext fun _ => Point.tug_refl ..
  have hn : n.Power .axial 1 K :=
    ⟨Nook.bare_basic h.root hl.valid ha hi τ, hl.ranked⟩
  have := h.augment hn hp B w
  rw [push, wing] at this
  exact this


theorem trialInput [BarePlace.EvalGap] [Horiz.PktPanelAPI] [Airlock]
    (r : (d : Dial) → Recipe S E d)
    (hl : ∀ d, (r d).Light) (hp : ∀ d i, (r d).Paired (D.cold i)) :
    Nonempty (TrialInput D.T r) :=
  ⟨{
    s := D.s
    ok ha := h.ok ha
    mark := h.mark
    wall := h.wall
    pkt ha B w c hc := h.pkt ha B w c hc
    temp i τ _ ha d hi := h.temp ha (hl d) (hp d) i hi τ
  }⟩

end Valid
end Depot

theorem reactor [RankAPI] [BoardAPI] [RootRatioAPI] [SlotAPI]
    [LocalPanel.TensorAPI] [Horiz.PktPanelAPI] [BarePlace.EvalGap] [Airlock] :
    Reactor where
  good_fuel hp i :=
    have hr := RankAPI.valid hp (some i) i.1.1
    ⟨hr.neutral_fuel, hr.rank_fuel_pos⟩
  thaw {S E P} hp {ι} _ {F K} h := by
    let D : Depot S E ι :=
      ⟨(fun i => recipe S E P (some i) i.1.1), F⟩
    have hl (i d) : (recipe S E P i d).Light :=
      ⟨RankAPI.valid hp i d, RankAPI.ranked hp i d⟩
    have hd : D.Valid K :=
      ⟨h, (fun i => hl _ _), (fun hne =>
        RankAPI.paired hp (fun e => hne (Option.some.inj e)) _ _)⟩
    exact hd.trialInput _ (hl none)
      (fun _ i => RankAPI.paired hp (show none ≠ some i from by simp) _ _)

end OAI.NumberTheory.BSD.C07.Trial
