module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.HighTest


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C]

variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]

variable {lo hi : I → W} {R R' : ChDiagram (Twist I P S) C}
variable {ps qs : List (Cut (Twist I P S))} {G : Rules (Twist I P S)}
variable {p q g : Cut (Twist I P S)}


variable {D : Twist I P S} {U V : Set I}

namespace Twist

/-- A positive boost on selected axes, reaching specified gains. -/
structure Boost (U : Set I) (g : I → W) (E : Twist I P S) : Prop where
  nonneg : 0 ≤ E
  seam : E.seam = 0
  pole (i) (hi : i ∉ U) : E.pole i = 0
  gain (i) (hi : i ∈ U) : g i ≤ E.width i

lemma Boost.width
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {U : Set I}
    {g : I → W} {E : Twist I P S} (h : E.Boost U g)
    (i) (hi : i ∉ U) : E.width i = 0 := by simp [Twist.width,h.seam,h.pole i hi]

end Twist

namespace Atlas

variable (S) in
@[expose] def subaxes (A : Atlas P) (U : Set I) : RayData U W (Twist I P S) where
  ray i := (A.rays I S).ray i.val

variable [Finite I] [IsOrderedAddMonoid W]
variable (A : Atlas P) (c : Chart U) (w : W)

lemma seam_subaxes_bump
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {U : Set I}
    [Finite I] [IsOrderedAddMonoid W]
    (A : Atlas P) (c : Chart U) (w : W)
    : ((A.subaxes S U).bump c w).seam = 0 := by
  let := Fintype.ofFinite U
  simp [RayData.bump_eq,subaxes]


lemma pole_subaxes_bump
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {U : Set I}
    [Finite I] [IsOrderedAddMonoid W]
    (A : Atlas P) (c : Chart U) (w : W)
    (i : U) : ((A.subaxes S U).bump c w).pole i =
    ∑ b ∈ (c i).toFinset, A.ray b w := by
  let := Fintype.ofFinite U
  classical
  rw [RayData.bump_eq,Twist.pole_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · simp [subaxes]
  · intro j _ h
    have : i.val ≠ j.val := fun e => h (Subtype.ext e.symm)
    simp [subaxes,this]
  · simp

lemma pole_subaxes_bump_off
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {U : Set I}
    [Finite I] [IsOrderedAddMonoid W]
    (A : Atlas P) (c : Chart U) (w : W)
    (i) (hi : i ∉ U) : ((A.subaxes S U).bump c w).pole i = 0 := by
  let := Fintype.ofFinite U
  have h (j : U) : i ≠ j.val := by rintro rfl; exact hi j.2
  simp [RayData.bump_eq,subaxes,h]

lemma le_width_subaxes_bump (hw : 0 ≤ w) (i : U) :
    w ≤ ((A.subaxes S U).bump c w).width i := by
  obtain ⟨b,hb⟩ := (c i).2
  have hb' : b ∈ (c i).toFinset := by simpa
  simp only [Twist.width]
  simpa [pole_subaxes_bump,seam_subaxes_bump] using
    Finset.single_le_sum (f := fun _ => w) (fun _ _ => hw) hb'

lemma exists_boost [IsDirectedOrder W] (U : Set I) (g : I → W) :
    ∃ w : Cut W, ∀ c, ((A.subaxes S U).bump c w.val).Boost U g := by
  obtain ⟨w,hw⟩ := ((Set.finite_range g).insert 0).bddAbove
  have h0 : 0 ≤ w := hw (Set.mem_insert _ _)
  exact ⟨⟨w,h0⟩,fun c => ⟨map_nonneg _ h0,seam_subaxes_bump ..,pole_subaxes_bump_off A c w,
    fun i hi => (hw (Set.mem_insert_of_mem _ (Set.mem_range_self i))).trans
      (le_width_subaxes_bump A c w h0 ⟨i,hi⟩)⟩⟩

end Atlas

variable [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W]

namespace Chinese
variable (hr : Chinese R)
include hr

omit hr in
lemma subaxes
    {C : Type*} [Category* C] [Abelian C]
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {R : ChDiagram (Twist I P S) C}
    [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W]
    (hr : Chinese R)
    (A : Atlas P) (U : Set I) : (A.subaxes S U).Recovers R :=
  fun i => hr.recovers A i.val

variable [Nonempty (Atlas P)]
variable (U) (b : I → W) {n : ℤ}

lemma acyclic_of_boost (h : ∀ E, E.Boost U b → (R.obj (D + E)).Acyclic) :
    (R.obj D).Acyclic :=
  let A := Classical.arbitrary (Atlas P)
  let ⟨w,hw⟩ := A.exists_boost (S := S) U b
  (hr.subaxes A U).acyclic D w (fun c => h _ (hw c))

lemma ge_of_boost (h : ∀ E, E.Boost U b → (R.obj (D + E)).IsGE n) :
    (R.obj D).IsGE n :=
  let A := Classical.arbitrary (Atlas P)
  let ⟨w,hw⟩ := A.exists_boost (S := S) U b
  (hr.subaxes A U).ge D w (fun c => h _ (hw c))

lemma le_of_boost (h : ∀ E, E.Boost U b → (R.obj (D + E)).IsLE n) :
    (R.obj D).IsLE (n + U.ncard) := by
  let A := Classical.arbitrary (Atlas P)
  let ⟨w,hw⟩ := A.exists_boost (S := S) U b
  rw [← Nat.card_coe_set_eq]
  exact (hr.subaxes A U).le D w (fun c => h _ (hw c))

omit hr [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W] [Nonempty (Atlas P)] in
lemma slot
    {C : Type*} [Category* C] [Abelian C]
    {I P S : Type*}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {R : ChDiagram (Twist I P S) C}
    (hr : Chinese R)
    (ps : List (Cut (Twist I P S))) : Chinese (KSlot R ps) := by
  intro i p q ha D
  let qs : List (Cut (Twist I P S)) := [unaryCut i p,unaryCut i q]
  have h : SlotAcyclic R (qs ++ ps) :=
    SlotAcyclic.subperm (hr i ha) (List.sublist_append_left ..).subperm
  exact fun n => (exactAt_iff_of_quasiIsoAt ((KSlot.append R qs ps).hom.app D) n).mp (h D n)

end Chinese

namespace Inertia
variable [Nonempty (Atlas P)]
variable (h : Inertia lo hi R) (hr : Chinese R)
include h hr

/-- Hybrid inertia test, with the second budget only checked at axes
also used in the first test. -/
lemma critical_fits (hc : Nat.card I < U.ncard + V.ncard)
    (hl : (-D).BigOn U lo)
    {b : I → W} (hb : D.seam.Fits V b)
    (hw : ∀ i ∈ U, i ∈ V → b i ≤ D.width i - hi i) :
    (R.obj D).Acyclic := by
  apply hr.acyclic_of_boost (V \ U) (b + hi - D.width)
  intro E e
  refine h.acyclic ?_ ?_ hc
  · apply hl.mono_width
    · simp [e.seam]
    · intro i hx
      simp [e.width i (fun t => t.2 hx)]
  · unfold Twist.BigOn
    rw [Twist.seam_add,e.seam,add_zero]
    refine hb.mono (fun i hv => ?_)
    by_cases hu : i ∈ U
    · simpa [e.width i (fun t => t.2 hu)] using hw i hu hv
    · simpa [sub_le_iff_le_add',le_sub_iff_add_le,add_comm] using e.gain i ⟨hv,hu⟩

variable [SeamSite S]

lemma critical
    (hd : Disjoint U V) (hc : V.ncard < U.ncard)
    (hl : ∀ i ∈ U, D.width i ≤ -(lo i)) (hw : ∀ i ∈ U, hi i ≤ D.width i)
    (hn : ∀ i ∈ U, ∀ j ∉ V, D.seam i j ∈ nulls S) :
    (R.obj D).Acyclic := by
  have hu : U ⊆ Vᶜ := Set.disjoint_left.mp hd
  have hn' := fun i hi j hj => hn i hi j (hu hj)
  obtain ⟨_,hb,_,hdu⟩ := (SeamTuple.Bill.of_null hn').enlarge (c' := 0) hu
    (Set.toFinite _) (fun i hi j hj => ⟨0,0,.of_null (hn i hi j hj.1),le_rfl⟩)
  apply h.critical_fits hr (U := U) ?_ ?_ hb.fits
  · exact fun i hU _ => (hdu i hU).trans (by simpa using hw i hU)
  · rw [← Set.ncard_add_ncard_compl V]
    gcongr
  · exact Twist.BigOn.of_null (fun i hi j hj => by simpa using hn' i hi j hj)
      (fun i hi => by simpa using le_neg.mpr (hl i hi))


omit h hr in
/-- Margin-zero case. -/
lemma critical_zero (h : Inertia 0 0 R) (hr : Chinese R)
    (hd : Disjoint U V) (hc : V.ncard < U.ncard)
    (hw : ∀ i ∈ U, D.width i = 0)
    (hn : ∀ i ∈ U, ∀ j ∉ V, D.seam i j ∈ nulls S) :
    (R.obj D).Acyclic :=
  h.critical hr hd hc (fun i hi => by simp [hw i hi]) (fun i hi => (hw i hi).ge) hn

end Inertia
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
