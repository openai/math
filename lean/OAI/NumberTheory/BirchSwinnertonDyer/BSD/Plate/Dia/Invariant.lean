module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mayer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bouquet

/-!
# Invariant lifting over graph bases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

set_option autoImplicit false

open Set TopologicalSpace

namespace Dia

variable {A : Type} [TopologicalSpace A] {s t : Set A}
  {M : Type} [AddCommGroup M] {n : ℤ} {a : A}

section Top

variable (D : Dia (TopFam A)) (M)

/-- Restriction to a fiber, from the total over a subset. -/
abbrev patchFiber (ha : a ∈ s) : ((D.patchT s).totalT.B M).Hom ((D.fiber a).B M) :=
  (D.patchT s).toFiberT M ⟨a,ha⟩

lemma patchFiber_patchIncl (ha : a ∈ s) (x) :
    D.patchFiber M ha ((D.patchIncl s).B M x) = D.toFiberT M a x :=
  D.toFiberT_back M _ continuous_subtype_val ⟨_,ha⟩ x

lemma patchFiber_incPatch (h : t ⊆ s) (ha : a ∈ t) (x) :
    D.patchFiber M ha ((D.incPatch h).B M x) = D.patchFiber M (h ha) x :=
  (D.patchT s).toFiberT_back M _ (continuous_inclusion h) ⟨_,ha⟩ x

namespace ThreadedT

variable {D M} (h : D.ThreadedT)
include h

lemma patch (s : Set A) : (D.patchT s).ThreadedT :=
  h.pull _ continuous_subtype_val

lemma flat_patchFiber (x : (D.patchT s).totalT.B M) :
    ((h.transport M).comap continuous_subtype_val).Flat
      (fun a : s => D.patchFiber M a.property x) := by
  rw [h.transport_comap]
  exact (h.patch s).flat_toFiberT M x

variable [MetrizableSpace A]

lemma patchFiber_bijective [ContractibleSpace s] (ha : a ∈ s) :
    Function.Bijective (D.patchFiber M ha) :=
  (h.patch s).toFiberT_bijective M ⟨a,ha⟩

lemma ext_patchFiber (hs : IsBeaded s) {x y : (D.patchT s).totalT.B M}
    (e : ∀ a (ha : a ∈ s), D.patchFiber M ha x = D.patchFiber M ha y) :
    x = y := by
  obtain ⟨I,_,u,hu,hd,rfl⟩ := hs
  apply (D.B_incPatch_bijective M (subset_iUnion u) (fun i => (hu i).1) hd rfl).1
  funext i
  have := (hu i).2
  obtain ⟨a,ha⟩ : u i := Classical.ofNonempty
  apply (h.patchFiber_bijective ha).1
  dsimp only
  rw [patchFiber_incPatch, patchFiber_incPatch]
  exact e _ _

lemma exists_patchFiber (hs : IsBeaded s) {v} (hv : (h.transport M).Flat v) :
    ∃ x, ∀ a (ha : a ∈ s), D.patchFiber M ha x = v a := by
  obtain ⟨I,_,u,hu,hd,rfl⟩ := hs
  have hi (i) : ∃ x, ∀ a (ha : a ∈ u i), D.patchFiber M ha x = v a := by
    have := (hu i).2
    obtain ⟨a,ha⟩ : u i := Classical.ofNonempty
    obtain ⟨x,hx⟩ := (h.patchFiber_bijective ha).2 (v a)
    have he := (h.flat_patchFiber x).ext (hv.comap continuous_subtype_val)
      (x := ⟨a,ha⟩) (by exact hx)
    exact ⟨x, fun b hb => congrFun he ⟨b,hb⟩⟩
  choose y hy using hi
  obtain ⟨x,rfl⟩ := (D.B_incPatch_bijective M (subset_iUnion u)
    (fun i => (hu i).1) hd rfl).2 y
  refine ⟨x, fun a ha => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  rw [← hy i a hi, patchFiber_incPatch]

lemma exists_toFiber (hb : IsBouquet A) {v} (hv : (h.transport M).Flat v) :
    ∃ x, ∀ a, D.toFiberT M a x = v a := by
  obtain ⟨s,t,hs,ht,hi,cov⟩ := hb
  obtain ⟨y,hy⟩ := h.exists_patchFiber hs hv
  obtain ⟨z,hz⟩ := h.exists_patchFiber ht hv
  have e : (D.incPatch (show s ∩ t ⊆ s from inter_subset_left)).B M y =
      (D.incPatch inter_subset_right).B M z := by
    refine h.ext_patchFiber hi fun a ha => ?_
    rw [patchFiber_incPatch, patchFiber_incPatch, hy, hz]
  have lift : ∃ x, (D.patchIncl s).B M x = y ∧ (D.patchIncl t).B M x = z :=
    (D.mv_patch M hs.isOpen ht.isOpen cov).glue e
  obtain ⟨x,rfl,rfl⟩ := lift
  refine ⟨x, fun a => ?_⟩
  rcases (cov.symm ▸ mem_univ a : a ∈ s ∪ t) with ha|ha
  · rw [← hy a ha, patchFiber_patchIncl]
  · rw [← hz a ha, patchFiber_patchIncl]

lemma exists_toFiber_fixed (hb : IsBouquet A) {y : (D.fiber a).B M}
    (hy : (h.transport M).Fixed y) :
    ∃ x, D.toFiberT M a x = y := by
  obtain ⟨v,hv,rfl⟩ := hy.exists_flat_of_flat (h.transport_linear M ℤ).flat_zero
  obtain ⟨x,hx⟩ := h.exists_toFiber hb hv
  exact ⟨x,hx a⟩

lemma ext_toFiber (hb : IsBouquet A)
    (vanish : ∀ a, ((D.fiber a).B M).Vanishes (n-1))
    {x y} (dx : (D.totalT.B M).Deg n x) (dy : (D.totalT.B M).Deg n y)
    (e : ∀ a, D.toFiberT M a x = D.toFiberT M a y) :
    x = y := by
  have patch {s : Set A} (hs : IsBeaded s) : (D.patchIncl s).B M (x-y) = 0 := by
    apply h.ext_patchFiber hs
    intro a ha
    rw [patchFiber_patchIncl, map_zero, map_sub, e, sub_self]
  obtain ⟨s,t,hs,ht,hi,cov⟩ := hb
  have mv := D.mv_patch M hs.isOpen ht.isOpen cov
  obtain ⟨z,dz,hz⟩ := mv.δ.lift_deg (dx.sub dy) ((mv.exact_left _).mp ⟨patch hs, patch ht⟩)
  have zero : z = 0 := by
    refine h.ext_patchFiber hi fun a ha => ?_
    rw [map_zero]
    exact vanish _ ((D.patchFiber M ha).deg₀ dz)
  rw [zero, map_zero] at hz
  exact sub_eq_zero.mp hz.symm

lemma ext_toFiber_at [PathConnectedSpace A] (hb : IsBouquet A)
    (vanish : ((D.fiber a).B M).Vanishes (n-1))
    {x y} (dx : (D.totalT.B M).Deg n x) (dy : (D.totalT.B M).Deg n y)
    (e : D.toFiberT M a x = D.toFiberT M a y) :
    x = y := by
  have all (b) : ((D.fiber b).B M).Vanishes (n-1) := by
    intro z dz
    let p : PathQ b a := .mk (PathConnectedSpace.somePath b a)
    apply (h.motionQ_bijective M p).1
    rw [map_zero]
    exact vanish ((h.motionQ M p).deg₀ dz)
  have eq := (h.flat_toFiberT M x).ext (h.flat_toFiberT M y) (x := a) (by exact e)
  exact h.ext_toFiber hb all dx dy (congrFun eq)

lemma vanishes_total (hb : IsBouquet A)
    (lo : ∀ a, ((D.fiber a).B M).Vanishes (n-1))
    (hi : ∀ a, ((D.fiber a).B M).Vanishes n) :
    (D.totalT.B M).Vanishes n :=
  fun _ dx => h.ext_toFiber hb lo dx (DG.deg_zero ..) fun a =>
    (hi a ((D.toFiberT M a).deg₀ dx)).trans (map_zero _).symm

end ThreadedT
end Top

namespace Threaded

variable {k : Type} [CommRing k] {D : Dia (QP k)} {σ : Param k A} (h : D.Threaded σ)
  [MetrizableSpace A]
include h

lemma exists_toFiber (hb : IsBouquet A) {v} (hv : (h.transport M).Flat v) :
    ∃ x, ∀ a, D.toFiber σ M a x = v a := by
  rw [transport_family] at hv
  exact h.family.exists_toFiber hb hv

lemma exists_toFiber_fixed (hb : IsBouquet A) {y : (D.pt (σ a)).B M}
    (hy : (h.transport M).Fixed y) :
    ∃ x, D.toFiber σ M a x = y := by
  rw [transport_family] at hy
  exact h.family.exists_toFiber_fixed hb hy

lemma ext_toFiber (hb : IsBouquet A)
    (vanish : ∀ a, ((D.pt (σ a)).B M).Vanishes (n-1))
    {x y} (dx : ((D.total σ).B M).Deg n x) (dy : ((D.total σ).B M).Deg n y)
    (e : ∀ a, D.toFiber σ M a x = D.toFiber σ M a y) :
    x = y :=
  h.family.ext_toFiber hb vanish dx dy e

lemma ext_toFiber_at [PathConnectedSpace A] (hb : IsBouquet A)
    (vanish : ((D.pt (σ a)).B M).Vanishes (n-1))
    {x y} (dx : ((D.total σ).B M).Deg n x) (dy : ((D.total σ).B M).Deg n y)
    (e : D.toFiber σ M a x = D.toFiber σ M a y) :
    x = y :=
  h.family.ext_toFiber_at hb (a := a) vanish dx dy e

lemma vanishes_total (hb : IsBouquet A)
    (lo : ∀ a, ((D.pt (σ a)).B M).Vanishes (n-1))
    (hi : ∀ a, ((D.pt (σ a)).B M).Vanishes n) :
    ((D.total σ).B M).Vanishes n :=
  h.family.vanishes_total hb lo hi

end Threaded
end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
