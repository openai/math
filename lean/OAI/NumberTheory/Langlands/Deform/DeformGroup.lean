module

public import OAI.NumberTheory.Langlands.GaloisMap
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.OpenSubgroup

import OAI.NumberTheory.Langlands.Deform
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.PrimitiveElement

/-! # Globalizing open subgroups -/

namespace OAI.NumberTheory.Langlands.Deform

open MulAction

variable {K : Type} [Field K]

private def Stable (S : Finset (AlgClosure K)) :=
  ∀ σ : AbsGal K, ∀ x ∈ S, σ x ∈ S

private lemma orbit_card (x : AlgClosure K) :
    (orbit (AbsGal K) x).ncard = (stabilizer (AbsGal K) x).index := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (orbitEquivQuotientStabilizer _ x)

private lemma target [PerfectField K] (U : OpenSubgroup (AbsGal K)) :
    ∃ x : AlgClosure K, stabilizer (AbsGal K) x = U ∧
      ∃ S : Finset (AlgClosure K), Stable S ∧ x ∈ S ∧ S.card = U.toSubgroup.index ∧
        ↑S = orbit (AbsGal K) x := by
  let E := IntermediateField.fixedField U.toSubgroup
  have he : E.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, U.isClosed⟩
  have : FiniteDimensional K E :=
    by rw [← InfiniteGalois.isOpen_iff_finite, he]; exact U.isOpen
  obtain ⟨x, hx⟩ := Field.exists_primitive_element K E
  have h : stabilizer (AbsGal K) x.val = U := by
    rw [← he]
    ext σ
    rw [E.mem_fixingSubgroup_iff]
    constructor
    · intro hs y hy
      have e : σ.toAlgHom.comp E.val = E.val :=
        (Field.primitive_element_iff_algHom_eq_of_eval' K _ (fun _ => IsAlgClosed.splits _) x).mp
          hx hs
      exact DFunLike.congr_fun e (⟨y,hy⟩ : E)
    · exact fun hh => hh x x.property
  have : Finite (AbsGal K ⧸ stabilizer (AbsGal K) x.val) := by
    rw [h]
    infer_instance
  have ho : (orbit (AbsGal K) x.val).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _
      (orbitEquivQuotientStabilizer (AbsGal K) x.val).symm)
  refine ⟨x,h,ho.toFinset, fun σ y hy => ?_, by simp, ?_, by simp⟩
  · rw [ho.mem_toFinset] at *
    exact mem_orbit_iff.mpr (by
      obtain ⟨τ, rfl⟩ := mem_orbit_iff.mp hy
      exact ⟨σ*τ, rfl⟩)
  · rw [← h, ← orbit_card, Set.ncard_eq_toFinset_card _ ho]

private lemma padded [PerfectField K] [Infinite K] (U : OpenSubgroup (AbsGal K))
    (hu : U.toSubgroup.Normal) {n : ℕ} (hn : U.toSubgroup.index ≤ n) :
    ∃ S : Finset (AlgClosure K), Stable S ∧ S.card = n ∧
      ∀ σ : AbsGal K, σ ∈ U ↔ ∀ x ∈ S, σ x = x := by
  classical
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨x, hx, S, hs, hxs, hc, eq⟩ := target U
    refine ⟨S, hs, hc, fun σ => ?_⟩
    constructor
    · intro h y hy
      obtain ⟨τ, rfl⟩ := show y ∈ orbit (AbsGal K) x by rw [← eq]; exact hy
      have : τ⁻¹ * σ * τ ∈ stabilizer (AbsGal K) x := by
        rw [hx]
        exact hu.conj_mem' σ h τ
      exact τ.symm.injective (Eq.trans this (τ.symm_apply_apply _).symm)
    · intro h
      change σ ∈ U.toSubgroup
      rw [← hx]
      exact h x hxs
  | succ n _ ih =>
    obtain ⟨S, hs, hc, h⟩ := ih
    have a : (Set.range (algebraMap K (AlgClosure K))).Infinite :=
      Set.infinite_range_of_injective (algebraMap K (AlgClosure K)).injective
    obtain ⟨_, ⟨x,rfl⟩, hx⟩ := a.exists_notMem_finset S
    refine ⟨insert (algebraMap K _ x) S, fun σ y hy => ?_, by simp [hx,hc], fun σ => ?_⟩
    · rcases Finset.mem_insert.mp hy with rfl|hy
      · simp
      · exact Finset.mem_insert_of_mem (hs _ _ hy)
    · simp [h]

private lemma fixing (T : Finset (AlgClosure K)) (h : Stable T) :
    ∃ U : OpenSubgroup (AbsGal K), U.toSubgroup.Normal ∧
      ∀ σ : AbsGal K, σ ∈ U ↔ ∀ x ∈ T, σ x = x := by
  have ho : IsOpen (fixingSubgroup (AbsGal K) (T : Set (AlgClosure K)) : Set (AbsGal K)) := by
    have e : (fixingSubgroup (AbsGal K) (T : Set (AlgClosure K)) : Set (AbsGal K)) =
        ⋂ x : T, (stabilizer (AbsGal K) x.val : Set (AbsGal K)) := by
      ext
      simp [mem_fixingSubgroup_iff, mem_stabilizer_iff]
    rw [e]
    exact isOpen_iInter_of_finite fun x => stabilizer_isOpen_of_isIntegral _
  refine ⟨⟨_,ho⟩, ⟨?_⟩, fun σ => mem_fixingSubgroup_iff _⟩
  intro σ hs τ
  refine (mem_fixingSubgroup_iff _).mpr fun x hx => ?_
  have e : σ (τ.symm x) = τ.symm x := (mem_fixingSubgroup_iff _).mp hs _ (h τ.symm _ hx)
  exact (congrArg τ e).trans (τ.apply_symm_apply _)

/-- Globalizing simultaneously with no target degree; normal case. -/
public lemma many {I : Type} [Finite I] (A : I → Type)
    [∀ i, NontriviallyNormedField (A i)] [∀ i, CompleteSpace (A i)]
    [∀ i, AlgClosure.HasVal (A i)] [∀ i, PerfectField (A i)]
    (f : ∀ i, ClosureHom K (A i)) (hf : DenseRange (fun x : K => fun i => (f i).base x))
    (U : ∀ i, OpenSubgroup (AbsGal (A i))) (hu : ∀ i, (U i).toSubgroup.Normal) :
    ∃ V : OpenSubgroup (AbsGal K), V.toSubgroup.Normal ∧
      ∀ i σ, (f i).galMap σ ∈ V ↔ σ ∈ U i := by
  obtain ⟨n, hn⟩ := (Set.finite_range (fun i => (U i).toSubgroup.index)).bddAbove
  choose S hs hc fixs using fun i => padded (U i) (hu i) (hn (Set.mem_range_self i))
  obtain ⟨T,ht,h⟩ := realize A f hf S hc hs
  obtain ⟨V,hv,fixt⟩ := fixing T ht
  refine ⟨V, hv, fun i σ => ?_⟩
  obtain ⟨e,he⟩ := h i
  rw [fixs, fixt]
  constructor
  · intro g x hx
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((he σ ⟨x,hx⟩).symm.trans (g _ (e ⟨x,hx⟩).2))))
  · intro g y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    have ex : (e x).1 = y := congrArg Subtype.val hx
    rw [← ex, he, show (⟨σ x, _⟩ : S i) = x from Subtype.ext (g x x.2)]

/-- One place; preserving degree (index). -/
public lemma one {A : Type} [NontriviallyNormedField A] [CompleteSpace A]
    [AlgClosure.HasVal A] [PerfectField A]
    (f : ClosureHom K A) (hf : DenseRange f.base) (U : OpenSubgroup (AbsGal A)) :
    ∃ V : OpenSubgroup (AbsGal K), V.toSubgroup.index = U.toSubgroup.index ∧
      ∀ σ, f.galMap σ ∈ V ↔ σ ∈ U := by
  obtain ⟨x, hx, S, hs, hxs, hc, eq⟩ := target U
  have hd : DenseRange (fun z : K => fun _ : Unit => f.base z) :=
    (show Function.Surjective (fun a : A => fun _ : Unit => a)
      from fun g => ⟨g (), rfl⟩).denseRange.comp hf (by fun_prop)
  obtain ⟨T, ht, h⟩ := realize (fun _ : Unit => A) (fun _ => f) hd (fun _ => S)
    (fun _ => rfl) (fun _ => hs)
  obtain ⟨e,he⟩ := h ()
  let y := e ⟨x,hxs⟩
  refine ⟨⟨_, stabilizer_isOpen_of_isIntegral y.val⟩, ?_, fun σ => ?_⟩
  · have ot : (T : Set (AlgClosure K)) = orbit (AbsGal K) y.val := by
      ext z
      constructor
      · intro hz
        obtain ⟨u,hu⟩ := e.surjective ⟨z,hz⟩
        obtain ⟨σ,g⟩ : u.val ∈ orbit (AbsGal A) x := eq ▸ u.2
        refine ⟨f.galMap σ, (he σ ⟨x,hxs⟩).trans ?_⟩
        rw [show (⟨σ x,_⟩ : S) = u from Subtype.ext g, hu]
      · rintro ⟨σ,rfl⟩
        exact ht σ _ y.2
    change (stabilizer _ y.val).index = _
    rw [← orbit_card, ← ot, ← hc]
    simpa using Nat.card_congr e.symm
  · change f.galMap σ (e ⟨x,hxs⟩).val = _ ↔ σ ∈ U.toSubgroup
    rw [← hx, he, Subtype.val_inj, e.injective.eq_iff, ← Subtype.val_inj]
    rfl

end OAI.NumberTheory.Langlands.Deform
