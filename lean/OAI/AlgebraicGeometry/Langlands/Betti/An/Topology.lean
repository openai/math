module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.Alg
import OAI.AlgebraicGeometry.Langlands.Betti.An.Ultra
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# General topology of complex points
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space
open Topology Filter

variable {X Y : Over (spec ℂ)}

open TopologicalSpace

lemma compact (h : Proper X.hom) : CompactSpace (An X) := by
  let Y := Over.mk (𝟙 (spec ℂ))
  let f : X ⟶ Y := Over.homMk X.hom rfl
  have : Subsingleton (An Y) :=
    ⟨fun x y ↦ An.ext (x.over.trans y.over.symm)⟩
  have s : IsScheme Y.left := inferInstanceAs (IsScheme (spec ℂ))
  exact ⟨(proper (f := f) s h.finiteType.representable h.universallyClosed).isCompact_preimage
    isCompact_univ⟩

lemma closed_embedding {f : X ⟶ Y} (s : IsScheme Y.left) (h : ClosedImm f.left) :
    IsClosedEmbedding (map f) :=
  .of_continuous_injective_isClosedMap (continuous _) (map_injective h.mono)
    (proper s h.representable h.universallyClosed).isClosedMap

lemma t2 (s : IsScheme X.left) (h : Separated X.hom) : T2Space (An X) := by
  let Y := Over.mk (pb.fst X.hom X.hom ≫ X.hom)
  let l : Y ⟶ X := Over.homMk _ rfl
  let r : Y ⟶ X := Over.homMk _ (pb.condition ..).symm
  have sy : IsScheme Y.left := ((representable_spec X.hom).pb_fst _).scheme
  let e := prodHomeo s s (l := l) (r := r) (pb.isPullback ..)
  let d : X ⟶ Y := Over.homMk (Space.diagonal X.hom) rfl
  have he : Set.range (e ∘ map d) = Set.diagonal (An X) := Set.range_diag
  rw [t2_iff_isClosed_diagonal, ← he]
  exact (e.isClosedEmbedding.comp (closed_embedding sy h.diagonal)).isClosed_range

variable {A : Type} [CommRing A] [Algebra ℂ A] {I : Type*} {a : I → A}

lemma closed_vector (gen : Algebra.adjoin ℂ (Set.range a) = ⊤) :
    IsClosedEmbedding (vector a) := by
  refine .of_continuous_injective_isClosedMap (continuous_vector _) ?_
    (IsProperMap.isClosedMap (isProperMap_iff_ultrafilter_of_t2.mpr
      ⟨continuous_vector _, ?_⟩))
  · intro x y e
    refine (values _).injective (AlgHom.ext_of_adjoin_eq_top gen ?_)
    rintro _ ⟨i, rfl⟩
    exact congrFun e i
  · intro l z h
    refine Ultra.has_limit l id (fun b ↦ ?_)
    change ∃ v, Tendsto (fun x : An (ofAlg A) ↦ x.value b) l (𝓝 v)
    have : b ∈ Algebra.adjoin ℂ (Set.range a) := gen.symm ▸ trivial
    induction this using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      exact ⟨_, tendsto_pi_nhds.mp h i⟩
    | algebraMap => simp only [AlgHom.commutes]; exact ⟨_, tendsto_const_nhds⟩
    | add _ _ _ _ u v =>
      simp only [map_add]; exact ⟨_, u.choose_spec.add v.choose_spec⟩
    | mul _ _ _ _ u v =>
      simp only [map_mul]; exact ⟨_, u.choose_spec.mul v.choose_spec⟩

lemma generators [Algebra.FiniteType ℂ A] :
    ∃ (I : Type) (_ : Finite I) (a : I → A), Algebra.adjoin ℂ (Set.range a) = ⊤ := by
  obtain ⟨s, h⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  exact ⟨s, inferInstance, Subtype.val, by rw [Subtype.range_coe]; exact h⟩

lemma chart_ft (h : LocallyFiniteType X.hom)
    {f : ofAlg A ⟶ X} (o : OpenImm f.left) : Algebra.FiniteType ℂ A := by
  have h' : LocallyFiniteType (ofAlg A).hom :=
    Over.w f ▸ (o.locally _).comp h
  exact RingHom.finiteType_algebraMap.mp (locally_spec.mp h')

lemma finite_cover {I : Type*} (qc : QuasiCompact X.hom) (U : I → Set X.left.Pt)
    (o : ∀ i, IsOpen (U i)) (c : ∀ x, ∃ i, x ∈ U i) :
    ∃ (n : ℕ) (m : Fin n → I), ∀ x, ∃ i, x ∈ U (m i) := by
  have := IsQuasiCompact.compact (X := X.left) (Relative.here qc)
  obtain ⟨s, h⟩ := isCompact_univ.elim_finite_subcover U o
    (fun x _ ↦ Set.mem_iUnion.mpr (c x))
  let e := Fintype.equivFin s
  refine ⟨_, fun i ↦ e.symm i, fun x ↦ ?_⟩
  obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ x))
  exact ⟨e ⟨j, hj⟩, by simpa⟩

lemma secondCountable (h : FiniteType X.hom) : SecondCountableTopology (An X) := by
  choose A f o c using through_pt (X := X) h.representable.scheme
  obtain ⟨n, m, k⟩ := finite_cover h.quasiCompact _ (fun x ↦ (o x).isOpen)
    (fun x ↦ ⟨_, c x⟩)
  have sc (i : Fin n) : SecondCountableTopology (Set.range (map (f (m i)))) := by
    have := chart_ft h.locallyFiniteType (o (m i))
    obtain ⟨I, _, a, gen⟩ := generators (A := A (m i))
    have := (closed_vector gen).isEmbedding.secondCountableTopology
    exact (open_embedding (o (m i))).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  refine secondCountableTopology_of_countable_cover
    (fun i ↦ (open_embedding (o (m i))).isOpen_range)
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_)
  obtain ⟨i, hi⟩ := k x.pt
  exact ⟨i, by rw [range_map_open (o _)]; exact hi⟩

end OAI.AlgebraicGeometry.Langlands.Betti.An
