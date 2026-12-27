module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Infinity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap

/-!
# Global period lattice at infinity
-/

@[expose] public section

noncomputable section

/-! ## The real algebra of a number field -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

section

open Module NumberField

namespace BSD.IPlace

variable (K : Type) [Field K] [NumberField K] [Places K]

theorem finrank_pi : finrank ℝ (∀ v : IPlace K, v.Completion) = finrank ℚ K := by
  let := Fintype.ofFinite (IPlace K)
  rw [finrank_pi_fintype]
  change ∑ v : IPlace K, v.localDegree = _
  simp_rw [localDegree_eq_mult, toInfinite]
  rw [Equiv.sum_comp _ (InfinitePlace.mult), InfinitePlace.sum_mult_eq]

theorem denseRange_algebraMap : DenseRange (algebraMap K (∀ v : IPlace K, v.Completion)) := by
  let f (v : IPlace K) := (algebraMap K v.Completion).comp (WithAbs.equiv v.toInfinite.1).toRingHom
  have hf (v : IPlace K) : DenseRange (f v) := by
    refine Dense.mono ?_ v.dense
    rintro _ ⟨x,rfl⟩
    exact ⟨WithAbs.toAbs _ x, rfl⟩
  have hi (v) : Isometry (f v) :=
    AddMonoidHomClass.isometry_of_norm _ (fun x => v.norm_eq x.ofAbs)
  have h : DenseRange (algebraMap K (∀ v : IPlace K, WithAbs v.toInfinite.1)) :=
    AbsoluteValue.denseRange_algebraMap_pi (fun v => v.toInfinite.isNontrivial)
      (fun _ _ ne e => ne (equivInfinite.injective (InfinitePlace.eq_iff_isEquiv.mpr e)))
  exact (DenseRange.piMap hf).comp h (.piMap fun v => (hi v).continuous)

open scoped TensorProduct

lemma isBaseChange_of_span_finrank {M N : Type*}
    [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    [AddCommGroup N] [Module ℚ N] [Module ℝ N] [FiniteDimensional ℝ N]
    (f : M →ₗ[ℚ] N) (hs : Submodule.span ℝ (Set.range f) = ⊤)
    (he : finrank ℝ N = finrank ℚ M) :
    IsBaseChange ℝ f := by
  let g := f.liftBaseChange ℝ
  have hg (x) : g (1 ⊗ₜ x) = f x := by simp [g]
  have h : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact ⟨_, hg x⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_baseChange.trans he.symm)).mpr h
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective g ⟨hi,h⟩) hg

theorem isPushout_arch : Algebra.IsPushout ℚ ℝ K (∀ v : IPlace K, v.Completion) := by
  constructor
  refine isBaseChange_of_span_finrank _ (eq_top_iff.mpr ?_) (finrank_pi K)
  intro x _
  let S := Submodule.span ℝ (Set.range (algebraMap K (∀ v : IPlace K, v.Completion)))
  exact (denseRange_algebraMap K).induction_on x S.closed_of_finiteDimensional
    (fun a => Submodule.subset_span ⟨a,rfl⟩)

end BSD.IPlace

end

/-! ## Archimedean Lie algebra as scalar extension -/

section

open CategoryTheory Module

namespace BSD.Common.GS

variable {K : Type} [Field K] [NumberField K] [Places K] (G : GS K) [G.IsSmooth]

theorem finrank_archLie : finrank ℝ G.archLie = finrank ℚ G.Lie := by
  let := Fintype.ofFinite (IPlace K)
  rw [finrank_pi_fintype, ← finrank_mul_finrank ℚ K G.Lie, ← IPlace.finrank_pi K,
    finrank_pi_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← finrank_mul_finrank ℝ v.Completion, finrank_lieOver]

theorem denseRange_archDiagonal : DenseRange G.archDiagonal := by
  let S := G.archDiagonal.range.toAddSubgroup.topologicalClosure
  let F (x : G.Lie) (a : ∀ v : IPlace K, v.Completion) : G.archLie :=
    fun v => a v • G.lieExtend _ x
  have h (x a) : F x a ∈ S := by
    have hc : Continuous (F x) := continuous_pi fun v =>
      (continuous_apply v).smul continuous_const
    refine (IPlace.denseRange_algebraMap K).induction_on a (isClosed_closure.preimage hc) ?_
    intro k
    refine subset_closure (show F x (algebraMap K _ k) ∈ Set.range G.archDiagonal from
      ⟨k • x, funext (fun v => ?_)⟩)
    rw [archDiagonal_apply, map_smul, ← algebraMap_smul v.Completion]
    rfl
  intro y
  change y ∈ S
  obtain ⟨_,b,u,hbu⟩ := exists_frame K G.Lie
  let a i (v : IPlace K) := G.lieDualOver v.Completion (u i) (y v)
  have e : ∑ i, F (b i) (a i) = y := by
    funext v
    rw [Finset.sum_apply]
    exact G.lie_frame_bc b u hbu _
  rw [← e]
  exact sum_mem fun _ _ => h _ _

theorem isBaseChange_archDiagonal : IsBaseChange ℝ G.archDiagonal := by
  refine IPlace.isBaseChange_of_span_finrank _ (eq_top_iff.mpr ?_) G.finrank_archLie
  let S := Submodule.span ℝ (Set.range G.archDiagonal)
  intro x _
  exact G.denseRange_archDiagonal.induction_on x S.closed_of_finiteDimensional
    (fun a => Submodule.subset_span ⟨a,rfl⟩)

theorem archDiagonal_injective : Function.Injective G.archDiagonal := by
  obtain ⟨v⟩ : Nonempty (IPlace K) := IPlace.equivInfinite.nonempty
  exact fun _ _ h => G.lieExtend_injective v.Completion (congrFun h v)

end BSD.Common.GS

end

/-! ## Global period lattice -/

section

open CategoryTheory Topology

namespace BSD.Common.GS

open scoped Analytic

variable {K : Type} [Field K] [NumberField K] [Places K] (G : GS K) [G.IsSmooth]

lemma isLocalHomeomorph_expAt (v : IPlace K) : IsLocalHomeomorph (G.expAt v) :=
  letI := v.rclike
  G.isLocalHomeomorph_expOver

lemma continuous_archExp : Continuous G.archExp :=
  Continuous.piMap fun v => (G.isLocalHomeomorph_expAt v).continuous

lemma isOpenMap_archExp : IsOpenMap G.archExp :=
  IsOpenMap.piMap (fun v => (G.isLocalHomeomorph_expAt v).isOpenMap)
    (Set.toFinite _)

local instance (v : IPlace K) : DiscreteTopology (G.latticeAt v) := by
  let := v.rclike
  exact inferInstanceAs (DiscreteTopology (G.bc (algebraMap K v.Completion)).lattice)

instance : DiscreteTopology G.archLattice := by
  rw [archLattice_eq]
  exact DiscreteTopology.of_continuous_injective
    (f := fun x v => (⟨x.val v, x.property v (Set.mem_univ _)⟩ : G.latticeAt v))
    (continuous_pi fun v => ((continuous_apply v).comp continuous_subtype_val).subtype_mk _)
    (fun _ _ h => Subtype.ext (funext fun v => congrArg Subtype.val (congrFun h v)))

instance : Module.Finite ℤ G.archLattice := by
  let := Fintype.ofFinite (IPlace K)
  infer_instance

instance : Module.Free ℤ G.archLattice := by
  let := Fintype.ofFinite (IPlace K)
  infer_instance

section

omit [G.IsSmooth]
variable [G.IsAV]

instance [Fintype (IPlace K)] : IsZLattice ℝ G.archLattice :=
  ⟨Arch.span_ker_eq_top G.archExp G.isOpenMap_archExp⟩

theorem archComponents_pos : 0 < G.archComponents := by
  have := G.archExp.range.quotient_finite_of_isOpen G.isOpenMap_archExp.isOpen_range
  exact Nat.card_pos

theorem isBaseChange_archLattice : IsBaseChange ℝ G.archLattice.subtype := by
  let := Fintype.ofFinite (IPlace K)
  exact Arch.lattice_isBaseChange _

end

variable {G} {H : GS K} [H.IsSmooth]

lemma NatHom.onArchPts_archExp (u : G ⟶ H) (x : G.archLie) :
    u.onArchPts (G.archExp x) = H.archExp (u.onArchLie x) := by
  funext v
  let := v.rclike
  exact u.onPts_expOver (x v)

lemma NatHom.onArchLie_mem (u : G ⟶ H) {x : G.archLie} (hx : x ∈ G.archLattice) :
    u.onArchLie x ∈ H.archLattice := by
  rw [mem_archLattice] at hx ⊢
  rw [← onArchPts_archExp, hx, map_zero]

end BSD.Common.GS

end

end OAI.NumberTheory.BirchSwinnertonDyer
