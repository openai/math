module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Matrix

/-!
# Continuous finite-dimensional representations

`X.IsContinuous` (defined in Defs) means continuity of every matrix coefficient.
No topology on the representation space is required. This agrees with continuity
of the action for the module topology.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open Module

universe u

variable {k : Type} {G : Type u} [Field k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
  {X Y : FRep k G}

theorem IsContinuous.of_injective (h : Y.IsContinuous)
    (i : X.Hom Y) (hi : Function.Injective i) : X.IsContinuous := by
  obtain ⟨p, hp⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  intro x f
  apply (h (i x) (f.comp p)).congr
  intro g
  rw [← i.isIntertwining _ _ g x]
  exact congrArg f (LinearMap.congr_fun hp _)

theorem IsContinuous.of_surjective (h : X.IsContinuous)
    (i : X.Hom Y) (hi : Function.Surjective i) : Y.IsContinuous := by
  intro y f
  obtain ⟨x, rfl⟩ := hi y
  apply (h x (f.comp i.toLinearMap)).congr
  exact fun g ↦ congrArg f (i.isIntertwining _ _ g x)

theorem Iso.isContinuous_iff (e : X.Iso Y) : X.IsContinuous ↔ Y.IsContinuous := by
  obtain ⟨e⟩ := e
  exact ⟨fun h ↦ h.of_surjective e.toIntertwiningMap e.surjective,
    fun h ↦ h.of_injective e.toIntertwiningMap e.injective⟩

theorem IsContinuous.of_embeds (h : Y.IsContinuous) (i : X.Embeds Y) : X.IsContinuous := by
  obtain ⟨i, hi⟩ := i
  exact h.of_injective i hi

theorem IsContinuous.sub (h : X.IsContinuous) (S : X.Subrep) : (X.sub S).IsContinuous :=
  h.of_injective ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩ Subtype.val_injective

theorem IsContinuous.quot (h : X.IsContinuous) (S : X.Subrep) : (X.quot S).IsContinuous :=
  h.of_surjective ⟨S.toSubmodule.mkQ, fun _ ↦ rfl⟩ S.toSubmodule.mkQ_surjective

theorem IsContinuous.of_subquotient (h : Y.IsContinuous) (sq : X.IsSubquotient Y) :
    X.IsContinuous := by
  obtain ⟨S, f, hf⟩ := sq
  exact (h.sub S).of_surjective f hf

theorem IsContinuous.comp (h : X.IsContinuous)
    {H : Type*} [Group H] [TopologicalSpace H] (f : H →* G) (hf : Continuous f) :
    (X.comp f).IsContinuous :=
  fun x g ↦ (h x g).comp hf

@[simp]
theorem isContinuous_trivial (W : Type) [AddCommGroup W] [Module k W] [FiniteDimensional k W] :
    (trivial k G W).IsContinuous :=
  fun x f ↦ continuous_const (y := f x)

@[simp]
theorem isContinuous_zero : (0 : FRep k G).IsContinuous := isContinuous_trivial _

@[simp]
theorem isContinuous_one : (1 : FRep k G).IsContinuous := isContinuous_trivial _

theorem isContinuous_of_discrete [DiscreteTopology G] (X : FRep k G) : X.IsContinuous :=
  fun _ _ ↦ continuous_of_discreteTopology

variable [IsTopologicalRing k]

theorem IsContinuous.twist (h : X.IsContinuous)
    (χ : G →* k) (hχ : Continuous χ) : (X.twist χ).IsContinuous := by
  intro x f
  refine (hχ.smul (h x f)).congr ?_
  exact fun g ↦ (f.map_smul (χ g) (X.ρ g x)).symm

@[simp]
theorem isContinuous_line_iff (χ : G →* k) :
    (line χ).IsContinuous ↔ Continuous χ := by
  refine ⟨fun h ↦ ?_, isContinuous_one.twist χ⟩
  apply (h (1 : k) (LinearMap.id (R := k) (M := k))).congr
  exact fun g ↦ mul_one (χ g)

theorem isContinuous_of_basis {ι : Type*} [Finite ι] (b : Basis ι k X)
    (h : ∀ i (f : X →ₗ[k] k), Continuous (fun g ↦ f (X.ρ g (b i)))) : X.IsContinuous := by
  intro x f
  let := Fintype.ofFinite ι
  rw [← b.sum_repr x]
  simp_rw [map_sum, map_smul]
  exact continuous_finsetSum _ fun i _ ↦ (continuous_const (y := b.repr x i)).smul (h i f)

theorem isContinuous_iff_matrix_coeff {ι : Type*} [Finite ι] (b : Basis ι k X) :
    X.IsContinuous ↔ ∀ i j, Continuous (fun g ↦ b.repr (X.ρ g (b j)) i) := by
  refine ⟨fun h i j ↦ h (b j) (b.coord i), fun h ↦ isContinuous_of_basis b (fun j f ↦ ?_)⟩
  let := Fintype.ofFinite ι
  refine (continuous_finsetSum Finset.univ fun i _ ↦ (h i j).smul (continuous_const (y :=
    f (b i)))).congr ?_
  intro g
  simpa only [map_sum, map_smul, Pi.smul_apply'] using congrArg f (b.sum_repr (X.ρ g (b j)))

theorem isContinuous_iff_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k X) :
    X.IsContinuous ↔ Continuous (fun g ↦ LinearMap.toMatrix b b (X.ρ g)) := by
  rw [isContinuous_iff_matrix_coeff b]
  simp_rw [← LinearMap.toMatrix_apply]
  exact ⟨continuous_matrix, fun h ↦ h.matrix_elem⟩

theorem IsContinuous.matrix (h : X.IsContinuous)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k X) :
    Continuous (fun g ↦ LinearMap.toMatrix b b (X.ρ g)) :=
  (isContinuous_iff_matrix b).mp h

theorem IsContinuous.continuous_char (h : X.IsContinuous) : Continuous X.char := by
  let b := finBasis k X
  refine (h.matrix b).matrix_trace.congr ?_
  intro g
  exact (LinearMap.trace_eq_matrix_trace k b (X.ρ g)).symm

theorem IsContinuous.continuous_det (h : X.IsContinuous) : Continuous X.det := by
  let b := finBasis k X
  refine (h.matrix b).matrix_det.congr ?_
  intro g
  exact LinearMap.det_toMatrix b (X.ρ g)

theorem IsContinuous.prod (hx : X.IsContinuous) (hy : Y.IsContinuous) :
    (X.prod Y).IsContinuous := by
  rintro ⟨x, y⟩ f
  refine ((hx x (f.comp (LinearMap.inl ..))).add (hy y (f.comp (LinearMap.inr ..)))).congr ?_
  intro g
  change f (X.ρ g x, 0) + f (0, Y.ρ g y) = f (X.ρ g x, Y.ρ g y)
  rw [← map_add]
  congr 1
  exact Prod.ext (add_zero _) (zero_add _)

theorem isContinuous_pi {ι : Type} [Finite ι] {X : ι → FRep k G}
    (h : ∀ i, (X i).IsContinuous) : (pi X).IsContinuous := by
  classical
  let := Fintype.ofFinite ι
  intro x f
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    h i (x i) (f.comp (LinearMap.single k (fun i => (X i).V) i))).congr ?_
  intro g
  let y : ∀ i, (X i).V := (pi X).ρ g x
  change ∑ i, f (Pi.single i (y i)) = f y
  rw [← map_sum, Finset.univ_sum_single]

theorem IsContinuous.copies (h : X.IsContinuous) (n : ℕ) :
    (X.copies n).IsContinuous :=
  isContinuous_pi fun _ ↦ h

theorem IsContinuous.tensor (hx : X.IsContinuous) (hy : Y.IsContinuous) :
    (X.tensor Y).IsContinuous := by
  intro z f
  change TensorProduct k X Y at z
  change TensorProduct k X Y →ₗ[k] k at f
  change Continuous fun g => f ((TensorProduct.map (X.ρ g) (Y.ρ g)) z)
  induction z with
  | add _ _ a b =>
    simp only [map_add]
    exact a.add b
  | tmul x y =>
    let b := finBasis k X
    refine (continuous_finsetSum Finset.univ fun i _ ↦ (hx x (b.coord i)).smul
      (hy y (f.comp (TensorProduct.mk k X Y (b i))))).congr ?_
    intro g
    change ∑ i, b.repr (X.ρ g x) i • f (TensorProduct.tmul k (b i) (Y.ρ g y)) =
      f ((TensorProduct.map (X.ρ g) (Y.ρ g)) _)
    simp only [TensorProduct.map_tmul, ← map_smul f, ← map_sum, TensorProduct.smul_tmul',
      ← TensorProduct.sum_tmul, Basis.sum_repr]

omit [IsTopologicalRing k] in
theorem IsContinuous.dual [ContinuousInv G] (h : X.IsContinuous) :
    X.dual.IsContinuous := by
  intro x f
  obtain ⟨y, rfl⟩ := (evalEquiv k X).surjective f
  exact (h y x).comp continuous_inv

theorem IsContinuous.linHom [ContinuousInv G] (hx : X.IsContinuous) (hy : Y.IsContinuous) :
    (X.linHom Y).IsContinuous := by
  have e : (X.dual.tensor Y).Iso (X.linHom Y) := ⟨.dualTensorHom _ _⟩
  exact e.isContinuous_iff.mp (hx.dual.tensor hy)

section BaseChange

variable {l : Type} [Field l] [TopologicalSpace l] [IsTopologicalRing l]

omit [TopologicalSpace k] [IsTopologicalRing k] in
private theorem isContinuous_baseChange_iff_coeff [Algebra k l]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k X) :
    (X.baseChange l).IsContinuous ↔
      ∀ i j, Continuous (fun g ↦ algebraMap k l (b.repr (X.ρ g (b j)) i)) := by
  rw [isContinuous_iff_matrix (X := X.baseChange l) (Algebra.TensorProduct.basis l b)]
  change Continuous (fun g ↦ LinearMap.toMatrix _ _ ((X.ρ g).baseChange l)) ↔ _
  simp_rw [LinearMap.toMatrix_baseChange, ← LinearMap.toMatrix_apply]
  exact ⟨fun h ↦ h.matrix_elem, fun h ↦ continuous_matrix h⟩

omit [IsTopologicalRing k] in
theorem IsContinuous.baseChange [Algebra k l]
    (h : X.IsContinuous) (hc : Continuous (algebraMap k l)) :
    (X.baseChange l).IsContinuous := by
  rw [isContinuous_baseChange_iff_coeff (finBasis k X)]
  exact fun i j ↦ hc.comp (h _ ((finBasis k X).coord i))

omit [IsTopologicalRing k] in
theorem IsContinuous.map (h : X.IsContinuous)
    (f : k →+* l) (hc : Continuous f) : (X.map f).IsContinuous :=
  letI := f.toAlgebra
  h.baseChange hc

theorem isContinuous_baseChange_iff [Algebra k l]
    (hc : Topology.IsInducing (algebraMap k l)) :
    (X.baseChange l).IsContinuous ↔ X.IsContinuous := by
  let b := finBasis k X
  rw [isContinuous_baseChange_iff_coeff b, isContinuous_iff_matrix_coeff b]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ hc.continuous_iff.symm

theorem isContinuous_map_iff {f : k →+* l} (hc : Topology.IsInducing f) :
    (X.map f).IsContinuous ↔ X.IsContinuous :=
  letI := f.toAlgebra
  isContinuous_baseChange_iff hc

end BaseChange

section Topology

omit [IsTopologicalRing k] in
theorem IsContinuous.orbit [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul k X]
    (h : X.IsContinuous) (x : X) : Continuous (fun g ↦ X.ρ g x) := by
  let b := finBasis k X
  refine (continuous_finsetSum Finset.univ fun i _ ↦ (h x (b.coord i)).smul
    (continuous_const (y := b i))).congr fun g ↦ ?_
  exact b.sum_repr _

variable [TopologicalSpace X] [IsModuleTopology k X]

theorem IsContinuous.action (h : X.IsContinuous) :
    Continuous (fun gx : G × X ↦ X.ρ gx.1 gx.2) := by
  have := IsModuleTopology.toContinuousAdd k X
  let b := finBasis k X
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    ((IsModuleTopology.continuous_of_linearMap (b.coord i)).comp continuous_snd).smul
      ((h.orbit (b i)).comp continuous_fst)).congr fun gx ↦ ?_
  change ∑ i, b.repr gx.2 i • X.ρ gx.1 (b i) = _
  simp_rw [← map_smul, ← map_sum, Basis.sum_repr]

theorem isContinuous_iff_action :
    X.IsContinuous ↔ Continuous (fun gx : G × X ↦ X.ρ gx.1 gx.2) :=
  ⟨IsContinuous.action, fun h _ f ↦
    (IsModuleTopology.continuous_of_linearMap f).comp
      (h.comp (continuous_id.prodMk continuous_const))⟩

end Topology

end OAI.NumberTheory.Langlands.FRep
