module

public import OAI.NumberTheory.Langlands.LieAlg.LieExp
import OAI.NumberTheory.Langlands.MatLie.Realization
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Functoriality of Lie algebras

A continuous homomorphism of linear Lie groups induces a Lie algebra homomorphism.
We argue via the tangent space to the graph.
-/

open Filter Topology

public section
namespace OAI.NumberTheory.Langlands.LieAlg

open MatLie
open scoped Analysis.Langlands.Frobenius

variable {G H K : Type*} [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsMatrixLie G] [IsMatrixLie H] [IsMatrixLie K]

attribute [local instance 100] LieRing.ofAssociativeRing

lemma exists_lift {A V : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] [LieRing V] [LieAlgebra ℝ V]
    (j : V →ₗ⁅ℝ⁆ A) (hj : Function.Injective j) (f : G →ₜ* A)
    (h : ∀ x : LieAlg G, ∃ y : V,
      ∀ t : ℝ, f (exp (t • x)) = NormedSpace.exp (t • j y)) :
    ∃ D : LieAlg G →ₗ⁅ℝ⁆ V, ∀ x, f (exp x) = NormedSpace.exp (j (D x)) := by
  choose d hd using h
  let R := realization G
  let E := R.toEmb.lin.graph f
  have iff (x : LieAlg G) (y : V) : E.Flow (R.d x, j y) ↔
      ∀ t : ℝ, f (exp (t • x)) = NormedSpace.exp (t • j y) :=
    R.toEmb.lin.flow_graph f (fun t ↦ exp (t • x)) (fun t ↦ R.exp_eq_smul t x)
  have rel x : E.Flow (R.d x, j (d x)) := (iff x _).mpr (hd x)
  have uniq x y (h : E.Flow (R.d x, j y)) : d x = y :=
    hj (curve_injective fun t ↦ (hd x t).symm.trans ((iff x y).mp h t))
  let D : LieAlg G →ₗ⁅ℝ⁆ V :=
    { toFun := d
      map_add' x y := by
        apply uniq
        rw [map_add, map_add]
        exact E.flow_add (rel x) (rel y)
      map_smul' t x := by
        apply uniq
        simp only [RingHom.id_apply, map_smul]
        exact E.flow_smul (rel x) _
      map_lie' {x y} := by
        apply uniq
        rw [R.d.map_lie, j.map_lie]
        have hb := E.flow_bracket (rel x) (rel y)
        simp only [Prod.mk_mul_mk, Prod.mk_sub_mk] at hb
        exact hb }
  exact ⟨D, fun x ↦ by simpa using! hd x 1⟩

lemma exp_map (f : G →ₜ* H) (X : LieAlg G) : exp (map f X) = f (exp X) := by
  refine Classical.epsilon_spec (p := fun D : LieAlg G →ₗ⁅ℝ⁆ LieAlg H ↦
    ∀ x, exp (D x) = f (exp x)) ?_ X
  let R := realization H
  let r : H →ₜ* R.toEmb.Mat := ⟨R.ρ, R.embedding.continuous⟩
  obtain ⟨D, h⟩ := exists_lift R.d R.inj (r.comp f) (by
    intro x
    obtain ⟨y, e⟩ := exists_exp_smul (f.comp (expParam x))
    refine ⟨y, fun t ↦ ?_⟩
    exact (congrArg R.ρ (e t)).trans (R.exp_eq_smul t y))
  exact ⟨D, fun x ↦ R.embedding.injective ((R.exp_eq _).trans (h x).symm)⟩

set_option linter.unusedSectionVars false in
lemma continuous_map (f : G →ₜ* H) : Continuous (map f) :=
  (map f).toLinearMap.continuous_of_finiteDimensional

lemma eventually_log_map (f : G →ₜ* H) :
    ∀ᶠ g in 𝓝 1, log (f g) = map f (log g) := by
  have h : Tendsto (map f) (𝓝 0) (𝓝 0) := by simpa using (continuous_map f).tendsto 0
  filter_upwards [eventually_exp_log, (h.comp tendsto_log).eventually eventually_log_exp]
    with g he hl
  simpa [Function.comp_apply, exp_map, he] using hl

lemma map_comp (f : H →ₜ* K) (g : G →ₜ* H) :
    map (f.comp g) = (map f).comp (map g) := by
  ext x
  apply eq_of_exp_smul
  intro t
  change exp (t • map _ _) = exp (t • map f (map g x))
  rw [← map_smul, ← map_smul, ← map_smul, exp_map, exp_map, exp_map]
  rfl

lemma map_id : map (ContinuousMonoidHom.id G) = LieHom.id := by
  ext x
  apply eq_of_exp_smul
  intro t
  rw [← map_smul, exp_map]
  rfl

lemma map_injective (f : G →ₜ* H) (h : Function.Injective f) :
    Function.Injective (map f) := by
  intro x y e
  exact eq_of_exp_smul fun _ ↦ h (by rw [← exp_map, ← exp_map, map_smul, map_smul, e])

lemma map_surjective_of_open (f : G →ₜ* H) (h : IsOpenMap f) :
    Function.Surjective (map f) := by
  have he : ∀ᶠ y in 𝓝 0, y ∈ Set.range (map f) := by
    rw [← map_nhds_log, ← map_one f, ← h.map_nhds_eq f.continuous.continuousAt,
      eventually_map, eventually_map]
    filter_upwards [eventually_log_map f] with g hg
    exact ⟨_, hg.symm⟩
  intro y
  have h' : Tendsto (fun t : ℝ ↦ t • y) (𝓝[≠] 0) (𝓝 0) := by
    simpa using! tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.smul (continuous_const (y := y))).tendsto (0 : ℝ))
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, ht, x, hx⟩ := (hn.and (h'.eventually he)).exists
  exact ⟨t⁻¹ • x, by rw [map_smul, hx, inv_smul_smul₀ ht]⟩

lemma map_surjective (f : G →ₜ* H) (h : Function.Surjective f) :
    Function.Surjective (map f) :=
  map_surjective_of_open f (f.toMonoidHom.isOpenMap_of_sigmaCompact h f.continuous)

lemma exp_Ad (g : G) (X : LieAlg G) :
    exp (Ad g X) = g * exp X * g⁻¹ := by
  refine Classical.epsilon_spec (p := fun D : LieAlg G ≃ₗ⁅ℝ⁆ LieAlg G ↦
    ∀ x, exp (D x) = g * exp x * g⁻¹) ?_ X
  let f : G →ₜ* G :=
    ⟨(MulAut.conj g).toMonoidHom, (continuous_const.mul continuous_id).mul continuous_const⟩
  exact ⟨LieEquiv.ofBijective (map f)
    ⟨map_injective f (MulAut.conj g).injective, map_surjective f (MulAut.conj g).surjective⟩,
    exp_map f⟩

@[simp] lemma Ad_one (X : LieAlg G) : Ad 1 X = X := by
  apply eq_of_exp_smul
  intro t
  rw [← map_smul, exp_Ad]; simp

lemma Ad_mul (g h : G) (X : LieAlg G) : Ad (g * h) X = Ad g (Ad h X) := by
  apply eq_of_exp_smul
  intro t
  rw [← map_smul, ← map_smul, ← map_smul, exp_Ad, exp_Ad, exp_Ad]
  simp [mul_assoc]

lemma Ad_inv (g : G) : Ad (g⁻¹) = (Ad g).symm := by
  ext x
  apply (Ad g).injective
  change Ad g _ = Ad g _
  rw [← Ad_mul, mul_inv_cancel, Ad_one, LieEquiv.apply_symm_apply]

lemma map_Ad (f : G →ₜ* H) (g : G) (X : LieAlg G) :
    map f (Ad g X) = Ad (f g) (map f X) := by
  apply eq_of_exp_smul
  intro t
  rw [← map_smul, ← map_smul, ← map_smul, ← map_smul,
    exp_map, exp_Ad, exp_Ad, exp_map, map_mul, map_mul, map_inv]

lemma differential_Ad {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] (f : G →* A) (D : LieAlg G →ₗ⁅ℝ⁆ A)
    (h : ∀ x, f (exp x) = NormedSpace.exp (D x)) (g : G) (x : LieAlg G) :
    D (Ad g x) = f g * D x * f g⁻¹ := by
  apply curve_injective
  intro t
  rw [exp_smul_conj, ← map_smul, ← map_smul, ← h, exp_Ad, map_mul, map_mul, h, map_smul]

lemma _root_.OAI.NumberTheory.Langlands.MatLie.Realization.d_Ad (R : Realization (exp (G := G)))
    (g : G) (x : LieAlg G) :
    R.d (Ad g x) = R.ρ g * R.d x * R.ρ g⁻¹ :=
  differential_Ad R.ρ R.d R.exp_eq _ _

lemma continuous_Ad :
    Continuous (fun p : G × LieAlg G ↦ Ad p.1 p.2) := by
  let R := realization G
  apply R.embedding_d.isInducing.continuous_iff.mpr
  simp only [Function.comp_def, R.d_Ad]
  exact ((R.embedding.continuous.comp continuous_fst).mul
    (R.continuous_d.comp continuous_snd)).mul (R.embedding.continuous.comp continuous_fst.inv)

lemma hasDerivAt_Ad_exp (X Y : LieAlg G) :
    HasDerivAt (fun t : ℝ ↦ Ad (exp (t • X)) Y) ⁅X, Y⁆ 0 := by
  let R := realization G
  let f (t : ℝ) := Ad (exp (t • X)) Y
  have hd : HasDerivAt (R.d ∘ f) (R.d ⁅X, Y⁆) 0 := by
    simp only [Function.comp_def, f, R.d_Ad, ← exp_neg, R.exp_eq, map_smul, map_neg, R.d.map_lie]
    simpa only [smul_neg] using! hasDerivAt_conj (R.d X) (R.d Y)
  obtain ⟨P, e⟩ := R.exists_left
  simpa only [Function.comp_def, e] using! (P.hasFDerivAt.comp_hasDerivAt 0 hd)

lemma Ad_exp_of_commute {X Y : LieAlg G} (h : ⁅X,Y⁆ = 0) :
    Ad (exp X) Y = Y := by
  apply eq_of_exp_smul
  intro t
  have h' : ⁅Y, X⁆ = 0 := by rw [← lie_skew, h, neg_zero]
  rw [← map_smul, exp_Ad, ← exp_add_of_commute (by simp [h]), add_comm,
    exp_add_of_commute (by simp [h']), mul_inv_cancel_right]

end OAI.NumberTheory.Langlands.LieAlg
