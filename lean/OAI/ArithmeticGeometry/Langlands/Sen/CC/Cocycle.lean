module

public import OAI.ArithmeticGeometry.Langlands.Sen.AlmostTrace
public import OAI.Analysis.Langlands.MNA.NA
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Matrix cocycles

Elementary tools on semilinear actions. Includes Hilbert 90 for
a finite index subgroup detected by the coefficient field.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open Analysis.Langlands

open scoped Matrix MNA

variable {G d : Type*} [Group G] [Fintype d] [DecidableEq d]

section
variable {R : Type*} [CommRing R] [MulSemiringAction G R]

scoped instance : MulSemiringAction G (Matrix d d R) where
  smul_one g := (MulSemiringAction.toRingHom _ R g).mapMatrix.map_one
  smul_mul g := (MulSemiringAction.toRingHom _ R g).mapMatrix.map_mul

omit [DecidableEq d] in
lemma smul_mulVec' (g : G) (x : Matrix d d R) (v : d → R) :
    g • (x *ᵥ v) = (g • x) *ᵥ (g • v) :=
  funext <| (MulSemiringAction.toRingHom _ R g).map_mulVec x v

omit [Fintype d] [DecidableEq d] in
lemma smul_matrix_smul (g : G) (a : R) (x : Matrix d d R) :
    g • (a • x) = (g • a) • (g • x) :=
  Matrix.ext fun _ _ ↦ smul_mul' ..

variable (G d R) in
structure Cocy where
  mat : G → Matrix d d R
  one : mat 1 = 1
  mul (g h : G) : mat (g*h) = mat g * g • mat h

namespace Cocy

variable (c : Cocy G d R)

def act (g : G) : Matrix d d R →+ Matrix d d R where
  toFun x := c.mat g * g • x
  map_zero' := by simp
  map_add' := by simp [mul_add]

theorem act_apply (g : G) (x) : c.act g x = c.mat g * g • x := rfl

theorem one_act (x) : c.act 1 x = x := by rw [act_apply, one, one_mul, one_smul]

theorem mul_act (g h : G) (x) : c.act (g*h) x = c.act g (c.act h x) := by
  rw [act_apply, act_apply, act_apply, mul, mul_smul, smul_mul', mul_assoc]

theorem act_smul (g : G) (a : R) (x) :
    c.act g (a • x) = (g • a) • c.act g x := by
  rw [act_apply, act_apply, smul_matrix_smul, mul_smul_comm]

theorem act_mul (g : G) (x y) :
    c.act g (x * y) = c.act g x * g • y := by
  rw [act_apply, act_apply, smul_mul', mul_assoc]

def vec (g : G) : (d → R) →+ (d → R) where
  toFun v := c.mat g *ᵥ (g • v)
  map_zero' := by simp
  map_add' := by simp [Matrix.mulVec_add]

theorem vec_apply (g : G) (v) : c.vec g v = c.mat g *ᵥ (g • v) := rfl

theorem col_act (g : G) (x) (i) : (c.act g x).col i = c.vec g (x.col i) := rfl

theorem one_vec (v) : c.vec 1 v = v := by rw [vec_apply, one, Matrix.one_mulVec, one_smul]

theorem mul_vec (g h : G) (v) : c.vec (g*h) v = c.vec g (c.vec h v) := by
  rw [vec_apply, vec_apply, vec_apply, mul, mul_smul, smul_mulVec', Matrix.mulVec_mulVec]

theorem vec_smul (g : G) (a : R) (v) :
    c.vec g (a • v) = (g • a) • c.vec g v := by
  have : g • (a • v) = (g • a) • (g • v) := funext fun _ ↦ smul_mul' ..
  rw [vec_apply, vec_apply, this, Matrix.mulVec_smul]

/-- Change of frame. -/
def gauge (x : (Matrix d d R)ˣ) : Cocy G d R where
  mat g := ↑x⁻¹ * c.act g x
  one := by rw [one_act, Units.inv_mul]
  mul g h := by
    rw [mul_act, mul_assoc, ← act_mul, Units.mul_inv_cancel_left]

theorem mul_gauge (x : (Matrix d d R)ˣ) (g) :
    x.val * (c.gauge x).mat g = c.act g x :=
  Units.mul_inv_cancel_left ..

theorem gauge_act (x : (Matrix d d R)ˣ) (g y) :
    x.val * (c.gauge x).act g y = c.act g (x.val * y) := by
  rw [act_apply, ← mul_assoc, mul_gauge, act_mul]

/-- Extend a representation on which G acts trivially on coefficients. -/
def extend {S : Type*} [CommRing S] (ρ : G →* Matrix d d S)
    (f : S →+* R) (hf : ∀ (g : G) a, g • f a = f a) :
    Cocy G d R where
  mat g := f.mapMatrix (ρ g)
  one := by rw [map_one, map_one]
  mul g h := by
    have he : g • f.mapMatrix (ρ h) = f.mapMatrix (ρ h) :=
      Matrix.ext fun _ _ ↦ hf g _
    rw [map_mul, map_mul, he]

end Cocy

end

section Hilbert90

variable {F : Type*} [Field F] [MulSemiringAction G F]

variable {U : Subgroup G} [Finite (G ⧸ U)]

/-- Semilinear descent by a detected subgroup (need not be normal). -/
lemma span_fixed {V : Type*} [AddCommGroup V] [Module F V]
    (hU : Detected F U)
    (a : G → V →+ V)
    (mul : ∀ g h x, a (g*h) x = a g (a h x))
    (semi : ∀ g (b : F) x, a g (b • x) = (g • b) • a g x)
    (x : V) (hx : ∀ g ∈ U, a g x = x) :
    x ∈ Submodule.span F {v | ∀ g, a g v = v} := by
  let := Fintype.ofFinite (G ⧸ U)
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro f hf
  let e : G ⧸ U := (1:G)
  have he : e.out ∈ U := by
    have := QuotientGroup.eq.mp (show ((1:G) : G ⧸ U) = e.out from e.out_eq'.symm)
    simpa using this
  rw [← hx _ he]
  refine hU.indep (fun i ↦ f (a i.out x)) ?_ e
  intro b hb
  have hav : f (∑ i : G ⧸ U, a i.out (b • x)) = 0 := by
    apply (Submodule.mem_dualAnnihilator f).mp hf
    refine Submodule.subset_span (fun g ↦ ?_)
    rw [map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun i ↦ ?_)
    obtain ⟨h, hh, eq⟩ := Tate.coset_shift U g i
    rw [← mul, eq, mul, semi h, hx _ hh, hb _ hh]
    rfl
  simpa only [map_sum, semi, map_smul, smul_eq_mul, mul_comm] using hav

open Module

lemma Cocy.h90 (c : Cocy G d F) (hU : Detected F U)
    (h : ∀ g ∈ U, c.mat g = 1) :
    ∃ P : (Matrix d d F)ˣ, ∀ g, c.act g P = P := by
  let e := Pi.basisFun F d
  have hs : ⊤ ≤ Submodule.span F {v | ∀ g, c.vec g v = v} := by
    rw [← e.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine span_fixed hU c.vec c.mul_vec c.vec_smul _ (fun g hg ↦ ?_)
    rw [c.vec_apply, h g hg, Matrix.one_mulVec]
    ext j
    simp [e, Pi.single_apply, apply_ite (g • ·)]
  let b := (Basis.ofSpan hs).reindex ((Basis.ofSpan hs).indexEquiv e)
  have hb (i : d) : ∀ g, c.vec g (b i) = b i :=
    Basis.ofSpan_subset hs ⟨_, (Basis.reindex_apply ..).symm⟩
  let P := e.toMatrix b
  have hu : IsUnit P := P.isUnit_iff_isUnit_det.mpr (e.isUnit_det b)
  have hcol (i : d) : P.col i = b i := by
    ext j
    simp [P, e, Matrix.col, Basis.toMatrix_apply]
  refine ⟨hu.unit, fun g ↦ Matrix.ext fun j i ↦ ?_⟩
  change (c.act g P).col i j = P.col i j
  rw [c.col_act, hcol, hb]

end Hilbert90

section

variable {R : Type*} [NormedCommRing R] [MulSemiringAction G R]

omit [DecidableEq d] in
lemma norm_mat_smul [IsIsometricSMul G R] (g : G) (x : Matrix d d R) :
    ‖g • x‖ = ‖x‖ := by
  have h (a : G) (y : Matrix d d R) : ‖a • y‖ ≤ ‖y‖ :=
    MNA.norm_map_le y (f := (a • ·)) (fun r ↦ (Tate.norm_act a r).le)
  exact le_antisymm (h g x) (by simpa using h g⁻¹ (g • x))

variable [IsUltrametricDist R]

lemma Cocy.norm_act [IsIsometricSMul G R] (c : Cocy G d R)
    (hc : ∀ g, ‖c.mat g‖ ≤ 1) (g) (x) :
    ‖c.act g x‖ = ‖x‖ := by
  have h (a : G) (y) : ‖c.act a y‖ ≤ ‖y‖ := by
    rw [c.act_apply]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_mat_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc a)
  apply le_antisymm (h g x)
  simpa only [← c.mul_act, inv_mul_cancel, c.one_act] using h g⁻¹ (c.act g x)

variable [TopologicalSpace G] [ContinuousSMul G R]

omit [IsUltrametricDist R] in
lemma Cocy.cont_act (c : Cocy G d R)
    (hc : Continuous c.mat) (x) :
    Continuous fun g ↦ c.act g x := by
  simp_rw [c.act_apply]
  exact hc.mul <| continuous_matrix (fun i j ↦ continuous_id.smul continuous_const)

omit [IsUltrametricDist R] in
lemma Cocy.cont_gauge (c : Cocy G d R)
    (hc : Continuous c.mat) (x) :
    Continuous (c.gauge x).mat :=
  continuous_const.mul (c.cont_act hc x)

open IsUltrametricDist

/-- Upgrade an approximate invariant frame via almost trace. -/
lemma Cocy.upgrade [CompleteSpace R] [IsIsometricSMul G R]
    (c : Cocy G d R) (hc : Continuous c.mat) (hn : ∀ g, ‖c.mat g‖ ≤ 1)
    {B : ℝ} (hB : 0 < B) (H : AlmostTrace G R B)
    (x y : Matrix d d R) (hi : ‖x*y - 1‖ < 1)
    {r : ℝ} (hx : ∀ g, ‖c.act g x - x‖ ≤ r) (hy : B * r * ‖y‖ < 1) :
    ∃ P : (Matrix d d R)ˣ, ∀ g, c.act g P = P := by
  have co (g h : G) : c.act (g*h) x - x = c.act g x - x + c.act g (c.act h x - x) := by
    rw [c.mul_act, map_sub]
    abel
  obtain ⟨z, hz, he⟩ := H.solve hB c.act c.mul_act c.act_smul (c.norm_act hn)
    (c.cont_act hc) ((c.cont_act hc x).sub continuous_const) co hx
  have hlt : ‖1 - (x-z)*y‖ < 1 := by
    rw [sub_mul, sub_sub_eq_add_sub, add_sub_right_comm]
    refine (norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
    · rwa [norm_sub_rev]
    · exact (norm_mul_le ..).trans_lt
        ((mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans_lt hy)
  have hu : IsUnit ((x-z)*y) := by simpa using isUnit_one_sub_of_norm_lt_one hlt
  refine ⟨(IsUnit.mul_iff.mp hu).1.unit, fun g ↦ ?_⟩
  change c.act g (x-z) = x-z
  rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
  exact he g

end

end OAI.ArithmeticGeometry.Langlands.Sen.CC
