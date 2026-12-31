module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Ink.Ink

/-!
# Rational choice of auxiliary covariance

Paper 9 §42. For normalized post-heating main covariance Q,
the trick of averaging two graphs with opposite signs can aim
at Q⁻¹ by a rational choice of auxiliary covariance.

This file gives diagonalization algebra and the needed germ of
these rational parameters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Graph

open Probability.Langlands

open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius ComplexOrder Topology
open Filter Ink

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def RealDiag (F : (ι → ℝ) →ₐ[ℝ] Mat ι) :=
  ∀ q, (F q).PosDef ↔ ∀ i, 0 < q i

lemma dial (Q : Cov.Point ι) : ∃ F q, RealDiag F ∧ Q.val = F q := by
  obtain ⟨G,t,k,rfl⟩ := Cov.spectral Q
  let U : Mat ι := G
  have hu : U * Uᴴ = 1 := by simpa using congrArg Cov.Point.val k
  let D (q : ι → ℝ) := Matrix.diagonal (fun i => (q i : ℂ))
  have ds (a : ℝ) q : D (a • q) = a • D q := by
    ext i j; simp [D, Matrix.diagonal_apply, Complex.real_smul]
  have da q r : D (q + r) = D q + D r := by
    ext i j; by_cases i = j <;> simp [D, *]
  let f : (ι → ℝ) →ₗ[ℝ] Mat ι :=
    { toFun := fun q => U * D q * Uᴴ
      map_add' := by intros; rw [da, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; rw [ds, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have one : f 1 = 1 := by simpa [f,D] using hu
  have mul q r : f (q*r) = f q * f r := by
    have e : D (q*r) = D q * D r := by simp [D, Matrix.diagonal_mul_diagonal]
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, e, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, mul_eq_one_comm.mp hu, Matrix.one_mul]
  refine ⟨AlgHom.ofLinearMap f one mul, _, fun q => ?_, rfl⟩
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff G.isUnit).trans
    (Matrix.posDef_diagonal_iff.trans (forall_congr' fun i => by simp))

lemma map_invr (F : (ι → ℝ) →ₐ[ℝ] Mat ι) {q} (h : ∀ i, 0 < q i) :
    (F q)⁻¹ = F q⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, show q*q⁻¹ = 1 from funext fun i => mul_inv_cancel₀ (h i).ne', map_one]

structure Small (l u : ℝ) : Prop where
  pos : 0 < u
  bound : u < 1
  denom : 0 < l^2*u^4 - 1
  big : 1 < l

def aux (l u : ℝ) := l * u * (1-u^4) * (l^2*u^4 - 1)⁻¹

lemma Small.aux_pos {l u} (h : Small l u) : 0 < aux l u :=
  mul_pos (mul_pos (mul_pos (zero_lt_one.trans h.big) h.pos)
    (sub_pos.mpr (pow_lt_one₀ h.pos.le h.bound (by decide)))) (inv_pos.mpr h.denom)

def den (l : ℝ) (Q : Mat ι) := (l^2) • Q^4 - 1

structure Target (l : ℝ) (Q : Cov.Point ι) : Prop where
  big : 1 < l
  strict : (1-Q.val).PosDef
  large : (den l Q.val).PosDef

def coolant (l : ℝ) (Q : Mat ι) :=
  ((l • Q) * (1 - Q^4)) * (den l Q)⁻¹

def D (l : ℝ) (Q : Cov.Point ι) := point (coolant l Q.val)
def R (l : ℝ) (Q : Cov.Point ι) := point ((l • Q.val^2) * (D l Q).val)

variable {l : ℝ} {Q : Cov.Point ι}

structure Board (l : ℝ) (Q : Cov.Point ι) where
  F : (ι → ℝ) →ₐ[ℝ] Mat ι
  q : ι → ℝ
  spec : RealDiag F
  e : Q.val = F q
  small (i) : Small l (q i)

lemma den_eq (F : (ι → ℝ) →ₐ[ℝ] Mat ι) (q : ι → ℝ) :
    den l (F q) = F ((l^2) • q^4 - 1) := by
  rw [map_sub, map_smul, map_pow, map_one]; rfl

lemma Target.board (h : Target l Q) : Nonempty (Board l Q) := by
  obtain ⟨F,q,spec,e⟩ := dial Q
  have a := Q.posDef
  have b := h.strict
  have c := h.large
  rw [e] at a b c
  rw [den_eq] at c
  rw [← map_one F, ← map_sub] at b
  exact ⟨⟨F,q,spec,e, fun i => ⟨(spec _).mp a i, sub_pos.mp ((spec _).mp b i),
    (spec _).mp c i, h.big⟩⟩⟩

namespace Board

variable (b : Board l Q)

def d : ι → ℝ := fun i => aux l (b.q i)
def r : ι → ℝ := (l • b.q^2) * b.d

lemma dq (i) : 0 < b.q i := (b.small i).pos
lemma dd (i) : 0 < b.d i := (b.small i).aux_pos
lemma dr (i) : 0 < b.r i :=
  mul_pos (mul_pos (zero_lt_one.trans (b.small i).big) (sq_pos_of_pos (b.dq i))) (b.dd i)

lemma coolant_eq : coolant l Q.val = b.F b.d := by
  change coolant l Q.val =
    b.F ((l • b.q) * (1-b.q^4) * ((l^2) • b.q^4 - 1)⁻¹)
  rw [coolant, b.e, den_eq, map_invr b.F (q := (l^2) • b.q^4-1) (fun i => (b.small i).denom),
    map_mul, map_mul, map_smul, map_sub, map_one, map_pow]

include b
lemma coolant_pos : (coolant l Q.val).PosDef := b.coolant_eq.symm ▸ (b.spec _).mpr b.dd

lemma d_val : (D l Q).val = b.F b.d := (point_val b.coolant_pos).trans b.coolant_eq

lemma byproduct : (l • Q.val^2) * (D l Q).val = b.F b.r := by
  rw [r, map_mul, map_smul, map_pow, b.d_val, b.e]

lemma byproduct_pos : ((l • Q.val^2) * (D l Q).val).PosDef :=
  b.byproduct.symm ▸ (b.spec _).mpr b.dr

lemma r_val : (R l Q).val = b.F b.r :=
  (point_val b.byproduct_pos).trans b.byproduct

end Board

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {f : E → Cov.Point ι}

lemma ink (h : Target l (f x)) (hf : InkAt x f) :
    InkAt x (fun y => D l (f y)) ∧ InkAt x (fun y => R l (f y)) := by
  obtain ⟨b⟩ := h.board
  have hf : ContDiffAt ℝ 1 (fun y => (f y).val) x := hf
  have di : ContDiffAt ℝ 1 (fun y => (den l (f y).val)⁻¹) x :=
    Ink.inv (by unfold Cg den; fun_prop) h.large.isUnit
  have k : Cg x (fun y => coolant l (f y).val) := by unfold Cg coolant; fun_prop
  have hd : ContDiffAt ℝ 1 (fun y => (D l (f y)).val) x := point_smooth k b.coolant_pos
  exact ⟨hd, point_smooth (a := fun y => (l • (f y).val ^ 2) * (D l (f y)).val)
    (by unfold Cg; fun_prop) b.byproduct_pos⟩

lemma target (hf : InkAt x f) (hq : (1 - (f x).val).PosDef) :
    ∃ l, ∀ᶠ y in 𝓝 x, Target l (f y) := by
  have h : ∀ᶠ l in atTop, (den l (f x).val).PosDef := by
    obtain ⟨F,q,s,e⟩ := dial (f x)
    have p : ∀ i, 0 < q i := (s q).mp (e ▸ (f x).posDef)
    suffices g : ∀ᶠ l : ℝ in atTop, ∀ i, 0 < l^2 * q i^4 - 1 by
      filter_upwards [g] with l h
      rw [e, den_eq]
      exact (s _).mpr h
    refine eventually_all.mpr fun i => ?_
    change ∀ᶠ l : ℝ in atTop, 0 < l^2 * q i^4 - 1
    filter_upwards [((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const
      (pow_pos (p i) 4)).eventually (eventually_gt_atTop 1)] with l h using sub_pos.mpr h
  obtain ⟨l,hl,h⟩ := ((eventually_gt_atTop 1).and h).exists
  refine ⟨l, ?_⟩
  have c : ContinuousAt (fun y => den l (f y).val) x :=
    by unfold den; have := hf.continuousAt; fun_prop
  filter_upwards [eventually_posDef c h,
    eventually_posDef (continuousAt_const.sub hf.continuousAt) hq] with y u v
  have p := (f y).posDef.isHermitian
  exact ⟨hl, v (Matrix.isHermitian_one.sub p),
    u (((p.pow _).smul (.all _)).sub Matrix.isHermitian_one)⟩

end OAI.NumberTheory.Langlands.BlochKato.SR.Graph
