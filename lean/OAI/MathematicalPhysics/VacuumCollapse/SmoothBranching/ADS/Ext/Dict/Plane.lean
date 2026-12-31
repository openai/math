module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PlainSimp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Plane identities for physical prescription

Part of `ActorTheory`. The plane limit calculations at the heart
of stress matching (ADS bchirp). We will apply this algebra to
a ring of waveforms, with just one derivation, the ruling derivative.
Coordinate order (U,Y₁,Y₂,s).

In this geometry the neutral metric variations can prescribe the trace
and lateral stresses by quadratures only. We derive the identities using
the action and currents, to keep the calculations short and transparent.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Plane

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped PlainSimp TensorRing.Gen

open EE SW.Rosen
open scoped Matrix

/-! ## Block algebra -/

abbrev Vec (n : ℕ) (R : Type) := Fin n → R
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

variable {R : Type}

def Y (i : Fin 2) : Fin 4 := i.succ.castSucc

lemma blocks (i : Fin 4) :
    i = 0 ∨ (∃ a, i = Y a) ∨ i = 3 := by
  fin_cases i
  · exact .inl rfl
  · exact .inr (.inl ⟨0,rfl⟩)
  · exact .inr (.inl ⟨1,rfl⟩)
  · exact .inr (.inr rfl)

lemma split_sum [AddCommMonoid R] (f : Fin 4 → R) :
    ∑ i, f i = f 0 + (∑ i, f (Y i)) + f 3 := by
  rw [Fin.sum_univ_four, Fin.sum_univ_two, ← add_assoc]
  rfl

@[simp] lemma Y_ne (i : Fin 2) : Y i ≠ 3 := by fin_cases i <;> decide
@[simp] lemma Y_ne_zero (i : Fin 2) : Y i ≠ 0 := by fin_cases i <;> decide
@[simp] lemma ne_Y (i : Fin 2) : 3 ≠ Y i := (Y_ne i).symm
@[simp] lemma zero_ne_Y (i : Fin 2) : 0 ≠ Y i := (Y_ne_zero i).symm
@[simp] lemma Y_inj (i j : Fin 2) : Y i = Y j ↔ i = j := by simp [Y]

@[simp] lemma vec_zero (a : R) (b : Vec 2 R) (c : R) :
    vec a b c 0 = a := rfl

@[simp] lemma vec_Y (a : R) (b : Vec 2 R) (c : R) (i) :
    vec a b c (Y i) = b i := by fin_cases i <;> rfl

@[simp] lemma vec_three (a : R) (b : Vec 2 R) (c : R) :
    vec a b c 3 = c := rfl

variable [CommRing R]

@[simp] lemma metric_zero (A : Mat 2 R) :
    metric A 0 = vec 0 0 (-1) := rfl

@[simp] lemma metric_Y (A : Mat 2 R) (i) :
    metric A (Y i) = vec 0 (A i) 0 := by fin_cases i <;> rfl

@[simp] lemma metric_three (A : Mat 2 R) :
    metric A 3 = vec (-1) 0 0 := rfl

def scr (A : Mat 4 R) : Mat 2 R := Matrix.of fun i j => A (Y i) (Y j)

lemma symm_metric {A : Mat 2 R} (h : A.IsSymm) :
    (metric A).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rcases blocks i with rfl|⟨i,rfl⟩|rfl <;>
    rcases blocks j with rfl|⟨j,rfl⟩|rfl <;> simp [h.apply]

lemma metric_mul {A B : Mat 2 R} (h : A * B = 1) :
    metric A * metric B = 1 := by
  ext i j
  rw [Matrix.mul_apply, split_sum]
  rcases blocks i with rfl|⟨i,rfl⟩|rfl <;>
    rcases blocks j with rfl|⟨j,rfl⟩|rfl <;> simp [Matrix.one_apply]
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun M : Mat 2 R => M i j) h

lemma det_metric (A : Mat 2 R) : (metric A).det = -A.det := by
  rw [Matrix.det_succ_row_zero, split_sum]
  simp
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  change (-1)^3 * (0 * A 1 0 * 0 - 0 * A 1 1 * 0 -
    A 0 0 * 0 * 0 + A 0 0 * A 1 1 * (-1) +
    A 0 1 * 0 * 0 - A 0 1 * A 1 0 * (-1)) = _
  ring

lemma pair_metric (G : Mat 2 R) (T : Mat 4 R) :
    pair (metric G) T = pair G (scr T) - T 0 3 - T 3 0 := by
  simp [pair, split_sum, scr]; ring

variable [Algebra ℚ R]

/-- Derivatives in the ruling variable only. -/
def coord (δ : Derivation ℚ R R) : CoordD (Fin 4) R where
  der i := if i = 3 then δ else 0
  commute i j x := by split_ifs <;> simp

/-- Rosen geometry in an algebra. -/
structure Sky (R : Type) [CommRing R] [Algebra ℚ R] where
  γ : Mat 2 R
  G : Mat 2 R
  ν : R
  δ : Derivation ℚ R R
  symm : γ.IsSymm
  inverse : γ * G = 1
  volume : ν ^ 2 = γ.det

namespace Sky

variable (b : Sky R)

def m : Mat 4 R := metric b.γ
def u : Mat 4 R := metric b.G
def D := coord b.δ

lemma inv : b.m⁻¹ = b.u :=
  Matrix.inv_eq_right_inv (metric_mul b.inverse)

lemma isMetric : IsMetric b.m :=
  ⟨symm_metric b.symm,
   Matrix.isUnit_det_of_right_inverse (metric_mul b.inverse)⟩

lemma isVolume : b.D.IsVolume b.m b.ν :=
  b.D.isVolume_of_sq_neg b.isMetric
    (by rw [m, det_metric, neg_neg, b.volume])

lemma symm_G : b.G.IsSymm := by
  rw [← Matrix.inv_eq_right_inv b.inverse]
  exact b.symm.inv

lemma symm_m : b.m.IsSymm := b.isMetric.isSymm
lemma symm_u : b.u.IsSymm := symm_metric b.symm_G

lemma mul_u (i j) : ∑ k, b.m i k * b.u k j = if i = j then 1 else 0 := by
  rw [← b.inv]; exact b.isMetric.mul_inv' i j

lemma D_apply (i) (f : R) : b.D i f = if i = 3 then b.δ f else 0 := by
  change (if i = 3 then b.δ else 0) f = _
  split <;> rfl

lemma div_eq (X : Vec 4 R) : b.D.div X = b.δ (X 3) := by
  simp [CoordD.div, D_apply]

/-! ## Readouts

The debt is a 1D combination of differentiated parallel stresses
and trace. In the plane geometry it is exactly the (lowered)
density divergence. Its definition is chosen to be particularly
accessible to command waveforms.
-/

def τ (S : Mat 4 R) : R :=
  pair b.u S

def turn (S : Mat 4 R) : Mat 2 R :=
  (scr S).map b.δ

def debt (S : Mat 4 R) : Vec 4 R :=
  fun i => if i = 3 then half * (b.δ (b.τ S) - pair b.G (b.turn S))
    else -b.δ (S 0 i)

def stress (T : Mat 4 R) : Mat 4 R := b.m * T * b.m

lemma stress_symm {T : Mat 4 R} (h : T.IsSymm) : (b.stress T).IsSymm := by
  rw [Matrix.IsSymm, stress, Matrix.transpose_mul, Matrix.transpose_mul,
    b.symm_m.eq, h.eq, mul_assoc]

lemma τ_stress (T : Mat 4 R) :
    b.τ (b.stress T) = pair b.m T := by
  simp only [τ, stress, pair, Matrix.mul_apply]
  tensor_ring over ℚ [b.mul_u, b.symm_u.apply, b.symm_m.apply]

lemma un_stress (T : Mat 4 R) : b.u * b.stress T * b.u = T := by
  have e : b.m * b.u = 1 := metric_mul b.inverse
  unfold stress
  rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.mp e, one_mul, mul_assoc, e, mul_one]

private lemma deriv_stress (T : Mat 4 R) :
    pair b.u ((b.stress T).map b.δ) =
      b.δ (pair b.m T) + pair T (b.m.map b.δ) := by
  plain simp only [pair, Matrix.map_apply, stress, Matrix.mul_apply, map_sum,
    Derivation.leibniz, smul_eq_mul]
  tensor_ring over ℚ [b.mul_u, b.symm_u.apply, b.symm_m.apply,
    fun i j => congrArg b.δ (b.symm_m.apply i j)]

end Sky

def basis (j : Fin 4) : Vec 4 R := fun i => if i = j then 1 else 0

lemma D_basis (D : CoordD (Fin 4) R) (i j k) : D i (basis j k) = 0 := by
  unfold basis; split <;> simp

lemma lie_basis (D : CoordD (Fin 4) R) (m : Mat 4 R) (j) :
    D.lieCov (basis j) m = D.dm m j := by
  ext i k
  simp only [CoordD.lieCov, lieCov, Matrix.of_apply, CoordD.dv, D_basis]
  simp [basis]

omit [Algebra ℚ R] in
lemma mul_basis (m : Mat 4 R) (i j) :
    (m *ᵥ basis j) i = m i j := by
  simp [Matrix.mulVec, basis, dotProduct]

namespace Sky

variable (b : Sky R)

private lemma flux (T : Mat 4 R) (i) :
    (T *ᵥ (b.m *ᵥ basis i)) 3 = -b.stress T 0 i := by
  rw [Matrix.mulVec_mulVec, mul_basis, stress, mul_assoc]
  conv_rhs => rw [Matrix.mul_apply]
  simp [m, split_sum]

lemma debt_stress [EE.Theory] {T : Mat 4 R} (ht : T.IsSymm) :
    b.debt (b.stress T) = b.m *ᵥ b.D.divDen b.m T := by
  funext i
  have eq := (b.D.facts b.isMetric).pair_lieCov ht (basis i)
  have e : ∀ v, v ⬝ᵥ (b.m *ᵥ basis i) = (b.m *ᵥ v) i := fun v => by
    change ∑ k, v k * _ = ∑ k, _ * v k
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_basis, b.symm_m.apply, mul_comm]
  rw [lie_basis, div_eq, flux, map_neg, e] at eq
  apply EE.isUnit_two.mul_right_inj.mp
  unfold debt
  split
  · next h =>
      subst i
      have em : b.D.dm b.m 3 = b.m.map b.δ := by
        ext; simp [CoordD.dm, D_apply]
      rw [em] at eq
      have d := b.deriv_stress T
      rw [u, pair_metric, Matrix.map_apply, Matrix.map_apply,
        (b.stress_symm ht).apply 0 3, eq] at d
      rw [τ_stress, ← mul_assoc, two_mul_half, one_mul]
      have he : scr ((b.stress T).map b.δ) = b.turn (b.stress T) := rfl
      rw [he] at d
      exact (show ∀ {A B C D : R}, A-C-C=B+2*(-C-D) → B-A=2*D from by
        intro A B C D h
        have g : A = B+2*(-C-D)+C+C :=
          (sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp h))
        rw [g]; ring) d
  · next h =>
      have em : b.D.dm b.m i = 0 := by
        ext; simp [CoordD.dm, D_apply, h]
      rw [em, pair_zero] at eq
      rw [mul_sub] at eq
      exact sub_eq_zero.mp eq.symm

/-! ## Trace response

Action boundary identity: the metric UU entry controls the trace
by two ruling derivatives.
-/

end Sky

private lemma pair_density (D : CoordD (Fin 4) R)
    {g : Mat 4 R} (hg : IsMetric g) (μ) :
    pair g (D.density 0 μ g) = D.lagr 0 μ g := by
  plain simp only [CoordD.density, density, raise, Matrix.mul_apply, pair,
    Matrix.smul_apply, smul_eq_mul, einstein, Matrix.add_apply, scalar,
    CoordD.lagr, lagr, half]
  tensor_ring over ℚ [hg.mul_inv', hg.isSymm.apply, hg.inv_isSymm.apply]

private lemma vary_lagr (D : CoordD (Fin 4) R)
    {g : Mat 4 R} (hg : IsMetric g) (μ) {h : Mat 4 R}
    (hh : h.IsSymm) :
    D.linLagr 0 μ g h =
      pair g (D.linDensity 0 μ g h) + pair (D.density 0 μ g) h := by
  have t := pair_density D.dual (hg.duo hh) (duo μ (linVol μ g⁻¹ h))
  rw [zero_duo, D.density_duo _ _ hg.isUnit_det, pair_duo,
    D.lagr_duo _ _ hg.isUnit_det, pair_comm h] at t
  exact congrArg TrivSqZeroExt.snd t.symm

namespace Sky
variable (b : Sky R)

private lemma D_bit (i) (x : R) :
    b.D i x = (if i = 3 then 1 else 0) * b.δ x := by
  rw [D_apply]; split <;> simp

private lemma contracted {R' : Mat 4 R} (hu : R'.IsSymm)
    {h : Mat 4 R} (hh : h.IsSymm) :
    (∑ i, ∑ j,
      (b.u i j * christ R' (b.D.dm h) 3 i j -
       b.u 3 i * christ R' (b.D.dm h) j i j)) =
    (∑ k, R' 3 k * ∑ j, b.u 3 j * b.δ (h j k)) -
      half * (R' 3 3 * pair b.u (h.map b.δ) +
        b.u 3 3 * pair R' (h.map b.δ)) := by
  plain simp only [christ, half, pair, CoordD.dm_apply, D_bit, Matrix.map_apply]
  tensor_ring over ℚ [b.symm_u.apply, hu.apply, fun i j => congrArg b.δ (hh.apply i j)]

lemma u_tail (f : Vec 4 R) :
    ∑ i, b.u 3 i * f i = -f 0 := by
  simp [split_sum, u]

lemma inverse_tail (h : Mat 4 R) :
    linInv b.u h 3 3 = -h 0 0 := by
  simp [linInv, raise, Matrix.mul_apply, u, split_sum]

lemma m_fixed (i) : b.δ (b.m 0 i) = 0 := by
  rcases blocks i with rfl|⟨i,rfl⟩|rfl <;> simp [m]

lemma ν_dot : b.δ b.ν = half * b.ν * pair b.u (b.m.map b.δ) := by
  simpa [linVol, CoordD.dm, b.inv, D, coord] using b.isVolume 3

private lemma boundary_tail {h : Mat 4 R} (hh : h.IsSymm) :
    b.D.boundary b.ν b.m h 3 = b.δ (-2 * b.ν * h 0 0) := by
  rw [CoordD.boundary, boundary, b.inv]
  have H : (linInv b.u h).IsSymm := by
    rw [Matrix.IsSymm, linInv, raise, Matrix.transpose_neg,
      Matrix.transpose_mul, Matrix.transpose_mul, b.symm_u.eq, hh.eq, mul_assoc]
  plain simp only [linChrist, Pi.add_apply, mul_add, add_sub_add_comm,
    Finset.sum_add_distrib]
  rw [b.contracted b.symm_u hh, b.contracted H b.symm_m]
  have us : b.u 3 3 = 0 := rfl
  have two : b.δ 2 = 0 := by rw [← one_add_one_eq_two]; simp
  simp [two, b.u_tail, b.inverse_tail, us, b.m_fixed, b.ν_dot]
  ring

def E : Mat 4 R := b.D.density 0 b.ν b.m

def response (h : Mat 4 R) : Mat 4 R :=
  b.D.linDensity 0 b.ν b.m h

lemma trace_response [EE.Theory] {h : Mat 4 R} (hh : h.IsSymm) :
    b.τ (b.stress (b.response h)) =
      b.δ (b.δ (-2 * b.ν * h 0 0)) := by
  rw [τ_stress, response]
  have v := (b.D.facts b.isMetric).first_variation 0 b.isVolume hh
  rw [vary_lagr _ b.isMetric _ hh, b.div_eq, b.boundary_tail hh] at v
  exact add_right_cancel (v.trans (add_comm _ _))

end Sky

/-! ## Moment response via Killing currents

Leave the plane metric arbitrary for a moment, retaining parallel
translations and the null character of the constant-s slices.
Evaluate densities with one parallel index by Komar potentials.
-/

private lemma killing [EE.Theory] (D : CoordD (Fin 4) R)
    (d : ∀ i x, D i x = (if i = 3 then 1 else 0) * D 3 x)
    {g : Mat 4 R} (hg : IsMetric g) {μ} (vol : D.IsVolume g μ)
    (hn : g⁻¹ 3 3 = 0) (i j) (hj : j ≠ 3) :
    (D.density 0 μ g * g) i j =
      D.lagr 0 μ g * (half * basis j i) +
      D 3 (μ * g⁻¹ i 3 * ∑ k, g⁻¹ 3 k * D 3 (g j k)) := by
  have z : D.dm g j = 0 := by
    ext; rw [CoordD.dm_apply, d]; simp [hj]
  have ds : ∀ f : Vec 4 R, (∑ k, D k (f k)) = D 3 (f 3) := by
    intro f
    exact Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
      (fun k _ h => by rw [d, ite_eq_right h, zero_mul])
  have v := (D.facts hg).boundary_lie 0 vol (basis j) i
  rw [lie_basis, z, (D.boundary_linear _ _).zero,
    Matrix.mulVec_mulVec, mul_basis, ds (fun k => D.komar μ g (basis j) k i)] at v
  have k :
      D.komar μ g (basis j) 3 i =
        2 * (μ * g⁻¹ i 3 * ∑ k, g⁻¹ 3 k * D 3 (g j k)) -
        2 * (μ * g⁻¹ 3 3 * ∑ k, g⁻¹ i k * D 3 (g j k)) := by
    have dg : ∀ a p q, D.dm g a p q =
        (if a = 3 then 1 else 0) * D 3 (g p q) := fun _ _ _ => d _ _
    plain simp only [CoordD.komar, komar, CoordD.nablaVec, nablaVec,
      CoordD.dv_apply, D_basis, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.sub_apply, CoordD.christ, christ, half, dg]
    unfold basis
    tensor_ring! over ℚ [hg.inv_isSymm.apply,
      fun p q => congrArg (D 3) (hg.isSymm.apply p q)]
  have two : D 3 2 = 0 := by rw [← one_add_one_eq_two]; simp
  rw [k, hn, mul_zero, zero_mul, mul_zero, sub_zero,
    Derivation.leibniz, two, smul_zero, add_zero, smul_eq_mul, Pi.zero_apply] at v
  apply EE.isUnit_two.mul_right_inj.mp
  rw [mul_add, mul_left_comm (2 : R), ← mul_assoc 2, two_mul_half, one_mul]
  exact (sub_eq_zero.mp (by rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]; exact v.symm)).symm

namespace Sky
variable (b : Sky R)

open scoped DualNumber

private lemma dual_der (i) (x : R[ε]) :
    b.D.dual i x = (if i = 3 then 1 else 0) * b.D.dual 3 x := by
  obtain ⟨s,t⟩ := x
  change b.D.dual i (duo s t) = _ * b.D.dual 3 (duo s t)
  rw [CoordD.dual_duo, CoordD.dual_duo, D_apply, D_apply]
  split
  · simp [D_apply]
  · rw [zero_mul]; rfl

/-- The potential derivative controlling response mixed components. -/
def momentum (h : Mat 4 R) (j : Fin 4) : R :=
  b.ν * (b.δ (h j 0) - ∑ k, linInv b.u h 3 k * b.δ (b.m j k))

private lemma mixed_response [EE.Theory] {h : Mat 4 R} (hh : h.IsSymm)
    (z : h 0 0 = 0) (i j) (hj : j ≠ 3) :
    (b.E * h + b.response h * b.m) i j =
      pair b.E h * (half * basis j i) +
        (if i = 0 then b.δ (b.momentum h j) else 0) := by
  have hv := b.isVolume.dual b.isMetric h
  have hn : (duoM b.m h)⁻¹ 3 3 = 0 := by
    rw [inv_duoM b.isMetric.isUnit_det, b.inv, duoM_apply, b.inverse_tail, z, neg_zero]
    rfl
  have H := killing b.D.dual b.dual_der (b.isMetric.duo hh) hv hn i j hj
  have m0 : b.δ (b.m j 0) = 0 := by rw [b.symm_m.apply, m_fixed]
  have lag := (b.D.facts b.isMetric).first_variation 0 b.isVolume hh
  rw [b.div_eq, b.boundary_tail hh, z, mul_zero, map_zero, map_zero, add_zero] at lag
  have unit : basis j i = duo (basis j i : R) 0 := by
    unfold basis; split <;> rfl
  rw [zero_duo, b.D.density_duo _ _ b.isMetric.isUnit_det, duoM_mul,
    b.D.lagr_duo _ _ b.isMetric.isUnit_det, lag, half_duo, unit,
    inv_duoM b.isMetric.isUnit_det, b.inv] at H
  plain simp only [duoM_apply, CoordD.dual_duo, D_apply, ite_true,
    duo_mul, sum_duo, Finset.sum_add_distrib, b.u_tail, m0, neg_zero, mul_zero,
    zero_mul, zero_add, add_zero, duo_add] at H
  have em :
      b.δ (b.ν * b.u i 3 *
        (-b.δ (h j 0) + ∑ k, linInv b.u h 3 k * b.δ (b.m j k))) =
      if i = 0 then b.δ (b.momentum h j) else 0 := by
    rcases blocks i with rfl|⟨a,rfl⟩|rfl
    · rw [ite_eq_left rfl, momentum]
      change b.δ (b.ν * (-1) * _) = _
      congr 1
      ring
    · simp [u]
    · simp [u]
  rw [em] at H
  exact congrArg TrivSqZeroExt.snd H

/-- Small mismatch term in the lateral column. -/
def leak (h : Mat 4 R) (i j : Fin 4) : R :=
  pair b.E h * (half * b.m i j) - (b.m * (b.E * h)) i j

lemma parallel_response [EE.Theory] {h : Mat 4 R} (hh : h.IsSymm)
    (z : h 0 0 = 0) (i j) (hj : j ≠ 3) :
    b.stress (b.response h) i j =
      b.leak h i j - (if i = 3 then b.δ (b.momentum h j) else 0) := by
  have e :
      (b.m * (b.E * h + b.response h * b.m)) i j =
        pair b.E h * (half * b.m i j) +
        b.m i 0 * b.δ (b.momentum h j) := by
    rw [Matrix.mul_apply]
    plain simp only [b.mixed_response hh z _ _ hj, basis]
    simp [mul_add, Finset.sum_add_distrib, mul_ite]
    ring
  have u : b.m i 0 = if i = 3 then -1 else 0 := by
    rcases blocks i with rfl|⟨a,rfl⟩|rfl <;> simp [m]
  rw [mul_add, Matrix.add_apply, u] at e
  rw [stress, mul_assoc, leak, ← add_right_inj (a := (b.m * (b.E * h)) i j), e]
  split <;> ring

lemma momentum_screen (h : Mat 4 R) (hh : h.IsSymm)
    (v : Vec 2 R) (cross : ∀ i, h (Y i) 0 = (b.γ *ᵥ v) i)
    (i) :
    b.momentum h (Y i) = b.ν * (b.γ *ᵥ fun j => b.δ (v j)) i := by
  have t (j) : linInv b.u h 3 (Y j) = v j := by
    unfold linInv raise
    simp only [Matrix.neg_apply, Matrix.mul_apply, b.u_tail]
    rw [split_sum]
    have h0 (k) : h 0 (Y k) = (b.γ *ᵥ v) k := by rw [hh.apply, cross]
    simp [u, h0, -Fin.sum_univ_two]
    have gb : b.G * b.γ = 1 := mul_eq_one_comm.mp b.inverse
    calc
      _ = (b.G *ᵥ (b.γ *ᵥ v)) j := by
        change _ = ∑ k, b.G j k * _
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [b.symm_G.apply, mul_comm]
      _ = _ := by rw [Matrix.mulVec_mulVec, gb, Matrix.one_mulVec]
  rw [momentum, cross, split_sum]
  simp [m, t, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, -Fin.sum_univ_two]

end Sky

/-! ## Conformal column

Use the *finite* conformal formula in dual numbers.
-/

def tail (a : R) : Mat 4 R :=
  Matrix.of fun i j => if i = 3 ∧ j = 3 then a else 0

private lemma conformal [EE.Theory] (D : CoordD (Fin 4) R)
    (d : ∀ i x, D i x = if i = 3 then D 3 x else 0)
    {g : Mat 4 R} (hg : IsMetric g)
    (hn : g⁻¹ 3 3 = 0) (hc : ∀ i j, D.christ g 3 i j = 0)
    (μ : R) {w z : R} (hz : z * w = 1) :
    D.density 0 (w ^ 4 * μ) (w ^ 2 • g) =
      D.density 0 μ g + raise g⁻¹ (tail (4 * μ * w * D 3 (D 3 z))) := by
  have dz : ∀ i, D.ds z i = if i = 3 then D 3 z else 0 :=
    fun i => d i z
  have ddz : D.dds z = tail (D 3 (D 3 z)) := by
    ext i j
    change D i (D.ds z j) = _
    rw [dz, d]
    by_cases h : j = 3 <;> simp [h, tail]
  have hy : D.ds z ⬝ᵥ (g⁻¹ *ᵥ D.ds z) = 0 := by
    simp [Matrix.mulVec, dotProduct, dz, mul_ite, ite_mul, hn]
  have he :
      conformalTerm z (D.ds z) (D.dds z) g g⁻¹ (D.dm g) =
        z • tail (D 3 (D 3 z)) := by
    rw [conformalTerm, hy, mul_zero, zero_smul, sub_zero, ddz]
    unfold CoordD.christ at hc
    congr 1
    ext; simp [hess, nablaCov, dz, mul_ite, hc]
  have tr : pair g⁻¹ (tail (D 3 (D 3 z))) = 0 := by
    simp [pair, tail, split_sum, mul_ite, hn]
  have f := ((D.isMetricJet hg).weightFacts z (D.ds z)
    (D.dds_isSymm z)).einstein_weight rfl 0
  rw [he, pair_smul, tr, mul_zero, mul_zero, sub_zero, zero_smul, add_zero] at f
  rw [(D.scaleFacts hg hz).density_scale, density,
    CoordD.weightOne, CoordD.weightTwo, f, raise_add, smul_add, smul_add]
  have coef : z^2 * (2 * (w^4 * μ)) * z^2 = 2 * μ := by
    calc _ = 2 * μ * (z*w)^4 := by ring
         _ = _ := by rw [hz, one_pow, mul_one]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [raise_smul, smul_smul, smul_smul, coef]
    rfl
  · rw [← raise_smul, ← raise_smul]
    have c : z^2 * (2 * (w^4 * μ)) * 2 * z = 4 * μ * w := by
      calc _ = 4 * μ * w * (z*w)^3 := by ring
           _ = _ := by rw [hz, one_pow, mul_one]
    rw [smul_smul, smul_smul, smul_smul, c]
    apply congrArg
    ext
    simp [tail, mul_ite]

namespace Sky
variable (b : Sky R)
open scoped DualNumber

private lemma zero_christ (i j) : b.D.christ b.m 3 i j = 0 := by
  have f (k) : b.δ (b.m k 0) = 0 := by rw [b.symm_m.apply, b.m_fixed]
  simp [CoordD.christ, christ, b.inv, b.u_tail, CoordD.dm_apply, D_apply, f]

private lemma vol_duo (c : R) :
    duo 1 c ^ 4 * duo b.ν 0 =
      duo b.ν (linVol b.ν b.m⁻¹ ((2*c) • b.m)) := by
  rw [show duo 1 c ^ 4 = duo 1 c ^ 2 * duo 1 c ^ 2 from pow_add (duo 1 c) 2 2,
    pow_two, duo_mul, duo_mul, duo_mul,
    linVol, pair_smul, b.isMetric.pair_inv, Matrix.nonsing_inv_mul _ b.isMetric.isUnit_det]
  simp
  apply congrArg
  unfold half
  tensor_ring over ℚ

private lemma response_scale [EE.Theory] (c : R) :
    b.response ((2*c) • b.m) =
      raise b.u (tail (-(4*b.ν) * b.δ (b.δ c))) := by
  have i0 : (duoM b.m 0)⁻¹ = duoM b.u 0 := by
    rw [inv_duoM b.isMetric.isUnit_det, b.inv, (linInv_linear _).map_zero]
  have z : duo 1 (-c) * duo 1 c = 1 := by
    rw [duo_mul, one_mul, one_mul, mul_one, add_neg_cancel]; rfl
  have d (i) (x) : b.D.dual i x =
      if i = 3 then b.D.dual 3 x else 0 := by
    rw [b.dual_der]; split <;> simp
  have hc (i j) : b.D.dual.christ (duoM b.m 0) 3 i j = 0 := by
    simp only [b.D.christ_duo b.isMetric.isUnit_det, (b.D.linChrist_linear _).zero, b.zero_christ]
    rfl
  have h := conformal b.D.dual d
    (b.isMetric.duo (show (0 : Mat 4 R).IsSymm from rfl))
    (by rw [i0]; rfl) hc (duo b.ν 0) z
  have zero := b.D.density_duo 0 b.ν b.isMetric.isUnit_det 0
  rw [(linVol_linear ..).map_zero, (b.D.linDensity_linear ..).zero] at zero
  have ct : duo 1 c ^ 2 • duoM b.m 0 = duoM b.m ((2*c) • b.m) := by
    rw [pow_two, duo_mul, duoM_smul]
    simp [two_mul]
  have tail2 (r : R) :
      tail (duo 0 r) = duoM 0 (tail r) := by
    ext i j : 1
    simp only [tail, Matrix.of_apply, duoM_apply, Matrix.zero_apply]
    split <;> rfl
  rw [i0, zero_duo, zero, ct, b.vol_duo, b.D.density_duo _ _ b.isMetric.isUnit_det,
    raise, show (4 : R[ε]) = duo 4 0 from rfl] at h
  simp only [CoordD.dual_duo, D_apply, ite_true, Derivation.map_one_eq_zero,
    map_zero, map_neg, duo_mul, mul_zero, zero_mul, add_zero, mul_one] at h
  rw [mul_neg, tail2, duoM_mul, duoM_mul, mul_zero, zero_mul, zero_mul,
    add_zero, zero_add, duoM_add, add_zero, zero_add] at h
  rw [neg_mul]
  exact congrArg (Matrix.map · TrivSqZeroExt.snd) h

lemma full_response [EE.Theory] (c : R) :
    b.stress (b.response ((2*c) • b.m)) =
      tail (-(4*b.ν) * b.δ (b.δ c)) := by
  have e : b.m * b.u = 1 := metric_mul b.inverse
  rw [b.response_scale, stress, raise, ← mul_assoc, ← mul_assoc,
    e, one_mul, mul_assoc, mul_eq_one_comm.mp e, mul_one]

end Sky

/-! ## Isolated columns

Algebra of the other columns: idealized pair stress.
-/

/-- The six velocities of Print.iso, also over algebras. -/
def speed : Vec 6 (Vec 2 R) :=
  ![ ![0,0], ![1,0], ![2,0], ![0,1], ![0,2], ![1,1] ]

omit [Algebra ℚ R] in
lemma speed_cases (r : Fin 6) (i) :
    (speed r i : R) = 0 ∨ speed r i = (1:R) ∨ speed r i = (2:R) := by
  fin_cases r <;> fin_cases i <;> simp [speed]

namespace Sky
variable (b : Sky R)

def p (r : Fin 6) : Vec 4 R :=
  vec 1 (speed r) (omega b.G (speed r))

def bead (r : Fin 6) (f : R) : Mat 4 R :=
  Matrix.of fun i j => f * (b.p r i * b.p r j)

lemma p_zero (r) : b.p r 0 = 1 := rfl
lemma p_Y (r) (i) : b.p r (Y i) = speed r i := vec_Y ..
lemma p_three (r) : b.p r 3 = omega b.G (speed r) := rfl

lemma p_par (r i) (h : i ≠ 3) :
    b.p r i = 0 ∨ b.p r i = 1 ∨ b.p r i = 2 := by
  rcases blocks i with rfl|⟨a,rfl⟩|rfl
  · exact .inr (.inl rfl)
  · rw [p_Y]; exact speed_cases r a
  · contradiction

lemma p_deriv (r i) (h : i ≠ 3) :
    b.δ (b.p r i) = 0 := by
  rcases b.p_par r i h with e|e|e
  · simp [e]
  · simp [e]
  · rw [e, ← one_add_one_eq_two]; simp

lemma τ_bead (r f) : b.τ (b.bead r f) = 0 := by
  rw [τ, u, pair_metric]
  plain simp only [bead, scr, pair, Matrix.of_apply, p_Y, p_zero, p_three,
    omega, Matrix.mulVec, dotProduct, half]
  tensor_ring over ℚ

lemma debt_bead (r f i) : b.debt (b.bead r f) i = -(b.δ f * b.p r i) := by
  by_cases h : i = 3
  · have e : b.turn (b.bead r f) = scr (b.bead r (b.δ f)) := by
      ext k l
      simp [turn, scr, bead, b.p_deriv]; exact mul_comm ..
    have z := b.τ_bead r (b.δ f)
    rw [τ, u, pair_metric] at z
    subst i
    rw [debt, ite_eq_left rfl, τ_bead, map_zero, e,
      sub_eq_iff_eq_add.mp (sub_eq_zero.mp z)]
    simp [bead, p_zero, ← two_mul, ← mul_assoc, half_mul_two]
  · simp [debt, h, bead, p_zero, b.p_deriv _ _ h]; exact mul_comm ..

/-- Six parallel entries are independent. A simple closure clause
lets the caller keep track of fees and waveform hypotheses. -/
lemma span (P : R → Prop)
    (sub : ∀ ⦃x y⦄, P x → P y → P (x-y))
    (half' : ∀ ⦃x⦄, P x → P (half * x))
    (M : Mat 4 R) (hM : M.IsSymm) (m : ∀ i j, i ≠ 3 → j ≠ 3 → P (M i j)) :
    ∃ f : Vec 6 R, (∀ r, P (f r)) ∧
      ∀ i j, i ≠ 3 → j ≠ 3 → ∑ r, b.bead r (f r) i j = M i j := by
  let t := M 1 2
  let a₂ := half * (M 1 1 - M 0 1)
  let d₂ := half * (M 2 2 - M 0 2)
  let a₁ := M 0 1 - t - a₂ - a₂
  let d₁ := M 0 2 - t - d₂ - d₂
  have pt : P t := m _ _ (by decide) (by decide)
  have a2 : P a₂ := half' (sub (m _ _ (by decide) (by decide)) (m _ _ (by decide) (by decide)))
  have d2 : P d₂ := half' (sub (m _ _ (by decide) (by decide)) (m _ _ (by decide) (by decide)))
  have a1 : P a₁ := sub (sub (sub (m _ _ (by decide) (by decide)) pt) a2) a2
  have d1 : P d₁ := sub (sub (sub (m _ _ (by decide) (by decide)) pt) d2) d2
  refine ⟨![M 0 0 - a₁ - a₂ - d₁ - d₂ - t, a₁,a₂,d₁,d₂,t], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact sub (sub (sub (sub (sub (m _ _ (by decide) (by decide)) a1) a2) d1) d2) pt
    · exact a1
    · exact a2
    · exact d1
    · exact d2
    · exact pt
  intro i j hi hj
  have par (i : Fin 4) (h : i ≠ 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> first | contradiction | decide
  rcases par i hi with rfl|rfl|rfl <;> rcases par j hj with rfl|rfl|rfl
  all_goals simp [bead, p, vec, speed, Fin.sum_univ_six]
  all_goals dsimp [a₁, d₁, a₂, d₂, t, half]
  all_goals tensor_ring over ℚ [hM.apply]

lemma span_vector (P : R → Prop)
    (zero : P 0)
    (sub : ∀ ⦃x y⦄, P x → P y → P (x-y))
    (half' : ∀ ⦃x⦄, P x → P (half * x))
    (v : Vec 4 R) (d : R) (ed : b.G 0 0 * d = v 3)
    (pv : ∀ i, P (v i)) (ps : P (2 * d)) :
    ∃ f : Vec 6 R, (∀ r, P (f r)) ∧
      ∀ i, ∑ r, f r * b.p r i = v i := by
  let M : Mat 4 R := Matrix.of fun i j =>
    if i = 0 then v j else if j = 0 then v i
    else if i = 1 ∧ j = 1 then 2 * d else 0
  have symm : M.IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [M, hi, hj, and_comm]
  obtain ⟨f, pf, e⟩ := b.span P sub half' M symm <| by
    intro i j _ _
    simp only [M, Matrix.of_apply]
    split_ifs <;> first | apply pv | assumption
  refine ⟨f,pf,fun i => ?_⟩
  by_cases hi : i = 3
  · have ef (i j) :
        ∑ r, f r * (speed r i * speed r j) = M (Y i) (Y j) := by
      simpa only [bead, Matrix.of_apply, p_Y] using
        e _ _ (Y_ne i) (Y_ne j)
    subst i
    calc
      _ = half * ∑ i, ∑ j, b.G i j * M (Y i) (Y j) := by
        plain simp only [p_three, omega, dotProduct, Matrix.mulVec]
        tensor_ring! over ℚ [ef]
      _ = half * 2 * (b.G 0 0 * d) := by
        simp [M, Y]
        ring
      _ = _ := by rw [ed, half_mul_two, one_mul]
  · simpa [bead, p_zero, M, -Fin.sum_univ_two] using
      e 0 i (by decide) hi

end Sky

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Plane
