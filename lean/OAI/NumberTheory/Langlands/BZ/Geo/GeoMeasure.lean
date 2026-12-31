module

public import OAI.NumberTheory.Langlands.BZ.Chart
public import OAI.NumberTheory.Langlands.BZ.Geo.GeoDiagram
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
import OAI.NumberTheory.Langlands.LocalScale
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Measure on rectangles; modulus check for the geometric lemma
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.Geo

open _root_.MeasureTheory MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  {a b c d : ℕ}

private lemma exhausts_ultra {V : Type} [NormedAddCommGroup V] [ProperSpace V]
    [IsUltrametricDist V] : Exhausts (Multiplicative V) := by
  intro C hC
  change Set V at C
  obtain ⟨r,hr,h⟩ := (show IsCompact (C : Set V) from hC).isBounded.subset_closedBall_lt 0 0
  have add {x y : V} (hx : x ∈ Metric.closedBall (0 : V) r) (hy : y ∈ Metric.closedBall (0 : V) r) :
      x+y ∈ Metric.closedBall (0 : V) r := by
    rw [Metric.mem_closedBall, dist_zero_right] at *
    exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  have neg {x : V} (hx : x ∈ Metric.closedBall (0 : V) r) : -x ∈ Metric.closedBall (0 : V) r := by
    simpa [Metric.mem_closedBall] using hx
  let K : Subgroup (Multiplicative V) :=
    { carrier := Metric.closedBall (0 : V) r
      mul_mem' := add
      one_mem' := Metric.mem_closedBall_self hr.le
      inv_mem' := neg }
  exact ⟨K, ⟨isCompact_closedBall (0 : V) r, IsUltrametricDist.isOpen_closedBall (0 : V) hr.ne'⟩, h⟩

scoped instance : SigmaCompactSpace (Multiplicative (Mat K a b)) :=
  (inferInstance : (SigmaCompactSpace (Mat K a b)))

section
variable [IsUltrametricDist K]

lemma exhausts_mat : Exhausts (Multiplicative (Mat K a b)) :=
  exhausts_ultra (V := Fin a → Fin b → K)

lemma integral_mat {G : Type} [Group G] [TopologicalSpace G] {σ : SmRep G}
    {T : Type} [AddCommGroup T] [Module ℂ T] {F : σ →ₗ[ℂ] T}
    {i : Multiplicative (Mat K a b) →ₜ* G} (h : Chart i F)
    [MeasurableSpace K] [BorelSpace K] (μ : Measure (Mat K a b)) [μ.IsAddHaarMeasure] :
    ∃ I : σ →ₗ[ℂ] T, σ.IsCoinv i 1 I ∧ ∀ v : σ, ∀ ℓ : T →ₗ[ℂ] ℂ,
      ℓ (I v) = ∫ x, ℓ (F (σ.ρ (i (.ofAdd x)) v)) ∂μ := by
  let Y := Multiplicative (Mat K a b)
  let : MeasurableSpace Y := (inferInstance : (MeasurableSpace (Mat K a b)))
  let ν : Measure Y := μ
  have : BorelSpace Y := (inferInstance : (BorelSpace (Mat K a b)))
  have : IsFiniteMeasureOnCompacts ν := (inferInstance : (IsFiniteMeasureOnCompacts μ))
  have : ν.IsOpenPosMeasure := (inferInstance : μ.IsOpenPosMeasure)
  have : ν.IsMulRightInvariant :=
    ⟨fun y ↦ map_add_right_eq_self μ y.toAdd⟩
  exact Chart.exists_integral ν h exhausts_mat

end

private def L (x : MGL a K) : ℂ := Real.log (detNorm x)

private lemma L_det (x : MGL a K) (y : MGL b K) (z : MGL c K)
    (h : det x = det y * det z) : L x = L y + L z := by
  have e : detNorm x = detNorm y * detNorm z := by
    change uvol (det x) = uvol (det y) * _
    rw [h,map_mul]
    rfl
  unfold L
  rw [e, Real.log_mul (detNorm_pos _).ne' (detNorm_pos _).ne', Complex.ofReal_add]

private lemma L_bl (h : a+b=c) (m : M K a b) :
    L (block₂ a b h m) = L m.1 + L m.2 := L_det _ _ _ (det_block₂ h m)

private lemma L_par (h : a+b=c) (p : P K h) :
    L p.1 = L (proj h p).1 + L (proj h p).2 := L_det _ _ _ (det_eq_prod_proj₂ h p)

private lemma delta_exp (m : M K a b) : (deltaHalf m : ℂ) =
    Complex.exp (b / 2 * L m.1 + - (a : ℂ) / 2 * L m.2) := by
  rw [Complex.exp_add]
  rfl

private lemma pow_exp (x : MGL a K) (n : ℕ) : (detNorm x : ℂ)^n =
    Complex.exp (n * L x) := by
  rw [Complex.exp_nat_mul, L, ← Complex.ofReal_exp, Real.exp_log (detNorm_pos x)]

variable (g : Blocks.Grid a b c d)

/-- Jacobian of the action `act`. -/
def jac (r : R K g) : ℝ :=
  detNorm (ab g r).2⁻¹ ^ g.C * detNorm (cd g r).1 ^ g.B

def rowBlock (r : R K g) : M K a b :=
  (block₂ _ _ g.ab (ab g r), block₂ _ _ g.cd (cd g r))

def rowDelta (r : R K g) : ℂ :=
  (deltaHalf (rowBlock g r) : ℂ) *
    ((deltaHalf (ab g r) : ℂ) * (deltaHalf (cd g r) : ℂ))

private lemma L_incl_fst (r : R K g) :
    L (incl g r).1 = L (ab g r).1 + L (cd g r).1 := L_par g.ac r.1

private lemma L_incl_snd (r : R K g) :
    L (incl g r).2 = L (ab g r).2 + L (cd g r).2 := L_par g.bd r.2

private lemma delta_R (r : R K g) : (delta g r : ℂ) =
    (deltaHalf ((ab g r).1,(cd g r).1) : ℂ) * (deltaHalf ((ab g r).2,(cd g r).2) : ℂ) := rfl

/-- The modulus identity: Jacobian times the three row-side half-moduli
equals the three column-side half-moduli. -/
lemma jac_mul_rowDelta (r : R K g) :
    jac g r * rowDelta g r = (deltaHalf (incl g r) : ℂ) * (delta g r : ℂ) := by
  rw [jac, map_inv, inv_pow, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_pow, pow_exp, pow_exp, ← Complex.exp_neg,
    delta_R, rowDelta, rowBlock]
  simp only [delta_exp, L_bl, L_incl_fst, L_incl_snd, ← Complex.exp_add]
  apply congrArg
  have ha : (a : ℂ) = g.A + (g.B : ℂ) := by exact_mod_cast g.ab.symm
  have hb : (b : ℂ) = g.C + (g.D : ℂ) := by exact_mod_cast g.cd.symm
  have hc : (c : ℂ) = g.A + (g.C : ℂ) := by exact_mod_cast g.ac.symm
  have hd : (d : ℂ) = g.B + (g.D : ℂ) := by exact_mod_cast g.bd.symm
  rw [ha,hb,hc,hd]
  ring

lemma integral_act [MeasurableSpace K] [BorelSpace K] (μ : Measure (Mat K g.C g.B))
    [μ.IsAddHaarMeasure] (r : R K g) (f : X K g → ℂ) :
    ∫ x, f (.ofAdd x) ∂μ = (jac g r : ℂ) * ∫ x, f (act g r (.ofAdd x)) ∂μ := by
  have hj : HasJacobian μ μ (fun x ↦ (act g r (.ofAdd x)).toAdd) (jac g r) := by
    have e := (jacobian_mul_right μ (ab g r).2⁻¹).comp (jacobian_mul_left μ (cd g r).1)
    rw [Fintype.card_fin, Fintype.card_fin] at e
    exact e
  have e : ∫ x, f (act g r (.ofAdd x)) ∂μ = (jac g r)⁻¹ • ∫ x, f (.ofAdd x) ∂μ :=
    hj.integral (fun y ↦ f (.ofAdd y))
  rw [e, ← Complex.real_smul, smul_inv_smul₀ hj.pos.ne']

end OAI.NumberTheory.Langlands.BZ.Geo
