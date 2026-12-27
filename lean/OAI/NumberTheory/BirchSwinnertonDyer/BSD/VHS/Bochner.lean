module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Derivatives
import Mathlib.Analysis.Analytic.Constructions

/-!
Bochner calculation for harmonic metrics.

Write a,b for logarithmic derivatives in real coordinate directions x,y.
Integrability: ∂ya-∂xb=[a,b]; harmonicity: ∂xa+∂yb=0.
Also (∂ya)*=∂xb with respect to the metric adjoint, while
∂xa and ∂yb are self-adjoint. Thus
Δ tr(a²)/2 = tr((∂xa)² + ∂ya ∂xb) = ||∂xa||² + ||∂ya||².
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {h : ℂ → Matrix ι ι ℂ} {z : ℂ}

local notation "M" => Matrix ι ι ℂ

/-- Logarithmic derivative of a metric. -/
def alpha (h : ℂ → M) (v : ℂ) (z : ℂ) := (h z)⁻¹ * dd v h z

def Harm (h : ℂ → M) (z : ℂ) : Prop :=
  dd 1 (alpha h 1) z + dd Complex.I (alpha h Complex.I) z = 0

structure Regular (h : ℂ → M) (z : ℂ) : Prop where
  an : AnalyticAt ℝ h z
  pos : ∀ᶠ t in 𝓝 z, ∃ g, White (h t) g

namespace Regular
variable (r : Regular h z)
include r

lemma eventually : ∀ᶠ t in 𝓝 z, Regular h t := by
  filter_upwards [r.an.eventually_analyticAt,eventually_eventually_nhds.mpr r.pos] with t ht hp
  exact ⟨ht,hp⟩

lemma unit : IsUnit (h z) :=
  r.pos.self_of_nhds.choose_spec.met_unit

lemma herm : (h z)ᴴ = h z :=
  r.pos.self_of_nhds.choose_spec.herm

lemma an_alpha (v : ℂ) : AnalyticAt ℝ (alpha h v) z :=
  (an_inv r.an r.unit).mul (an_dd r.an v)

lemma eq_alpha (v : ℂ) : dd v h z = h z * alpha h v z :=
  (mat_mul_cancel r.unit _).symm

lemma jet_alpha (v : ℂ) : Jet z v h (h z * alpha h v z) :=
  ⟨r.an,r.eq_alpha v⟩

lemma alpha_pair (v : ℂ) : Pair (h z) (alpha h v z) (alpha h v z) := by
  have j := r.jet_alpha v
  have e := j.compare j.adj (r.eventually.mono fun t rt => rt.herm.symm)
  rw [conjTranspose_mul,r.herm] at e
  exact e

lemma dd_alpha (v u : ℂ) :
    dd v (dd u h) z = h z * (alpha h v z * alpha h u z + dd v (alpha h u) z) := by
  rw [mul_add,← mul_assoc]
  exact (((r.jet_alpha v).mul (jet v (r.an_alpha u))).congr
    (r.eventually.mono fun t rt => (rt.eq_alpha u).symm)).der

lemma comm (u v : ℂ) :
    dd v (alpha h u) z - dd u (alpha h v) z =
    alpha h u z * alpha h v z - alpha h v z * alpha h u z := by
  rw [sub_eq_sub_iff_add_eq_add,add_comm]
  apply r.unit.mul_left_cancel
  rw [← r.dd_alpha,← r.dd_alpha,dd_comm r.an]

lemma cross_pair (u v : ℂ) :
    Pair (h z) (dd v (alpha h u) z) (dd u (alpha h v) z) := by
  have j := jet u (r.an_alpha v)
  have hv (t : ℂ) (rt : Regular h t) : dd v h t = (alpha h v t)ᴴ * h t :=
    (rt.eq_alpha v).trans (rt.alpha_pair v)
  have e := ((j.adj.mul (r.jet_alpha u)).congr
    (r.eventually.mono fun t rt => (hv t rt).symm)).der
  rw [dd_comm r.an,r.dd_alpha,mul_add,← mul_assoc _ (alpha h v z),r.alpha_pair v,
      mul_assoc,add_comm] at e
  exact add_right_cancel e

end Regular

def energy (h : ℂ → M) (z : ℂ) : ℝ :=
  (alpha h 1 z * alpha h 1 z).trace.re

def lap (f : ℂ → ℝ) (z : ℂ) :=
  dd 1 (dd 1 f) z + dd Complex.I (dd Complex.I f) z

namespace Regular
variable (r : Regular h z)
include r

lemma jet_energy (v : ℂ) :
    Jet z v (energy h) (2 * (alpha h 1 z * dd 1 (alpha h v) z).trace.re) := by
  have j := jet v (r.an_alpha 1)
  refine (j.mul j).trace.re.adjust ?_
  rw [trace_add,trace_mul_comm,Complex.add_re,← two_mul]
  suffices e : (alpha h 1 z * dd v (alpha h 1) z).trace =
      (alpha h 1 z * dd 1 (alpha h v) z).trace by rw [e]
  rw [← sub_eq_zero,← trace_sub,← mul_sub,r.comm,mul_sub,trace_sub,sub_eq_zero,
      ← mul_assoc _ (alpha h v z),trace_mul_comm]

lemma energy_eq {g : M} (hg : White (h z) g) :
    energy h z = mass (observe g (alpha h 1 z)) :=
  hg.trace_pair (r.alpha_pair 1)

lemma dd_energy {g : M} (hg : White (h z) g) (v : ℂ) :
    dd v (dd v (energy h)) z =
      2 * mass (observe g (dd v (alpha h 1) z)) +
      2 * (alpha h 1 z * dd 1 (dd v (alpha h v)) z).trace.re := by
  have j := (jet_const 2).mul (((jet v (r.an_alpha 1)).mul
    (jet v (an_dd (r.an_alpha v) 1))).trace.re)
  have e := (j.congr (r.eventually.mono fun t rt => (rt.jet_energy v).der.symm)).der
  rw [e,zero_mul,zero_add,trace_add,Complex.add_re,hg.trace_pair (r.cross_pair _ _),
      dd_comm (r.an_alpha v),mul_add]

lemma bochner {g : M} (hg : White (h z) g) (hh : ∀ᶠ t in 𝓝 z, Harm h t) :
    lap (energy h) z = 2 * mass (observe g (dd 1 (alpha h 1) z)) +
      2 * mass (observe g (dd Complex.I (alpha h 1) z)) := by
  have j (v : ℂ) := jet 1 (an_dd (r.an_alpha v) v)
  have e := ((j 1).add (j Complex.I)).zero hh
  rw [lap,r.dd_energy hg,r.dd_energy hg,add_add_add_comm]
  have e' : (alpha h 1 z * dd 1 (dd 1 (alpha h 1)) z).trace.re +
            (alpha h 1 z * dd 1 (dd Complex.I (alpha h Complex.I)) z).trace.re = 0 := by
    rw [← Complex.add_re,← trace_add,← mul_add,e,mul_zero,trace_zero,Complex.zero_re]
  linear_combination 2 * e'

end Regular

private lemma trace_comm (D A B : M) (e : B * D - D * B = Complex.I • A) :
    (D * (A * B - B * A)).trace.im = (A * A).trace.re := by
  have t : (D * (A * B - B * A)).trace = Complex.I * (A * A).trace := by
    rw [mul_sub,trace_sub,← mul_assoc,trace_mul_comm,← mul_assoc,← mul_assoc,
        ← trace_sub,← sub_mul,e,smul_mul_assoc,trace_smul,smul_eq_mul]
  simp [t]

private def test (D : M) : M →ₗ[ℝ] ℝ where
  toFun A := (D * (A - Aᴴ)).trace.im
  map_add' := by
    intros
    rw [conjTranspose_add, add_sub_add_comm,mul_add,trace_add,Complex.add_im]
  map_smul' := by
    intros
    rw [conjTranspose_smul,star_trivial,← smul_sub,mul_smul_comm,trace_smul]
    simp

/-- Negative curvature inequality, assuming one commutator condition
in orthonormal coordinates (later: the grading on a horizontal variation). -/
lemma curvature (D : M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {h : ℂ → M} {z : ℂ}, Regular h z → (∀ᶠ t in 𝓝 z, Harm h t) →
        ∀ {g : M}, White (h z) g →
        observe g (alpha h Complex.I z) * D - D * observe g (alpha h Complex.I z) =
          Complex.I • observe g (alpha h 1 z) →
        energy h z ^ 2 ≤ C * lap (energy h) z := by
  obtain ⟨C,hC,hb⟩ := mass_bound (test D)
  refine ⟨C,hC,?_⟩
  intro h z r hh g hg he
  let X := observe g (dd Complex.I (alpha h 1) z)
  have ex : X - Xᴴ = observe g (alpha h 1 z) * observe g (alpha h Complex.I z) -
      observe g (alpha h Complex.I z) * observe g (alpha h 1 z) := by
    dsimp only [X]
    rw [← hg.pair_iff.mp (r.cross_pair _ _),← map_sub,r.comm,map_sub,
        observe_mul hg.unit,observe_mul hg.unit]
  have t : test D X = energy h z := by
    change (D * (X - Xᴴ)).trace.im = _
    rw [ex,trace_comm _ _ _ he,← observe_mul hg.unit,observe_trace hg.unit,energy]
  rw [← t,← sq_abs,← Real.norm_eq_abs]
  refine (hb X).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [r.bochner hg hh]
  exact le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (mass_nonneg _))
    (le_mul_of_one_le_left (mass_nonneg _) (by norm_num))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
