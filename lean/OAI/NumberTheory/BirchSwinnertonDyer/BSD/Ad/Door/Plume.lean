module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Series
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Qexp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Arithmetic Gevrey germs

We realize cusp arcs via analytic germs with algebraic coefficients. All the
heights up to degree N have a *simultaneous* envelope across places. For every
conjugate, the absolute value at `v` of the coefficient of degree `n ≤ N` is at
most `exp((n + 1) hᵥ)`. The same nonnegative `hᵥ` work through degree `N`. Their
sum is `O(log²(N + 2))`.

* `Vaned`: arithmetic property of formal series.
* `Plume`: analytic and Taylor lifts to vaned.
* `Quill`: a Plume of the form z + ...
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open PowerSeries Filter Topology

local notation "Ω" => AlgebraicClosure ℚ

/-- Algebraic series for our arcs. "fixed" says all coefficients lie in
one number field; growth is simultaneous for the N-truncation, linear
in the coefficient number with total envelope slope polylog N, and tests
all embeddings at each rational place. -/
structure Vaned (P : Ω⟦X⟧) : Prop where
  fixed : ∀ᶠ g : GalAbs ℚ in 𝓝 1, ∀ n, g (coeff n P) = coeff n P
  growth : ∃ C : ℝ, ∀ N : ℕ, ∃ h : Place ℚ →₀ ℝ,
    0 ≤ h ∧ (∑ᶠ v, h v) ≤ C * Real.log (N + 2)^2 ∧
    ∀ n ≤ N, ∀ v : Place ℚ, ∀ g : GalAbs ℚ,
      v.absClosure (g (coeff n P)) ≤ Real.exp ((n+1)*h v)

structure Plume (f : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f 0
  lifts : ∃ P, Vaned P ∧ P.map qbarComplex.toRingHom = series f

lemma Plume.congr {f g : ℂ → ℂ} (hf : Plume f) (he : f =ᶠ[𝓝 0] g) : Plume g where
  analytic := hf.analytic.congr he
  lifts := by rw [← series_congr he]; exact hf.lifts

lemma Plume.coeff_alg {f : ℂ → ℂ} (hf : Plume f) (n : ℕ) :
    ∃ a : Ω, qbarComplex a = coeff n (series f) := by
  obtain ⟨P,_,h⟩ := hf.lifts
  rw [← h, coeff_map]
  exact ⟨_,rfl⟩

lemma Plume.const_alg {f : ℂ → ℂ} (hf : Plume f) : ∃ a : Ω, qbarComplex a = f 0 := by
  simpa [coeff_zero_eq_constantCoeff, constantCoeff_series hf.analytic] using hf.coeff_alg 0
structure Quill where
  f : ℂ → ℂ
  plume : Plume f
  zero : f 0 = 0
  deriv : _root_.deriv f 0 = 1

namespace Quill


variable (w : Quill)

lemma analytic : AnalyticAt ℂ w.f 0 := w.plume.analytic

def unit (x : ℂ) := dslope w.f 0 x
def bend (x : ℂ) := qlog (w.unit x)
/-- Location above arc f(qexp z). -/
def loc (z : ℂ) := z + w.bend (qexp z)

lemma mul_unit (x : ℂ) : x * w.unit x = w.f x := by
  simpa [unit,w.zero] using sub_smul_dslope w.f 0 x

@[simp] lemma unit_zero : w.unit 0 = 1 := by rw [unit, dslope_same, w.deriv]

lemma analytic_unit : AnalyticAt ℂ w.unit 0 := analytic_dslope w.analytic

lemma unit_ne : ∀ᶠ x in 𝓝 0, w.unit x ≠ 0 :=
  w.analytic_unit.continuousAt.eventually_ne (by simp)

@[simp] lemma bend_zero : w.bend 0 = 0 := by
  simp [bend,qlog,Function.Periodic.invQParam]

lemma analytic_bend : AnalyticAt ℂ w.bend 0 :=
  analyticAt_const.mul (w.analytic_unit.clog (by simp))

lemma bend_high : Tendsto (w.bend ∘ qexp) high (𝓝 0) := by
  simpa using w.analytic_bend.continuousAt.tendsto.comp qexp_tendsto_zero

lemma loc_high : Tendsto w.loc high high :=
  tendsto_comap_iff.mpr (tendsto_im.atTop_add (Complex.continuous_im.continuousAt.tendsto.comp w.bend_high))

lemma loc_add_int (z : ℂ) (n : ℤ) : w.loc (z + n) = w.loc z + n := by
  rw [loc, loc, qexp_add_int, add_right_comm]

lemma loc_add_one (z : ℂ) : w.loc (z+1) = w.loc z + 1 := by simpa using w.loc_add_int z 1

lemma analytic_loc : ∀ᶠ z in high, AnalyticAt ℂ w.loc z := by
  filter_upwards [qexp_tendsto_zero.eventually w.analytic_bend.eventually_analyticAt] with z hz
  exact analyticAt_id.add (hz.comp (analyticAt_qexp _))

lemma qexp_loc : ∀ᶠ z in high, qexp (w.loc z) = w.f (qexp z) := by
  filter_upwards [qexp_tendsto_zero.eventually w.unit_ne] with z hz
  rw [loc, qexp_add, bend, qexp_qlog hz, mul_unit]

/-- Chosen power unit for evaluating after a root cover. -/
def rootUnit (e : ℕ+) (x : ℂ) := qexp (w.bend x / (e:ℕ))

variable (e : ℕ+)

@[simp] lemma rootUnit_zero : w.rootUnit e 0 = 1 := by simp [rootUnit]

lemma analytic_rootUnit : AnalyticAt ℂ (w.rootUnit e) 0 :=
  (analyticAt_qexp _).comp (show AnalyticAt ℂ (fun x => w.bend x / (e:ℕ)) 0 from w.analytic_bend.div_const)

lemma qexp_loc_div (z : ℂ) :
    qexp (w.loc z / (e:ℕ)) = qexp (z / (e:ℕ)) * w.rootUnit e (qexp z) := by
  rw [loc, add_div, qexp_add]; rfl

lemma rootUnit_pow : ∀ᶠ x in 𝓝 0, (w.rootUnit e x)^(e:ℕ) = w.unit x := by
  filter_upwards [w.unit_ne] with x hx
  rw [rootUnit, ← qexp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr e.ne_zero),
    bend, qexp_qlog hx]

end Quill

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
