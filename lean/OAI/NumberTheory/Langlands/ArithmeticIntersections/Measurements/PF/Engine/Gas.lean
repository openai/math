module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ScalarAPI
public import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.API

/-!
# One-leg Bose penalty bound
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

open Tensor Penalty.Amplify Bose Filter Topology _root_.MeasureTheory

/-- One-leg penalty on a scalar pressure. Intercepts (`h`) variable,
not part of this data. -/
structure Gas (W : Type) where
  r : AffineEnd Plane
  y : Option W → Plane
  β : ℝ
  pos : 0 < β

namespace Gas

variable {W N : Type} [Fintype W] (g : Gas W)
variable {q : ℕ} [Fact q.Prime] (c : LocalScene q N) (a : Apt N)
variable (h : Option W → ℝ)

def leg (w : Option W) : AffineEnd Plane := (g.y w, h w)
def peak (x) := Scalar.peak g.r (g.leg h ∘ some) x
def kernel (x) := max (g.peak h x) (aff (g.leg h none) x) - aff g.r x
def integral := ∫ x, g.kernel h x ∂nu Plane g.β

def model (f) :=
  ⨆ k, Scalar.model c.ordinary a.site g.β g.r (g.leg h ∘ some) (g.leg h none) f k k

def A := -(g.r.2 / g.β)
def b (i) := h i / g.β

def bonus (f : ℕ → ℝ) (w : Option W) (k : ℕ) :=
  w.elim (-f k) fun _ => 0

def sheet (f : ℕ → ℝ) : Sheet (Book N) ℚ :=
  Pressure.sheet (a.site g.r.1) (a.site ∘ g.y)
    (fun k => g.A * k) (fun i k => g.b h i * k + bonus f i k)

/-- Bridge: ordinary pressure cost is the finite cap model. -/
class Bridge : Prop where
  eq {W N : Type} {q : ℕ} [Fact q.Prime] [Fintype W] (g : Gas W)
    (c : LocalScene q N) (a : Apt N) (h : Option W → ℝ) (f) :
    c.ordinary.cost (g.sheet a h f) = g.model c a h f

lemma kernel_mono {h h' : Option W → ℝ} (hh : h ≤ h') (x) :
    g.kernel h x ≤ g.kernel h' x := by
  have ha w : aff (g.leg h w) x ≤ aff (g.leg h' w) x :=
    add_le_add le_rfl (hh w)
  obtain ⟨r,d⟩ := (Scalar.peak_le_iff ..).mp (show g.peak h' x ≤ g.peak h' x from le_rfl)
  have hp := (Scalar.peak_le_iff g.r (g.leg h ∘ some) x _).mpr
    ⟨r,fun i => (ha _).trans (d i)⟩
  exact sub_le_sub (max_le_max hp (ha _)) le_rfl

variable [ScalarAPI] {h}

lemma law (hh : ∀ w, h w < g.r.2) :
    g.model c a h 0 = ↑(g.integral h) ∧ Integrable (g.kernel h) (nu Plane g.β) := by
  have H := ScalarAPI.law c.ordinary_law rfl a.site (c.ordinary_gap a) g.pos
    g.r (g.leg h ∘ some) (fun i => hh _) (g.leg h none)
  exact ⟨H.with_last (hh _), H.integrable_with (hh _)⟩

variable [Bridge]

lemma cost_eq (hh : ∀ w, h w < g.r.2) :
    cost c.ordinary (a.site g.r.1) (a.site ∘ g.y) g.A (g.b h) = ↑(g.integral h) := by
  rw [← (g.law c a hh).1, ← Bridge.eq]
  unfold cost sheet
  congr 2
  funext i k
  cases i <;> simp [bonus]

private lemma interior (hh : ∀ w, h w < g.r.2) :
    ∀ᶠ v : Option W → ℝ in 𝓝 0, 0 ≤ v →
      cost c.ordinary (a.site g.r.1) (a.site ∘ g.y) g.A (g.b h + v) ∈
        Set.Ico (↑(g.integral h)) ⊤ := by
  have ev : ∀ᶠ v : Option W → ℝ in 𝓝 0, ∀ w, h w + g.β * v w < g.r.2 := by
    rw [eventually_all]
    intro w
    refine (isOpen_lt (f := fun v : Option W → ℝ => h w + g.β * v w)
      (by fun_prop) (continuous_const (y := g.r.2))).eventually_mem ?_
    simpa using hh w
  filter_upwards [ev] with v hv pos
  let h' w := h w + g.β * v w
  have cmp : h ≤ h' := fun w => le_add_of_nonneg_right (mul_nonneg g.pos.le (pos w))
  have e : g.b h + v = g.b h' := by
    ext w; simp [b,h',add_div,g.pos.ne']
  rw [e, g.cost_eq c a hv]
  exact ⟨EReal.coe_le_coe_iff.mpr (integral_mono (g.law c a hh).2
    (g.law c a hv).2 (g.kernel_mono cmp)), EReal.coe_lt_top _⟩

variable [API]

lemma amplify {h' : Option W → ℝ}
    (hh : ∀ w, h w < g.r.2) (hh' : ∀ w, h' w < g.r.2)
    (he : ∀ w, h' (some w) = h (some w)) {f : ℕ → ℝ} (hf : Slow f) :
    ∃ d, 0 ≤ d ∧
      g.integral h + d * ((h' none - h none) / g.β) ≤ g.integral h' ∧
      g.model c a h 0 ≤ g.model c a h f + ↑(geo d f) := by
  have ev := g.interior c a hh
  obtain ⟨d,hd,_,sup,pen⟩ := API.amplify (L := 0) c.ordinary_law Penalty.loss_trivial
    (g.cost_eq c a hh)
    (by filter_upwards [ev] with v hv pos using by simpa using (hv pos).1)
    (by
      have t : Tendsto (fun x : ℝ => fun _ : Option W => x) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_pi_nhds.mpr fun _ => nhdsWithin_le_nhds)
      obtain ⟨ε,i,hε⟩ := ((t.eventually ev).and self_mem_nhdsWithin).exists
      have hε : 0 < ε := hε
      exact ⟨_, hε, (i (fun _ => hε.le)).2⟩)
  refine ⟨d none, hd none, ?_, ?_⟩
  · specialize sup (g.b h' - g.b h)
    rw [add_sub_cancel, g.cost_eq c a hh', EReal.coe_le_coe_iff] at sup
    simpa [Fintype.sum_option, b, he, sub_div] using sup
  · have e : bonus f (none : Option W) = fun k => -1 * f k := by ext; simp [bonus]
    have e' (w : W) : bonus f (some w) = fun _ => 0 := rfl
    specialize pen (bonus f) (by
      rintro (_|w)
      · rw [e]; exact hf.mul _
      · exact slow_const 0)
    have z (w) := geo_const (hd w) 0
    simp only [zero_mul, sub_zero, Fintype.sum_option, e, geo_mul,
      e', z, Finset.sum_const_zero, add_zero] at pen
    rw [(g.law c a hh).1, ← Bridge.eq]
    refine le_trans ?_ (add_le_add pen le_rfl)
    rw [← EReal.coe_add, neg_one_mul, neg_add_cancel_right]

end Gas
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
