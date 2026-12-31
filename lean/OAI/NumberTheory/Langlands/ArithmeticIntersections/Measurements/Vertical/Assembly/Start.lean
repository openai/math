module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Thin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaBand
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Starting a reading and passing readings across secant splits
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}

open Model

/-- A pair of bounding vertical rays. -/
def Rails (R : Price → Prop) (n : ℕ) : Prop :=
  R (vert 1 (-radius n)) ∧ R (vert (-1) (-radius n))

lemma Rails.fence {R n} (h : Rails R n) : Fence R {q | |q.im| < radius n} := by
  have e : {q : Plane | |q.im| < radius n} =
      side (vert 1 (-radius n)) ∩ side (vert (-1) (-radius n)) := by
    ext
    simp [abs_lt, and_comm]
    intro _; constructor <;> intro <;> linarith
  rw [e]
  exact (Fence.single h.1 (Data.vert_fst_ne _) (neg_ne_zero.mpr (radius_pos n).ne')).inter
    (.single h.2 (Data.vert_fst_neg_ne _) (neg_ne_zero.mpr (radius_pos n).ne'))

namespace Data

variable {d : Data p N L} [Law d] {w : d.W} {t : ℝ} {x y : d.Z} {a : Apt N}
    {f g : Price}

lemma Compact.rails (hx : d.Compact w x) (a) : ∃ n, Rails (d.Ray w a x) n := by
  obtain ⟨_, _, c, C, l, r⟩ := hx
  obtain ⟨n, hl, hr⟩ := (Name.tendsto_radius.eventually
    ((eventually_ge_atTop (-c)).and (eventually_ge_atTop C))).exists
  exact ⟨n, (r.mono le_rfl hr).ray _, (l.mono le_rfl (neg_le.mp hl)).ray _⟩

open Topology

private lemma strip_integral {f : Price} (hf : f.2 < 0) (M : ℝ) :
    ∫⁻ q in {q : Plane | |q.im| < M}, ENNReal.ofReal (eval f q) ∂(Λ Plane) < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono fun q => ENNReal.ofReal_le_ofReal (le_posPart (eval f q))) ?_
  exact Integrable.lintegral_lt_top
    (Λ_integrableOn_affine_pos_band _ M (fun _ h => le_of_lt h) f.1 hf)

private lemma low_cost {M : ℝ} {f g : Price} {b ε : ℝ} (hb : f.2 - b < g.2)
    (he : 0 < ε) :
    ∃ c ≥ b,
      ∫⁻ q in {q : Plane | |q.im| < M}, ENNReal.ofReal (eval (lower f c) q - eval g q)
        ∂(Λ Plane) < ENNReal.ofReal ε := by
  let μ := (Λ Plane).restrict {q : Plane | |q.im| < M}
  let h c q := ENNReal.ofReal (eval (lower f c - g) q)
  have lim : Tendsto (fun n : ℕ => ∫⁻ q, h (b+n) q ∂μ) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    apply tendsto_lintegral_of_dominated_convergence (h b)
    · exact fun _ => (continuous_eval _).measurable.ennreal_ofReal
    · intro n
      exact Eventually.of_forall fun q => ENNReal.ofReal_le_ofReal (by simp; linarith)
    · exact (strip_integral (sub_neg.mpr hb) M).ne
    · refine Eventually.of_forall fun q => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (eval f q - b - eval g q))] with n hn
      exact (ENNReal.ofReal_of_nonpos (by rw [eval_sub, eval_lower]; linarith)).symm
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))).exists
  exact ⟨b+n, by simp, by simpa only [h, μ, eval_sub] using hn⟩

/-- With arbitrarily small budget, start with a low reading at any site. -/
lemma Compact.start (hx : d.Compact w x) (a) (f : Price) {ε} (he : 0 < ε) :
    ∃ u, d.Cost w u ε ∧ ∃ c, 0 ≤ c ∧ d.Secured u a x (lower f c) := by
  obtain ⟨n, rails⟩ := hx.rails a
  obtain ⟨g, hg⟩ := (hx.live 0).secured a
  obtain ⟨b, hb⟩ := exists_gt (max 0 (f.2 - g.2))
  obtain ⟨hb, hb'⟩ := max_lt_iff.mp hb
  obtain ⟨c, hc, cost⟩ := low_cost (M := radius n)
    (show f.2 - b < g.2 by linarith) he
  obtain ⟨_, k, h⟩ := hg.increment (hx.live 0) rails.fence
    (fun _ => by rw [lower_snd]; linarith) cost
  exact ⟨_, k, _, hb.le.trans hc, h⟩

/-- A compact null signal has all prices. -/
lemma Compact.secured_null (hx : d.Compact w x) (h : d.Null w t x) (a f) :
    d.Secured w a x f := by
  have ray : d.Ray w a x (vert 0 1) := by
    refine ⟨vert t 0, fun r _ => ?_⟩
    rw [smul_vert, mul_zero, vert_add, add_zero]
    exact (h _).secured a
  apply BaseLaw.read_reflect h.live
  intro ε he
  obtain ⟨_, k, c, hc, hg⟩ := hx.start a f he
  have g := hg.along (h.live.extend k.le) (ray.extend h.live k.le) hc
  rw [show lower f c + c • vert 0 1 = f by
    ext <;> simp [vert]] at g
  exact ⟨_, k, g⟩

variable [Nontrivial N]

lemma Secured.of_null (hf : d.Secured w a x f) (hx : d.Compact w x)
    (hy : d.Compact w y) (h : d.Null w t (x-y)) : d.Secured w a y f := by
  simpa using hf.sub ((hx.sub hy).secured_null h a f) hx (hx.sub hy)

/-- Prices pass to both sides of opposite rays, provided one side has
a noncentral guard. -/
lemma secant {h k : Price}
    (hx : d.Compact w x) (hy : d.Compact w y)
    (rx : d.Ray w a x h) (ry : d.Ray w a y (-h)) (hd : h.1 ≠ 0)
    (rk : d.Ray w a x k) (kd : k.1 ≠ 0) (kb : 0 < k.2)
    (hf : d.Secured w a (x+y) f) :
    d.Secured w a x f ∧ d.Secured w a y f := by
  suffices h : d.Secured w a x f from ⟨h, by simpa using hf.sub h (hx.add hy) hx⟩
  apply (hx.live 0).secured_of_lower
  intro b hb
  apply BaseLaw.read_reflect (hx.live 0)
  intro ε he
  obtain ⟨_, c, _, _, hg⟩ := (hx.add hy).start a (f-h) (half_pos he)
  obtain ⟨_, c', _, hn, low⟩ := (hx.extend c.le).start a (lower f b) (half_pos he)
  have le := c.le.trans c'.le
  have live := (hx.add hy).live 0
  have hf := hf.extend live le
  obtain ⟨r, hr, sec⟩ := hf.short (hg.extend (live.extend c.le) c'.le) (live.extend le) hb
  refine ⟨_, (BaseLaw.cost_trans c c').mono (by simp),
    secant_bootstrap (hx.extend le) (hy.extend le)
      (Fence.single (rk.extend (hx.live 0) le) kd kb.ne') (by simpa using kb.le)
      ((rx.extend (hx.live 0) le).smul hr.le) ?_ ?_
      (hf.drop (live.extend le) hb.le) sec hn low⟩
  · rw [← smul_neg]; exact (ry.extend (hy.live 0) le).smul hr.le
  · exact smul_ne_zero hr.ne' hd

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
