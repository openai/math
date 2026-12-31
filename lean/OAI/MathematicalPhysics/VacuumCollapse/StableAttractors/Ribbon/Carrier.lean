module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff

/-!
# Differentiating with the carrier

Evaluate circle fields at a fast phase (plus an arbitrary offset).
Spatial derivatives become `Inner.cov`. In particular this writes
`Lin.circle` intrinsically on space × phase (`Inner.lin_circle`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public noncomputable section

open Filter Topology

def Span.shift (s : Span) (z : X 4 × ℝ) : ℝ :=
  z.2 - z.1 0 / s.lam

namespace Inner
open scoped Est PD
open scoped Accelerate

abbrev CirclePt := X 4 × ℝ

def ξ (s : Span) : X 4 := Pi.single 0 s.lam⁻¹

/-- Tube derivative including phase. -/
def cov {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Span) (i : Fin 4) (f : CirclePt → E) (z : CirclePt) : E :=
  pd (.inl i) f z + ξ s i • pd (.inr ()) f z

def phase (s : Span) (ψ : ℝ) (x : X 4) : CirclePt :=
  (x, x 0 / s.lam + ψ)

lemma phase_shift (s : Span) (z : CirclePt) : phase s (s.shift z) z.1 = z := by
  simp only [phase, Span.shift, add_sub_cancel, Prod.mk.eta]

lemma shift_phase (s : Span) (ψ : ℝ) (x : X 4) : s.shift (phase s ψ x) = ψ := by
  simp only [Span.shift, phase, add_sub_cancel_left]

variable {k : ℕ∞} {s : Span} {ψ : ℝ} {x : X 4} {z : CirclePt}

lemma cat_phase : CAt k (phase s ψ) x := by
  unfold phase
  simp only [div_eq_mul_inv]
  est

lemma pd_phase (i : Fin 4) :
    pd i (phase s ψ) x = axis CirclePt (.inl i) + ξ s i • axis CirclePt (.inr ()) := by
  unfold phase
  simp only [div_eq_mul_inv]
  pdiff
  by_cases hi : i = 0 <;> simp [ξ, hi, eq_comm]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : CirclePt → E}

lemma pd_comp_phase (i : Fin 4) (hf : DifferentiableAt ℝ f (phase s ψ x)) :
    pd i (fun y => f (phase s ψ y)) x = cov s i f (phase s ψ x) := by
  rw [pd_chain i hf cat_phase.diff1, pd_phase, map_add, map_smul]
  rfl

/-- Evaluate on the phase selected by a circle point. -/
def eval (s : Span) (z : CirclePt) (f : CirclePt → E) (y : X 4) : E :=
  f (phase s (s.shift z) y)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma eval_eq (s : Span) (z : CirclePt) (f : CirclePt → E) :
    eval s z f z.1 = f z := congrArg f (phase_shift s z)

lemma cat_eval (s : Span) (hf : CAt k f z) : CAt k (eval s z f) z.1 :=
  CAt.chain (f := phase s (s.shift z)) (g := f) (by rw [phase_shift]; exact hf) cat_phase

lemma pd_eval_cov (s : Span) (i : Fin 4) (hf : DifferentiableAt ℝ f z) :
    pd i (eval s z f) z.1 = cov s i f z := by
  unfold eval
  rw [pd_comp_phase, phase_shift]
  rwa [phase_shift]

lemma phase_tendsto (s : Span) (z : CirclePt) :
    Tendsto (phase s (s.shift z)) (𝓝 z.1) (𝓝 z) := by
  simpa only [ContinuousAt, phase_shift] using
    (cat_phase (s := s) (ψ := s.shift z) (x := z.1) (k := 0)).continuousAt

lemma hes_eval (s : Span) (hf : CAt 2 f z) (i j : Fin 4) :
    pd i (pd j (eval s z f)) z.1 = cov s i (cov s j f) z := by
  have hc : CAt 1 (cov s j f) z := by unfold cov; est
  rw [← pd_eval_cov s i hc.diff1]
  apply pd_congr
  filter_upwards [(phase_tendsto s z).eventually (hf.ev (by simp))] with y hy
  exact pd_comp_phase j (hy.diff (by decide))

lemma circle_apply_eval (s : Span) (L : Lin E) (f : CirclePt → E) (z : CirclePt) :
    L.circle s f z = L.apply (eval s z f) z.1 := by
  have h : (fun y => f (y, z.2 + (y 0 - z.1 0) / s.lam)) = eval s z f := by
    funext y
    rw [eval, phase, Span.shift, sub_div, add_sub_left_comm]
  rw [Lin.circle, h]

lemma lin_circle (s : Span) (L : Lin E) (hf : CAt 2 f z) :
    L.circle s f z = (∑ i, ∑ j, L.a z.1 i j • cov s i (cov s j f) z) +
      (∑ i, L.b z.1 i (cov s i f z)) + L.c z.1 (f z) := by
  rw [circle_apply_eval]
  simp only [Lin.apply, hes_eval s hf, pd_eval_cov s _ (hf.diff (by decide)), eval_eq]

end Inner

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
