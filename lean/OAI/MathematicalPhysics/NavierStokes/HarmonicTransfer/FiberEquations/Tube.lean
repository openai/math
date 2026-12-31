module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Definition
import OAI.Analysis.AsymptoticField.TaylorChangeOfVariables
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Leibniz

/-!
# Evaluation and primitives over a collar

We use a Taylor formula throughout an open tube. These operations
act on many different tiles, including packetized ones, and can even
be applied over the layer. The same chain rule holds throughout:
what matters is that the operations are defined by a bounded
derivation and that the restriction to the central surface is
an algebra morphism. Here we isolate that algebra.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField

variable [Scale]

namespace Tube

open Column

variable {B C : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing C] [NormedAlgebra 𝓒 C]
  (c : Tube B C)

/-- Tube with bounded transverse derivative and nonexpanding trace. -/
class Sound : Prop where
  dh_mul (f g) : c.dh (f * g) = c.dh f * g + f * c.dh g
  tr_mul (f g) : c.tr (f * g) = c.tr f * c.tr g
  tr_one : c.tr 1 = 1
  norm_dh (f) : ‖c.dh f‖ ≤ reach⁻¹ * ‖f‖
  norm_tr (f) : ‖c.tr f‖ ≤ ‖f‖

export Sound (dh_mul tr_mul tr_one norm_dh norm_tr)

/-! ## Coefficient recurrence -/

theorem coeff_apply (n : ℕ) (f : C) :
    c.coeff n f = (n.factorial : 𝓒)⁻¹ • c.tr ((c.dh ^ n) f) := rfl

theorem term_apply (h : B) (n : ℕ) (f : C) :
    c.term h n f = h ^ n * c.coeff n f := rfl

theorem intTerm_apply (h : B) (n : ℕ) (f : C) :
    c.intTerm h n f = ((n + 1 : ℕ) : 𝓒)⁻¹ • (h * c.term h n f) := rfl

theorem coeff_zero (f : C) : c.coeff 0 f = c.tr f := by
  simp [coeff_apply]

theorem coeff_succ (n : ℕ) (f : C) :
    c.coeff (n + 1) f = ((n + 1 : ℕ) : 𝓒)⁻¹ • c.coeff n (c.dh f) := by
  rw [coeff_apply, coeff_apply, pow_succ, Nat.factorial_succ, Nat.cast_mul,
    mul_inv, mul_smul]
  rfl

theorem term_zero (h : B) (f : C) :
    c.term h 0 f = c.tr f := by
  rw [term_apply, pow_zero, one_mul, coeff_zero]

theorem term_succ (h : B) (n : ℕ) (f : C) :
    c.term h (n + 1) f = c.intTerm h n (c.dh f) := by
  rw [intTerm_apply, term_apply, term_apply, pow_succ', coeff_succ, mul_smul_comm, mul_assoc]

/-! ## Convergence and fundamental theorem -/

private theorem intTerm_bound (h : B) (n : ℕ) (f : C) :
    ‖c.intTerm h n f‖ ≤ ‖h‖ * ‖c.term h n f‖ := by
  rw [intTerm_apply, norm_smul, norm_inv, norm_natCast_col (Nat.succ_ne_zero _), inv_one, one_mul]
  exact norm_mul_le ..

omit [Scale] [NormedAlgebra 𝓒 B] in
private theorem geo {h : B} (hh : ‖h‖ < reach) :
    Summable (fun n : ℕ => (‖h‖ * reach⁻¹) ^ n) := by
  simp only [← div_eq_mul_inv]
  exact summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) reach_pos.le)
    ((div_lt_one reach_pos).2 hh)

section
variable [c.Sound]

private theorem norm_term (h : B) (n : ℕ) (f : C) :
    ‖c.term h n f‖ ≤ (‖h‖ * reach⁻¹) ^ n * ‖f‖ := by
  have := reach_pos
  induction n generalizing f with
  | zero => rw [term_zero, pow_zero, one_mul]; exact c.norm_tr _
  | succ n ih =>
    rw [term_succ, pow_succ, mul_assoc, mul_assoc, mul_left_comm]
    exact (c.intTerm_bound ..).trans (mul_le_mul_of_nonneg_left
      ((ih _).trans (mul_le_mul_of_nonneg_left (c.norm_dh f) (by positivity))) (norm_nonneg _))

section Sums

variable [CompleteSpace B] {h : B}

/-- Sum a geometrically bounded operator series and evaluate it. -/
private theorem sum_apply {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓒 X]
    [NormedAddCommGroup Y] [NormedSpace 𝓒 Y] [CompleteSpace Y]
    (T : ℕ → X →L[𝓒] Y) {w : ℕ → ℝ} (hs : Summable w) (hw : ∀ n, 0 ≤ w n)
    (h : ∀ n x, ‖T n x‖ ≤ w n * ‖x‖) (x : X) :
    HasSum (fun n => T n x) ((∑' n, T n) x) :=
  (ContinuousLinearMap.apply 𝓒 Y x).hasSum
    (hs.of_norm_bounded (fun n => (T n).opNorm_le_bound (hw n) (h n))).hasSum

theorem hasSum_eval (hh : ‖h‖ < reach) (f : C) :
    HasSum (fun n => c.term h n f) (c.eval h f) := by
  have := reach_pos
  exact sum_apply _ (geo hh) (fun n => by positivity) (c.norm_term h) f

theorem hasSum_prim (hh : ‖h‖ < reach) (f : C) :
    HasSum (fun n => c.intTerm h n f) (c.prim h f) := by
  have := reach_pos
  refine sum_apply _ ((geo hh).mul_left ‖h‖) (fun n => by positivity) (fun n g => ?_) f
  rw [mul_assoc]
  exact (c.intTerm_bound ..).trans (mul_le_mul_of_nonneg_left (c.norm_term ..) (norm_nonneg h))

/-- Fundamental theorem of calculus along the collar. -/
theorem prim_dh (hh : ‖h‖ < reach) (f : C) :
    c.prim h (c.dh f) = c.eval h f - c.tr f := by
  apply (c.hasSum_prim hh _).unique
  simpa only [term_succ, Finset.sum_range_one, term_zero] using
    (hasSum_nat_add_iff' 1).2 (c.hasSum_eval hh f)

theorem eval_eq (hh : ‖h‖ < reach) (f : C) :
    c.eval h f = c.tr f + c.prim h (c.dh f) := by
  rw [c.prim_dh hh, add_sub_cancel]

theorem eval_const (hh : ‖h‖ < reach) {f : C} (hf : c.dh f = 0) :
    c.eval h f = c.tr f := by
  rw [c.eval_eq hh, hf, map_zero, add_zero]

theorem prim_one (hh : ‖h‖ < reach) : c.prim h 1 = h := by
  have h1 : c.dh 1 = 0 := Leibniz.one c.dh_mul
  apply (c.hasSum_prim hh 1).unique
  refine (hasSum_single 0 (f := fun n => c.intTerm h n 1) ?_).trans ?_
  · rintro (_ | n) hn
    · exact (hn rfl).elim
    rw [intTerm_apply, term_succ, h1, map_zero, mul_zero, smul_zero]
  · simp [intTerm_apply, term_zero, c.tr_one]

theorem prim_zero_height (f : C) : c.prim 0 f = 0 := by
  rw [← (c.hasSum_prim (norm_zero.trans_lt reach_pos) f).tsum_eq]
  simp [intTerm_apply]

theorem eval_zero_height (f : C) : c.eval 0 f = c.tr f := by
  rw [c.eval_eq (norm_zero.trans_lt reach_pos), prim_zero_height, add_zero]

end Sums

/-! ## Multiplication -/

/- We can use the multi-variable translation lemma with just one derivation.
First we identify the coefficient version there with our version. -/

omit [c.Sound] in
private theorem as_translate (n : ℕ) (f : C) :
    c.tr (TaylorSubstitution.coeff (fun _ : Unit => c.dh) (fun _ => 1) n f) = c.coeff n f := by
  induction n generalizing f with
  | zero => rw [TaylorSubstitution.coeff_zero, coeff_zero]
  | succ n ih => rw [TaylorSubstitution.coeff_succ, coeff_succ]; simp [ih]

theorem coeff_mul (n : ℕ) (f g : C) :
    c.coeff n (f * g) =
      ∑ p ∈ Finset.antidiagonal n, c.coeff p.1 f * c.coeff p.2 g := by
  rw [← c.as_translate, TaylorSubstitution.coeff_mul, map_sum]
  · exact Finset.sum_congr rfl fun p _ => by rw [c.tr_mul, c.as_translate, c.as_translate]
  · exact fun m => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  · exact fun _ => c.dh_mul

private theorem term_mul (h : B) (n : ℕ) (f g : C) :
    c.term h n (f * g) =
      ∑ p ∈ Finset.antidiagonal n, c.term h p.1 f * c.term h p.2 g := by
  rw [term_apply, coeff_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp => by
    rw [term_apply, term_apply, ← Finset.mem_antidiagonal.mp hp, pow_add, mul_mul_mul_comm]

/-- Evaluation is multiplicative. -/
theorem eval_mul [CompleteSpace B] {h : B} (hh : ‖h‖ < reach) (f g : C) :
    c.eval h (f * g) = c.eval h f * c.eval h g := by
  simp only [← (c.hasSum_eval hh _).tsum_eq]
  have hb (f : C) : Summable (fun n => ‖c.term h n f‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => c.norm_term ..) ((geo hh).mul_right _)
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hb f) (hb g)]
  exact tsum_congr fun n => c.term_mul h n f g

private theorem term_const_mul (h : B) {f : C} (hf : c.dh f = 0) (g : C) (n : ℕ) :
    c.term h n (f * g) = c.tr f * c.term h n g := by
  induction n generalizing g with
  | zero => rw [term_zero, term_zero, c.tr_mul]
  | succ n ih =>
    rw [term_succ, c.dh_mul, hf, zero_mul, zero_add, intTerm_apply, term_succ,
      intTerm_apply, ih, mul_smul_comm, mul_left_comm]

theorem prim_const_mul [CompleteSpace B] {h : B} (hh : ‖h‖ < reach)
    {f : C} (hf : c.dh f = 0) (g : C) :
    c.prim h (f * g) = c.tr f * c.prim h g := by
  refine (c.hasSum_prim hh _).unique (((c.hasSum_prim hh g).mul_left _).congr_fun fun n => ?_)
  rw [intTerm_apply, intTerm_apply, c.term_const_mul h hf, mul_smul_comm, mul_left_comm]

end

/-! ## Chain rule -/

/-- Compatible derivations, e.g., the transverse-independent time derivation
on both base and collar. Also allowed: `D = 0`, for layer-fiber differentiation. -/
structure Pair (c : Tube B C) (D : C →L[𝓒] C) (d : B →L[𝓒] B) : Prop where
  deriv (f g) : d (f * g) = d f * g + f * d g
  trace (f) : d (c.tr f) = c.tr (D f)
  comm (f) : D (c.dh f) = c.dh (D f)

namespace Pair

variable {c} {D : C →L[𝓒] C} {d : B →L[𝓒] B}

theorem coeff (r : Pair c D d) (n : ℕ) (f : C) :
    d (c.coeff n f) = c.coeff n (D f) := by
  induction n generalizing f with
  | zero => rw [coeff_zero, coeff_zero, r.trace]
  | succ n ih => rw [coeff_succ, coeff_succ, map_smul, ih, r.comm]

theorem intTerm (r : Pair c D d) (h : B) (n : ℕ) (f : C) :
    d (c.intTerm h n f) = c.intTerm h n (D f) + d h * c.term h n f := by
  simp only [intTerm_apply, term_apply, ← mul_assoc, ← pow_succ']
  rw [Nat.cast_add_one, Leibniz.intTerm d r.deriv, r.coeff, mul_smul_comm, mul_assoc, add_comm]

variable [c.Sound] [CompleteSpace B] {h : B}

/-- Chain rule for a primitive. -/
theorem prim (r : Pair c D d) (hh : ‖h‖ < reach) (f : C) :
    d (c.prim h f) = c.prim h (D f) + d h * c.eval h f := by
  refine (d.hasSum (c.hasSum_prim hh f)).unique ?_
  simp only [r.intTerm]
  exact (c.hasSum_prim hh _).add ((c.hasSum_eval hh _).mul_left _)

/-- Chain rule for evaluation. -/
theorem eval (r : Pair c D d) (hh : ‖h‖ < reach) (f : C) :
    d (c.eval h f) = c.eval h (D f) + d h * c.eval h (c.dh f) := by
  rw [c.eval_eq hh, map_add, r.trace, r.prim hh, r.comm, ← add_assoc, ← c.eval_eq hh]

end Pair

/-! ## Mapping into another algebra -/

variable [c.Sound] {E : Type} [NormedCommRing E] (π : B →+* E)

theorem hasSum_map_eval [CompleteSpace B] (hπ : Continuous π)
    {h : B} (hh : ‖h‖ < reach) (f : C) :
    HasSum (fun n => π h ^ n * π (c.coeff n f)) (π (c.eval h f)) :=
  ((c.hasSum_eval hh f).map π hπ).congr_fun fun n => by
    rw [Function.comp_apply, term_apply, map_mul, map_pow]

variable [NormedAlgebra 𝓒 E]

theorem map_prim [CompleteSpace B] (hπ : Continuous π)
    {h : B} (hh : ‖h‖ < reach) (f : C) :
    π (c.prim h f) = ∑' n : ℕ, ((n + 1 : ℕ) : 𝓒)⁻¹ • (π h ^ (n + 1) * π (c.coeff n f)) := by
  rw [← ((c.hasSum_prim hh f).map π hπ).tsum_eq]
  exact tsum_congr fun n => by
    rw [Function.comp_apply, intTerm_apply, term_apply, ← mul_assoc, ← pow_succ',
      map_inv_natCast_smul π 𝓒 𝓒, map_mul, map_pow]

end Tube

/-! ## Columns and compatibility with a page -/

namespace Column

variable {X B L C E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing C] [NormedAlgebra 𝓒 C]
  [NormedCommRing E]
  (c : Column X B C E) (p : Page X B L E)

/-- Horizontal derivative, at fixed height. -/
abbrev D : Axis → C →L[𝓒] C
  | .time => c.dt
  | .space => c.dx
  | .angle => c.da

/-- Algebraic properties supplementing `Tube.Sound`. -/
class Sound : Prop where
  D_mul (i f g) : c.D i (f * g) = c.D i f * g + f * c.D i g
  D_comm (i j f) : c.D i (c.D j f) = c.D j (c.D i f)
  D_dh (i f) : c.D i (c.dh f) = c.dh (c.D i f)
  lift_mul (f g) : c.lift (f * g) = c.lift f * c.lift g
  lift_one : c.lift 1 = 1
  tr_lift (f) : c.tr (c.lift f) = f
  dh_lift (f) : c.dh (c.lift f) = 0
  tr_H : c.tr c.H = 0
  D_H (i) : c.D i c.H = 0
  dh_H : c.dh c.H = 1

export Sound (D_mul D_comm D_dh lift_mul lift_one tr_lift dh_lift tr_H D_H dh_H)

/-- Column derivatives are local over a patch of the page and
intertwine with page derivatives by lifting and taking traces. -/
class Works [TopologicalSpace X] : Prop where
  D_lift (i f) : c.D i (c.lift f) = c.lift (p.dh i f)
  tr_D (i f) : c.tr (c.D i f) = p.dh i (c.tr f)
  ev_tr {x} (hx : x ∈ p.dom) (f) : p.ev x (c.tr f) = c.ev x 0 f
  ev_lift {x} (hx : x ∈ p.dom) {h} (hh : ‖h‖ < reach) (f) : c.ev x h (c.lift f) = p.ev x f
  over_D (i) {s f g} : p.Patch s → c.Over s f g → c.Over s (c.D i f) (c.D i g)
  over_dh {s f g} : s ⊆ p.dom → c.Over s f g → c.Over s (c.dh f) (c.dh g)
  page_norm_lift (f) : ‖p.lift f‖ ≤ ‖f‖

export Works (D_lift tr_D ev_tr ev_lift over_D over_dh)

section

variable [c.toTube.Sound] [c.Sound] [CompleteSpace B]

theorem eval_lift {h : B} (hh : ‖h‖ < reach) (f : B) :
    c.eval h (c.lift f) = f := by
  rw [c.eval_const hh (c.dh_lift f), c.tr_lift]

theorem eval_H {h : B} (hh : ‖h‖ < reach) : c.eval h c.H = h := by
  rw [c.eval_eq hh, c.tr_H, c.dh_H, c.prim_one hh, zero_add]

end

/-! ## Quantities in the jump updates -/

/-- Integrated longitudinal current. -/
def K (w : Wall B) (h : B) (v : Trip C) : B :=
  c.prim h (c.fluxX w v)

/-- Integrated angular current. -/
def G (w : Wall B) (h : B) (v : Trip C) : B :=
  c.prim h (c.fluxA w v)

/-- The part of the pressure at a graph remaining after subtracting
the negative time derivative of the potential at the reference.
For a stationary wall. -/
def b (w : Wall B) (h : B) (v : Trip C) : B :=
  - c.prim h (c.dt ((c.wall w).normal v))
    - (2⁻¹ : 𝓒) • (v.via (c.eval h)).square

end Column
end HarmonicTransfer.FiberEquations

end

end OAI.MathematicalPhysics.NavierStokes
