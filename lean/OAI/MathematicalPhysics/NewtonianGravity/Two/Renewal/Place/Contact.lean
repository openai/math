module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place.Compile
public import OAI.MathematicalPhysics.NewtonianGravity.Cplx.CplxLinear
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Power
import Mathlib.Analysis.Complex.Schwarz
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.Extension
import OAI.MathematicalPhysics.NewtonianGravity.Chart

/-!
# Entire words and Hermite interpolation

This is to obtain high precision simultaneous placement by controlling values
on complex collars through long concatenations of resize operations. The whole
path will stay polynomially bounded on a **fixed** collar. Real `C^k` bounds
then follow by Cauchy only at the very end (see the reduction to data units in
`Compile`).

First: elementary algebra complexifying the generators and estimates
for bounded words at a single scale. Then: exact jet interpolation
(see “Hermite interpolation” below for strategy).
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place

set_option maxSynthPendingDepth 3

open Set Filter Metric Cplx
open scoped ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

variable {d : ℕ}

local notation "P" => PC d
local notation "Z" => Cplx (PC d)

@[expose] public section

/-- Entire maps agreeing on real inputs. -/
theorem via_real {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f g : Cplx E → F}
    (hf : ContDiff ℂ ω f) (hg : ContDiff ℂ ω g)
    (he : ∀ x, f (ofReal x) = g (ofReal x)) (z : Cplx E) :
    f z = g z :=
  eqOn_ofReal hf.analyticOnNhd hg.analyticOnNhd isPreconnected_univ
    (x := 0) (mem_univ _) (Eventually.of_forall he) (mem_univ _)

/-! ## Power shears -/

/-- Linear functional cutting out the invariant planes of a shear. -/
def plane (v : P) : Z →L[ℂ] ℂ :=
  Cplx.lift (Complex.ofRealCLM.comp (std d v))

theorem plane_real (v x : P) : plane v (ofReal x) = std d v x :=
  lift_ofReal _ x

theorem plane_self (v : P) : plane v (ofReal v) = 0 := by
  rw [plane_real, std_apply, sub_self, Complex.ofReal_zero]

def wave (v : P) (m : ℕ) (z : Z) : Z :=
  plane v z ^ m • ofReal v

/-- Displace by a power of a linear functional. -/
def shear (v : P) (m : ℕ) (t : ℝ) (z : Z) : Z :=
  z + t • wave v m z

theorem shear_apply (v : P) (m : ℕ) (t : ℝ) (z : Z) :
    shear v m t z = z + ((t : ℂ) * plane v z ^ m) • ofReal v := by
  rw [mul_smul, Complex.coe_smul]
  rfl

private theorem cd_wave (v : P) (m : ℕ) : ContDiff ℂ ω (wave v m) :=
  ((plane v).contDiff.pow m).fun_smul contDiff_const

theorem cd_shear (v : P) (m : ℕ) (t : ℝ) : ContDiff ℂ ω (shear v m t) :=
  contDiff_id.add ((cd_wave v m).const_smul t)

private theorem wave_real (v x : P) (m : ℕ) :
    wave v m (ofReal x) = ofReal (std d v x ^ m • v) := by
  rw [wave, plane_real, ← Complex.ofReal_pow, Complex.coe_smul, ofReal_smul]

theorem shear_real (v : P) (m : ℕ) (t : ℝ) (x : P) :
    shear v m t (ofReal x) = ofReal (x + (t * std d v x ^ m) • v) := by
  rw [shear, wave_real, mul_smul, ← ofReal_smul, ← ofReal_add]

/-! ## Complex action -/

/-- Complex field of the generator. Mixed term written by polarization. -/
def cX : Gen d → Z → Z
  | .ct => fun _ => 0
  | .q i => wave (-eP i) 0
  | .p i => wave (eQ i) 0
  | .qs i => wave (-eP i) 1
  | .ps i => wave (eQ i) 1
  | .qc i => wave (-eP i) 2
  | .pc i => wave (eQ i) 2
  | .mix i j =>
    let u := -eP i
    let v := -eP j
    fun z => (wave (u + v) 1 z - wave u 1 z) - wave v 1 z

private theorem cd_cX (g : Gen d) : ContDiff ℂ ω (cX g) := by
  cases g with
  | ct => exact contDiff_const
  | mix => exact ((cd_wave ..).sub (cd_wave ..)).sub (cd_wave ..)
  | _ => exact cd_wave ..

private theorem std_q (i : Fin d) (x : P) : std d (-eP i) x = x.1 i := by
  rw [map_neg, neg_apply, std_eP, neg_neg]

private theorem cX_real (g : Gen d) (x : P) : cX g (ofReal x) = ofReal (g.X x) := by
  cases g <;>
    simp only [cX, Gen.X, wave_real, ofReal_zero, ← ofReal_sub, pow_one, pow_zero, one_smul,
      map_add, add_apply, std_q, std_eQ, smul_neg]
  -- Cross term.
  rw [add_smul, smul_add, smul_add, smul_neg, smul_neg, smul_neg, smul_neg]
  exact congrArg ofReal (by abel)

def step (g : Gen d) (t : ℝ) (z : Z) : Z := z + t • cX g z

theorem cd_step (g : Gen d) (t : ℝ) : ContDiff ℂ ω (step g t) :=
  contDiff_id.add ((cd_cX g).const_smul _)

theorem step_real (g : Gen d) (t : ℝ) (x : P) :
    step g t (ofReal x) = ofReal (g.step t x) := by
  rw [step, cX_real, ← ofReal_smul, ← ofReal_add, Gen.step]

theorem step_add (g : Gen d) (s t : ℝ) (z : Z) :
    step g (s + t) z = step g t (step g s z) :=
  via_real (cd_step ..) ((cd_step ..).comp (cd_step ..)) (fun _ => by
    rw [Function.comp_apply, step_real, step_real, step_real, Gen.step_add]) z

theorem step_scale {S : ℝ} (hS : S ≠ 0) (g : Gen d) (t : ℝ) (z : Z) :
    step g (factor S g * t) (S • z) = S • step g t z :=
  via_real ((cd_step ..).comp (contDiff_id.const_smul S)) ((cd_step ..).const_smul S)
    (fun _ => by
      rw [Function.comp_apply, id_eq, ← ofReal_smul, step_real, step_real, factor_step hS,
        ofReal_smul]) z

/-- One of the two axes slides through a step. -/
theorem step_slide (g : Gen d) (i : Fin d) :
    (∀ s t z, step g t (z + ofReal ((s : ℝ) • eQ i)) =
      step g t z + ofReal (s • eQ i)) ∨
    (∀ s t z, step g t (z + ofReal ((s : ℝ) • eP i)) =
      step g t z + ofReal (s • eP i)) := by
  have aux {v : P} (h : ∀ x, g.X (x + v) = g.X x) (t) :
      ∀ z, step g t (z + ofReal v) = step g t z + ofReal v := by
    intro z
    exact via_real ((cd_step g t).comp (contDiff_id.add contDiff_const))
      ((cd_step g t).add contDiff_const) (fun x => by
        change step g t (ofReal x + ofReal v) = step g t (ofReal x) + ofReal v
        rw [← ofReal_add, step_real, step_real, ← ofReal_add, Gen.step, Gen.step, h,
          add_right_comm]) z
  rcases g.shear with h | h
  · right
    exact fun s => aux (fun x => (h.2 _ _ (by
      simp only [Prod.fst_add, Prod.smul_fst, eP, smul_zero, add_zero])).1)
  · left
    exact fun s => aux (fun x => (h.2 _ _ (by
      simp only [Prod.snd_add, Prod.smul_snd, eQ, smul_zero, add_zero])).1)

/-- Entire action of a real word. -/
def act (w : Word d) (z : Z) : Z :=
  w.foldl (fun y a => step a.1 a.2 y) z

theorem act_nil (z : Z) : act [] z = z := rfl

theorem act_cons (a : Gen d × ℝ) (w : Word d) (z : Z) :
    act (a :: w) z = act w (step a.1 a.2 z) := rfl

theorem act_append (v w : Word d) (z : Z) :
    act (v ++ w) z = act w (act v z) :=
  List.foldl_append

theorem cd_act (w : Word d) : ContDiff ℂ ω (act w) := by
  induction w with
  | nil => exact contDiff_id
  | cons a w ih => exact ih.comp (cd_step ..)

theorem act_real (w : Word d) (x : P) :
    act w (ofReal x) = ofReal (w.act x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => rw [act_cons, step_real, ih, Word.act_cons]

theorem act_rev (w : Word d) (z : Z) :
    act w.rev (act w z) = z :=
  via_real ((cd_act _).comp (cd_act _)) contDiff_id
    (fun _ => by rw [Function.comp_apply, id_eq, act_real, act_real, Word.rev_act_act]) z

/-! ### Generators factor additively into powers -/

private theorem wave_stable {u v : P} {m n : ℕ}
    (h : plane u (ofReal v) = 0) (t : ℝ) (z : Z) :
    wave u m (shear v n t z) = wave u m z := by
  rw [shear_apply, wave, map_add, map_smul, h, smul_zero, add_zero, wave]

private theorem cross {u v : P}
    (h : plane u (ofReal v) = 0) (g : plane v (ofReal u) = 0) (t : ℝ) (z : Z) :
    shear v 1 (-t) (shear u 1 (-t) (shear (u + v) 1 t z)) =
      z + t • (wave (u + v) 1 z - wave u 1 z - wave v 1 z) := by
  have hu : plane u (ofReal (u + v)) = 0 := by rw [ofReal_add, map_add, plane_self, h, zero_add]
  have hv : plane v (ofReal (u + v)) = 0 := by rw [ofReal_add, map_add, plane_self, g, zero_add]
  rw [shear, wave_stable g, wave_stable hv, shear, wave_stable hu, shear,
    smul_sub, smul_sub, neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]
  rw [add_sub_assoc, add_sub_assoc]

private theorem plane_pair (i j : Fin d) :
    plane (-eP i) (ofReal (-eP j)) = 0 := by
  rw [plane_real, std_q, Prod.fst_neg, eP, Pi.neg_apply]
  simp only [Pi.zero_apply, neg_zero, Complex.ofReal_zero]

/-- It suffices to work with the powers. -/
theorem act_induction (Q : (Z → Z) → Prop) (one : Q id)
    (comp : ∀ {f g}, Q f → Q g → Q (g ∘ f))
    (gen : ∀ v m t, Q (shear v m t)) (w : Word d) :
    Q (act w) := by
  have hs (g : Gen d) (t : ℝ) : Q (step g t) := by
    cases g with
    | ct =>
      have : step .ct t = (id : Z → Z) := by
        funext z; rw [step, cX, smul_zero, add_zero, id_eq]
      exact this.symm ▸ one
    | mix i j =>
      let u := -eP i
      let v := -eP j
      have : step (.mix i j) t =
          shear v 1 (-t) ∘ shear u 1 (-t) ∘ shear (u + v) 1 t := by
        funext z
        rw [Function.comp_apply, Function.comp_apply,
          cross (plane_pair i j) (plane_pair j i), step, cX]
      rw [this]
      exact comp (comp (gen ..) (gen ..)) (gen ..)
    | _ => exact gen ..
  induction w with
  | nil => exact one
  | cons a w ih => exact comp (hs a.1 a.2) ih

/-! ## Bounded words -/

/-- Bounds for a map on a ball. -/
structure Controls (R C : ℝ) (f : Z → Z) : Prop where
  norm {x} : ‖x‖ ≤ R → ‖f x‖ ≤ C
  lip {x y} : ‖x‖ ≤ R → ‖y‖ ≤ R → dist (f x) (f y) ≤ C * dist x y

/-- Uniform bound on values. -/
private theorem cX_bound (d : ℕ) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : Gen d) x, ‖x‖ ≤ R → ‖cX g x‖ ≤ C := by
  choose c h using fun g : Gen d =>
    (isCompact_closedBall 0 R).exists_bound_of_continuousOn
      (cd_cX g).continuous.continuousOn
  obtain ⟨C, hc⟩ := (finite_range c).bddAbove
  exact ⟨max 1 C, le_max_left .., fun g x hx =>
    (h g x (mem_closedBall_zero_iff.mpr hx)).trans
      ((hc (mem_range_self _)).trans (le_max_right ..))⟩

private theorem act_bound (d n B : ℕ) (R : ℝ) :
    ∃ C, ∀ w : Word d, w.length ≤ n → (∀ a ∈ w, |a.2| ≤ B) →
      ∀ x, ‖x‖ ≤ R → ‖act w x‖ ≤ C := by
  induction n generalizing R with
  | zero =>
    refine ⟨R, fun w hw _ => ?_⟩
    have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    exact fun _ h => h
  | succ n ih =>
    obtain ⟨C, -, start⟩ := cX_bound d R
    obtain ⟨D, tail⟩ := ih (R + B * C)
    refine ⟨max R D, fun w hw h x hx => ?_⟩
    cases w with
    | nil => exact hx.trans (le_max_left ..)
    | cons a w =>
      obtain ⟨ha, hw'⟩ := List.forall_mem_cons.mp h
      rw [act_cons, step]
      refine (tail w (Nat.le_of_succ_le_succ hw) hw' _ ?_).trans (le_max_right ..)
      refine (norm_add_le ..).trans (add_le_add hx ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ha (start _ _ hx) (norm_nonneg _) (Nat.cast_nonneg B)

/-- A bounded word is uniformly bounded and Lipschitz on bounded balls. -/
theorem controls_act (d : ℕ) (B : ℕ) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {w : Word d}, Modest B w → Controls R C (act w) := by
  obtain ⟨C, h⟩ := act_bound d B B (R + 1)
  let D := max 1 (max C (C + C))
  have hD : 1 ≤ D := le_max_left ..
  refine ⟨D, hD, ?_⟩
  intro w hw
  specialize h w hw.length hw.times
  have le := (lt_add_one R).le
  refine ⟨fun hx => (h _ (hx.trans le)).trans (le_max_of_le_right (le_max_left ..)), ?_⟩
  intro x y hx hy
  have close (z) (hz : ‖z‖ ≤ R + 1) : dist (act w z) (act w y) ≤ D :=
    (dist_le_norm_add_norm ..).trans ((add_le_add (h _ hz) (h _ (hy.trans le))).trans
      (le_max_of_le_right (le_max_right ..)))
  rcases lt_or_ge (dist x y) 1 with hxy | hxy
  · have hm : MapsTo (act w) (ball y 1) (closedBall (act w y) D) :=
      fun _ hz => close _ ((norm_le_insert' ..).trans (add_le_add hy
        (by rw [← dist_eq_norm]; exact (mem_ball.mp hz).le)))
    simpa only [div_one] using Complex.dist_le_div_mul_dist_of_mapsTo_ball
      ((cd_act w).differentiable (by decide)).differentiableOn hm (mem_ball.mpr hxy)
  · exact (close x (hx.trans le)).trans (le_mul_of_one_le_right
      (zero_le_one.trans hD) hxy)

/-! ## Rescaled actions -/

/-- The step factor (even when shrinking). -/
theorem factor_bound {S : ℝ} (hS : 1 ≤ S) (g : Gen d) :
    |factor S g| ≤ S ∧ |factor S⁻¹ g| ≤ S := by
  have h : |S| ≤ S := (abs_of_nonneg (zero_le_one.trans hS)).le
  have h' : |S⁻¹| ≤ S := by
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hS))]
    exact (inv_le_one_of_one_le₀ hS).trans hS
  constructor
  · rcases factor_cases S g with e | e | e <;> rw [e]
    · exact h
    · rw [abs_one]; exact hS
    · exact h'
  · rcases factor_cases S⁻¹ g with e | e | e <;> rw [e]
    · exact h'
    · rw [abs_one]; exact hS
    · rw [inv_inv]; exact h

/-- Action of a word resized from unit scale to scale `S`. -/
def scaled (S : ℝ) (w : Word d) (z : Z) : Z :=
  S • act w (S⁻¹ • z)

variable {S : ℝ} (hS : 0 < S)

include hS

theorem scaled_nil (z : Z) : scaled S [] z = z := smul_inv_smul₀ hS.ne' _

theorem scaled_single (a : Gen d × ℝ) (z : Z) :
    scaled S [a] z = step a.1 (factor S a.1 * a.2) z := by
  rw [scaled, act_cons, act_nil, ← step_scale hS.ne', smul_inv_smul₀ hS.ne']

theorem scaled_append (v w : Word d) (z : Z) :
    scaled S (v ++ w) z = scaled S w (scaled S v z) := by
  rw [scaled, scaled, scaled, inv_smul_smul₀ hS.ne', act_append]

theorem scaled_rev (w : Word d) (z : Z) :
    scaled S w.rev (scaled S w z) = z := by
  rw [scaled, scaled, inv_smul_smul₀ hS.ne', act_rev, smul_inv_smul₀ hS.ne']

omit hS in
theorem scaled_real (S : ℝ) (w : Word d) (x : P) :
    scaled S w (ofReal x) = ofReal (S • w.act (S⁻¹ • x)) := by
  rw [scaled, ← ofReal_smul, act_real, ofReal_smul]

theorem unit_bound {z : Z} {R : ℝ} (hz : ‖z‖ ≤ R * S) :
    ‖S⁻¹ • z‖ ≤ R := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hS), inv_mul_le_iff₀ hS,
    mul_comm]
  exact hz

theorem Controls.scaled_norm {R C : ℝ} {w : Word d} (h : Controls R C (act w))
    {z : Z} (hz : ‖z‖ ≤ R * S) :
    ‖scaled S w z‖ ≤ C * S := by
  rw [scaled, norm_smul, Real.norm_eq_abs, abs_of_pos hS, mul_comm C]
  exact mul_le_mul_of_nonneg_left (h.norm (unit_bound hS hz)) hS.le

theorem Controls.scaled_lip {R C : ℝ} {w : Word d} (h : Controls R C (act w))
    {x y : Z} (hx : ‖x‖ ≤ R * S) (hy : ‖y‖ ≤ R * S) :
    dist (scaled S w x) (scaled S w y) ≤ C * dist x y := by
  rw [scaled, scaled, dist_smul₀, Real.norm_eq_abs, abs_of_pos hS]
  refine (mul_le_mul_of_nonneg_left (h.lip (unit_bound hS hx) (unit_bound hS hy)) hS.le).trans ?_
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hS), mul_left_comm S C,
    mul_inv_cancel_left₀ hS.ne']

omit hS

/-- Displacement bound for rounding an individual kick. -/
theorem step_displacement (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {S : ℝ}, 1 ≤ S → ∀ (g : Gen d) (δ : ℝ) (z : Cplx (PC d)),
      ‖z‖ ≤ S → dist (step g δ z) z ≤ (C * (S * S)) * |δ| := by
  obtain ⟨C, hc, h⟩ := cX_bound d 1
  refine ⟨C, hc, fun {S} hS g δ z hz => ?_⟩
  have hp := zero_lt_one.trans_le hS
  have hunit := unit_bound hp (R := 1) (z := z) (by rw [one_mul]; exact hz)
  have hX : dist (S⁻¹ • step g δ z) (S⁻¹ • z) ≤ S * |δ| * C := by
    rw [← step_scale (inv_pos.mpr hp).ne', step, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (factor_bound hS g).2 (abs_nonneg _))
      (h g _ hunit) (norm_nonneg _) (mul_nonneg hp.le (abs_nonneg _))
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp] at hX
  refine hX.trans (le_of_eq ?_)
  ac_rfl

end

/-!
# Hermite interpolation

Exact jet matching with uniform cost is central for scale-independent placement:
a fixed number of centers can be translated independently with arbitrarily high
contact. First do the elementary operation: a polynomial shear at one center,
invisible at all others, when its linear functional separates the active center
from the others. Multiply its scalar profile by an interpolating cutoff polynomial
and use the uniform power-shear construction.

This lets us translate any configuration to any other: park one point at a
time at generic positions (for both endpoints), then apply compactness.
See `translate_uniform`. After that, prescribing germs of different words
is easy: we can transport the centers between successive operations.
See `layout_word`.

The centers/direction may vary along a filter towards a valid limit configuration.
This expresses local uniformity at low overhead: we track convergence of coefficients
of scalar profiles but need not continuously parametrize the realized word.

We work with entire contact (little-o); a ball Schwarz lemma gives bounds uniformly
whenever costs are bounded, so no separate derivative bookkeeping is needed.
-/

open scoped Topology

/-! ## Contact calculus -/

open Asymptotics

section

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Entire maps at zero agreeing through order `k`. -/
structure Agrees (k : ℕ) (f g : E → F) : Prop where
  left : ContDiff ℂ ω f
  right : ContDiff ℂ ω g
  zero : f 0 = g 0
  little : (fun x => f x - g x) =o[𝓝 0] (fun x => ‖x‖ ^ k)

namespace Agrees

variable {k : ℕ} {f g : E → F}

theorem refl (hf : ContDiff ℂ ω f) : Agrees k f f :=
  ⟨hf, hf, rfl, by simp only [sub_self]; exact isLittleO_zero _ _⟩

theorem trans {u : E → F} (h : Agrees k f g) (h' : Agrees k g u) :
    Agrees k f u :=
  ⟨h.left, h'.right, h.zero.trans h'.zero, h.little.triangle h'.little⟩

theorem post {u : F → G} (h : Agrees k f g) (hu : ContDiff ℂ ω u) :
    Agrees k (fun x => u (f x)) (fun x => u (g x)) := by
  refine ⟨hu.comp h.left, hu.comp h.right, congrArg u h.zero, ?_⟩
  have hf : Tendsto f (𝓝 0) (𝓝 (g 0)) := h.zero ▸ h.left.continuous.tendsto 0
  exact (((hu.hasStrictFDerivAt (by decide)).isBigO_sub).comp_tendsto
    (hf.prodMk_nhds (h.right.continuous.tendsto 0))).trans_isLittleO h.little

theorem pre {u : G → E} (h : Agrees k f g) (hu : ContDiff ℂ ω u) (h0 : u 0 = 0) :
    Agrees k (f ∘ u) (g ∘ u) := by
  refine ⟨h.left.comp hu, h.right.comp hu, by simp only [Function.comp_apply, h0, h.zero], ?_⟩
  have ht : Tendsto u (𝓝 0) (𝓝 0) := h0 ▸ hu.continuous.tendsto 0
  have hO := (hu.differentiable (by decide) 0).isBigO_sub
  simp only [h0, sub_zero] at hO
  exact (h.little.comp_tendsto ht).trans_isBigO (hO.norm_norm.pow k)

theorem pair {u v : E → G} (h : Agrees k f g) (h' : Agrees k u v) :
    Agrees k (fun x => (f x, u x)) (fun x => (g x, v x)) :=
  ⟨h.left.prodMk h'.left, h.right.prodMk h'.right, Prod.ext h.zero h'.zero,
    h.little.prod_left h'.little⟩

theorem power (k : ℕ) {u : E → ℂ} (hu : ContDiff ℂ ω u) (h0 : u 0 = 0) :
    Agrees k (fun x => u x ^ (k + 1)) (fun _ => 0) := by
  suffices h : Agrees k (fun z : ℂ => z ^ (k + 1)) (fun _ => 0) from h.pre hu h0
  refine ⟨contDiff_id.pow _, contDiff_const, zero_pow (Nat.succ_ne_zero _), ?_⟩
  simp only [sub_zero, ← norm_pow]
  exact (isLittleO_pow_pow (Nat.lt_succ_self k)).norm_right

theorem bound {C : ℝ} (h : Agrees k f g)
    (hC : ∀ x, ‖x‖ < 1 → dist (f x) (g x) ≤ C) {x} (hx : ‖x‖ < 1) :
    dist (f x) (g x) ≤ C * ‖x‖ ^ (k + 1) := by
  let u x := f x - g x
  have h0 : u 0 = 0 := sub_eq_zero.mpr h.zero
  have hd := (h.left.sub h.right).differentiable (by decide)
  have hm : MapsTo u (ball 0 1) (closedBall (u 0) C) := by
    intro y hy
    rw [h0, mem_closedBall_zero_iff]
    exact (dist_eq_norm ..).symm.le.trans (hC _ (mem_ball_zero_iff.mp hy))
  have ho : (fun x => u x - u 0) =o[𝓝 0] (fun x => ‖x - 0‖ ^ k) := by
    simp only [h0, sub_zero]
    exact h.little
  have hi := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := u)
    hd.differentiableOn hm ho (mem_ball_zero_iff.mpr hx)
  rw [h0, dist_zero_right, dist_zero_right, div_one] at hi
  rw [dist_eq_norm]
  exact hi

end Agrees
end

/-! ## Scalar profile algebra -/

variable {α : Type} {l : Filter α}

/-- Polynomials in one variable with converging real coefficients. -/
inductive Profile (l : Filter α) : (α → ℂ → ℂ) → Prop
  | mono (m : ℕ) {c : α → ℝ} {t : ℝ} (hc : Tendsto c l (𝓝 t)) :
      Profile l (fun y z => (c y : ℂ) * z ^ m)
  | add {p q} (hp : Profile l p) (hq : Profile l q) :
      Profile l (fun y z => p y z + q y z)

namespace Profile

variable {p q : α → ℂ → ℂ}

theorem mul (hp : Profile l p) (hq : Profile l q) :
    Profile l (fun y z => p y z * q y z) := by
  induction hp with
  | add _ _ h g => simp only [add_mul]; exact h.add g
  | @mono m c _ hc =>
    induction hq with
    | add _ _ h g => simp only [mul_add]; exact h.add g
    | @mono n d _ hd =>
      simp only [mul_mul_mul_comm (Complex.ofReal _) (_ ^ m) (Complex.ofReal _) (_ ^ n),
        ← pow_add, ← Complex.ofReal_mul]
      exact mono _ (hc.mul hd)

theorem coeff {c : α → ℝ} {t : ℝ} (hc : Tendsto c l (𝓝 t)) :
    Profile l (fun y _ => (c y : ℂ)) := by
  simpa only [pow_zero, mul_one] using mono 0 hc

theorem one : Profile l (fun _ _ => 1) := by
  simpa only [Complex.ofReal_one] using coeff (tendsto_const_nhds (x := 1) (f := l))

theorem X : Profile l (fun _ z => z) := by
  simpa only [pow_one, Complex.ofReal_one, one_mul] using
    mono 1 (tendsto_const_nhds (x := 1) (f := l))

theorem sub (hp : Profile l p) (hq : Profile l q) :
    Profile l (fun y z => p y z - q y z) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_eq_add_neg] using
    hp.add ((coeff (tendsto_const_nhds (x := -1))).mul hq)

theorem pow (hp : Profile l p) (m : ℕ) :
    Profile l (fun y z => p y z ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact one
  | succ m ih => simp only [pow_succ]; exact ih.mul hp

theorem prod {ι : Type} {s : Finset ι} {p : ι → α → ℂ → ℂ}
    (hp : ∀ i ∈ s, Profile l (p i)) :
    Profile l (fun y z => ∏ i ∈ s, p i y z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hp _ (Finset.mem_insert_self ..)).mul
      (ih (fun _ h => hp _ (Finset.mem_insert_of_mem h)))

theorem cd (hp : Profile l p) (y : α) : ContDiff ℂ ω (p y) := by
  induction hp with
  | mono => exact contDiff_const.mul (contDiff_id.pow _)
  | add _ _ h g => exact h.add g

-- Profiles can be implemented exactly; bounded cost along the filter.
theorem realize (hd : 2 ≤ d) (hp : Profile l p)
    {v : α → P} {u} (hv : Tendsto v l (𝓝 u)) :
    ∃ B, ∀ᶠ y in l, ∃ w, Modest B w ∧
      ∀ z, act w z = z + p y (plane (v y) z) • ofReal (v y) := by
  induction hp with
  | @mono m c t hc =>
    let R := max ‖u‖ |t| + 1
    obtain ⟨B, h⟩ := Word.exists_power_uniform hd m R
    have h₁ : ‖u‖ < R := (le_max_left ..).trans_lt (lt_add_one _)
    have h₂ : |t| < R := (le_max_right ..).trans_lt (lt_add_one _)
    refine ⟨B, ?_⟩
    filter_upwards [hv.norm.eventually (ge_mem_nhds h₁),
      hc.abs.eventually (ge_mem_nhds h₂)] with y hy hy'
    obtain ⟨w, hl, ht, hw⟩ := h (v y) hy (c y) hy'
    refine ⟨w, ⟨hl, ht⟩, fun z => ?_⟩
    rw [← shear_apply]
    exact via_real (cd_act w) (cd_shear ..)
      (fun x => by rw [act_real, hw, shear_real]) z
  | add _ _ h₁ h₂ =>
    obtain ⟨B, hb⟩ := h₁
    obtain ⟨C, hc⟩ := h₂
    refine ⟨B + C, ?_⟩
    filter_upwards [hb, hc] with y ⟨w, hw, ew⟩ ⟨r, hr, er⟩
    refine ⟨_, hw.append hr, fun z => ?_⟩
    rw [act_append, er, ew, map_add, map_smul, plane_self, smul_zero, add_zero,
      add_assoc, add_smul]

end Profile

/-! ## Cutoff -/

variable {ι : Type}

section
variable [Finite ι] [DecidableEq ι]

theorem lagrange (i : ι) {c : ι → α → ℝ} {r : ι → ℝ}
    (hc : ∀ j, Tendsto (c j) l (𝓝 (r j)))
    (hsep : ∀ j, j ≠ i → r i ≠ r j) :
    ∃ p, Profile l p ∧
      ∀ᶠ y in l, ∀ j, p y (c j y) = if j = i then 1 else 0 := by
  let := Fintype.ofFinite ι
  let s := Finset.univ.erase i
  let q (j : ι) (y : α) (z : ℂ) := Complex.ofReal (c i y - c j y)⁻¹ * (z - c j y)
  have hp (j) (hj : j ∈ s) : Profile l (q j) :=
    (Profile.coeff (((hc i).sub (hc j)).inv₀
      (sub_ne_zero.mpr (hsep _ (Finset.mem_erase.mp hj).1)))).mul
      (Profile.X.sub (Profile.coeff (hc j)))
  refine ⟨_, Profile.prod hp, ?_⟩
  have h : ∀ᶠ y in l, ∀ j, j ≠ i → c i y ≠ c j y :=
    eventually_all.mpr (fun j =>
      eventually_all.mpr (fun hj =>
        (((hc i).sub (hc j)).eventually_ne (sub_ne_zero.mpr (hsep j hj))).mono
          (fun _ h => sub_ne_zero.mp h)))
  filter_upwards [h] with y hy j
  split_ifs with hj
  · subst j
    apply Finset.prod_eq_one
    intro j hj
    dsimp only [q]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (sub_ne_zero.mpr (hy _ (Finset.mem_erase.mp hj).1)),
      Complex.ofReal_one]
  · have hj' : j ∈ s := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
    apply Finset.prod_eq_zero hj'
    dsimp only [q]
    rw [sub_self, mul_zero]

-- Flatten a Lagrange polynomial to high order, both at its zeros and ones.
def boost (k : ℕ) (z : ℂ) : ℂ := 1 - (1 - z ^ (k + 1)) ^ (k + 1)

theorem agrees_boost (k : ℕ) {u : Z → ℂ} (hu : ContDiff ℂ ω u)
    {b : ℂ} (h0 : u 0 = b) (hb : b = 0 ∨ b = 1) :
    Agrees k (fun z => boost k (u z)) (fun _ => b) := by
  unfold boost
  rcases hb with rfl | rfl
  · have h : ContDiff ℂ ω (fun y : ℂ => 1 - (1 - y) ^ (k + 1)) :=
      contDiff_const.sub ((contDiff_const.sub contDiff_id).pow _)
    simpa only [sub_zero, one_pow, sub_self] using (Agrees.power k hu h0).post h
  · have h : ContDiff ℂ ω (fun z => 1 - u z ^ (k + 1)) :=
      contDiff_const.sub (hu.pow _)
    have g := Agrees.power k h (by rw [h0, one_pow, sub_self])
    have h : ContDiff ℂ ω (fun y : ℂ => 1 - y) := contDiff_const.sub contDiff_id
    simpa only [sub_zero] using g.post h

/-! ## Localized shear -/

/-- Select one center, preserving jets of the identity everywhere else
(in the finite configuration). Locally uniform cost. -/
theorem selector (hd : 2 ≤ d) (k : ℕ) (i : ι)
    {a : α → ι → P} {A : ι → P} (ha : ∀ j, Tendsto (fun y => a y j) l (𝓝 (A j)))
    {v : α → P} {u} (hv : Tendsto v l (𝓝 u))
    (hsep : ∀ j, j ≠ i → std d u (A i) ≠ std d u (A j)) (m : ℕ) (t : ℝ) :
    ∃ B, ∀ᶠ y in l, ∃ w, Modest B w ∧ ∀ j,
      Agrees k (fun z => act w (z + ofReal (a y j)))
        (fun z => (if j = i then shear (v y) m t else id) (z + ofReal (a y j))) := by
  have hc (j) : Tendsto (fun y => std d (v y) (a y j)) l (𝓝 (std d u (A j))) := by
    have hc : Continuous (fun p : P × P => std d p.1 p.2) :=
      (std d).isBoundedBilinearMap.continuous
    have h := (hc.tendsto (u, A j)).comp (hv.prodMk_nhds (ha j))
    exact h
  obtain ⟨p, hp, h⟩ := lagrange i hc hsep
  have hq : Profile l (fun y z => (t : ℂ) * z ^ m * boost k (p y z)) :=
    (Profile.mono m tendsto_const_nhds).mul
      (Profile.one.sub ((Profile.one.sub (hp.pow _)).pow _))
  obtain ⟨B, hw⟩ := hq.realize hd hv
  refine ⟨B, ?_⟩
  filter_upwards [h, hw] with y hp' ⟨w, hw, ew⟩
  refine ⟨w, hw, fun j => ?_⟩
  let x (z : Z) := z + ofReal (a y j)
  have hx : ContDiff ℂ ω x := contDiff_id.add contDiff_const
  let b : ℂ := if j = i then 1 else 0
  have hb : Agrees k (fun z => boost k (p y (plane (v y) (x z)))) (fun _ => b) := by
    apply agrees_boost _ ((hp.cd y).comp ((plane (v y)).contDiff.comp hx))
    · simp only [Function.comp_apply, x, zero_add, plane_real, hp', b]
    · unfold b; split_ifs <;> [right; left] <;> rfl
  -- Plug in the cutoff.
  let f (r : Z × ℂ) :=
    r.1 + ((t : ℂ) * plane (v y) r.1 ^ m * r.2) • ofReal (v y)
  have hf : ContDiff ℂ ω f :=
    contDiff_fst.add (((contDiff_const.mul
      (((plane (v y)).contDiff.comp contDiff_fst).pow m)).mul contDiff_snd).fun_smul
        contDiff_const)
  have e : (if j = i then shear (v y) m t else id) = fun z => f (z, b) := by
    funext z
    dsimp only [f, b]
    split_ifs
    · rw [shear_apply, mul_one]
    · rw [id_eq, mul_zero, zero_smul, add_zero]
  rw [e]
  simp only [ew]
  simpa only [f, x] using ((Agrees.refl hx).pair hb).post hf

end

/-! ## Translate a configuration, with locally uniform cost -/

open Function
variable {k : ℕ}

-- Deliver each center to its target with the prescribed relative germ.
def Delivers (k : ℕ) (w : Word d) (a b : ι → P) (g : ι → Z → Z) : Prop :=
  ∀ i, Agrees k (fun z => act w (z + ofReal (a i))) (fun z => g i z + ofReal (b i))

theorem Delivers.append {u v : Word d} {a b c : ι → P} {g f : ι → Z → Z}
    (h₁ : Delivers k u a b g) (h₂ : Delivers k v b c f) (h0 : ∀ i, g i 0 = 0) :
    Delivers k (u ++ v) a c (fun i => f i ∘ g i) := by
  intro i
  have hg : ContDiff ℂ ω (g i) := by
    have h := (h₁ i).right.sub (contDiff_const (c := ofReal (b i)))
    simpa only [Pi.sub_def, add_sub_cancel_right] using h
  simp only [act_append]
  exact ((h₁ i).post (cd_act v)).trans ((h₂ i).pre hg (h0 i))

def Link (k : ℕ) (l : Filter α) (a b : α → ι → P) : Prop :=
  ∃ B, ∀ᶠ y in l, ∃ w, Modest B w ∧ Delivers k w (a y) (b y) (fun _ => id)

theorem Link.refl (a : α → ι → P) : Link k l a a := by
  refine ⟨0, Eventually.of_forall fun y => ⟨[], Modest.nil, fun i => ?_⟩⟩
  simp only [act_nil, id_eq]
  exact Agrees.refl (contDiff_id.add contDiff_const)

theorem Link.trans {a b c : α → ι → P} (h₁ : Link k l a b) (h₂ : Link k l b c) :
    Link k l a c := by
  obtain ⟨B, h₁⟩ := h₁
  obtain ⟨C, h₂⟩ := h₂
  refine ⟨B + C, ?_⟩
  filter_upwards [h₁, h₂] with y ⟨v, hv, ev⟩ ⟨w, hw, ew⟩
  exact ⟨_, hv.append hw, ev.append ew (fun _ => rfl)⟩

theorem std_surj {x : P} (hx : x ≠ 0) : Surjective (std d x) := by
  apply LinearMap.surjective_of_ne_zero (f := (std d x).toLinearMap)
  intro h
  apply hx ((isSymp_std _).injective _)
  rw [map_zero]
  exact ContinuousLinearMap.ext (LinearMap.congr_fun h)

-- A generic destination permits selecting this translation.
theorem generic {x y : P} (h : x ≠ y) :
    ∀ᶠ q in residual P, std d (q - x) x ≠ std d (q - x) y := by
  let f := std d (x - y)
  have h₁ : f ⁻¹' {f x}ᶜ ∈ residual P :=
    residual_of_dense_open (isClosed_singleton.isOpen_compl.preimage f.continuous)
      ((dense_compl_singleton _).preimage
        (f.isOpenMap (std_surj (sub_ne_zero.mpr h))))
  filter_upwards [h₁] with q hq
  rw [← sub_ne_zero, ← map_sub, (isSymp_std _).skew, map_sub, neg_ne_zero, sub_ne_zero]
  exact hq

def Regular (l : Filter α) (a : α → ι → P) : Prop :=
  ∃ A : ι → P, Injective A ∧ ∀ j, Tendsto (fun y => a y j) l (𝓝 (A j))

variable [Finite ι]

theorem slide (hd : 2 ≤ d) (i : ι)
    {a b : α → ι → P} {A : ι → P} (ha : ∀ j, Tendsto (fun y => a y j) l (𝓝 (A j)))
    {v : α → P} {u} (hv : Tendsto v l (𝓝 u))
    (hsep : ∀ j, j ≠ i → std d u (A i) ≠ std d u (A j))
    (t : ℝ) (hi : ∀ y, a y i + t • v y = b y i)
    (ho : ∀ y j, j ≠ i → a y j = b y j) :
    Link k l a b := by
  classical
  obtain ⟨B, h⟩ := selector hd k i ha hv hsep 0 t
  refine ⟨B, ?_⟩
  filter_upwards [h] with y ⟨w, hw, ew⟩
  refine ⟨w, hw, fun j => ?_⟩
  specialize ew j
  split_ifs at ew with hj
  · subst j
    simpa only [shear, wave, pow_zero, one_smul, add_assoc, ← ofReal_smul,
      ← ofReal_add, hi, id_eq] using ew
  · rw [← ho y j hj]
    exact ew

-- Park one point at a generic destination, either forward or backward.
theorem park [DecidableEq ι] (hd : 2 ≤ d) (k : ℕ) (i : ι)
    {a : α → ι → P} (ha : Regular l a) :
    ∀ᶠ q in residual P,
      let b := fun y j => if j = i then q else a y j
      Regular l b ∧ Link k l a b ∧ Link k l b a := by
  obtain ⟨A, hA, ha⟩ := ha
  have h : ∀ᶠ q in residual P, ∀ j, j ≠ i →
      std d (q - A i) (A i) ≠ std d (q - A i) (A j) :=
    eventually_all.mpr (fun _ => eventually_all.mpr (fun hj => generic (hA.ne hj.symm)))
  filter_upwards [h] with q hsep
  intro b
  let B j := if j = i then q else A j
  have hb (j) : Tendsto (fun y => b y j) l (𝓝 (B j)) := by
    dsimp only [b, B]; split_ifs
    · exact tendsto_const_nhds
    · exact ha j
  have he : std d (q - A i) q = std d (q - A i) (A i) := by
    rw [← sub_eq_zero, ← map_sub, (isSymp_std d).skew.self]
  have hne (j) (hj : j ≠ i) : q ≠ A j := fun e =>
    hsep j hj (he.symm.trans (congrArg _ e))
  have hv : Tendsto (fun y => q - a y i) l (𝓝 (q - A i)) :=
    tendsto_const_nhds.sub (ha i)
  refine ⟨⟨B, ?_, hb⟩, ?_, ?_⟩
  · intro j r
    unfold B
    split_ifs with hj hr hr
    · exact fun _ => hj.trans hr.symm
    · exact fun e => (hne _ hr e).elim
    · exact fun e => (hne _ hj e.symm).elim
    · exact fun e => hA e
  · apply slide hd i ha hv hsep 1
    · intro y; simp only [b, ite_true, one_smul, add_sub_cancel]
    · exact fun _ _ hj => (ite_eq_right hj).symm
  · apply slide hd i hb hv _ (-1)
    · intro y; simp only [b, ite_true, neg_one_smul, neg_sub, add_sub_cancel]
    · exact fun _ _ hj => ite_eq_right hj
    · intro j hj; simpa only [B, ite_true, ite_eq_right hj, he] using hsep j hj

theorem link_any (hd : 2 ≤ d) (k : ℕ)
    {a b : α → ι → P} (ha : Regular l a) (hb : Regular l b) : Link k l a b := by
  classical
  let := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, (∀ y j, j ∉ s → a y j = b y j) → Link k l a b from
    h Finset.univ (fun _ _ hj => (hj (Finset.mem_univ _)).elim)
  intro s
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    intro he
    have : a = b := funext fun y => funext fun j => he _ _ (Finset.notMem_empty _)
    rw [this]
    exact Link.refl _
  | @insert i s _ ih =>
    intro he
    -- Park the same point of both configurations at a common destination,
    -- reducing the remaining differences by one.
    obtain ⟨_, ⟨ha', hf, -⟩, hb', -, hr⟩ :=
      (dense_of_mem_residual ((park hd k i ha).and (park hd k i hb))).nonempty
    refine hf.trans ((ih ha' hb' ?_).trans hr)
    intro y j hj
    split_ifs with h
    · rfl
    · exact he _ _ (by rw [Finset.mem_insert]; exact not_or.mpr ⟨h, hj⟩)

/-! ## Uniform translation interpolation by compactness -/

/-- Configurations in a fixed compact set, when the gap is positive. -/
public structure Spaced (R ε : ℝ) (a : ι → P) : Prop where
  bound (i) : ‖a i‖ ≤ R
  gap {i j} : i ≠ j → ε ≤ dist (a i) (a j)

omit [Finite ι] in
public theorem Spaced.inj {R ε : ℝ} {a : ι → P} (h : Spaced R ε a) (hε : 0 < ε) :
    Injective a := by
  intro i j e
  by_contra hne
  exact (dist_pos.mp (hε.trans_le (h.gap hne))) e

omit [Finite ι] in
theorem compact_spaced (R ε : ℝ) :
    IsCompact {a : ι → P | Spaced R ε a} := by
  have h₁ : IsCompact {a : ι → P | ∀ i, ‖a i‖ ≤ R} := by
    simp only [← mem_closedBall_zero_iff]
    exact isCompact_pi_infinite (fun _ => isCompact_closedBall ..)
  have h₂ : IsClosed {a : ι → P | ∀ i j, i ≠ j → ε ≤ dist (a i) (a j)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
  refine Eq.mp (congrArg IsCompact ?_) (h₁.inter_right h₂)
  exact Set.ext fun a =>
    ⟨fun h => ⟨h.1, fun hij => h.2 _ _ hij⟩,
     fun (h : Spaced R ε a) => ⟨h.bound, fun _ _ => h.gap⟩⟩

theorem uniform_cost (hd : 2 ≤ d) (k : ℕ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, ∀ {a b : ι → P}, Spaced R ε a → Spaced R ε b →
      ∃ w, Modest B w ∧ Delivers k w a b (fun _ => id) := by
  let S := {a : ι → P | Spaced R ε a}
  let T (B : ℕ) := {p : (ι → P) × (ι → P) |
    ∃ w, Modest B w ∧ Delivers k w p.1 p.2 (fun _ => id)}
  have h : S ×ˢ S ⊆ ⋃ B, interior (T B) := by
    intro p hp
    obtain ⟨B, h⟩ := link_any hd k (a := Prod.fst) (b := Prod.snd) (l := 𝓝 p)
      ⟨p.1, Spaced.inj hp.1 hε, fun i => ((continuous_apply i).comp continuous_fst).tendsto p⟩
      ⟨p.2, Spaced.inj hp.2 hε, fun i => ((continuous_apply i).comp continuous_snd).tendsto p⟩
    exact mem_iUnion.mpr ⟨B, mem_interior_iff_mem_nhds.mpr h⟩
  have hm : Monotone (fun B => interior (T B)) :=
    fun _ _ he => interior_mono (fun _ ⟨w, hw, ew⟩ => ⟨w, hw.mono he, ew⟩)
  have hc : IsCompact S := compact_spaced R ε
  obtain ⟨B, hB⟩ := (hc.prod hc).elim_directed_cover _
    (fun _ => isOpen_interior) h hm.directed_le
  exact ⟨B, fun {a b} ha hb =>
    show (a, b) ∈ T B from interior_subset (hB ⟨ha, hb⟩)⟩

/-- Translate any spaced centers to any other spaced centers with high contact.
Both cost and contact coefficient are uniform. -/
public theorem translate_uniform (hd : 2 ≤ d) (k : ℕ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, ∃ C : ℝ, 1 ≤ C ∧ ∀ {a b : ι → P}, Spaced R ε a → Spaced R ε b →
      ∃ w, Modest B w ∧ ∀ i {z : Z}, ‖z‖ < 1 →
        dist (act w (z + ofReal (a i))) (z + ofReal (b i)) ≤ C * ‖z‖ ^ (k + 1) := by
  obtain ⟨B, h⟩ := uniform_cost (ι := ι) hd k R hε
  obtain ⟨D, -, hD⟩ := controls_act d B (1 + R)
  refine ⟨B, max 1 (D + (1 + R)), le_max_left .., fun ha hb => ?_⟩
  obtain ⟨w, hw, ew⟩ := h ha hb
  refine ⟨w, hw, fun i _ hz => (ew i).bound ?_ hz⟩
  intro x hx
  have h {y : P} (hy : ‖y‖ ≤ R) : ‖x + ofReal y‖ ≤ 1 + R :=
    (norm_add_le ..).trans (add_le_add hx.le ((norm_ofReal y).le.trans hy))
  exact (dist_le_norm_add_norm ..).trans
    ((add_le_add ((hD hw).norm (h (ha.bound i))) (h (hb.bound i))).trans (le_max_right ..))

theorem translate (hd : 2 ≤ d) (k : ℕ)
    {a b : ι → P} (ha : Injective a) (hb : Injective b) :
    ∃ w, Delivers k w a b (fun _ => id) := by
  obtain ⟨_, h⟩ := link_any hd k (a := fun _ => a) (b := fun _ => b) (l := pure ())
    ⟨a, ha, fun _ => tendsto_const_nhds⟩ ⟨b, hb, fun _ => tendsto_const_nhds⟩
  obtain ⟨w, -, ew⟩ := eventually_pure.mp h
  exact ⟨w, ew⟩

theorem bound_many {f g : ι → Z → Z} (h : ∀ i, Agrees k (f i) (g i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i {z : Z}, ‖z‖ < 1 →
      dist (f i z) (g i z) ≤ C * ‖z‖ ^ (k + 1) := by
  choose c hc using fun i => (isCompact_closedBall (0 : Z) 1).exists_bound_of_continuousOn
    ((h i).left.sub (h i).right).continuous.continuousOn
  obtain ⟨C, hC⟩ := (finite_range c).bddAbove
  refine ⟨max 1 C, le_max_left .., fun i _ hz => (h i).bound ?_ hz⟩
  intro x hx
  rw [dist_eq_norm]
  exact (hc i x (mem_closedBall_zero_iff.mpr hx.le)).trans
    ((hC (mem_range_self _)).trans (le_max_right ..))

public theorem translate_fixed (hd : 2 ≤ d) (k : ℕ)
    {a b : ι → P} (ha : Injective a) (hb : Injective b) :
    ∃ w, ∃ C : ℝ, 1 ≤ C ∧ ∀ i {z : Z}, ‖z‖ < 1 →
      dist (act w (z + ofReal (a i))) (z + ofReal (b i)) ≤ C * ‖z‖ ^ (k + 1) := by
  obtain ⟨w, h⟩ := translate hd k ha hb
  exact ⟨w, bound_many h⟩

/-! ## Prescribing germs of different words

Say we allow specified centered germs if we can deliver with those germs between
*any* two configurations. By the translation theorem one pair suffices. Use the
selector again, now free to put all the inactive centers in good position. This
allows a single power shear localized at one mark; finish by composition.
-/

structure Allows (k : ℕ) (g : ι → Z → Z) : Prop where
  zero (i) : g i 0 = 0
  deliver {a b : ι → P} : Injective a → Injective b → ∃ w, Delivers k w a b g

theorem allows_one {g : ι → Z → Z} (hd : 2 ≤ d) (h0 : ∀ i, g i 0 = 0)
    {w : Word d} {a b : ι → P} (ha : Injective a) (hb : Injective b)
    (h : Delivers k w a b g) :
    Allows k g where
  zero := h0
  deliver ha' hb' := by
    obtain ⟨u, hu⟩ := translate hd k ha' ha
    obtain ⟨v, hv⟩ := translate hd k hb hb'
    exact ⟨_, hu.append (h.append hv h0) (fun _ => rfl)⟩

theorem allows_id (hd : 2 ≤ d) (k : ℕ) :
    Allows k (fun _ : ι => (id : Z → Z)) where
  zero _ := rfl
  deliver := translate hd k

omit [Finite ι] in
theorem Allows.comp {f g : ι → Z → Z} (hf : Allows k f) (hg : Allows k g) :
    Allows k (fun i => f i ∘ g i) where
  zero i := by rw [comp_apply, hg.zero, hf.zero]
  deliver ha hb := by
    obtain ⟨u, hu⟩ := hg.deliver ha ha
    obtain ⟨v, hv⟩ := hf.deliver ha hb
    exact ⟨_, hu.append hv hg.zero⟩

public theorem labels (ι : Type) [Finite ι] : ∃ f : ι → ℝ, Injective f := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  exact ⟨_, (Infinite.natEmbedding ℝ).injective.comp hf⟩

section

variable [DecidableEq ι]

def germ (f : Z → Z) (x y : P) (z : Z) : Z :=
  f (z + ofReal x) - ofReal y

-- This germ allowed at one mark.
def Localize (k : ℕ) (i : ι) (f : Z → Z) : Prop :=
  ∀ x, ∃ y : P, Allows k (fun j => if j = i then germ f x y else id)

theorem localize_id (hd : 2 ≤ d) (i : ι) :
    Localize k i (id : Z → Z) := by
  intro x
  refine ⟨x, ?_⟩
  have : germ id x x = id := funext fun _ => add_sub_cancel_right ..
  simp only [this, ite_self]
  exact allows_id hd k

omit [Finite ι] in
theorem Localize.comp {i : ι} {f g : Z → Z} (hf : Localize k i f)
    (hg : Localize k i g) : Localize k i (f ∘ g) := by
  intro x
  obtain ⟨y, hy⟩ := hg x
  obtain ⟨z, hz⟩ := hf y
  refine ⟨z, Eq.mp (congrArg _ ?_) (hz.comp hy)⟩
  funext j
  split_ifs
  · ext1
    simp only [comp_apply, germ, sub_add_cancel]
  · rfl

theorem localize_shear (hd : 2 ≤ d) (i : ι) (v : P) (m : ℕ) (t : ℝ) :
    Localize k i (shear v m t) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have : shear (0 : P) m t = id := by
      funext z; rw [shear_apply, ofReal_zero, smul_zero, add_zero, id_eq]
    rw [this]
    exact localize_id hd i
  intro x
  let y := x + (t * std d v x ^ m) • v
  obtain ⟨u, hu⟩ := std_surj hv 1
  obtain ⟨r, hr⟩ := labels ι
  let a j := x + (r j - r i) • u
  let b j := if j = i then y else a j
  have hi : a i = x := by simp only [a, sub_self, zero_smul, add_zero]
  have ha : Injective (fun j => std d v (a j)) := by
    intro j j' e
    simp only [a, map_add, map_smul, hu, smul_eq_mul, mul_one,
      add_right_inj, sub_left_inj] at e
    exact hr e
  have he (j) : std d v (b j) = std d v (a j) := by
    unfold b
    split_ifs with hj
    · subst j
      simp only [y, hi, map_add, map_smul, (isSymp_std d).skew.self, smul_zero, add_zero]
    · rfl
  have ha' : Injective a := fun _ _ e => ha (congrArg _ e)
  have hb' : Injective b := fun _ _ e =>
    ha ((he _).symm.trans ((congrArg _ e).trans (he _)))
  obtain ⟨_, h⟩ := selector hd k i (a := fun _ => a) (l := pure ()) (v := fun _ => v)
    (fun _ => tendsto_const_nhds) tendsto_const_nhds (fun _ hj => ha.ne hj.symm) m t
  obtain ⟨w, -, hw⟩ := eventually_pure.mp h
  refine ⟨y, allows_one hd ?_ (w := w) ha' hb' ?_⟩
  · intro j
    split_ifs
    · simp only [germ, zero_add, shear_real, y, sub_self]
    · rfl
  · intro j
    by_cases hj : j = i
    · subst j
      simpa only [b, ite_true, hi, germ, sub_add_cancel] using hw i
    · simpa only [b, ite_eq_right hj, id_eq] using hw j

theorem localized (hd : 2 ≤ d) (k : ℕ) (i : ι) (w : Word d) :
    Allows k (fun j => if j = i then germ (act w) 0 (w.act 0) else id) := by
  have h := act_induction (Localize k i) (localize_id hd i) (fun hf hg => hg.comp hf)
    (localize_shear hd i) w
  obtain ⟨y, hy⟩ := h 0
  have h0 := hy.zero i
  simp only [ite_true, germ, zero_add, act_real, sub_eq_zero] at h0
  rw [show w.act 0 = y from congrArg re h0]
  exact hy

theorem allows_many (hd : 2 ≤ d) (g : ι → Z → Z)
    (h : ∀ i, Allows k (fun j => if j = i then g i else id)) : Allows k g := by
  have hs (s : Finset ι) : Allows k (fun j => if j ∈ s then g j else id) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ite_false]
      exact allows_id hd k
    | @insert i s hi ih =>
      refine Eq.mp (congrArg _ ?_) ((h i).comp ih)
      funext j
      rcases eq_or_ne j i with rfl | hne
      · rw [ite_eq_left rfl, ite_eq_right hi, ite_eq_left (Finset.mem_insert_self ..), comp_id]
      · rw [ite_eq_right hne, id_comp]
        simp only [Finset.mem_insert, hne, false_or]
  let := Fintype.ofFinite ι
  simpa only [Finset.mem_univ, ite_true] using hs Finset.univ

end

/-- One word interpolating all layout germs from distinct sources. -/
public theorem layout_word (hd : 2 ≤ d) (k : ℕ) (L : Layout d)
    {a : Fin L.n → P} (ha : Injective a) :
    ∃ w, ∃ C : ℝ, 1 ≤ C ∧ ∀ i {z : Z}, ‖z‖ < 1 →
      dist (act w (z + ofReal (a i))) (act (L.h i) z) ≤ C * ‖z‖ ^ (k + 1) := by
  have h := allows_many hd _ (fun i => localized hd k i (L.h i))
  obtain ⟨w, hw⟩ := h.deliver ha L.distinct
  refine ⟨w, bound_many (fun i => ?_)⟩
  simpa only [germ, sub_add_cancel, ofReal_zero, add_zero] using hw i

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place
