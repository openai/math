module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Split.Lead
import OAI.Analysis.Calculus.JetBounds.Derivative
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.ODE.CompleteFlow.DerivativeBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Signed products of arbitrary order

Quantitative part of I `cost:splitting`. We phrase the approximation guaranteed by
the lemma as follows. Between the end of the word and the exact endpoint we have a
residual **path** of maps (also going to zero displacement with the time parameter).
It has coarse jet control and extremely small displacement at the point of interest.
This allows recursive composition without needing to estimate accumulation of
endpoint errors: downstream, in the synthesis procedure, we can generate (versions
of) the residual motion as well, and thus hit the exact endpoint.

Fix a large cost P. We get coarse control of the exact flow and any short word on
a time scale inverse polynomial in P, independent of order; and if P is also large
depending on D, we can pick a word accurate (via its residual) to P^(−D). We pay
for one letter of flow at a time, also treating the comparison flow as a letter. We
store the time parameter as an extra coordinate, and use a single allowance of
displacement cost for the whole path; this avoids paying any jet radius factor per
letter. Accuracy follows from Taylor's formula thanks to the high-order cancellation
(`Lead`).

Compared to the lemma itself, we assume globally defined smooth flows, with local
Gevrey-2 bounds on the fields. Rather than estimates in terms of individual field
norms, we use a common bound and also assume the number of fields is ≤ P. A
secondary parameter B ≤ P allows better local regularity (jet radius): useful for
spatial weights. For our application we don't need P^(−D) accuracy also in derivatives
here (we have other ways to interpolate later).

See `Program` and `eventually_goodParam` for the main result, and `act_disp`, `run_disp`,
`residual_disp` for the corresponding coarse estimates (they are available also in
the inverse direction).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.ODE.CompleteFlow
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter Metric
open scoped ContDiff

namespace VorticityPreparation.Split

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

public structure Large (P : ℝ) : Prop where
  big : 100 ≤ P

/-- P is large; B between 1 and P. -/
public structure Window (P B : ℝ) : Prop extends Large P where
  one : 1 ≤ B
  le : B ≤ P

/-- Unit ball control on one of the fields. -/
public structure Input (B : ℝ) (x : E) (v : E → E) : Prop where
  vc : CompleteFlow v
  jet : ∀ y, dist y x ≤ 1 → ∀ k, JetBoundAt k 2 B⁻¹ v y B

/-- Joint displacement jet at x, for variation on time scale h. -/
@[expose] public def Joint (P B : ℝ) (x : E) (F : ℝ → E → E) (h : ℝ) : Prop :=
  ∀ k t, |t| ≤ 1 →
    JetBoundAt k 2 (B * 4)⁻¹ (fun p : ℝ × E => F (h * p.1) p.2 - p.2) (t, x) (P⁻¹ ^ 20)

/-- Coarse estimate on the target time scale. -/
@[expose] public def Disp (P B : ℝ) (x : E) (F : ℝ → E → E) : Prop :=
  ∀ ⦃h : ℝ⦄, |h| ≤ P⁻¹ ^ 64 → Joint P B x F h

variable {P B : ℝ} {x : E} {F G : ℝ → E → E}

public theorem Disp.dist_le (d : Disp P B x F) {h : ℝ} (hh : |h| ≤ P⁻¹ ^ 64) :
    dist (F h x) x ≤ P⁻¹ ^ 20 := by
  simpa [dist_eq_norm] using (d hh 0 1 (by simp)).norm_le

namespace Large

public section

variable (w : Large P)
include w

theorem four : 4 ≤ P := (by norm_num : (4 : ℝ) ≤ 100).trans w.big

theorem base : 1 ≤ P := (by norm_num : (1 : ℝ) ≤ 4).trans w.four

theorem Ppos : 0 < P := one_pos.trans_le w.base

theorem nn (n : ℕ) : 0 ≤ P⁻¹ ^ n := pow_nonneg (inv_nonneg.mpr w.Ppos.le) _

theorem decay {i j : ℕ} (h : i ≤ j) : P⁻¹ ^ j ≤ P⁻¹ ^ i :=
  pow_le_pow_of_le_one (inv_nonneg.mpr w.Ppos.le) (inv_le_one_of_one_le₀ w.base) h

theorem tiny (i : ℕ) : P⁻¹ ^ i ≤ 1 := by simpa only [pow_zero] using w.decay (Nat.zero_le i)

theorem pay {a b : ℝ} {i j k : ℕ} (ha : a ≤ P ^ i) (hb : b ≤ P⁻¹ ^ j)
    (hb' : 0 ≤ b) (h : i + k ≤ j) : a * b ≤ P⁻¹ ^ k := by
  calc
    _ ≤ P ^ i * P⁻¹ ^ (i + k) :=
      mul_le_mul ha (hb.trans (w.decay h)) hb' (pow_nonneg w.Ppos.le _)
    _ = _ := by
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ w.Ppos.ne', one_pow, one_mul]

theorem keep {m ℓ : ℕ} {z : ℝ} (hz : |z| ≤ P⁻¹ ^ m) (l : 0 < ℓ) : |z ^ ℓ| ≤ P⁻¹ ^ m := by
  rw [abs_pow]
  exact (pow_le_of_le_one (abs_nonneg _) (hz.trans (w.tiny _)) l.ne').trans hz

end

end Large

namespace Window

variable (w : Window P B)
include w

theorem pos : 0 < B := one_pos.trans_le w.one

theorem rad : B * 4 ≤ P ^ 2 := by
  rw [sq]
  exact mul_le_mul w.le w.four (by norm_num) w.Ppos.le

theorem margin : P⁻¹ ^ 20 ≤ B⁻¹ / 4 := by
  rw [div_eq_mul_inv, ← mul_inv]
  refine (w.decay (by decide : 2 ≤ 20)).trans ?_
  rw [inv_pow]
  exact inv_anti₀ (mul_pos w.pos (by norm_num)) w.rad

end Window

/-! ## Paying coarse costs

Here is how the numbers fit together. We work even out to time scale P^(−26);
charged displacement per letter is P^(−23), allowing a coefficient as large as P
and field cost P^2 (after lifting). We'll never need to exceed P^3 letters, so
total displacement cost ≤ P^(−20), well under a quarter of the available jet
radius B⁻¹. Thus a letter can be added, using jet composition: the map up to the
start of that letter is close to identity so we can compose with any jet controlled
at half radius.
-/

def up (F : ℝ → E → E) (h : ℝ) (p : ℝ × E) : ℝ × E :=
  (p.1, F (h * p.1) p.2)

/-- Paying for m letters from p. -/
def Bill (P B : ℝ) (k : ℕ) (p : ℝ × E) (m : ℕ) (g : ℝ × E → ℝ × E) : Prop :=
  JetBoundAt k 2 (B * 4)⁻¹ (g - id) p (m * P⁻¹ ^ 23)

/-- Can add the motion F for n additional letters, after *any* paid-for map, provided
there is room in total allowance. Works on the wide interval used later for Taylor. -/
def Cost (P B : ℝ) (x : E) (n : ℕ) (F : ℝ → E → E) : Prop :=
  ∀ ⦃h : ℝ⦄, |h| ≤ P⁻¹ ^ 26 → ∀ ⦃t : ℝ⦄, |t| ≤ 1 →
    ∀ ⦃k m g⦄, Bill P B k (t, x) m g → ((m + n : ℕ) : ℝ) ≤ P ^ 3 →
      Bill P B k (t, x) (m + n) (up F h ∘ g)

variable {n : ℕ}

theorem Cost.then {r : ℕ} (f : Cost P B x n F) (g : Cost P B x r G) :
    Cost P B x (n + r) (fun t => G t ∘ F t) := by
  intro h hh t ht k m _ b l
  rw [← add_assoc] at l ⊢
  exact g hh ht (f hh ht b ((Nat.cast_le.mpr (Nat.le_add_right ..)).trans l)) l

theorem Window.stay (w : Window P B) (l : (n : ℝ) ≤ P ^ 3) :
    n * P⁻¹ ^ 23 ≤ P⁻¹ ^ 20 :=
  w.pay l le_rfl (w.nn _) le_rfl

theorem Cost.joint (f : Cost P B x n F) (w : Window P B) (l : (n : ℝ) ≤ P ^ 3)
    ⦃h : ℝ⦄ (hh : |h| ≤ P⁻¹ ^ 26) :
    Joint P B x F h := by
  intro k t ht
  have b : Bill P B k (t, x) 0 id := by
    rw [Bill, sub_self, Nat.cast_zero, zero_mul]
    exact JetBoundAt.zero
  have j := f hh ht b (by rwa [zero_add])
  rw [Bill, zero_add] at j
  exact j.snd.weaken (w.stay l)

theorem Cost.disp (f : Cost P B x n F) (w : Window P B) (l : (n : ℝ) ≤ P ^ 3) :
    Disp P B x F :=
  fun _ hh => f.joint w l (hh.trans (w.decay (by decide)))

/-- Compose displacements when the input displacement fits within the output jet radius. -/
theorem step {k : ℕ} {f g : E → E} {R S A B : ℝ} (hr : 0 ≤ R)
    (hf : JetBoundAt k 2 R (f - id) x A) (hg : JetBoundAt k 2 S (g - id) (f x) B) (h : A + R ≤ S) :
    JetBoundAt k 2 R (g ∘ f - id) x (A + B) := by
  have cf : ContDiffAt ℝ k f x := hf.smooth_of_displacement
  have hj : jetSeminorm k 2 R f x ≤ S := (hf.hle_of_displacement hr).trans h
  rw [show g ∘ f - id = (f - id) + ((g - id) ∘ f) by funext; simp]
  exact hf.add (hg.comp' cf hj)

theorem Window.cost (w : Window P B)
    (f : ∀ ⦃h : ℝ⦄, |h| ≤ P⁻¹ ^ 26 → ∀ ⦃t : ℝ⦄, |t| ≤ 1 →
      ∀ k q, dist q (t, x) ≤ B⁻¹ / 4 →
      JetBoundAt k 2 (B⁻¹ / 2) (up F h - id) q (P⁻¹ ^ 23)) :
    Cost P B x 1 F := by
  intro h hh t ht k m g b l
  have d := (w.stay ((Nat.cast_le.mpr (Nat.le_succ m)).trans l)).trans w.margin
  have j := f hh ht k (g (t, x)) (by rw [dist_eq_norm]; exact (JetBoundAt.norm_le b).trans d)
  rw [Bill, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  refine step (inv_nonneg.mpr (mul_nonneg w.pos.le (by norm_num))) b j ?_
  rw [mul_inv, ← div_eq_mul_inv]
  linarith only [d]

/-! ## One letter

The lift produces joint control by reducing to a spatial jet estimate.
We include exponent ℓ = 2 to handle the quadratic clock for the comparison
flow when splitting a bracket. All dependence on the first coordinate in `up` of
a letter is put into the field: it is the flow of the lifted field at a *fixed*
small time (the multiple of h^ℓ).
-/

variable {v : E → E} {ℓ : ℕ}

/-- Freeze the first coordinate as a clock multiplier. -/
def lift (ℓ : ℕ) (v : E → E) (p : ℝ × E) : ℝ × E := (0, p.1 ^ ℓ • v p.2)

open ContinuousLinearMap in
theorem Window.lift_jet (w : Window P B) (hv : Input B x v) (l : ℓ ≤ 2)
    {t : ℝ} (ht : |t| ≤ 1) (k : ℕ) :
    JetBoundOn k 2 B⁻¹ (lift ℓ v) (closedBall (t, x) 1) (P ^ 2) := by
  intro q hq
  rw [mem_closedBall, Prod.dist_eq] at hq
  obtain ⟨d, e⟩ := max_le_iff.mp hq
  have a : |q.1| + max 0 B⁻¹ ≤ 3 := by
    have := (abs_sub_abs_le_abs_sub q.1 t).trans d
    linarith only [this, ht, max_le zero_le_one (inv_le_one_of_one_le₀ w.one)]
  have i : JetBoundAt k 2 B⁻¹ Prod.fst q 3 :=
    (JetBoundAt.id.weaken a).precomp_of_le (fst ℝ ℝ E) (norm_fst_le ..) (one_mul _).le
  have j : JetBoundAt k 2 B⁻¹ (fun p : ℝ × E => v p.2) q B :=
    (hv.jet _ e _).precomp_of_le (snd ℝ ℝ E) (norm_snd_le ..) (one_mul _).le
  refine (JetBoundAt.zero.prodMk ((i.pow ℓ).smul j)).weaken ?_
  rw [zero_add, sq]
  exact mul_le_mul ((pow_le_pow_right₀ (by norm_num) l).trans
    ((by norm_num : (3 : ℝ) ^ 2 ≤ 100).trans w.big)) w.le w.pos.le w.Ppos.le

variable [CompleteSpace E]

theorem lift_curve (h : CompleteFlow v) (ℓ : ℕ) (p : ℝ × E) (s : ℝ) :
    IsIntegralCurveOn (fun u => (p.1, act v ((u - s) * p.1 ^ ℓ) p.2))
      (fun _ => lift ℓ v) univ := by
  intro u _
  apply HasDerivAt.hasDerivWithinAt
  unfold lift
  refine (hasDerivAt_const u p.1).prodMk ?_
  simpa [Function.comp_def] using (act_deriv h ((u - s) * p.1 ^ ℓ) p.2).scomp u
    (((hasDerivAt_id' u).sub_const s).mul_const (p.1 ^ ℓ))

theorem lift_vc (h : CompleteFlow v) (ℓ : ℕ) :
    CompleteFlow (lift ℓ v) := by
  have c : ContDiff ℝ ∞ (lift ℓ v) := contDiff_const.prodMk
    ((contDiff_fst.pow ℓ).smul (h.smooth.comp contDiff_snd))
  apply CompleteVelocity.of_exists (by simp) le_rfl ordConnected_univ
    (cxOn_of_contDiff (c.comp contDiff_snd))
  exact fun s _ x => ⟨_, lift_curve h ℓ x s, by simp⟩

theorem lift_act (h : CompleteFlow v) (ℓ : ℕ) (t : ℝ) (p : ℝ × E) :
    act (lift ℓ v) t p = (p.1, act v (t * p.1 ^ ℓ) p.2) := by
  have e := (lift_vc h ℓ).flow_eq (mem_univ 0) (mem_univ t) (lift_curve h ℓ p 0)
  simpa [act] using e

namespace Window

variable (w : Window P B)
include w

theorem letter (hv : Input B x v) {a : ℝ} (ha : |a| ≤ P) (l : ℓ = 1 ∨ ℓ = 2) :
    Cost P B x 1 (fun z => act v (a * z ^ ℓ)) := by
  apply w.cost
  intro h hh t ht k q hq
  have e : up (fun z => act v (a * z ^ ℓ)) h = act (lift ℓ v) (a * h ^ ℓ) := by
    funext p
    rw [lift_act hv.vc, up, mul_pow, mul_assoc]
  have d : |a * h ^ ℓ| * P ^ 2 ≤ P⁻¹ ^ 23 := by
    rw [abs_mul, mul_comm, ← mul_assoc]
    refine w.pay (i := 3) ?_ (w.keep hh (by omega)) (abs_nonneg _) le_rfl
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  have b := inv_pos.mpr w.pos
  have small : |a * h ^ ℓ - 0| * P ^ 2 < B⁻¹ / 2 := by
    rw [sub_zero]
    exact ((d.trans (w.decay (by decide))).trans w.margin).trans_lt (by linarith only [b])
  have sub : closedBall q (B⁻¹ / 2) ⊆ closedBall (t, x) 1 :=
    closedBall_subset_closedBall' (by linarith only [hq, inv_le_one_of_one_le₀ w.one])
  have j := (lift_vc hv.vc ℓ).jetNorm_disp_ball trivial trivial (nat_le_infty k) b.le
    (fun _ _ => (w.lift_jet hv (by omega) ht k).subset sub) small
  rw [e]
  exact j.weaken (by rwa [sub_zero])

/-! ## Short paths are cheap -/

public theorem act_disp (hv : Input B x v) :
    Disp P B x (act v) := by
  have c := w.letter hv (abs_one.trans_le w.base) (.inl rfl)
  simp only [pow_one, one_mul] at c
  exact c.disp w (by simpa using one_le_pow₀ w.base)

variable {ι : Type} {X : ι → E → E} {u : Word ι} {Z : E → E}

theorem run_cost (hx : ∀ i, Input B x (X i)) (hu : Short P u) :
    Cost P B x u.length (run X u) := by
  induction u with
  | nil => exact fun _ _ _ _ _ _ _ b _ => b
  | cons a u ih =>
    have c := w.letter (hx a.1) (hu.coeff a (.head ..)) (.inl rfl)
    simp only [pow_one] at c
    rw [List.length_cons, add_comm]
    exact c.then (ih (hu.sublist (List.sublist_cons_of_sublist _ (List.Sublist.refl _))))

theorem room (hu : Short P u) :
    (↑(u.length + 1) : ℝ) ≤ P ^ 3 := by
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  calc
    _ ≤ P ^ 2 + P ^ 2 := add_le_add hu.length (one_le_pow₀ w.base)
    _ ≤ _ := by
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left ((by norm_num : (2 : ℝ) ≤ 4).trans w.four) (sq_nonneg _)

public theorem run_disp (hx : ∀ i, Input B x (X i)) (hu : Short P u) :
    Disp P B x (run X u) :=
  (w.run_cost hx hu).disp w ((Nat.cast_le.mpr (Nat.le_succ _)).trans (w.room hu))

theorem residual_cost (hx : ∀ i, Input B x (X i)) (hz : Input B x Z)
    (hu : Short P u) (l : ℓ = 1 ∨ ℓ = 2) :
    Cost P B x (u.length + 1) (residual X Z ℓ u) := by
  have c := w.letter hz (abs_one.trans_le w.base) l
  simp only [one_mul] at c
  rw [← length_rev]
  exact (w.run_cost hx hu.rev).then c

public theorem residual_disp (hx : ∀ i, Input B x (X i)) (hz : Input B x Z)
    (hu : Short P u) (l : ℓ = 1 ∨ ℓ = 2) :
    Disp P B x (residual X Z ℓ u) ∧ Disp P B x (residualInv X Z ℓ u) := by
  have c := w.letter hz (show |-1| ≤ P by simpa using w.base) l
  simp only [neg_one_mul] at c
  exact ⟨(w.residual_cost hx hz hu l).disp w (w.room hu),
    (c.then (w.run_cost hx hu)).disp w (by rw [add_comm]; exact w.room hu)⟩

end Window

/-! ## Accuracy by Taylor

Rescale a target time h to a = P^3 h, still in the wide interval. We have jet
control on the path (at x) parametrized as F(a t), and evaluate at d = P^(−3),
so each order gains at least a factor of P (evaluation distance d is ≤ P⁻¹ times
the jet radius). At fixed finite order we can assume P absorbs the cost of passing
to Gevrey-1 bounds.
-/

variable {k : ℕ}

omit [CompleteSpace E] in
theorem Lead.vanish {v : E → E} (l : Lead (k + 1) F G v) (x : E) (d : ℝ) :
    taylorApprox k (fun t => F t x - G t x) 0 d = 0 := by
  obtain ⟨H, c, e, _⟩ := l.factor
  simp_rw [e]
  refine Finset.sum_eq_zero fun i hi => ?_
  have a : ContDiff ℝ i (fun t : ℝ => t ^ (k + 1)) := contDiff_id.pow _
  have b := (c.of_le (nat_le_infty i)).comp (contDiff_id.prodMk (contDiff_const (c := x)))
  have z : iteratedDeriv i (fun t => t ^ (k + 1) • H (t, x)) 0 = 0 := by
    rw [← iteratedDerivWithin_univ]
    refine (iteratedDerivWithin_smul (mem_univ _) uniqueDiffOn_univ
      a.contDiffWithinAt b.contDiffWithinAt).trans ?_
    refine Finset.sum_eq_zero fun j hj => ?_
    have : j ≠ k + 1 := (lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hj)
      (Finset.mem_range.mp hi)).ne
    rw [iteratedDerivWithin_univ, iteratedDeriv_fun_pow_zero, ite_eq_right this]
    simp
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, z, smul_zero, smul_zero]

theorem Window.accurate (w : Window P B) (hk : (k + 1).factorial ≤ P)
    (wide : ∀ ⦃a⦄, |a| ≤ P⁻¹ ^ 26 → Joint P B x F a)
    {v} (l : Lead (k + 1) F (fun _ => id) v)
    {h : ℝ} (hh : |h| ≤ P⁻¹ ^ 64) : dist (F h x) x ≤ P⁻¹ ^ (k + 1) := by
  let a := P ^ 3 * h
  have ha : |a| ≤ P⁻¹ ^ 26 := by
    rw [abs_mul, abs_of_pos (pow_pos w.Ppos _)]
    exact w.pay le_rfl hh (abs_nonneg _) (by decide)
  let d := P⁻¹ ^ 3
  have m : (k + 1).factorial * P⁻¹ ^ 20 ≤ 1 := by
    simpa using w.pay (k := 0) (hk.trans_eq (pow_one P).symm)
      le_rfl (w.nn 20) (by decide)
  have j : JetBoundOn (k + 1) 1 (B * 4)⁻¹ (fun t => F (a * t) x - x) (segment ℝ 0 (0 + d)) 1 := by
    rw [segment_eq_uIcc, zero_add, uIcc_of_le (w.nn 3)]
    exact fun t ht => (wide ha (k + 1) t
      ((abs_of_nonneg ht.1).trans_le (ht.2.trans (w.tiny 3)))).slice_left.one_of_two.weaken m
  have b := inv_pos.mpr (mul_pos w.pos (by norm_num : (0 : ℝ) < 4))
  have hz := (l.scale a).vanish x d
  simp only [id_eq] at hz
  have clk : a * d = h := by
    rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ w.Ppos.ne', one_pow, one_mul]
  have t := j.taylor_le b
  rw [hz, sub_zero, zero_add, clk, ← dist_eq_norm, one_mul] at t
  refine t.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [Real.norm_of_nonneg (w.nn 3), div_inv_eq_mul, mul_comm]
  simpa using w.pay (k := 1) w.rad le_rfl (w.nn 3) le_rfl

/-! ## Splitting theorem -/

variable {ι : Type}

/-- Specification of the quantitative splitting word; includes accuracy to A
via residual displacement at x. Thus, for example, the error when using the word
instead of the exact flow is ≤ A if the word would end at x. The local bounds
on the fields here are on the unit ball about x, and required on both the input
fields and the field to be implemented (the sum or bracket). -/
public structure Program [Fintype ι] (s : Spec ι) (P A : ℝ) (u : Word ι) : Prop
    extends Large P where
  short : Short P u
  clock_eq : s.degree = 1 → ∀ v, clock v u = ∑ i, v i
  sharp : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : ι → E → E} {Z : E → E} {B x}, Window P B →
    (∀ i, Input B x (X i)) → Input B x Z → s.Applies X Z →
    ∀ {h}, |h| ≤ P⁻¹ ^ 64 → dist (residual X Z s.degree u h x) x ≤ A

@[expose] public def GoodParam (P A : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (s : Spec ι), (Fintype.card ι : ℝ) ≤ P → ∃ u, Program s P A u

theorem eventual (D : ℕ) (hl : 0 < ℓ) :
    ∀ᶠ P : ℝ in atTop, ∀ {ι : Type} [Fintype ι] (s : Spec ι),
      s.degree = ℓ → (Fintype.card ι : ℝ) ≤ P → ∃ u, Program s P (P⁻¹ ^ D) u := by
  obtain ⟨C, -, f⟩ := exists_recipe hl D
  filter_upwards [eventually_ge_atTop (100 : ℝ), eventually_ge_atTop C,
    eventually_ge_atTop ((ℓ + D + 1).factorial : ℝ)] with P big hc hk ι _ s hs hi
  obtain ⟨u, r⟩ := f s hs
  have short := r.short hc hi
  refine ⟨u, ⟨big⟩, short, r.clock_eq, ?_⟩
  intro E _ _ _ X Z B x w hx hz e h hh
  obtain ⟨_, l⟩ := r.residual_lead (fun i => (hx i).vc) hz.vc e
  have c := w.residual_cost hx hz short s.cases_degree
  exact (w.accurate hk (c.joint w (w.room short)) l hh).trans (w.decay (by omega))

/-- Arbitrary polynomial accuracy without changing clock/cost exponents. -/
public theorem eventually_goodParam (D : ℕ) :
    ∀ᶠ P : ℝ in atTop, GoodParam P (P⁻¹ ^ D) := by
  filter_upwards [eventual D (show 0 < 1 by decide), eventual D (show 0 < 2 by decide)]
    with P h₁ h₂ ι _ s
  rcases s.cases_degree with h | h
  · exact h₁ s h
  · exact h₂ s h

end VorticityPreparation.Split

end

end OAI.MathematicalPhysics.NavierStokes
