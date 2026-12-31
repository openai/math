module

public import OAI.Analysis.ODE.CompleteFlow.Definition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.Analysis.Calculus.JetBounds.Integral
import Mathlib.Analysis.Calculus.TaylorIntegral
import OAI.Analysis.VectorCalculus.FrechetDerivative
import OAI.Analysis.ODE.CompleteFlow.Regularity

/-!
# Signed products of arbitrary order: qualitative part

Paper I, lemma `cost:splitting`. Given a sum or bracket instruction (`Spec`), we
approximate its flow by a word in flows of the constituent fields. Time can have either
sign. The approximation is high-order in the time parameter (`Lead`), and the number
and size of coefficients have controlled growth in terms of the number of fields at
each fixed order: see `Recipe`, `exists_recipe`. For simplicity we bound total word
length rather than occurrences per field. For the asymptotic application this suffices
(polynomial losses in the number of fields are affordable). We assume smoothness and
global existence throughout. The next file (`Sharp`) turns this into a quantitative tool.

We arrange the high-order cancellation as in the paper, via leading discrepancies.
If two smooth paths F and G of maps through identity agree at zero to order m − 1, we
track their first (possible) mismatch, the order-m coefficient of their difference.
We encode this (`Lead m F G X`, X the mismatch) by **smooth divisibility** of the
difference by t^m. So all the necessary calculus here, including the product rules for
`Lead`, is first derivative calculus. In particular the easy divided difference
trick with an integral over a segment (`dd`, `avg`) is handy.

Chronological order: for instance two letters f then g implement g ∘ f. In calling
a composition "left" or "right" we refer to position next to ∘.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.ODE.CompleteFlow OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace VorticityPreparation.Split

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## First discrepancy calculus -/

section Difference

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

section

/-- Average derivative in the direction `w`, on a segment from `p` to `p + v`. -/
def avg (F : E → Y) (p v w : E) : Y :=
  ∫ u in (0 : ℝ)..1, fderiv ℝ F (p + u • v) w

theorem smooth_avg {F : E → Y} (h : ContDiff ℝ ∞ F) {p v w : E → E}
    (hp : ContDiff ℝ ∞ p) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun z => avg F (p z) (v z) (w z)) := by
  have g : ContDiff ℝ ∞ (fun z : ℝ × E => p z.2 + z.1 • v z.2) :=
    (hp.comp contDiff_snd).add (contDiff_fst.smul (hv.comp contDiff_snd))
  apply contDiff_interval (f := fun u z => fderiv ℝ F (p z + u • v z) (w z)) le_rfl
  exact ((h.fderiv_right (by simp)).comp g).clm_apply (hw.comp contDiff_snd)

variable [CompleteSpace Y]

theorem avg_sub {F : E → Y} (h : ContDiff ℝ ∞ F) (p w : E) (a : ℝ) :
    F (p + a • w) - F p = a • avg F p (a • w) w := by
  rw [map_add_eq_sum_add_integral_iteratedFDeriv (n := 0) (fun _ _ => h.contDiffAt.of_le (by simp))]
  simp [iteratedFDeriv_one_apply, avg, intervalIntegral.integral_smul]

theorem avg_zero (F : E → Y) (p w : E) : avg F p 0 w = fderiv ℝ F p w := by
  simp [avg]

end

variable {F : ℝ × E → Y}

/-- Time divided difference, including derivative at the origin. -/
def dd (F : ℝ × E → Y) (p : ℝ × E) : Y :=
  avg F (0, p.2) (p.1, 0) (1, 0)

theorem smooth_dd (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (dd F) :=
  smooth_avg h (contDiff_const.prodMk contDiff_snd) (contDiff_fst.prodMk contDiff_const)
    contDiff_const

variable [CompleteSpace Y]

theorem dd_sub (h : ContDiff ℝ ∞ F) (t : ℝ) (x : E) :
    F (t, x) - F (0, x) = t • dd F (t, x) := by
  simpa [dd] using avg_sub h (0, x) (1, 0) t

theorem hasDerivAt_dd (h : ContDiff ℝ ∞ F) (x : E) :
    HasDerivAt (fun t => F (t, x)) (dd F (0, x)) 0 := by
  change HasDerivAt _ (avg F (0, x) 0 (1, 0)) _
  rw [avg_zero]
  exact (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x))

end Difference

structure Path (F : ℝ → E → E) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry F)
  start : F 0 = id

/-- F agrees with G through degrees < m, with leading discrepancy X at degree m. -/
structure Lead (m : ℕ) (F G : ℝ → E → E) (X : E → E) : Prop where
  lhs : Path F
  rhs : Path G
  factor : ∃ H : ℝ × E → E, ContDiff ℝ ∞ H ∧
    (∀ t x, F t x - G t x = t ^ m • H (t, x)) ∧ ∀ x, H (0, x) = X x

section

variable {m : ℕ} {F G K : ℝ → E → E} {X Y : E → E}

theorem path_id : Path (fun _ => (id : E → E)) := ⟨contDiff_snd, rfl⟩

theorem Path.comp (h : Path F) (g : Path G) : Path (fun t => F t ∘ G t) :=
  ⟨h.smooth.comp (contDiff_fst.prodMk g.smooth), by rw [h.start, g.start]; rfl⟩

theorem Path.time (h : Path F) {a : ℝ → ℝ} (ca : ContDiff ℝ ∞ a) (za : a 0 = 0) :
    Path (fun t => F (a t)) :=
  ⟨h.smooth.comp ((ca.comp contDiff_fst).prodMk contDiff_snd), by rw [za, h.start]⟩

theorem Path.scale (h : Path F) (a : ℝ) : Path (fun t => F (a * t)) :=
  h.time (contDiff_const.mul contDiff_id) (mul_zero _)

theorem Lead.refl (h : Path F) : Lead m F F 0 :=
  ⟨h, h, fun _ => 0, contDiff_const, by simp, fun _ => rfl⟩

theorem Lead.symm (h : Lead m F G X) : Lead m G F (-X) := by
  obtain ⟨U, c, e, z⟩ := h.factor
  refine ⟨h.rhs, h.lhs, fun p => -U p, c.neg, fun t x => ?_, fun x => congrArg Neg.neg (z x)⟩
  rw [smul_neg, ← e, neg_sub]

theorem Lead.trans (h : Lead m F G X) (g : Lead m G K Y) : Lead m F K (X + Y) := by
  obtain ⟨U, c, e, z⟩ := h.factor
  obtain ⟨V, d, f, w⟩ := g.factor
  refine ⟨h.lhs, g.rhs, fun p => U p + V p, c.add d, fun t x => ?_, ?_⟩
  · rw [smul_add, ← e, ← f, sub_add_sub_cancel]
  · simp [z, w]

theorem Lead.right (h : Lead m F G X) (k : Path K) :
    Lead m (fun t => F t ∘ K t) (fun t => G t ∘ K t) X := by
  obtain ⟨U, c, e, z⟩ := h.factor
  refine ⟨h.lhs.comp k, h.rhs.comp k, fun p => U (p.1, K p.1 p.2),
    c.comp (contDiff_fst.prodMk k.smooth), fun t x => e _ _, ?_⟩
  simp [k.start, z]

theorem Lead.scale (h : Lead m F G X) (a : ℝ) :
    Lead m (fun t => F (a * t)) (fun t => G (a * t)) (a ^ m • X) := by
  obtain ⟨U, c, e, z⟩ := h.factor
  refine ⟨h.lhs.scale a, h.rhs.scale a, fun p => a ^ m • U (a * p.1, p.2),
    contDiff_const.smul (c.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)), ?_, ?_⟩
  · intro t x
    rw [e, mul_pow, smul_smul, mul_comm (a ^ m)]
  · simp [z]

variable [CompleteSpace E]

theorem Lead.succ (h : Lead m F G 0) : ∃ X, Lead (m + 1) F G X := by
  obtain ⟨U, c, e, z⟩ := h.factor
  refine ⟨_, h.lhs, h.rhs, dd U, smooth_dd c, fun t x => ?_, fun x => rfl⟩
  rw [e, pow_succ, mul_smul, ← dd_sub c, z, Pi.zero_apply, sub_zero]

/-- Left composition, without assuming the outer map starts at identity. -/
theorem Lead.post (h : Lead m F G X) {V : ℝ × E → E} (cV : ContDiff ℝ ∞ V)
    (zV : ∀ x, V (0, x) = Y x) :
    ∃ H : ℝ × E → E, ContDiff ℝ ∞ H ∧
      (∀ t x, V (t, F t x) - V (t, G t x) = t ^ m • H (t, x)) ∧
      ∀ x, H (0, x) = fderiv ℝ Y x (X x) := by
  obtain ⟨U, c, e, z⟩ := h.factor
  refine ⟨fun p => avg V (p.1, G p.1 p.2) (0, F p.1 p.2 - G p.1 p.2) (0, U p),
    smooth_avg cV (contDiff_fst.prodMk h.rhs.smooth)
      (contDiff_const.prodMk (h.lhs.smooth.sub h.rhs.smooth)) (contDiff_const.prodMk c), ?_, ?_⟩
  · intro t x
    simpa [← e] using avg_sub cV (t, G t x) (0, U (t, x)) (t ^ m)
  · intro x
    simp only [h.rhs.start, h.lhs.start, id_eq, sub_self, z, Prod.mk_zero_zero, avg_zero]
    rw [← funext zV]
    exact (fderiv_right_eq (f := Function.curry V) (cV.differentiable (by simp) _) _).symm

theorem Lead.left (h : Lead m F G X) (k : Path K) :
    Lead m (fun t => K t ∘ F t) (fun t => K t ∘ G t) X := by
  obtain ⟨U, c, e, z⟩ := h.post k.smooth (congrFun k.start)
  refine ⟨k.comp h.lhs, k.comp h.rhs, U, c, e, ?_⟩
  simpa using z

theorem Lead.comp {L} (h : Lead m F G X) (k : Lead m K L Y) :
    Lead m (fun t => F t ∘ K t) (fun t => G t ∘ L t) (X + Y) :=
  (h.right k.lhs).trans (k.left h.rhs)

/-- Inversion negates the first mismatch. -/
theorem Lead.inverse {L} (h : Lead m F G X)
    (k : Path K) (hk : ∀ t, K t ∘ F t = id) (l : Path L) (hl : ∀ t, G t ∘ L t = id) :
    Lead m K L (-X) := by
  have hm := ((h.left k).right l).symm
  have e (t) : (K t ∘ G t) ∘ L t = K t := by rw [Function.comp_assoc, hl, Function.comp_id]
  simpa only [hk, e, Function.id_comp] using hm

theorem Path.lead_pow (h : Path F) (d : ∀ x, HasDerivAt (fun t => F t x) (X x) 0)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    Lead ℓ (fun t => F (t ^ ℓ)) (fun _ => id) X := by
  refine ⟨h.time (contDiff_id.pow ℓ) (zero_pow hℓ), path_id,
    fun p => dd (Function.uncurry F) (p.1 ^ ℓ, p.2),
    (smooth_dd h.smooth).comp ((contDiff_fst.pow ℓ).prodMk contDiff_snd), ?_, ?_⟩
  · intro t x
    simpa [Function.uncurry, h.start] using dd_sub h.smooth (t ^ ℓ) x
  · intro x
    simp only [zero_pow hℓ]
    exact (hasDerivAt_dd h.smooth x).unique (d x)

theorem Path.lead (h : Path F) (d : ∀ x, HasDerivAt (fun t => F t x) (X x) 0) :
    Lead 1 F (fun _ => id) X := by
  simpa using h.lead_pow d one_ne_zero

/-- Swap two factors; at the combined order one sees the bracket. -/
theorem Lead.swap {n} (h : Lead m F (fun _ => id) X) (g : Lead n G (fun _ => id) Y) :
    Lead (m + n) (fun t => G t ∘ F t) (fun t => F t ∘ G t)
      (fun x => fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) := by
  obtain ⟨U, cU, eU, zU⟩ := h.factor
  obtain ⟨V, cV, eV, zV⟩ := g.factor
  obtain ⟨A, cA, eA, zA⟩ := h.post cV zV
  obtain ⟨B, cB, eB, zB⟩ := g.post cU zU
  refine ⟨g.lhs.comp h.lhs, h.lhs.comp g.lhs, fun p => A p - B p, cA.sub cB, ?_,
    by simp [zA, zB]⟩
  intro t x
  simp only [Function.comp_apply]
  simp only [id_eq] at eU eV eA eB
  rw [smul_sub, pow_add, mul_smul, mul_smul, smul_comm (t ^ m) (t ^ n) (A _),
      ← eA, ← eB, smul_sub, smul_sub, ← eV, ← eV, ← eU, ← eU]
  abel

end

/-! ## Words in autonomous flows -/

/-- Smooth autonomous field, complete in both directions. -/
abbrev CompleteFlow (v : E → E) := CompleteVelocity ∞ (fun _ => v) univ

variable {ι : Type}

/-- A word, in chronological order, in the vector fields indexed by `ι`. -/
abbrev Word (ι : Type) := List (ι × ℝ)

/-- Reverse the word and negate times. -/
def rev (w : Word ι) : Word ι :=
  w.reverse.map (fun a => (a.1, -a.2))

/-- Autonomous flow shorthand. -/
abbrev act (v : E → E) := flow (fun _ => v) 0

/-- Compose a word of flows in chronological order, scaling times by `h`. -/
def run (X : ι → E → E) (w : Word ι) (h : ℝ) : E → E :=
  w.foldr (fun a f => f ∘ act (X a.1) (a.2 * h)) id

/-- Short for the coarse cost estimates at parameter P (see next file). We typically
take P large enough to absorb constants *and* the number of fields. -/
structure Short (P : ℝ) (w : Word ι) : Prop where
  length : (w.length : ℝ) ≤ P ^ 2
  coeff : ∀ a ∈ w, |a.2| ≤ P

theorem short_one {P b : ℝ} (hp : 1 ≤ P) (i : ι) (hb : |b| ≤ P) : Short P [(i, b)] where
  length := by simpa using one_le_pow₀ hp (n := 2)
  coeff := by simpa

/-- Total clock contribution of the letters if each letter of type `i` has speed `v i`. -/
def clock (v : ι → ℝ) (w : Word ι) : ℝ :=
  (w.map (fun a => a.2 * v a.1)).sum

section Word

@[simp] theorem rev_nil : rev ([] : Word ι) = [] := rfl

theorem rev_cons (a : ι × ℝ) (w : Word ι) :
    rev (a :: w) = rev w ++ [(a.1, -a.2)] := by simp [rev]

@[simp] theorem rev_rev (w : Word ι) : rev (rev w) = w := by
  simp [rev, Function.comp_def]

@[simp] theorem length_rev (w : Word ι) : (rev w).length = w.length := by simp [rev]

variable {P : ℝ} {w v : Word ι}

theorem Short.sublist (hw : Short P w) (h : v.Sublist w) : Short P v where
  length := (Nat.cast_le.mpr h.length_le).trans hw.length
  coeff a ha := hw.coeff a (h.subset ha)

theorem Short.rev (hw : Short P w) : Short P (rev w) where
  length := by simpa using hw.length
  coeff a ha := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    simpa using hw.coeff b (List.mem_reverse.mp hb)

variable (X : ι → E → E)

@[simp] theorem run_nil (z : ℝ) : run X [] z = id := rfl

theorem run_cons (a : ι × ℝ) (w : Word ι) (z : ℝ) :
    run X (a :: w) z = run X w z ∘ act (X a.1) (a.2 * z) := rfl

theorem run_append (u v : Word ι) (z : ℝ) :
    run X (u ++ v) z = run X v z ∘ run X u z := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append, run_cons, run_cons, ih]; rfl

@[simp] theorem act_zero (v : E → E) : act v 0 = id := flow_self _ _

variable (c : ι → ℝ)

@[simp] theorem clock_nil : clock c [] = 0 := rfl

theorem clock_cons (a : ι × ℝ) (w : Word ι) :
    clock c (a :: w) = a.2 * c a.1 + clock c w := by simp [clock]

theorem clock_append (u v : Word ι) :
    clock c (u ++ v) = clock c u + clock c v := by simp [clock]

theorem clock_rev (w : Word ι) : clock c (rev w) = -clock c w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [rev_cons, clock_append, clock_cons, ih]

end Word

def scale (a : ℝ) (w : Word ι) : Word ι :=
  w.map (fun z => (z.1, z.2 * a))

theorem run_scale (X : ι → E → E) (a : ℝ) (w : Word ι) :
    run X (scale a w) = fun t => run X w (a * t) := by
  unfold scale
  induction w with
  | nil => rfl
  | cons z w ih =>
    funext t
    rw [List.map_cons, run_cons, ih, run_cons, mul_assoc]

theorem clock_scale (v : ι → ℝ) (a : ℝ) (w : Word ι) :
    clock v (scale a w) = a * clock v w := by
  unfold scale
  induction w with
  | nil => simp
  | cons z w ih =>
    rw [List.map_cons, clock_cons, ih, clock_cons]
    ring

section Flow

variable {v : E → E}

theorem CompleteFlow.smooth (h : CompleteFlow v) : ContDiff ℝ ∞ v :=
  contDiff_iff_contDiffAt.mpr fun _ => h.cx.smooth ⟨mem_univ (0 : ℝ), mem_univ _⟩

variable [CompleteSpace E]

theorem act_deriv (h : CompleteFlow v) (t : ℝ) (x : E) :
    HasDerivAt (fun s => act v s x) (v (act v t x)) t :=
  hasDerivWithinAt_univ.mp (h.flow_deriv (mem_univ _) (mem_univ _) _)

theorem act_add (h : CompleteFlow v) (t s : ℝ) :
    act v t ∘ act v s = act v (t + s) := by
  funext x
  refine h.flow_eq' (mem_univ 0) (mem_univ t) (γ := fun u => act v (u + s) x) ?_ (by simp)
  intro u _
  apply HasDerivAt.hasDerivWithinAt
  simpa [Function.comp_def] using (act_deriv h (u + s) x).scomp u ((hasDerivAt_id' u).add_const s)

theorem CompleteFlow.left (h : CompleteFlow v) (t : ℝ) :
    Function.LeftInverse (act v (-t)) (act v t) :=
  congrFun (by rw [act_add h, neg_add_cancel, act_zero] : act v (-t) ∘ act v t = id)

theorem CompleteFlow.right (h : CompleteFlow v) (t : ℝ) :
    Function.LeftInverse (act v t) (act v (-t)) := by simpa using h.left (-t)

theorem path_act (h : CompleteFlow v) : Path (act v) :=
  ⟨(h.flow_joint_univ (h.smooth.comp contDiff_snd)).comp
    (contDiff_const.prodMk contDiff_id), act_zero _⟩

theorem CompleteFlow.deriv (h : CompleteFlow v) (x) : HasDerivAt (fun t => act v t x) (v x) 0 :=
  by simpa using act_deriv h 0 x

theorem lead_act (h : CompleteFlow v) : Lead 1 (act v) (fun _ => id) v :=
  (path_act h).lead h.deriv

variable {X : ι → E → E}

theorem path_run (h : ∀ i, CompleteFlow (X i)) (w : Word ι) : Path (run X w) := by
  induction w with
  | nil => exact path_id
  | cons a w ih => exact ih.comp ((path_act (h _)).scale _)

theorem run_left (hX : ∀ i, CompleteFlow (X i)) (w : Word ι) (z : ℝ) :
    Function.LeftInverse (run X (rev w) z) (run X w z) := by
  induction w with
  | nil => exact fun x => rfl
  | cons a w ih =>
    rw [rev_cons, run_append, run_cons, run_cons, run_nil, Function.id_comp, neg_mul]
    exact ih.comp ((hX _).left _)

theorem run_right (hX : ∀ i, CompleteFlow (X i)) (w : Word ι) (z : ℝ) :
    Function.LeftInverse (run X w z) (run X (rev w) z) := by
  simpa using run_left hX (rev w) z

end Flow

/-! ## Cancellation of discrepancy
We use the coefficient rescaling of Jean and Koseleff as in the paper. -/

/-- Either a sum (degree 1) or a bracket (degree 2). -/
inductive Spec (ι : Type)
  | sum
  | bracket (i j : ι)

def Spec.degree : Spec ι → ℕ
  | .sum => 1
  | .bracket .. => 2

theorem Spec.cases_degree (s : Spec ι) : s.degree = 1 ∨ s.degree = 2 := by
  cases s <;> simp [degree]

theorem Spec.pos (s : Spec ι) : 0 < s.degree := by
  rcases s.cases_degree with h | h <;> omega

def Spec.Applies [Fintype ι] (s : Spec ι) (X : ι → E → E) (Z : E → E) : Prop :=
  match s with
  | .sum => Z = ∑ i, X i
  | .bracket i j => Z = fun x => fderiv ℝ (X j) x (X i x) - fderiv ℝ (X i) x (X j x)

/-- The exact flow equals the word followed by this residual displacement map. -/
def residual (X : ι → E → E) (Z : E → E) (ℓ : ℕ) (w : Word ι) (z : ℝ) : E → E :=
  act Z (z ^ ℓ) ∘ run X (rev w) z

/-- The inverse of `residual`. -/
def residualInv (X : ι → E → E) (Z : E → E) (ℓ : ℕ) (w : Word ι) (z : ℝ) : E → E :=
  run X w z ∘ act Z (-(z ^ ℓ))

variable {X : ι → E → E} {Z : E → E}

variable {ℓ m : ℕ}

private theorem path_powi [CompleteSpace E] (h : CompleteFlow Z) (hℓ : 0 < ℓ) :
    Path (fun t => act Z (-(t ^ ℓ))) :=
  (path_act h).time ((contDiff_id.pow ℓ).neg) (by simp [hℓ.ne'])

theorem path_pair [CompleteSpace E] (hx : ∀ i, CompleteFlow (X i))
    (hz : CompleteFlow Z) (hℓ : 0 < ℓ) (w : Word ι) :
    Path (residual X Z ℓ w) ∧ Path (residualInv X Z ℓ w) :=
  ⟨((path_act hz).time (contDiff_id.pow ℓ) (zero_pow hℓ.ne')).comp (path_run hx _),
    (path_run hx _).comp (path_powi hz hℓ)⟩

/-- Specification of a splitting word. `m` is discrepancy order; `C` ensures linear cost.
`clock_eq` is a useful invariant when splitting a time-dependent flow by augmenting
with a clock: if the field indexed by i has constant speed v i along the clock, then
a word here for the sum exactly realizes the total clock advance (not just to
some order). -/
structure Recipe [Fintype ι] (s : Spec ι) (m : ℕ) (C : ℝ) (w : Word ι) : Prop where
  length : (w.length : ℝ) ≤ C * Fintype.card ι
  coeff : ∀ z ∈ w, |z.2| ≤ C
  clock_eq : s.degree = 1 → ∀ v, clock v w = ∑ i, v i
  approx : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : ι → E → E} {Z : E → E}, (∀ i, CompleteFlow (X i)) → CompleteFlow Z → s.Applies X Z →
    ∃ V, Lead m (run X w) (fun t => act Z (t ^ s.degree)) V

/-! ### Base recipe to degree ℓ -/

private theorem advance [CompleteSpace E] {F} (hz : CompleteFlow Z) (hℓ : 0 < ℓ)
    (h : Lead ℓ F (fun _ => id) Z) :
    ∃ V, Lead (ℓ + 1) F (fun t => act Z (t ^ ℓ)) V := by
  have g := h.trans ((path_act hz).lead_pow hz.deriv hℓ.ne').symm
  rw [add_neg_cancel] at g
  exact g.succ

private theorem traverse [CompleteSpace E] (hx : ∀ i, CompleteFlow (X i)) (l : List ι) :
    Lead 1 (run X (l.map fun i => (i, 1))) (fun _ => id) (l.map X).sum := by
  induction l with
  | nil =>
    rw [List.map_nil, List.map_nil, List.sum_nil]
    exact Lead.refl path_id
  | cons i l ih =>
    have g := ih.comp (lead_act (hx i))
    rw [add_comm] at g
    have e : run X ((i :: l).map fun i => (i, 1)) = fun t =>
        run X (l.map fun i => (i, 1)) t ∘ act (X i) t := by
      funext t
      simp [run_cons]
    rw [e, List.map_cons, List.sum_cons]
    exact g

private theorem comm [CompleteSpace E] (hx : ∀ i, CompleteFlow (X i)) (i j : ι) :
    Lead 2 (run X [(i, 1), (j, 1), (i, -1), (j, -1)]) (fun _ => id)
      (fun x => fderiv ℝ (X j) x (X i x) - fderiv ℝ (X i) x (X j x)) := by
  have pair (i j : ι) : run X [(i, 1), (j, 1)] = fun t => act (X j) t ∘ act (X i) t := by
    funext t
    simp [run_cons]
  have h (i) := lead_act (hx i)
  have g := (h i).swap (h j)
  rw [← pair, ← pair] at g
  have k := g.left (path_run hx (rev [(j, 1), (i, 1)]))
  simp only [(run_left hx _ _).id] at k
  simp only [← run_append] at k
  exact k

private theorem base_recipe [Fintype ι] (s : Spec ι) : ∃ w, Recipe s (s.degree + 1) 4 w := by
  cases s with
  | sum =>
    refine ⟨Finset.univ.toList.map (fun i => (i, 1)), ?_, ?_, ?_, ?_⟩
    · simp only [List.length_map, Finset.length_toList, Finset.card_univ]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    · intro z hz
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
      norm_num
    · intro _ v
      simp [clock, Function.comp_def, Finset.sum_map_toList]
    · intro E _ _ _ X Z hx hz e
      apply advance hz (Spec.sum.pos)
      change Z = _ at e
      rw [e, ← Finset.sum_map_toList]
      exact traverse hx _
  | bracket i j =>
    refine ⟨[(i, 1), (j, 1), (i, -1), (j, -1)], ?_, ?_, ?_, ?_⟩
    · have h : (1 : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨i⟩)
      rw [show (([(i, 1), (j, 1), (i, -1), (j, -1)] : Word ι).length : ℝ) = 4 by norm_num]
      exact le_mul_of_one_le_right (by norm_num) h
    · norm_num
    · simp [Spec.degree]
    · intro E _ _ _ X Z hx hz e
      apply advance hz (Spec.bracket i j).pos
      change Z = _ at e
      rw [e]
      exact comm hx i j

/-! ### Improving order, and completing the induction -/

/-- The improving recursion on words. Compare each block against its corresponding
comparison flow; choose a,b so that comparison times sum to the target time,
and leading discrepancies cancel. -/
def improve (w : Word ι) (a b : ℝ) : Word ι :=
  scale a w ++ scale a w ++ rev (scale b w)

private theorem coefficients (hℓ : 0 < ℓ) (hm : ℓ < m) :
    ∃ a b : ℝ, -(b ^ ℓ) + (a ^ ℓ + a ^ ℓ) = 1 ∧ -(b ^ m) + (a ^ m + a ^ m) = 0 := by
  have pm := lt_trans hℓ hm
  let r : ℝ := 2 ^ (m : ℝ)⁻¹
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have rm : r ^ m = 2 := Real.rpow_inv_natCast_pow (by norm_num) pm.ne'
  have hd : 0 < 2 - r ^ ℓ := sub_pos.mpr (rm ▸ pow_lt_pow_right₀ hr hm)
  let a := ((2 - r ^ ℓ)⁻¹) ^ (ℓ : ℝ)⁻¹
  have ha : a ^ ℓ = (2 - r ^ ℓ)⁻¹ := Real.rpow_inv_natCast_pow (by positivity) hℓ.ne'
  refine ⟨a, r * a, ?_, ?_⟩
  · rw [mul_pow, ha]
    convert mul_inv_cancel₀ hd.ne' using 1
    ring
  · rw [mul_pow, rm]
    ring

private theorem improve_approx [CompleteSpace E] (hx : ∀ i, CompleteFlow (X i))
    (hz : CompleteFlow Z) (hℓ : 0 < ℓ) {a b : ℝ}
    (c : -(b ^ ℓ) + (a ^ ℓ + a ^ ℓ) = 1) (d : -(b ^ m) + (a ^ m + a ^ m) = 0)
    {w : Word ι} {V : E → E} (h : Lead m (run X w) (fun t => act Z (t ^ ℓ)) V) :
    ∃ U, Lead (m + 1) (run X (improve w a b)) (fun t => act Z (t ^ ℓ)) U := by
  have ha := h.scale a
  rw [← run_scale] at ha
  have hb := h.scale b
  rw [← run_scale] at hb
  have hi := hb.inverse (path_run hx _) (fun t => (run_left hx _ t).id) ((path_powi hz hℓ).scale b)
    (fun _ => (hz.right _).id)
  have e := hi.comp (ha.comp ha)
  rw [← neg_smul, ← add_smul, ← add_smul, d, zero_smul] at e
  have clk (t : ℝ) : -((b * t) ^ ℓ) + ((a * t) ^ ℓ + (a * t) ^ ℓ) = t ^ ℓ := by
    rw [mul_pow, mul_pow, ← neg_mul, ← add_mul, ← add_mul, c, one_mul]
  simp only [← run_append, act_add hz, clk] at e
  exact e.succ

private theorem improve_recipe [Fintype ι] {s : Spec ι} {w} {C : ℝ}
    (h : Recipe s m C w) (hc : 0 < C) {a b : ℝ}
    (c : -(b ^ s.degree) + (a ^ s.degree + a ^ s.degree) = 1)
    (d : -(b ^ m) + (a ^ m + a ^ m) = 0) :
    Recipe s (m + 1) (C * max 3 (max |a| |b|)) (improve w a b) where
  length := by
    simp only [improve, List.length_append, length_rev, scale, List.length_map, Nat.cast_add]
    calc _
      _ ≤ (C * Fintype.card ι) + (C * Fintype.card ι) + (C * Fintype.card ι) :=
        add_le_add (add_le_add h.length h.length) h.length
      _ = C * 3 * Fintype.card ι := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_max_left ..) hc.le) (by positivity)
  coeff z hz := by
    simp only [improve, List.mem_append, or_self] at hz
    rcases hz with ha | hb
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
      simp only [abs_mul]
      exact mul_le_mul (h.coeff z hz) (le_max_of_le_right (le_max_left ..)) (abs_nonneg _) hc.le
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hu)
      simp only [abs_neg, abs_mul]
      exact mul_le_mul (h.coeff z hz) (le_max_of_le_right (le_max_right ..)) (abs_nonneg _) hc.le
  clock_eq hs v := by
    rw [hs, pow_one, pow_one] at c
    rw [improve, clock_append, clock_append, clock_rev, clock_scale, clock_scale,
        h.clock_eq hs, add_comm _ (-_), ← neg_mul, ← add_mul, ← add_mul, c, one_mul]
  approx hx hz e := by
    obtain ⟨V, g⟩ := h.approx hx hz e
    exact improve_approx hx hz s.pos c d g

/-- Discrepancy of order at least `ℓ+k+1`, with cost uniform in fields/cardinality. -/
theorem exists_recipe (hℓ : 0 < ℓ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] (s : Spec ι), s.degree = ℓ →
      ∃ w, Recipe s (ℓ + k + 1) C w := by
  induction k with
  | zero =>
    refine ⟨4, by norm_num, ?_⟩
    intro ι _ s hs
    rw [← hs]
    exact base_recipe s
  | succ k ih =>
    obtain ⟨C, hC, f⟩ := ih
    obtain ⟨a, b, c, d⟩ := coefficients hℓ (show ℓ < ℓ + k + 1 by omega)
    refine ⟨C * max 3 (max |a| |b|), by positivity, ?_⟩
    intro ι _ s hs
    obtain ⟨w, h⟩ := f s hs
    rw [← hs] at c
    exact ⟨_, improve_recipe h hC c d⟩

theorem Recipe.short [Fintype ι] {s : Spec ι} {w C P} (h : Recipe s m C w)
    (hc : C ≤ P) (hp : (Fintype.card ι : ℝ) ≤ P) : Short P w where
  length := h.length.trans (by
    rw [sq]
    exact mul_le_mul hc hp (by positivity) ((Nat.cast_nonneg _).trans hp))
  coeff z hz := (h.coeff z hz).trans hc

theorem Recipe.residual_lead [CompleteSpace E] [Fintype ι] {s : Spec ι} {w C}
    (h : Recipe s m C w) (hx : ∀ i, CompleteFlow (X i)) (hz : CompleteFlow Z) (e : s.Applies X Z) :
    ∃ V, Lead m (residual X Z s.degree w) (fun _ => id) V := by
  obtain ⟨V, d⟩ := h.approx hx hz e
  have g := d.symm.right (path_run hx (rev w))
  simp only [(run_right hx w _).id] at g
  exact ⟨_, g⟩

end VorticityPreparation.Split

end

end OAI.MathematicalPhysics.NavierStokes
