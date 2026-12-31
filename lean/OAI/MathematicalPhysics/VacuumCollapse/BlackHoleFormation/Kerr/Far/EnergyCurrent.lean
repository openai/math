module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarShapeOps
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Weight
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisComm
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.TubeDivOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Current identities

We commute the equation, control log derivatives of the weights, and
compute the weighted divergence. These identities prepare for estimates
in `Pointwise`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped SmoothBranching.RealArith

/-!
## Commuting through the model

Commuting a word of rotating conormal derivatives through the equation
produces an extra *nonnegative* zeroth order term. This is one copy of
the radial derivative of the model radial matrix per radial letter.
Twisting is important: angular commutation is exact for the leading part.
Everything else belongs to an error span with two kinds of terms:

* lower order terms with a block radial coefficient,
* terms built from the perturbation, with derivative counts as indicated.

All statements here are exact on fields (not estimates).
-/

section
namespace Shape
open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (s : Shape E)

abbrev action := s.spin.hom s.spin

/-- Span of the two radial matrices. -/
def radial (d : Drum) (p q : ℝ) : Jet d.zone (End E) :=
  p • (d.jx • s.Pj d) + q • (d.jxi • s.Aj d)

/-- Extra damping per radial commutation. -/
def bonus (d : Drum) := s.radial d (1 / 2) 1

lemma mainJ_radial (d : Drum) :
    s.mainJ d (some .radial) = s.radial d (1 / 2) (-1) := by
  rw [mainJ, radial, neg_one_smul, smul_assoc, sub_eq_add_neg]

lemma mainJ_none (d : Drum) : s.mainJ d none = s.radial d 2 0 := by
  rw [mainJ, radial, zero_smul, add_zero, two_mul, add_smul, two_smul ℝ]

lemma Good.Y_radial {s : Shape E} (hs : s.Good) (a : Axis) (p q : ℝ) :
    s.action.Y a (s.radial d p q) =
      if a = .radial then s.radial d p (-q) else 0 := by
  simp only [radial, Rep.Y_add, Rep.Y_real_smul, Rep.Y_smul, d.Z_jx, d.Z_jxi,
    hs.Y_Pj, hs.Y_Aj, smul_zero, add_zero]
  split <;> simp only [neg_smul, smul_neg, zero_smul, smul_zero, add_zero]

/-- Real span for errors after commuting `n` letters. -/
inductive Error (K : Option Axis → Jet d.zone (End E)) (u : Jet d.zone E)
    (n : ℕ) : Jet d.zone E → Prop
  | zero : Error K u n 0
  | add {e f} : Error K u n e → Error K u n f → Error K u n (e + f)
  | smul {e} (c : ℝ) : Error K u n e → Error K u n (c • e)
  | lower (p q : ℝ) (b : Word) (hb : b.length < n) :
      Error K u n ((s.radial d p q).ap (s.spin.Ys b u))
  | coeff (j : Option Axis) (a b : Word) (ha : a.length ≤ n) (hb : b.length ≤ n)
      (hab : a.length + b.length ≤ n + 1) :
      Error K u n ((s.action.Ys a (K j)).ap (s.spin.Ys b u))

variable {s}
variable {K : Option Axis → Jet d.zone (End E)} {u : Jet d.zone E} {n : ℕ}

private lemma zero_ap (v : Jet d.zone E) :
    (0 : Jet d.zone (End E)).ap v = 0 := rfl

private lemma Error.sum {ι : Type} [Fintype ι] (f : ι → Jet d.zone E)
    (h : ∀ i, s.Error K u n (f i)) : s.Error K u n (∑ i, f i) :=
  Finset.sum_induction f _ (fun _ _ => Error.add) Error.zero fun i _ => h i

private lemma Error.derived (hs : s.Good) (a : Axis)
    {e} (he : s.Error K u n e) : s.Error K u (n + 1) (s.spin.Y a e) := by
  induction he with
  | zero => rw [Rep.Y_zero]; exact .zero
  | add _ _ h g => rw [Rep.Y_add]; exact h.add g
  | smul c _ h => rw [Rep.Y_real_smul]; exact h.smul c
  | lower p q b hb =>
    rw [Rep.Y_ap s.spin, hs.Y_radial]
    refine .add ?_ (.lower p q (a :: b) (Nat.succ_lt_succ hb))
    split
    · exact .lower _ _ _ (hb.trans (Nat.lt_succ_self _))
    · exact .zero
  | coeff j b w hb hw hbw =>
    rw [Rep.Y_ap s.spin]
    exact .add
      (.coeff j (a :: b) w (Nat.succ_le_succ hb) (Nat.le_succ_of_le hw)
        (by rw [List.length_cons]; omega))
      (.coeff j b (a :: w) (Nat.le_succ_of_le hb) (Nat.succ_le_succ hw)
        (by rw [List.length_cons]; omega))

/-! ### Acting once on an operator

Commutator coefficients include both derivatives of coefficients
and terms from brackets among differentiating axes.
-/

private def br : Option Axis → Axis → Option Axis → ℝ
  | some (.ang j), .ang i, some (.ang k) => -(eps i j k)
  | _, _, _ => 0

private lemma swap (hs : s.Good) (a : Axis) (j : Option Axis) :
    s.spin.Y a (s.spin.Y? j u) = s.spin.Y? j (s.spin.Y a u) +
      ∑ k, br j a k • s.spin.Y? k u := by
  match j with
  | none => simp [br]
  | some .time => simp [br, Rep.Y_comm_time]
  | some .radial => simp [br, Rep.Y_comm_radial]
  | some (.ang j) =>
    cases a with
    | time => simp [br, Rep.Y_comm_time]
    | radial => simp [br, Rep.Y_comm_radial]
    | ang i =>
      rw [← sub_eq_iff_eq_add', Fintype.sum_option, Axis.sum]
      simpa [br] using s.spin.Y_comm_ang u hs.valid i j

private def ad (s : Shape E) (a : Axis) (F : Option Axis → Jet d.zone (End E))
    (k : Option Axis) : Jet d.zone (End E) :=
  s.action.Y a (F k) + ∑ j, br j a k • F j

private def evalOp (s : Shape E) (F : Option Axis → Jet d.zone (End E))
    (u : Jet d.zone E) : Jet d.zone E :=
  ∑ j, (F j).ap (s.spin.Y? j u)

/-- Commutation in terms of `ad`. -/
private lemma comm (hs : s.Good) (a : Axis)
    (F : Option Axis → Jet d.zone (End E)) (u : Jet d.zone E) :
    s.spin.Y a (evalOp s F u) =
      evalOp s F (s.spin.Y a u) + evalOp s (ad s a F) u := by
  simp only [evalOp, Rep.Y_sum, Rep.Y_ap s.spin, swap hs]
  apply Jet.ext; intro _ z
  simp only [Jet.run_sum, Jet.run_add, Jet.run_ap, ad, add_apply, sum_apply,
    Jet.run_real_smul, smul_apply, map_add, map_sum, map_smul, Finset.sum_add_distrib]
  rw [Finset.sum_comm, add_left_comm]

private lemma Lj_eval :
    s.Lj K u = evalOp s (s.mainJ d) u + evalOp s K u := by
  rw [Lj, evalOp, evalOp, ← Finset.sum_add_distrib]
  rfl

private lemma ad_simple (F : Option Axis → Jet d.zone (End E))
    (a : Axis) (k : Option Axis) (hk : ∀ i, k ≠ some (.ang i)) :
    ad s a F k = s.action.Y a (F k) := by
  have h (j) : br j a k = 0 := by
    unfold br
    split
    · exact (hk _ rfl).elim
    · rfl
  simp [ad, h]

private lemma ad_ang (hs : s.Good) (a : Axis) (k : Fin 3) :
    ad s a (s.mainJ d) (some (.ang k)) = 0 := by
  rw [ad, Fintype.sum_option, Axis.sum]
  simp only [mainJ, action, hs.Y_Bj]
  simp only [br, zero_smul, add_zero, zero_add]
  cases a <;> simp only [zero_smul, Finset.sum_const_zero, zero_add, neg_smul,
    Finset.sum_neg_distrib, add_neg_cancel]

private lemma ad_main (hs : s.Good) (a : Axis) :
    evalOp s (ad s a (s.mainJ d)) u =
      if a = .radial then
        (s.bonus d).ap (s.spin.Y a u) + (s.radial d 2 0).ap u
      else 0 := by
  rw [evalOp, Fintype.sum_option, Axis.sum]
  simp only [ad_ang hs, zero_ap, Finset.sum_const_zero, add_zero]
  rw [ad_simple _ _ _ (by simp), ad_simple _ _ _ (by simp), ad_simple _ _ _ (by simp),
    mainJ_none, mainJ_radial, hs.Y_radial, hs.Y_radial, mainJ, hs.Y_Tj,
    zero_ap, zero_add, neg_zero, neg_neg]
  split
  · subst a
    exact add_comm _ _
  · rw [zero_ap, zero_ap, add_zero]

private lemma ad_error (a : Axis) (w : Word) :
    s.Error K u (w.length + 1) (evalOp s (ad s a K) (s.spin.Ys w u)) := by
  apply Error.sum
  intro k
  obtain ⟨b, hb, hy⟩ : ∃ b : Word, b.length ≤ w.length + 1 ∧
      s.spin.Y? k (s.spin.Ys w u) = s.spin.Ys b u := by
    cases k with
    | none => exact ⟨w, Nat.le_succ _, rfl⟩
    | some i => exact ⟨i :: w, Nat.le_refl _, rfl⟩
  rw [hy]
  have e (v : Jet d.zone E) :
      (ad s a K k).ap v = (s.action.Y a (K k)).ap v +
        ∑ j, br j a k • (K j).ap v := by
    apply Jet.ext; intro _ z
    simp only [ad, Jet.run_add, Jet.run_sum, Jet.run_ap, Jet.run_real_smul,
      add_apply, sum_apply, smul_apply]
  rw [e]
  refine .add (.coeff k [a] b (Nat.zero_lt_succ _) hb ?_) (.sum _ fun j => ?_)
  · rw [List.length_singleton]; omega
  · exact .smul _ (.coeff j [] b (Nat.zero_le _) hb (by rw [List.length_nil]; omega))

/-! ### Iteration -/

private lemma bonus_error (hs : s.Good) (a : Axis) (w : Word) :
    s.Error K u (w.length + 1)
      ((s.action.Y a (s.bonus d)).ap (s.spin.Ys w u)) := by
  rw [bonus, hs.Y_radial]
  split
  · exact .lower _ _ _ (Nat.lt_succ_self _)
  · exact .zero

/-- The full commutation. -/
lemma Good.Ys_Lj (hs : s.Good) (K : Option Axis → Jet d.zone (End E))
    (u : Jet d.zone E) (w : Word) :
    ∃ e, s.Error K u w.length e ∧
      s.spin.Ys w (s.Lj K u) =
        s.Lj K (s.spin.Ys w u) +
        (w.count .radial : ℝ) • (s.bonus d).ap (s.spin.Ys w u) + e := by
  induction w with
  | nil =>
    exact ⟨0, .zero, by simp⟩
  | cons a w ih =>
    obtain ⟨e, he, ih⟩ := ih
    rw [List.length_cons, s.spin.Ys_cons, ih,
      Rep.Y_add, Rep.Y_add, Rep.Y_real_smul, Rep.Y_ap s.spin,
      Lj_eval, Rep.Y_add, comm hs, comm hs, ad_main hs, Rep.Ys_cons,
      Lj_eval, smul_add, List.count_cons]
    -- Errors from commuting the perturbation, differentiating the bonus coefficient,
    -- and differentiating the old errors, respectively.
    have h :=
      ((ad_error (s := s) (K := K) (u := u) a w).add
        ((bonus_error hs a w).smul (w.count .radial))).add (he.derived hs a)
    simp only [beq_iff_eq]
    split
    · refine ⟨_, Error.add (.lower 2 0 w (Nat.lt_succ_self _)) h, ?_⟩
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
    · refine ⟨_, h, ?_⟩
      rw [Nat.add_zero, add_zero]
      abel

end Shape
end

/-!
## Log derivatives of weights

Our energy densities use a weight on squares. We need its radial log
derivative positive (for the block with singular coefficient) and not too
large (so the damping in the other block suffices). Similarly, we need
the time log derivative `O(x)` unless that second block is absent.
-/

section
namespace Energy
open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def speed (W : Jet d.zone ℝ) (a : Axis) [UIdx] (z : d.zone.Loc) : ℝ :=
  W.Z a z / W z

structure Admissible (s : Shape E) (w : V 4 → ℝ) (W : Jet d.zone ℝ) : Prop where
  run [UIdx] (z : d.zone.Loc) : W z = w z
  pos [UIdx] (z : d.zone.Loc) : 0 < W z
  radial [UIdx] (z : d.zone.Loc) : 1/8 ≤ speed W .radial z ∧ speed W .radial z ≤ 4
  time [UIdx] (z : d.zone.Loc) : 0 ≤ speed W .time z ∧ speed W .time z ≤ 2
  slow [UIdx] (z : d.zone.Loc) : speed W .time z ≤ x z / 2 ∨ s.P (ang z) = 0
  sphere [UIdx] (z : d.zone.Loc) (i : Fin 3) : speed W (.ang i) z = 0

variable {f g : Jet d.zone ℝ}

private lemma speed_mul (a : Axis) [UIdx] {z : d.zone.Loc}
    (hf : 0 < f z) (hg : 0 < g z) :
    speed (f * g) a z = speed f a z + speed g a z := by
  simp only [speed, Jet.Z, Jet.D_mul, Jet.run_add, Jet.run_mul]
  rw [div_add_div _ _ hf.ne' hg.ne']

private def power (f : Jet d.zone ℝ) (p : ℝ) (hf : ∀ [UIdx] (z : d.zone.Loc), 0 < f z) :
    Jet d.zone ℝ :=
  f.post (· ^ p) fun z => contDiffAt_id.rpow contDiffAt_const (hf z).ne'

private lemma speed_power (p : ℝ) (hf : ∀ [UIdx] (z : d.zone.Loc), 0 < f z)
    (a : Axis) [UIdx] (z : d.zone.Loc) :
    speed (power f p hf) a z = p * speed f a z := by
  rw [speed, power, Jet.Z, Jet.D_post, Jet.run_ap, Jet.run_post, Jet.run_post]
  have hz := hf z
  rw [fderiv_eq_smul_deriv, (Real.hasDerivAt_rpow_const (.inl hz.ne')).deriv, smul_eq_mul,
    Real.rpow_sub_one hz.ne', speed, Jet.Z]
  field_simp

/-- Common calculation for weights of the form `x^p * B^b`. -/
private structure Base (s : Shape E) (B : Jet d.zone ℝ) : Prop where
  large [UIdx] (z : d.zone.Loc) : 1 ≤ B z
  radial [UIdx] (z : d.zone.Loc) : 0 ≤ B.Z .radial z ∧ B.Z .radial z ≤ B z
  time [UIdx] (z : d.zone.Loc) : 0 ≤ B.Z .time z ∧ B.Z .time z ≤ 1
  slow [UIdx] (z : d.zone.Loc) : B.Z .time z ≤ x z / 8 ∨ s.P (ang z) = 0
  sphere (i : Fin 3) : B.Z (.ang i) = 0

private lemma Base.admits {s : Shape E} {B : Jet d.zone ℝ} (hB : Base s B)
    (l : Level) (p : ℝ) (hp : 1/8 ≤ p) (hpl : p + l.expo ≤ 4)
    {w : V 4 → ℝ} (hw : ∀ [UIdx] (z : d.zone.Loc), x z ^ p * B z ^ l.expo = w z) :
    ∃ W : Jet d.zone ℝ, Admissible s w W := by
  have hx [UIdx] (z : d.zone.Loc) : 0 < d.jx z := d.good.x_pos z.property
  have hb [UIdx] (z : d.zone.Loc) : 0 < B z := one_pos.trans_le (hB.large z)
  have hx' [UIdx] (z : d.zone.Loc) : 0 < power d.jx p hx z := Real.rpow_pos_of_pos (hx z) _
  have hb' [UIdx] (z : d.zone.Loc) : 0 < power B l.expo hb z := Real.rpow_pos_of_pos (hb z) _
  let W := power d.jx p hx * power B l.expo hb
  have h [UIdx] (a : Axis) (z : d.zone.Loc) : speed W a z =
      (if a = .radial then p else 0) + l.expo * (B.Z a z / B z) := by
    unfold W
    rw [speed_mul a (hx' z) (hb' z), speed_power, speed_power, speed, speed, d.Z_jx]
    split
    · rw [div_self (hx z).ne', mul_one]
    · rw [Jet.run_zero, zero_div, mul_zero]
  have ht [UIdx] (z : d.zone.Loc) :
      0 ≤ speed W .time z ∧ speed W .time z ≤ l.expo * B.Z .time z := by
    rw [h, ite_eq_right (by decide), zero_add]
    have h0 := (hB.time z).1
    exact ⟨mul_nonneg l.expo_nonneg (div_nonneg h0 (hb z).le),
      mul_le_mul_of_nonneg_left (div_le_self h0 (hB.large z)) l.expo_nonneg⟩
  refine ⟨W, hw, fun z => mul_pos (hx' z) (hb' z), ?_, ?_, ?_, ?_⟩
  · intro _ z
    rw [h, ite_eq_left rfl]
    obtain ⟨h0, h1⟩ := hB.radial z
    refine ⟨le_add_of_le_of_nonneg hp (mul_nonneg l.expo_nonneg (div_nonneg h0 (hb z).le)), ?_⟩
    exact le_trans (add_le_add le_rfl
      (mul_le_of_le_one_right l.expo_nonneg ((div_le_one (hb z)).mpr h1))) hpl
  · intro _ z
    refine ⟨(ht z).1, (ht z).2.trans ?_⟩
    exact (mul_le_of_le_one_right l.expo_nonneg (hB.time z).2).trans (by rarith [l.expo_le])
  · intro _ z
    refine (hB.slow z).imp_left fun hz => (ht z).2.trans ?_
    rarith [l.expo_le * (hB.time z).1, hz, (hB.time z).1]
  · intro _ z i
    rw [h, ite_eq_right (by simp), hB.sphere, Jet.run_zero, zero_div, mul_zero, add_zero]

private def tau (d : Drum) : Jet d.zone ℝ := 1 + d.jt

private lemma tau_large [UIdx] (z : d.zone.Loc) : 1 ≤ tau d z :=
  le_add_of_nonneg_right z.property.1.1

private lemma D_one (v : Jet d.zone (V 4)) : Jet.D v (1 : Jet d.zone ℝ) = 0 :=
  Jet.D_const v 1

private lemma Z_tau (a : Axis) : (tau d).Z a = if a = .time then 1 else 0 := by
  rw [tau, Jet.Z, Jet.D_add, D_one, zero_add]
  exact d.Z_jt a

private def mix (d : Drum) : Jet d.zone ℝ :=
  1 + ((1/8 : ℝ) • tau d) * d.jx

private lemma Z_mix (a : Axis) : (mix d).Z a =
    ((1/8 : ℝ) • (tau d).Z a) * d.jx + ((1/8 : ℝ) • tau d) * d.jx.Z a := by
  rw [mix, Jet.Z, Jet.D_add, D_one, zero_add, Jet.D_mul, Jet.D_real_smul]

variable (s : Shape E) (d)

private lemma mix_base : Base s (mix d) := by
  have hx [UIdx] (z : d.zone.Loc) : 0 < d.jx z := d.good.x_pos z.property
  have h0 [UIdx] (z : d.zone.Loc) : 0 ≤ 1/8 * tau d z * d.jx z :=
    mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans (tau_large z))) (hx z).le
  have ht [UIdx] (z : d.zone.Loc) : (mix d).Z .time z = x z / 8 := by
    simp [Z_mix, Z_tau, d.Z_jx, div_eq_inv_mul]
  refine ⟨fun z => le_add_of_nonneg_right (h0 z), ?_, ?_, fun z => .inl (ht z).le, ?_⟩
  · intro _ z
    rw [Z_mix, Z_tau, d.Z_jx, ite_eq_right (by decide), ite_eq_left rfl, smul_zero, zero_mul, zero_add]
    exact ⟨h0 z, le_add_of_nonneg_left one_pos.le⟩
  · intro _ z
    rw [ht]
    exact ⟨div_nonneg (hx z).le (by positivity), by rarith [d.good.x_lt z.property]⟩
  · intro i
    simp [Z_mix, Z_tau, d.Z_jx]

private lemma tau_base (hP : s.P = 0) : Base s (tau d) where
  large := tau_large
  radial z := by
    rw [Z_tau, ite_eq_right (by decide), Jet.run_zero]
    exact ⟨le_rfl, zero_le_one.trans (tau_large z)⟩
  time _ := by rw [Z_tau, ite_eq_left rfl, Jet.run_one]; exact ⟨zero_le_one, le_rfl⟩
  slow _ := .inr (by rw [hP]; rfl)
  sphere _ := by simp [Z_tau]

lemma admissible_far (l : Level) :
    ∃ W : Jet d.zone ℝ, Admissible s (farWeight l) W :=
  (mix_base d s).admits l (15/4 - l.expo)
    (by rarith [l.expo_le]) (by rarith) (fun _ => rfl)

lemma admissible_transport (l : Level) :
    ∃ W : Jet d.zone ℝ, Admissible s (transportWeight l) W := by
  refine (mix_base d s).admits l (15/4 - l.expo - 2)
    (by rarith [l.expo_le]) (by rarith) ?_
  intro _ z
  rw [Real.rpow_sub (d.good.x_pos z.property), Real.rpow_two, div_mul_eq_mul_div]
  rfl

lemma admissible_deep (l : Level) (hP : s.P = 0) :
    ∃ W : Jet d.zone ℝ, Admissible s (deepWeight l) W :=
  (tau_base d s hP).admits l (1/8) le_rfl (by rarith [l.expo_le]) (fun _ => mul_comm _ _)

end Energy
end

/-!
## The weighted current

For a symmetric system, the negative divergence of the weighted
energy current equals the damping form multiplied by the weight, plus
terms from the equation residual and the cutoff. The damping includes:
* twice the zeroth order coefficient, tested on the field;
* minus a weighted-divergence contribution from each principal coefficient,
  involving its action derivative and the log derivative of the weight.

For the model this gives good damping. In the P block the zeroth order
coefficient supplies the positivity; in the Q block it's the log
derivative that does it.
-/

namespace Energy
open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (s : Shape E) (K : Option Axis → Jet d.zone (End E))

def symb (j : Option Axis) := s.mainJ d j + K j

def piece (W χ : Jet d.zone ℝ) (v : Jet d.zone E)
    (L : Jet d.zone (End E)) (a : Axis) : Jet d.zone (V 4) :=
  (χ * W * Jet.bilin s.g v (L.ap v)) • d.vec a

def current (W χ : Jet d.zone ℝ) (v : Jet d.zone E) : Jet d.zone (V 4) :=
  ∑ a : Axis, piece s W χ v (symb s K a) a

variable (W χ : Jet d.zone ℝ) (v : Jet d.zone E)

/-- Contribution of a principal coefficient. -/
def contribution (W : Jet d.zone ℝ) (u : E) [UIdx] (z : d.zone.Loc)
    (a : Axis) (L : Jet d.zone (End E)) : ℝ :=
  s.g u (s.action.Y a L z u) +
    (speed W a z + (d.vec a).div z) * s.g u (L z u)

/-- Damping form. -/
def damping (F : Option Axis → Jet d.zone (End E)) (W : Jet d.zone ℝ)
    (u : E) [UIdx] (z : d.zone.Loc) : ℝ :=
  2 * s.g u (F none z u) - ∑ a : Axis, contribution s W u z a (F a)

variable {s}

private lemma Z_g (hs : s.Good) (v' : Jet d.zone E) (a : Axis) [UIdx] (z : d.zone.Loc) :
    (Jet.bilin s.g v v').Z a z =
      s.g (s.spin.Y a v z) (v' z) + s.g (v z) (s.spin.Y a v' z) := by
  simp only [Jet.Z, Jet.D_bilin, Jet.run_add, Jet.run_bilin, Rep.run_Y, map_sub, sub_apply]
  rw [hs.skew_op, sub_neg_eq_add, add_assoc, add_sub_cancel]

private lemma div_sum (J : Axis → Jet d.zone (V 4)) :
    (∑ a, J a).div = ∑ a, (J a).div := by
  apply Jet.ext; intro _ z
  simp only [Jet.run_div, Jet.P, Jet.D_sum, Jet.run_sum, Finset.sum_apply]
  rw [Finset.sum_comm]

variable [UIdx] (z : d.zone.Loc)

private lemma Z_form (hs : s.Good) (a : Axis) (L : Jet d.zone (End E))
    (hL : s.Sym (L z)) :
    (Jet.bilin s.g v (L.ap v)).Z a z =
      s.g (v z) (s.action.Y a L z (v z)) +
        2 * s.g (v z) (L z (s.spin.Y a v z)) := by
  rw [Z_g v hs]
  simp only [Rep.Y_ap s.spin, Jet.run_add, Jet.run_ap, map_add]
  rw [hs.symm, hL, add_left_comm, two_mul]

private lemma piece_div (hs : s.Good) (hW : 0 < W z) (a : Axis)
    (L : Jet d.zone (End E)) (hL : χ z ≠ 0 → s.Sym (L z)) :
    (piece s W χ v L a).div z =
      W z * (χ z * (2 * s.g (v z) (L z (s.spin.Y a v z)) +
        contribution s W (v z) z a L) +
        χ.Z a z * s.g (v z) (L z (v z))) := by
  rw [piece, Jet.div_smul, Jet.D_mul, Jet.D_mul]
  simp only [Jet.run_add, Jet.run_mul, Jet.run_bilin, Jet.run_ap]
  rw [← Jet.Z, ← Jet.Z, ← Jet.Z]
  by_cases h : χ z = 0
  · simp only [h, zero_mul, add_zero, zero_add]
    rarith
  · have hw : W.Z a z = speed W a z * W z := (div_mul_cancel₀ _ hW.ne').symm
    rw [Z_form v z hs a L (hL h), hw, contribution]
    rarith

private lemma damping_symb (u : E) :
    damping s (symb s K) W u z =
      damping s (s.mainJ d) W u z + damping s K W u z := by
  have h (a : Axis) : contribution s W u z a (symb s K a) =
      contribution s W u z a (s.mainJ d a) + contribution s W u z a (K a) := by
    simp only [symb, contribution, Rep.Y_add, Jet.run_add, add_apply, map_add, mul_add]
    exact add_add_add_comm ..
  simp only [damping, h, Finset.sum_add_distrib]
  rw [symb, Jet.run_add, add_apply, map_add, mul_add, add_sub_add_comm]

private lemma residual :
    s.g (v z) (s.Lj K v z) = s.g (v z) (symb s K none z (v z)) +
      ∑ a : Axis, s.g (v z) (symb s K a z (s.spin.Y a v z)) := by
  rw [Shape.Lj, Jet.run_sum, map_sum, Fintype.sum_option]
  rfl

/-- Divergence identity, assuming a radial cutoff. Symmetry need only
hold where the cutoff is nonzero. -/
lemma neg_div (hs : s.Good) (hW : 0 < W z)
    (hK : χ z ≠ 0 → ∀ a : Axis, s.Sym (K a z))
    (hχ : ∀ a, a ≠ .radial → χ.Z a z = 0) :
    -(current s K W χ v).div z =
      W z * (χ z * (damping s (s.mainJ d) W (v z) z + damping s K W (v z) z -
        2 * s.g (v z) (s.Lj K v z)) -
        χ.Z .radial z * s.g (v z) (symb s K (some .radial) z (v z))) := by
  have ha (a : Axis) (hz : χ z ≠ 0) : s.Sym (symb s K a z) := by
    rw [symb, Jet.run_add, Shape.run_mainJ]
    exact ((hs.loc z).sym_main _ _).add (hK hz a)
  rw [← damping_symb, damping, residual, current, div_sum, Jet.run_sum]
  simp only [piece_div W χ v z hs hW _ _ (ha _),
    ← Finset.mul_sum, Finset.sum_add_distrib]
  have e (f : Axis → ℝ) :
      ∑ a, χ.Z a z * f a = χ.Z .radial z * f .radial :=
    Finset.sum_eq_single_of_mem Axis.radial (Finset.mem_univ _) fun a _ ha => by
      rw [hχ a ha, zero_mul]
  rw [e]
  rarith

/-- Pairing with a radial coefficient. -/
lemma form_radial (s : Shape E) (z : d.zone.Loc) (u v : E) (p q : ℝ) :
    s.g u (s.radial d p q z v) =
      p * (x z * s.g u (s.P (ang z) v)) +
        q * ((x z)⁻¹ * s.g u (s.A (ang z) v)) := by
  simp only [Shape.radial, Jet.run_add, Jet.run_real_smul, Jet.run_smul, add_apply, smul_apply,
    map_add, map_smul]
  rfl

/-- Effective radial exponent. -/
def beta (W : Jet d.zone ℝ) (z : d.zone.Loc) :=
  speed W .radial z - 2 * x z / (2 - x z)

lemma damping_model (hs : s.Good) {w : V 4 → ℝ} (hW : Admissible s w W) (u : E) :
    damping s (s.mainJ d) W u z =
      (3 - beta W z / 2) * x z * s.g u (s.P (ang z) u) +
        beta W z * (x z)⁻¹ * s.g u (s.A (ang z) u) -
        speed W .time z * s.g u (s.T (ang z) u) := by
  have heps (i j : Fin 3) : eps i j i = 0 := by
    simpa [eps] using dot_self_cross (Pi.single i 1 : V 3) (Pi.single j 1)
  have hang (i : Fin 3) :
      contribution s W u z (.ang i) (s.mainJ d (some (.ang i))) = 0 := by
    rw [contribution, Shape.mainJ, hs.Y_Bj]
    simp [heps, hW.sphere, d.div_vec]
  rw [damping, Axis.sum]
  simp only [hang, Finset.sum_const_zero, add_zero]
  rw [Shape.mainJ_none, Shape.mainJ_radial]
  simp only [Shape.mainJ, contribution, hs.Y_Tj, hs.Y_radial, d.div_vec,
    ite_eq_right (show Axis.time ≠ .radial by decide), ↓reduceIte, beta,
    Jet.run_zero, zero_apply, map_zero, Shape.run_Tj, form_radial]
  rarith

/-! ### Fluxes -/

variable (s)

/-- The time quadratic form. -/
def endForm (s : Shape E) (K : Option Axis → Jet d.zone (End E))
    (u : E) (z : d.zone.Loc) :=
  s.g u (symb s K (some .time) z u)

/-- The wall quadratic form without the x factor. -/
def wallForm (s : Shape E) (K : Option Axis → Jet d.zone (End E))
    (u : E) (z : d.zone.Loc) :=
  endForm s K u z - s.g u (symb s K (some .radial) z u)

private lemma run_current :
    current s K W χ v z =
      ∑ a : Axis, (χ z * W z * s.g (v z) (symb s K a z (v z))) • a.vec z := by
  rw [current, Jet.run_sum]
  rfl

lemma time_flux :
    current s K W χ v z 0 = χ z * W z * endForm s K (v z) z := by
  rw [run_current, Axis.sum]
  simp [Axis.vec, endForm]

lemma current_zero (hz : χ z = 0) : current s K W χ v z = 0 := by
  simp [run_current, hz]

lemma outer_flux :
    tx (x z) (ang z) ⬝ᵥ current s K W χ v z =
      χ z * W z * x z * wallForm s K (v z) z := by
  have hz := d.good.x_lt z.property
  have h (a : Axis) :
      tx (x z) (ang z) ⬝ᵥ a.vec z = x z * a.vec z 0 - Z a x z := by
    rw [dotProduct, Fin.sum_univ_succ, tx_zero, Z, fderiv_x hz, sub_neg_eq_add]
    simp only [tx_succ]
    rfl
  rw [run_current, dotProduct_sum, Axis.sum]
  simp only [dotProduct_smul, smul_eq_mul, h, Z_time_x hz, Z_radial_x hz, Z_ang_x _ hz]
  simp only [Axis.vec, tx_zero, mul_one, mul_zero, sub_zero, Finset.sum_const_zero,
    add_zero, wallForm, endForm]
  rarith

end Energy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far
