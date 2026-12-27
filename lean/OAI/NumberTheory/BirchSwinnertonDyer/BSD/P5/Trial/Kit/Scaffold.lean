module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Mend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Encore

/-!
# Backward mending scaffold

Fix stock parameter δ (to be chosen sufficiently small).
Use `J = floor(δ log r / log 8)` trial stages at dyadically
increasing tolerances, mending backward from an ordinary exact
reproducer. The recurrence in weights costs at most an additional
factor `8^J ≤ r^δ` on log weights.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
open _root_.CategoryTheory CategoryTheory Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable {C : Type*} [Category* C] [Preadditive C] [Price C]

namespace Kit

/-- Fully expanded stock and stage clock. -/
structure Ladder (K : Kit C) (N : ℝ → K.Test) (β : ℝ) where
  δ : ℝ
  pos : 0 < δ
  small : 3 * δ ≤ 1/2
  k : K.Stock N β δ

namespace Ladder

def back {α : Type*} (j : ℕ) (endval : α) (step : ℕ → α → α) (i : ℕ) : α :=
  if _ : i < j then step i (back j endval step (i+1)) else endval
termination_by j-i

lemma recurse (j : ℕ) (motive : ℕ → Prop)
    (step : ∀ i < j, motive (i+1) → motive i) (done : ∀ i, ¬i < j → motive i) (i) :
    motive i :=
  if h : i < j then step i h (recurse j motive step done (i+1)) else done i h
termination_by j-i

def ratio (i : ℕ) : ℝ := 100 * 2^i

lemma exp_two (i : ℕ) : 1 + (i : ℝ) ≤ 2^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,Nat.cast_succ]; linarith

lemma ratio_ge (i) : 100 * (1 + (i : ℕ) : ℝ) ≤ ratio i :=
  mul_le_mul_of_nonneg_left (exp_two _) (by norm_num)

lemma ratio_two (i) : 2 ≤ ratio i := by linarith [ratio_ge i]

def stage (d : Dial) (i) :=
  d.larger (ratio i * d.v) (le_mul_of_one_le_left d.pos.le (by linarith [ratio_two i]))

lemma lag (d : Dial) (i) : 2*d.v ≤ (stage d i).v :=
  mul_le_mul_of_nonneg_right (ratio_two _) d.pos.le

variable {K : Kit C} {N : ℝ → K.Test} {β : ℝ} (L : K.Ladder N β) (d : Dial)

def depth := ⌊log d.r * L.δ / log 8⌋₊
lemma span : (8:ℝ)^L.depth d ≤ d.r ^ L.δ := by
  have lp : 0 < log 8 := log_pos (by norm_num)
  have nn := div_nonneg (mul_nonneg (log_nonneg d.one) L.pos.le) lp.le
  rw [rpow_def_of_pos d.rp, ← log_le_iff_le_exp (by positivity), log_pow]
  exact (le_div_iff₀ lp).mp (Nat.floor_le nn)

lemma bonus : d.r ^ L.δ ≤ d.v :=
  (rpow_le_self_of_one_le d.one (by linarith [L.small])).trans d.rv

lemma time (i) (h : i ≤ L.depth d) : ratio i ≤ 100 * d.r ^ L.δ := by
  unfold ratio; gcongr
  refine le_trans ?_ (L.span d)
  exact (pow_le_pow_right₀ (by norm_num) h).trans (by gcongr; norm_num)

lemma length : (L.depth d : ℝ) ≤ d.v := by
  have := L.time d _ le_rfl
  linarith [ratio_ge (L.depth d),L.bonus d]

def minDial (i : ℕ) := exp (((i+1 : ℕ) : ℝ) * log 8 / L.δ)

lemma in_range (i) (ge : L.minDial i ≤ d.r) : i < L.depth d :=
  Nat.le_floor (((le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 8))).mpr
    ((div_le_iff₀ L.pos).mp ((le_log_iff_exp_le d.rp).mpr ge))))

abbrev a (i) := L.k.a (stage d i)

def b := back (L.depth d) 1 (fun i n => L.a d i * n^2)

lemma b_step {i} (h : i < L.depth d) : L.b d i = L.a d i * L.b d (i+1)^2 := by
  unfold b; rw [back, _root_.dite_eq_left h]
lemma b_end {i} (h : ¬i < L.depth d) : L.b d i = 1 := by
  unfold b; rw [back,_root_.dite_eq_right h]

lemma ap (i) : 0 < L.a d i := L.k.pos _
lemma bp : ∀ i, 0 < L.b d i := by
  refine recurse (L.depth d) _ (fun i le ih => ?_) (fun i le => ?_)
  · rw [L.b_step d le]; exact mul_pos (L.ap d i) (pow_pos ih _)
  · rw [L.b_end d le]; norm_num

def c := L.k.c * 100
lemma big : 1 ≤ L.c := by unfold c; linarith [L.k.big]
lemma nn : 0 ≤ L.c := zero_le_one.trans L.big

def slice := L.c * d.v * d.r ^ (L.δ + L.δ)
lemma spos : 0 ≤ L.slice d :=
  mul_nonneg (mul_nonneg L.nn d.pos.le) (rpow_nonneg d.rp.le _)

lemma cost {i} (h : i < L.depth d) : log (L.a d i) ≤ L.slice d := calc
  _ ≤ L.k.c * (ratio i * d.v) * d.r ^ L.δ := L.k.fee _
  _ ≤ L.k.c * ((100*d.r ^ L.δ) * d.v) * d.r ^ L.δ := by
    have := d.pos
    have := d.rp
    have : 0 ≤ L.k.c := zero_le_one.trans L.k.big
    gcongr
    exact L.time d i h.le
  _ = _ := by rw [slice,c,rpow_add d.rp]; ring

def stretch (i) := (8 : ℝ) ^ (L.depth d - i : ℕ)

lemma slow (i) : 1 ≤ L.stretch d i := one_le_pow₀ (by norm_num)
lemma upper (i) : L.stretch d i ≤ d.r ^ L.δ :=
  (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)).trans (L.span d)
lemma step {i} (h : i < L.depth d) : L.stretch d i = 8 * L.stretch d (i+1) := by
  rw [stretch,stretch,show L.depth d - i = 1 + (L.depth d - (i+1)) by omega,pow_add,pow_one]

lemma bill : ∀ i, log (L.b d i) ≤ L.stretch d i * L.slice d := by
  refine recurse (L.depth d) _ (fun i h ih => ?_) (fun i h => ?_)
  · have := L.ap d i
    have := L.bp d (i+1)
    rw [L.b_step d h,Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow,
      L.step d h]
    push_cast
    nlinarith [L.cost d h,L.spos d,L.slow d (i+1)]
  · rw [L.b_end d h,Nat.cast_one,log_one]
    exact mul_nonneg (zero_le_one.trans (L.slow d i)) (L.spos d)

lemma total (i) : L.stretch d i * L.slice d ≤ L.c * d.v * d.r ^ (3*L.δ) :=
  (mul_le_mul_of_nonneg_right (L.upper d i) (L.spos d)).trans (le_of_eq (by
    rw [show 3*L.δ = L.δ + (L.δ + L.δ) by ring,rpow_add d.rp,slice]; ring))

lemma weight (i) : log (L.b d i) ≤ L.c * d.v * d.r ^ (3*L.δ) :=
  (L.bill d i).trans (L.total d i)

abbrev rate := L.c * 2
lemma high : 1 ≤ L.rate := by unfold rate; linarith [L.big]

lemma charge (i) : L.stretch d i * L.slice d ≤ L.rate * d.reward := by
  refine (L.total d i).trans ?_
  rw [rate,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (d.weight L.small) L.nn

lemma la {i} (h : i < L.depth d) : log (L.a d i) ≤ L.rate * d.reward :=
  (L.cost d h).trans ((le_mul_of_one_le_left (L.spos d) (L.slow d i)).trans (L.charge d i))

lemma lb (i) : log (L.b d i) ≤ L.rate * d.reward :=
  (L.bill d i).trans (L.charge d i)

variable (x : K.Match β)

def A (i) := (L.k.run x _ (lag x.d i)).choose

lemma test (i) :
    x.s.TestRun β (N x.d.v) (exp (-(2*(ratio i * x.d.v)))) (L.a x.d i) (L.A x i) :=
  (L.k.run x _ (lag x.d i)).choose_spec.1
lemma pay (i t) : Quote (L.A x i)
    ((ratio i * x.d.v)/(1+log x.d.r) * L.k.R.fee (ratio i * x.d.v) t) t :=
  (L.k.run x _ (lag x.d i)).choose_spec.2 t

def F := back (L.depth x.d) (L.k.terminal x)
  (fun i => mend (L.a x.d i) (L.A x i) (L.b x.d (i+1)))

lemma F_step {i} (h : i < L.depth x.d) :
    L.F x i = mend (L.a x.d i) (L.A x i) (L.b x.d (i+1)) (L.F x (i+1)) := by
  unfold F; rw [back,_root_.dite_eq_left h]
lemma F_end {i} (h : ¬i < L.depth x.d) : L.F x i = L.k.terminal x := by
  unfold F; rw [back,_root_.dite_eq_right h]

lemma repro (law : K.Laws) : ∀ i, x.s.Repro β (L.b x.d i) (L.F x i) := by
  refine recurse (L.depth x.d) _ (fun i h ih => ?_) (fun i h => ?_)
  · rw [L.b_step _ h,L.F_step _ h]; exact (L.test x i).exacting law ih
  · rw [L.b_end _ h,L.F_end _ h]; exact L.k.done x

end Ladder
end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
