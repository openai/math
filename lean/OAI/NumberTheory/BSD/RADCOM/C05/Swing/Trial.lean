module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Back
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Game
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Params
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.PathAPI

/-!
# One pulse experiment

Fix a named charge, D and strike range. For any small step size, we can run the
greedy strategy from any sufficiently late stage of the path. We furnish it with
all the synchronized measurements on the resulting stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open Energy Filter
variable {B : Blocks} {v : Dims B} {O : Orchard v}

namespace Charge

variable (Q : Charge O)

/-- The payoff at strike t (already subtracting strike times rank). -/
def net (t : ℝ) (r : O.Term → ℝ) (U : O.Term) : ℝ :=
  (∑ a, Q.c a * r (U ⊓ Q.cut a)) + (Q.b - t) * r U

/-- Size budget at strike. -/
def budget (t : ℝ) : ℝ := Q.size + |Q.b - t|

lemma size_nn : 0 ≤ Q.size := Finset.sum_nonneg fun _ _ => Q.nonneg _

lemma budget_nn (t) : 0 ≤ Q.budget t := add_nonneg Q.size_nn (abs_nonneg _)

variable {r r' : O.Term → ℝ} {U V : O.Term}

lemma sum_le {f : Q.ι → ℝ} {x : ℝ} (hf : ∀ a, f a ≤ x) :
    (∑ a, Q.c a * f a) ≤ Q.size * x := by
  rw [Weights.size, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a) (Q.nonneg a)

lemma net_sub (t : ℝ) : Q.net t r U - Q.net t r' V =
    (∑ a, Q.c a * (r (U ⊓ Q.cut a) - r' (V ⊓ Q.cut a))) +
      (Q.b - t) * (r U - r' V) := by
  simp only [net, mul_sub, Finset.sum_sub_distrib]
  ring

lemma net_sub_le (t : ℝ) {x : ℝ} (h : |r U - r' V| ≤ x)
    (h' : ∀ a, r (U ⊓ Q.cut a) - r' (V ⊓ Q.cut a) ≤ x) :
    Q.net t r U - Q.net t r' V ≤ Q.budget t * x := by
  rw [Q.net_sub, budget, add_mul]
  refine add_le_add (Q.sum_le h') ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma net_le (t : ℝ) (hm : Monotone r) (U) :
    Q.net t r U ≤ (Q.size + (Q.b - t)) * r U := by
  rw [net, add_mul]
  exact add_le_add (Q.sum_le fun _ => hm inf_le_left) le_rfl

lemma net_vs_top (t : ℝ) (hm : Monotone r) (U) :
    Q.net t r U - Q.net t r ⊤ ≤ (Q.b-t)*(r U - r ⊤) := by
  rw [net_sub]
  exact add_le_of_nonpos_left (Finset.sum_nonpos fun a _ =>
    mul_nonpos_of_nonneg_of_nonpos (Q.nonneg a)
      (sub_nonpos.mpr (hm (inf_le_inf le_top le_rfl))))

lemma net_bot (t : ℝ) (h : r ⊥ = 0) : Q.net t r ⊥ = 0 := by simp [net, h]

lemma net_congr (t : ℝ) (h : r U = r' V)
    (h' : ∀ a, r (U ⊓ Q.cut a) = r' (V ⊓ Q.cut a)) :
    Q.net t r U = Q.net t r' V := by simp only [net, h, h']

lemma net_stable (t : ℝ) (hs : O.Setup) {m w} (hr : O.Ranks m w)
    {i j} (hq : Q.Fresh i) (hij : i ≤ j) (hu : O.Fresh i U) :
    Q.net t (m j) U = Q.net t (m i) U :=
  Q.net_congr t (hr.r_stable hij hu)
    (fun a => hr.r_stable hij (hs.fresh_inf hu (hq a)))

lemma net_super (t : ℝ) {m w} (hr : O.Ranks m w) (i U V) :
    Q.net t (m i) U + Q.net t (m i) V ≤
      Q.net t (m i) (U ⊓ V) + Q.net t (m i) (U ⊔ V) := by
  unfold net
  rw [add_add_add_comm, ← mul_add, ← Finset.sum_add_distrib]
  conv_rhs => rw [add_add_add_comm, ← mul_add, ← Finset.sum_add_distrib]
  rw [hr.r_val]
  apply add_le_add _ le_rfl
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_add, ← mul_add, ← hr.r_val]
  apply mul_le_mul_of_nonneg_left _ (Q.nonneg a)
  exact add_le_add
    (hr.r_mono i (le_inf (inf_le_inf inf_le_left inf_le_left)
      (inf_le_left.trans inf_le_right)))
    (hr.r_mono i (sup_le (inf_le_inf le_sup_left le_rfl)
      (inf_le_inf le_sup_right le_rfl)))

end Charge

variable {P : O.Path}

/-- Setup for producing pulses. -/
structure Trial (H : P.Hull) where
  S : O.Shift
  fits : S.Fits
  reflects : P.Reflects
  D : Form v
  pd : D.PD
  Q : Charge O
  named : Q.Named P
  start : ℕ
  ready : Q.Fresh (P.stage start)
  b : B
  l : ℝ
  h : ℝ
  covers : Covers (2*S.pace) Q.toWeights D l h

namespace Trial

variable {H : P.Hull} (A : Trial H)

def prize : H.Prize := H.lift A.Q A.named

abbrev window : Set ℝ := Set.Icc A.l A.h

include A in
lemma basic : O.Basic := A.fits.basic

lemma ready_at {i} (hi : P.stage A.start ≤ i) : A.Q.Fresh i :=
  fun a => A.fits.fresh_mono hi (A.ready a)

lemma prize_score (X : Form v) (t) {U} (hu : P.Named U) :
    A.prize.score X t (H.cut U, P.d U) = X.dot (P.d U) + A.Q.net t P.r U := by
  unfold prize Path.Hull.Prize.score Path.Hull.Prize.pay Path.Hull.lift Charge.net
  dsimp only
  simp_rw [← H.inf hu (A.named _), H.len_cut (P.named_inf hu (A.named _)), H.len_cut hu]
  ring

/-- Finite difference per unit step. -/
def gain (s : ℝ) (X : Form v) (i : O.Stage) (U : O.Term) : ℝ :=
  (A.S.r (s • X) i U - O.r i U) / s

def obj (s : ℝ) (i : O.Stage) (t : ℝ) (U : O.Term) : ℝ :=
  A.gain s A.D i U + A.Q.net t (A.S.r (s • A.D) i) U

def budget : ℝ := A.Q.size + |A.Q.b| + (A.h - A.l)

lemma budget_nn : 0 ≤ A.budget :=
  add_nonneg (add_nonneg A.Q.size_nn (abs_nonneg _)) (sub_nonneg.mpr A.covers.lt.le)

lemma budget_le {t} (ht : t ∈ A.window) : A.Q.budget t ≤ A.budget := by
  have ht' : |t| ≤ A.h - A.l := abs_le.mpr ⟨by linarith only [A.covers.pos, ht.1],
    by linarith only [A.covers.neg, ht.2]⟩
  unfold Charge.budget budget
  linarith only [abs_sub A.Q.b t, ht']

lemma slope_abs {t} (ht : t ∈ A.window) : |A.Q.b-t| ≤ A.budget :=
  (le_add_of_nonneg_left A.Q.size_nn).trans (A.budget_le ht)

def game (s : ℝ) (n : ℕ) : O.Game where
  start := P.stage n
  low := A.l
  high := A.h
  f := A.obj s
  m := A.S.r (s • A.D)

variable {s : ℝ}

lemma gain_eq (hs : 0 < s) (X i U) :
    s * A.gain s X i U = A.S.r (s • X) i U - O.r i U :=
  mul_div_cancel₀ _ hs.ne'

lemma gain_val {X} (hx : s • X ∈ A.S.dom) (i U V) :
    A.gain s X i (U ⊓ V) + A.gain s X i (U ⊔ V) =
      A.gain s X i U + A.gain s X i V := by
  unfold gain
  rw [← add_div, ← add_div, sub_add_sub_comm, (A.fits.ranks hx).r_val,
    A.basic.r_val, ← sub_add_sub_comm]

lemma gain_stable {X} (hx : s • X ∈ A.S.dom)
    {i j U} (hij : i ≤ j) (hu : O.Fresh i U) :
    A.gain s X j U = A.gain s X i U := by
  rw [gain, gain, (A.fits.ranks hx).r_stable hij hu, A.basic.r_stable hij hu]

section

variable (q : A.S.Small s A.D)
include q

lemma gain_le {X} (hx : 0 ≤ X) (hle : X ≤ A.D+A.D) {i U} (hu : O.Fresh i U) :
    A.gain s X i U ≤ A.S.cap A.D :=
  (div_le_iff₀' q.pos).mpr (A.fits.base_gain q hx hle hu)

lemma obj_bot (i t) : A.obj s i t ⊥ = 0 := by
  simp [obj, gain, (A.fits.ranks q.endpoint).r_bot, A.basic.r_bot,
    A.Q.net_bot t ((A.fits.ranks q.endpoint).r_bot i)]

lemma obj_stable {i j U} (hq : A.Q.Fresh i) (hij : i ≤ j) (hu : O.Fresh i U) (t) :
    A.obj s j t U = A.obj s i t U := by
  rw [obj, obj, A.gain_stable q.endpoint hij hu,
    A.Q.net_stable _ A.fits.toSetup (A.fits.ranks q.endpoint) hq hij hu]

lemma obj_high {i U} (hu : O.Fresh i U) : A.obj s i A.h U ≤ 0 := by
  let m := A.S.r (s • A.D) i U
  have r := A.fits.ranks q.endpoint
  have g : A.gain s A.D i U ≤ A.S.fee A.D * m := by
    rw [gain, div_le_iff₀' q.pos, ← mul_assoc, ← A.S.fee_smul]
    exact A.fits.gain_zero q.endpoint hu
  apply (add_le_add g (A.Q.net_le A.h (r.r_mono i) U)).trans
  change A.S.fee A.D * m + _ * m ≤ 0
  rw [← add_mul]
  apply mul_nonpos_of_nonpos_of_nonneg _ (r.r_nonneg ..)
  have hp := A.S.fee_nonneg A.pd.nonneg
  unfold Shift.fee at *
  linarith only [A.covers.hi, hp]

lemma obj_low {i U} (hu : O.Fresh i U) : A.obj s i A.l U ≤ A.obj s i A.l ⊤ := by
  have r := A.fits.ranks q.endpoint
  let m := A.S.r (s • A.D) i ⊤ - A.S.r (s • A.D) i U
  let m₀ := O.r i ⊤ - O.r i U
  have mn : 0 ≤ m := sub_nonneg.mpr (r.r_mono i le_top)
  have co : (1 - A.S.fee (s • A.D)) * m₀ ≤ m := A.fits.corank q.endpoint hu
  have bound : m₀ ≤ 2*m := by
    have f : A.S.fee (s • A.D) ≤ 1/2 :=
      q.fee_le (smul_le_smul_of_nonneg_left q.le_add q.pos.le)
    nlinarith only [mn, co, f]
  have g : A.gain s A.D i U - A.gain s A.D i ⊤ ≤ A.S.fee A.D * (2*m) := by
    rw [gain, gain, ← sub_div, div_le_iff₀' q.pos, ← mul_assoc, ← A.S.fee_smul]
    apply le_trans _ (mul_le_mul_of_nonneg_left bound (A.S.fee_nonneg q.endpoint.1))
    unfold m m₀ at co
    unfold m₀
    linarith only [co]
  rw [← sub_nonpos, obj, obj, add_sub_add_comm]
  apply (add_le_add g (A.Q.net_vs_top A.l (r.r_mono i) U)).trans
  rw [← neg_sub (A.S.r _ _ ⊤)]
  change _ + _ * (-m) ≤ 0
  unfold Shift.fee
  linarith only [mul_le_mul_of_nonneg_right A.covers.lo.le mn]

lemma rules {n : ℕ} (hn : A.start ≤ n) : (A.game s n).Rules where
  toSetup := A.fits.toSetup
  lt := A.covers.lt
  mono := (A.fits.ranks q.endpoint).r_mono
  range i U := ⟨(A.fits.ranks q.endpoint).r_nonneg i U, A.fits.rank_end q i U⟩
  stable hi := A.obj_stable q (A.ready_at ((P.mono hn).trans hi))
  affine i t u U := by simp only [game, obj, Charge.net]; ring
  supnd i t U V := by
    simp only [game, obj]
    linarith only [A.gain_val q.endpoint i U V,
      A.Q.net_super t (A.fits.ranks q.endpoint) i U V]
  bottom _ hu := (A.obj_high q hu).trans_eq (A.obj_bot q _ _).symm
  top _ hu := A.obj_low q hu

end

/-- A run, producing the selections for one pulse. -/
structure Run where
  s : ℝ
  small : A.S.Small s A.D
  n : ℕ
  late : A.start ≤ n
  stage : O.Stage
  pick : ℝ → O.Term
  play : (A.game s n).Releasing stage pick (s^2)
  read : Shot v A.b → O.Term → ℝ
  sync : A.S.Sync 1 stage read

lemma exists_run (q : A.S.Small s A.D) {n} (hn : A.start ≤ n) :
    ∃ R : A.Run, R.s = s ∧ R.n = n := by
  obtain ⟨i, p, play⟩ := (A.rules q hn).releasing (pow_pos q.pos 2)
  obtain ⟨m, sync⟩ := A.fits.sync 1 i A.b
  exact ⟨⟨s, q, n, hn, i, p, play, m, sync⟩, rfl, rfl⟩

/-- Budget on how negative the gain at a pick can be. -/
def loss : ℝ := 1 + A.budget * 2

lemma loss_nn : 0 ≤ A.loss := by have := A.budget_nn; unfold loss; positivity

namespace Run

variable {A} (R : A.Run)

lemma pos : 0 < R.s := R.small.pos

lemma above : P.stage R.n ≤ R.stage := R.play.above

lemma later : P.stage A.start ≤ R.stage := (P.mono R.late).trans R.above

lemma ready : A.Q.Fresh R.stage := A.ready_at R.later

lemma fresh {t} (ht : t ∈ A.window) : O.Fresh R.stage (R.pick t) :=
  (R.play.near t ht).fresh

lemma low : R.pick A.l = ⊤ := R.play.low

lemma high : R.pick A.h = ⊥ := R.play.high

lemma near {t} (ht : t ∈ A.window) {U} (hu : O.Fresh R.stage U) :
    A.obj R.s R.stage t U ≤ A.obj R.s R.stage t (R.pick t) + R.s^2 :=
  (R.play.near t ht).good le_rfl hu

lemma gain_lower {t} (ht : t ∈ A.window) :
    - A.loss ≤ A.gain R.s A.D R.stage (R.pick t) := by
  have r := A.fits.ranks R.small.endpoint
  have h := R.near ht (A.fits.fresh_bot _)
  rw [A.obj_bot R.small, obj] at h
  have net := (A.Q.net_le t (r.r_mono R.stage) (R.pick t)).trans
    (mul_le_mul ((add_le_add le_rfl (le_abs_self (A.Q.b - t))).trans (A.budget_le ht))
      (A.fits.rank_end R.small _ _) (r.r_nonneg ..) A.budget_nn)
  unfold loss
  linarith only [h, net, pow_le_one₀ R.pos.le R.small.le (n := 2)]

end Run
end Trial
end OAI.NumberTheory.BSD.RADCOM.Orchard
