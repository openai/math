module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Words
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response.Chord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight

/-!
# Short interval stages

Parameters for the trials after tensoring the x question by a z-band
coupon. In particular, subdivision windows and tips.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM

open P2 SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Response (Scale)

variable {α β I : Type} {b : Budget α} {b' : Budget β}
variable {R : Realization} [R.World] {N : Model R}

abbrev Ax := Unit ⊕ₗ Unit
abbrev x : Ax := toLex (Sum.inl ())
abbrev z : Ax := toLex (Sum.inr ())
lemma ne_xz : x ≠ z := by decide
lemma ne_zx : z ≠ x := ne_xz.symm

lemma axes (i : Ax) : i = z ∨ i = x := by
  cases i
  · exact .inr rfl
  · exact .inl rfl

abbrev cameo : Unit ↪ Ax := ⟨fun _ => z,fun _ _ _ => rfl⟩
abbrev lead : Unit ↪ Ax := ⟨fun _ => x,fun _ _ _ => rfl⟩

/-- A duration in units of the physical x-scale. -/
def span {u : α → ℝ} (c : Scale u) (r : Cut ℝ) : Short.Span u := c.span _ r.property

lemma span_val {u : α → ℝ} (c : Scale u) (r : Cut ℝ) :
    (span c r).val = c.times r.val := rfl

/-- Budget and blocks allowed by the model. -/
structure Seat (N : Model R) (b : Budget α) (B : α → AxBlock ℝ I) : Prop where
  light : b.Light
  allow i : N.Allows (B i)

lemma Seat.reindex {B : α → AxBlock ℝ I} (s : Seat N b B) (f : β → α) (h : b'.Light) :
    Seat N b' (fun i => B (f i)) :=
  ⟨h,fun _ => s.allow _⟩

/-- Dyadic accuracy. -/
def δ (n : ℕ) : ℝ := (2 ^ n : ℝ)⁻¹

lemma δ_pos (n) : 0 < δ n := by unfold δ; positivity

open Filter Topology in
lemma tendsto_δ : Tendsto δ atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

/-- Trial constants global across plots and scales. The Reach is [a,2a),
with z coupon length 1/k. -/
structure Stage (N : Model R) where
  positive : plus ∈ N.alphabet
  η : ℝ
  η_pos : 0 < η
  T : ℝ
  high : 10 + 10*N.cost plus + η ≤ T
  k : ℕ
  k_pos : 0 < k
  a : ℝ
  reach : a = R.b / k
  cap : 2*a ≤ R.b/2
  fee : N.cost plus * (2*a) ≤ R.b/2

namespace Stage

lemma encloses (hp : plus ∈ N.alphabet) {η T : ℝ} (hη : 0 < η)
    (hT : 10 + 10*N.cost plus + η ≤ T) :
    ∃ P : Stage N, P.η = η ∧ P.T = T := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4*(1 + N.cost plus))
  have h := N.cost_nonneg plus
  have hk' : (0 : ℝ) < k := by linarith
  refine ⟨⟨hp,η,hη,T,hT,k,by exact_mod_cast hk',_,rfl,?_,?_⟩,rfl,rfl⟩
  · rw [← mul_div_assoc,div_le_iff₀ hk']
    nlinarith [R.b_pos]
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hk']
    nlinarith [R.b_pos]

variable (P : Stage N)

def d := 2*P.a

lemma a_pos : 0 < P.a := P.reach.symm ▸ div_pos R.b_pos (by exact_mod_cast P.k_pos)

lemma a_lt_d : P.a < P.d := by unfold d; linarith [P.a_pos]

lemma reach' : P.d - P.a = R.b/P.k := by unfold d; linarith [P.reach]

lemma cap' : P.d ≤ R.b/2 := P.cap

lemma fee' : N.cost plus * P.d ≤ R.b/2 := P.fee

lemma T_pos : 0 < P.T := by linarith [P.high,P.η_pos,N.cost_nonneg plus]

def short : Cut ℝ :=
  ⟨P.T + (2-P.η), by linarith [P.high,N.cost_nonneg plus]⟩

def mid : Cut ℝ :=
  ⟨P.T + (2+P.η), by linarith [P.T_pos,P.η_pos]⟩

def long : Cut ℝ :=
  ⟨2*P.T, by linarith [P.T_pos]⟩

lemma short_le_mid : P.short ≤ P.mid := by
  change _ + (_ - P.η) ≤ _ + (_ + P.η)
  linarith [P.η_pos]

lemma mid_le_long : P.mid ≤ P.long := by
  change _ + (_ + P.η) ≤ 2*P.T
  linarith [P.high,N.cost_nonneg plus]

open Filter in
lemma exists_n₀ :
    ∃ n₀, ∀ n ≥ n₀, δ n ≤ min 0.001 (P.η/1000) :=
  have := P.η_pos
  eventually_atTop.mp (tendsto_δ.eventually_le_const (by positivity))

def n₀ : ℕ := P.exists_n₀.choose

/-- Subintervals of [a,d). -/
structure Window (α : Type) where
  l : α → ℝ
  r : α → ℝ
  al i : P.a ≤ l i
  lr i : l i < r i
  rd i : r i ≤ P.d

def whole (α : Type) : P.Window α :=
  ⟨fun _ => _, fun _ => _,fun _ => le_rfl,fun _ => P.a_lt_d,fun _ => le_rfl⟩

namespace Window
variable {P} (w : P.Window α)

def pull (f : β → α) : P.Window β :=
  ⟨fun i => w.l (f i), fun i => w.r (f i), fun _ => w.al _,fun _ => w.lr _,fun _ => w.rd _⟩

lemma l_pos (i) : 0 < w.l i := P.a_pos.trans_le (w.al i)

lemma r_pos (i) : 0 < w.r i := (w.l_pos i).trans (w.lr i)

open Real

def lo : α → ℝ := fun i => log (w.l i)
def hi : α → ℝ := fun i => log (w.r i)

@[simp] lemma exp_lo (i) : exp (w.lo i) = w.l i := exp_log (w.l_pos i)
@[simp] lemma exp_hi (i) : exp (w.hi i) = w.r i := exp_log (w.r_pos i)

lemma lo_lt (i) : w.lo i < w.hi i := log_lt_log (w.l_pos i) (w.lr i)

lemma lo_eq (i) : w.lo i = log (w.l i) := rfl
lemma hi_eq (i) : w.hi i = log (w.r i) := rfl

lemma lower (i) : log P.a ≤ w.lo i := log_le_log P.a_pos (w.al i)
lemma upper (i) : w.hi i ≤ log P.d := log_le_log (w.r_pos i) (w.rd i)

variable {u : α → ℝ}

private lemma lin_of {f : α → ℝ} (a d : ℝ) (h : ∀ i, a ≤ f i ∧ f i ≤ d) : Lin u f :=
  (Lin.const _ (max (-a) d)).of_le fun i =>
    (abs_le.mpr ⟨(neg_le.mp (le_max_left _ _)).trans (h i).1,
      (h i).2.trans (le_max_right _ _)⟩).trans (le_abs_self _)

lemma lin_lo : Lin u w.lo :=
  lin_of (log P.a) (log P.d) fun i => ⟨w.lower i,(w.lo_lt i).le.trans (w.upper i)⟩

lemma lin_hi : Lin u w.hi :=
  lin_of (log P.a) (log P.d) fun i => ⟨(w.lower i).trans (w.lo_lt i).le,w.upper i⟩

end Window

structure Tip (b : Budget α) extends P.Window α where
  n : α → ℕ
  lin : Lin b.u (fun i => (n i : ℝ))
  ge i : P.n₀ ≤ n i
  tiny i : r i ≤ l i * (1 + δ (n i))

namespace Tip
variable {P} (t : P.Tip b)

lemma small (i) : δ (t.n i) ≤ min 0.001 (P.η/1000) :=
  P.exists_n₀.choose_spec _ (t.ge i)

/-- Permitted error in sensor length. -/
def error (c : α → ℝ) (i : α) : ℝ :=
  (100/R.b^2) * Real.exp (c i) * (t.r i - t.l i) * δ (t.n i)

lemma error_pos (c i) : 0 < t.error c i := by
  have := sub_pos.mpr (t.lr i)
  have := δ_pos (t.n i)
  have := R.b_pos
  unfold error
  positivity

end Tip

structure Pilot (b : Budget α) (D : α → AxBlock ℝ Ax) extends Seat N b D where
  c : Scale b.u
  tip : P.Tip b

/-- The x role only. -/
structure Run (_ : Stage N) (b : Budget α) (B : α → AxBlock ℝ Unit) extends Seat N b B where
  c : Scale b.u

variable {P}
namespace Run

variable {B : α → AxBlock ℝ Unit}

def pilot (r : P.Run b B) {D} (s : Seat N b D) (t : P.Tip b) :
    P.Pilot b D :=
  ⟨s,r.c,t⟩

end Run
end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
