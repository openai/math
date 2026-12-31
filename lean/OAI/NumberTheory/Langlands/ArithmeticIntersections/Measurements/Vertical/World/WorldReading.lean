module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldSignal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.SupplyScalar

/-!
# Raw reading and recovery

We distinguish several promises from a world to holders of a signal.

* A step: offer with powers in stock (Has), at a fixed rational step.
* Firm: each standard rational step.
* Read: Firm at each strictly lower intercept.
* Full basket: one request (Has) for every step, uniformly.
* Full: full basket at each strictly lower intercept.

If a low full basket is available, then Firm pays for a full basket:
request a sufficiently small standard step and pay explicitly for the
remainder. Thus Read implies Full in such cases, in particular at the
live time.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace World

open scoped NNRat
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {a b d t : ℝ} {S R : D.Basket}
variable {x : Book N} {Y Z : Raw p Ls} {q : ℚ≥0}

/-- Exact reading (even at the specified intercept) for all standard steps. -/
def Firm (w : World D) (x : Book N) (Z : Raw p Ls) (b : ℝ) : Prop :=
  ∀ q, w.Has (D.step x Z b q)

theorem Has.firm (h : w.Has (D.full x Z b)) : w.Firm x Z b := h.step

theorem Read.firm (h : w.Read x Z b) (hd : d < b) : w.Firm x Z d := h d hd

theorem Firm.extend (h : u.Firm x Z b) (hs : u ≤ v) : v.Firm x Z b :=
  fun q => (h q).extend hs

variable [Process] [Helpers]

theorem Has.step_lower (h : w.Has (D.step x Z b q)) (hd : d ≤ b) :
    w.Has (D.step x Z d q) :=
  has_step (h.market_step.mono fun _ h => h.step_lower hd)

theorem Has.full_lower (h : w.Has (D.full x Z b)) (hd : d ≤ b) :
    w.Has (D.full x Z d) :=
  has_full (h.market_full.mono fun _ h => h.lower hd)

theorem Has.full (h : w.Has (D.full x Z b)) : w.Full x Z b :=
  fun _ hd => h.full_lower hd.le

theorem Firm.mono (h : w.Firm x Z b) (hd : d ≤ b) : w.Firm x Z d :=
  fun q => (h q).step_lower hd

theorem Firm.read (h : w.Firm x Z b) : w.Read x Z b :=
  fun _ hd => h.mono hd.le

theorem step_zero : w.Has (D.step x Z b 0) :=
  has_step (w.market_good.mono fun _ hg => .step_zero hg)

theorem Firm.of_pos (h : ∀ q, 0 < q → w.Has (D.step x Z b q)) : w.Firm x Z b := by
  intro q
  rcases (show 0 ≤ q by positivity).eq_or_lt with rfl|hq
  · exact step_zero
  · exact h _ hq

theorem Has.step_multiple (h : w.Has (D.step x Z b q)) (hz : w.Open Z) (k : ℕ) :
    w.Has (D.step x Z b (q*k)) := by
  apply has_step
  filter_upwards [h.market_step,hz.market] with _ h hz
  exact h.multiple hz k

theorem Firm.of_fine (hz : w.Open Z)
    (h : ∃ᶠ k in atTop, w.Has (D.step x Z b (fine k))) : w.Firm x Z b := by
  intro q
  obtain ⟨_,hk,k,rfl⟩ := (h.and_eventually (fine_dvd q)).exists
  exact hk.step_multiple hz k

omit [Process] [Helpers] in
theorem small_step (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ q : ℚ≥0, 0 < q ∧ (q:ℝ)*a < r := by
  rcases le_or_gt a 0 with h|h
  · exact ⟨1,one_pos,by simpa using h.trans_lt hr⟩
  obtain ⟨q,hq,hqa⟩ := exists_rat_btwn (div_pos hr h)
  refine ⟨⟨q,by exact_mod_cast hq.le⟩, ?_, ?_⟩
  · change 0 < q
    exact_mod_cast hq
  · exact (lt_div_iff₀ h).mp hqa

theorem Firm.recover (h : w.Firm x Z b) (hz : w.Open Z) (hl : w.Full x Z d) :
    w.Has (D.full x Z b) := by
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℝ, a < d ∧ a < b := by
    obtain ⟨_,h⟩ := exists_lt (min d b)
    exact ⟨_,lt_min_iff.mp h⟩
  refine Afford.of_gt fun r hr => ?_
  obtain ⟨q,hq,hqr⟩ := small_step (b-a) hr
  apply Afford.of_market
  filter_upwards [hz.market,(hl a ha).market_full,(h q).market_step] with _ hz hl h
  exact (Charge.recover hz hq ha'.le hl h).mono hqr.le

theorem Firm.live_full (h : w.Firm (0,t) Z b) (hz : w.Live t Z) :
    w.Has (D.full (0,t) Z b) :=
  hz.bounded.elim fun _ hl => h.recover hz.isOpen hl

theorem Read.recover (h : w.Read x Z b) (hz : w.Open Z) (hl : w.Full x Z d) :
    w.Full x Z b :=
  fun _ ha => (h.firm ha).recover hz hl

theorem Read.full (h : w.Read (0,t) Z b) (hz : w.Live t Z) :
    w.Full (0,t) Z b :=
  hz.bounded.elim fun _ hl => h.recover hz.isOpen hl

theorem has_full_zero : w.Has (D.full x 0 b) :=
  has_full (w.market_good.mono fun _ hg => .zero hg)

theorem has_full_one : w.Has (D.full x 1 0) :=
  has_full (w.market_good.mono fun _ hg => .one hg)

theorem full_zero : w.Full x 0 b := has_full_zero.full

theorem full_one : w.Full x 1 0 := has_full_one.full

theorem read_zero : w.Read x 0 b := full_zero.read

theorem read_one : w.Read x 1 0 := full_one.read

theorem live_zero : w.Live t 0 := (full_zero (b := 0)).live liveAt_zero

theorem live_one : w.Live t 1 := full_one.live liveAt_one

theorem Has.step_mul (h : w.Has (D.step x Y b q)) (h' : w.Has (D.step x Z d q)) :
    w.Has (D.step x (Y*Z) (b+d) q) :=
  has_step ((h.market_step.and h'.market_step).mono fun _ g => g.1.step_mul g.2)

theorem Has.full_mul (h : w.Has (D.full x Y b)) (h' : w.Has (D.full x Z d)) :
    w.Has (D.full x (Y*Z) (b+d)) :=
  has_full ((h.market_full.and h'.market_full).mono fun _ g => g.1.mul g.2)

theorem Firm.mul (h : w.Firm x Y b) (h' : w.Firm x Z d) :
    w.Firm x (Y*Z) (b+d) :=
  fun q => (h q).step_mul (h' q)

theorem Read.mul (h : w.Read x Y b) (h' : w.Read x Z d) :
    w.Read x (Y*Z) (b+d) := by
  intro a ha
  obtain ⟨r,hr₁,hr₂⟩ := exists_between (show a - d < b by linarith)
  change w.Firm _ _ _
  simpa using (h.firm hr₂).mul (h'.firm (show a-r < d by linarith))

theorem Full.mul (h : w.Full x Y b) (h' : w.Full x Z d) :
    w.Full x (Y*Z) (b+d) := by
  intro a ha
  obtain ⟨r,hr₁,hr₂⟩ := exists_between (show a - d < b by linarith)
  simpa using (h _ hr₂).full_mul (h' (a-r) (by linarith))

theorem Live.mul (h : w.Live t Y) (h' : w.Live t Z) : w.Live t (Y*Z) := by
  obtain ⟨hy,_,h⟩ := h
  obtain ⟨hz,_,h'⟩ := h'
  exact (h.mul h').live (hy.mul hz)

theorem Has.full_neg (h : w.Has (D.full x Z b)) : w.Has (D.full x (-Z) b) :=
  has_full (h.market_full.mono fun _ h => h.neg)

theorem Has.step_neg (h : w.Has (D.step x Z b q)) : w.Has (D.step x (-Z) b q) := by
  simpa using h.step_mul (has_full_one.full_neg.step q)

theorem Firm.neg (h : w.Firm x Z b) : w.Firm x (-Z) b := fun q => (h q).step_neg

theorem Read.neg (h : w.Read x Z b) : w.Read x (-Z) b := fun _ hd => (h.firm hd).neg

theorem Full.neg (h : w.Full x Z b) : w.Full x (-Z) b := fun _ hd => (h _ hd).full_neg

theorem Live.neg (h : w.Live t Z) : w.Live t (-Z) :=
  ⟨h.liveAt.neg,h.bounded.imp fun _ => Full.neg⟩

theorem Has.step_pow (h : w.Has (D.step x Z b q)) (k : ℕ) :
    w.Has (D.step x (Z^k) (k*b) q) :=
  has_step (h.market_step.mono fun _ h => h.step_pow k)

theorem Firm.pow (h : w.Firm x Z b) (k : ℕ) : w.Firm x (Z^k) (k*b) :=
  fun q => (h q).step_pow k

theorem Read.pow (h : w.Read x Z b) (k : ℕ) : w.Read x (Z^k) (k*b) := by
  induction k with
  | zero => simpa using read_one
  | succ k ih => simpa [pow_succ,add_mul] using ih.mul h

theorem Full.pow (h : w.Full x Z b) (k : ℕ) : w.Full x (Z^k) (k*b) := by
  induction k with
  | zero => simpa using full_one
  | succ k ih => simpa [pow_succ,add_mul] using ih.mul h

theorem Live.pow (h : w.Live t Z) (k : ℕ) : w.Live t (Z^k) := by
  induction k with
  | zero => simpa using live_one
  | succ k ih => simpa [pow_succ] using ih.mul h

theorem Firm.of_pow (hz : w.Open Z) {k : ℕ} (hk : 0 < k) (h : w.Firm x (Z^k) (k*b)) :
    w.Firm x Z b := by
  intro q
  apply has_step
  filter_upwards [hz.market,(h (q/k)).market_step] with _ hz h
  exact .of_step_pow hk h hz

theorem Read.of_pow (hz : w.Open Z) {k : ℕ} (hk : 0 < k) (h : w.Read x (Z^k) (k*b)) :
    w.Read x Z b :=
  fun _ hd => Firm.of_pow hz hk (h.firm (by gcongr))

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
