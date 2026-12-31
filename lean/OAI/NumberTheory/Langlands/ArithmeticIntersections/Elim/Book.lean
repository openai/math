module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Criterion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Requests

/-!
# Books of requested cuts and scoring

We work with scores in real units, since book assignments are of
compatible (hence rational) cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped NNReal Ac

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {I : C → Type}
variable {W : WireSys C} {A : C}

/-- Real units for degrees. Use with rational cuts. -/
def Pricing.pay (P : Pricing S W) (x : S.sym A) (p : W.pred A) : ℝ :=
  (P.degree x p).toReal

theorem Pricing.Rational.coe_pay {P : Pricing S W} {p : W.pred A}
    (hp : P.Rational p) (x : S.sym A) : (P.pay x p : EReal) = P.degree x p :=
  EReal.coe_toReal ((P.degree x).ne_top _) (hp.ne_bot x)

@[simp]
theorem Pricing.pay_bot (P : Pricing S W) (x : S.sym A) :
    P.pay x ⊥ = 0 := by simp [pay]

def Bid.rent (b : Bid S A) (r : ℝ) : ℝ := b.bonus * r^2 - b.rate * r

/-- Objective with intersection tilt and rank bonus. Use with rational cuts. -/
def Pricing.offer (P : Pricing S W) (b : Bid S A)
    (J : CutTilt (W.pred A)) (p : W.pred A) : ℝ :=
  P.pay b.label p + (J.bonus p + b.rent (rk p))

variable [W.Complete]

@[simp]
theorem Pricing.offer_bot (P : Pricing S W) (b : Bid S A)
    (J : CutTilt (W.pred A)) : P.offer b J ⊥ = 0 := by simp [offer, Bid.rent]

/-- A choice of cuts to score the schedule in a trial. -/
structure Book (T : Trial S I W) where
  pick (q : Query S I) : W.pred q.wire
  mem_pick (q : Query S I) : T.compat.mem (pick q)

namespace Book

variable {T : Trial S I W} (B : Book T)

abbrev get (q : Ask S I A) : W.pred A := B.pick q.query

theorem mem (q : Ask S I A) : T.compat.mem (B.get q) := B.mem_pick q.query
theorem rat (q : Ask S I A) : T.price.Rational (B.get q) := T.rational (B.mem q)

/-- Read a reference. -/
def read : {A : C} → Ref S I A → W.pred A
  | _, .seed i => T.seed i
  | _, .direct q => B.get q
  | _, .pre f q => W.pre f (B.get q)
  | _, .cyl q A' => W.ten.cyl A' (B.get q)

theorem mem_read (r : Ref S I A) : T.compat.mem (B.read r) := by
  cases r with
  | seed i => exact T.seed_mem i
  | direct q => exact B.mem q
  | pre f q => exact T.compat.pre f (B.mem q)
  | cyl q A' => exact T.compat.cyl A' (B.mem q)

/-- Tilt using requested references. -/
def tilt (q : Ask S I A) : CutTilt (W.pred A) := CutTilt.refMap q.refs B.read

theorem uses (q : Ask S I A) : (B.tilt q).Uses T.compat.mem :=
  (CutTilt.uses_refMap ..).2 fun _ _ => B.mem_read _

theorem read_eq (B' : Book T) (q : Query S I)
    (h : ∀ p < q, B.pick p = B'.pick p)
    (r : Ref S I A) (hr : r.Before q) : B.read r = B'.read r := by
  cases r with
  | seed => rfl
  | direct p => exact h p.query hr
  | pre f p => exact congrArg (W.pre f) (h p.query hr)
  | cyl p A' => exact congrArg (W.ten.cyl A') (h p.query hr)

theorem tilt_eq (B' : Book T) (q : Ask S I A)
    (h : ∀ p < q.query, B.pick p = B'.pick p) :
    B.tilt q = B'.tilt q :=
  List.map_congr_left fun r hr =>
    Prod.ext rfl (B.read_eq B' _ h _ (q.refs_before r hr))

/-- Score at a request. -/
def score (q : Query S I) : ℝ :=
  T.price.offer q.ask.bid (B.tilt q.ask) (B.pick q)

theorem score_query (q : Ask S I A) :
    B.score q.query = T.price.offer q.bid (B.tilt q) (B.get q) := rfl

theorem score_eq (B' : Book T) (q : Query S I)
    (h : ∀ p ≤ q, B.pick p = B'.pick p) : B.score q = B'.score q := by
  have ht := B.tilt_eq B' q.ask fun _ hp => h _ hp.le
  rw [score, score, ht, h q le_rfl]

theorem score_zero (q) (h : B.pick q = ⊥) : B.score q = 0 := by
  rw [score, h, Pricing.offer_bot]

/-- Book scoring zero. -/
def zero (T : Trial S I W) : Book T where
  pick _ := ⊥
  mem_pick _ := T.compat.bot

@[simp] theorem zero_score (q) : (zero T).score q = 0 := score_zero _ _ rfl

theorem shorten (q : Query S I) (p : W.pred q.wire) (hp : T.compat.mem p) :
    ∃ B' : Book T, (∀ r < q, B'.score r = B.score r) ∧
      B'.score q = T.price.offer q.ask.bid (B.tilt q.ask) p ∧
      (∀ r, q < r → B'.score r = 0) := by
  let B' : Book T := {
    pick r := if h : r = q then h ▸ p else if r < q then B.pick r else ⊥
    mem_pick r := by
      split
      · next h => subst r; exact hp
      split
      · exact B.mem_pick r
      · exact T.compat.bot }
  have h (r) (hr : r < q) : B'.pick r = B.pick r := by
    simp [B', hr.ne, hr]
  refine ⟨B', fun r hr => B'.score_eq B _ (fun r' h' => h _ (h'.trans_lt hr)), ?_, ?_⟩
  · have eq : B'.pick q = p := by simp [B']
    rw [score, B'.tilt_eq B q.ask h, eq]
  · exact fun r hr => B'.score_zero _ (by simp [B', hr.ne', hr.not_gt])

/-- Each query optimizes its score in response to its references. -/
def Best : Prop :=
  ∀ ⦃A⦄ (q : Ask S I A) (p : W.pred A), T.compat.mem p →
    T.price.offer q.bid (B.tilt q) p ≤ B.score q.query

end Book

variable {Ω : Type 1} {V : Ω → WireSys C} [∀ t, (V t).Complete]
variable (T : ∀ t, Trial S I (V t))

/-- Lexicographic upper bound for scoring. -/
def Ceiling (g : Query S I → ℝ) : Prop :=
  ∀ {t} (B : Book (T t)) (q), (∀ r < q, B.score r = g r) → B.score q ≤ g q

namespace Ceiling

variable {T} {g : Query S I → ℝ} {t : Ω} {B : Book (T t)}

theorem best (h : Ceiling T g) (hb : B.score = g) : B.Best := by
  intro A q p hp
  obtain ⟨B', h', he, -⟩ := B.shorten q.query p hp
  have hle := h B' q.query fun r hr => (h' r hr).trans (congrFun hb r)
  rw [he, ← hb] at hle
  exact hle

theorem score_eq (h : Ceiling T g) (hge : ∀ q, g q ≤ B.score q) :
    B.score = g := by
  funext q
  induction q using WellFoundedLT.induction with
  | ind q ih => exact (h B q ih).antisymm (hge q)

end Ceiling

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
