module

public import OAI.Geometry.Langlands.EF.Shrink.MotionAPI
import OAI.Geometry.Langlands.EF.PrecisionLemmas

/-!
# EF Shrink: executing a path of stages

Simulation via a continuation condition; reserving a little precision per
transition. Constant multiplicative factor on the complexity allowance per
fixed stage; constant consumption of upper coordinates. We first show how
to concatenate (fixed-scale) simulations, then use this to obtain simulations
of fixed paths with parameters still independent of the scales.

-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Loop

open Planner Estimate Filter

set_option autoImplicit false

variable {s : Scale} {m : ℕ}

def charge (s : Scale) : ℤ := ((s.e / s.b^4 : ℕ) : ℤ)

def peak (s : Scale) (c : ℕ) : ℤ := ((c+2)*s.e : ℕ)

/-- Planner expressions preserve noise up to stepwise branch charges. -/
theorem stable (plan : Planner.At s m)
    {a b : Bank s} {len : ℕ} {u : Op a b} (script : Planner.Script a b len u)
    {F G : b.State → ℚ} {price : ℤ} (h : ∀ y, Noise price (F y - G y)) (x : a.State) :
    Noise (price - len * charge s) (u F x - u G x) := by
  classical
  induction script generalizing price with
  | refl => simpa using h x
  | step u good =>
    simp only [Nat.cast_one, one_mul]
    rw [Step.op, Step.op, ← Finset.sum_sub_distrib]
    apply Noise.sum _ _ (by rw [Finset.card_univ]; exact plan.branches u good)
    intro q _
    split
    · exact h _
    · rw [sub_self]; exact Noise.zero _
  | comp _ _ ih₁ ih₂ =>
    rw [Nat.cast_add, add_mul, ← sub_sub, sub_right_comm]
    exact ih₁ (ih₂ h) x

structure Stop where
  d : ℕ
  box : Box
  A : ℝ
  U : ℝ

def Stop.Good (l : Stop) {u p : ℕ} (S : Schema s l.d u) (x : S.State p) :=
  S.Good l.box l.A l.U x

variable {l k r : Stop} {c len len' i j u p : ℕ}

structure Sim (s : Scale) (c p : ℕ) (l r : Stop) {i j : ℕ}
    (S : Schema s l.d i) (T : Schema s r.d j) (len : ℕ)
    (v : Op (S.bank p) (T.bank p)) : Prop where
  script : Planner.Script _ _ len v
  pull {price : ℤ} (hp : price ≤ peak s c) (z F) :
    (∀ y, r.Good T y → Noise price (T.eval z y - F y)) →
    ∀ x, l.Good S x → Noise (price - len * (charge s + 1)) (S.eval z x - v F x)

namespace Sim

variable {S : Schema s l.d i} {M : Schema s k.d j} {T : Schema s r.d u}

theorem refl : Sim s c p l l S S 0 id := by
  refine ⟨.refl _, fun _ _ _ h => ?_⟩
  simpa using h

theorem comp {v w} (h : Sim s c p l k S M len v) (g : Sim s c p k r M T len' w) :
    Sim s c p l r S T (len + len') (v ∘ w) := by
  refine ⟨.comp h.script g.script, ?_⟩
  intro price hp z F low x hx
  rw [Nat.cast_add, add_mul, ← sub_sub, sub_right_comm]
  exact h.pull (le_trans (sub_le_self _ (by unfold charge; positivity)) hp) _ _
    (g.pull hp z F low) x hx

theorem single (plan : Planner.At s m) {d e : ℕ} {src tgt : Box} {A U : ℝ}
    {S : Schema s d i} {T : Schema s e j}
    {v} (script : Planner.Script (S.bank p) (T.bank p) 2 v)
    (h : Motion.Sound S T p src tgt A U c v) :
    Sim s c p ⟨d, src, A, U⟩ ⟨e, tgt, A, U⟩ S T 2 v := by
  classical
  refine ⟨script, ?_⟩
  intro price hp z F low x hx
  let G y := if T.Good tgt A U y then F y else T.eval z y
  have lift := stable plan script (F := T.eval z) (G := G) (price := price)
    (fun y => by
      dsimp only [G]
      split
      · exact low y ‹_›
      · rw [sub_self]; exact Noise.zero _) x
  have eq : v F x = v G x := h.congr _ _ _ hx fun _ good => (ite_eq_left good).symm
  have loss : 0 ≤ charge s := by unfold charge; positivity
  rw [eq, ← sub_add_sub_cancel (S.eval z x) (v (T.eval z) x)]
  apply (((h.noise z x hx).mono ?_).add lift).mono
  · omega
  · change _ ≤ peak s c
    omega

end Sim

/-- Resources for an execution segment. -/
@[ext]
structure Ticket where
  len : ℕ
  bits : ℕ
  K : ℕ
  pos : 1 ≤ K

def Ticket.comp (a b : Ticket) : Ticket :=
  ⟨a.len+b.len, b.bits+a.bits, b.K*a.K, Nat.mul_pos b.pos a.pos⟩

def Ticket.power (a : Ticket) (n : ℕ) : Ticket :=
  ⟨a.len*n, a.bits*n, a.K^n, Nat.pow_pos a.pos⟩

/-- Executability from any schema meeting the input cost limits. -/
def Segment (s : Scale) (c : ℕ) (l r : Stop) (a : Ticket) : Prop :=
  ∀ p i u v : ℕ, i = u + a.bits → i ≤ s.b → s.b ≤ v → a.K*v ≤ s.b^2 →
    ∀ S : Schema s l.d i, S.Fits v →
      ∃ T : Schema s r.d u, T.Fits (a.K*v) ∧ ∃ op, Sim s c p l r S T a.len op

variable {a b : Ticket}

theorem Segment.refl : Segment s c l l (a.power 0) := by
  simp only [Segment, Ticket.power, mul_zero, pow_zero, add_zero, one_mul]
  rintro p _ u v rfl _ _ _ S fit
  exact ⟨S, fit, _, .refl⟩

theorem Segment.comp (h : Segment s c l k a) (g : Segment s c k r b) :
    Segment s c l r (a.comp b) := by
  intro p i u v eq hi hv size S fit
  simp only [Ticket.comp, ← add_assoc] at eq
  simp only [Ticket.comp, mul_assoc] at size ⊢
  obtain ⟨M, fitM, _, s₁⟩ := h p _ _ _ eq hi hv
    ((Nat.le_mul_of_pos_left _ b.pos).trans size) S fit
  obtain ⟨T, fitT, _, s₂⟩ := g p (u+b.bits) _ _ rfl (by omega)
    (hv.trans (Nat.le_mul_of_pos_left _ a.pos)) size M fitM
  exact ⟨T, fitT, _, s₁.comp s₂⟩

theorem Ticket.power_succ (a : Ticket) (n : ℕ) :
    a.power (n+1) = (a.power n).comp a := by
  ext <;> simp [Ticket.power, Ticket.comp, mul_add, add_comm, pow_succ']

structure Range (s : Scale) (m : ℕ) (A U : ℝ) : Prop where
  count : 0 < A
  unit : s.t ≤ U
  low : (s.e : ℝ)/2^(m+4) ≤ A*U
  high : A*U ≤ (s.e : ℝ)^2

variable {d e : ℕ} {src tgt : Box}

/-- Every path has a ticket, uniformly as the scale grows. -/
theorem path (motion : Motion.Claim) (h : Path d e src tgt) :
    ∃ a, ∀ L, 100 ≤ L → ∀ c m, ∀ᶠ n in atTop, let s : Scale := ⟨L,n⟩
      Planner.At s m → ∀ A U, Range s m A U →
        Segment s c ⟨d, src, A, U⟩ ⟨e, tgt, A, U⟩ a := by
  induction h with
  | single st =>
    obtain ⟨K, pos, realize⟩ := motion st
    refine ⟨⟨2, st.k, K, pos⟩, fun L hL c m => (realize L hL c m).mono ?_⟩
    rintro n ok s plan A U range p _ u v rfl hi hv size S fit
    obtain ⟨T, fitT, _, expr, sound⟩ := ok A U range.count range.unit range.low range.high
      p u v ((Nat.le_add_right ..).trans hi) hv size S fit
    exact ⟨T, fitT, _, .single plan expr sound⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨a, ha⟩ := ih₁
    obtain ⟨b, hb⟩ := ih₂
    exact ⟨a.comp b, fun L hL c m =>
      ((ha L hL c m).and (hb L hL c m)).mono fun n h plan A U range =>
        (h.1 plan A U range).comp (h.2 plan A U range)⟩

/-- One return to the base box. -/
def Round (s : Scale) (c m : ℕ) (B : Estimate.Script) (a : Ticket) : Prop :=
  ∀ A U, Range s m A U →
    Segment s c ⟨B.D, Box.base, A, U⟩ ⟨B.D, Box.base, B.r*A, B.u*U⟩ a

theorem rounds (motion : Motion.Claim) (B : Estimate.Script) :
    ∃ a, ∀ L, 100 ≤ L → ∀ c m, ∀ᶠ n in atTop,
      Planner.At ⟨L,n⟩ m → Round ⟨L,n⟩ c m B a := by
  obtain ⟨a, h⟩ := path motion B.path
  refine ⟨a, fun L hL c m => (h L hL c m).mono ?_⟩
  intro n ok plan A U range p i u v eq hi hv size S fit
  obtain ⟨T, fitT, op, sim⟩ := ok plan A U range p i u v eq hi hv size S fit
  refine ⟨T, fitT, op, sim.script, ?_⟩
  intro price hp z F low
  have pos : 0 < U := lt_of_lt_of_le (by rw [Scale.t_eq]; positivity) range.unit
  exact sim.pull hp z F (fun y good => low y (B.returns range.count pos good))

end Loop

end OAI.Geometry.Langlands.EF.Shrink
