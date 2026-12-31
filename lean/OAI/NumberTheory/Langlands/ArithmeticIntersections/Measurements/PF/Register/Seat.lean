module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Registrar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TwistShow

/-!
# Single port transfer

For single unscored ports, with expenses carried by the small legs,
pass from FundingRule to literal transfer. The divisor proved later
is abstracted as Receipt. The global matrix arrows are admissible
and supported on neutral ports. Integrality at support is checked
by splitting the twist budget. Rendered expenses are genuine
literal readings by calibration and local matrix compatibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Register

open Filter Topology

open OC Literal _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac
open Tensor (Format)
open Meters (favg)
variable {s : Scale} {f : Oscillator.Frame s}
variable {N I L S : Type} {F : Format S I} {r : Account}
variable {p₀ : Nat.Primes} {K : GField}

structure Seat (F : Format S I) where
  tin : ℝ
  tout : ℝ
  coord : S → Plane
  score : I → ℝ
  ok : F.LocalSum score

abbrev Seat.cfg (P : Seat F) : Config Unit Unit S I :=
  (fun _ => P.tin, fun _ => P.tout, P.coord, P.score)

abbrev Seat.tag [Finite I] (P : Seat F) (a : Apt N) : Tag N where
  Val := I
  fmt := P.cfg.format F (fun _ => a)
  score := P.score
  ok := P.ok.map _

section
variable {M H : Space s}

def Seat.read [Finite I] [Finite L] (P : Seat F)
    (X : Framed f N) (a : Apt N) (K : GField) (x : L → I → Mat M H K) :
    X.samples.Pack L :=
  fun p i => (X.fixed p i).reader.read (.leaf M P.tin) (.leaf H P.tout) (P.tag a)
    (fun l j => (x l j).map (X.embed K p i))

structure Ticket (f : Oscillator.Frame s) (r : Account) (p₀ : Nat.Primes)
    (K : GField) (x : L → I → Mat M H K) (w : (K →+* ℂ) → I → ℝ)
    (P : Seat F) (Q : Nat.Primes → Seat F) : Prop where
  grade : M.grade = H.grade
  integral : ∀ (p : Nat.Primes), p ∉ r.E ∨ p = p₀ →
    ∀ (σ : K →+* QpBar p) l i k b a, ‖σ (x l i k b a)‖ ≤ 1
  growth : ∀ (p : Nat.Primes) (σ : K →+* QpBar p),
    ∃ C : ℝ, ∀ᶠ k in s.U, ∀ l i b a, ‖σ (x l i k b a)‖ ≤ Real.exp (C * s.K k)
  arch : ∀ (σ : K →+* ℂ), ∀ᶠ k in s.U, ∀ l i b a, ‖σ (x l i k b a)‖ ≤
    Real.exp (w σ i * f.k k)
  ok (σ) : F.LocalSum (w σ)
  forward : P.tin ≤ P.tout
  measured : ∀ p ∈ r.E, (Q p).tin ≤ (Q p).tout
  layout : r.rate • P.cfg.layout = ∑ p ∈ r.E, (Q p).cfg.layout
  fee (i) : r.rate * P.score i + favg (fun σ => w σ i) ≤
    ∑ p ∈ r.E, (Q p).score i

structure TicketTransfer (X : Framed f N) (R : Regulator X.samples) : Prop where
  draw {I L S : Type} [Finite I] [Finite L] {M H : Space s} {F : Format S I}
      {r : Account} {p₀ : Nat.Primes} (i : X.sample p₀) (a : Apt N)
      {K : GField} {x : L → I → Mat M H K} {w} {P : Seat F} {Q : Nat.Primes → Seat F} :
    Ticket f r p₀ K x w P Q →
    P.read X a K x p₀ i ≤ R.draw r (X.samples.mix fun p => (Q p).read X a K x) p₀ i

end

variable {B : Base} [Arith.SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {X : Roster B N}
variable {M H : Space X.s} {x : L → I → Mat M H K}
variable {w : (K →+* ℂ) → I → ℝ} {P : Seat F} {Q : Nat.Primes → Seat F}
open scoped PrimeCentral

structure Receipt (t : Ticket X.f r p₀ K x w P Q) where
  d : I → Divisor X.s K
  b : Nat.Primes → ℝ
  symmetric : F.Symmetric (fun i => X.d.twist (d i))
  budget (l i) : (x l i).Budget (d i)
  split (i p) : (X.d.twist (d i)).Split (B.prime p) (b p)
  support : b p₀ = 0
  rate (i) : X.f.m * ((X.d.twist (d i)).deg - ∑ p ∈ r.E, b p) = favg (fun σ => w σ i)

abbrev port (X : Roster B N) (M : Space X.s) (u : ℝ) : Ports (arena B) :=
  .leaf (X.d.atom M) u

abbrev arrow (X : Roster B N) (K : GField) {M H : Space X.s} :=
  (X.d.toData.act B.ground K).map (.leaf M) (.leaf H)

theorem twist_bdd (d : Divisor X.s K) :
    ∃ e, 0 ≤ e ∧ X.d.twist d ≤ e := by
  have t := (X.d.good K).twistLaw
  have e : X.d.twist (F := K) 0 = 0 := by
    apply add_left_cancel (a := X.d.twist (F := K) 0)
    rw [← t.add, add_zero, add_zero]
  exact ⟨X.d.twist (0 ⊔ d), e ▸ t.mono le_sup_left, t.mono le_sup_right⟩

namespace Receipt

variable [Finite I] (st : Station X) {t : Ticket X.f r p₀ K x w P Q}
variable (c : Receipt (X := X) t) (a : Apt N)

def disk : Settlement X r L where
  A := port X M 0
  C := port X H 0
  I := I
  S := S
  F := F
  a _ := a
  f l i := arrow X K (x l i)
  z := P.cfg
  x p := (Q p).cfg
  D i := X.d.twist (c.d i)
  b _ := c.b
  legal := {
    source := fun _ => ((X.d.good K).neutral M).boundedSlopes
    target := fun _ => ((X.d.good K).neutral H).boundedSlopes
    scores := P.ok
    runs := fun _ _ => .forward fun _ _ => t.forward
  }
  measured p hp := {
    source := fun _ => ((X.d.good K).neutral M).boundedSlopes
    target := fun _ => ((X.d.good K).neutral H).boundedSlopes
    scores := (Q p).ok
    runs := fun _ _ => .forward fun _ _ => t.measured p hp
  }
  layout := t.layout
  symmetric := c.symmetric
  budget l i := (st.lands K).budget (X.d.good K) (.leaf M) (.leaf H) (c.budget l i)
  bounded i := twist_bdd (c.d i)
  split i p _ := c.split i p
  fees i := (add_le_add le_rfl (c.rate i).le).trans (t.fee i)

lemma neutral : Neutral (c.disk st a).play :=
  ⟨fun _ => (X.d.good K).neutral _, fun _ => (X.d.good K).neutral _⟩

lemma integral : IntegralAt (c.disk st a).play p₀ := fun l i =>
  (B.prime p₀).hasBound_showing ((c.disk st a).budget l i)
    (c.support ▸ c.split i p₀)

variable [Finite L]

include c in
lemma render (p : Nat.Primes) (i : X.world p) (u : Seat F) (h : u.tin ≤ u.tout) :
    u.read st.framed a K x p i =
    (X.localD p i).token (port X M u.tin) (port X H u.tout) (u.tag a).fmt u.score
      (fun l j => atPlace (post B p) (arrow X K (x l j))) := by
  let q := X.path p ((X.world p).eval i)
  have adm (l j) := (c.budget l j).admissible
  have valid : Valid (localBudget X.f p.val) (.leaf M u.tin) (.leaf H u.tout)
      (u.tag a) (fun l j => (x l j).map (q.placeMap K)) := by
    have e : (Bundle.leaf M u.tin).grade = (Bundle.leaf H u.tout).grade := by
      simpa using t.grade
    exact ⟨e, fun l j => .forward ⟨e, ((localBudget_matrix_iff X.f).mpr
      ((X.primeAct p).small _ q (adm l j))).adm⟩ (fun _ _ => h)⟩
  refine ((st.bridge p i).read_slots (.leaf M u.tin) (.leaf H u.tout) valid).trans ?_
  have g := (st.bridge p i).legal (.leaf M u.tin) (.leaf H u.tout) valid
  obtain ⟨e,he,qe⟩ := (st.calibration p i).matches_field (X.primeAct p) (X.picks p _) K
  apply Scene.token_of_tensor _ g
    ⟨g.source, g.target, g.scores, fun _ _ => .forward (fun _ _ => h)⟩ e he
  intro l j
  refine (qe (.leaf M) (.leaf H) _ (adm l j)).trans ?_
  rw [← (st.lands K).val _ _ (adm l j)]
  rfl

lemma draw {R : Regulator st.samples} [R.Law] (fund : FundingRule st R) (i : X.world p₀)
    (c : Receipt (X := X) t) :
    P.read st.framed a K x p₀ i ≤
      R.draw r (st.samples.mix fun p => (Q p).read st.framed a K x) p₀ i := by
  rw [c.render st a p₀ i P t.forward]
  refine (fund.neutral (c.disk st a) p₀ (c.neutral st a) (c.integral st a) i).trans ?_
  exact R.draw_mono r
    (fun p hp j => (c.render st a p j (Q p) (t.measured p hp)).ge) p₀ i

end Receipt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Register
