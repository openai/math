module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Tracks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Tight.Clips
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Reflect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Car.Motion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Car.Local

/-!
# Shifted backgrounds in the small scenes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

open Arith PF PF.Skin
open scoped PrimeCentral
open Tensor (Format)

open Clips Folio PF.Rail

variable {B : Base} {N L I : Type} {α β : Shape}
variable [B.R.BsClosed]
variable (x : Car B L I α β) (d : x.Seat N)

/-- Valid using tight memory in the generic category. -/
structure Safe : Prop where
  tight : ∀ l j, Tight (generic B.ground) (x.P.g.ports d.src) (x.Q.g.ports d.tgt) (x.f l j)
  scores : d.format.LocalSum d.score

namespace Safe
variable {x d}

theorem valid (h : Safe x d) : x.Valid d :=
  ⟨fun l j => (h.tight l j).big, h.scores⟩

theorem trim [Finite I] (h : Safe x d) : Trim h.valid.play :=
  fun l => Tight.stamped _ _ (h.tight l)

end Safe

variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

/-- Valid using tight memory at this prime. -/
structure SafeAt (p : Nat.Primes) : Prop where
  tight : ∀ l j, Tight (prime B p) ((x.Pg p).ports d.src) ((x.Qg p).ports d.tgt) (x.spec p l j)
  scores : d.format.LocalSum d.score

variable {x d} {p : Nat.Primes}

theorem Safe.spec (h : Safe x d) (p : Nat.Primes) : SafeAt x d p :=
  ⟨fun l j => (h.tight l j).spec (post B p), h.scores⟩

namespace SafeAt

theorem valid (h : SafeAt x d p) : x.ValidAt p d :=
  ⟨fun l j => (h.tight l j).big, h.scores⟩

theorem up (h : SafeAt x d p) (t : ℝ) : SafeAt x (x.up d t) p :=
  ⟨fun l j => (h.tight l j).retime (r := (· + t)) (fun _ _ e => add_le_add_left e _),
    h.scores.map _⟩

theorem scale (h : SafeAt x d p) {t : ℝ} (ht : 0 ≤ t) : SafeAt x (x.scale d t) p :=
  ⟨fun l j => (h.tight l j).retime (r := (t * ·)) (fun _ _ e => mul_le_mul_of_nonneg_left e ht),
    (h.scores.mul t).map _⟩

theorem stamped (h : SafeAt x d p) (l j) :
    Tight (prime B p) ((x.Pg p).ports d.src) ((x.Qg p).ports d.tgt)
      (atPlace (post B p) (x.print l j)) := by
  erw [x.P.show_print]
  exact Tight.stamped _ _ (h.tight l) _

end SafeAt

variable [Nontrivial N] [Literal.BridgeTheorem] [Finite L] [Finite I]
variable {X : Roster B N} (T : Station X)

/-- Skinny version of `localTag`. -/
def tag (x : Car B L I α β) (d : x.Seat N) (p : Nat.Primes) (i : X.world p) :=
  token (data T p i) (A := (x.Pg p).ports d.src) (D := (x.Qg p).ports d.tgt)
    x.P.bounded x.Q.bounded d.framed d.charge
    (fun l j => atPlace (post B p) (x.print l j))

theorem match_tag (h : SafeAt x d p) (i : X.world p) :
    ((stage T).web p i).Match (tag T x d p i) (x.localTag X p i d) :=
  match_token (data T p i) _ _ _ _ _
    ((Flex.sites_score _ _).prod (h.scores.prod (Flex.sites_score _ _).neg)) h.stamped

theorem vert_tag (h : SafeAt x d p) (t : ℝ) (i : X.world p) :
    (data T p i).D.vert t (tag T x d p i) = tag T x (x.up d t) p i :=
  reflect_eq ((match_tag T h i).vert t) (match_tag T (h.up t) i) (Car.vert_localTag _ _ _ h.valid)

theorem render_tag (h : Safe x d) (i : X.world p) :
    render T h.valid.play p i = tag T x d p i := rfl

theorem play_tag (h : Safe x d) {t : ℝ} (ht : 0 ≤ t) (i : X.world p) :
    play T h.valid.play t p i = tag T x (x.scale d t) p i :=
  reflect_eq ((tracks T h.trim).2 t ht p i) (match_tag T ((h.spec p).scale ht) i)
    (Car.scale_localTag T t h.valid p i)

/-- The skinny tag is exactly the skinny token with shifted ports.
Use `legal_small` and `Tight.shifted` too for its Legal. -/
theorem tag_shift [Arith.Compatible B.R]
    (h : SafeAt x d p) (i : X.world p)
    {P Q}
    (hp : Piles.Fitting (X.localD p i).toPrice Bundle.BoundedSlopes P d.inp)
    (hq : Piles.Fitting (X.localD p i).toPrice Bundle.BoundedSlopes Q d.out) :
    tag T x d p i =
      token (data T p i) (A := P.ports d.src) (D := Q.ports d.tgt)
        (fun j => (hp j).obj) (fun j => (hq j).obj) d.format d.score
        (fun l => switch (x.Pg p) (x.Qg p) P Q (x.spec p l)) :=
  reflect_eq (match_tag T h i)
    (match_token (data T p i) _ _ _ _ _ h.scores (fun l j =>
      Tight.shifted (fun j => (hp j).obj) (fun j => (hq j).obj) (h.tight l j)))
    (Car.at_shift h.valid X i hp hq).2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny
