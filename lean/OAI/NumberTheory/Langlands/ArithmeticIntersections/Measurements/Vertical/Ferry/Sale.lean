module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Install
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Extension

/-!
# Ferry: pinned literal transactions for states
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L M : Type}

/-- Residual sleeve: arbitrary gates; one-off requests, optionally required
to include 1 at score zero (`o = true`). -/
inductive Extra (o : Bool) (A : Osc p L) : Stamp s p N L → Prop
  | rack (r : Rack s p L) (h : r.Legal A) :
      Extra o A (gears r)
  | request (x : Book N) (a : Tray s p L) (t : ℝ) (h : ∀ i, Fits A t (a.val i))
      (point : o = true → ∃ i, a.score i = 0 ∧ a.val i = 1) :
      Extra o A (a.stamp x)
  | pair {T U} (h : Extra o A T) (k : Extra o A U) : Extra o A (T.pair U)

/-- Literal sale with pinned sleeve (including one-offs) and additive
normalization. Allow gates too for generality. -/
structure Sale (o : Bool) (s : Scale) (p : ℕ) [Fact p.Prime] (N L : Type) where
  page : Page s p N L
  good : page.Good
  pin : Stamp s p N L
  extra : Extra o page.osc pin
  norm : ℝ

abbrev Sale.kit (S : Sale o s p N L) (f : Frame s) : Kit s p N L :=
  S.page.kit f

variable [Finite L] (c : LocalScene p N) (S : Sale o c.s p N L)

/-- Price behavior of standalone sale. -/
def landed : Probe c.D.data L :=
  (bill c (S.kit c.frame) S.pin).shift S.norm

/-- Comparing probes after sale, in all contexts. In these contexts the
oscillator kit can have been extended (labels pulled back first); we use
*any* legitimate residual sleeve, besides the arbitrary passive testing
implicit in probe order. Sale normalization isn't needed here. -/
def Compares (z x : Probe c.D.data L) (d : ℝ) : Prop :=
  ∀ ⦃M : Type⦄ [Finite M] (g : M → L) ⦃H : Kit c.s p N M⦄,
    H.Good → ((S.kit c.frame).pull g).Sub H → Paginated c.frame H.osc H.stock →
    ∀ ⦃U : Stamp c.s p N M⦄, Extra o H.osc U →
    let r := bill c H ((S.pin.pull g).pair U)
    r * z.pull g ≤ (r * x.pull g).shift d

abbrev Absorbs (z : Probe c.D.data L) (d : ℝ) : Prop :=
  Compares c S z 1 d

/-- State transaction up to tolerance: standalone close, and cheap to
buy the state after sale. -/
structure Carries (x : State c.D.data L) (ε : ℝ) : Prop where
  upper : landed c S ≤ x.val.shift ε
  lower : x.val ≤ (landed c S).shift ε
  absorbs : Absorbs c S x.val ε

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
