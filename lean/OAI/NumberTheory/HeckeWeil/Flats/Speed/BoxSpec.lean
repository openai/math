module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Common
public import OAI.NumberTheory.HeckeWeil.Flats.Goal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

variable {c : Scale}
variable (l : Layout c) (f : Focus c)

def Layout.contact (t : Tip c.k) : Point c.k := (l.M : ℝ) • pole t

lemma Layout.contact_norm (t : Tip c.k) : ‖l.contact t‖ = l.M := by
  cases t with | mk a i =>
  cases a <;> simp [contact, pole, norm_smul]

def Layout.portView (A : Type) : View (Point c.k) (Tip c.k → A) :=
  View.pi fun t => View.atom (l.contact t) A

@[oom_inline] abbrev Catalyst := Tip c.k → Bits (l.capacity f)

@[oom_inline] abbrev BoxInput := Call f.b f.v × Catalyst l f

def boxView : View (Point c.k) (BoxInput l f) :=
  (View.atom 0 _).prod (l.portView _)

/-- A score coefficient in a dyadic decomposition of (Tag times catalysts)
has both a price bound at a particular placement and a gated representation.
The latter has quite constrained reliance on Tag calls; there's in particular
an upper bound of room on actually used calls, in a trade-off with price.
We can later truncate using the meters while controlling small and divisible errors. -/
structure Box where
  coeff : BoxScore f → BoxInput l f → ℚ
  total (x) : ∑ s, 2 ^ s.exp.val * coeff s x = x.1.eval * returnRail x.2
  balance (x) : Twin c (boxGuess f) Score.meter (fun s => 2 ^ s.exp.val * coeff s x)
  price (s) : Paid (boxView l f) (coeff s)
    (2 * (l.M : ℝ) * c.k * l.capacity f + 128 * f.hop + toll c * (ticks s.meter : ℝ) -
      s.room.val * (f.hop : ℝ))

  bank : Bank
  small : width bank.α ≤ boxGuess f
  run : BoxScore f × BoxInput l f × bank.α → Finish f.b f.w (Fin (slots c))
  gates : Gates run (boxCost f)
  spec (s x) : coeff s x = ∑ u, weight (run (s, x, u))
  visited (s x u) : weight (run (s, x, u)) ≠ 0 → visits (run (s, x, u)) ≤ s.room.val

def Boxed (c : Scale) : Prop :=
  ∃ l : Layout c, ∀ f : Focus c, Nonempty (Box l f)

class BoxAPI : Prop where
  boxes (k : ℕ) : 2 ≤ k → ¬Euc.Flat (k + 1) → Scale.Large k Boxed

end OAI.NumberTheory.HeckeWeil.Flats.Speed
