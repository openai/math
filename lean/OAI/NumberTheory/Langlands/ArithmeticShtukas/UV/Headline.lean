module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Blueprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Fee
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Headline terms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open Supply Stereo Cuisine Tide PIT Anchor Oasis

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
variable (g : Oasis.Dial l a)

def origin (ρ : ℝ) : Origin l a := ⟨g.n,ρ,g.j,g.w⟩

/-- Defeq Choreo Tune.high on a dial coming from a tune. -/
def level : Strait g.pair := ⟨g.left.val.2,g.right.val.2,g.hi * g.j⟩

/-- Price at an appointed hue schedule. -/
def tariff (fc : Col → S.clock.Color) (x : Qty) : ℝ :=
  S.clock.fee g.pair.face fc g.w g.j (fun i => x i)

lemma price_eq (t : Terrain l (fun _ => a)) (fc : Col → S.clock.Color)
    (hc : ∀ c ∈ g.pair.face, t.colors c = fc c)
    (x : Qty) : g.price t x = tariff g fc x := by
  -- as Choreo.Tune.price_eq_fee
  have e : (g.patch t x).polar =
      S.clock.polar (fun i : g.pair.face => t.colors i) (fun i => (x i : ℝ)) := by
    funext i
    rw [ClockData.polar_apply]
    exact (Finset.sum_attach g.pair.face (fun a => x a * S.clock.len (t.colors a) i)).symm
  have h : (fun i : g.pair.face => t.colors i) = (fun i : g.pair.face => fc i) :=
    funext fun i => hc _ i.2
  rw [Oasis.Dial.price, Link.Patch.volume, e, h]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
