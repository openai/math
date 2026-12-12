module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Level
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Lattice.Small
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Index
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.DigitPair

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Band
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

abbrev regionWire (J : Region) (i : OAI.NumberTheory.Transcendence.Groups.FI) := DigitWindows.PairedData.stereo i.α J

@[implicit_reducible] def wire [M : World] (J : Band) (i : Ix) : Wire := ☆(regionWire J i)

open scoped Alphabet

class BandWireKit (M : World) [Arith M] : Prop extends LevelKit M where
  toSmallKit : SmallKit M
  iw : IndexWorld M
  cast_eq (n : ★ ℕ) : ncast (ncast n : ★ ℕ) = (n : ★ ℝ)
  rank (J : Band) (i : Ix) : (J.wire i).rank ≤ 2 * i.card
  cost (J : Band) (i : Ix) : (J.wire i).cost = 2 * (i.card : ★ ℝ) *
    (digitCost J.hi - digitCost J.lo)

theorem BandWireKit.event : ∀ᵂ M, BandWireKit M := by
  eventually M =>
  refine' { toLevelKit := ‡LevelKit.event, toSmallKit := ‡SmallKit.event, .. }
  · exact ‡IndexWorld.event
  all_goals transfer
  · intro n; simp
  · intro J i
    let D : CyclicCoordinates (i.α × Bool → Word J) := ⟨i.α × Bool,fun _ => J.len,.refl _⟩
    simpa [CyclicCoordinates.size,D,Nat.card_eq_fintype_card,Nat.mul_comm] using D.rank_le_size
  · intro J i
    refine (width_all (ι:=i.α × Bool) J).trans ?_
    have : (J.len : ℝ) = (J.hi:ℝ) - J.lo := by exact_mod_cast J.len_int
    rw [this]
    simp [Nat.card_eq_fintype_card,show Digit.val = 2 by rfl]
    ring

attribute [instance] BandWireKit.iw BandWireKit.toSmallKit

variable [M : World] [Arith M] [BandWireKit M] {ρ : ★ ℝ}

theorem rank_standard (J : Band) (i : Ix) [Finite i.E] : Standard (J.wire i).rank :=
  ((show Standard 2 from ⟨2,rfl⟩).mul i.standard).of_le (BandWireKit.rank J i)

theorem card_cast (i : Ix) [Finite i.E] : (Nat.card i.E : ★ ℝ) = (i.card : ★ ℝ) := by
  have h : (Nat.card i.E : ★ ℕ) = i.card := by
    simpa [Nat.card_eq_fintype_card] using IndexWorld.card i
  rw [← h]
  exact (BandWireKit.cast_eq _).symm

theorem mass (J : Band) (i : Ix) [Finite i.E] :
    (J.wire i).mass ρ = 2 * Nat.card i.E * (J.right ρ - J.left ρ) := by
  rw [Wire.mass,BandWireKit.cost,← card_cast,left,right,level_apply,level_apply,
    ← map_sub, mul_assoc, mul_assoc]
  simp only [two_mul, map_add, ← nsmul_eq_mul, map_nsmul]

theorem Bounded.narrow {J : Band} (h : J.Bounded ρ) (i : Ix) [Finite i.E] :
    (J.wire i).Narrow ρ := by
  rw [Wire.Narrow,mass]
  exact ((Limited.ofNat 2).mul (Limited.natCast _)).mul (h.2.sub h.1)

theorem Bounded.small {J : Band} (h : J.Bounded ρ) (i : Ix) [Finite i.E] :
    (J.wire i).Small ρ :=
  ⟨h.narrow i,rank_standard J i⟩

end OAI.AlgebraicGeometry.ZilberPink.Grid.Band
