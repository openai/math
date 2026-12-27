module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Quiet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Drum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Setting.SeatTrack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Basis

/-!
# Static data from arithmetic

Before twisting by the winding parameter: an arithmetic page on finite
prefix venues; reading center changes on these venues; compatibility
with root phase bins.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open _root_.CategoryTheory CategoryTheory Limits

open Rope P5.Delta

/-- Enough data to extend the arithmetic drum to a ledger. -/
structure ShelfRig (s : Setting) where
  seat : Desk s.k → s.A
  send {B D : Desk s.k} : B ≤ D → (seat B ⟶ seat D)
  deep : Venue s.k → ℕ
  cut (S : Venue s.k) (σ : Set (ℝ → ℝ)) : S.drum ⟶ S.drum

abbrev ShelfRig.ledger {s : Setting} (x : ShelfRig s) : Ledger s.k s.A :=
  { x with
    star := Venue.drum
    admits := Venue.Strike
    turn := Venue.Strike.turn
    often := Venue.Turn.strike
    step := Venue.Strike.beat }

/-- Upper endpoint at stage n. -/
abbrev rim (n : ℕ) : ℝ := ((n : ℤ) + 1 : ℤ)

abbrev runs_s (s : Setting) := s.B.rope s.Y

/-- Agreement of admitted steps with order arrows on prefixes. -/
def ReadsSteps (s : Setting) : Prop :=
  ∀ {a b : Test P₀} (h : a ≤ b) {m n}
    (u : (s.track.place a m).Strike (s.track.place b n)),
    ∃ h₀ : ((runs_s s).arr h).Allows s.p (0 : ℤ) (0 : ℤ),
    ∃ h₁ : ((runs_s s).arr h).Allows s.p (rim m) (rim n),
      (((runs_s s).arr h).band s.p).app h₀ h₁ = (Wallet.bill s.W).map u.beat

/-- The arithmetic page and compatibilities needed. -/
structure Static (s : Setting) where
  rig : ShelfRig s
  page : Page rig.ledger
  compass : ∃ op, Compass s _ (page.rot (Desk.reference s.k) 1) op
  threaded : Threaded page
  integral (a : Test P₀) (n x) :
    ∃ f, (Wallet.add s.W).map f = (rootMark page (s.track.place a n)).cut x
  still {a b} (e : Step P₀ a b) : quiet e → ∀ n,
    ∃ h₀ : ((runs_s s).step e).Allows s.p (0 : ℤ) (0 : ℤ),
    ∃ h₁ : ((runs_s s).step e).Allows s.p (rim n) (rim n),
      Twine ((rootMark page (s.track.place a n)).map (Wallet.bill s.W))
        ((rootMark page (s.track.place b n)).map (Wallet.bill s.W))
        ((((runs_s s).step e).band s.p).app h₀ h₁)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
