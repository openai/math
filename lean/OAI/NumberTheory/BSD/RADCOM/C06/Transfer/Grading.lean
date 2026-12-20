module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full
public import OAI.NumberTheory.BSD.RADCOM.Cat.ProjectorDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet

variable {E : Curve}

def other (g : E.dyadic) : E.dyadic := (exists_ne g).choose

lemma other_ne (g : E.dyadic) : other g ≠ g := (exists_ne g).choose_spec

/-- Raw data to describe packets by projector images. -/
abbrev Projections (W : Coh) (E : Curve) :=
  HMat ℕ → Box → ℝ → QRow ℕ → E.dyadic → ℝ → W.G.Arr

variable {W : Coh} {P : GoodSet}

namespace Projections

variable [W.Here] [W.RRegular P]
  (π : Projections W E) (q : PacketRF W P E) (s : Finset ℕ)

/-- The arrows have the right types and images. -/
structure Typed : Prop where
  on {A v} : (WallDom.rat s).Valid A → PacketRow s v → ∀ B w g b,
    π A B w v g b :ₒ q.gS A B w ⟶ q.gS A B w
  im {A v} : (WallDom.rat s).Valid A → PacketRow s v → ∀ B w g b,
    (π A B w v g b).im = q.cut A B w v g b

/-- Prescribed projector to a singleton packet along a complementary one. -/
structure Correct : Prop where
  proj {A v} : (WallDom.rat s).Valid A → PacketRow s v → ∀ B w g b,
    (π A B w v g b).ProjOn (q.gS A B w) (q.cut A B w v g b)
  ker {A v} : (WallDom.rat s).Valid A → PacketRow s v → ∀ B w g b,
    (π A B w v g b).ker = q.cut A B w v (other g) (A.span s v - b)

/-- A wall Hom respecting projections. -/
structure Hom (π' : Projections W E) (q' : PacketRF W P E)
    (f : HMat ℕ → (W.R P).Arr) : Prop where
  wall : q.toWallRep.Hom (.rat s) q'.toWallRep f
  comm {A v} : (WallDom.rat s).Valid A → PacketRow s v → ∀ B w g b,
    (W.gv P (.slot B w)).arr (f A) ⊚ π A B w v g b =
      π' A B w v g b ⊚ (W.gv P (.slot B w)).arr (f A)

end Projections

section

variable [W.Zonal] [W.RRegular P] (q : PacketRF W P E)
  (π : Projections W E) (s : Finset ℕ) (c : ℝ)

/-- Minimal conditions to grade onto outer pieces. -/
structure Rough : Prop where
  nonneg : 0 ≤ c
  wall : q.toWallRep.Typed (.rat s)
  typed : π.Typed q s
  rk {A} : (WallDom.rat s).Valid A → (q.X A).rk = c * (A.restr s).detP

/-- Qualitative target including triangle. -/
structure Sharp : Prop where
  basic : q.Basic s c
  triangle : q.Triangle s
  correct : π.Correct q s

end

/-- In a short exact sequence sharp in the middle and rough on the
outer terms, these are sharp too; grading can only decrease total prices. -/
class Grading : Prop where
  grade {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed]
    {P : GoodSet} [W.RRegular P] {E : Curve} {s : Finset ℕ}
    {q₁ q q₂ : PacketRF W P E} {π₁ π π₂ : Projections W E} {c₁ c₂ : ℝ}
    {f g : HMat ℕ → (W.R P).Arr} :
    (∀ p : Nat.Primes, p ∈ P → E.Good p) →
    π₁.Hom q₁ s π q f →
    π.Hom q s π₂ q₂ g →
    (∀ A, (WallDom.rat s).Valid A → ShortExact (f A) (g A)) →
    Rough q₁ π₁ s c₁ →
    Rough q₂ π₂ s c₂ →
    Sharp q π s (c₁ + c₂) →
    Sharp q₁ π₁ s c₁ ∧ Sharp q₂ π₂ s c₂ ∧
    ∀ r : PRTest E, r.Valid s → q₁.price s r + q₂.price s r ≤ q.price s r

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
