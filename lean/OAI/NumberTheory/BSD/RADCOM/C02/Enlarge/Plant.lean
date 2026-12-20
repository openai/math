module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Fixed
public import OAI.NumberTheory.BSD.RADCOM.C02.SepMetric

/-! Apply separation success to closed spaces of fixed tensors. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR C02 Mark

variable {F : Frame} [Copies F] {S : Signals F}
  {τ : Type} {σ : Type 1}

variable {r : σ → Meter S τ}

/-- Seed register. -/
abbrev leaf (F : Frame) [Copies F] (D : τ → Slots) (t : τ) : Mark.frame F τ :=
  D t ▤ (F.unit ⌢ₘ Layout.one t)

/-- Bounded distance from a padded base cue, fixed at every nonnegative time. -/
def Literal (k : Fixed r) {X} (z : ℝ → Family r X) : Prop :=
  ∃ m : Cue X.1,
    (∀ t : ℝ, 0 ≤ t → k.has (fun a => pad X.2 (m.run (base (r a).W) t))) ∧
    ∀ a, ∃ C, ∀ t : ℝ, 0 ≤ t →
      dist (z t a) (pad X.2 (m.run (base (r a).W) t)) ≤ C

/-- Displacement, in the loose web. -/
def looseDispl {W : Web (Mark.frame F τ)} [LooseData W]
    {X} {d : ℕ} [NeZero d] (x : W (Sep.slots d ▤ X))
    (n : ℕ) [NeZero n] (g : Sep.Mixer n d) : ℝ :=
  let v := (looseCell W X).stack (Sep.slots n) (Sep.slots d) (fun _ => x)
  dist v (lmix ((Sep.slots n).prod (Sep.slots d)) g v)

structure Sprout (k : Fixed r) (q : Sep.Request) {X} (y : Family r X) where
  names : Slots
  z : names → ℝ → Family r (Sep.slots q.D ▤ X)
  zero (i a) : z i 0 a = lstk (Sep.slots q.D) (fun _ => y a)
  fixed (i t) : k.has (z i t)
  ray (i a) : IsRay (fun t => z i t a)
  bound (i a) (t : ℝ) (_ : 0 ≤ t) :
    shift (z i 0 a) (-20*t) ≤ z i t a ∧ z i t a ≤ shift (z i 0 a) (20*t)
  literal (i) : Literal k (z i)
  separates (a) (t : ℝ) (_ : 0 < t) (_ : t ≤ 1) :
    let x := Finset.univ.sup' Finset.univ_nonempty (fun i => z i t a)
    Sep.Meets q (fun n _ g => looseDispl x n g / t)

structure Plant (k : Fixed r) (D₀ : ℕ → ℕ) (req : τ → Sep.Request) where
  D : τ → Slots
  seed (t : τ) : Family r (leaf F D t)
  fixed (t) : k.has (seed t)
  capped (t a) : Capped (seed t a)
  sprout (t : τ) (h : D₀ (req t).p ≤ (req t).D) : Sprout k (req t) (seed t)

class Planting : Prop where
  plant {F : Frame} [Copies F] [Full F] {S : Signals F}
      {τ : Type} {α : τ → Type} [∀ t, Fintype (α t)] {σ : Type 1} [Nonempty σ]
      {D₀ : ℕ → ℕ} {req : τ → Sep.Request} {r : σ → Meter S τ}
      {pt : ∀ a, Paint (r a).W α} {k : Fixed r} :
    Ready D₀ req r pt → k.Supports pt → Nonempty (Plant k D₀ req)

end OAI.NumberTheory.BSD.RADCOM.Enlarge
