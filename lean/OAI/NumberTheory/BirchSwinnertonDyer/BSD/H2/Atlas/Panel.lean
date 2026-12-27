module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Show

/-!
# Height and comparison interface for the rectangular Slot calculations

`Panel`: the effects satisfy a per-rank height criterion (when paid on each level),
and a comparison criterion by wide scores. Use **emitter** orientation throughout.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory OrderDual

namespace BSD.H2.Atlas
open SharedCat P2 P2.Primary

variable {L : Type*} [Category* L] [Preadditive L] {V : Type} {wt : V → ℝ}
variable (A : Atlas L wt)

abbrev Emit (X : L) := (A.gen.Cut X)ᵒᵈ
abbrev LocalEmit (v : V) (t : ℝ) (X : L) := ((A.loc v t).Cut X)ᵒᵈ

variable {X Y : L}

def reduce (v : V) (t : ℝ) (y : A.Emit X) : A.LocalEmit v t X :=
  toDual (A.red v t y.ofDual)

def carry (a : X ⟶ Y) (y : A.Emit Y) : A.Emit X :=
  toDual (A.gen.pull a y.ofDual)

def travel (v : V) (t : ℝ) (a : X ⟶ Y) (y : A.LocalEmit v t Y) : A.LocalEmit v t X :=
  toDual ((A.loc v t).pull a y.ofDual)

/-- Score in [0,1] with nonnegative unit height bound on all strict levels. -/
structure Rate (f : Score (A.Emit X)) (C : ℝ) : Prop where
  nn : 0 ≤ C
  nonneg : 0 ≤ f
  le : f ≤ Score.const 1
  bound (s : ℝ) (hs : 0 ≤ s) : A.ht (f.strict s).ofDual ≤ ENNReal.ofReal (size (f.strict s) * C)

structure Over (a : X ⟶ Y) (f : Score (A.Emit X)) (g : Score (A.Emit Y)) : Prop where
  small : ∃ C, A.Rate f C
  large : ∃ C, A.Rate g C
  carries (s : ℝ) (hs : 0 ≤ s) : A.carry a (g.strict s) ≤ f.strict s
  equal (s : ℝ) (hs : 0 ≤ s) : size (f.strict s) = size (g.strict s)

/-- Comparison criterion in `Y`, meant to be a wider tape. The two scores
coincide locally at duration α upstairs, by level inclusions; the carrier
controls how much is lost moving downstairs to `X`. -/
structure Relay (v : V) (α η : ℝ)
    (a : X ⟶ Y) (f g : Score (A.Emit X)) (f' g' : Score (A.Emit Y)) (y : A.Emit Y) : Prop where
  left : A.Over a f f'
  right : A.Over a g g'
  pos : 0 < size (⊤ : A.Emit X)
  dur : 0 < α
  nn : 0 ≤ η
  equal (s : ℝ) (hs : 0 ≤ s) : size (f'.strict s) = size (g'.strict s)
  compare (s t : ℝ) (ht : 0 ≤ t) (hts : t < s) (hs : s ≤ 1) :
    A.reduce v (α * (s - t)) (f'.strict s) ≤ A.reduce v (α * (s - t)) (g'.strict t)
  carrier : f'.strict 0 ≤ y
  deficit :
    4 * (α * size y - size (A.travel v α a (A.reduce v α y))) ≤
      size (⊤ : A.Emit X) * α * η ^ 2

structure Panel (j : V → ℝ) (e : Effects (A.Emit X) V) : Prop where
  weight (v : V) : e.weight v = wt v
  jump (v : V) : e.jump v = j v
  cheap {f C} : A.Rate f C → e.cheap f C
  similar {v α η} {Y : L} {a : X ⟶ Y} {f g f' g' y} :
    A.Relay v α η a f g f' g' y → e.similar f g v α η

end BSD.H2.Atlas

end OAI.NumberTheory.BirchSwinnertonDyer
