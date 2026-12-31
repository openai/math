module

public import OAI.NumberTheory.Langlands.EN.Motion
public import OAI.NumberTheory.Langlands.EN.SplitDefs

/-!
# Flip criterion for replication

An input on a single geometry. Use at all sites with a common index/filter
and compatibility with height and specialization.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab Filter

variable {K : LabelKit} {G : Geo K} {ι : Type}

/-- A system of flips satisfying the density and splitting criteria.
If a state is fixed by the first-register actions of all sufficiently late
flips, it splits. States fixed by all sufficiently late whole actions are
dense; in some applications, all states. -/
structure Flips (l : Filter ι) (m : ι → Motion G) : Prop where
  lawful (i) : (m i).Lawful
  compatible (i j) : (m i).Compatible (m j)
  involution (i) : m i * m i = 1
  commute (i j) : m i * m j = m j * m i
  dense (A : Lab K) : Dense {x : State G A | ∀ᶠ i in l, (m i).whole x = x}
  split {A B : Lab K} (x : State G (A.prod B)) : (∀ᶠ i in l, (m i).left x = x) → IsSplit x

end OAI.NumberTheory.Langlands.EN
