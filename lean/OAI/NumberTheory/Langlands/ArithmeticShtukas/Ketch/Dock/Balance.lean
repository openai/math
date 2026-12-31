module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Reach

/-!
# Single-donor balances and the two-donor step
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory LatticeModifications Supply Emission Rush Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable {E : Costumer L} {σ : Seal.Mode}
variable {G H : Hull g E}

namespace Dock

variable {B : Buoy G} {v : Voyage U V}

section Long

variable (c : Dock (G.deck U) B v) (a : I → Multiplier)

/-- Single-donor statement for the long comparison. -/
def Follows (t : G.Lucre σ) (f : B.Fee σ) : Prop :=
  ∀ ⦃p : Spark g⦄ ⦃i n⦄, p.Short → G.Active p i → c.Touch σ p i n →
    t.read a p i = c.tally f p i n

variable {c a} {p : Spark g} {t t' : G.Lucre σ} {f f' : B.Fee σ}

/-- Across donors: if the two vertical fees agree, the tips agree. -/
theorem horizontal (h : c.Follows a t f) (h' : c.Follows a t' f')
    (hp : p.Short)
    (agree : ∀ ⦃j : G.gov.Pad V⦄, G.Active p j →
      f.read v.d v.ν p p.face j = f'.read v.d v.ν p p.face j)
    {i : G.gov.Pad U} (hi : G.Active p i)
    (enters : ∃ n, c.Touch σ p i n) :
    t.read a p i = t'.read a p i := by
  obtain ⟨n, hn⟩ := enters
  rw [h hp hi hn, h' hp hi hn]
  exact congrArg (c.east σ p i n).pull (agree hn.active)

end Long

section Thin

variable {x : G.Front U} (c : Dock x B v)
variable {J' : Type} {V' : UFrame J'} {b : U.Branch V'}
variable (k : WestPath H x b) (a : J' → Multiplier)

/-- Single-donor statement for the thin comparison. -/
def Shadows (t : H.Lucre σ) (f : B.Fee σ) : Prop :=
  ∀ ⦃p : Spark g⦄ ⦃i n⦄, p.Short → G.Active p i → c.Touch σ p i n → ∀ r : Reach k σ p i,
    r.charge t a = c.tally f p i n

variable {c k a} {p : Spark g} {t t' : H.Lucre σ} {f f' : B.Fee σ}

/-- Across donors: if the two tips agree, so do the vertical fees
*on the image* of the entry. -/
theorem vertical (h : c.Shadows k a t f) (h' : c.Shadows k a t' f')
    (agree : t.Same t')
    (hp : p.Short)
    {i : G.gov.Pad U} (hi : G.Active p i)
    (enters : ∃ n, c.Touch σ p i n)
    (hr : Nonempty (Reach k σ p i)) :
    ∃ n, c.Boards p i n ∧ c.tally f p i n = c.tally f' p i n := by
  obtain ⟨n, hn⟩ := enters
  obtain ⟨r⟩ := hr
  refine ⟨n, hn.boards, ?_⟩
  rw [← h hp hi hn r, ← h' hp hi hn r]
  exact r.eq agree hp a

end Thin

end Dock

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
