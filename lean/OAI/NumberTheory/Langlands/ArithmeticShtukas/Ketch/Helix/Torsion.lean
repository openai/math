module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Deck

/-!
# Applying the response formula through a composite helix
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory DG LatticeModifications Emission PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J L : Type}

variable {E : Costumer K} {S : Theme I} {T : Theme J} {R : Theme L}
variable {U : UFrame I} {V : UFrame J} {W : UFrame L}

variable {x : Deck E S U} {y : Deck E T V} {z : Deck E R W}
variable {b : U.Branch V} {b' : V.Branch W}

namespace Helix

/-- If the first leg delivers requests `a j` varying with the intermediate
year, and we have a uniform response formula at each year (for a fixed
request), then we can compose and use the formula with varying request. -/
lemma trans_answer {X} {A : Type} (req : ∀ j, A → (y.sys j).pred X)
    (ans : ∀ l, A → (z.sys l).pred X)
    {k : Helix x b y} {f : Helix y b' z}
    {i} {p} (a : J → A)
    (hp : (k.twist i).rel p fun j => req j (a j))
    (hf : ∀ᶠ j in (b.over i).f, (f.twist j).Valid (b'.over j) ∧
      ∀ a, (f.twist j).rel (req j a) (fun l => ans l a)) :
    ((k.trans f).twist i).rel p (fun l => ans l (a (b'.base l))) := by
  refine WireSys.Junction.rel_branch (b'.intoAfter _) hp ?_
  filter_upwards [hf] with j hj
  exact hj.1.congr (hj.2 (a j)) ((b'.back j).mono fun l hl => congrArg (ans l ∘ a) hl.symm)

end Helix

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
