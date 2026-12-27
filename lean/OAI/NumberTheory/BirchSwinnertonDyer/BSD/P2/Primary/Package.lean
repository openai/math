module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Stencil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Factorial.Factorial

/-!
# Combining claims about worlds

See `Addenda.Package`.

We need the rectangular calculations of H in the *same worlds*
in which the search/restriction criterion of H applies with
the local transfer rider. Spell out all these ingredients as
one proposition (for a particular `Addenda`). In the conclusion
we don't need uniform choices of worlds themselves; we *do* need
uniform tariffs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {σ : Scale} {F : Level}

abbrev World.Display (w : World σ F) (c : Coords σ) (W : ℝ) :=
  Effects (Subobject (w.tape c W))ᵒᵈ (FPlace F)

structure World.Displays (w : World σ F) (r : Option Level → ℝ) (k : ℕ)
    {c : Coords σ} {W : ℝ} (e : w.Display c W) : Prop where
  weight (v) : e.weight v = F.mass (.finite v)
  jump (v) : e.jump v = logPeriod v.p
  stencil {ι : Type} [Fintype ι] {l : Loom ι c} (hl : l.Good F) :
    ∃ g, l.Thread r k w W e g

/-- Parameters expressing more structure downstream. -/
structure Addenda where
  /-- Local tests available at a world. -/
  tests : (r : Option Level → ℝ) → ∀ {σ F}, World σ F → Coords σ → ℝ → Prop
  /-- Additional properties of transport. -/
  support : ∀ {σ : ℕ → Scale} {F : ℕ → Level}
    (w : ∀ n, World (σ n) (F n)) (c : ∀ n, Coords (σ n)) (W : ℝ),
    Rider (fun n ↦ Subobject ((w n).tape (c n) W))


/-- Arguments use only these scales. -/
def Fitted (σ : Scale) :=
  ∃ (u : Factorial) (d : ℕ) (c : ℚ), 0 < d ∧ 0 < c ∧ σ = u.scale d c

namespace Addenda

variable (a : Addenda)

/-- Claims packaged at a given width, with specified tariff. -/
def At (r : Option Level → ℝ) (W : ℝ) :=
  ∃ k : ℕ, ∀ (σ : ℕ → Scale) (F : ℕ → Level) (c : ∀ n, Coords (σ n)),
    (∀ n, Fitted (σ n)) → Tendsto F atTop atTop →
    (∀ n, cap (F n) (c n) = 1) →
    ∃ (w : ∀ n, World (σ n) (F n)) (e : ∀ n, (w n).Display (c n) W),
      (∀ n, (w n).Good ∧ (w n).Displays r k (e n) ∧ a.tests r (w n) (c n) W) ∧
      Criterion W e (a.support w c W)

def Package := ∃ r, 0 ≤ r ∧ ∀ N : ℕ, 0 < N → a.At r N

end Addenda

end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
