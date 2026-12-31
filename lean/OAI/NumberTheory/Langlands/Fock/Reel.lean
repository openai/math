module

public import OAI.NumberTheory.Langlands.HeartDef
public import OAI.NumberTheory.Langlands.Price.MassDef
public import OAI.NumberTheory.Langlands.IsCharge
public import OAI.NumberTheory.Langlands.BiAF

/-!
# Reels

Interface for the passive-on-active action needed by width, before passing to
a heart. One reel for each operation label.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock

open CategoryTheory
open scoped Ac

variable (E : Ac.{0}) (S : TriCat.{0})

structure Reel where
  obj : E → S → S
  map : ∀ {e e' X X'}, Mor e e' → (X ⟶ X') → (obj e X ⟶ obj e' X')
  map_id : ∀ e X, map (aid e) (𝟙 X) = 𝟙 _
  map_comp : ∀ {e e' e'' X X' X''} (f : Mor e e') (f' : Mor e' e'')
      (g : X ⟶ X') (g' : X' ⟶ X''),
    map (f ≫ₐ f') (g ≫ g') = map f g ≫ map f' g'
  add_map : ∀ {e e' X X'} (f f' : Mor e e') (g : X ⟶ X'),
    map (f + f') g = map f g + map f' g
  map_add : ∀ {e e' X X'} (f : Mor e e') (g g' : X ⟶ X'),
    map f (g + g') = map f g + map f g'

namespace Reel

variable {E S} (A : Reel E S) (P : Price S)

instance : CoeFun (Reel E S) (fun _ => E → S → S) := ⟨obj⟩

@[instance_reducible] def left (e : E) : S ⥤ S where
  obj := A e
  map g := A.map (aid e) g
  map_id := A.map_id _
  map_comp g g' := by rw [← A.map_comp, Mor.aid_seq]

structure Preserves : Prop where
  high (e) {p X} : P.High p X → P.High p (A e X)
  low (e) {p X} : P.Low p X → P.Low p (A e X)

structure Projects (r : E → ℝ) : Prop extends A.Preserves P where
  exact (e) : TriCat.Exact (A.left e)
  charge (e X) : P.Z (A e X) = (r e : ℂ) * P.Z X
  mass (e X) : P.mass (A e X) = r e * P.mass X

noncomputable def heart (h : A.Preserves P) (p : ℝ) :
    BiAF E (P.heart p) (P.heart p) where
  obj e X := ⟨A e X.1, h.high e X.2.1, h.low e X.2.2⟩
  map f g := .heart (A.map f g.unheart)
  map_aid e X := A.map_id e X.1
  map_seq f f' g g' := A.map_comp f f' g.unheart g'.unheart
  add_map f f' g := A.add_map f f' g.unheart
  map_add f g g' := A.map_add f g.unheart g'.unheart

end Reel

variable {E S} {Λ : Type}

/-- Good real charge for a reel family. -/
structure GoodReading (r : E → ℝ) (A : Λ → Reel E S)
    (P : Price S) (f : S → ℝ) (k : ℝ) : Prop where
  nonneg : 0 ≤ k
  add : IsCharge f
  bound (X) : |f X| ≤ k * P.mass X
  scale (l e X) : f (A l e X) = r e * f X

end OAI.NumberTheory.Langlands.Fock
