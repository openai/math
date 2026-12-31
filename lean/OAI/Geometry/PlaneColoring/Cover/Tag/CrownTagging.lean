module

public import OAI.Geometry.PlaneColoring.PipesDefinitions

/-!
# Tagging crowns

A tagging chooses the wide diagonal at each crown. The tagging conditions are stated without
reference to a frame so they can be used directly after the finite classification.
-/

@[expose] public section

noncomputable section
namespace OAI.Geometry.PlaneColoring.Cover.Tag

open Pipes

variable {H : Cover} (s : Score H)

/-- The other, narrow diagonal, if r is the tag at x. -/
abbrev other (H : Cover) (x : ℂ) (r : Palette) := H.M x \ r

/-- The narrow-diagonal switch. -/
def Tip (x : ℂ) (r : Palette) (a : Ang) : Prop :=
  (∃ b, s.letter x a b = other H x r) ∧
    s.letter x a false ≠ s.letter x a true

/-- Narrow. -/
structure N (x y : ℂ) (r r' : Palette) (a : Ang) : Prop where
  t : Tip s x r a
  t' : Tip s y r' (a + 3)
  left : other H x r ⊆ H.M y
  right : other H y r' ⊆ H.M x
  meet : (other H x r ∩ other H y r').card = 1

/-- Wide. -/
structure W (x y : ℂ) (r r' : Palette) (a : Ang) : Prop where
  t : ¬Tip s x r a
  t' : ¬Tip s y r' (a + 3)
  left : r ⊆ H.M y
  right : r' ⊆ H.M x
  meet : (r ∩ r').card = 1
  card : (H.M x ∩ H.M y).card = 3

/-- Crystal with shaft x. -/
structure C (x y : ℂ) (r r' : Palette) (a : Ang) : Prop where
  t : ¬Tip s x r a
  t' : ¬Tip s y r' (a + 3)
  shared : other H x r = r'
  j : (H.M x)ᶜ = other H y r'
  j' : r = (H.M y)ᶜ
  hot : ∃ b, s.heat x a b
  cold : ¬ ∃ b, s.heat y (a+3) b

/-- Tests involving only one crown's choice of diagonal. -/
structure Local (x : ℂ) (r : Palette) : Prop where
  block : H.Blocker x r
  /-- No active tie sharing the narrow diagonal, except ties of crowns. -/
  to_crown (a : Ang) : s.active x a → other H x r ⊆ H.M (x+dir a) → H.Crown (x+dir a)
  /-- No gap 2 or 10 from a tip to an active D neighbor. -/
  spacing (a b : Ang) :
    s.active x a → Tip s x r a → H.Crown (x+dir a) →
    s.active x b → H.Crown (x+dir b) → dist (x+dir a) (x+dir b) ≠ 1
  /-- Hit obligation per outside color. In either case the target
  palette has the two tagged colors and no other color of the crown. -/
  hit : ∀ i ∉ H.M x, ∃ (a : Ang) (y : ℂ),
    y = x+dir a ∧ s.active x a ∧ H.M x ∩ H.M y = r ∧ i ∈ H.M y ∧
      (¬H.Crown y → H.Live y (insert i r))

structure Valid (w : ℂ → Palette) : Prop where
  four (x : ℂ) : (H.M x).card ≤ 4
  node (x : ℂ) : H.Crown x → Local s x (w x)
  edge (x y : ℂ) (a : Ang) : y = x+dir a → s.active x a → H.Crown x → H.Crown y →
    N s x y (w x) (w y) a ∨ W s x y (w x) (w y) a ∨
      C s x y (w x) (w y) a ∨ C s y x (w y) (w x) (a+3)

class ExistsValid (H : Cover) : Prop where
  witness : ∃ (s : Score H) (w : ℂ → Palette), Valid s w

end OAI.Geometry.PlaneColoring.Cover.Tag
