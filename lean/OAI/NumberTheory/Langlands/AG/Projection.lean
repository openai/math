module

public import OAI.NumberTheory.Langlands.AG.GPush
public import OAI.NumberTheory.Langlands.AG.Cap

/-!
# Weak-perfect projection formula

Interface. Arbitrary separated finite type schemes over a field.
-/

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space WK
variable (k : Type) [Field k]

class CapProjAPI : Prop where
  cap_push {X Y : Space k} [FTSep X] [FTSep Y] {f : X ⟶ Y}
    {s t u : Set X.Pt} {s' t' u' : Set Y.Pt}
    (hf : Proper f) (hs : ptMap f ⁻¹' s' ⊆ s)
    (ht : Set.MapsTo (ptMap f) t t') (hu : Set.MapsTo (ptMap f) u u')
    (h : s ∩ t ⊆ u) (h' : s' ∩ t' ⊆ u') (x : WK s') (y : G t) :
    cap h' x (G.push f t t' y) = G.push f u u' (cap h (pull f hs x) y)

namespace WK
export CapProjAPI (cap_push)
end WK

end OAI.NumberTheory.Langlands.AG
