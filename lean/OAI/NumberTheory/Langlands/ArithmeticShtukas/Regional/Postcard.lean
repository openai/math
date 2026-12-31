module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Clip
public import OAI.NumberTheory.Langlands.WireSys.Crystal

/-!
# Ricochet through physical routes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Stereo WireSys Filter

variable {B : Backdrop}
variable {I J I' J' : Type} {U : UFrame I} {V : UFrame J}
variable {U' : UFrame I'} {V' : UFrame J'}
variable {X : I → WireSys B.N} {Y : J → WireSys B.N}
variable {b : U.Branch V} {b' : U'.Branch V'}
variable {f : I' → I} {g : J' → J}

lemma postcard (r : ∀ i j, (X i).Spec (Y j)) (h : b.Bridges b' f g) :
    Ricochet (B := B) b (fun i => facet (b.over i) (r i)) f g b'
      (fun i => facet (b'.over i) (fun j => r (f i) (g j))) where
  bridges := h
  rel := by
    refine .of_forall fun i => ?_
    intro _ _ _ r
    exact Tendsto.comp r (h.traces i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
