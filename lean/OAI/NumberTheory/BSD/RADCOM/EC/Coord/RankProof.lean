module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.API
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Higher
import OAI.NumberTheory.BSD.RADCOM.EC.H.Zero
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Has
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Rename
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const

/-!
# Section dimensions by restricting support
-/

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG

private noncomputable def sectsRestr (E : Curve)
    {F : Type} [Field F] [E.Smooth F] (I : OptI F)
    {ι : Type} (c : ι → Color) {W : HMat ι} {s : Finset ι} (h : W.On s) :
    (E.width I (c ∘ ((↑) : s → ι)) (W.restr s)).sects ≃ₗ[F]
      (E.width I c W).sects := by
  rw [← E.width_restr_of_on I c h]
  exact LinearEquiv.ofBijective _ (E.axes_Γpull_bijective c Subtype.val_injective _)

public theorem widthRank [CubeLaw] [RR] [Cohigher] : WidthRank where
  finite E {F} _ _ I {ι} c W := by
    obtain ⟨s,hs⟩ := W.exists_on
    refine (Module.Finite.equiv_iff (E.sectsRestr I c hs)).mp ?_
    have := RR.projective E F (c ∘ ((↑) : s → ι))
    exact Line.GoodBaseChange.finite_sects (Cohigher.field _)
  finrank E {_} _ _ I {_ c _ s} h hs hp := by
    rw [← (E.sectsRestr I c hs).finrank_eq]
    exact (E.hasWidth I (h.restr s)).finrank_sects hp.restr

end OAI.NumberTheory.BSD.RADCOM.Curve
