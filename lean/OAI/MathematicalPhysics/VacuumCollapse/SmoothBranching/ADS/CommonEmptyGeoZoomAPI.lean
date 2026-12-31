module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hyp.CommonEmptyGeoHypAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Cylinder frames in the zoom calculus
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

namespace Cal
variable [Zoom]

instance : Circle K := ⟨K.cos, K.sin⟩

theorem cos_zoom : Circle.cos = K.cos := rfl
theorem sin_zoom : Circle.sin = K.sin := rfl
end Cal

namespace Hyp

open Matrix Collar

class ZoomAPI : Prop where
  circleLaw [Zoom] : Cal.CircleLaw K
  val_kUnstereo [Zoom] (x : V4 K) :
    (KESU.unstereo x).2.1 = packQ (spatial x) (Collar.z x)
  frame_kUnstereo [Zoom] (x : V4 K) (i : Fin 4) :
    difZ (fun y => ((KESU.unstereo y).1, (KESU.unstereo y).2.1)) x ((frame x).col i) =
      kEframe i (KESU.unstereo x)

  kEderiv_unstereo [Zoom] {E : Type} [AddCommGroup E] [Module K E] [Prices E]
      [Arcs E] [Cart E] {f : KESU → E} {x : V4 K}
      (hf : HolAt (f ∘ KESU.unstereo) x) (i : Fin 4) :
    kEderiv i f (KESU.unstereo x) =
      difZ (f ∘ KESU.unstereo) x ((frame x).col i)
  D_kUnstereo [Zoom] {E : Type} [AddCommGroup E] [Module K E] [Prices E]
      [Arcs E] [Cart E] {f : KESU → E} {x : V4 K}
      (hf : HolAt (f ∘ KESU.unstereo) x) (i : Fin 4) :
    Cal.D i (f ∘ KESU.unstereo) x =
      ∑ j, coframe x j i • kEderiv j f (KESU.unstereo x)


  mirror_pt_k [Zoom] {y : K} (hy : |y| < 2) {w : Collar.V3 K} (hw : w ⬝ᵥ w = 1)
      (t : K) :
    KESU.mirror (KESU.unstereo (Collar.pt y t w)) =
      KESU.unstereo (Collar.pt (-y) t w)
  mirror_frame_k [Zoom] {y : K} (hy : |y| < 2) {w : Collar.V3 K} (hw : w ⬝ᵥ w = 1)
      (t : K) :
    coframe (Collar.pt (-y) t w) * Collar.frame (-y) w =
      KESU.mirrorRot (KESU.unstereo (Collar.pt y t w)) *
        (coframe (Collar.pt y t w) * Collar.frame y w) *
          diagonal (Collar.put (-1) 1)

  frameRot_inv_k [Zoom] (x : V4 K) : frameRot (-1) x = KESU.mirrorRot (KESU.unstereo x)

  kUnstereo_inversion [Zoom] (x : V4 K) :
    KESU.unstereo (transform 0 (-1) x) = KESU.inversion (KESU.unstereo x)

export ZoomAPI
  (circleLaw val_kUnstereo frame_kUnstereo kEderiv_unstereo D_kUnstereo frameRot_inv_k
   kUnstereo_inversion mirror_pt_k mirror_frame_k)

attribute [instance] ZoomAPI.circleLaw

end Hyp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
