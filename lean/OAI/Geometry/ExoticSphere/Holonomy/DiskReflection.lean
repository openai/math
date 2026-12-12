import OAI.Geometry.ExoticSphere.Holonomy.ReflectedContexts
import OAI.Geometry.ExoticSphere.Holonomy.TransportedStrands
import OAI.RepresentationTheory.MixedTensor.Permutations

/-!
Vertical reflection relates the two orientations of a disk word and is compatible with phase
erasure.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Skein.EnhancedSewing AnnularWords OAI.RepresentationTheory.Algebraic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000
set_option genInjectivity false

/-! The disk vertical reflection. -/

abbrev reflectOnDisk (R : PhasedCategories) (h : PhaseMode) :=
  R.emptyBoundaryOps.one h _ _ (into disk disk diskReflection.reflection)

variable {h : PhaseMode}

theorem RealizesWord.reflect {w : Word h}
    {p : Fin w.n → disk.surface.X} {x : PhasedTangle (nil h disk.cylinder)}
    (P : RealizesWord disk w p x) (R : PhasedCategories) :
    RealizesWord disk (dual w) (diskReflection.reflection.base ∘ p) ((reflectOnDisk R h).obj x) :=
  P.transport_along_embedding diskReflection.reflection R (Equiv.refl _) (fun _ => rfl)
    (fun _ => by rw [diskReflection.flip, Bool.true_xor]; rfl)

variable {R : PhasedCategories}

theorem StrandRepresentation.intertwines_zoom {F : ProductChart} (l : StrandRepresentation F R h)
    {u v : Word h} {p q x y}
    (P : RealizesWord F u p x) (Q : RealizesWord F v q y) (f) :
    Intertwines u v (l.matrix P Q f) :=
  l.intertwines (i := P.framedWord) (j := Q.framedWord) f

structure ReflectionRule (l : StrandRepresentation disk R .lifted) where
  reflection : RepresentationTheory.MixedTensor.Contractions.TensorAutomorphism
  involutive : reflection.Involutive
  matrix_reflect {u v : Word .lifted} {p q x y}
      (P : RealizesWord disk u p x) (Q : RealizesWord disk v q y) (f) :
    l.matrix (P.reflect R) (Q.reflect R)
        ((R.one (reflectOnDisk R .lifted)).mapCohomology f) =
      reflection.transform (l.matrix P Q f) (l.intertwines_zoom P Q f)

theorem RealizesWord.forgetPhase {F : ProductChart} {w : Word h} {p x}
    (P : RealizesWord F w p x) :
    RealizesWord F w.erase p x.forget :=
  let c := P.choose
  ⟨c,
   ⟨P.choose_spec.1.inj, P.choose_spec.1.hit, P.choose_spec.1.sign⟩,
   P.choose_spec.2⟩

variable {b : CylinderOps} {D : ∀ h, AnnularModelAt R b models h} {l : ∀ h, WireTransport R h}

structure CompatibleErasure (B : ∀ h, DiskModelReader (l h) (D h)) (d : PhaseErasure R) : Prop where
  word_compatibility (w : Word .lifted) :
    ((D .lifted).words.obj w).forget = (D .bare).words.obj w.erase
  pts (w : Word .lifted) : (B .bare).points w.erase = (B .lifted).points w
  matrix_erase {u v : Word .lifted} {p q x y}
      (P : RealizesWord disk u p x) (Q : RealizesWord disk v q y) (f) :
    (B .bare).matrix P.forgetPhase Q.forgetPhase ((d.erase (nil .lifted disk.cylinder)).mapCohomology (x := x) (y := y) f) =
      (B .lifted).matrix P Q f

structure DiskComparisons (l : ∀ h, WireTransport R h) (d : PhaseErasure R) where
  constraints : CylinderOps
  diskModels : ∀ h, AnnularModelAt R constraints models h
  readers : ∀ h, DiskModelReader (l h) (diskModels h)
  compatibleErasure : CompatibleErasure readers d
  reversal : ReflectionRule (readers .lifted).toStrandRepresentation

end Holonomy

end

end OAI.Geometry.ExoticSphere
