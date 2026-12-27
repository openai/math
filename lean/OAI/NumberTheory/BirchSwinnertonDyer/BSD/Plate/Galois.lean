module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.CacheBetti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Hom.GactRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cycl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fuse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.GaloisZip

/-!
# Galois compatibility of purity, trace and duality

For exact transport from a pair of embeddings into the complexes,
and for local Galois actions (near identity and everywhere on the fixer).
With the usual cyclotomic twists.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory Filter Sing
open BSD.Common
open scoped _root_.Topology BSD.Common.Analytic

variable {R k : Type} [CommRing R] [Field k] [IsAlgClosed k]

namespace QP

namespace ClosedCodim

variable {X Y U : QP R} {i : Y ⟶ X} {j : U ⟶ X} {d : ℕ}
variable (h : ClosedCodim i d) (c : Complement i j)
variable (r : R →+* k) (σ τ : k →+* ℂ) (b : R →+* Qbar)
variable (A : Type) [CommRing A] [GalTag A]

public theorem relGal_purity (x) :
    j.relGal A r σ τ (h.purity c (σ.comp r) A x) =
      ((cycl A (swapGal σ τ))⁻¹).val ^ d • h.purity c (τ.comp r) A (Y.gal A r σ τ x) :=
  (galGood r σ τ A).purity h c x

public theorem gal_gysin (x) :
    X.gal A r σ τ (h.gysin (σ.comp r) A x) =
      ((cycl A (swapGal σ τ))⁻¹).val ^ d • h.gysin (τ.comp r) A (Y.gal A r σ τ x) :=
  (galGood r σ τ A).gysin h x

public theorem residue_gal (x) :
    h.residue c (τ.comp r) A (U.gal A r σ τ x) =
      ((cycl A (swapGal σ τ))⁻¹).val ^ d • Y.gal A r σ τ (h.residue c (σ.comp r) A x) :=
  (galGood r σ τ A).residue h c x

public theorem eventually_relGact_purity :
    ∀ᶠ g in seat b, ∀ x, j.relGact b A g (h.purity c (arch b) A x) =
      ((cycl A g)⁻¹).val ^ d • h.purity c (arch b) A (Y.gact b A g x) :=
  (gactGood b A).purity h c

public theorem eventually_gact_gysin :
    ∀ᶠ g in seat b, ∀ x, X.gact b A g (h.gysin (arch b) A x) =
      ((cycl A g)⁻¹).val ^ d • h.gysin (arch b) A (Y.gact b A g x) :=
  (gactGood b A).gysin h

public theorem eventually_residue_gact :
    ∀ᶠ g in seat b, ∀ x, h.residue c (arch b) A (U.gact b A g x) =
      ((cycl A g)⁻¹).val ^ d • Y.gact b A g (h.residue c (arch b) A x) :=
  (gactGood b A).residue h c

end ClosedCodim

variable (X : QP R) {d : ℕ} (p : X.Proj) (h : X.Dim d)
variable (r : R →+* k) (σ τ : k →+* ℂ) (b : R →+* Qbar)
variable (A : Type) [CommRing A] [GalTag A]
include h

public theorem trace_gal (x) :
    X.trace p (τ.comp r) A (X.gal A r σ τ x) =
      ((cycl A (swapGal σ τ))⁻¹).val ^ d * X.trace p (σ.comp r) A x :=
  (galGood r σ τ A).trace p h x

public theorem pd_gal (x y) :
    X.pd p (τ.comp r) A (X.gal A r σ τ x) (X.gal A r σ τ y) =
      ((cycl A (swapGal σ τ))⁻¹).val ^ d * X.pd p (σ.comp r) A x y :=
  (galGood r σ τ A).pd p h x y

public theorem eventually_trace_gact :
    ∀ᶠ g in seat b, ∀ x, X.trace p (arch b) A (X.gact b A g x) =
      ((cycl A g)⁻¹).val ^ d * X.trace p (arch b) A x :=
  (gactGood b A).trace p h

public theorem eventually_pd_gact :
    ∀ᶠ g in seat b, ∀ x y, X.pd p (arch b) A (X.gact b A g x) (X.gact b A g y) =
      ((cycl A g)⁻¹).val ^ d * X.pd p (arch b) A x y :=
  (gactGood b A).pd p h

end QP

namespace SNC
open QP

variable (K : SNC R) [LinearOrder K.D.I] {d : ℕ} (h : K.X.Dim d)
variable (r : R →+* k) (σ τ : k →+* ℂ) (b : R →+* Qbar)
variable (A : Type) [Field A] [GalTag A]
include h

public theorem pd_gal (x y) :
    K.pd (τ.comp r) A (K.cache.gal A r σ τ x) (K.U.gal A r σ τ y) =
      ((cycl A (swapGal σ τ))⁻¹).val ^ d * K.pd (σ.comp r) A x y :=
  (galGood r σ τ A).cachePD K h x y

public theorem eventually_pd_gact :
    ∀ᶠ g in seat b, ∀ x y, K.pd (arch b) A (K.cache.gact b A g x) (K.U.gact b A g y) =
      ((cycl A g)⁻¹).val ^ d * K.pd (arch b) A x y :=
  (gactGood b A).cachePD K h

end SNC
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
