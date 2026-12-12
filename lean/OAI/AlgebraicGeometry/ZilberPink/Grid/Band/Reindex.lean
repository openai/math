module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.External
public import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Band
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard OAI.NumberTheory.Transcendence.MatrixApprox

variable [M : World] [Arith M] [ExternalKit M]
variable {I J L : Type} [FrameIx I] [FrameIx J] [FrameIx L]
variable {ρ : ★ ℝ}

theorem mass_line (K : Band) (I : Type) [FrameIx I] [Finite I] :
    (K.line I).mass ρ = 2 * Nat.card I * (K.right ρ - K.left ρ) := by
  let := ixOf_finite I
  rw [line,mass,← Nat.card_congr (toIx I)]

theorem Bounded.small_line {K : Band} (h : K.Bounded ρ) (I : Type) [FrameIx I] [Finite I] :
    (K.line I).Small ρ := by
  let := ixOf_finite I
  exact h.small _

def reindex (K : Band) (e : I ≃ J) : Hom (K.line I) (K.line J) :=
  K.zMap (basisMap _ e)

theorem twines_reindex (e : I ≃ J) : BandPairing (fun K => K.reindex e) := twines_zMap _

variable [Finite I] [Finite J] [Finite L] (K : Band)

theorem reindex_pMap (e : I ≃ J) : K.reindex e = K.pMap (basisMap _ e) := by
  rw [reindex,← pMap_int,basisMap_map]

@[simp] theorem reindex_refl : K.reindex (.refl I) = Hom.id (K.line I) := by
  classical
  rw [reindex,Equiv.coe_refl,basisMap_id,zMap_one]

theorem reindex_trans (e : I ≃ J) (g : J ≃ L) :
    K.reindex (e.trans g) = (K.reindex g).comp (K.reindex e) := by
  let := Fintype.ofFinite J
  simp only [reindex,Equiv.coe_trans,basisMap_comp,zMap_mul]

theorem reindex_bij (e : I ≃ J) : (K.reindex e).Bij :=
  Hom.bij_of_inverse (g := K.reindex e.symm)
    (by simp [← reindex_trans]) (by simp [← reindex_trans])

end OAI.AlgebraicGeometry.ZilberPink.Grid.Band
