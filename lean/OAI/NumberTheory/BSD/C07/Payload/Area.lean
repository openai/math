module

public import OAI.NumberTheory.BSD.C07.Payload.Length
public import OAI.NumberTheory.BSD.C07.Payload.BoardRates
public import OAI.NumberTheory.BSD.C07.Payload.Law

/-!
# Length law via board evaluation

The area at a fitted width equals the length in Board intersected with
the dual mask projector range, by mask stability. Hence we can use the
rate formula, and replace the law there by the common law.
-/

public section
noncomputable section

set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed] {S : ArithSys} {E : Geo} {G : PhaseGroup}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z' J : Scope}
variable (W : Studio κ η Y Z' J) (D : Kit S E G κ)

open MeasureTheory HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

variable {W D}

namespace Studio.Picture

variable [AmbientAPI] {a : κ → ℚ} {c : η → ℚ}
variable {X : (W.pair D).F.gen.Cut} {U : ((W.pair D).board a c).obj.DCut}

/-- Masked area on board. -/
theorem area_eq (hp : W.Picture D a c X U) (s) :
    W.area D s X ((W.pair D).wt a c) = len (U ⊓ (W.boardProj D s a c).drange) := by
  rw [Studio.area, hp.dlen_through,
    (hp.stable s).dmap_eq_inf (Board.maskProj_sq ..)]

variable [PacketSys.Shortening]

theorem area_rate (hp : W.Picture D a c X U)
    {K} (hD : D.Valid K) {s} (hs : MeasurableSet s)
    {f} (hr : PacketSys.RateLaw (X := D.pkt) (B := W.B) (w := W.w) (a := a) (c := c) 1 U f) :
    W.area D s X ((W.pair D).wt a c) =
      widthProd a * widthProd c * ∫ p, f p ∂(D.law.maskedBase W.B s) := by
  rw [hp.area_eq s]
  exact (hr.mask (M := D.mask _) (hp.mosaic.masked a c) hs).trans
    (by rw [hD.law_diag hp.fit.vert.pos, one_mul])

end Studio.Picture

theorem lengthAPI [AmbientAPI] [MosaicAPI] [CoupledCutsAPI]
    [PacketSys.Shortening] [BoardAPI] :
    LengthAPI where
  rates hw hD _ hs := {
    diag hf i j τ _ _ hl he := ((hw.mosaic hD).picture_diag hf i j τ hl he).area_rate hD hs
      (hD.pkt.rate_diag _ _ hf.vert.pos hf.horiz i j τ hl he)
    cone hf _ _ _ _ _ hi hj τ _ _ hl he :=
      ((hw.mosaic hD).picture_cone hf hi hj τ hl he).area_rate hD hs
        (hD.pkt.rate_cone _ _ hf.vert.pos hf.horiz hi hj τ hl he)
    meas := hs
  }

end OAI.NumberTheory.BSD.C07
