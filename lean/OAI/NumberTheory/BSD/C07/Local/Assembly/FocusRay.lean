module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.Tune
public import OAI.NumberTheory.BSD.C07.Payload.Images

/-!
# Width requirements
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

namespace Ray

def cap (B : Box) (q w : ℚ) : ℝ := harm (B.band.lower * q) w

structure Fits (r : Ray) (B : Box) (q w : ℚ) : Prop where
  pos : 0 < q ∧ 0 < w
  slope : B.band.upper ≤ r.l
  reach : 0 < r.e
  cap : r.e ≤ Ray.cap B q w

theorem Fits.mono {r : Ray} {B q w} (h : r.Fits B q w)
    {q' w'} (hq : q ≤ q') (hw : w ≤ w') :
    r.Fits B q' w' :=
  ⟨⟨h.pos.1.trans_le hq, h.pos.2.trans_le hw⟩, h.slope, h.reach,
    h.cap.trans (harm_mono (mul_pos B.band.lower_pos (Rat.cast_pos.mpr h.pos.1))
      (Rat.cast_pos.mpr h.pos.2)
      (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hq) B.band.lower_pos.le)
      (Rat.cast_le.mpr hw))⟩

end Ray

namespace Veil

variable [RFClosed] {S : ArithSys} {E : Geo} {κ : Type} [Finite κ]
variable (v : Veil κ) (D : Kit S E ⊤ κ) (m : Axis) (r : Ray)

/-- Generic Lex cut. -/
abbrev diag :=
  (v.pair D m).diag v.i () r.τ r.l r.e

abbrev through (s) :=
  (v.studio m).through D s (v.diag D m r)

abbrev tableCut (q w) :=
  (v.table D q w).diag v.u () r.τ r.l r.e

variable {r} {q w : ℚ}

theorem cap (fit : r.Fits v.B q w) :
    r.e ≤ (v.pair D m).cap (v.fill q) (singleW w) v.i () := by
  rw [Coupled.cap, fill_i]
  exact fit.cap

theorem crit (fit : r.Fits v.B q w) :
    r.e ≤ (v.table D q w).crit v.u () := by
  let m := ax
  exact (v.cap D m fit).trans (((v.fit D m fit.pos).crit v.i ()).symm.le)

variable {D} {K : ℝ}

theorem table_valid (h : D.Valid K) (fit : r.Fits v.B q w) :
    (v.table D q w).Valid .axial :=
  ⟨⟨_,_,h.pkt⟩, v.pd fit.pos.1, fun _ => fit.pos.2⟩

variable [AmbientAPI] [MosaicAPI] [CoupledCutsAPI] {m}

theorem picture (hm : Port m) (h : D.Valid K) (fit : r.Fits v.B q w) :
    (v.studio m).Picture D (v.fill q) (singleW w)
      (v.diag D m r) (v.tableCut D r q w) :=
  ((v.valid_studio hm).mosaic h).picture_diag (v.fit D m fit.pos)
    v.i () r.τ fit.slope (v.cap D m fit)

end Veil
end OAI.NumberTheory.BSD.C07.Local
