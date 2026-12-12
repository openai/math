module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.RealInterpolation

/-!
# Measurement assignment
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ ℝ} {a : ★ Arena} {c : ℕ}

namespace Case
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
variable {F : ModuleFlag (★ℂ) I} {F' : ModuleFlag (★ℂ) J} {X : Case I} {Y : Case J} {P : ℕ}

def rack (X : Case I) := cxGL X.D

def bare (X : Case I) (F : ModuleFlag (★ℂ) I) := push X.rack⁻¹.val F

def bareMap (X : Case I) (Y : Case J) (f : Matrix J I (★ℂ)) :=
  Y.rack⁻¹.val * f * X.rack.val

omit [BandRules M]

lemma fits_bare (X : Case I) (h : Fits P F) : Fits P (X.bare F) :=
  h.push (Units.isUnit _)

lemma bake_back (X : Case I) (F) : push X.rack.val (X.bare F) = F := by
  rw [bare,← push_mul,Units.mul_inv,push_one]

lemma maps_bare (X : Case I) (Y : Case J) {f} (w : FlagInterpolation.Maps F F' f) :
    FlagInterpolation.Maps (X.bare F) (Y.bare F') (X.bareMap Y f) :=
  ((show FlagInterpolation.Maps F' (Y.bare F') _ from .to_push).mul w).mul
    (push_le.mp (X.bake_back F).le)

lemma bareMap_real (X : Case I) (Y : Case J) (f : Matrix J I (★ℝ)) :
    X.bareMap Y (f.map cxMap) = (Y.D⁻¹.val * f * X.D.val).map cxMap := by
  rw [bareMap,rack,← map_inv,Matrix.map_mul,Matrix.map_mul]
  rfl

lemma bareMap_small {f} (a : ComparisonGauge (Subpower k) X.D Y.D f) :
    MaxEntry (Subpower k) (X.bareMap Y (f.map cxMap)) := by
  rw [bareMap_real]; exact a.entry.cx

lemma Costs.rack (a : X.Costs k P) : FitsFrame k P X.rack :=
  ⟨a.gauge.cx.val, a.gauge.cx.back⟩

lemma Costs.lit (a : X.Costs k P) : Fits P (X.bare X.F) := X.fits_bare a.active
lemma Costs.unlit (a : X.Costs k P) : Fits P (X.bare X.G) := X.fits_bare a.dormant

lemma rack_det (X : Case I) : cnorm X.rack.val.det = |X.D.val.det| := by
  change cnorm (cxMap.mapMatrix X.D.val).det = _
  rw [← RingHom.map_det]
  exact ComplexAPI.cnorm_real _

lemma ht_bare (X : Case I) (h : Fits P F) : FlagInterpolation.ht (X.bare F) = FlagInterpolation.ht F :=
  ht_push (Units.isUnit _) h.finite

end Case

namespace OrientationData
variable (e : OrientationData k β a c)
variable {I J : Type} [DecidableEq I] [Fintype I] [FrameIx I]
  [DecidableEq J] [Fintype J] [FrameIx J]
variable {P Q : ℕ} {F G : ModuleFlag (★ℂ) I} {F' G' : ModuleFlag (★ℂ) J}
variable {X : Case I} {Y : Case J}

def base (P : ℕ) (X : Case I) := e.blend P (X.bare X.F) (X.bare X.G)

open Classical in
def weigh (X : Case I) := act X.rack
  (if h : X.Good k then e.base h.choose X else padSections I (e.lo 0))

lemma weigh_eq (a : X.Costs k P) : e.weigh X = act X.rack (e.base P X) := by
  rw [weigh,dite_eq_left a.good]
  unfold base
  rcases le_total P a.good.choose with l|l
  · rw [e.blend_coherent a.lit a.unlit l]
  · rw [e.blend_coherent a.good.choose_spec.lit a.good.choose_spec.unlit l]

lemma weigh_ht (a : X.Good k) :
    tally (e.weigh X) = 2 * X.score k (e.eta β) := by
  obtain ⟨_,a⟩ := a
  rw [e.weigh_eq a,ht_act,base,e.ht_blend a.lit a.unlit,X.ht_bare a.active,
    X.ht_bare a.dormant,X.rack_det,Case.score,bulkLog,lg]
  ring

lemma weigh_focus (a : X.Costs k P) : Focused (24*P + P) (e.weigh X) := by
  rw [e.weigh_eq a]
  exact a.rack.focused (e.focus_lo _) (e.focus_hi _) (e.blend_box a.lit a.unlit)

lemma weigh_maps (a : X.Good k) (b : Y.Good k) {f} (w : X.Carries k Y f) :
    Maps (f.map cxMap) (e.weigh X) (e.weigh Y) := by
  obtain ⟨_,a⟩ := a
  obtain ⟨_,b⟩ := b

  rename_i p q
  rw [e.weigh_eq (a.mono (le_max_left p q)),e.weigh_eq (b.mono (le_max_right p q))]
  refine (maps_frame (f := X.bareMap Y _) X.rack.det_ne_zero Y.rack.det_ne_zero ?_ _ _).mp
    (e.blend_maps _ (good_of_fits a.lit) (good_of_fits a.unlit)
      (good_of_fits b.lit) (good_of_fits b.unlit) ?_ (Case.bareMap_small w.gauge)
      (X.maps_bare Y w.active) (X.maps_bare Y w.dormant))
  · simp [Case.bareMap, ← Matrix.mul_assoc]
  · rw [Case.bareMap_real,real_matrix]

lemma weigh_marker : e.weigh (Case.marker I) = padSections I (e.node (0,0)) := by
  have := e.giant
  have a : (Case.marker I).Costs k 0 := Case.costs_marker
  rw [e.weigh_eq a, show (Case.marker I).rack = 1 from map_one _,act_one,base]
  have h := e.blend_box a.lit a.unlit
  exact le_antisymm (by simpa [GridSystem.hi,north] using h.2)
    (by simpa [GridSystem.lo,south] using h.1)

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
