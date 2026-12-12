module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.RecoverableSections
public import OAI.AlgebraicGeometry.ZilberPink.Availability.MeasureLift

/-!
# Assembling measurement
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ ℝ} {a : ★ Arena} {c : ℕ}

namespace OrientationData
variable (e : OrientationData k β a c)
variable {I J : Type} [DecidableEq I] [Fintype I] [FrameIx I]
  [DecidableEq J] [Fintype J] [FrameIx J]
variable {P Q : ℕ} {F G : ModuleFlag (★ℂ) I} {F' G' : ModuleFlag (★ℂ) J}
variable {X : Case I} {Y : Case J}

lemma weigh_sum (a : X.Good k) (b : Y.Good k) :
    e.weigh (X.sum Y) = tensor (e.weigh X) (e.weigh Y) := by
  have := e.giant
  have := e.giant'
  symm
  apply eq_of_ht_le
  · have w : X.Carries k (X.sum Y) (matInl I J _) := by
      refine ⟨?_,?_,ComparisonGauge.iff.mpr ⟨_,max_inl,msq_matInl X.D.val Y.D.val⟩⟩ <;>
        rw [map_matInl] <;> exact maps_rows .one .zero
    have x := e.weigh_maps a (a.sum b) w
    have y := e.weigh_maps b (a.sum b) (X.into_inr (β := β) Y).carries
    rw [map_matInl] at x; rw [map_matInr] at y
    rw [tensor_le]
    exact ⟨x,y⟩
  · rw [ht_tensor,e.weigh_ht a,e.weigh_ht b,e.weigh_ht (a.sum b),Case.score_sum a b,mul_add]

variable {n : ★ℤ}

lemma weigh_shift_le (a : X.Good k) (b : (X.shift n).Good k) :
    scale (cxMap (twoRaised n).val) (e.weigh X) ≤ e.weigh (X.shift n) := by
  have := e.giant
  let z := (twoRaised n).val
  have r : ((z • 1 : Matrix I I (★ℝ)).map cxMap) = cxMap z • 1 := by
    ext
    simp [one_apply]
    split <;> simp

  have w : X.Carries k (X.shift n) (z • 1) :=
    ⟨by rw [r]; exact FlagInterpolation.Maps.one.smul _, by rw [r]; exact FlagInterpolation.Maps.one.smul _,
      ComparisonGauge.iff.mpr ⟨1,.one,by rw [smul_mul,Matrix.one_mul,Matrix.mul_one]; rfl⟩⟩
  have h := e.weigh_maps a b w
  rw [r,maps_scalar] at h
  exact h (two_ne n)

lemma weigh_shift (a : X.Good k) (l : Limited (level (sLog k) n)) :
    e.weigh (X.shift n) = scale (cxMap (twoRaised n).val) (e.weigh X) := by
  have := e.giant
  rw [level_lg] at l
  have b := a.shift l
  refine le_antisymm ?_ (e.weigh_shift_le a b)
  have t := e.weigh_shift_le b (n := -n) (by rwa [Case.shift_back])
  rw [Case.shift_back,twoRaised_neg, Units.val_inv_eq_inv_val,map_inv₀] at t
  exact (scale_inv_le (two_ne n)).mp t

def margin (P : ℕ) := 27*P

omit [BandRules M] in
lemma margin_covers (P : ℕ) : 24*(P:★ℝ) + P ≤ (margin P : ★ℝ) := by
  unfold margin; push_cast; linarith [show (0:★ℝ) ≤ P by positivity]

lemma focused (a : X.Costs k P) : Focused (margin P) (e.weigh X) :=
  (e.weigh_focus a).mono (margin_covers _)

def dialer : BandSelector k β (c+3) margin e.toValuedLattice where
  huge := e.huge_k
  limited := e.generic.limited
  pos := e.generic.pos
  upper := e.generic.upper
  η := e.eta β
  η_lo := e.eta_lo e.generic.listen
  η_hi := e.eta_hi β
  run K X := band K (e.weigh X)
  window _ l _ := restrict_band l _
  size w a := by
    rw [show _ = _ from e.focused a w.2,e.weigh_ht a.good,Nat.card_eq_fintype_card]
    ring
  cold _ a := (e.focused a).cold
  hot _ a := (e.focused a).hot
  marker_cold _ l := by
    rw [weigh_marker]
    exact (e.focus_zero.padSections _).cold (by simpa)
  marker_hot _ l := by
    rw [weigh_marker]
    exact (e.focus_zero.padSections _).hot l
  stable _ a _ h := by rw [e.weigh_stable a h]

  arr _ a b w := by
    apply Maps.band_z
    convert e.weigh_maps a b w using 1
    ext
    simp only [map_apply]
    exact IsScalarTower.algebraMap_apply (★ℤ) (★ℝ) (★ℂ) _
  sum _ a b := by rw [e.weigh_sum a b,band_tensor]
  shift _ a l := by rw [e.weigh_shift a l]; exact band_scale_two ..

lemma rooted : e.dialer.Rooted := by
  intro I _ _ _ J _ _ _ P K X Y Z D w a h
  have := e.giant
  exact e.level_read (h.costs a).1 a h.left (w.2.mono (by unfold margin; push_cast; linarith))

def meter := BandSelector.Rooted.enrich (d := e.dialer) e.rooted

lemma meter_run (K) (X : Case I) : e.meter.run K X = band K (e.weigh X) := rfl

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
