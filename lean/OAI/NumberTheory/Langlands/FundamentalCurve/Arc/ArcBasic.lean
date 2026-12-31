module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.PP.IsoMore
import Mathlib.Tactic.LinearCombination

/-!
# Windows on a tape: basic consequences
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Arc

open MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : NNReal → C} {Ω : Type}
variable {j : Arc S T Ω} {w : NNReal} {a b d : Ω → ℝ} {X Y : C}


section

variable (j) (w b)

theorem map_den (f : Mor X Y) : S.map (f ▷ₐ T w) (j.den w b X) ≤ j.den w b Y :=
  S.ten.lcyl_nat f _

theorem lcyl_den (X Y : C) :
    S.map (tAssoc X Y (T w)).hom (j.den w b (X ⊗ₒ Y)) =
      S.ten.lcyl X (j.den w b Y) :=
  S.ten.assoc_lcyl ..

end

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem Earlier.trans (ha : Earlier a b) (hb : Earlier b d) : Earlier a d :=
  ⟨ha.nonneg, ha.measurable, ha.le.trans hb.le⟩

namespace EndDate

variable (h : EndDate μ w b)
include h

theorem self : Earlier b b := ⟨h.nonneg, h.measurable, le_rfl⟩

theorem zero : Earlier 0 b := ⟨le_rfl, measurable_const, h.nonneg⟩

theorem integral_nonneg : 0 ≤ ∫ z, b z ∂μ :=
  MeasureTheory.integral_nonneg h.nonneg

theorem earlier (ha : Earlier a b) : EndDate μ w a := by
  have hi : Integrable a μ := h.integrable.mono' ha.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (ha.nonneg z)]
      exact ha.le z)
  exact ⟨ha.nonneg, ha.measurable, hi, (integral_mono hi h.integrable ha.le).trans h.fits⟩

end EndDate

namespace Packet

variable (h : j.Packet μ w b)
include h

theorem wCut_mono : Monotone (fun x : S.pred X => j.wCut w b x) := by
  intro x y le
  have e := h.wCut_inc (aid X) ((S.map_aid x).trans_le le)
  rwa [tMap_aid, S.map_aid] at e

theorem den_le_wCut (x : S.pred X) :
    j.den w b X ≤ j.wCut w b x :=
  h.wCut_bot.symm.trans_le (h.wCut_mono bot_le)

theorem rk_den (X : C) :
    rk (j.den w b X) = j.mult * (w - ∫ z, b z ∂μ) * S.mass X := by
  rw [den, S.rk_lcyl, h.rk_kernel, mul_comm]

theorem kernel_top (hz : ∫ z, b z ∂μ = 0) : j.kernel w b = ⊤ :=
  eq_of_le_of_rk_ge le_top (by rw [h.rk_kernel, hz, sub_zero, S.rk_top, h.mass])

theorem kernel_bot (hz : ∫ z, b z ∂μ = w) : j.kernel w b = ⊥ :=
  (eq_of_le_of_rk_ge bot_le
    (by rw [h.rk_kernel, hz, sub_self, mul_zero, S.rk_bot])).symm

theorem den_bot (hz : ∫ z, b z ∂μ = w) (X : C) : j.den w b X = ⊥ := by
  rw [den, h.kernel_bot hz, S.ten.lcyl_bot]

theorem den_top (hz : ∫ z, b z ∂μ = 0) (X : C) : j.den w b X = ⊤ := by
  rw [den, h.kernel_top hz, S.ten.lcyl_top]

theorem gCut_mono (a) : Monotone (fun x : S.pred X => j.gCut w a b x) :=
  fun _ _ le => inf_le_inf (h.wCut_mono le) le_rfl

theorem gCut_top (a) : j.gCut w a b (⊤ : S.pred X) = j.den w a X := by
  rw [gCut, h.wCut_top, top_inf_eq]

theorem gCut_inc (a) (f : Mor X Y) {x y} (hxy : S.map f x ≤ y) :
    S.map (f ▷ₐ T w) (j.gCut w a b x) ≤ j.gCut w a b y :=
  le_inf ((S.map_mono _ inf_le_left).trans (h.wCut_inc f hxy))
    ((S.map_mono _ inf_le_right).trans (j.map_den w a f))

theorem gCut_lcyl (a) (Y) (x : S.pred X) :
    S.map (tAssoc Y X (T w)).hom (j.gCut w a b (S.ten.lcyl Y x)) =
      S.ten.lcyl Y (j.gCut w a b x) := by
  rw [gCut, gCut, S.map_hom_inf, h.wCut_lcyl, lcyl_den, S.ten.lcyl_inf]

end Packet

namespace Ready

variable (h : j.Ready μ w b)
include h

theorem earlier (ha : Earlier a b) : j.Ready μ w a where
  toPacket := h.packet ha
  packet h' := h.packet (h'.trans ha)
  restrict h' k := h.restrict h' (k.trans ha)

theorem kernel_zero : j.kernel w 0 = ⊤ :=
  (h.packet h.zero).kernel_top (integral_zero ..)

theorem den_zero (X : C) : j.den w 0 X = ⊤ :=
  (h.packet h.zero).den_top (integral_zero ..) _

theorem gCut_zero (x : S.pred X) : j.gCut w 0 b x = j.wCut w b x := by
  rw [gCut, h.den_zero, inf_top_eq]

variable (ha : Earlier a b)
include ha

theorem wCut_le (x : S.pred X) : j.wCut w b x ≤ j.wCut w a x :=
  le_sup_left.trans_eq (h.restrict ha h.self x)

theorem den_le (X : C) : j.den w b X ≤ j.den w a X := by
  rw [← h.wCut_bot, ← (h.packet ha).wCut_bot]
  exact h.wCut_le ha _

theorem kernel_le : j.kernel w b ≤ j.kernel w a :=
  (S.lcyl_le_lcyl_iff (by rw [S.mass_unit]; exact zero_lt_one) ..).mp
    (h.den_le ha (tUnit C))

theorem den_le_gCut (x : S.pred X) :
    j.den w b X ≤ j.gCut w a b x :=
  le_inf (h.den_le_wCut x) (h.den_le ha X)

theorem gCut_bot : j.gCut w a b (⊥ : S.pred X) = j.den w b X := by
  rw [gCut, h.wCut_bot, inf_eq_left.mpr (h.den_le ha X)]

theorem rk_gCut (x : S.pred X) :
    rk (j.gCut w a b x) =
      j.mult * (∫ z, b z - a z ∂μ) * rk x + rk (j.den w b X) := by
  have e := rk_sup_add_rk_inf (j.wCut w b x) (j.den w a X)
  rw [h.restrict ha h.self x, h.rk_wCut, (h.packet ha).rk_wCut] at e
  rw [gCut, integral_sub h.integrable (h.packet ha).integrable]
  linear_combination e

theorem gCut_restrict (hd : Earlier d a) (x : S.pred X) :
    j.gCut w d b x ⊔ j.den w a X = j.gCut w d a x := by
  rw [gCut, gCut, ← h.restrict ha h.self x]
  rw [inf_comm, inf_comm (_ ⊔ _)]
  exact inf_sup_assoc_of_le _ ((h.earlier ha).den_le hd X)

end Ready

namespace Shows

variable {p : Ω → ℝ → WinRead S} (h : j.Shows μ w b p)
include h

theorem earlier (ha : Earlier a b) : j.Shows μ w a p where
  toReady := h.toReady.earlier ha
  walk h' k := h.walk h' (k.trans ha)

theorem walk_zero :
    Nonempty (j.Walk μ w 0 b (fun z => p z (b z))) := by
  simpa only [Pi.zero_apply, sub_zero] using h.walk h.zero h.self

end Shows

end OAI.NumberTheory.Langlands.FundamentalCurve.Arc
