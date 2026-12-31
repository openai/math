module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic
public import OAI.NumberTheory.Langlands.PP.Track.TrackLength
public import OAI.NumberTheory.Langlands.ObsDefs
public import OAI.NumberTheory.Langlands.PPLengthBasic
import OAI.NumberTheory.Langlands.Obs.Metric
import OAI.NumberTheory.Langlands.WireSys.Estimates
import Mathlib.Tactic.Ring

/-!
# A grade as an observation; distance estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Arc

open MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : NNReal → C} {Ω : Type}
variable {j : Arc S T Ω} {w : NNReal} {a b d : Ω → ℝ} {X Y : C}


def denMark (j : Arc S T Ω) (w : NNReal) (a : Ω → ℝ) :
    (S.toRankPP.pull (tRight (T w))).toPP.Mark :=
  ⟨j.den w a, j.map_den w a⟩

namespace Ready

variable [MeasurableSpace Ω] {μ : Measure Ω}
variable (h : j.Ready μ w b) (ha : Earlier a b)

def track : (S.toRankPP.pull (tRight (T w))).toPP.Track where
  lo := j.denMark w b
  hi := j.denMark w a
  le := h.den_le ha

def obs : Obs S.toRankPP (h.track ha).rankPP where
  sp x := ⟨j.gCut w a b x, h.den_le_gCut ha x, inf_le_right⟩
  sp_top := by intro X; exact PP.Track.ext (h.gCut_top a)
  sp_bot := by intro X; exact PP.Track.ext (h.gCut_bot ha)
  inc f x y hxy := sup_le (h.gCut_inc a f hxy) (h.den_le_gCut ha y)
  scale := j.mult * ∫ z, b z - a z ∂μ
  nonneg := mul_nonneg h.mult_pos.le
    (integral_nonneg fun z => sub_nonneg.mpr (ha.le z))
  len x := sub_eq_of_eq_add (h.rk_gCut ha x)

theorem obs_val (x : S.pred X) :
    ((h.obs ha).sp x).val = j.gCut w a b x := rfl

include h ha in
theorem gap_gCut_le (x y : S.pred X) :
    gap (j.gCut w a b x) (j.gCut w a b y) ≤
      j.mult * (∫ z, b z - a z ∂μ) * gap x y := by
  have k := (h.obs ha).gap_le x y
  rw [PP.Track.rankPP_len, PP.Track.length_gap] at k
  exact k

include h ha in
theorem dist_gCut_le (x y : S.pred X) :
    dist (j.gCut w a b x) (j.gCut w a b y) ≤
      j.mult * (∫ z, b z - a z ∂μ) * dist x y := by
  have k := (h.obs ha).dist_le x y
  rw [PP.Track.rankPP_len, PP.Track.length_dist] at k
  rw [S.dist_eq, S.dist_eq]
  exact k

include h in
theorem dist_wCut_le (x y : S.pred X) :
    dist (j.wCut w b x) (j.wCut w b y) ≤
      j.mult * (∫ z, b z ∂μ) * dist x y := by
  simpa only [Pi.zero_apply, sub_zero, h.gCut_zero] using h.dist_gCut_le h.zero x y

include h ha in
theorem dist_wCut_date_eq (x : S.pred X) :
    dist (j.wCut w b x) (j.wCut w a x) =
      j.mult * (∫ z, b z - a z ∂μ) * (S.mass X - rk x) := by
  rw [dist_eq_rdist, rdist_of_le (h.wCut_le ha x), (h.packet ha).rk_wCut,
    (h.packet ha).rk_den, h.rk_wCut, h.rk_den,
    integral_sub h.integrable (h.packet ha).integrable]
  ring

include h in
theorem dist_wCut_date_le (k : j.Ready μ w d) (x : S.pred X) :
    dist (j.wCut w b x) (j.wCut w d x) ≤
      j.mult * (∫ z, |b z - d z| ∂μ) * (S.mass X - rk x) := by
  let c := b ⊓ d
  have e : Earlier c b := ⟨le_inf h.nonneg k.nonneg,
    h.measurable.min k.measurable, inf_le_left⟩
  have f : Earlier c d := ⟨e.nonneg, e.measurable, inf_le_right⟩
  refine (dist_triangle _ (j.wCut w c x) _).trans_eq ?_
  rw [h.dist_wCut_date_eq e x, dist_comm, k.dist_wCut_date_eq f x, ← add_mul, ← mul_add,
    ← integral_add (f := fun z => b z - c z) (g := fun z => d z - c z)
      (h.integrable.sub (h.packet e).integrable)
      (k.integrable.sub (k.packet f).integrable)]
  have : (fun z => b z - c z + (d z - c z)) = fun z => |b z - d z| := by
    funext z
    change _ - (b z ⊓ d z) + (_ - (b z ⊓ d z)) = _
    rcases le_total (b z) (d z) with l|l
    · rw [inf_of_le_left l, abs_of_nonpos (sub_nonpos.mpr l), neg_sub, sub_self, zero_add]
    · rw [inf_of_le_right l, abs_of_nonneg (sub_nonneg.mpr l), sub_self, add_zero]
  rw [this]

include h in
theorem dist_kernel_le (k : j.Ready μ w d) :
    dist (j.kernel w b) (j.kernel w d) ≤
      j.mult * ∫ z, |b z - d z| ∂μ := by
  have e := h.dist_wCut_date_le k (⊥ : S.pred (tUnit C))
  rwa [h.wCut_bot, k.wCut_bot, S.mass_unit, S.rk_bot, sub_zero, mul_one,
    den, den, S.dist_lcyl, S.mass_unit, one_mul] at e

include h in
theorem wCut_congr_ae (k : j.Ready μ w d) (he : b =ᵐ[μ] d) (x : S.pred X) :
    j.wCut w b x = j.wCut w d x := by
  have z : (∫ z, |b z - d z| ∂μ) = 0 :=
    integral_eq_zero_of_ae (he.mono fun z hz => by simp [hz])
  rw [← dist_le_zero]
  exact (h.dist_wCut_date_le k x).trans_eq (by rw [z,mul_zero,zero_mul])

end Ready
end OAI.NumberTheory.Langlands.FundamentalCurve.Arc
