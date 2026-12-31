module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Stamp.Almanac.Calendar
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.EnergyPaymentForClockProbe


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LeadingFrame.Stamp

open Analysis.AsymptoticField MovingDomain ApertureScript Orr StressInverse Cadence PortEnvironment
open ClockAgreement Set
open HarmonicTransfer (FarApart)
open scoped FastCol

namespace Almanac
variable [Scale] [p : Params]

variable (a : Almanac) [FarApart]

/-! ### The small hierarchy of prices used in all tiers -/

abbrev limit := a.tier.which (price 354) (price 354) (speeds 2)

/-- Covers the entire slope window. -/
abbrev meshCap := a.tier.which (piScale 2.2) (piScale 2.2) (ki 0.825)

def Admissible (L : 𝓡) : Prop := a.sep ^ 10 ≤ ‖L‖ ∧ ‖L‖ ≤ a.limit

lemma loss_floor : small 207.9 ≤ a.loss := by
  unfold loss
  cases a.tier <;> tfast

lemma one_loss : 1 ≤ a.loss :=
  le_trans (by tfast) a.loss_floor

lemma loss_sep : a.loss ^ 100 < a.sep := by
  unfold loss sep
  cases a.tier <;> tfast

lemma one_sep : 1 ≤ a.sep :=
  (one_le_pow₀ a.one_loss).trans a.loss_sep.le

lemma sep_limit : a.sep ≤ a.limit := by
  unfold sep limit
  cases a.tier <;> tfast

lemma loss_limit : a.loss < a.limit := by
  trop [a.one_loss, a.loss_sep, a.sep_limit]

lemma one_limit : 1 < a.limit := a.one_loss.trans_lt a.loss_limit

lemma cube_sep : a.sep ^ 3 < a.b := by
  unfold sep b
  cases a.tier <;> tfast

lemma sep_b : a.sep < a.b := by trop [a.one_sep, a.cube_sep]

lemma one_b : 1 ≤ a.b := a.one_sep.trans a.sep_b.le

lemma meshCap_lo : a.limit * a.loss * a.b ^ 2 < a.meshCap := by
  unfold limit loss b meshCap
  cases a.tier <;> tfast

lemma meshCap_hi : a.loss * a.meshCap < a.b ^ 3 := by
  unfold loss meshCap b
  cases a.tier <;> tfast

lemma h_b : a.h ≤ a.b ^ 2 := by
  unfold h b
  cases a.tier <;> tfast

lemma late_fee : a.loss * a.late ^ 2 < a.sep := by
  unfold loss late sep
  cases a.tier <;> tfast

/-- Measured data along the path with its geometry. -/
structure Profile (s : Seat) : Prop extends a.Current, a.Measured s

variable {a} {s : Seat} {d t L q : 𝓡} {C T : ℝ}

lemma Admissible.one (rate : a.Admissible L) : 1 ≤ ‖L‖ :=
  (one_le_pow₀ a.one_sep).trans rate.1

/-! ### Costs -/

omit [FarApart] in
lemma Pays.mono {x y} (h : a.Pays s d t x) (le : x ≤ y) : a.Pays s d t y :=
  Or.imp (fun h u hu => ⟨(h u hu).1, (h u hu).2.trans le⟩) (·.trans le) h

/-- A fee available in high regimes. Also controls drift when
shallower, taking advantage of the sep floor. -/
structure Cheap (a : Almanac) (s : Seat) (C : ℝ) : Prop where
  floor : small 207.9 ≤ C
  le : C ≤ a.loss
  upgrade {t : 𝓡} : t ∈ a.d.U → a.sep ≤ a.loss * a.deep t → a.Envelope s C t

lemma Cheap.one (g : a.Cheap s C) : 1 ≤ C :=
  le_trans (by tfast) g.floor

lemma Cheap.high (g : a.Cheap s C) (ht : t ∈ a.d.U) (high : a.sep ≤ a.deep t) :
    a.Envelope s C t :=
  g.upgrade ht (by trop [high, a.one_sep, a.one_loss])

lemma Cooled.cheap (cool : a.Cooled s) (hk : a.tier = .K) :
    a.Cheap s (small 207.9) := by
  refine ⟨le_rfl, a.loss_floor, fun {t} ht high => cool _ ht ?_⟩
  have step : a.loss * price 500 ≤ a.sep := by
    unfold loss sep
    rw [hk]
    tfast
  exact le_of_mul_le_mul_left (step.trans high) (zero_lt_one.trans_le a.one_loss)

namespace Profile

variable (h : a.Profile s)
include h

omit [FarApart] in
lemma one (ht : t ∈ a.d.U) : 1 ≤ a.deep t :=
  (h.timed.span.range ht).1

/-- MVT bound on this screen (diameter 1 at most). -/
lemma mvt {f : 𝓡 → 𝓡} {A : ℝ} (hr : RegularOn f a.d.U)
    (hd : d ∈ a.d.U) (ht : t ∈ a.d.U)
    (bound : ∀ u ∈ uIcc d t, u ∈ a.d.U → ‖deriv f u‖ ≤ A) :
    ‖f t - f d‖ ≤ A := by
  have sub := h.good.ord.uIcc_subset hd ht
  obtain ⟨u, hu, eq⟩ := (hr.ni.mono sub).mvt (f' := deriv f) (fun _ hx =>
    (hr.diff.differentiableAt (h.good.open'.mem_nhds (sub hx))).hasDerivAt)
  rw [eq, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h.timing.norm_sub ht hd)).trans
    (bound u hu (sub hu))

lemma full : a.Cheap s a.loss :=
  ⟨a.loss_floor, le_rfl, fun ht _ => h.estimate _ ht⟩

lemma speed (ht : t ∈ a.d.U) (est : a.Envelope s C t)
    (one : 1 ≤ C) (up : min a.b (a.deep t) ≤ T) :
    ‖(s.shape t).Q‖ ≤ C * T ^ 2 := by
  trop [est.speed.1, up, one, h.one ht, a.one_b]

lemma time (hd : d ∈ a.d.U) (ht : t ∈ a.d.U)
    (up : ∀ u ∈ uIcc d t, min a.b (a.deep u) ≤ T) :
    ‖s.time t - s.time d‖ ≤ a.loss * T ^ 2 := by
  refine h.mvt h.good.time hd ht fun u hu uh => ?_
  rw [(h.good.time_deriv uh).deriv]
  exact h.speed uh (h.estimate _ uh) a.one_loss (up u hu)

lemma clock_cap (ht : t ∈ a.d.U) (rate : a.Admissible L) :
    ‖L * s.time t‖ < a.meshCap := by
  have clock : ‖s.time t‖ ≤ a.loss * a.b ^ 2 := by
    simpa [Seat.time, PlaneKinematics.Shape.clock] using h.time h.good.launch ht
      (fun _ _ => min_le_left ..)
  trop [clock, rate.2, a.meshCap_lo, a.one_loss, a.one_b]

/-- Depth signal detectable throughout the prospective slope windows.
Below b pay by gap; above b, a huge η cannot be hidden by the clock. -/
lemma strength (ht : t ∈ a.d.U) (rate : a.Admissible L) (small : ‖q‖ ≤ a.meshCap)
    (est : a.Envelope s C t) (one : 1 ≤ C) (le : C ≤ a.loss) :
    min a.b (a.deep t) ^ 3 ≤ C * max ‖s.peak L t - q‖ ‖(s.shape t).r‖ := by
  rcases le_total a.b (a.deep t) with huge | low
  · unfold Seat.peak
    trop [huge, est.huge huge, small, h.clock_cap ht rate, a.meshCap_hi, a.one_b, one, le]
  · trop [low, est.gap.2, one, h.one ht]

lemma clear (rate : a.Admissible L) (small : ‖q‖ ≤ a.meshCap) (ht : t ∈ a.d.U) :
    a.limit⁻¹ ≤ max ‖s.peak L t - q‖ ‖(s.shape t).r‖ := by
  trop [h.strength ht rate small (h.estimate _ ht) a.one_loss le_rfl, h.one ht, a.one_b,
    a.one_loss, a.loss_limit]

lemma height (ht : t ∈ a.d.U) :
    a.Y t / a.m t ≤ max (a.b ^ 2) (min a.b (a.deep t) ^ 3) := by
  trop [a.one_b, h.one ht, a.h_b]

/-- While only visiting depths at most T, can integrate out
the contribution of η at the natural gap price T³. -/
lemma drift (g : a.Cheap s C) (hd : d ∈ a.d.U) (ht : t ∈ a.d.U)
    (lo : a.sep ≤ T) (hi : T < a.b)
    (path : ∀ u ∈ uIcc d t, a.deep u ≤ T) :
    max ‖(s.shape t).η - (s.shape d).η‖ ‖(s.shape t).r‖ ≤ C ^ 2 * T ^ 3 ∧
    a.Pays s d t (C ^ 2 * T ^ 3) := by
  have bound (u) (hu : u ∈ uIcc d t) :
      max ‖deriv (fun v => (s.shape v).η) u‖ ‖(s.shape u).r‖ ≤ C ^ 2 * T ^ 3 := by
    have um := h.good.ord.uIcc_subset hd ht hu
    have m₁ : 1 ≤ a.m u := le_max_left ..
    rcases le_total a.sep (a.loss * a.deep u) with deep | shallow
    · have e := g.upgrade um deep
      trop [e.drift, e.gap.1, g.one, path u hu, m₁, h.one um]
    · have e := h.estimate _ um
      trop [e.drift, e.gap.1, g.one, shallow, lo, a.one_loss, m₁, h.one um]
  simp only [max_le_iff] at bound
  exact ⟨max_le
    (h.mvt h.good.shape.fst.snd hd ht (fun u hu _ => (bound u hu).1))
    (bound t right_mem_uIcc).2,
    Or.inl (fun u hu => ⟨(path u hu).trans_lt hi, (bound u hu).2⟩)⟩

/-! ### Active anchor -/

variable (hd : d ∈ a.active)
include hd

lemma low : a.deep d < a.sep := by
  trop [h.timed.late hd, h.one (h.timed.in_long hd), a.one_loss, a.late_fee]

lemma amplitude : a.Y d / a.m d ≤ a.b ^ 2 := by
  trop [h.height (h.timed.in_long hd), h.low hd, a.cube_sep, a.one_b, h.one (h.timed.in_long hd)]

lemma eta_active : ‖(s.shape d).η‖ ≤ a.loss * a.b ^ 2 :=
  (h.estimate _ (h.timed.in_long hd)).eta.trans
    (mul_le_mul_of_nonneg_left (h.amplitude hd) (zero_le_one.trans a.one_loss))

lemma center (rate : a.Admissible L) : ‖s.peak L d‖ < a.meshCap := by
  unfold Seat.peak
  trop [h.eta_active hd, h.clock_cap (h.timed.in_long hd) rate, a.meshCap_lo,
    a.one_limit, a.one_loss, a.one_b]

lemma after (ht : t ∈ a.d.U) (dt : d ≤ t) : ‖s.time t - s.time d‖ < a.sep := by
  refine (h.time (h.timed.in_long hd) ht ?_).trans_lt a.late_fee
  rw [uIcc_of_le dt]
  exact fun _ hu => min_le_of_right_le
    ((h.anti hu.1 (h.low hd).le).trans (h.timed.late hd))

lemma before (high : a.sep ≤ a.deep t) : t < d :=
  lt_of_not_ge fun hdt => (h.low hd).not_ge (high.trans (h.anti hdt (h.low hd).le))

lemma near (ht : t ∈ a.d.U) (low : a.deep t ≤ a.sep) :
    max ‖(s.shape t).η - (s.shape d).η‖ ‖(s.shape t).r‖ ≤ a.sep ^ 5 ∧
    max ‖s.time t - s.time d‖ ‖(s.shape t).Q‖ ≤ a.sep ^ 5 ∧
    a.Pays s d t (a.sep ^ 5) := by
  have path : ∀ u ∈ uIcc d t, a.deep u ≤ a.sep := by
    intro u hu
    rcases mem_uIcc.mp hu with e | e
    · exact (h.anti e.1 (h.low hd).le).trans (h.low hd).le
    · exact (h.anti e.1 low).trans low
  have du := h.timed.in_long hd
  obtain ⟨p, pay⟩ := h.drift h.full du ht le_rfl a.sep_b path
  have fee : a.loss ^ 2 * a.sep ^ 3 ≤ a.sep ^ 5 := by
    trop [a.one_loss, a.loss_sep]
  refine ⟨p.trans fee, (max_le
    (h.time du ht (fun u hu => min_le_of_right_le (path u hu)))
    (h.speed ht (h.estimate _ ht) a.one_loss (min_le_of_right_le low))).trans ?_,
    pay.mono fee⟩
  trop [a.one_loss, a.loss_sep]

/-! ### Paying with ticks of the clock -/

/-- A large clock increment forced by returning from depth T. -/
lemma tick (g : a.Cheap s C) (ht : t ∈ a.d.U)
    (hi : a.sep ≤ T) (up : T ≤ a.b)
    (reach : ∃ w ∈ uIcc d t, T ≤ a.deep w) :
    T ^ 2 ≤ C ^ 4 * ‖s.time t - s.time d‖ := by
  obtain ⟨w, hw, high⟩ := reach
  have lt := (h.low hd).trans_le hi
  obtain ⟨x, y, xy, sub, dur, pass⟩ := h.visits (lt.trans_le high).ne T
    (Icc_subset_uIcc ⟨lt.le, high⟩)
  have seg := sub.trans (uIcc_subset_uIcc_left hw)
  have stay := h.good.ord.uIcc_subset (h.timed.in_long hd) ht
  have paid := seg.trans stay
  obtain ⟨u, ux, eq⟩ := (h.good.time.ni.mono paid).mvt_Icc xy
    (f' := fun v => (s.shape v).Q) (fun _ hr => h.good.time_deriv (paid hr))

  -- This increment is a lower bound on the total one.
  have map := (h.good.time_mono.mono stay).mapsTo_uIcc
  have inc := col_span (uIcc_subset_uIcc
    (map (seg (left_mem_Icc.mpr xy))) (map (seg (right_mem_Icc.mpr xy))))
  rw [eq, norm_mul] at inc

  -- Q at this depth costs at most a cube of C to compare to T².
  have paidQ : T ^ 2 ≤ C ^ 3 * ‖(s.shape u).Q‖ := by
    obtain ⟨l, r⟩ := pass u ux
    have buck : WindingPlacement.buckle ^ 3 ≤ C := le_trans (by tfast) g.floor
    have T₁ := a.one_sep.trans hi
    trop [(g.high (paid ux) (hi.trans l)).speed.2, up, l, r, T₁, buck, g.one,
      show 1 ≤ WindingPlacement.buckle by tfast]
  have len : C⁻¹ ≤ ‖y - x‖ := le_trans (inv_anti₀ (by tfast) g.floor)
    (le_trans (by tfast) dur)
  trop [inc, paidQ, len, g.one]

lemma alternative (high : a.sep ≤ a.deep t) :
    (a.deep t < a.b ∧ ∀ u ∈ uIcc d t, a.deep u ≤ a.deep t) ∨
    ∃ w ∈ uIcc d t, a.b ≤ a.deep w := by
  rcases le_or_gt a.b (a.deep t) with huge | low
  · exact Or.inr ⟨t, right_mem_uIcc, huge⟩
  have td := (h.before hd high).le
  rw [uIcc_of_ge td]
  exact (h.turn td (h.low hd).le).imp_left (And.intro low)

end Profile

/-! ### Separation -/

/-- Peak displacement or gap at analysis time t (anchor d). -/
def apart (s : Seat) (L d t : 𝓡) :=
  max ‖s.peak L t - s.peak L d‖ ‖(s.shape t).r‖

omit p [FarApart] in
lemma apart_nonneg : 0 ≤ apart s L d t := le_max_of_le_right (norm_nonneg _)

omit p [FarApart] in
lemma offset :
    ‖L‖ * ‖s.time t - s.time d‖ ≤
      max (apart s L d t) ‖(s.shape t).η - (s.shape d).η‖ := by
  rw [← norm_mul, show L * _ = (s.peak L t - s.peak L d) -
    ((s.shape t).η - (s.shape d).η) from by rw [mul_sub]; unfold Seat.peak; abel]
  unfold apart
  trop []

namespace Profile

variable (h : a.Profile s) (hd : d ∈ a.active) (ht : t ∈ a.d.U)
    (high : a.sep ≤ a.deep t) (rate : a.Admissible L) (g : a.Cheap s C)
include h hd ht high rate g

/-- Paying for a clock contribution (and sufficient η variation costs). -/
lemma separation :
    ‖L‖ * ‖s.time t - s.time d‖ ≤ C ^ 3 * apart s L d t ∧
    a.Pays s d t (C ^ 3 * apart s L d t) := by
  let Z := apart s L d t
  let jump := ‖L‖ * ‖s.time t - s.time d‖
  have off : jump ≤ max Z ‖(s.shape t).η - (s.shape d).η‖ := offset
  have zp : 0 ≤ Z := apart_nonneg
  have measured := g.high ht high
  have now : min a.b (a.deep t) ^ 3 ≤ C * Z :=
    h.strength ht rate (h.center hd rate).le measured g.one g.le
  change jump ≤ C ^ 3 * Z ∧ a.Pays s d t (C ^ 3 * Z)
  rcases h.alternative hd high with ⟨low, final⟩ | excursion
  · -- Can control the drift through all intermediate depths.
    obtain ⟨variation, pay⟩ := h.drift g (h.timed.in_long hd) ht high low final
    have bill : C ^ 2 * a.deep t ^ 3 ≤ C ^ 3 * Z := by
      trop [now, low, h.one ht, g.one, zp]
    exact ⟨by trop [off, variation.trans bill, g.one, zp], pay.mono bill⟩

  -- The clock pays for heights b² with room, so instead of
  -- controlling drift we can use the absolute levels.
  have earned : a.loss * a.b ^ 2 < jump := by
    unfold jump
    trop [h.tick hd g ht a.sep_b.le le_rfl excursion, rate.1, g.one,
      g.le, a.loss_sep, a.one_b, a.one_sep]
  have height := (h.height ht).trans (max_le_max le_rfl now)
  have ηt := measured.eta.trans (mul_le_mul_of_nonneg_left height (zero_le_one.trans g.one))
  have net : jump ≤ C ^ 3 * Z := by
    trop [off, h.eta_active hd, ηt, earned, g.one, g.le, a.one_b, zp]
  have cover : a.b ^ 2 ≤ C ^ 3 * Z := by
    trop [earned.trans_le net, a.one_b, a.one_loss]
  exact ⟨net, Or.inr (max_le
    (height.trans (max_le cover (by trop [g.one, zp])))
    ((h.amplitude hd).trans cover))⟩

lemma rapid :
    ‖L‖ * min a.b (a.deep t) ^ 2 ≤ C ^ 7 * apart s L d t := by
  have inc := h.tick hd g ht (le_min a.sep_b.le high) (min_le_left ..)
    ⟨t, right_mem_uIcc, min_le_right ..⟩
  trop [inc, (h.separation hd ht high rate g).1, h.one ht, a.one_b, g.one,
    show 0 ≤ apart s L d t from apart_nonneg]

lemma momentum :
    ‖L * (s.shape t).Q‖ ≤ C ^ 8 * apart s L d t := by
  trop [h.speed ht (g.high ht high) g.one le_rfl,
    h.rapid hd ht high rate g, g.one, a.one_b, h.one ht,
    show 0 ≤ apart s L d t from apart_nonneg]

omit g in
lemma far_strong : ‖L‖ * min a.b (a.deep t) < apart s L d t := by
  trop [h.rapid hd ht high rate h.full, high, rate.one, a.one_loss, a.loss_sep, a.sep_b]

omit g in
lemma far : ‖L‖ * a.sep < apart s L d t :=
  (mul_le_mul_of_nonneg_left (le_min a.sep_b.le high) (norm_nonneg _)).trans_lt
    (h.far_strong hd ht high rate)

/-- Momentum estimate including offsets from the center. -/
lemma shift (hq : ‖q - s.peak L d‖ ≤ ‖L‖ * min a.b (a.deep t)) :
    ‖L * (s.shape t).Q‖ ≤ C ^ 8 * max ‖s.peak L t - q‖ ‖(s.shape t).r‖ := by
  apply (h.momentum hd ht high rate g).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans g.one) _)
  have big := hq.trans_lt (h.far_strong hd ht high rate)
  unfold apart at big ⊢
  rw [← sub_add_sub_cancel (s.peak L t) q (s.peak L d)] at big ⊢
  trop [big]

end Profile

end Almanac
end PressureFeedback.LeadingFrame.Stamp

end

end OAI.MathematicalPhysics.NavierStokes
