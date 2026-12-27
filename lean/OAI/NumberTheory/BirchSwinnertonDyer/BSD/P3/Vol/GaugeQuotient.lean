module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GaugeRestrict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable {U : P.C} {X Y : P.RAb}

namespace Balls

variable (B : Balls X)

/-- Glue the limits. Although the rate of convergence in `HasLim` need
not be uniform over a covering sieve, the strict-slack tail bound is
uniform. -/
theorem complete_of_loc (h : ∀ ⦃U⦄ (x : ℕ → X U) (r : ℕ → ℝ),
    (∀ n, 0 ≤ r n) → Summable r →
    (∀ n, B.ball (r n) (x (n+1) - x n)) →
    Loc (fun a => ∃ y, B.HasLim (fun n => X.res a (x n)) y)) :
    B.Complete := by
  intro U x r hr hs hx
  obtain ⟨y, hy⟩ := X.sheaf.glue (fun a y => B.HasLim (fun n => X.res a (x n)) y)
    (fun _ _ hy _ b => by simpa using hy.res b) (fun _ _ _ => HasLim.unique)
    (h x r hr hs hx)
  refine ⟨y, fun n t ht => (B.ball t).of_loc ((h x r hr hs hx).mono ?_)⟩
  rintro V a ⟨z, hz⟩
  rw [X.res_sub, hy a z hz]
  exact hz.bounds hr hs (fun n => by simpa using (B.ball _).res a (hx n)) n t ht

section
variable (q : X ⟶ Y) [Epi q]

def quotient (hq : B.IsClosed (kernelSubobject q)) : Balls Y where
  ball r := (B.ball r).image q
  ball_nonpos h := by rw [B.ball_nonpos h, Part.image_bot]
  neg_ball r := by rw [← Part.image_neg, B.neg_ball]
  add_ball hr hs := by rw [← Part.image_add]; exact Part.image_mono _ (B.add_ball hr hs)
  sep := by
    apply bot_unique
    rw [← Part.preimage_le_preimage_iff q]
    simp only [Part.preimage_iInf, Part.preimage_image]
    rw [IsClosed, Subobject.part_kernel] at hq
    simp_rw [add_comm _ (Part.preimage 0 q)]
    exact hq
  exhaust := by rw [← Part.image_iSup, B.exhaust, Part.image_top]

@[simp] theorem quotient_ball (hq) (r) : (B.quotient q hq).ball r = (B.ball r).image q := rfl

theorem preimage_quotient_cl (hq) (A : Y.Part) :
    ((B.quotient q hq).cl A).preimage q = B.cl (A.preimage q) := by
  simp only [cl, quotient_ball, add_comm A, add_comm (A.preimage q), Part.preimage_iInf,
    Part.preimage_image_add]

theorem closed_quotient_iff (hq) (A : Y.Part) :
    (B.quotient q hq).Closed A ↔ B.Closed (A.preimage q) := by
  rw [Closed, Closed, ← Part.preimage_le_preimage_iff q, preimage_quotient_cl]

variable {B}

/-- Lift the step bounds simultaneously locally, sum upstairs and project. -/
theorem Complete.quotient [P.Saturated] (hq) (h : B.Complete) :
    (B.quotient q hq).Complete := by
  apply complete_of_loc
  intro U y r hr hs hy
  have hl : Loc (fun a => ∀ n, ∃ x, B.ball (r n) x ∧ q x = Y.res a (y (n+1) - y n)) := by
    refine Loc.all (p := fun n _ a => ∃ x, B.ball (r n) x ∧ q x = Y.res a (y (n+1) - y n)) ?_
    exact fun n => (Part.image_apply ..).mp (hy n)
  refine (hl.and (RAb.loc_surj q (y 0))).mono ?_
  rintro V a ⟨hl, x₀, hx₀⟩
  choose d hd hd' using hl
  let x n := x₀ + ∑ i ∈ Finset.range n, d i
  have step (n) : x (n+1) = x n + d n := by simp [x, Finset.sum_range_succ, add_assoc]
  have eqn (n) : q (x n) = Y.res a (y n) := by
    induction n with
    | zero => simpa [x] using hx₀
    | succ n ih => simp [step, ih, hd']
  obtain ⟨z, hz⟩ := h.exists_hasLim x r hr hs (fun n => by simpa [step] using hd n)
  refine ⟨q z, fun t ht => ?_⟩
  filter_upwards [hz t ht] with n hn
  simpa [eqn] using Part.mem_image q hn

end

theorem ball_iInf (r) : B.ball r ≤ ⨅ t, ⨅ _ : r < t, B.ball t :=
  le_iInf fun _ => le_iInf fun h => B.ball_mono h.le

/-- Right regularization. -/
def regularize : Balls X where
  ball r := ⨅ t, ⨅ _ : r < t, B.ball t
  ball_nonpos h := by
    apply bot_unique
    rw [← B.sep]
    exact iInf_mono fun t => le_iInf fun ht => iInf_le _ (h.trans_lt ht)
  neg_ball r := by simp [Part.neg_iInf]
  add_ball {r s} hr hs := by
    refine le_iInf fun t => le_iInf fun ht => ?_
    obtain ⟨u, hu, hu'⟩ := exists_between (show r < t-s by linarith)
    have hv : s < t-u := by linarith
    simpa using (add_le_add (iInf₂_le (f := fun t (_ : r < t) => B.ball t) u hu)
      (iInf₂_le (f := fun t (_ : s < t) => B.ball t) (t-u) hv)).trans
      (B.add_ball (hr.trans hu.le) (hs.trans hv.le))
  sep := by
    apply bot_unique
    rw [← B.sep]
    exact le_iInf fun t => le_iInf fun ht => iInf₂_le_of_le (t/2) (half_pos ht)
      (iInf₂_le t (half_lt_self ht))
  exhaust := top_unique (B.exhaust.ge.trans (iSup_mono (ball_iInf B)))

theorem regularize_ball (r) : B.regularize.ball r = ⨅ t, ⨅ _ : r < t, B.ball t := rfl

theorem le_regularize (r) : B.ball r ≤ B.regularize.ball r := B.ball_iInf _

theorem regularize_le {r t} (h : r < t) : B.regularize.ball r ≤ B.ball t :=
  iInf₂_le t h

theorem regularize_rightCont : B.regularize.RightCont := by
  intro r
  refine le_antisymm ?_ (le_iInf fun _ => le_iInf fun h => B.regularize.ball_mono h.le)
  rw [regularize_ball B r]
  refine le_iInf fun t => le_iInf fun ht => ?_
  obtain ⟨s, hs, h⟩ := exists_between ht
  exact iInf₂_le_of_le s hs (B.regularize_le h)

theorem regularize_cl (A : X.Part) : B.regularize.cl A = B.cl A := by
  apply le_antisymm
  · exact le_iInf fun t => le_iInf fun ht => iInf₂_le_of_le (t/2) (half_pos ht)
      (add_le_add le_rfl (B.regularize_le (half_lt_self ht)))
  · exact iInf_mono fun _ => iInf_mono fun _ => add_le_add le_rfl (B.le_regularize _)

@[simp] theorem regularize_closed (A : X.Part) : B.regularize.Closed A ↔ B.Closed A := by
  rw [Closed, regularize_cl, Closed]

variable {B}

theorem Complete.regularize (h : B.Complete) : B.regularize.Complete := by
  intro U x r hr hs hx
  obtain ⟨y, hy⟩ := h.exists_hasLim x (fun n => r n + r n)
    (fun n => add_nonneg (hr _) (hr _)) (hs.add hs) (fun n => by
      rcases (hr n).eq_or_lt with h | h
      · simpa [← h] using hx n
      · exact B.regularize_le (lt_add_of_pos_right _ h) (hx n))
  have hy' : B.regularize.HasLim x y :=
    fun t ht => (hy t ht).mono fun _ h => B.le_regularize t h
  exact ⟨y, hy'.bounds hr hs hx⟩

end Balls

namespace Gauge

variable (B : Gauge X)

def regularize : Gauge X := ⟨B.toBalls.regularize, B.complete.regularize⟩

theorem IsLC.regularize {B : Gauge X} (h : B.IsLC) : B.regularize.IsLC := by
  intro s hs ε hε
  have he : Tendsto (fun t : ℝ => t+t) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun _ ht => le_add_of_nonneg_right ht)
      tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ), he.eventually (h s hs _ (half_pos hε))] with t ht hl
  rw [show ε/2*(t+t) = ε*t by ring] at hl
  exact (h_mono (B.regularize_le (lt_add_of_pos_right _ ht)) (B.le_regularize s)).trans hl

variable [P.Saturated] (q : X ⟶ Y) [Epi q]

def quotient (hq : B.IsClosed (kernelSubobject q)) : Gauge Y :=
  ⟨B.toBalls.quotient q hq, B.complete.quotient q hq⟩

@[simp] theorem quotient_ball (hq) (r) : (B.quotient q hq).ball r = (B.ball r).image q := rfl

theorem IsLC.quotient {B : Gauge X} (hq) (h : B.IsLC) : (B.quotient q hq).IsLC := by
  intro s hs ε hε
  filter_upwards [h s hs ε hε] with t ht
  exact (h_image_le ..).trans ht

end Gauge


namespace Banach

variable [P.Saturated] (B : Banach 𝕜 X) (q : X ⟶ Y) [Epi q]

/-- Banach quotient, given a compatible scalar action. -/
def quotient (hq : B.IsClosed (kernelSubobject q)) (s : Scalars 𝕜 Y)
    (hs : B.scalar.Inter s q) : Banach 𝕜 Y where
  toGauge := (B.toGauge.quotient q hq).regularize
  rightCont := Balls.regularize_rightCont _
  scalar := s
  scalar_ball a r := by
    let Q := B.toBalls.quotient q hq
    rw [← Part.image_le_iff_le_preimage]
    change (Q.regularize.ball _).image _ ≤ Q.regularize.ball _
    rw [Balls.regularize_ball Q (‖a‖ * r)]
    refine le_iInf fun t => le_iInf fun ht => ?_
    obtain ⟨r', hr, hr'⟩ : ∃ r', r < r' ∧ ‖a‖ * r' < t := by
      have hl : Tendsto (‖a‖ * ·) (𝓝[>] r) (𝓝 (‖a‖ * r)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.mul tendsto_id))
      exact (eventually_mem_nhdsWithin.and (hl.eventually (gt_mem_nhds ht))).exists
    refine (Part.image_mono _ (Q.regularize_le hr)).trans ?_
    change ((B.ball _).image _).image _ ≤ (B.ball _).image _
    rw [← Part.image_comp, ← hs.comm, Part.image_comp, B.image_ball_scalar]
    exact Part.image_mono _ (B.ball_mono hr'.le)

theorem quotient_ball (hq s hs) (r) :
    (B.quotient q hq s hs).ball r = ⨅ t, ⨅ _ : r < t, (B.ball t).image q := rfl

@[simp] theorem quotient_scalar (hq s hs) :
    (B.quotient q hq s hs).scalar = s := rfl

theorem image_le_quotient (hq s hs) (r) :
    (B.ball r).image q ≤ (B.quotient q hq s hs).ball r :=
  (B.toBalls.quotient q hq).le_regularize _

theorem quotient_le_image (hq s hs) {r t} (h : r < t) :
    (B.quotient q hq s hs).ball r ≤ (B.ball t).image q :=
  (B.toBalls.quotient q hq).regularize_le h

theorem closed_quotient_iff (hq s hs) (A : Y.Part) :
    (B.quotient q hq s hs).Closed A ↔ B.Closed (A.preimage q) :=
  ((B.toBalls.quotient q hq).regularize_closed _).trans (B.toBalls.closed_quotient_iff _ _ _)

end Banach
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
