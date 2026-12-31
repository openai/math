module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PM.EstimateForInstantaneousFlake

/-! # One variation on a panel

On an arbitrary subinterval, assume pair and velocity estimates at
sources. At the frozen panel, even with a further offset, recover a
small price on the residue. Also an optional version with the
response recorded to higher accuracy. The prices account for the
regularization at the terminal endpoint.

Outline:
* Hold a terminal time `z` fixed and differentiate the parametrix
  prediction along the **initial time** `t`: `filterPair` convolves
  the cell field at t with the frozen kernel to z. Optionally debit
  the self response `echo`. This gives `pulse` (`Arc.pulse_deriv`).
* `Arc.flake_int`: flux representation of the pulse, integrating
  on the instantaneous kernel ellipsoid.
* On an `Offer`, the pulse has cheap gauge price, times a rate
  (log-det derivative). Budget by MVT in the gauge.
* The smearing error on the terminal value is so small it can pay
  any fee.

Results `Offer.variation`, `Offer.residue` (no response recorded).
The pulse includes the cutoff defect and all mismatches. There is no
further Duhamel iteration here: the bootstrap with gauge prices in
`Proof` accounts for many possible fees of input modes without
tracking individual compositions.

-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric Filter _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Purify.PM

open IBP Brush
variable {p : TierBudgets}

namespace Scene

variable {l : Scene p} {X x y : R3} {n : Panel p} {a z t : ℝ} {P : Frame}

def Ell (p : TierBudgets) (P : Frame) := P.point '' disk p

lemma ell_compact : IsCompact (Ell p P) :=
  (isCompact_closedBall ..).image P.point_cont

lemma ell_volume :
    volume.real (Ell p P) ≤ p.tierBudget 156002 * P.vol := by
  have h := P.integral_image (fun _ => (1 : ℝ))
    (show MeasurableSet (disk p) from measurableSet_closedBall)
  rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one] at h
  exact h.le.trans (mul_le_mul_of_nonneg_right (disk_volume p) P.vol_pos.le)

variable (l)

def cloudSet := closedBall (0 : R3) l.cut

lemma cloud_norm {w} (hw : w ∈ l.cloudSet) : ‖w‖ ≤ l.cut :=
  mem_closedBall_zero_iff.mp hw

def windowP (X t z) (P) := (l.sky X).Window p t z l.cut P

/-- Response integrand in time. -/
def echo (note X t z) :=
  act (l.fog X t z) (l.taken note t)

def filterPair (b X t z) :=
  act (l.fog X t z) (l.Z b t)

def kick (b X t z w y) :=
  l.fog X t z w • l.rhs b t y + (l.sky X).dt p t z w • l.Z b t y

def pulse (b note X t z y) :=
  (∫ w in l.cloudSet, l.kick b X t z w (y + w)) - l.echo note X t z y

structure Arc (X : R3) (a z : ℝ) : Prop where
  room : l.d.Room X
  lo : l.toProjector.a ≤ a
  hi : z ≤ l.b
  le : a ≤ z

variable {l}

namespace windowP
variable (h : l.windowP X t z P)
include h

lemma ell : Ell p P ⊆ l.cloudSet :=
  fun _ ⟨_, hv, he⟩ => he ▸ ball_subset_closedBall (h.fits hv)

lemma law : l.fog X t z = P.law p := h.fog

lemma off {w} (hw : w ∉ Ell p P) : l.fog X t z w = 0 := by
  rw [h.law]
  by_contra he
  exact hw (P.support p (subset_tsupport _ he))

lemma off_dt {w} (hw : w ∉ Ell p P) : (l.sky X).dt p t z w = 0 := by
  rw [h.dt]
  by_contra he
  exact hw (P.dt_support p _ _ he)

lemma test : Test (Ell p P) (l.fog X t z) :=
  ⟨ell_compact, by rw [h.law]; exact P.law_smooth p, fun _ => h.off⟩

lemma wash : Wash (l.fog X t z) l.cut 1 := h.law.symm ▸ h.fits.wash

end windowP

namespace Arc
variable (r : l.Arc X a z)
include r

lemma time : Icc a z ⊆ l.I := Icc_subset_Icc r.lo r.hi

lemma center : X ∈ l.S.dom := r.room (mem_ball_self (by norm_num))

lemma clear : (l.sky X).Clear p a z l.cut := (l.clear r.center).mono r.lo r.hi

lemma frame (ht : t ∈ Icc a z) : ∃ P, l.windowP X t z P :=
  l.window r.center (r.lo.trans ht.1) r.hi ht.2

omit r in
lemma shift (hy : ‖y - X‖ ≤ 110) {w} (hw : w ∈ l.cloudSet) : y + w ∈ ball X 200 := by
  rw [mem_ball, dist_eq_norm, add_sub_right_comm]
  exact (norm_add_le ..).trans_lt ((add_le_add hy
    (show ‖w‖ ≤ 1 by payfund [l.cloud_norm hw])).trans_lt (by norm_num))

lemma act_int (ht : t ∈ Icc a z) (f : R3 → R3) (y) :
    act (l.fog X t z) f y = ∫ w in l.cloudSet, l.fog X t z w • f (y + w) := by
  obtain ⟨_, h⟩ := r.frame ht
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by
    rw [h.off (fun hu => hw (h.ell hu)), zero_smul])

lemma cont :
    ContinuousOn (fun e : ℝ × R3 => l.fog X e.1 z e.2) (Icc a z ×ˢ l.cloudSet) :=
  (r.clear.fog_cont r.le).mono (prod_mono Subset.rfl (subset_univ _))

lemma cont_dt :
    ContinuousOn (fun e : TimeR × R3 => (l.sky X).dt p e.1.time z e.2)
      (rightSpan (Icc a z) l.cloudSet) :=
  (r.clear.dt_cont r.le).mono (prod_mono Subset.rfl (subset_univ _))

lemma maps (hy : ‖y - X‖ ≤ 110) :
    MapsTo (fun e => (e.1, y + e.2)) (Icc a z ×ˢ l.cloudSet) (l.I ×ˢ l.S.dom) :=
  fun _ he => ⟨r.time he.1, r.room (shift hy he.2)⟩

variable [KernelTheory]

lemma cont_kick (hy : ‖y - X‖ ≤ 110) (b) :
    ContinuousOn (fun e : TimeR × R3 => l.kick b X e.1.time z e.2 (y + e.2))
      (rightSpan (Icc a z) l.cloudSet) := by
  have hm : MapsTo (fun e => (e.1, y + e.2)) (rightSpan (Icc a z) l.cloudSet) l.RD :=
    fun _ he => ⟨r.time he.1, r.room (shift hy he.2)⟩
  have cp : Continuous (fun e : TimeR × R3 => (e.1, y + e.2)) := by fun_prop
  have hg := r.cont.comp (f := fun e : TimeR × R3 => (e.1.time, e.2))
    ((TimeR.continuous_time.comp continuous_fst).prodMk continuous_snd).continuousOn
    (show MapsTo _ (rightSpan (Icc a z) l.cloudSet) _ from fun _ he => he)
  exact (hg.smul ((l.cont_rhs b).comp cp.continuousOn hm)).add (r.cont_dt.smul
    ((l.r_cx (l.domain.pair b)).continuousOn.comp cp.continuousOn hm))

lemma deriv (hy : ‖y - X‖ ≤ 110) (b) :
    HasDerivR (fun t => l.filterPair b X t z y)
      (fun t => ∫ w in l.cloudSet, l.kick b X t z w (y + w)) (Icc a z) := by
  refine (commute_integral
    (f := fun t w => l.fog X t z w • l.Z b t (y + w))
    (g := fun t w => l.kick b X t z w (y + w))
    volume ordConnected_Icc (isCompact_closedBall ..)
    (r.cont.smul ((l.domain.pair b).continuousOn.comp
      (continuousOn_fst.prodMk (continuousOn_const.add continuousOn_snd)) (r.maps hy)))
    (r.cont_kick hy b) ?_).congr (fun t ht => r.act_int ht _ y) (fun _ _ => rfl)
  intro w hw
  have hg := ((l.dynamics (r.room (shift hy hw)) b).mono r.time)
  have hf := r.clear.fog_deriv r.le w
  exact ⟨hf.cont.smul hg.cont, fun t ht => (hf.deriv t ht).smul (hg.deriv t ht)⟩

omit r in
private lemma taken_cont (note) :
    ContinuousOn (Function.uncurry (l.taken note)) (l.I ×ˢ l.S.dom) := by
  cases note
  · exact continuousOn_const
  · exact l.cx_source.continuousOn

lemma cont_record (note) :
    ContinuousOn (fun e : R3 × ℝ × R3 =>
      l.fog X e.2.1 z e.1 • l.taken note e.2.1 (e.2.2 + e.1))
      (l.cloudSet ×ˢ (Icc a z ×ˢ closedBall X 110)) := by
  let S := l.cloudSet ×ˢ (Icc a z ×ˢ closedBall X 110)
  have hm : MapsTo (fun e => (e.2.1, e.2.2 + e.1)) S (l.I ×ˢ l.S.dom) :=
    fun _ he => ⟨r.time he.2.1, r.room (shift (by simpa [dist_eq_norm] using he.2.2) he.1)⟩
  have h := (taken_cont (l := l) note).comp
    (continuousOn_snd.fst.prodMk (continuousOn_snd.snd.add continuousOn_fst)) hm
  have hg : MapsTo (fun e => (e.2.1, e.1)) S (Icc a z ×ˢ l.cloudSet) :=
    fun _ he => ⟨he.2.1, he.1⟩
  have h' := r.cont.comp (continuousOn_snd.fst.prodMk continuousOn_fst) hg
  exact h'.smul h

lemma cont_echo (note) :
    ContinuousOn (fun e => l.echo note X e.1 z e.2) (Icc a z ×ˢ closedBall X 110) :=
  (continuousOn_compact_integral
    (g := fun w (e : ℝ × R3) => l.fog X e.1 z w • l.taken note e.1 (e.2 + w)) (μ := volume)
    (show IsCompact l.cloudSet from isCompact_closedBall ..) (r.cont_record note)).congr
      (fun e he => r.act_int he.1 (l.taken note e.1) e.2)

variable (hy : ‖y - X‖ ≤ 110)
include hy

lemma pulse_deriv (b note) :
    HasDerivR (fun t => l.filterPair b X t z y - ∫ s in a..t, l.echo note X s z y)
      (fun t => l.pulse b note X t z y) (Icc a z) := by
  have hc : ContinuousOn (fun t => l.echo note X t z y) (Icc a z) :=
    (r.cont_echo note).comp (f := fun t => (t, y))
      (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht, by simpa [dist_eq_norm]⟩)
  exact (r.deriv hy b).sub ((continuousOnR_of_continuousOn hc).hasDerivR_integral
    (hc.intervalIntegrable_of_Icc r.le))

variable (ht : t ∈ Icc a z) (b note : Bool)
include ht

private def pay (l : Scene p) (b note X t z y w) :=
  l.kick b X t z w (y + w) - l.fog X t z w • l.taken note t (y + w)

private lemma pay_int (h : l.windowP X t z P) :
    IntegrableOn (pay l b note X t z y) (Ell p P) ∧
    l.pulse b note X t z y = ∫ w in Ell p P, pay l b note X t z y w := by
  have hc : IsCompact l.cloudSet := isCompact_closedBall ..
  have ha : IntegrableOn (fun w => l.kick b X t z w (y + w)) l.cloudSet :=
    ((r.cont_kick hy b).comp (f := fun w => (TimeR.mk t, w))
      (continuousOn_const.prodMk continuousOn_id) (fun _ hw => ⟨ht, hw⟩)).integrableOn_compact hc
  have hb : IntegrableOn (fun w => l.fog X t z w • l.taken note t (y + w)) l.cloudSet :=
    ((r.cont_record note).comp (f := fun w => (w, t, y))
      (continuousOn_id.prodMk continuousOn_const)
      (fun _ hw => ⟨hw, ht, by simpa [dist_eq_norm]⟩)).integrableOn_compact hc
  refine ⟨(ha.sub hb).mono_set h.ell, ?_⟩
  rw [pulse, echo, r.act_int ht, ← integral_sub ha hb]
  change ∫ w in l.cloudSet, pay l b note X t z y w = _
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hc.measurableSet h.ell ?_
  intro w hw
  rw [pay, kick, h.off hw.2, h.off_dt hw.2]
  simp

lemma flake_int (h : l.windowP X t z P) :
    IntegrableOn (fun w => l.flake b note X t P w (y + w)) (Ell p P) ∧
    l.pulse b note X t z y = ∫ w in Ell p P, l.flake b note X t P w (y + w) := by
  obtain ⟨hi, he⟩ := r.pay_int hy ht b note h
  rw [he]
  refine exchange hi ((l.move h.test (r.time ht)
    (fun w hw => r.room (shift hy (h.ell hw))) b).congr ell_compact.measurableSet ?_)
  intro w _
  dsimp only
  rw [pay, kick, h.dt, l.flake_eq, h.law]
  change (_ + cloudDt p P.cov P.d (l.Y t X) (l.wind t X) w • _ - _) - _ = _
  abel

end Arc

/-- The input offered on the interval. `x` panel center (distinct
from frozen center `X`). -/
structure Offer (l : Scene p) (n : Panel p) (note : Bool) (x : R3) (a z H F : ℝ)
    : Prop where
  permits {t : ℝ} (ht : t ∈ Icc a z) : permits l.o n.wide l.a l.b t
  bid {t : ℝ} (ht : t ∈ Icc a z) {w} (hw : ‖w‖ ≤ l.cut) : l.Bid n note t (x + w) H F

namespace Offer

variable {note : Bool} {H F : ℝ} (h : l.Offer n note x a z H F)
variable (r : l.Arc X a z) (hx : l.o.offset (x - X))
include h r

lemma one : 1 ≤ H := (h.bid ⟨le_rfl, r.le⟩ (w := 0) (by payfund [])).one
lemma error : l.dim ≤ F := (h.bid ⟨le_rfl, r.le⟩ (w := 0) (by payfund [])).error

include hx

omit h r in
lemma face (hy : y ∈ n.face x) : ‖y - X‖ ≤ 110 :=
  (norm_sub_le_norm_sub_add_norm_sub y x X).trans
    ((add_le_add (n.face_norm hy) hx.1).trans (by norm_num))

variable [FeeRule p] [Purse p] [KernelTheory] {b : Bool} (hn : note = true → b = false)
include hn

lemma pulse_quote (ht : t ∈ Icc a z) :
    n.Quote x (l.pulse b note X t z)
      (p.tierBudget 229650 * F * H * (1 + (l.sky X).rate p t z)) := by
  obtain ⟨P, hP⟩ := r.frame ht
  obtain ⟨j⟩ := l.now n (r.time ht) (h.permits ht)
  have he (y) (hy : y ∈ n.face x) := r.flake_int (face hx hy) ht b note hP
  let c := p.tierBudget 229600 * (1 + speed P.cov (l.Y t X)) * F * H / P.vol
  have hf (w) (hw : w ∈ Ell p P) :
      n.Quote x (fun y => l.flake b note X t P w (y + w)) c := by
    have hv := l.cloud_norm (hP.ell hw)
    exact ((h.bid ht hv).flake (j.site r.room hx hv) hn P hw).shift
  refine ((Panel.Quote.integral
    (f := fun w y => l.flake b note X t P w (y + w))
    (fun y hy => (he y hy).1)
    (integrableOn_const ell_compact.measure_lt_top.ne)
    (Eventually.mono (ae_restrict_mem ell_compact.measurableSet) hf)).mono ?_).congr
      (fun y hy => (he y hy).2)
  rw [setIntegral_const, hP.rate, smul_eq_mul]
  change _ * c ≤ _ * (1 + speed P.cov (l.Y t X))
  unfold c
  payfund [ell_volume (p := p) (P := P), measureReal_nonneg (μ := volume) (s := Ell p P),
    P.speed_nonneg (l.Y t X), h.one r, h.error r]

omit h r hx hn [FeeRule p] [Purse p] [KernelTheory] in
private lemma clock {g g' : ℝ → ℝ} {I}
    (hg : HasDerivR g g' I) (c : ℝ) :
    HasDerivR (fun t => c * (t + g t)) (fun t => c * (1 + g' t)) I := by
  have ht : HasDerivR (fun t => t) (fun _ => 1) I :=
    ⟨continuousOn_id, fun _ _ => (hasDerivAt_id' _).hasDerivWithinAt⟩
  exact (ht.add hg).map (ContinuousLinearMap.lsmul ℝ ℝ c)

lemma passage :
    n.Quote x (fun y => l.filterPair b X z z y - l.filterPair b X a z y -
      ∫ t in a..z, l.echo note X t z y) (p.tierBudget 229700 * F * H) := by
  have hv := clock (r.clear.bill_deriv r.le) (p.tierBudget 229650 * F * H)
  refine ((Panel.increment r.le (f := fun t y =>
    l.filterPair b X t z y - ∫ s in a..t, l.echo note X s z y)
    (f' := fun t => l.pulse b note X t z)
    (fun y hy => r.pulse_deriv (face hx hy) b note) hv
    (fun _ ht => h.pulse_quote r hx hn ht)).mono ?_).congr ?_
  · rw [← mul_sub, add_sub_add_comm]
    have hz := ((r.clear.mono r.le le_rfl).bill_bound le_rfl)
    have ha := r.clear.bill_bound r.le
    refine (mul_le_mul_of_nonneg_left (add_le_add r.clear.time
      ((sub_le_self _ ha.1).trans hz.2)) (by payfund [h.one r, h.error r])).trans ?_
    payfund [h.one r, h.error r]
  · intro y _
    dsimp only
    rw [intervalIntegral.integral_same, sub_zero, sub_right_comm]

end Offer

lemma Arc.terminal (r : l.Arc X a z) (hx : l.o.offset (x - X)) (b) (n : Panel p) :
    n.Quote x (fun y => l.Z b z y - l.filterPair b X z z y) l.dim := by
  have hz : z ∈ Icc a z := ⟨r.le, le_rfl⟩
  obtain ⟨P, hP⟩ := r.frame hz
  let R := (p.bond 155300)⁻¹
  have hR : P.Fits p R :=
    fun _ hw => mem_ball_zero_iff.mpr ((hP.terminal rfl hw).trans_lt
      (by unfold R; payfund []))
  refine Panel.negligible (by payfund []) (fun y hy => ?_)
  have hy' := Offer.face hx hy
  have hb : ball y R ⊆ ball X 200 :=
    ball_subset_ball' (by rw [dist_eq_norm]; linarith [show R ≤ 1 by unfold R; payfund []])
  have hc : ContinuousOn (l.Z b z) (ball y R) :=
    fun _ hw => (l.pair_reg (r.time hz) (r.room (hb hw)) b).continuousAt.continuousWithinAt
  have hm := hR.wash.act_sub (x := y) (f := fun _ => l.Z b z y) continuousOn_const hc
  rw [act_const, P.law_mass, one_smul] at hm
  rw [filterPair, hP.law, ← hm, ← one_mul (l.dim / _)]
  refine hR.wash.norm_act (by payfund []) (fun w hw => ?_)
  have hwy : ‖y - w‖ < R := by rw [← dist_eq_norm, dist_comm]; exact hw
  exact (l.Z_slope (r.time hz) r.room (hb hw)
    (hb (mem_ball_self (by unfold R; payfund []))) b).trans (by unfold R at hwy; payfund [hwy])

variable [FeeRule p] [Purse p] [KernelTheory] {note b : Bool} {H F : ℝ}

lemma Offer.variation (h : l.Offer n note x a z H F)
    (r : l.Arc X a z) (hx : l.o.offset (x - X)) (hn : note = true → b = false) :
    n.Quote x (fun y => l.Z b z y - l.filterPair b X a z y -
      ∫ t in a..z, l.echo note X t z y) (p.tierBudget 229800 * F * H) :=
  (((r.terminal hx b n).add (h.passage r hx hn)).mono
    (by payfund [h.error r, h.one r])).congr (fun _ _ => by dsimp only; abel)

lemma Offer.residue (h : l.Offer n false x a z H F)
    (r : l.Arc X a z) (hx : l.o.offset (x - X)) (b) :
    n.Quote x (fun y => l.Z b z y - l.filterPair b X a z y) (p.tierBudget 229800 * F * H) := by
  refine (h.variation r hx (b := b) (by simp)).congr (fun y _ => ?_)
  simp [echo, taken, act]

end Scene
end VorticityPreparation.LayerGeneration.Purify.PM

end

end OAI.MathematicalPhysics.NavierStokes
