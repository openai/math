module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePeriods
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Support
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet

/-!
# Radial trial functions

Internals:

* radial MVT, normals, pinning the trace;
* frozen comparison of trial functions (including on arbitrary time
  slabs);
* `escape`: the minimum speed, Hamiltonian formula.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Extensions

open Set _root_.Filter Topology

variable {k j : ℕ∞} {s : Side}

/-! ## Radial calculus -/

section
variable {g : GField} {I : Set ℝ} {h : Horizon} {f : X 4 → ℝ} {x : X 4} {c L : ℝ}

namespace CertAux

abbrev out (f : X 4 → ℝ) (x : X 4) := fderiv ℝ f x (radial x)

lemma reg_radial (hp : 0 < rad x) : CAt k radial x :=
  contDiffAt_const.xcons ((contDiffAt_ang (rad_pos.mp hp)).comp x contDiffAt_id.xtail)

lemma ray_self (x : X 4) : ray x (rad x) = x := by simp [ray, dir, rad]

lemma ray_time (x : X 4) (r : ℝ) : ray x r 0 = x 0 := X.cons_zero ..

lemma ray_dir (x : X 4) {r : ℝ} (hr : 0 < r) : dir (ray x r) = dir x := by
  rw [dir, X.tail_cons, ang_smul hr, dir, ang_ang]

lemma ray_rad (hp : 0 < rad x) {r : ℝ} (hr : 0 < r) : rad (ray x r) = r := by
  rw [rad_cons, len_smul, abs_of_pos hr, dir, len_ang (rad_pos.mp hp), mul_one]

lemma ray_deriv (x : X 4) (r : ℝ) : HasDerivAt (ray x) (radial x) r := by
  have d := (hasDerivAt_id' r).smul_const (dir x)
  rw [one_smul] at d
  exact (hasDerivAt_const r (x 0)).xcons d

lemma out_deriv {r : ℝ} (hr : 0 < r) (df : DifferentiableAt ℝ f (ray x r)) :
    HasDerivAt (fun t => f (ray x t)) (out f (ray x r)) r := by
  have e : radial (ray x r) = radial x := congrArg (X.cons 0) (ray_dir x hr)
  rw [out, e]
  exact df.hasFDerivAt.comp_hasDerivAt _ (ray_deriv ..)

lemma foot_eq (h : Horizon) (x : X 4) : foot h x = x - gap h x • radial x := by
  rw [eq_sub_iff_add_eq, foot, ray, radial, ← X.cons_smul, ← X.cons_add, mul_zero, add_zero,
    dir, ← add_smul, gap, add_sub_cancel]
  exact ray_self x

lemma foot_time (h : Horizon) (x : X 4) : foot h x 0 = x 0 := ray_time ..

lemma foot_self (he : gap h x = 0) : foot h x = x := by
  rw [foot_eq, he, zero_smul, sub_zero]

lemma ray_mvt {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (d : ∀ r ∈ uIcc a b, DifferentiableAt ℝ f (ray x r)) :
    ∃ r ∈ uIcc a b, f (ray x b) - f (ray x a) = out f (ray x r) * (b-a) :=
  mvt_uIcc fun r hr => out_deriv ((lt_min ha hb).trans_le hr.1) (d r hr)

end CertAux

open CertAux

namespace IsHorizon
variable (hh : IsHorizon k s g I h)
include hh

lemma ray_height (x : X 4) {r : ℝ} (hr : 0 < r) : h (ray x r) = h x :=
  (hh.radial_smul _ _ hr).trans (hh.radial x).symm

lemma foot_gap_of (hp : 0 < rad x) (hx : 0 < h x) : gap h (foot h x) = 0 := by
  rw [gap, foot, ray_rad hp hx, hh.ray_height x hx, sub_self]

variable (ht : x 0 ∈ I)
include ht

lemma span : h x ∈ Ioo (0:ℝ) 1 :=
  Ioo_subset_Ioo (by norm_num) (by norm_num) (hh.range x ht)

lemma foot_gap (hp : 0 < rad x) : gap h (foot h x) = 0 := hh.foot_gap_of hp (hh.span ht).1

lemma high_pos (hz : 0 ≤ gap h x) : 0 < rad x :=
  (hh.span ht).1.trans_le (sub_nonneg.mp hz)

lemma gap_span (he : gap h x = 0) : rad x ∈ Ioo (0:ℝ) 1 :=
  (sub_eq_zero.mp he) ▸ hh.span ht

lemma graph_mem (he : gap h x = 0) : x ∈ tube 1 :=
  (hh.gap_span ht he).2.le

lemma foot_mem (hp : 0 < rad x) : foot h x ∈ tube 1 :=
  hh.graph_mem (by rwa [foot_time]) (hh.foot_gap ht hp)

lemma reg_foot (hp : 0 < rad x) : CAt k (foot h) x := by
  rw [funext (foot_eq h)]
  exact contDiffAt_id.sub ((hh.reg_gap ht hp).smul (reg_radial hp))

lemma moves_foot (hk : 1 ≤ k) (he : gap h x = 0) (v : X 4) :
    Moves (foot h) x v x (v - fderiv ℝ (gap h) x v • Cyl.radial x) := by
  have p := (hh.gap_span ht he).1
  have n := (Moves.id x v).sub ((Moves.of_diff ((hh.reg_gap ht p).diff hk)).smul
    (Moves.of_diff ((reg_radial p).diff hk)))
  rw [← funext (foot_eq h), he] at n
  simpa only [zero_smul, sub_zero, zero_add] using n

/-- If trace on graph has a critical point, ambient derivative is along gap derivative. -/
lemma critical (hk : 1 ≤ k) (he : gap h x = 0) (df : DifferentiableAt ℝ f x)
    (hz : fderiv ℝ (f ∘ foot h) x = 0) (v : X 4) :
    fderiv ℝ f x v = out f x * fderiv ℝ (gap h) x v := by
  have n := hh.moves_foot ht hk he v
  have eq := (n.trans (.of_diff df)).velocity
  change fderiv ℝ (f ∘ foot h) x v = _ at eq
  rw [hz, zero_apply, map_sub, map_smul, smul_eq_mul, mul_comm] at eq
  exact sub_eq_zero.mp eq.symm

end IsHorizon

lemma Cert.foot_val (hc : Cert k s g I h f c) (ht : x 0 ∈ I)
    (hh : IsHorizon j s g I h) (hp : 0 < rad x) : f (foot h x) = 0.25 :=
  (hc.eq _ (by rwa [foot_time]) (hh.foot_mem ht hp)).mpr (hh.foot_gap ht hp)

/-! ## Pinning -/

namespace CertAux

/-- Correctly anchored trial (trace condition as germs, to differentiate). -/
structure Pin (k : ℕ∞) (I : Set ℝ) (h : Horizon) (f : X 4 → ℝ) : Prop where
  reg (x : X 4) : x 0 ∈ I → x ∈ tube 1 → CAt k f x
  rim (x : X 4) : x 0 ∈ I → x ∈ tube 1 → 0.49 ≤ rad x → f x = rad x
  trace (x : X 4) : x 0 ∈ I → 0 < rad x → ∀ᶠ y in 𝓝 x, f (foot h y) = 0.25

namespace Pin
variable (hf : Pin k I h f)
include hf

lemma lower (hk : j ≤ k) : Pin j I h f :=
  ⟨fun _ t x => (hf.reg _ t x).lower hk, hf.rim, hf.trace⟩

lemma value (ht : x 0 ∈ I) (hp : 0 < rad x) : f (foot h x) = 0.25 :=
  (hf.trace x ht hp).self_of_nhds

lemma normal (hh : IsHorizon 1 s g I h) (hk : 1 ≤ k) (ht : x 0 ∈ I)
    (he : gap h x = 0) (v : X 4) :
    fderiv ℝ f x v = out f x * fderiv ℝ (gap h) x v := by
  refine hh.critical ht le_rfl he ((hf.reg _ ht (hh.graph_mem ht he)).diff hk) ?_ v
  have eq : f ∘ foot h =ᶠ[𝓝 x] fun _ => 0.25 := hf.trace x ht (hh.gap_span ht he).1
  rw [eq.fderiv_eq, fderiv_fun_const]
  rfl

end Pin

lemma rise_reg (r) : CAt k rise r :=
  Real.smoothTransition.contDiff.contDiffAt.comp r
    (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))

lemma band_reg (r) : CAt k band r :=
  (rise_reg r).mul ((rise_reg _).comp r (contDiffAt_const.sub contDiffAt_id))

lemma rise_zero {r} (hr : r ≤ 0.10) : rise r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma rise_one {r} (hr : 0.20 ≤ r) : rise r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma low_adapt (h : Horizon) (f : X 4 → ℝ) (hx : rad x < 0.10) :
    adapt h f =ᶠ[𝓝 x] f := by
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx)] with y j
  rw [adapt, band, rise_zero j.le, zero_mul, zero_mul, sub_zero]

lemma adapt_eq_of (tr : ∀ x, 0 < rad x → f (foot h x) = 0.25) : adapt h f = f := by
  ext x
  by_cases hp : 0 < rad x
  · rw [adapt, tr x hp, sub_self, mul_zero, sub_zero]
  · exact (low_adapt h f (by linarith : rad x < 0.10)).eq_of_nhds

lemma Pin.adapt_eq (hf : Pin k univ h f) : adapt h f = f :=
  adapt_eq_of fun _ => hf.value trivial

lemma pin_adapt (hh : IsHorizon k s g I h) (hf : Trial k f) :
    Pin k I h (adapt h f) where
  reg x ht hx := by
    have r := hf.reg _ hx
    by_cases hp : 0 < rad x
    · have rf := (hf.reg _ (hh.foot_mem ht hp)).comp x (hh.reg_foot ht hp)
      exact r.sub (((band_reg _).comp x (rad_cAt hp)).mul (rf.sub contDiffAt_const))
    · exact r.congr_of_eventuallyEq (low_adapt h f (by linarith))
  rim x _ hx hr := by
    rw [adapt, band, rise_zero (r := 0.50 - rad x) (by linarith only [hr]), mul_zero,
      zero_mul, sub_zero, hf.rim _ hx hr]
  trace x ht hp := by
    have j := hh.range x ht
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hp),
      (hh.reg _ ht hp).continuousAt.eventually (Ioo_mem_nhds j.1 j.2)] with y p b
    have n : 0 < h y := b.1.trans' (by norm_num)
    have r : rad (foot h y) = h y := ray_rad p n
    rw [adapt, foot_self (hh.foot_gap_of p n), band, r, rise_one (by linarith only [b.1]),
      rise_one (by linarith only [b.2]), one_mul, one_mul, sub_sub_cancel]

end CertAux

lemma Cert.pin (hc : Cert k s g univ h f c) (hh : IsHorizon j s g univ h) :
    Pin k univ h f where
  reg := hc.reg
  rim := hc.rim
  trace x _ hp := by
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hp)] with y p
    exact hc.foot_val trivial hh p

namespace CertAux

lemma period_tail (L : ℝ) : Periodic X.tail L :=
  fun x => by rw [X.tail_add, X.tail_cons, add_zero]
lemma period_radial (L : ℝ) : Periodic radial L := fun x =>
  congrArg (X.cons 0) (congrArg ang (period_tail L x))

end CertAux
end

/-! ## Frozen comparison -/

namespace CertAux

abbrev shift (b : ℝ) : X 4 := X.cons b 0

variable {B : ℋ ℝ} {x : ℋ (X 4)} {x₀ : X 4}

lemma at_cons {t : ℋ ℝ} {t₀ : ℝ} {y : ℋ (X 3)} {y₀ : X 3}
    (ct : Cv (t-B) t₀) (cy : Cv y y₀) :
    Cv (X.cons t y - shift B) (X.cons t₀ y₀) := by
  simpa only [shift, ← X.cons_sub, sub_zero] using ct.xcons cy

lemma fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u₀ : X 4 → E}
    (c : Cv (x - shift B) x₀) (per : Ev (Periodic u₀ B)) (r : CAt k u₀ x₀) :
    CvJet k u₀ x u₀ x₀ := by
  exact ((CvJet.sub_id c).smooth r).congr
    (per.mono fun hp => Eventually.of_forall fun y => (Function.Periodic.sub_eq hp y).symm)
    EventuallyEq.rfl

/-- Events in comparison domain, converging in shifted coordinates. -/
structure Fits (I : ℋ (Set ℝ)) (B : ℋ ℝ) (x : ℋ (X 4)) (x₀ : X 4) : Prop where
  cv : Cv (x - shift B) x₀
  slab : Ev (x 0 ∈ I)
  inside : Ev (x ∈ tube 1)

variable {I : ℋ (Set ℝ)}

namespace Fits
variable (p : Fits I B x x₀)
include p

lemma time : Cv (x 0 - B) (x₀ 0) := by
  simpa only [Pi.sub_apply, shift, X.cons_zero] using p.cv.post (continuous_apply 0).continuousAt
lemma tail : Cv (X.tail x) (X.tail x₀) := by
  simpa only [X.tail_sub, shift, X.tail_cons, sub_zero] using p.cv.xtail

lemma radius : Cv (rad x) (rad x₀) := p.tail.post continuous_len.continuousAt

lemma pos (hp : 0 < rad x₀) : Ev (0 < rad x) := p.radius.ev (lt_mem_nhds hp)

lemma ref : x₀ ∈ tube 1 :=
  p.radius.mem_closed (s := Iic 1) isClosed_Iic p.inside

lemma radJet (k : ℕ∞) (hp : 0 < rad x₀) : CvJet k rad x rad x₀ :=
  fixed p.cv (.all periodic_rad_add) (rad_cAt hp)
lemma radialJet (k : ℕ∞) (hp : 0 < rad x₀) : CvJet k radial x radial x₀ :=
  fixed p.cv (.all (period_radial B)) (reg_radial hp)

lemma footJet {h : ℋ Horizon} {h₀ : Horizon} (hp : 0 < rad x₀) (j : CvJet k h x h₀ x₀) :
    CvJet k (fun y => CertAux.foot h y - shift B) x (CertAux.foot h₀) x₀ := by
  rw [funext (foot_eq h₀)]
  apply ((CvJet.sub_id p.cv).sub (((p.radJet k hp).sub j).smul (p.radialJet k hp))).congr _ EventuallyEq.rfl
  evt []
  exact Eventually.of_forall fun y => by dsimp only; rw [foot_eq, sub_right_comm]; rfl

lemma hor {h : ℋ Horizon} {h₀ : Horizon}
    (j : HorCmp k h B h₀) (hp : 0 < rad x₀) : CvJet k h x h₀ x₀ := by
  simpa only [X.cons_tail] using j p.time p.tail (rad_pos.mp hp)

lemma cert {h : ℋ Horizon} {h₀ : Horizon}
    (j : CertCmp k h B h₀) : CvJet k h x h₀ x₀ := by
  simpa only [X.cons_tail] using j p.time p.tail p.inside

lemma met {g : ℋ GField} {g₀ : GField}
    (j : MetCmp k g B g₀) : CvJet k g x g₀ x₀ := by
  simpa only [X.cons_tail] using j p.time p.tail p.inside

end Fits

abbrev Maps (k : ℕ∞) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : ℋ (Set ℝ)) (B : ℋ ℝ) (f : ℋ (X 4 → E)) (f₀ : X 4 → E) :=
  ∀ {x : ℋ (X 4)} {x₀}, Fits I B x x₀ → CvJet k f x f₀ x₀

abbrev Hor (k : ℕ∞) (I : ℋ (Set ℝ)) (B : ℋ ℝ) (h : ℋ Horizon) (h₀ : Horizon) :=
  ∀ {x : ℋ (X 4)} {x₀}, Fits I B x x₀ → 0 < rad x₀ → CvJet k h x h₀ x₀

variable {g : ℋ GField} {g₀ : GField} {h f : ℋ Horizon} {h₀ f₀ : Horizon}

lemma cmp_of_map (j : Maps k univ B f f₀) : CertCmp k f B f₀ := by
  intro t t₀ y y₀ ct cy hy
  exact j ⟨at_cons ct cy, .all trivial, hy⟩

lemma Fits.shrink (p : Fits I B x x₀) (a : Ev (IsHorizon j s g I h)) (hp : 0 < rad x₀)
    (c : Cv (foot h x - shift B) (foot h₀ x₀)) :
    Fits I B (foot h x) (foot h₀ x₀) where
  cv := c
  slab := by simp only [foot_time]; exact p.slab
  inside := by evt [a, p.slab, p.pos hp] with m ht r; exact m.foot_mem ht r

lemma adapt_cmp (a : Ev (IsHorizon j s g I h))
    (hh : Hor k I B h h₀) (hf : Maps k I B f f₀) :
    Maps k I B (adapt h f) (adapt h₀ f₀) := by
  intro x x₀ p
  by_cases hp : 0 < rad x₀
  · have r := p.radJet k hp
    have c := p.footJet hp (hh p hp)
    have ffoot := (hf (p.shrink a hp c.val)).comp_shift c
    exact (hf p).sub ((r.smooth (band_reg _)).mul (ffoot.sub (.const (cvK _))))
  · have l : rad x₀ < 0.10 := by linarith
    exact (hf p).congr ((p.radius.ev (gt_mem_nhds l)).mono fun lt => low_adapt _ _ lt)
      (low_adapt _ _ l)

variable {δ : ℋ ℝ}

lemma cv_close {E : Type} [NormedAddCommGroup E] {y z : ℋ E} {z₀ : E}
    (c : Cv δ 0) (cz : Cv z z₀) (h : Ev (‖y-z‖ ≤ δ)) : Cv y z₀ := by
  have d : Cv (y-z) 0 := squeeze_zero_norm' h c
  simpa using d.add cz

lemma close {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u₀ : X 4 → E}
    (p : Cv (x - shift B) x₀) (per : Ev (Periodic u₀ B)) (r : CAt k u₀ x₀)
    (c : Cv δ 0) {u : ℋ (X 4 → E)}
    (j : Ev (CAt k u x ∧ ∀ w, w.length ≤ k → ‖pds w u x - pds w u₀ x‖ ≤ δ)) :
    CvJet k u x u₀ x₀ :=
  ⟨.of_ev (j.mono fun a => a.1), r, fun w l =>
    cv_close c ((fixed p per r).cv w l) (j.mono fun a => a.2 w l)⟩

abbrev brim (x : X 4) := X.cons (x 0) (dir x)

lemma rad_brim {x : X 4} (hp : 0 < rad x) : rad (brim x) = 1 :=
  len_ang (rad_pos.mp hp)

lemma hor_close (c : Cv δ 0)
    (a : Ev (IsHorizon k s g I h ∧ ∀ y, rad y = 1 → y 0 ∈ I → ∀ w, w.length ≤ k →
      |pds w h y - pds w h₀ y| ≤ δ)) (a₀ : IsHorizon k s g₀ univ h₀)
    (per : Ev (Periodic h₀ B)) :
    Hor k I B h h₀ := by
  intro x x₀ p hp
  have j : CvJet k (fun y => brim y - shift B) x brim x₀ := by
    have eq : brim = foot (fun _ => 1) := by
      funext x
      simp only [foot, ray, one_smul, brim]
    rw [eq]
    exact p.footJet hp (.const (cvK _))
  refine ((close j.val per
    (a₀.reg _ trivial (by rw [rad_brim hp]; exact one_pos)) c ?_).comp_shift j).congr
    (a.mono fun h => Eventually.of_forall h.1.radial) (Eventually.of_forall a₀.radial)
  evt [a, p.slab, p.pos hp] with a ht p
  have t : brim x 0 ∈ I := by rwa [brim, X.cons_zero]
  exact ⟨a.1.reg _ t (by rw [rad_brim p]; exact one_pos), a.2 _ (rad_brim p) t⟩

end CertAux

/-! ## Speed -/

namespace CertAux

open Ray

def UnitVel (m : Mat 4) (v : X 4) := v 0 = 1 ∧ Future m dtCov v

lemma vel_cv {m : ℋ (Mat 4)} {v : ℋ (X 4)} {m₀ : Mat 4}
    (c : Cv m m₀) (hm : Temporal m₀) (h : Ev (UnitVel m v)) :
    ∃ w, Cv v w ∧ UnitVel m₀ w := by
  obtain ⟨C, hC, b⟩ := hm.norm_le
  have vc : Ev (v ∈ Metric.closedBall 0 C) := by
    evt [h, (c.prodMk_nhds (cvK _)).eventually b] with h j
    simpa [Metric.mem_closedBall, dtCov_dot, h.1] using j v h.2
  obtain ⟨w, -, cw⟩ := exists_cv_mem (isCompact_closedBall ..) vc
  exact ⟨w, cw, cvEqK (cw.post (continuous_apply 0).continuousAt) (h.mono fun x => x.1),
    future_of_tendsto c (cvK _) cw (h.mono fun x => x.2)⟩

abbrev push (q : Mat 4 × X 4) := -(q.2 0 + ham q.1 0 (X.tail q.2))
abbrev current (s : Side) (f : Horizon) : X 4 → X 4 :=
  fun x => s.sign • fun i => pd i f x
abbrev escape (s : Side) (g : GField) (f : Horizon) : Horizon :=
  fun x => push (g x, current s f x)

lemma current_dot (s : Side) (f : Horizon) (x v : X 4) :
    current s f x ⬝ᵥ v = s.sign * fderiv ℝ f x v := by
  rw [current, smul_dotProduct, smul_eq_mul, dotProduct_comm, fderiv_eq_sum]
  rfl

section
variable {g : GField} {I : Set ℝ} {h f : Horizon} {x : X 4}

lemma tail_ne (s : Side) (d : 0 < out f x) : X.tail (current s f x) ≠ 0 := by
  intro n
  have e := current_dot s f x (radial x)
  rw [X.dot_tail, n, zero_dotProduct, radial, X.cons_zero, mul_zero, add_zero] at e
  exact d.ne (by rw [← s.sign_cancel (out f x), out, radial, ← e, mul_zero])

lemma escape_le (s : Side) (f : Horizon) (hm : Temporal (g x)) (v) (hv : UnitVel (g x) v) :
    escape s g f x ≤ -s.sign * fderiv ℝ f x v := by
  rw [neg_mul, ← current_dot]
  refine neg_le_neg ?_
  exact (ham_bound hm _ hv.2).trans_eq (by rw [hv.1, mul_one])

lemma realizes (s : Side) (d : 0 < out f x) (hm : Temporal (g x)) :
    ∃ v, UnitVel (g x) v ∧ escape s g f x = -s.sign * fderiv ℝ f x v := by
  obtain ⟨a, b, e⟩ := ham_max hm (tail_ne s d)
  refine ⟨_, ⟨a, b.future⟩, ?_⟩
  rw [neg_mul, ← current_dot, e]

lemma current_normal (s : Side)
    (eq : ∀ v, fderiv ℝ f x v = out f x * fderiv ℝ (gap h) x v) :
    current s f x = out f x • normal s h x := by
  ext
  simp only [current, normal, Pi.smul_apply, smul_eq_mul, pd]
  rw [eq, mul_left_comm]

lemma escape_zero (hh : IsHorizon 1 s g I h) (ht : x 0 ∈ I) (he : gap h x = 0)
    (hm : Temporal (g x)) (d : 0 < out f x)
    (eq : ∀ v, fderiv ℝ f x v = out f x * fderiv ℝ (gap h) x v) :
    escape s g f x = 0 := by
  have light : Lightlike (g x) dtCov ((g x).inv.mv (current s f x)) := by
    rw [current_normal s eq, Mat.mv_smul]
    exact (hh.null _ ht he).smul d
  exact neg_eq_zero.mpr (ham_zero hm light).2

end

lemma push_reg {m : Mat 4} {n : X 4} (hm : Temporal m) (hn : X.tail n ≠ 0) :
    CAt ⊤ push (m, n) := by
  have H := ham_reg hm ((radicand_zero_pos hm).mpr hn)
  refine (ContDiffAt.add ?_ (H.comp (f := fun p => (p.1, 0, X.tail p.2)) (m, n) ?_)).neg
  · fun_prop
  · fun_prop

section
variable {x : ℋ (X 4)} {x₀ : X 4} {f : ℋ Horizon} {f₀ : Horizon}
  {g : ℋ GField} {g₀ : GField}

lemma current_jet (s : Side) (a : CvJet (k+1) f x f₀ x₀) :
    CvJet k (current s f) x (current s f₀) x₀ :=
  (.smul (.const (cvK _)) (.pi fun i => a.pd i le_rfl))

lemma escape_jet (s : Side) (a : CvJet (k+1) f x f₀ x₀) (b : CvJet k g x g₀ x₀)
    (hm : Temporal (g₀ x₀)) (d : 0 < out f₀ x₀) :
    CvJet k (escape s g f) x (escape s g₀ f₀) x₀ :=
  (b.prodMk (current_jet s a)).smooth ((push_reg hm (tail_ne s d)).lower le_top)

end

/-- Transfer a slope comparison from the positive side of a common zero. -/
lemma first_order {x : X 4} {u v : X 4 → ℝ} {a b c : ℝ} (hx : rad x < 1)
    (da : Moves u x (radial x) 0 a) (db : Moves v x (radial x) 0 b) (ha : 0 < a)
    (h : ∀ y ∈ tube 1, 0 < u y → c * u y ≤ v y) :
    c * a ≤ b := by
  have d := (da.diff.hasFDerivAt.hasLineDerivAt (radial x)).tendsto_slope_zero_right
  have e := (db.diff.hasFDerivAt.hasLineDerivAt (radial x)).tendsto_slope_zero_right
  simp only [da.velocity, db.velocity, da.value, db.value, sub_zero, smul_eq_mul] at d e
  have f : Tendsto (fun t : ℝ => rad (x + t • radial x)) (𝓝[>] 0) (𝓝 (rad x)) := by
    have q : ContinuousAt (fun t : ℝ => rad (x + t • radial x)) 0 :=
      continuous_rad.continuousAt.comp (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    simpa using tendsto_nhdsWithin_of_tendsto_nhds q
  refine le_of_tendsto_of_tendsto (d.const_mul c) e ?_
  filter_upwards [self_mem_nhdsWithin, d.eventually (lt_mem_nhds ha),
    f.eventually (gt_mem_nhds hx)] with t ht p r
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (h _ r.le (pos_of_mul_pos_right p (inv_pos.mpr ht).le)) (inv_pos.mpr ht).le

lemma out_escape {g : GField} {h f : Horizon} {c : ℝ}
    (hc : Cert 1 s g univ h f c) (hh : IsHorizon 1 s g univ h)
    (hm : ∀ x ∈ tube 1, Temporal (g x)) {x : X 4} (he : gap h x = 0)
    (d : DifferentiableAt ℝ (escape s g f) x) :
    0 < out (escape s g f) x := by
  have hx := hh.graph_mem trivial he
  have pos {y} (hy : y ∈ tube 1) (p : 0 ≤ gap h y) : 0 < out f y :=
    hc.pos.trans_le (hc.slope _ trivial hy p)
  have p := pos hx he.ge
  have ef := escape_zero hh trivial he (hm x hx) p ((hc.pin hh).normal hh le_rfl trivial he)
  refine (mul_pos hc.pos p).trans_le (first_order (u := fun y => f y - 0.25)
    (hh.gap_span trivial he).2 ?_ ((Moves.of_diff d).change ef rfl) p ?_)
  · refine ((Moves.of_diff ((hc.reg _ trivial hx).diff le_rfl)).sub (.const ..)).change ?_ (sub_zero _)
    exact sub_eq_zero.mpr ((hc.eq _ trivial hx).mpr he)
  · intro y hy high
    have a := (hc.ge trivial hy).mp (sub_pos.mp high).le
    obtain ⟨v, hv, eq⟩ := realizes s (pos hy a) (hm _ hy)
    rw [eq]
    exact hc.speed y trivial hy a _ hv.1 hv.2

end CertAux

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
