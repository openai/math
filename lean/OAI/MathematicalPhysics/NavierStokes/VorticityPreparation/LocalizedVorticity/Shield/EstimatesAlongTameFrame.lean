module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Shield.FundingEstimates
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
import OAI.Analysis.IncompressibleFlow.VolumePreserving.CompositionDistortion
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Torus
import OAI.Analysis.VectorCalculus.Pullback
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Divergence
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.Fourier.RectangularTorus.Lattice

/-! # Shield estimates along the tame frame

For an active run with a tether frame, compare arbitrary passengers
with transport governed by tether velocity in place of imposed velocity.
Forward direction: use the ramp weight to localize the effect of the
replacement and estimate passengers in a protected area away from
the seat; this includes a bound on the active run there. Reverse
direction: control actual passengers when the replacement is
particularly accurate on the region that matters to that passenger,
even if we also use a proxy instead of the self-field there.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric Filter
open scoped ContDiff FastVector Analysis.NormEstimates.FastNormed FastVorticity

namespace VorticityPreparation.LocalizedVorticity.Shield

open Transport LocalizedVorticity.Passive
open scoped Finance

/-! ## Importing the frame bounds -/

section
variable {c : Caps} [hW : Wallet c] {S : MotionSchedule} {A : Set R3} {G : Motion}

theorem Stage.frame (hs : Stage c S A) : Follows c S A (companionFrame c S A) := by
  apply Classical.epsilon_spec
  obtain ⟨u, ⟨w, hw⟩, he⟩ := hs.performs.2
  obtain ⟨F, h, hu⟩ := hw.tether
  change ∀ t ∈ S.I, S.H t = periodize c.pay.L _ at he
  rw [hW.L] at he
  have hl : 0 < c.L := by pay []
  have h8 : c.L / 8 < c.L / 2 := by pay []
  have s := h.supp.mono hW.supports
  have hp := s.periodization hl h8
  refine ⟨F.per c.L, ⟨hs.le, hs.duration, h.bound.to_periodic s hl h8, hp.per,
    hp.id hl (h.rest _ (by simp)), hp.id hl (h.rest _ (by simp))⟩, ?_, ?_, ?_⟩
  · intro t y hy
    have hx := s.symm.mapsTo_perBox h8 t hy
    exact ⟨_, hx, (hp.eq t hx).trans (F.apply_symm_apply ..)⟩
  · intro t x hx
    rw [hp.eq t hx]
    exact hW.radial (h.pose t) x
  · intro t ht x hx hout
    have supp : Function.support (u t) ⊆ closedBall 0 (c.L / 8) :=
      subset_trans (Function.support_subset_iff'.mpr (hw.field.supp t)) hW.supports
    have hy := s.mapsTo_perBox h8 t hx
    rw [he t ht, hp.eq t hx, s.velocity_per_apply hl h8 t hy, hu t x hout]
    exact periodize_of_mem hl h8 supp hy

abbrev toll (c : Caps) := c.pay.P ^ 10

namespace Rail

variable (h : Rail c S G)
include h

theorem B_jet (t k x) : JetBoundAt k 2 (toll c)⁻¹ (G.B t) x (toll c) :=
  (((h.bound.tame t x).fwd.jetNorm_B k x
    (mem_closedBall_self (by pay []))).shrink (by pay [])).weaken (by pay [])

theorem B (t x) : ‖G.B t x‖ ≤ toll c := (h.B_jet t 0 x).norm_le

theorem D (t x) : ‖G.D t x‖ ≤ toll c :=
  (h.bound.jetNorm_D t 0 x).norm_le.trans (by pay [])

theorem pull (t) (f : VF) (x) :
    ‖pullVec (G t) f x‖ ≤ toll c * ‖f (G t x)‖ :=
  (G.norm_pullVec ..).trans (mul_le_mul_of_nonneg_right (h.B t x) (norm_nonneg _))

theorem push (t) (f : VF) (x) :
    ‖f (G t x)‖ ≤ toll c * ‖pullVec (G t) f x‖ :=
  (G.norm_of_pullVec ..).trans (mul_le_mul_of_nonneg_right (h.D t x) (norm_nonneg _))

theorem noise_jet (t k x) :
    JetBoundAt k 2 (toll c)⁻¹ (noise c.V G t) x (c.V ^ (-0.99 : ℝ)) :=
  ((h.B_jet t k x).const_smul c.V⁻¹).weaken (by
    rw [Real.norm_of_nonneg (by pay [])]
    pay [])

theorem noise_jet2 (t x) :
    JetBoundAt 2 1 1 (noise c.V G t) x (c.V ^ (-0.98 : ℝ)) := by
  have ht : 1 ≤ toll c ^ 2 := by pay []
  exact ((((h.noise_jet t _ x).lower 1).scale ht).shrink
    (by push_cast; pay [])).weaken (by pay [])

theorem reg : CxRPer ∞ c.L (vane G) S.I := by
  refine CxPer.cxRPer ⟨cxOn_of_contDiff ?_, fun _ _ => (h.per.velocity _).comp _⟩
    (by pay []) isCompact_Icc
  exact (ofRealVec ℂ).contDiff.comp G.smooth_velocity

theorem sol {t} (ht : t ∈ S.I) : Sol (vane G t) := by
  refine ⟨(h.reg.slice t ht).1, ?_⟩
  funext x
  unfold vane
  rw [coordDivergence_ofRealVec, G.coordDivergence_velocity]
  simp

theorem jet (t k x) : JetBoundAt k 2 (toll c)⁻¹ (vane G t) x (toll c) :=
  ((((h.bound.velBound k (t, x)).slice_right.map_of_le_one _ norm_ofRealVec_le_one).shrink
    (by pay [])).weaken (by pay []))

theorem frame : FrameOK c.V G S.I c.V (rate c ^ 4) where
  v_one := by pay []
  v_le := by pay []
  speed t _ x := by
    rw [← norm_ofRealVec (𝕜 := ℂ)]
    exact (h.jet t 0 x).norm_le.trans (by pay [])
  stretch t _ x := (h.D t x).trans (by pay [])
  crude t _ x := (h.noise_jet2 t x).le.trans (by pay [])
  flat t _ x :=
    ((h.noise_jet t 1 x).fderiv_le (by pay []) le_rfl).trans (by pay [])

/-- Lipschitz price for tether labels. -/
theorem label (s t x y) :
    dist (G.symm s x) (G.symm t y) ≤ toll c * (dist x y + |s - t|) := by
  have m := JetBoundOn.norm_sub_le (fun z _ => h.bound.symm.jetNorm 1 z)
    (by pay []) le_rfl convex_univ
    (mem_univ (s, x)) (mem_univ (t, y))
  rw [dist_eq_norm, show G.symm s x - G.symm t y =
    G.symm.disp (s, x) - G.symm.disp (t, y) + (x - y) from by simp [Motion.disp]; abel]
  refine (norm_add_le ..).trans ((add_le_add_left m _).trans ?_)
  rw [dist_eq_norm, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  pay []

end Rail

/-! ## Auxiliary velocity in the tame frame -/

namespace Tame

variable {e : Env} {q : ℝ → VF} {g : ℝ} (h : Tame c S G e q g)
include h

omit h hW in
theorem velocity : surrogate G e q = vane G + (e.blow q).w := add_assoc ..

omit h hW in
theorem relative (t x) : surrogate G e q t x - ofRealVec ℂ (G.velocity t x) = (e.blow q).w t x := by
  rw [velocity, Pi.add_apply, Pi.add_apply]
  exact add_sub_cancel_left _ _

theorem calm : c.Calm S.I (e.blow q) :=
  .of_charged h.charge (by pay []) (by pay [])

theorem course : Course c.L e.ν (surrogate G e q) S.a S.b := by
  rw [velocity]
  exact ⟨by pay [], h.rail.le, h.calm.near.visc, h.rail.reg.add h.charge.reg (by pay [])⟩

theorem sol {t} (ht : t ∈ S.I) : Sol (surrogate G e q t) := by
  rw [velocity]
  exact (h.rail.sol ht).add ⟨(h.charge.reg.slice t ht).1, h.charge.div t ht⟩

theorem speed : Replace.Speed c.V (surrogate G e q) S.a S.b := by
  rw [velocity]
  intro t ht x
  rw [Pi.add_apply, Pi.add_apply]
  pay [(h.rail.jet t 0 x).norm_le, h.charge.speed t ht x]

omit h hW in
theorem drift_eq (t) : drift G (surrogate G e q) t = pullVec (G t) ((e.blow q).w t) :=
  congrArg (pullVec (G t)) (funext (relative t))

theorem drift_norm {t} (ht : t ∈ S.I) (x) :
    ‖drift G (surrogate G e q) t x‖ ≤ rate c ^ 60 / c.V := by
  rw [drift_eq]
  refine (h.rail.pull ..).trans ?_
  pay [h.charge.speed t ht (G t x)]

theorem drift_grad {t} (ht : t ∈ Ioo S.a S.b) (x) :
    ‖fderiv ℝ (drift G (surrogate G e q) t) x‖ ≤ toll c ^ 10 * g * transient (t - S.a) := by
  rw [drift_eq]
  have h' : t ∈ S.I := Ioo_subset_Icc_self ht
  refine (G.norm_fderiv_pullVec' t ((h.charge.reg.slice t h').1.differentiable
    (by decide) (G t x))).trans ?_
  have hg := h.charge.grad h.course.left h' ht.1 (G t x)
  unfold linger at hg
  unfold transient
  pay [hg, h.charge.speed t h' (G t x), h.rail.D t x, h.rail.B t x,
    (h.rail.B_jet t 1 x).fderiv_le (by pay []) le_rfl, h.lo, sub_pos.mpr ht.1,
    (sub_le_sub ht.2.le le_rfl).trans h.rail.duration]

theorem setup : Setup c.L c.V G (surrogate G e q) (viscosityRatio c.V e.ν) S.a S.b (rate c) c.V where
  length := ⟨sub_nonneg.mpr h.rail.le, h.rail.duration⟩
  L_pos := by pay []
  L_le := by pay []
  L_inv := by pay []
  periodic := h.rail.per
  frame := h.rail.frame
  viscosity t := (h.charge.viscosity t).trans (by pay [])
  cont t ht := continuousWithinAt_const.mul (h.charge.ν t ht)
  reg := h.course.reg
  sol t ht := (h.sol ht).div
  drift := fun t ht => {
    value x := by
      rw [relative]
      pay [h.charge.speed t (Ioo_subset_Icc_self ht) x]
    derivative x := (h.drift_grad ht x).trans (by pay [h.budget, transient_pos (sub_pos.mpr ht.1)]) }

end Tame

abbrev strands (G : Motion) (w : ℝ → VF) (t : ℝ) := pullVec (G t) (w t)

variable {e : Env} {s t : ℝ} {q : ℝ → VF} {g : ℝ} {u : VF} {w : ℝ → VF}

abbrev price (c : Caps) := c.V ^ (0.05 : ℝ)

omit hW in
theorem tiny_pow (n : ℕ) : Real.exp (-(n * price c)) = tiny c ^ n := by
  rw [← mul_neg, Real.exp_nat_mul]

namespace Tame

variable (h : Tame c S G e q g)
include h

theorem any_interval (hs : S.a ≤ s) (ht : t ≤ S.b) (hw : Ride c.L e.ν (surrogate G e q) s t u w) :
    Estimates c.L c.V G (surrogate G e q) (viscosityRatio c.V e.ν) s t (rate c) c.V (strands G w) :=
  hW.law (h.setup.subinterval hs hw.course.le ht) (Evolves.pull (by pay []) hw.reg hw.pde)

theorem center_any (hs : S.a ≤ s) (ht : t ≤ S.b) (hw : Ride c.L e.ν (surrogate G e q) s t u w)
    {x A B} (hu : ∀ y ∈ closedBall x (collar c), ‖strands G w s y‖ ≤ A)
    (hb : SupLe (strands G w s) B) :
    ‖strands G w t x‖ ≤ (1 + rate c) * A + tiny c ^ 4096 * B := by
  rw [← tiny_pow]
  refine (h.any_interval hs ht hw).center ⟨by pay [], by pay []⟩
    (by push_cast; exact ⟨by pay [], by pay []⟩) (.inl fun r _ y _ => ?_) hu hb
  exact (h.rail.noise_jet r 0 y).norm_le.trans (by push_cast; pay [])

variable (hw : Ride c.L e.ν (surrogate G e q) S.a S.b u w)
include hw

omit hW in
theorem start : strands G w S.a = u := by rw [strands, h.rail.start, pullVec_id, hw.start]

theorem estimates (ht : t ∈ S.I) :
    Estimates c.L c.V G (surrogate G e q) (viscosityRatio c.V e.ν) S.a t (rate c) c.V (strands G w) :=
  h.any_interval le_rfl ht.2 (hw.mono le_rfl ht.1 ht.2)

theorem center (ht : t ∈ S.I) {x A B}
    (hu : ∀ y ∈ closedBall x (collar c), ‖u y‖ ≤ A) (hb : SupLe u B) :
    ‖strands G w t x‖ ≤ (1 + rate c) * A + tiny c ^ 4096 * B :=
  h.center_any le_rfl ht.2 (hw.mono le_rfl ht.1 ht.2)
    (by rwa [h.start hw]) (by rwa [h.start hw])

theorem all (ht : t ∈ S.I) {B} (hb : SupLe u B) :
    SupLe (strands G w t) ((1 + rate c) * B) :=
  (h.estimates hw ht).sup (by rwa [h.start hw])

theorem physical (ht : t ∈ S.I) {B} (hb : SupLe u B) :
    SupLe (w t) (c.V * B) := by
  intro x
  rw [← G.apply_symm_apply t x]
  refine (h.rail.push t _ _).trans ?_
  change _ * ‖strands G w t _‖ ≤ _
  pay [hb x, h.all hw ht hb (G.symm t x)]

end Tame

end

/-! ## Shield estimates -/

open Chamber (ViscousTheory)
open scoped Accounts

variable {c : Caps} [hW : Wallet c] {S : MotionSchedule} {A : Set R3} {F G : Motion}
  {x : R3} {e : Env} {u f : VF} {w w' : ℝ → VF} {s t m M : ℝ}

def Far (c : Caps) (A : Set R3) (x : R3) (r : ℝ) :=
  ∀ y ∈ A, r ≤ perDist c.L x y

theorem per_space (hx : x ∈ perBox c.L) {y} (b : ‖y‖ ≤ c.L / 8)
    {r} (hr : r ≤ 8) (h : r ≤ dist x y) : r ≤ perDist c.L x y := by
  rw [perDist_comm]
  exact le_perDist_of_box hx (by linarith only [hr, b, hW.space.1]) h

theorem Stage.far (hs : Stage c S A) (hx : x ∈ perBox c.L)
    {r} (hr : r ≤ 8) (h : ∀ y ∈ A, r ≤ dist x y) : Far c A x r :=
  fun y hy => per_space hx (mem_closedBall_zero_iff.mp (hs.seat hy)) hr (h y hy)

/-- Resolve a periodic physical point by the fundamental box in labels. -/
theorem on_box {p : R3 → Prop} (t) (hG : G.Per c.L) (hp : IsPer c.L p)
    (h : ∀ y ∈ perBox c.L, p (G t y)) (y : R3) : p y := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox (by pay [] : 0 < c.L) (G.symm t y)
  simpa only [hG.perShift, G.apply_symm_apply, hp.perShift] using h _ hk

/-- Logarithmic weight high near the target label x. -/
def ramp (c : Caps) (G : Motion) (x : R3) (s : ℝ) (y : R3) :=
  c.V ^ 2 * max 0 (2 * collar c - perDist c.L x (G.symm s y))

omit hW in
theorem Rail.ramp_per (hg : Rail c S G) (x s) : IsPer c.L (ramp c G x s) :=
  (hg.per.symm.comp s (isPer_perDist c.L x)).comp
    (fun d => c.V ^ 2 * max 0 (2 * collar c - d))

theorem Rail.ramp_weight (hg : Rail c S G) (x a b) :
    Replace.Weight c.V (ramp c G x) a b where
  inc := by
    intro s t _ hst _ y z
    rw [ramp, ramp, ← mul_sub]
    let d := perDist c.L (G.symm t y) (G.symm s z)
    have d0 : 0 ≤ d := perDist_nonneg ..
    refine (mul_le_mul_of_nonneg_left ((max_sub_max_le_max ..).trans
      (show _ ≤ d from max_le (by simpa) ?_)) (sq_nonneg _)).trans ?_
    · unfold d; linarith [perDist_triangle c.L x (G.symm t y) (G.symm s z)]
    · have up : d ≤ toll c * (dist y z + (t - s)) := by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hst)]
          using (perDist_le _ _ _).trans (hg.label t s y z)
      pay [up, d0, sub_nonneg.mpr hst]
  bound := by
    refine ⟨c.V ^ 2 * (2 * collar c), fun _ _ _ => mul_le_mul_of_nonneg_left
      (max_le (by pay []) (sub_le_self _ (perDist_nonneg ..))) (sq_nonneg _)⟩

theorem ramp_high (s) {y} (hy : y ∈ closedBall x (collar c)) :
    1 ≤ Real.exp (ramp c G x s (G s y)) * tiny c ^ 4096 := by
  rw [← tiny_pow, ← Real.exp_add, Real.one_le_exp_iff, ← sub_eq_add_neg, sub_nonneg,
      ramp, G.symm_apply_apply]
  have d : perDist c.L x y ≤ collar c :=
    (perDist_le ..).trans (by rw [dist_comm]; exact hy)
  have low : collar c ≤ max 0 (2 * collar c - perDist c.L x y) :=
    le_max_of_le_right (by linarith)
  push_cast; pay [low]

theorem Tame.ramp_read {q g} (h : Tame c S G e q g) (hs : S.a ≤ s) (ht : t ≤ S.b)
    (hw : Ride c.L e.ν (surrogate G e q) s t u w)
    (ha : ∀ y, Real.exp (ramp c G x s y) * ‖u y‖ ≤ M) :
    ‖w t (G t x)‖ ≤ tiny c ^ 4095 * M := by
  have hb y : ‖u y‖ ≤ M := by
    have : 1 ≤ Real.exp (ramp c G x s y) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (sq_nonneg _) (le_max_left ..))
    pay [ha y, this]
  have glob : SupLe (strands G w s) (toll c * M) := by
    intro y
    rw [strands, hw.start]
    pay [hb (G s y), h.rail.pull s u y]
  have loc : ∀ y ∈ closedBall x (collar c),
      ‖strands G w s y‖ ≤ toll c * tiny c ^ 4096 * M := by
    intro y hy
    rw [strands, hw.start]
    pay [ha (G s y), h.rail.pull s u y, ramp_high (G := G) s hy]
  refine (h.rail.push ..).trans ?_
  change _ * ‖strands G w t x‖ ≤ _
  pay [h.center_any hs ht hw loc glob, hb x]

omit hW in
theorem Follows.speed_error {q} (hF : Follows c S A F) (ht : t ∈ S.I)
    (hx : x ∈ perBox c.L) (hx' : x ∉ A) :
    surrogate F e q t (F t x) - wind c.toRoom S e f t (F t x) =
      q t (F t x) - self c S e f t (F t x) := by
  change (_ + _ + _) - (ofRealVec ℂ (S.H t _) + _ + _) = _
  rw [hF.off ht hx hx']
  exact add_sub_add_left_eq_sub _ _ _

def Vacant (c : Caps) (u : VF) (x : R3) :=
  ∀ y ∈ closedBall x (collar c), u y = 0

theorem Tame.faint {q g} (h : Tame c S G e q g) (ht : t ∈ S.I)
    (hw : Ride c.L e.ν (surrogate G e q) S.a S.b u w) (hb : SupLe u M)
    (hz : Vacant c u x) :
    ‖strands G w t x‖ ≤ tiny c ^ 4096 * M ∧
    ‖w t (G t x)‖ ≤ tiny c ^ 4095 * M := by
  have a := h.center hw ht (x := x) (A := 0)
    (fun y hy => by rw [hz y hy, norm_zero]) hb
  rw [mul_zero, zero_add] at a
  refine ⟨a, (h.rail.push ..).trans ?_⟩
  unfold strands at a
  pay [a, hb.nonneg]

namespace Solo

variable [KernelTheory]
variable (h : Solo c S e f) (hs : Stage c S A) (hF : Follows c S A F)

include h hs hF

private theorem ramp_source (hw : Ride c.L e.ν (wind c.toRoom S e f) S.a S.b u w)
    (hx : Far c A x (10 * collar c)) (hb : SupLe u M) :
    Replace.Source (ramp c F x) S.a S.b (wind c.toRoom S e f)
      (surrogate F e (self c S e f)) w ((gainMax c) ^ 2 * M) := by
  intro t ht
  have tm := h.tame hs hF.toRail
  have nn := hb.nonneg
  refine on_box t tm.rail.per ?_ ?_
  · intro i y; dsimp only
    rw [tm.rail.ramp_per x t i y, (hw.course.reg.slice t ht).2 i y,
        (tm.course.reg.slice t ht).2 i y, (hw.reg.slice t ht).2 i y]
  · intro y hy
    by_cases ya : y ∈ A
    · have he : max 0 (2 * collar c - perDist c.L x y) = 0 :=
        max_eq_left (sub_nonpos.mpr (by pay [hx y ya]))
      rw [ramp, F.symm_apply_apply, he, mul_zero, Real.exp_zero]
      pay [hw.bound h.gain hb ht (F t y), h.speed hs t ht (F t y),
        tm.speed t ht (F t y), nn]
    · rw [norm_sub_rev, hF.speed_error ht hy ya, sub_self, norm_zero]
      pay [nn]

variable [Chamber.ViscousTheory]

/-- Forward comparison. Source supported over the seat, small weight
there; read with an exponential discount far from the seat. -/
theorem forward (hw : Ride c.L e.ν (wind c.toRoom S e f) S.a S.b u w)
    (hw' : Ride c.L e.ν (surrogate F e (self c S e f)) S.a S.b u w') (ht : t ∈ S.I)
    (hx : Far c A x (10 * collar c)) (hb : SupLe u M) :
    ‖w t (F t x) - w' t (F t x)‖ ≤ tiny c ^ 4000 * M := by
  have tm := h.tame hs hF.toRail
  have sub : Icc S.a t ⊆ S.I := Icc_subset_Icc_right ht.2
  refine (Replace.compare hW.replace h.breeze.shine.near (tm.rail.ramp_weight x S.a t)
    ((sub_le_sub ht.2 le_rfl).trans hs.duration)
    (hw.prefix' ht) (hw'.prefix' ht) (fun r hr => tm.speed r (sub hr))
    (fun r hr => h.ramp_source hs hF hw hx hb r (sub hr)) (F t x)
    (fun _ hr _ _ hz => tm.ramp_read hr.1 ht.2 hz)).trans ?_
  pay [hb 0]

theorem protect (hu : WellField c.L u) (hb : SupLe u M)
    (hx : Far c A x (10 * collar c)) (hu' : ∀ y ∈ closedBall x (collar c), ‖u y‖ ≤ m) :
    ‖probe c.toRoom S e f u S.b x‖ ≤ 1.1 * m + tiny c * M := by
  have tm := h.tame hs hF.toRail
  have ride := tm.course.ride hu
  have e1 := h.forward hs hF ((h.prefix hs).test hu) ride tm.course.right hx hb
  have e2 := tm.center ride tm.course.right hu' hb
  rw [tm.rail.stop, id_eq] at e1
  rw [strands, tm.rail.stop, pullVec_id] at e2
  refine (norm_le_norm_sub_add ..).trans ((add_le_add e1 e2).trans ?_)
  rw [add_left_comm]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans
    (hu' x (mem_closedBall_self (by pay []))))) (by pay [hb x])
  linarith only [show rate c ≤ 0.1 by pay []]

omit hF in
/-- Reverse comparison. At each label either the initial data
vanish nearby or velocity error is tiny. -/
theorem reverse {q g} (tm : Tame c S G e q g)
    (hw : Ride c.L e.ν (wind c.toRoom S e f) S.a S.b u w)
    (hw' : Ride c.L e.ν (surrogate G e q) S.a S.b u w')
    (hb : SupLe u M) (ht : t ∈ S.I)
    (ha : ∀ r ∈ S.I, ∀ y ∈ perBox c.L, Vacant c u y ∨
      ‖surrogate G e q r (G r y) - wind c.toRoom S e f r (G r y)‖ ≤ tiny c ^ 3800) :
    SupLe (w' t - w t) (tiny c ^ 3000 * M) := by
  have sub : Icc S.a t ⊆ S.I := Icc_subset_Icc_right ht.2
  refine (Replace.uniform (A := tiny c ^ 3500 * M) hW.replace h.breeze.shine.near
    ((sub_le_sub ht.2 le_rfl).trans hs.duration) (hw'.prefix' ht) (hw.prefix' ht)
    (fun r hr => h.speed hs r (sub hr)) ?_ (h.gain.restrict le_rfl ht.2)).mono
      (by pay [hb.nonneg])
  intro r hr'
  have hr := sub hr'
  refine on_box r tm.rail.per ?_ ?_
  · intro i y; dsimp only
    rw [(hw.course.reg.slice r hr).2 i y, (hw'.course.reg.slice r hr).2 i y,
      (hw'.reg.slice r hr).2 i y]
  · intro y hy
    rcases ha r hr y hy with hz | err
    · pay [(tm.faint hr hw' hb hz).2, h.speed hs r hr (G r y), tm.speed r hr (G r y), hb.nonneg]
    · pay [err, tm.physical hw' hr hb (G r y), hb.nonneg]

theorem captured (hw : Ride c.L e.ν (wind c.toRoom S e f) S.a S.b u w) (hb : SupLe u M)
    (hzero : ∀ y, y = x ∨ y ∈ A → Vacant c u y) :
    ‖w S.b x‖ ≤ tiny c ^ 2999 * M := by
  have tm := h.tame hs hF.toRail
  let w' := move c.L e.ν (surrogate F e (self c S e f)) S.a u
  have hw' : Ride _ _ (surrogate F e (self c S e f)) _ _ u w' :=
    tm.course.ride (hw.start ▸ hw.slice tm.course.left)
  have est := h.reverse hs tm hw hw' hb tm.course.right (by
    intro r hr y hy
    by_cases ya : y ∈ A
    · exact .inl (hzero y (.inr ya))
    · right
      rw [hF.speed_error hr hy ya, sub_self, norm_zero]
      pay []) x
  rw [Pi.sub_apply, norm_sub_rev] at est
  have ok := (tm.faint tm.course.right hw' hb (hzero x (.inl rfl))).2
  rw [tm.rail.stop, id_eq] at ok
  pay [norm_le_norm_sub_add (w S.b x) (w' S.b x), ok, est, hb x]

end Solo

private theorem capture_trim {p : R3} {a R}
    (hu : WellField c.L u)
    (hp : ‖p‖ ≤ c.L / 8) (ha : 0 ≤ a)
    (hr : a + c.V ^ (-0.5 : ℝ) ≤ R) (hR : R ≤ c.L / 8)
    (hm : ∀ y ∈ closedBall p R, ‖u y‖ ≤ m) :
    ∃ v, WellField c.L v ∧ SupLe v (c.V ^ 2 * m) ∧
      EqOn v u (closedBall p (a + collar c)) := by
  let r := a + collar c
  have hr0 : 0 < r := add_pos_of_nonneg_of_pos ha (by pay [])
  have d : c.V ^ (-0.51 : ℝ) ≤ R - r := by
    unfold r
    linarith only [hr, show c.V ^ (-0.51 : ℝ) + collar c ≤ c.V ^ (-0.5 : ℝ) by pay []]
  have hrR : r < R := sub_pos.mp (by pay [d])
  have hm0 := hm p (mem_closedBall_self (hr0.trans hrR).le)
  let g := trim p r R u
  have full := Bog.trim_full ℂ p hr0 hrR
  have sub : closedBall p R ⊆ closedBall 0 (c.L / 4) :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have supp : Function.support g ⊆ closedBall 0 (c.L / 4) :=
    (Bog.trim_support hr0 hrR).trans sub
  have hl : 0 < c.L := by pay []
  have small : c.L / 4 < c.L / 2 := by pay []
  refine ⟨periodize c.L g, (hu.toSol.trim p hr0 hrR).period hl small supp, ?_, ?_⟩
  · intro y
    obtain ⟨k, hk⟩ := exists_shift_mem_perBox hl y
    rw [← periodize_perShift _ _ y k, periodize_of_mem hl small supp hk]
    refine (full.norm_le hu.smooth.continuous.continuousOn hm _ trivial).trans ?_
    unfold Bog.trimCost
    pay [hm0, d, hR, hr0.trans hrR, Bog.one_le_totalCost, Bog.totalCost_le]
  · intro y hy
    have hb := ball_subset_perBox c.L (closedBall_subset_ball small
      (sub (closedBall_subset_closedBall hrR.le hy)))
    exact (periodize_of_mem hl small supp hb).trans (Bog.trim_inside hr0 hrR hy)

variable [KernelTheory] [Chamber.ViscousTheory]

theorem interior (hs : Stage c S A) (h : Solo c S e f)
    (hu : WellField c.L u) (hb : SupLe u M) :
    InteriorLaw c S A e f u M := by
  have hF := hs.frame
  constructor
  · intro x m hx hx' hm
    exact h.protect hs hF hu hb (hs.far hx (by pay []) hx') hm
  · intro p a R m g hg hp ha hgap hR hsit hm x hx
    obtain ⟨v, hv, bv, eq⟩ := capture_trim hu hp ha hgap hR
      (fun y hy => le_min (hm y hy) (hb y))
    have n := (norm_nonneg _).trans (hm p (mem_closedBall_self (by pay [ha, hgap])))
    have hw := (h.prefix hs).test hv
    have b := hw.bound hg bv hw.course.right x
    have d := h.captured hs hF (((h.prefix hs).test hu).sub hw) (hb.sub bv)
      (x := x) (by
        intro y hy z hz
        have hym : y ∈ closedBall p a := hy.elim (fun he => he.symm ▸ hx) (fun hi => hsit hi)
        have hz' : z ∈ closedBall p (a + collar c) :=
          closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hym]) hz
        rw [Pi.sub_apply, eq hz', sub_self])
    rw [Pi.sub_apply, Pi.sub_apply] at d
    refine (norm_le_norm_sub_add ..).trans ((add_le_add d b).trans ?_)
    rw [add_comm]
    exact add_le_add (by pay [hg.one_le, n, hb x]) (by pay [n, hb x])

namespace Busy

variable (h : Busy c S A e f) (hs : Stage c S A) (hF : Follows c S A F)
include h hs hF

theorem tail_core (ht : t ∈ S.I) (hx : Far c A x (10 * collar c)) :
    ‖run c.toRoom S e f t (F t x)‖ ≤ tiny c ^ 3900 := by
  have tm := h.tame hs hF.toRail
  have ride := (h.prefix hs).ride
  have hf : WellField c.L f := ride.start ▸ ride.slice tm.course.left
  have hb := (h.through _ tm.course.left).size
  rw [ride.start] at hb
  have loc : Vacant c f x := by
    intro y hy
    obtain ⟨k, hk⟩ := exists_shift_mem_perBox tm.course.pos y
    rw [← hf.per.perShift y k, h.supp _ hk]
    intro hn
    have hxy := hx _ hn
    rw [perDist_shift_right] at hxy
    have : perDist c.L x y ≤ collar c := (perDist_le ..).trans (by rw [dist_comm]; exact hy)
    linarith only [this, hxy, show 0 < collar c by pay []]
  have d := h.forward hs hF ride (tm.course.ride hf) ht hx hb
  exact (norm_le_norm_sub_add ..).trans ((add_le_add d
    (tm.faint ht (tm.course.ride hf) hb loc).2).trans (by pay []))

theorem project_error (ht : t ∈ S.I) (hx : Far c A x 1) :
    ‖c.project (run c.toRoom S e f t) (F t x) - self c S e f t (F t x)‖ ≤ tiny c ^ 3800 := by
  have loc : ∀ y ∈ closedBall (F t x) c.proxyRad, ‖run c.toRoom S e f t y‖ ≤ tiny c ^ 3900 := by
    intro y hy
    have d := hF.toRail.label t t (F t x) y
    rw [F.symm_apply_apply, sub_self, abs_zero, add_zero, dist_comm (F t x) y] at d
    have d' : perDist c.L x (F.symm t y) ≤ 1 / 2 :=
      (perDist_le ..).trans (d.trans (by pay [mem_closedBall.mp hy]))
    rw [← F.apply_symm_apply t y]
    apply h.tail_core hs hF ht
    intro z hz
    linarith only [d', perDist_triangle c.L x (F.symm t y) z, hx z hz,
      show 10 * collar c ≤ 1 / 2 by pay []]
  rw [Caps.project, Pi.sub_apply, norm_sub_rev, sub_sub_cancel]
  exact (norm_biotSavart_local (by pay []) loc).trans (by pay [c.kernel_fee])

end Busy

theorem outer (hs : Stage c S A) (h : Busy c S A e f)
    {R} (hR : A ⊆ closedBall 0 R) (ht : t ∈ S.I) (hx : x ∈ perBox c.L) (big : R + 2 ≤ ‖x‖) :
    ‖run c.toRoom S e f t x‖ ≤ tiny c := by
  obtain ⟨y, hy, rfl⟩ := hs.frame.onto t hx
  refine (h.tail_core hs hs.frame ht (hs.far hy (by pay []) ?_)).trans (by pay [])
  intro z hz
  linarith only [big, (abs_le.mp (hs.frame.radial t y hy)).2, mem_closedBall_zero_iff.mp (hR hz),
    norm_sub_norm_le y z, dist_eq_norm y z, show 10 * collar c ≤ 1 by pay []]

end VorticityPreparation.LocalizedVorticity.Shield

end

end OAI.MathematicalPhysics.NavierStokes
