module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stroke.GeometryAndPressureForStroke
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ActiveActivate
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Divergence
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Compose

/-!
# Pieces in a moving frame

Common to ordinary strokes and the dark variant: access to passive
estimates, a criterion to set up in a stroke (requiring coarse forcing
bounds), gain between arbitrary times, control of external-velocity
contributions.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity
namespace Stroke
open Block Block.Cert LocalizedVorticity.Passive Lens
open scoped FastVector StrokePay Still

/-! ## Accounting -/

def q1 (p : Cell) : ℝ := p.E ^ (-0.000001 : ℝ)

namespace Still
attribute [scoped trop_rule] q0.eq_def q1.eq_def
end Still

class Engine (p : Cell) : Prop extends KernelCash p where
  relaxed : Passive.Law (q1 p) (p.V ^ 20)
  smooth : Smoothing p

open Analysis.AsymptoticField Filter in
theorem eventually_engine [Scale] [Passive.Theory]
    [Chamber.SmoothCore] {p : RepresentativeSequence Cell}
    (hp : StrokeScale p) : Ev i, Engine (p i) := by
  filter_upwards [eventually_kernelCash hp,
    hp.passive (by norm_num : (-0.000001 : ℝ) < 0) 20, eventually_smoothing hp]
    with i _ h1 hc using ⟨h1, hc⟩

variable {p : Cell} [cash : Engine p] {S : Stroke} {k : Kind} {P R : ℝ} {A : Set R3}
  {e : Env} {v : ℝ → VF}

def perturb (S : Stroke) (v : ℝ → VF) (t : ℝ) : VF :=
  v t - fun x => ofRealVec ℂ (S.F.velocity t x)

abbrev HasSetup (S : Stroke) (p : Cell) (v : ℝ → VF) (c : ℝ → ℂ) (b : ℝ) :=
  Setup p.L p.V S.F v c S.a b (q0 p) (p.V ^ 20)

theorem relaxed {a b c F}
    (h : Setup p.L p.V F v c a b (q0 p) (p.V ^ 20))
    {w} (hw : Evolves p.L p.V F v c a b w) :
    Estimates p.L p.V F v c a b (q1 p) (p.V ^ 20) w :=
  cash.relaxed (h.mono (by pay) (by pay) le_rfl) hw

/-! ## Compatibility with block activation -/

theorem Framed.steady (h : S.Framed p k P A) (ha : S.F.velocity S.a = 0)
    (hb : S.F.velocity S.b = 0) : Steady p S.score where
  le := sub_nonneg.mp h.length.1
  H := h.per.cxPer_velocity.cxRPer (by pay) isCompact_Icc
  div t _ := S.F.coordDivergence_velocity t
  speed t ht x _ := ((h.frame t ht).speed x).weaken (by pay [h.cost.2])
  rest := ⟨ha, hb⟩

namespace OKCore
variable (h : S.OKCore p k P A R)
include h

lemma lt : S.a < S.b := sub_pos.mp (lt_of_lt_of_le (by pay) h.duration.1)

omit [Engine p] in
lemma id_start : S.F S.a = id := h.start _ le_rfl

theorem framed : S.Framed p k P A where
  length := ⟨sub_nonneg.mpr h.lt.le, h.duration.2⟩
  cost := h.cost
  frame t _ := h.frame t
  per := h.per

theorem steady : Steady p S.score :=
  h.framed.steady (h.velocity_start _ le_rfl) (h.velocity_stop _ le_rfl)

end OKCore

/-! ## Gain -/

lemma gain {s t M X Y u}
    (h : S.HasSetup p v (viscosityRatio p.V e.ν) S.b) (hs : S.a ≤ s) (hst : s ≤ t) (ht : t ≤ S.b)
    (hu : Advects p.L e.ν v u (Icc s t)) (hm : SupLe (u s) M)
    (hx : ∀ z, ‖S.F.B s z‖ ≤ X) (hy : ∀ z, ‖S.F.D t z‖ ≤ Y) :
    SupLe (u t) (2 * X * Y * M) := by
  have ha (z) : ‖pullVec (S.F s) (u s) z‖ ≤ X * M := by
    pay [hx z, hm (S.F s z), S.F.norm_pullVec s (u s) z]
  have est := relaxed (h.subinterval hs hst ht) (.pull (by pay) hu.reg hu.pde)
  intro y
  obtain ⟨z, rfl⟩ := (S.F.bijective t).surjective y
  pay [S.F.norm_of_pullVec t (u t) z, est.sup ha z, hy z, hx z, hm z]

lemma Framed.D_le (h : S.Framed p k P A) {t} (ht : t ∈ S.score.I) (x) :
    ‖S.F.D t x‖ ≤ p.V := by pay [(h.still ht).fwd x]

lemma Framed.B_le (h : S.Framed p k P A) {t} (ht : t ∈ S.score.I) (x) :
    ‖S.F.B t x‖ ≤ p.V := by pay [(h.still ht).bwd x]

lemma Framed.passive_gain (h : S.Framed p k P A)
    (w : S.HasSetup p v (viscosityRatio p.V e.ν) S.b) :
    Gain p.L e.ν v S.a S.b (p.V ^ 3) where
  one_le := by pay
  bound hs hst ht hu hm :=
    (gain w hs hst ht hu hm (h.B_le ⟨hs, hst.trans ht⟩)
      (h.D_le ⟨hs.trans hst, ht⟩)).mono (by pay [hm 0])

lemma OKCore.gain {s t Q M X Y u}
    (h : S.OKCore p k P A R)
    (w : S.HasSetup p v (viscosityRatio p.V e.ν) S.b)
    (hQ : 1 ≤ Q) (hd : ∀ x, ‖S.F.D S.b x‖ ≤ Q)
    (hx : Edge p S.a s X) (hst : s ≤ t) (hy : Edge p t S.b Y)
    (hu : Advects p.L e.ν v u (Icc s t)) (hm : SupLe (u s) M) :
    SupLe (u t) (Y * (2 * Q * (X * M))) := by
  refine (Stroke.gain (X := X) (Y := Y * Q)
    w hx.le hst hy.le hu hm ?_ ?_).mono (le_of_eq (by ring))
  · intro x
    rcases hx.le.eq_or_lt with rfl|hlt
    · rw [← Motion.inverse_D, Motion.D, h.id_start, fderiv_id]
      simpa using hx.one
    · exact (h.framed.B_le ⟨hx.le, hst.trans hy.le⟩ x).trans (hx.high hlt)
  · intro x
    rcases hy.le.eq_or_lt with rfl|hlt
    · exact (hd x).trans (by pay [hy.one, hQ])
    · exact (h.framed.D_le ⟨hx.le.trans hst, hy.le⟩ x).trans (by pay [hy.high hlt, hQ])

/-! ## Perturbative estimates -/

variable {t b : ℝ}

omit [Engine p] in
lemma Framed.short (h : S.Framed p k P A) (ht : t ≤ S.b) : t - S.a ≤ 1 :=
  (sub_le_sub_right ht _).trans h.length.2

/-- Externally allowed perturbations pay the kick price, at *any*
admissible depth (the weak option in preheating can use a different
choice). -/
lemma Framed.ambient (h : S.Framed p k P A)
    (he : e.Allowed p (Icc S.a b)) (ht : t ∈ Ioc S.a b) (ht' : t ≤ S.b)
    {j} (q : Still p j A S.F t) :
    Kick q (t - S.a) (e.w t) (p.E ^ (-3.98 : ℝ) / p.V) := by
  have a := sub_pos.mpr ht.1
  have r := h.short ht'
  have tc := Ioc_subset_Icc_self ht
  have c : ContDiff ℝ 1 (e.w t) := (he.reg.slice t tc).smooth.of_le (by decide)
  refine ⟨c, fun x => (he.speed t tc x).trans (by pay), ?_⟩
  intro x
  have u := he.speed t tc (S.F t x)
  have v := S.F.norm_fderiv_pullVec' t (c.differentiable (by simp) (S.F t x))
  have ta : S.a ∈ Icc S.a b := left_mem_Icc.mpr (tc.1.trans tc.2)
  by_cases hx : S.F t x ∈ p.badge
  · -- This storage may have larger derivative; require cheap conditioning.
    have z := (h.frame t ⟨tc.1, ht'⟩).badge
    have d := he.grad ta tc ht.1 (S.F t x)
    unfold linger at d
    pay [d, u, v, z.fwd x hx, z.bwd x hx, z.dbwd x hx, h.cost.2, a, r]
  · have d := he.far ta tc ht.1 (S.F t x) hx
    unfold linger at d
    pay [d, u, v, q.cond x, q.dbwd x, a, r]

/-- The coarse cost from a typical packet aggregate plus external velocity. -/
def Still.tab {F : Motion} (q : Still p k A F t) : ℝ :=
  (p.E ^ (-0.044 : ℝ) * q.θ + p.E ^ (-3.97 : ℝ)) / p.V

def Coarse (S : Stroke) (p : Cell) (k : Kind) (A : Set R3) (v : ℝ → VF) (t : ℝ) : Prop :=
  ∃ q : Still p k A S.F t, Kick q (t - S.a) (S.perturb v t) q.tab

namespace Still
attribute [scoped trop_rule] tab.eq_def
end Still

/-- Global bounds at a time, irrespective of packet locations. -/
lemma Kick.report {M ε} {q : Still p k A S.F t} (h : Kick q (t-S.a) (S.perturb v t) M)
    (ht : S.a < t) (hM : M * (p.V * p.E ^ (0.00001 : ℝ)) ≤ ε) :
    DriftSlice p.V S.F v S.a t ε where
  value x := by
    change _ * ‖S.perturb v t x‖ ≤ _
    pay [h.size x, hM]
  derivative x := (h.derivative x).trans (by pay [hM, h.nonneg, sub_pos.mpr ht])

lemma Framed.setup (h : S.Framed p k P A) (hb : b ∈ S.score.I)
    (he : e.Allowed p (Icc S.a b))
    (hr : CxRPer ∞ p.L v (Icc S.a b)) (hs : ∀ t ∈ Icc S.a b, coordDivergence (v t) = 0)
    (hc : ∀ t ∈ Ioo S.a b, S.Coarse p k A v t) :
    S.HasSetup p v (viscosityRatio p.V e.ν) b where
  length := ⟨sub_nonneg.mpr hb.1, h.short hb.2⟩
  L_pos := by pay
  L_le := by pay
  L_inv := by pay
  periodic := h.per
  frame := h.frameOK.mono (Icc_subset_Icc_right hb.2) le_rfl le_rfl
  viscosity t := (he.viscosity t).trans (by pay)
  cont t ht := continuousWithinAt_const.mul (he.ν t ht)
  reg := hr
  sol := hs
  drift t ht := by
    obtain ⟨_, h⟩ := hc t ht
    exact h.report ht.1 (by pay)

/-- For sharpness the remaining obligation is improved control when heating. -/
lemma Framed.sharp (h : S.Framed p k P A) (he : e.Allowed p S.score.I)
    (w : S.HasSetup p v (viscosityRatio p.V e.ν) S.b)
    (hc : ∀ t ∈ Ioo S.a S.b, S.Coarse p k A v t)
    (hh : k = .heat → DriftBound p.V S.F v S.a S.b (p.E ^ (-3.4 : ℝ))) :
    S.Sharp p k A v (viscosityRatio p.V e.ν) where
  viscosity := he.viscosity
  setup := w
  heat := hh
  shear e' t ht x hx := by
    subst k
    obtain ⟨_, g⟩ := hc t ht
    have a := sub_pos.mpr ht.1
    exact (g.active a (h.short ht.2.le) hx).trans (by pay [a])
  quad e' t ht x hx := by
    subst k
    obtain ⟨_, g⟩ := hc t ht
    have a := sub_pos.mpr ht.1
    exact (g.active a (h.short ht.2.le) hx).trans (by pay [a])

end Stroke

/-!
# Dark activation

A continuation argument using only passive gain, robust to a very small
perturbation. Up to the bootstrap threshold for vorticity:

* The gradient after positive time is controlled by parabolic smoothing.
* The generated velocity is therefore a perturbation covered by robustness,
  including the estimate for its gradient (transient loss allowed there).
* The resulting gain applies to the vorticity itself, giving a very small
  sup bound throughout.
-/

namespace Dark
open LocalizedVorticity.Passive (viscosityRatio)
open scoped FastVector StrokePay
open Block Block.Cert Stroke
open scoped Still

section

variable [KernelTheory]
  {p : Cell} [cash : KernelCash p]
  {S : MotionSchedule} {e : Env} {F : VF} {t t' : ℝ}
  (hp : Smoothing p)
  (hS : Steady p S)
  (hd : S.b - S.a ∈ Icc (p.V ^ (-5 : ℝ)) 1)
  (he : e.Allowed p S.I)

include hp hS hd he

private theorem still_of_small (h : RunPrefix p.toRoom S e F t')
    (ht : t ≤ t')
    (hs : ∀ s ∈ Icc S.a t, SupLe (run p.toRoom S e F s) (p.V ^ (-300 : ℝ))) :
    StillAir p S e (wind p.toRoom S e F) (Icc S.a t) := by
  let J := run p.toRoom S e F
  have eqn (s) : wind p.toRoom S e F s - S.drift e s = biotSavart p.L (J s) :=
    add_sub_cancel_left _ _
  have hm : Icc S.a t ⊆ Icc S.a t' := Icc_subset_Icc_right ht
  refine ⟨h.course.reg.mono hm, fun _ hi => h.div_wind _ (hm hi), ?_, ?_⟩
  · intro s hrs
    rw [eqn]
    intro x
    exact (bs_size (hs s hrs) x).trans (by pay)
  · intro r hr s hs' hrs x
    rw [eqn]
    have hsS : s ∈ Ioc S.a S.b := ⟨hr.1.trans_lt hrs, hs'.2.trans (ht.trans h.time.2)⟩
    have h0 := sub_pos.mpr hsS.1
    have h1' : s - S.a ≤ 1 := (sub_le_sub_right hsS.2 _).trans hd.2
    have hJ := h.restrict le_rfl (hs'.2.trans ht)
    have hb := fun u hi => hs u (Icc_subset_Icc_right hs'.2 hi)
    have bc := hp hS hsS h1' (he.mono (Icc_subset_Icc_right hsS.2)) hJ
      (fun _ _ => rfl) (fun _ hi => (hb _ hi).mono (by pay)) hJ hb
    have j : JetBoundOn 1 1 (nano p (s - S.a)) (J s) univ (p.V ^ (-299 : ℝ)) :=
      fun y hy => ((bc y hy).tighten (by pay) (by pay)).weaken (by pay [hs s hs' y, h0])
    exact (derivative_bs_rough h0 h1' j x).trans (by
      pay [h0, sub_le_sub_left hr.1 s, sub_pos.mpr hrs])

variable (rob : Robust p S e)
include rob

private theorem small (hb : SupLe F (p.V ^ (-500 : ℝ)))
    (h : RunPrefix p.toRoom S e F t) :
    ∀ s ∈ Icc S.a t, SupLe (run p.toRoom S e F s) (p.V ^ (-300 : ℝ)) := by
  have init : SupLe (run p.toRoom S e F S.a) (p.V ^ (-500 : ℝ)) := by rwa [run_start]
  intro s hs
  refine bootstrap (m := fun (_ : Unit) _ => p.V ^ (-300 : ℝ)) h.L (fun _ => h.reg)
    ?_ (fun _ _ => le_rfl) (fun _ => init.mono (by pay)) (fun r hr ih _ => ?_) s hs ()
  · pay
  · have hg := rob r (Icc_subset_Icc_right h.time.2 hr) _
      (still_of_small hp hS hd he h hr.2 (fun _ h' => ih _ h' ()))
    exact (hg.bound_at (h.restrict le_rfl hr.2) init ⟨hr.1, le_rfl⟩).mono (by pay)

theorem activate [Chamber.ViscousTheory] {ι : Type} [Fintype ι] {w : Wire ι} (hw : Ready p w) :
    Success p S e w := by
  have hf := WellField.total hw.well
  have aux := fun {t} => small (t := t) hp hS hd he rob hw.total
  have h := hS.through he hf (fun _ h => (aux h _ ⟨h.time.1, le_rfl⟩).mono (by pay))
  have hs := aux h
  have ha := still_of_small hp hS hd he h le_rfl hs
  obtain ⟨session, gain⟩ := Block.exit hp hS hd he hw.well hw.bound h
    (fun _ ht => (hs _ ht).mono (by pay)) (rob _ h.time _ ha)
  refine ⟨session, ha, gain, hs, fun _ ht => ?_⟩
  exact (Through.of_sup cash.L_pos (hs _ ht)).mono (by pay) (by pay [cash.shell]) (by pay)

end

/-! ## In a frame, external velocity suffices for sharpness -/

open Lens

variable {p : Cell} [Engine p] {S : Stroke} {P : ℝ} {A : Set R3}
  {e : Env} {v : ℝ → VF}

section

variable {k : Kind} (h : S.Framed p k P A)
  (he : e.Allowed p S.score.I) (h' : StillAir p S.score e v S.score.I)
include h he h'

lemma kick {t} (ht : t ∈ Ioo S.a S.b) :
    Kick (h.still ⟨ht.1.le, ht.2.le⟩) (t - S.a) (S.perturb v t)
      (p.E ^ (-3.975 : ℝ) / p.V) := by
  have a := sub_pos.mpr ht.1
  have tc : t ∈ S.score.I := ⟨ht.1.le, ht.2.le⟩
  have d : ContDiff ℝ 1 (S.score.drift e t) :=
    (((ofRealVec ℂ).contDiff.comp (S.F.smooth_velocity_at t)).add
      (he.reg.slice t tc).smooth).of_le (by decide)
  rw [show S.perturb v t = v t - S.score.drift e t + e.w t by
    unfold Stroke.perturb MotionSchedule.drift
    rw [Pi.add_apply, ← sub_sub, sub_add_cancel]
    rfl]
  exact ((Kick.small a (h.short ht.2.le)
    (((h'.reg.slice t tc).smooth.of_le (by decide)).sub d)
    (h'.value t tc)
    (h'.deriv S.a ⟨le_rfl, ht.1.le.trans ht.2.le⟩ t tc ht.1)).add
    (h.ambient he ⟨ht.1, ht.2.le⟩ ht.2.le _)).weaken a (by pay)

lemma sharp : S.Sharp p k A v (viscosityRatio p.V e.ν) := by
  have c t (ht : t ∈ Ioo S.a S.b) : S.Coarse p k A v t :=
    ⟨_, (kick h he h' ht).weaken (sub_pos.mpr ht.1) (by pay)⟩
  have w := h.setup ⟨sub_nonneg.mp h.length.1, le_rfl⟩ he h'.reg h'.sol c
  exact h.sharp he w c fun _ t ht => (kick h he h' ht).report ht.1 (by pay)

end

section
variable {U : Set R3} (h : S.Framed p .shear P U) (r : Patch S p A)

include h r

omit [Engine p] in
lemma jet_patch {t} (ht : t ∈ S.score.I) {x} (hx : x ∈ A) :
    JetBoundAt 2 1 p.h (S.F.B t) x (p.h ^ (-0.5 : ℝ) * p.E ^ (0.0000001 : ℝ)) :=
  ⟨((h.still ht).view.rough_inv x).smooth, r t ht x hx⟩

lemma patch_noise : S.Noise p .shear A where
  coarse := h.noise.coarse
  active _ ht _ hx := ((jet_patch h r ht hx).const_smul p.V⁻¹).norm_le.trans (by pay)
  shear _ _ ht _ hx := ((jet_patch h r ht hx).const_smul p.V⁻¹).le.trans (by pay)
  heat_flat ek := by cases ek
  frozen ek := by cases ek

lemma patch_sharp (he : e.Allowed p S.score.I) (h' : StillAir p S.score e v S.score.I) :
    S.Sharp p .shear A v (viscosityRatio p.V e.ν) where
  viscosity := he.viscosity
  setup := (sharp h he h').setup
  shear _ t ht x hx := by
    have c := kick h he h' ht
    rw [jetNorm_one]
    change ‖pullVec (S.F t) (S.perturb v t) x‖ +
      _ * ‖fderiv ℝ (pullVec (S.F t) (S.perturb v t)) x‖ ≤ _
    pay [S.F.norm_pullVec t (S.perturb v t) x,
      (jet_patch h r ⟨ht.1.le, ht.2.le⟩ hx).norm_le,
      c.size (S.F t x), c.derivative x, sub_pos.mpr ht.1, h.short ht.2.le]
  heat ek := by cases ek
  quad ek := by cases ek

end

theorem law [KernelTheory] [Chamber.ViscousTheory] : Dark.Law p where
  activate h d a r w := activate Engine.smooth h d a r w
  steady h := h.steady
  noise h := h.noise
  sharp := sharp
  patch_noise := patch_noise
  patch_sharp := patch_sharp
  gain h he h' := h.passive_gain (sharp h he h').setup

theorem theory [KernelTheory] [Chamber.ViscousTheory] [Passive.Theory] :
    Dark.Theory where
  eventual _ hp := (eventually_engine hp).mono fun _ _ => law

end Dark
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
