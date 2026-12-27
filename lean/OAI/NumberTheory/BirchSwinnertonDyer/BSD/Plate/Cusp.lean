module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Actual
import Mathlib.Analysis.Analytic.IsolatedZeros
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Spiral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Room

/-!
# Smooth log growth on the exponential half-plane
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Stage

open Filter Topology

def euler : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.mul ℝ ℂ

/-- Coordinates in the Euler frame. -/
def whorl : (Room ℂ).Form →ₐ[ℂ] (Room ℂ).Form :=
  AlgHom.pi fun z => (Blade.pull (euler z).toLinearMap).comp (Pi.evalAlgHom _ _ z)

theorem whorl_apply (a z) : whorl a z = Blade.pull (euler z).toLinearMap (a z) := rfl

theorem pull_cexp (a : (Room ℂ).Form) (z) :
    (Room ℂ).pull (Room ℂ) Complex.exp a z = whorl a z.exp := by
  rw [pull_apply,whorl_apply]
  have h : (Room ℂ).D (Room ℂ) Complex.exp z = (euler z.exp).toLinearMap := by
    have e := ((Room ℂ).smooth_id z).dv_cexp
    rw [dv,dv,D_id] at e; exact e
  rw [h]
  rfl

theorem Good.whorl {a} {z : ℂ} (h : (Room ℂ).Good a z) :
    (Room ℂ).Good (whorl a) z :=
  good_room_iff.mpr (((smooth_room_iff.mpr euler.contDiff z).prodMk h.smooth).trans
    (smooth_room_iff.mpr (Blade.contDiff_pull _) _))

/-- In Euler frame, extends smoothly through 0. -/
def Tight (a : (Room ℂ).Form) : Prop :=
  ∃ b : ℂ → Blade ℂ, (Room ℂ).Good b 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), whorl a z = b z

variable {a b : (Room ℂ).Form}

theorem Good.tight (h : (Room ℂ).Good a 0) : Tight a :=
  ⟨_,h.whorl,.of_forall fun _ => rfl⟩

namespace Tight

theorem congr (h : Tight a) (e : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z = b z) : Tight b := by
  obtain ⟨c,hc,g⟩ := h
  refine ⟨_,hc,?_⟩
  filter_upwards [e,g] with z e g
  rw [← g,whorl_apply,whorl_apply,e]

theorem add (h : Tight a) (k : Tight b) : Tight (a+b) := by
  obtain ⟨_,ha,e⟩ := h
  obtain ⟨_,hb,f⟩ := k
  refine ⟨_,ha.add hb,?_⟩
  rw [map_add]
  filter_upwards [e,f] with z e f; simp [e,f]

theorem mul (h : Tight a) (k : Tight b) : Tight (a*b) := by
  obtain ⟨_,ha,e⟩ := h
  obtain ⟨_,hb,f⟩ := k
  refine ⟨_,ha.mul hb,?_⟩
  rw [map_mul]
  filter_upwards [e,f] with z e f; simp [e,f]

theorem nsmul (h : Tight a) (n : ℕ) : Tight (n • a) := by
  induction n with
  | zero => rw [zero_smul]; exact (Room ℂ).good_zero.tight
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem dLog_id : Tight ((Room ℂ).dLog (fun z => z)) := by
  refine ⟨fun _ => Blade.of LinearMap.id, good_const _, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← Complex.exp_log (show z ≠ 0 from hz), ← pull_cexp,
      smooth_cexp.pull_dLog (Room ℂ).smooth_id, (Room ℂ).smooth_id.dLog_cexp,
      ((Room ℂ).smooth_id _).df_apply,dv,D_id]
  rfl

theorem dLog {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0)
    (nz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0) : Tight ((Room ℂ).dLog f) := by
  have m : ¬ ∀ᶠ z in 𝓝 0, f z = 0 := by
    intro e
    obtain ⟨_,n,p⟩ := (nz.and (e.filter_mono nhdsWithin_le_nhds)).exists
    exact n p
  obtain ⟨n,g,hg,ng,e⟩ := h.exists_eventuallyEq_pow_smul_nonzero_iff.mpr m
  simp only [sub_zero,smul_eq_mul] at e
  have k := (Scene.holAt_salon_iff.mpr hg).smooth
  refine ((dLog_id.nsmul n).add (k.good_dLog ng).tight).congr ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_eventually_nhds.mpr e).filter_mono nhdsWithin_le_nhds,
      k.eventually.filter_mono nhdsWithin_le_nhds,
      (hg.continuousAt.eventually_ne ng).filter_mono nhdsWithin_le_nhds] with z hz e k ng
  rw [(Room ℂ).dLog_congr e,
      (((Room ℂ).smooth_id z).pow n).dLog_mul k (pow_ne_zero _ hz) ng,
      ((Room ℂ).smooth_id z).dLog_pow]
  rfl

theorem extension (h : Tight a) :
    ∃ b : ℂ → Blade ℂ, (∀ z, z ≠ 0 → whorl a z = b z) ∧
      ∀ z, (z ≠ 0 → (Room ℂ).Good a z) → (Room ℂ).Good b z := by
  classical
  obtain ⟨b,hb,e⟩ := h
  refine ⟨fun z => if z = 0 then b z else whorl a z,fun _ hz => (_root_.ite_eq_right hz).symm, ?_⟩
  intro z hz
  by_cases t : z = 0
  · subst z
    apply hb.congr
    filter_upwards [eventually_nhdsWithin_iff.mp e] with w e
    split
    · rfl
    · exact (e ‹_›).symm
  · apply (hz t).whorl.congr
    filter_upwards [eventually_ne_nhds t] with w hw using (_root_.ite_eq_right hw).symm

theorem bounded (h : Tight a) {r : ℝ}
    (g : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r → (Room ℂ).Good a z) :
    ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r → ‖whorl a z‖ ≤ C := by
  obtain ⟨b,e,bg⟩ := h.extension
  have c : ContinuousOn b (Metric.closedBall 0 r) :=
    fun z hz => (bg z (fun nz => g z nz (by simpa using hz))).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn c
  exact ⟨C,fun z nz hz => by rw [e z nz]; exact hC z (by simpa)⟩

end Tight
end Stage

namespace SNC

open BSD.Common CategoryTheory Filter Set Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

open Stage

variable {u : ℂ → K.U.space.pt r} {v : ℂ → K.X.space.pt r}

structure Cusp (u : ℂ → K.U.space.pt r) (v : ℂ → K.X.space.pt r) : Prop where
  hol : (Salon ℂ).HolAt (K.dome r) v 0
  agree : (fun z => K.rise r (u z)) =ᶠ[𝓝[≠] (0 : ℂ)] v

namespace Cusp

variable {K r}
variable (h : K.Cusp r u v)
include h

theorem tends : Tendsto u (𝓝[≠] (0 : ℂ)) (K.skyline r (v 0)) :=
  tendsto_comap_iff.mpr ((h.hol.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    h.agree.symm)

theorem agree_near :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), (fun w => K.rise r (u w)) =ᶠ[𝓝 z] v := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp h.agree)] with z hz nz
  filter_upwards [hz,eventually_ne_nhds (show z ≠ 0 from nz)] with w e n using e n

theorem punctured :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), (Salon ℂ).HolAt (K.air r) u z := by
  filter_upwards [h.agree_near,h.hol.eventually.filter_mono nhdsWithin_le_nhds] with z e g
  have t := g.congr e.symm
  obtain ⟨_,l⟩ := K.rise_localIso r (u z)
  have c : ContinuousAt u z := by
    rw [ContinuousAt,(K.rise_open r).isEmbedding.nhds_eq_comap,tendsto_comap_iff]
    exact t.continuousAt
  exact (l.holAt_iff_post c).mpr t

theorem tight_float {a} (ha : (K.dome r).Good a (v 0)) :
    Tight ((Room ℂ).pull (K.air r) u (K.float r a)) := by
  refine (ha.pull h.hol.smooth).tight.congr ?_
  filter_upwards [h.agree_near,h.punctured] with z e g
  erw [float,g.smooth.pull_pull (K.rise_smooth r _)]
  exact (Room ℂ).pull_congr _ e.symm _

theorem tight_hook {f} (hf : K.D.Clears f ⟨r,v 0⟩) :
    Tight ((Room ℂ).pull (K.air r) u (K.hook r f)) := by
  let g (z : ℂ) := f ⟨r,v z⟩
  have k : AnalyticAt ℂ g 0 :=
    Scene.holAt_salon_iff.mp (h.hol.trans (K.X.holAt_of_algAt r hf.algAt))
  have n : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z ≠ 0 := by
    filter_upwards [h.agree,h.tends.eventually (K.sky_nz r hf)] with z e n
    unfold g; rw [← e]; exact n
  refine (Tight.dLog k n).congr ?_
  filter_upwards [h.agree_near,h.punctured,h.tends.eventually (K.sky_hol r hf.algAt)] with z e p s
  refine ((p.smooth.pull_dLog s.smooth).trans ((Room ℂ).dLog_congr ?_)).symm
  exact e.fun_comp (fun x => f ⟨r,x⟩)

theorem tight {a} (ha : K.Spiral r (v 0) a) :
    Tight ((Room ℂ).pull (K.air r) u a) := by
  induction ha with
  | plain ha => exact h.tight_float ha
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | left hf _ ih => rw [map_mul]; exact (h.tight_hook hf).mul ih
  | congr _ e ih =>
    refine ih.congr ?_
    filter_upwards [h.tends.eventually e] with z e
    rw [pull_apply,pull_apply,e]

/-- Exponential plot bound on any closed half-plane. -/
theorem exp_bound {a} (ha : K.Spiral r (v 0) a)
    (ga : ∀ y, (K.air r).Good a y)
    {d : ℝ}
    (su : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp d → (Room ℂ).SmoothAt (K.air r) u z) :
    ∃ C : ℝ, ∀ z : ℂ, z.re ≤ d →
      ‖((Room ℂ).pull (K.air r) (fun z => u z.exp) a z : Blade ℂ)‖ ≤ C := by
  obtain ⟨C,hC⟩ := (h.tight ha).bounded (fun z nz l => (ga _).pull (su z nz l))
  refine ⟨C,fun z hz => ?_⟩
  have l : ‖z.exp‖ ≤ Real.exp d := by rwa [Complex.norm_exp, Real.exp_le_exp]
  rw [← (smooth_cexp z).pull_pull (su _ (Complex.exp_ne_zero z) l), pull_cexp]
  exact hC _ (Complex.exp_ne_zero z) l

end Cusp

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
