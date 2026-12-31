module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadTorus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFWindows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFTorus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadSpectrum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog -- internal
import Mathlib.Analysis.Real.Pi.Bounds

-- internal

/-!
# Projecting to the torus and controlling spectrum

A way of taking a field around some bounded set S and projecting
the picture onto the torus. (Not an idempotent; we cut then periodize.)
`Projection.spectrum`: local symbol estimates with carrier frequencies
at the core imply spectrum confinement.

Designed for the optical constructions. Combines arguments from
Drop.Cross and Splice.Beam.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

open scoped Dominance VPrice

open Torus Filter Topology

variable {d : ℕ}

/-- Fog-cut near a bounded core S (points in the closed unit ball),
then roll into the torus. -/
structure Projection (K : Scale) (q : ℝ) (S : ℋ (Set (X d)))
    (f g : ℋ (X d → ℂ)) : Prop where
  pos : 0 < q
  small : Ev (∀ y ∈ S, ‖y‖ ≤ 1)
  per : Ev (Per g)
  germ {x : ℋ (X d)} (hx : Ev (‖x‖ < 4)) :
    Ev (g =ᶠ[𝓝 x] fun y => fog S (K.val ^ (-q)) y • f y)

variable {K : Scale} {q : ℝ} {S : ℋ (Set (X d))} {f g : ℋ (X d → ℂ)}

lemma projection_roll (hq : 0 < q) (hs : Ev (∀ y ∈ S, ‖y‖ ≤ 1))
    (f : ℋ (X d → ℂ)) :
    K.Projection q S f (roll (fun y => fog S (K.val ^ (-q)) y • f y)) := /-impl-/ by
  refine ⟨hq, hs, Ev.all (per_roll _), ?_⟩
  intro x hx
  have he : Ev (2 * K.val ^ (-q) ≤ 1) := by dominance only [hq]
  evt [hx, hs, he]
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  unfold roll
  rw [tsum_eq_single 0, step_zero, add_zero]
  intro n hn
  beta_reduce
  rw [fog_eq_zero (Real.rpow_pos_of_pos K.pos _), zero_smul]
  intro z hz
  change ‖y‖ < 4 at hy
  vprice only [hs z hz, he, hy, norm_step_ge hn, Real.pi_gt_three]

namespace Projection

variable {x y : ℋ (X d)}

lemma agrees (h : K.Projection q S f g) (hy : Ev (y ∈ S))
    (hd : Ev (dist x y ≤ K.val ^ (-q))) : Ev (g =ᶠ[𝓝 x] f) := /-impl-/ by
  have he : Ev (K.val ^ (-q) ≤ 1) := by dominance only [h.pos]
  have hx : Ev (‖x‖ < 4) := by
    evt [hy, hd, h.small, he] with hy hd hs he
    vprice only [hs y hy, hd, he]
  evt [h.germ hx, hy, hd] with e hy hd
  filter_upwards [e, fog_eventually_one (Real.rpow_pos_of_pos K.pos _) hy hd] with z ez hz
  rw [ez, hz, one_smul]

lemma core (h : K.Projection q S f g) (hx : Ev (‖x‖ < 4)) (hn : ¬ Ev (g =ᶠ[𝓝 x] 0)) :
    ∃ y : ℋ (X d), Ev (y ∈ S) ∧ K.Bd (-q) (x-y) := /-impl-/ by
  have ex : Ev (∃ y ∈ S, dist x y < 2 * K.val ^ (-q)) := by
    evt [h.germ hx, Ev.not_iff.mpr hn] with e hn
    by_contra! h
    apply hn
    filter_upwards [e, fog_eventually_zero (Real.rpow_pos_of_pos K.pos _) h] with z ez hz
    rw [ez, hz, zero_smul, Pi.zero_apply]
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp ex
  obtain ⟨hy, hd⟩ := Ev.and_iff.mp hy
  simp only [dist_eq_norm] at hd
  exact ⟨y, hy, by dominance only [hd]⟩

-- begin internal

private lemma periodic_cap {m b : ℝ} (hp : Ev (Per g))
    (h : ∀ x : ℋ (X d), Ev (‖x‖ < 4) → K.Sym m b g x) (x : ℋ (X d)) :
    K.Sym m b g x := by
  obtain ⟨k, hk⟩ : ∃ k : ℋ (Z d), Ev (x + step k ∈ cube d) :=
    Ev.exists_iff.mp (Ev.all (existsUnique_cube x).exists)
  have hs := h (x + step k) (hk.mono fun hx => (norm_le_of_mem_cube hx).trans_lt Real.pi_lt_four)
  refine (((Gauge.Drift.kid _).add (.const (step k))).kthen hs).congr ?_
  exact hp.mono fun hp => .of_forall fun y => (hp y k).symm

private lemma restore {m b : ℝ} {ξ : ℋ (X d)} (hξ : K.Bd m ξ)
    (h : K.Sym m b (wave (-ξ) * g) x) :
    K.Sym m b g x := by
  have near : K.FNear (fun _ => K.val ^ m) ξ 0 :=
    (fNear_mag (fun _ => K.pow_mag m)).mpr (by simpa only [sub_zero] using hξ)
  have hw : K.Sym m 0 (wave ξ) x := by
    unfold Sym
    simp only [Real.rpow_zero]
    exact near.wave_sym x
  refine (hw.kmul₀ h).congr (Ev.all (.of_forall fun y => ?_))
  simp only [Pi.mul_apply, ← mul_assoc, wave_mul_neg, one_mul]

private lemma hit_core (h : K.Projection q S f g) {k : ℋ (Z d)}
    (reg : K.RegT g) (hk : K.Spec g k) :
    ∃ y : ℋ (X d), Ev (y ∈ S) ∧ K.Hit (fun _ => K.val ^ q) g y (lat k) := by
  have r := K.res_pow (fun _ : Fin d => q)
  obtain ⟨o, ho, hit⟩ := hk.hit r reg
  obtain ⟨x, hx, hn⟩ := hit.val r
  have small : Ev (‖x‖ < 4) := by
    have hx' := (xNear_mag (fun _ => K.pow_mag q)).mp hx.symm
    have hd := hx'.ev_lt (K.const_mag (sub_pos.mpr Real.pi_lt_four).ne').2
      (neg_lt_zero.mpr h.pos)
    evt [hd, ho]
    vprice only [hd, norm_le_of_mem_cube ho, Real.pi_lt_four]
  obtain ⟨y, hy, hxy⟩ := h.core small
    (fun he => hn (Negl.zero.congr (he.mono fun e => e.self_of_nhds.symm)))
  have hoy := hx.trans ((xNear_mag (fun _ => K.pow_mag q)).mpr hxy)
  exact ⟨y, hy, hit.move r hoy (.refl _)⟩

-- end internal

/-- Suppose the cut field around each core point y, on a box at cutoff scale
(price -q), has symbol estimates with frequency cap θ after demodulation
at carrier frequency ξ(y). Then every non-negligible Fourier mode of the
periodization is within price θ of *some* ξ(y). We also get a global (coarser)
symbol estimate and regularity in the torus algebra.

In the proof, a spectral frequency yields a phase-space hit somewhere
in the fundamental cube at resolution q. A hit needs a non-negligible
value nearby; thus it is near the core by support, so there is actually
a hit at some core point. Apply the demodulated bounds around that point. -/
theorem spectrum (h : K.Projection q S f g)
    {θ m : ℝ} (hq : q ≤ θ) (hm : θ ≤ m) (b : ℝ)
    (ξ : (ℋ (X d)) → ℋ (X d))
    (shift : ∀ y : ℋ (X d), Ev (y ∈ S) →
      K.Bd m (ξ y) ∧ ∀ x : ℋ (X d), K.Bd (-q) (x-y) →
        K.Sym θ b (wave (-ξ y) * g) x) :
    (∀ x : ℋ (X d), K.Sym m b g x) ∧
    K.RegT g ∧
    ∀ k : ℋ (Z d), K.Spec g k → ∃ y : ℋ (X d), Ev (y ∈ S) ∧ K.Bd θ (lat k - ξ y) := /-impl-/ by
  have cap (x : ℋ (X d)) : K.Sym m b g x := by
    refine periodic_cap h.per ?_ x
    intro z hz
    by_cases he : Ev (g =ᶠ[𝓝 z] 0)
    · exact Gauge.Sym.zero.congr he
    obtain ⟨y, hy, hzy⟩ := h.core hz he
    obtain ⟨hξ, hs⟩ := shift y hy
    exact restore hξ ((hs z hzy).kcost hm)
  have reg := ((regT_sym_iff h.per _ _).mp cap).1
  refine ⟨cap, reg, ?_⟩
  intro k hk
  obtain ⟨y, hy, hit⟩ := h.hit_core reg hk
  have shifted : K.Hit (fun _ => K.val ^ q) (wave (-ξ y) * g) y (lat k - ξ y) := by
    apply (hit_wave_iff (-ξ y)).mpr
    simpa only [sub_neg_eq_add, sub_add_cancel] using hit
  have near := shifted.freq (K.res_pow _) (K.res_pow (fun _ => θ))
    (fun _ => by dominance only [hq]) b (fun x hx =>
      (shift y hy).2 x ((xNear_mag (fun _ => K.pow_mag q)).mp hx.symm))
  refine ⟨y, hy, ?_⟩
  simpa only [sub_zero] using (fNear_mag (fun _ => K.pow_mag θ)).mp near

end Projection

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
