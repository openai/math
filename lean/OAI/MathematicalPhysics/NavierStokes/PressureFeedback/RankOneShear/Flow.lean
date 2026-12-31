module

public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.AsymptoticField.MovingDomain.SharpArcs
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.VelocityPotentialEstimatesAndHeat
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.AlgebraForRankOneShears
public import OAI.Analysis.AsymptoticField.Flow.Regularity

import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.AsymptoticField.Flow.Chart

/-!
# Internal units and real flow geometry

Change **time only**, writing trial time as center plus `C` times internal time.
Rescale velocities and viscosities accordingly. This lets us work with normalized shear,
normalized aperture and a long look-back interval. The strip proof is in these units
until changing back at the end of `StripEstimates.lean`.

Real analysis through this long interval: in particular `Trial.flowing`, stability
and transfer of shear geometry to actual trajectories.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField MovingDomain Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

/-! ## Hypotheses in internal units -/

namespace Window

/-- Internal aperture (signed). -/
def j (w : Window) : 𝓡 := w.width / w.C

def short (w : Window) : Strip := ⟨0, w.j⟩

/-- Long interval; extends the diameter into the past. -/
def long (w : Window) : Set 𝓡 :=
  Icc (-(w.r ^ 4)) 0 ∪ w.short.I

/-- Internal viscosity. -/
def heat (w : Window) : 𝓡 := w.C * w.ν

abbrev shearFee (w : Window) : ℝ := (w.R ^ 1000000)⁻¹
abbrev tiny (w : Window) : ℝ := (w.R ^ 2000000)⁻¹

/-- Rate for the actual solution. Saves a factor off the diffusive scale. -/
def L (w : Window) := (Real.sqrt ‖w.heat‖ * w.R)⁻¹

end Window

/-- Rescaled hypotheses for the prepared Euler trial. -/
structure Nominal (w : Window) (z : Stage) : Prop extends Evolves w.long w.R 0 z where
  shear : NilGeometry w.long 1 z.u w.shearFee
  u_size : Small w.long z.u w.tiny
  H_size : Small w.long z.H w.tiny
  h_size : Small w.long z.h w.P
  η_size : Small w.long z.η w.P
  H_price : Priced w.short z.H w.tiny
  h_price : Priced w.short z.h w.P
  H_band : Band w.long w.R z.H
  h_band : Band w.long w.R z.h
  ω_band : Band w.long w.P z.ω
  η_band : Band w.long w.P z.η

/-- Comparison pair: nominal Euler trial `b`, and trial `z` with viscosity `μ` (either
the viscous trial or `b` itself). -/
structure Trial (w : Window) (z b : Stage) (μ : 𝓡) : Prop extends Evolves w.long w.R μ z where
  nom : Nominal w b
  either : μ = w.heat ∨ (μ = 0 ∧ z = b)
  H_error : Small w.long (z.H - b.H) w.E
  h_error : Small w.long (z.h - b.h) w.E
  H_price_error : Priced w.short (z.H - b.H) w.E
  h_price_error : Priced w.short (z.h - b.h) w.E
  H_band : Band w.long w.R z.H
  h_band : Band w.long w.R z.h
  ω_error : Small w.long (z.ω - b.ω) w.E
  η_error : Small w.short.I (selfVel z.η - selfVel b.η) w.E

lemma Nominal.trial {w : Window} {z} (h : Nominal w z) : Trial w z z 0 := by
  have er : 0 ≤ w.E := w.E_pos.le
  have zero (I : Set 𝓡) (f : Field3) : Small I (f - f) w.E := by
    rw [sub_self]; exact fun _ _ _ => norm_zero.trans_le er
  exact
    { h.toEvolves with
      nom := h
      either := .inr ⟨rfl, rfl⟩
      H_error := zero ..
      h_error := zero ..
      H_price_error := by rw [sub_self]; exact fun _ => (LineExtensionBound.zero solo).mono er
      h_price_error := by rw [sub_self]; exact fun _ => (LineExtensionBound.zero solo).mono er
      H_band := h.H_band
      h_band := h.h_band
      ω_error := zero ..
      η_error := zero .. }

/-! ## Arithmetic for internal units -/

namespace Window
variable (w : Window)

lemma one_lt_R : Trop.Trigger w.R (1 < w.R) := w.r_big
lemma R_pos : 0 < w.R := zero_lt_one.trans w.one_lt_R

lemma norm_r : ‖w.r‖ = w.R := rfl

lemma cost_P : Trop.Trigger w.P (w.R ^ 10000000 ≤ w.P) := by
  apply le_trans _ w.P_big
  rw [← inv_inv (w.R ^ 10000000)]
  exact inv_anti₀ (norm_pos_iff.mpr w.C_pos.ne') w.C_small

lemma cost_C : Trop.Trigger ‖w.C‖
    (0 < ‖w.C‖ ∧ ‖w.C‖⁻¹ ≤ w.P ∧ ‖w.C‖ ≤ (w.R ^ 10000000)⁻¹) :=
  ⟨norm_pos_iff.mpr w.C_pos.ne', w.P_big, w.C_small⟩

lemma cost_E : Trop.Trigger w.E (0 < w.E ∧ w.E ≤ (w.P ^ 10000000)⁻¹) :=
  ⟨w.E_pos, w.E_small⟩

lemma cost_ν : Trop.Trigger ‖w.ν‖ (0 < ‖w.ν‖ ∧ ‖w.ν‖ ≤ w.E ^ 2) :=
  ⟨norm_pos_iff.mpr w.ν_pos.ne', w.ν_small⟩

lemma cost_heat : ‖w.heat‖ = ‖w.C‖ * ‖w.ν‖ := norm_mul w.C w.ν

lemma heat_pos : 0 < w.heat := mul_pos w.C_pos w.ν_pos

lemma j_abs : |w.j| ≤ 1 := by
  rw [j, abs_div, abs_of_pos w.C_pos]
  exact (div_le_one w.C_pos).mpr w.width_le

lemma j_le : ‖w.j‖ ≤ 1 :=
  (HasSolidNorm.solid (w.j_abs.trans (le_abs_self _))).trans_eq (norm_one (α := 𝓡))

end Window

namespace CostScope

attribute [scoped trop_rule]
  Window.one_lt_R Window.norm_r Window.cost_P Window.cost_C Window.cost_E
  Window.cost_ν Window.cost_heat Window.j_le

end CostScope

open scoped CostScope

namespace Window
variable (w : Window)

lemma one_lt_P : 1 < w.P := by trop []
lemma P_pos : 0 < w.P := zero_lt_one.trans w.one_lt_P

lemma L_pos : 0 < w.L := by unfold L; trop []

lemma cost_L : Trop.Trigger w.L (0 < w.L ∧ ‖w.heat‖ * w.L ^ 2 = (w.R ^ 2)⁻¹) := by
  refine ⟨w.L_pos, ?_⟩
  unfold L
  trop []

/-! ## Time intervals and strip parametrization -/

/-- Running time on the slit. -/
def run (w : Window) (s : 𝓡) : 𝓡 := w.j * s

lemma short_tick : w.short.tick = w.run := funext fun _ => zero_add _

lemma run_regular : Regular w.run := (.const _ : Regular (fun _ : 𝓡 => w.j)).mul .id

lemma run_zero : w.run 0 = 0 := mul_zero _

lemma short_I : w.short.I = w.run '' slit := by rw [Strip.I, w.short_tick]

lemma short_mem : MapsTo w.run slit w.short.I := by rw [short_I]; exact mapsTo_image ..

lemma short_zero : (0 : 𝓡) ∈ w.short.I := by rw [← w.run_zero]; exact w.short_mem zero_mem_slit

lemma short_slit : w.short.I ⊆ slit := by
  rw [short_I]
  rintro _ ⟨s, hs, rfl⟩
  rw [run, mul_comm]
  exact slit_mul hs w.j_abs

lemma short_bound {t} (ht : t ∈ w.short.I) : ‖t‖ ≤ 1 := norm_le_of_slit (w.short_slit ht)

lemma short_sub : w.short.I ⊆ w.long := subset_union_right

lemma long_mem : MapsTo w.run slit w.long := fun _ hs => w.short_sub (w.short_mem hs)

lemma long_zero : (0 : 𝓡) ∈ w.long := w.short_sub w.short_zero

lemma short_ord : w.short.I.OrdConnected := by
  rw [short_I]
  let L := w.j • (LinearMap.id : 𝓡 →ₗ[𝓡] 𝓡)
  exact (ordConnected_slit.convex.linear_image L).ordConnected

lemma long_ord : w.long.OrdConnected := by
  rw [ordConnected_iff_uIcc_subset_left w.long_zero]
  rintro t (ht | ht)
  · have hz : -(w.r ^ 4) ≤ 0 := neg_nonpos.mpr (pow_nonneg w.r_pos.le _)
    exact (ordConnected_Icc.uIcc_subset (right_mem_Icc.mpr hz) ht).trans subset_union_left
  · exact (w.short_ord.uIcc_subset w.short_zero ht).trans w.short_sub

lemma long_bound {t} (ht : t ∈ w.long) : ‖t‖ ≤ w.R ^ 4 := by
  rcases ht with ht | ht
  · have he : |t| ≤ |w.r ^ 4| := by
      rw [abs_of_nonpos ht.2]
      exact (neg_le.mpr ht.1).trans (le_abs_self _)
    exact (norm_le_norm_of_abs_le_abs he).trans_eq (norm_pow ..)
  · trop [w.short_bound ht]

lemma long_length {s t} (hs : s ∈ w.long) (ht : t ∈ w.long) : ‖t - s‖ ≤ w.R ^ 4 := by
  trop [w.long_bound hs, w.long_bound ht]

end Window

namespace CostScope

attribute [scoped trop_rule] Window.cost_L

end CostScope

/-! ## Long-interval bounds from the hypotheses of the trial -/

section

open scoped CostScope

lemma Small.recover {X : Type} [NormedAddCommGroup X] [IsUltrametricDist X]
    {f g : Sheet3 X} {I A B} (h : Small I (f - g) A) (k : Small I g B) :
    Small I f (max A B) := by simpa only [sub_add_cancel] using h.add k

variable {w : Window} {z b : Stage} {μ : 𝓡}

namespace Nominal

lemma geometry (h : Nominal w b) {a d} (hi : uIcc a d ⊆ w.long)
    {y} (hy : CTraj b.u y (uIcc a d)) :
    ∃ M, Shear M ∧ ∀ t ∈ uIcc a d, ‖jac b.u t (y t) - M‖ ≤ w.shearFee := by
  simpa only [jac, one_smul] using h.shear hi hy

lemma at_point (h : Nominal w b) {t} (ht : t ∈ w.long) (x) :
    ∃ M, Shear M ∧ ‖jac b.u t x - M‖ ≤ w.shearFee := by
  have hy : CTraj b.u (fun _ => x) (uIcc t t) := cTraj_self
  obtain ⟨M, hM, hk⟩ := h.geometry (w.long_ord.uIcc_subset ht ht) hy
  exact ⟨M, hM, hk t left_mem_uIcc⟩

lemma ju_size (h : Nominal w b) : Small w.long (jac b.u) 1 := by
  intro t ht x
  obtain ⟨M, hM, hk⟩ := h.at_point ht x
  rw [← sub_add_cancel (jac b.u t x) M]
  trop [hM.norm, hk]

variable [NearlyInternal.ColKernelTheory]

lemma u_band (h : Nominal w b) : Band w.long w.P b.u :=
  h.velocity.band (h.H_band.mono w.R_pos (by trop [])) h.ω_band

lemma ju_band (h : Nominal w b) : Band w.long w.P (jac b.u) :=
  h.u_band.jac w.P_pos

lemma ju_chord (h : Nominal w b) {t} (ht : t ∈ w.long) (x y) :
    ‖jac b.u t x - jac b.u t y‖ ≤ ‖x - y‖ * w.P := by
  simpa only [mul_one] using h.ju_size.chord h.velocity.smooth.jac h.ju_band w.P_pos ht x y

lemma v_band (h : Nominal w b) : Band w.long w.P b.v :=
  h.tanVel.band (h.h_band.mono w.R_pos (by trop [])) h.η_band

lemma v_size (h : Nominal w b) : Small w.long b.v (w.P ^ 2) :=
  (h.tanVel.small w.R_pos h.h_size h.η_size).mono (by trop [])

end Nominal

namespace Trial

lemma H_size (h : Trial w z b μ) : Small w.long z.H w.tiny :=
  (h.H_error.recover h.nom.H_size).mono (by trop [])

lemma jH_size (h : Trial w z b μ) : Small w.long (jac z.H) w.shearFee :=
  (h.H_size.jac h.H h.H_band w.R_pos).mono (by trop [])

lemma h_size (h : Trial w z b μ) : Small w.long z.h w.P :=
  (h.h_error.recover h.nom.h_size).mono (by trop [])

lemma v_error (h : Trial w z b μ) : Small w.short.I (z.v - b.v) w.E := by
  rw [Stage.v, Stage.v, add_sub_add_comm]
  exact ((h.h_error.shrink w.short_sub).add h.η_error).mono (by trop [])

variable [NearlyInternal.ColKernelTheory]

lemma v_size (h : Trial w z b μ) : Small w.short.I z.v (w.P ^ 2) :=
  (h.v_error.recover (h.nom.v_size.shrink w.short_sub)).mono (by trop [])

lemma u_error (h : Trial w z b μ) : Small w.long (z.u - b.u) (w.R * w.E) :=
  ((h.velocity.sub h.nom.velocity).small w.R_pos h.H_error h.ω_error).mono (by trop [])

lemma u_size (h : Trial w z b μ) : Small w.long z.u w.tiny :=
  (h.u_error.recover h.nom.u_size).mono (by trop [])

lemma ju_error (h : Trial w z b μ) : Small w.long (jac z.u - jac b.u) (w.R * w.E) := by
  have ha := h.H_error.jac (h.H.sub h.nom.H) (h.H_band.sub h.nom.H_band) w.R_pos
  refine (((h.velocity.sub h.nom.velocity).small_jac ha h.ω_error).mono ?_).congr
    (fun _ ht => (jac_sub h.velocity.smooth h.nom.velocity.smooth ht).symm)
  trop []

lemma ju_size (h : Trial w z b μ) : Small w.long (jac z.u) 1 :=
  (h.ju_error.recover h.nom.ju_size).mono (by trop [])

lemma ω_size (h : Trial w z b μ) : Small w.long z.ω 1 := by
  refine (((Lin.ax.small h.ju_size).sub (Lin.ax.small h.jH_size)).mono ?_).congr ?_
  · trop []
  · exact fun _ ht => funext fun x => (sub_eq_iff_eq_add'.mpr (h.velocity.ax ht x)).symm

lemma ju_compare (h : Trial w z b μ) {t} (ht : t ∈ w.long) (x y) :
    ‖jac z.u t x - jac b.u t y‖ ≤ max (w.R * w.E) (‖x - y‖ * w.P) := by
  rw [← sub_add_sub_cancel _ (jac b.u t x)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le_max (h.ju_error ht x) (h.nom.ju_chord ht x y))

end Trial

end

/-!
## Long-strip passage

The nilpotent leading velocity gradient controls amplification on
long intervals by linear growth rather than Grönwall. We compare
trajectories via the nominal propagator, so no preliminary stability
is needed on the second system.
-/

section

open scoped CostScope

/-- The excursion bound for a shear on a time leg. -/
abbrev stretch (a b : 𝓡) : ℝ := max 1 ‖b - a‖

lemma stretch_mono {a b s t : 𝓡} (h : uIcc s t ⊆ uIcc a b) :
    stretch s t ≤ stretch a b :=
  max_le_max le_rfl (norm_le_norm_of_abs_le_abs (abs_sub_le_of_uIcc_subset_uIcc h))

lemma shear_stable {M} (hm : Shear M) (a b) :
    LinStable (fun _ y => M *ᵥ y) a b (stretch a b) := by
  have h := Bi.mulVec.fix hm.norm
  refine ⟨by trop [], NearlyInternalOn.id.snd.clm h.clm, fun _ _ => ⟨h.clm, rfl⟩, ?_⟩
  intro s hs t ht y hy
  have proj (r) (hr : r ∈ uIcc s t) : ‖M *ᵥ y r‖ ≤ ‖y s‖ := by
    have he : M *ᵥ y r = M *ᵥ y s :=
      (hy.ni.clm h.clm).eq_of_deriv_zero_of_mem (fun x hx => by
        have d := h.clm.hasFDerivAt.comp_hasDerivWithinAt _ (hy.deriv x hx)
        rwa [Lin.clm_apply, Matrix.mulVec_mulVec, hm.square, Matrix.zero_mulVec] at d) hr
    rw [he]
    exact h.bound _
  rw [← sub_add_cancel (y t) (y s)]
  trop [hy.ni.norm_sub_le' hy.deriv proj,
    stretch_mono ((uIcc_subset_uIcc_left ht).trans (uIcc_subset_uIcc_right hs))]

variable {w : Window} {u : Field3}

structure Flowing (w : Window) (u : Field3) : Prop where
  smooth : Smooth w.long u
  small : Small w.long u w.tiny
  shear : ∀ ⦃a d⦄, uIcc a d ⊆ w.long → ∀ ⦃y⦄, CTraj u y (uIcc a d) →
    ∃ M, Shear M ∧ ∀ t ∈ uIcc a d, ‖jac u t (y t) - M‖ ≤ w.shearFee

lemma stretch_long {a d} (ha : a ∈ w.long) (hd : d ∈ w.long) :
    stretch a d ≤ w.R ^ 4 := by trop [w.long_length ha hd]

namespace Flowing
variable {a d : 𝓡}

lemma stable_eq (h : Flowing w u) (ha : a ∈ w.long) (hd : d ∈ w.long)
    {y} (hy : CTraj u y (uIcc a d)) :
    LinStable (clin u y) a d (stretch a d) := by
  have hs := w.long_ord.uIcc_subset ha hd
  obtain ⟨M, hM, he⟩ := h.shear hs hy
  refine (shear_stable hM a d).perturb (ε := w.shearFee) (by trop []) ?_ ?_
    (fun _ _ => ⟨_, rfl⟩) ?_
  · unfold LinStable.gain
    trop [stretch_long ha hd]
  · exact (RegOn.toNIDiff (h.smooth.mono hs).joint isOpen_univ).clin_ni hy.ni
  · intro t ht x
    rw [clin_eq_dirDerivWithin, ← dx, ← jac_apply, ← Matrix.sub_mulVec]
    exact (Bi.mulVec.bound ..).trans
      (mul_le_mul_of_nonneg_right (he t ht) (norm_nonneg x))

lemma stable (h : Flowing w u) (ha : a ∈ w.long) (hd : d ∈ w.long) (x) : StableFlow u a d x := by
  have hs := w.long_ord.uIcc_subset ha hd
  obtain ⟨y, hy, he⟩ := NearlyInternalOn.exists_traj
    (h.smooth.mono hs).joint.ni (fun _ ht => h.small (hs ht)) x
  exact ⟨y, hy, he, _, h.stable_eq ha hd hy⟩

lemma good (h : Flowing w u) (ha : a ∈ w.long) (hd : d ∈ w.long) (x) : GoodFlow u a d x :=
  (h.stable ha hd x).good (h.smooth.mono (w.long_ord.uIcc_subset ha hd)).joint

lemma lin (h : Flowing w u) (ha : a ∈ w.long) (hd : d ∈ w.long) (x) :
    LinStable (clin u (fun t => cflow u a t x)) a d (stretch a d) :=
  h.stable_eq ha hd (h.good ha hd x).traj

lemma inverse (h : Flowing w u) (ha : a ∈ w.long) (hd : d ∈ w.long) (x) :
    cflow u d a (cflow u a d x) = x := by
  have p := (h.good ha hd x).traj
  rw [uIcc_comm] at p
  exact ((h.good hd ha _).eq p rfl (right_mem_uIcc)).symm.trans cflow_self

lemma reg (h : Flowing w u) :
    RegularOn (fun q => cflow u q.1 q.2.1 q.2.2) (w.long ×ˢ w.long ×ˢ univ) :=
  RegOn.cflow_of_stable h.smooth.joint w.long_ord (fun _ ha _ hd => h.stable ha hd)

lemma path (h : Flowing w u) (ha : a ∈ w.long) (x) :
    CTraj u (fun t => cflow u a t x) w.long :=
  ⟨(h.reg.ni.holdLeft ha).holdRight (mem_univ x), fun _ ht =>
    (RegOn.flowRegularity h.smooth.joint w.long_ord).speedWithin ⟨ha, ht, h.stable ha ht x⟩⟩

/-- Compare via the propagated value at final time as a function of
the insertion time. -/
lemma shadow (h : Flowing w u) {v : Field3} (hv : Small w.long (v - u) (w.R * w.E))
    (hi : uIcc a d ⊆ w.long) {y} (hy : CTraj v y (uIcc a d)) :
    ‖y d - cflow u a d (y a)‖ ≤ w.R ^ 9 * w.E := by
  have ha := hi left_mem_uIcc
  have hd := hi right_mem_uIcc
  let lin (t) := clin u (fun s => cflow u t s (y t))
  let f (t) := cflow u t d (y t)
  let g (t) := cflow (lin t) t d ((v - u) t (y t))
  have hf : NearlyInternalOn f (uIcc a d) :=
    h.reg.ni.comp (NearlyInternalOn.id.prod ((NearlyInternalOn.const d).prod hy.ni))
      fun _ ht => ⟨hi ht, hd, trivial⟩
  have slope (t) (ht : t ∈ uIcc a d) : HasDerivWithinAt f (g t) (uIcc a d) t := by
    obtain ⟨L, hl, he⟩ := (RegOn.flowRegularity h.smooth.joint w.long_ord).deriv t (hi ht) d hd (y t)
      (h.stable (hi ht) hd (y t))
    have eqn : L (1, 0, v t (y t)) = g t := by rw [he, one_smul, zero_smul, add_zero]; rfl
    rw [← eqn]
    exact hl.comp_hasDerivWithinAt (f := fun s => (s, d, y s)) t
      (hasDerivWithinAt_timeGraph ((hasDerivWithinAt_const _ _ d).prodMk (hy.deriv t ht)))
      (fun _ hs => ⟨hi hs, hd, trivial⟩)
  have bound (t) (ht : t ∈ uIcc a d) : ‖g t‖ ≤ w.R ^ 5 * w.E := by
    refine ((h.lin (hi ht) hd (y t)).cflow_bound _).trans ?_
    trop [hv (hi ht) (y t), stretch_long (hi ht) hd]
  rw [← show f d = y d from cflow_self]
  exact (hf.norm_sub_le' slope bound).trans (by trop [stretch_long ha hd])

end Flowing

variable [NearlyInternal.ColKernelTheory] {b z : Stage} {μ : 𝓡}

lemma Nominal.flowing (h : Nominal w b) : Flowing w b.u :=
  ⟨h.velocity.smooth, h.u_size, fun _ _ hi _ hy => h.geometry hi hy⟩

lemma Trial.flowing (h : Trial w z b μ) : Flowing w z.u := by
  refine ⟨h.velocity.smooth, h.u_size, ?_⟩
  intro a d hi y hy
  have hn := h.nom.flowing
  obtain ⟨M, hM, he⟩ := hn.shear hi
    (hn.good (hi left_mem_uIcc) (hi right_mem_uIcc) (y a)).traj
  refine ⟨M, hM, fun t ht => ?_⟩
  have hs := uIcc_subset_uIcc_left ht
  rw [← sub_add_sub_cancel _ (jac b.u t (cflow b.u a t (y a)))]
  trop [hn.shadow h.u_error (hs.trans hi) (hy.mono hs),
    h.ju_compare (hi ht) (y t) (cflow b.u a t (y a)), he t ht]

lemma Trial.flow_error (h : Trial w z b μ) {a d} (ha : a ∈ w.long) (hd : d ∈ w.long) (x) :
    ‖cflow z.u a d x - cflow b.u a d x‖ ≤ w.R ^ 9 * w.E := by
  simpa only [cflow_self] using
    h.nom.flowing.shadow h.u_error (w.long_ord.uIcc_subset ha hd) (h.flowing.good ha hd x).traj

end

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
