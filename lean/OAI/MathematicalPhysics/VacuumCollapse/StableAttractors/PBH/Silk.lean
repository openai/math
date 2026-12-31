module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.WedgeSound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSavings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOfLineJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.SecondTailStrip

/-!
# Radial Taylor gain; removability

Geometry and analysis tools for the PBH argument in `Reef`, `Narrows`,
`FlatAPI`. We work with isotropic radius `rad` about the axis. On
the strip (the region of poor regularity) comparable up to powers
with the angular ρ, and away from the axis the derivative costs are
at most inverse polynomial in the radius. Rapidly vanishing factors
can compensate for these losses. Here:

* `rapid_taylor`: estimates of rapid decay with all derivatives from
  bounded estimates on segments from the axis (where jets must vanish).
* `Falls`: a pointwise decay criterion for removability, with vanishing jets.
* `Strip`, `slim_gain`: the radius-power comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance

open scoped ContDiff
open Filter Topology

open Wedge Set

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {D : Drum}

/-! ## Radial comparisons -/

section
variable {p : X 4}

theorem at_axis (hp : p ∉ D.punct) : p = D.axis (p 0) :=
  X.ext_tail rfl ((not_ne_iff.mp hp).trans (X.tail_cons ..).symm)

theorem rel_ne (hp : p ∈ D.punct) : D.rel p ≠ 0 :=
  sub_ne_zero.mpr hp

theorem rad_nonneg (D : Drum) (p) : 0 ≤ rad D p := len_nonneg _

theorem rad_axis (D : Drum) (t) : rad D (D.axis t) = 0 := by simp [rad]

theorem rel_reg (D : Drum) : ContDiff ℝ ∞ D.rel :=
  X.contDiff_tail.sub contDiff_const

theorem rad_cont (D : Drum) : Continuous (rad D) :=
  continuous_len.comp (rel_reg D).continuous

theorem rad_reg (hp : p ∈ D.punct) : CAt ⊤ (rad D) p :=
  (contDiffAt_len (rel_ne hp)).comp _ (rel_reg D).contDiffAt

end

lemma wedge_norm {p : X 4} (hp : p ∈ D.wedge) : ‖p‖ ≤ max |p 0| 1 := by
  rw [← X.cons_tail p, X.norm_cons]
  exact max_le_max_left _ ((norm_le_len _).trans hp.1.1)

variable {x : ℋ (X 4)}

theorem delta_axis (D : Drum) (x : ℋ (X 4)) :
    ordinary.Dom (x - D.axis (x 0)) (rad D x) := by
  refine .of_le (Ev.all ?_)
  intro
  have e : x - D.axis (x 0) = X.cons 0 (D.rel x) :=
    X.ext_tail (sub_self _) ((X.tail_sub ..).trans (X.tail_cons ..).symm)
  rw [e, X.norm_cons, norm_zero, max_eq_right (norm_nonneg _), abs_of_nonneg (rad_nonneg ..)]
  exact norm_le_len _

theorem rad_le_delta (D : Drum) (x : ℋ (X 4)) (t : ℋ ℝ) :
    ordinary.Dom (rad D x) ‖x - D.axis t‖ := by
  let L := √(Fintype.card (Fin 4))
  have h : ordinary.Dom L 1 := cv_const.dom
  refine h.apply (Ev.all ?_)
  intro
  rw [Real.norm_eq_abs, abs_of_nonneg (rad_nonneg ..), abs_of_nonneg (norm_nonneg _)]
  exact (X.len_tail_le (x - D.axis t)).trans (len_le _)

/-! ## Radial Taylor gain -/

variable {a : ℋ ℝ}

/-- Rapid decay with all derivatives (and optional prefactor), in a given radius. -/
def Rapid (r : ℋ ℝ) (f : ℋ (X 4 → V)) (x : ℋ (X 4)) (a : ℋ ℝ := 1) : Prop :=
  ∀ n : ℕ, ordinary.Sym ⊤ f x (fun _ => 1) (a * r ^ n)

/-- Taylor estimate to any number of powers, while retaining
the original prefactor. -/
theorem rapid_taylor {f : ℋ (X 4 → V)}
    (hz : ∀ w, Ev (pds w f (D.axis (x 0)) = 0))
    (hb : ∀ y : ℋ (X 4), Ev (y ∈ segment ℝ (D.axis (x 0)) x) →
      ordinary.Sym ⊤ f y (fun _ => 1) a) :
    Rapid (rad D x) f x a := by
  have hp : Ev (D.axis (x 0) ∈ segment ℝ (D.axis (x 0)) x) := .all (left_mem_segment ..)
  have h : ordinary.Savings ⊤ f (D.axis (x 0)) a (rad D x) :=
    .zero (hb _ hp).uc (fun w _ => hz w)
  exact fun n => h.move (delta_axis D x) hb n ⊤ le_top

/-! ## Removing the axis -/

section
variable {f : X 4 → V} {k : ℕ∞}

/-- Criterion for smooth extension by zero at the axis.
It suffices that all derivatives in the desired range decay faster
than linearly; here we use quadratic decay. -/
structure Falls (D : Drum) (k : ℕ∞) (f : X 4 → V) : Prop where
  tip (t) : f (D.axis t) = 0
  supp : tsupport f ⊆ D.wedge
  reg : COn ⊤ f (D.wedge ∩ D.punct)
  decay (t) (x : ℋ (X 4)) : Cv x (D.axis t) → Ev (x ∈ D.wedge ∩ D.punct) →
    ∀ w, w.length ≤ k → ordinary.Dom (pds w f x) (rad D x ^ 2)

lemma locate {w} (hv : ∀ t, pds w f (D.axis t) = 0) {p} (h : pds w f p ≠ 0) :
    p ∈ tsupport f ∩ D.punct :=
  ⟨tsupport_pds_subset w f (subset_tsupport _ h),
   of_not_not fun e => h (by rw [at_axis e, hv])⟩

namespace Falls

variable (hf : Falls D k f)
include hf

theorem deriv_aux {w} (hw : (w : List (Fin 4)).length ≤ k)
    (hv : ∀ t, pds w f (D.axis t) = 0) (t) :
    HasFDerivAt (pds w f) (0 : X 4 →L[ℝ] V) (D.axis t) := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  simp only [hv, zero_apply, sub_zero]
  refine eventually_of_follows fun x hx => ?_
  by_cases hz : Ev (pds w f x = 0)
  · evt [hz]; rw [hz, norm_zero]; exact mul_nonneg hc.le (norm_nonneg _)
  have hp : Ev (x ∈ D.wedge ∩ D.punct) :=
    (Ev.not_iff.mpr hz).mono fun h =>
      ⟨hf.supp (locate hv h).1, (locate hv h).2⟩
  have hne : Ev (0 < rad D x) := hp.mono fun h => (rad_pos_iff _ _).mpr h.2
  have he : Cv (rad D x) 0 := (rad_axis D t) ▸ Cv.post hx (rad_cont D).continuousAt
  dominance only [hc, hne, cv_zero_iff.mp he, hf.decay t x hx hp w hw, rad_le_delta D x t]

theorem zero {w : List (Fin 4)} (hw : w.length ≤ k) : ∀ t, pds w f (D.axis t) = 0 := by
  induction w with
  | nil => exact hf.tip
  | cons i w ih =>
    have hw : w.length ≤ k :=
      le_trans (by simp) hw
    exact fun t => pd_of i (hf.deriv_aux hw (ih hw) t)

theorem smooth : COn k f univ := by
  have hc : COn ⊤ f D.punct := fun _ hx =>
    contDiffAt_of_tsupport fun h => hf.reg _ ⟨hf.supp h, hx⟩
  have hd {w} {x} (hw : (w : List (Fin 4)).length ≤ k) : DifferentiableAt ℝ (pds w f) x := by
    by_cases hp : x ∈ D.punct
    · exact ((hc x hp).pds (l := 1) w le_top).differentiableAt one_ne_zero
    rw [at_axis hp]
    exact (hf.deriv_aux hw (hf.zero hw) _).differentiableAt
  exact (of_line_jet isOpen_univ (fun w => pds w f)
    (fun _ hw _ _ => (hd hw).continuousAt.continuousWithinAt)
    (fun _ _ hw _ _ => (hd (le_self_add.trans hw)).hasFDerivAt.hasLineDerivAt _)).1

end Falls

theorem Falls.flat (hf : Falls D ⊤ f) (hk : HasCompactSupport f) : Flat D f :=
  ⟨hf.smooth, fun _ => hf.zero le_top, hk, hf.supp⟩

end

/-! ## Strip, radius powers -/

/-- A power slack from angular exponents. -/
def slim (D : Drum) := min (αs D.b 0) (αs D.b 1)

theorem slim_pos (hd : D.Sound) : 0 < slim D :=
  lt_min (hd.weights _).1 (hd.weights _).1

theorem slim_le (hd : D.Sound) : slim D ≤ 1 :=
  (min_le_left ..).trans ((hd.weights 0).2.le.trans (by norm_num))

/-- Large absolute power of radius pays a prescribed power of a
finer scale `r`. -/
theorem slim_gain (hd : D.Sound) (b : ℝ) :
    ∃ n : ℕ, ∀ {x : ℋ (X 4)} {r : ℋ ℝ}, Ev (0 < r) → ordinary.Dom r 1 →
      ordinary.Dom (rad D x) (r ^ slim D) →
      ordinary.Dom (rad D x ^ n) (r ^ b) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (b / slim D)
  have h := ((div_lt_iff₀' (slim_pos hd)).mp hn).le
  refine ⟨n, fun {x r} hp hb hx => (hx.pow n).trans ?_⟩
  dominance only [hp, hb, h]

abbrev Strip (D : Drum) (x : ℋ (X 4)) := Ev (x ∈ D.strip ∩ D.punct)

namespace Strip

variable (hx : Strip D x) (hd : D.Sound)
include hx

theorem rad_pos : Ev (0 < rad D x) :=
  hx.mono fun h => (rad_pos_iff _ _).mpr h.2

include hd

theorem rho : Ev (D.ρ x ∈ Ioc 0 1) :=
  hx.mono fun h => Ioo_subset_Ioc_self (hd.strip_ρ h.1 h.2)

theorem rho_pos : Ev (0 < D.ρ x) := (hx.rho hd).mono And.left

theorem rho_bdd : ordinary.Dom (D.ρ x) 1 := .of_le (by
  evt [hx.rho hd] with hr
  simpa [abs_of_pos hr.1] using hr.2)

theorem angle : Ev (len (D.θ x) ∈ Icc (D.ρ x) (D.ρ x ^ slim D)) := by
  evt [hx.rho hd] with hr
  obtain ⟨l, u⟩ := Weights.rho_compare hd.weights (D.θ x)
  have h i := Real.self_le_rpow_of_le_one hr.1.le hr.2
    ((hd.weights i).2.le.trans (by norm_num))
  exact ⟨le_trans (le_min (h 0) (h 1)) l, u.trans (max_le
    (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (min_le_left ..))
    (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (min_le_right ..)))⟩

theorem rho_le_rad : Ev (D.ρ x ≤ rad D x) :=
  (hx.angle hd).mono fun h => h.1.trans (X.len_tail_le _)

theorem v : ordinary.Dom (D.v x) (D.ρ x) := by
  refine (cv_const (a := D.upper - D.lower + 2)).dom.apply ?_
  evt [hx, hx.rho hd] with hm hr
  rw [Real.norm_eq_abs, abs_of_pos hr.1]
  exact (hd.band_subset_cove hr.2 (show x ∈ D.band _ from ⟨le_rfl, hm.1.2⟩)).2

theorem rad_dom : ordinary.Dom (rad D x) (D.ρ x ^ slim D) := by
  have hsq : Ev (rad D x ^ 2 = D.v x ^ 2 + len (D.θ x) ^ 2) :=
    Ev.all (X.len_sq_tail _)
  dominance only [hsq, hx.rho_pos hd, hx.rho_bdd hd, hx.v hd,
    (hx.angle hd).mono And.right, Ev.all (len_nonneg (D.θ x)), slim_le hd]

theorem cost_lower (i) : ordinary.Dom (1 : ℋ ℝ) (D.cost x i) := .of_le (by
  evt [hx.rho hd] with hr
  rw [norm_one]
  exact (hd.cost_mem hr i).1.trans (le_abs_self _))

theorem cost_upper (i) : ordinary.Dom (D.cost x i) (D.ρ x)⁻¹ := .of_le (by
  evt [hx.rho hd] with hr
  obtain ⟨hl, hu⟩ := hd.cost_mem hr i
  rw [Real.norm_of_nonneg (zero_le_one.trans hl)]
  exact hu.trans (le_abs_self _))

end Strip

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH
