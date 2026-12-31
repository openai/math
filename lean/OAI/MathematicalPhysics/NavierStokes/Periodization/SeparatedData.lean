module

public import OAI.MathematicalPhysics.NavierStokes.Periodization.Definition
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.Cover
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.VectorCalculus.DifferentialOperators

/-!
# The compact launch and its periodic copies

Inside a cell every spatial jet, including at seams, is a jet of the
original field at some translate. In the central observation ball no
translation is needed.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Periodization

open Set
open scoped FastVector

open scoped Topology ContDiff
open StableCascade.PhysicalRecovery
open OAI.Analysis.Calculus.JetBounds Filter Metric

theorem separated_cubicLattice {L : ℝ} (hL : 0 < L) : Separated (cubicLattice L) L := by
  intro g ne
  have exists_coord : ∃ i, (g : R3) i ≠ 0 := by
    by_contra! h
    apply ne
    apply Subtype.ext
    ext i
    exact h i
  obtain ⟨i, hi⟩ := exists_coord
  obtain ⟨n, hn⟩ := g.property i
  have nn : n ≠ 0 := by rintro rfl; exact hi (by simpa using hn)
  have one : 1 ≤ |(n : ℝ)| := by exact_mod_cast (Int.one_le_abs nn)
  apply le_trans _ (PiLp.norm_apply_le (g : R3) i)
  rw [hn, Real.norm_eq_abs, abs_mul, abs_of_pos hL]
  exact le_mul_of_one_le_left hL.le one

theorem single_mem_cubicLattice (i : Fin 3) (L : ℝ) :
    EuclideanSpace.single i L ∈ cubicLattice L := by
  intro j
  by_cases e : i = j
  · exact ⟨1, by simp [e]⟩
  · exact ⟨0, by simp [Ne.symm e]⟩

theorem periodize_bot (a : R3 → R3) : periodize ⊥ a = a := by
  funext x
  rw [periodize, tsum_eq_single 0 (fun g ne => (ne (Subsingleton.elim ..)).elim)]
  simp

theorem periodize_sub (Γ : AddSubgroup R3) (a : R3 → R3) (g : Γ) (x) :
    periodize Γ a (x - g) = periodize Γ a x := by
  unfold periodize
  rw [← (Equiv.addLeft g).tsum_eq (fun k : Γ => a (x - k))]
  exact tsum_congr fun k => congrArg a (by
    change x - g - k = x - ((g : R3) + k); rw [sub_sub])

theorem periodic_periodize (Γ : AddSubgroup R3) (a : R3 → R3) (g : Γ) :
    Function.Periodic (periodize Γ a) (g : R3) := by
  intro x
  simpa only [AddSubgroup.coe_neg, sub_neg_eq_add] using periodize_sub Γ a (-g) x

theorem periodize_smul (Γ : AddSubgroup R3) (a : R3 → R3) (r : ℝ) :
    periodize Γ (r • a) = r • periodize Γ a :=
  funext fun _ => tsum_const_smul'' r

variable {a : R3 → R3} {R : ℝ} {Γ : AddSubgroup R3}

theorem support_radius (h : HasCompactSupport a) (A : ℝ) :
    ∃ R > 0, A ≤ R ∧ ∀ x, R < ‖x‖ → a x = 0 := by
  obtain ⟨B, hB⟩ := h.isBounded.subset_closedBall 0
  let R := max A (max 1 B)
  have pos : 0 < R :=
    zero_lt_one.trans_le ((le_max_left ..).trans (le_max_right ..))
  refine ⟨R, pos, le_max_left .., fun x lt => by_contra fun ne => ?_⟩
  have hx := hB (subset_tsupport a ne)
  rw [mem_closedBall, dist_zero_right] at hx
  exact lt.not_ge (hx.trans ((le_max_right ..).trans (le_max_right ..)))

/-- Local identity wherever all other copies are far away. -/
theorem germ_of_clear (hR : 0 < R) (off : ∀ y, R < ‖y‖ → a y = 0)
    {x : R3} {g : Γ} (far : ∀ k : Γ, k ≠ g → 2 * R ≤ ‖x - (k : R3)‖) :
    periodize Γ a =ᶠ[𝓝 x] fun y => a (y - g) := by
  filter_upwards [ball_mem_nhds x hR] with y hy
  rw [mem_ball, dist_comm] at hy
  apply tsum_eq_single g
  intro k ne
  apply off
  rw [← dist_eq_norm]
  have hk := far k ne
  rw [← dist_eq_norm] at hk
  linarith [dist_triangle x y (k : R3)]

/-- Near every point the sum agrees with one translate of the datum. -/
theorem periodize_germ (hR : 0 < R) (off : ∀ y, R < ‖y‖ → a y = 0)
    (sep : Separated Γ (4 * R)) (x : R3) :
    ∃ g : Γ, periodize Γ a =ᶠ[𝓝 x] fun y => a (y - g) := by
  obtain ⟨g, hg⟩ := Radius.Repeated.one_near ⟨0, R, R, hR, hR⟩ sep x
  refine ⟨g, germ_of_clear hR off fun k ne => ?_⟩
  simpa only [Radius.Repeated.offset, sub_zero] using hg k ne

theorem hasSum_periodize (hR : 0 < R) (off : ∀ y, R < ‖y‖ → a y = 0)
    (sep : Separated Γ (4 * R)) (x : R3) :
    HasSum (fun g : Γ => a (x - g)) (periodize Γ a x) := by
  apply Summable.hasSum
  obtain ⟨g, hg⟩ := Radius.Repeated.one_near ⟨0, R, R, hR, hR⟩ sep x
  refine (hasSum_single g ?_).summable
  intro k ne
  have hk : 2 * R ≤ ‖x - (k : R3)‖ := by
    simpa only [Radius.Repeated.offset, sub_zero] using hg k ne
  exact off _ (by linarith)

/-- The center of the period cell contains the unchanged initial data. -/
theorem center_germ (hR : 0 < R) (off : ∀ y, R < ‖y‖ → a y = 0)
    {D} (sep : Separated Γ D) {x : R3} (hx : ‖x‖ + 2 * R ≤ D) :
    periodize Γ a =ᶠ[𝓝 x] a := by
  have far (k : Γ) (ne : k ≠ 0) : 2 * R ≤ ‖x - (k : R3)‖ := by
    have h := norm_le_norm_sub_add (k : R3) x
    rw [norm_sub_rev] at h
    linarith [sep k ne]
  simpa only [AddSubgroup.coe_zero, sub_zero] using germ_of_clear hR off far

section Germ

variable {u : R3 → R3}
  (loc : ∀ x, ∃ g : Γ, u =ᶠ[𝓝 x] fun y => a (y - g))
include loc

theorem lift_smooth (h : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ u := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨g, eq⟩ := loc x
  exact (h.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq eq

theorem lift_sol (h : ∀ x, coordDivergence a x = 0) (x) : coordDivergence u x = 0 := by
  obtain ⟨g, eq⟩ := loc x
  simp only [sub_eq_add_neg] at eq
  rw [coordDivergence_op.congr eq, coordDivergence_op.comp_add_right, h]

theorem lift_jet {k r C} (h : JetBoundOn k 1 r a univ C) : JetBoundOn k 1 r u univ C := by
  intro x _
  obtain ⟨g, eq⟩ := loc x
  simp only [sub_eq_neg_add] at eq
  exact (h.everywhere _).shift.congr eq

end Germ

/-- Convert the whole-space initial estimates to periodic ones, using
the radius bound at the translate for which the jets agree. -/
theorem lift_start {p : Param} (L : Cover p) {u : R3 → R3}
    (loc : ∀ x, ∃ g : L.periods, u =ᶠ[𝓝 x] fun y => a (y - g)) (h : p.Start a) :
    L.Start u := by
  have lift (x) {k} {C : ℝ} (hC : 0 ≤ C)
      (jet : ∀ y, JetBoundAt k 1 (p.core y) a y (C / p.core y)) :
      JetBoundAt k 1 (L.core x) u x (C / L.core x) := by
    obtain ⟨g, eq⟩ := loc x
    have le : L.core x ≤ p.core (x - g) := p.core.repeated_le L.half_gap _ _
    simp only [sub_eq_neg_add] at eq le
    exact ((((jet _).shrink le).shift.congr eq).weaken
      (div_le_div_of_nonneg_left hC (L.core.pos x) le))
  exact ⟨fun x => lift x p.P_pos.le h.jet, fun x => lift x (half_pos p.Q_pos).le h.sharp⟩

end OAI.MathematicalPhysics.NavierStokes.Periodization
