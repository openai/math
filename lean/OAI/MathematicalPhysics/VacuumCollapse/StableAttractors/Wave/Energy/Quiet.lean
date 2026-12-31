module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher

/-!
# Local wave inequality and regularity tools

Uniformize bounds on compact sets. Construct quiet pairs from displacement
inequalities (`Quiet.of_wave`) or linear equations (`Quiet.of_linear`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy

set_option autoImplicit false

open Set Filter
open scoped Topology

variable {s t : Set (X 4)} {p : X 4 → WP}

theorem Regular.mono (h : Regular p s) (ht : t ⊆ s) : Regular p t :=
  ⟨fun x hx => h.smooth x (ht hx), fun x hx => h.good x (ht hx)⟩

theorem Regular.cost (h : Regular p s) (hs : IsCompact s) :
    ∃ M ≥ 1, Cost p s M := by
  have hc : ContinuousOn p s := fun x hx => (h.smooth x hx).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun x i => pd i p x) s := by
    refine continuousOn_pi.mpr fun i x hx => ?_
    exact ((h.smooth x hx).pd (l := 0) i (by decide)).continuousAt.continuousWithinAt
  obtain ⟨M, hm, hq⟩ := exists_quad_bound (hs.image_of_continuousOn hc)
    (by rintro _ ⟨x, hx, rfl⟩; exact h.good x hx)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hc
  obtain ⟨D, hD⟩ := hs.exists_bound_of_continuousOn hd
  exact ⟨max M (max C D), le_max_of_le_left hm,
    fun x hx => le_max_of_le_right (le_max_of_le_left (hC x hx)),
    fun x hx i => le_max_of_le_right (le_max_of_le_right
      ((norm_le_pi_norm (fun i => pd i p x) i).trans (hD x hx))),
    fun x hx ξ => (hq _ ⟨x, hx, rfl⟩ ξ).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) ((h.good x hx).quad_nonneg ξ))⟩

theorem Cost.mono {M} (h : Cost p s M) (ht : t ⊆ s) : Cost p t M :=
  ⟨fun x hx => h.coeff x (ht hx), fun x hx => h.deriv x (ht hx), fun x hx => h.quad x (ht hx)⟩

theorem Cost.raise {M N} (h : Cost p s M) (hp : Regular p s) (hMN : M ≤ N) : Cost p s N :=
  ⟨fun x hx => (h.coeff x hx).trans hMN, fun x hx i => (h.deriv x hx i).trans hMN,
    fun x hx ξ => (h.quad x hx ξ).trans
      (mul_le_mul_of_nonneg_right hMN ((hp.good x hx).quad_nonneg ξ))⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : X 4 → E}

theorem Quiet.mono (h : Quiet p u v s) (ht : t ⊆ s) :
    Quiet p u v t := by
  refine ⟨h.toRegular.mono ht, fun x hx => h.disp x (ht hx), fun x hx => h.vel x (ht hx),
    fun x hx => ?_⟩
  obtain ⟨C, hC⟩ := h.hom x (ht hx)
  exact ⟨C, hC.filter_mono (nhdsWithin_mono x ht)⟩

theorem Quiet.uniform (h : Quiet p u v s) (hs : IsCompact s) :
    ∃ C ≥ 1, ∀ x ∈ s, ‖error p u v x‖ ≤ C * ‖jet u v x‖ := by
  refine hs.induction_on ⟨1, le_rfl, by simp⟩ ?_ ?_ ?_
  · rintro s t h ⟨C, hC, h'⟩
    exact ⟨C, hC, fun x hx => h' x (h hx)⟩
  · rintro s t ⟨C, hC, h'⟩ ⟨D, _, h''⟩
    refine ⟨max C D, le_max_of_le_left hC, ?_⟩
    rintro x (hx | hx)
    · exact (h' x hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    · exact (h'' x hx).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  · intro x hx
    obtain ⟨C, h'⟩ := h.hom x hx
    exact ⟨_, h', max 1 C, le_max_left .., fun y hy => le_trans hy
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))⟩

theorem norm_error_time (x : X 4) :
    ‖error p u (pd 0 u) x‖ = ‖pds [0, 0] u x - (p x).acc u x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
    cases k with
    | none => simp [error, jet]
    | some α =>
      cases α using Fin.cases with
      | zero => exact le_rfl
      | succ i => simp [error, jet, pd]
  · exact norm_le_pi_norm (error p u (pd 0 u) x) (some 0)

theorem Quiet.of_wave (hp : Regular p s) (hu : COn 2 u s)
    (h : ∀ x ∈ s, ∃ C : ℝ, ∀ᶠ y in 𝓝[s] x,
      ‖pds [0, 0] u y - (p y).acc u y‖ ≤ C * ‖jet u (pd 0 u) y‖) :
    Quiet p u (pd 0 u) s := by
  refine ⟨hp, hu, fun x hx => (hu x hx).pd 0 (by decide), fun x hx => ?_⟩
  obtain ⟨C, hC⟩ := h x hx
  exact ⟨C, hC.mono fun y hy => by rw [norm_error_time]; exact hy⟩

variable {ι : Type} [Fintype ι] {A : LinearEq ι} {U : X 4 → ι → E}

theorem lower_bound {a : Coeff ι} {M : ℝ} (hm : ‖a.low‖ ≤ M)
    (y : Option (Fin 4) → ι → E) :
    ‖a.lower y‖ ≤ 5 * Fintype.card ι * M * ‖y‖ := by
  have h0 := (norm_nonneg _).trans hm
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hs (k) (j : ι) : ‖a.low k i j • y k j‖ ≤ M * ‖y‖ := by
    rw [norm_smul]
    exact mul_le_mul
      ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans ((norm_le_pi_norm _ k).trans hm)))
      ((norm_le_pi_norm _ j).trans (norm_le_pi_norm y k)) (norm_nonneg _) h0
  unfold Coeff.lower
  refine (norm_sum_le_of_le _ fun k _ =>
    norm_sum_le_of_le _ fun j _ => hs k j).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show Fintype.card (Option (Fin 4)) = 5 from by decide, Nat.cast_ofNat, mul_assoc, le_refl]

/-- Energy error bound from a linear equation. -/
theorem error_le_linear {M : ℝ} {x : X 4} (hb : ‖(A x).low‖ ≤ M)
    {z : ℝ} (h : ‖pds [0, 0] U x - (A x).acc U x‖ ≤ z) :
    ‖error A.prin U (pd 0 U) x‖ ≤
      (5 * Fintype.card ι * M) * ‖jet U (pd 0 U) x‖ + z := by
  let y := jet U (pd 0 U) x
  have e : (A x).acc U x = (A.prin x).acc U x + (A x).lower y := rfl
  rw [norm_error_time]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((A x).acc U x) _).trans ?_
  have hb' : (A x).acc U x - (A.prin x).acc U x = (A x).lower y := by rw [e, add_sub_cancel_left]
  rw [hb', add_comm]
  exact add_le_add (lower_bound hb _) h

theorem Quiet.of_linear (hp : Regular A.prin s)
    (hlow : ContinuousOn (fun x => (A x).low) s)
    (hu : COn 2 U s)
    (h : ∀ x ∈ s, pds [0, 0] U x = (A x).acc U x) :
    Quiet A.prin U (pd 0 U) s := by
  refine ⟨hp, hu, fun x hx => (hu x hx).pd 0 (by decide), fun x hx => ?_⟩
  obtain ⟨M, hM⟩ := exists_gt ‖(A x).low‖
  refine ⟨5 * Fintype.card ι * M, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (hlow x hx).norm.eventually (ge_mem_nhds hM)]
    with y hy hb
  have e : ‖pds [0, 0] U y - (A y).acc U y‖ ≤ 0 := by simp [h y hy]
  simpa only [add_zero] using error_le_linear hb e

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy
