module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# Periodic ray calculus

API for the periodic pin (`Pin.Root`), useful e.g. in the proof of the Xd2
trichotomy and in the construction of access paths.

Only two-way trapping is used, including for compactness.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin

set_option autoImplicit false
noncomputable section

open Bichar Set Filter Topology Ultra

class RootsAPI : Prop where
  of_shot {g : Met} {P : ℝ} {K : Set (V 3)} {e : Phase} (hP : 0 < P)
    (hper : shift P g = g)
    (h : Through g (cage K) 0 e P)
    (hfixed : pRay g 0 e P = e) :
    Root g P K e
  periodic {g : Met} {P : ℝ} {K : Set (V 3)} {e : Phase} (h : Root g P K e)
    (hper : shift P g = g) :
    Function.Periodic (pRay g 0 e) P
  mult_repeated {g : Met} {P : ℝ} {K : Set (V 3)} {e : Phase} (h : Root g P K e)
    (hper : shift P g = g) (n : ℕ) :
    mult g 0 e (n * P) = mult g 0 e P ^ n
  shifted {g : Met} {K : Set (V 3)} {e : Phase} (h : Trapped g K e) (t : ℝ) :
    Trapped (shift t g) K (pRay g 0 e t)

  up_shifted {g : Met} {P : ℝ} {K : Set (V 3)} {e : Phase} (h : Up g P K e)
    (hper : shift P g = g) (t : ℝ) :
    Up (shift t g) P K (pRay g 0 e t)
  tangency_repeated {g : Met} {P : ℝ} {K : Set (V 3)} {e : Phase}
    (h : Tangency g P K e) (hper : shift P g = g) {n : ℕ} (hn : 0 < n) :
    Tangency g (n * P) K e
  /-- Compactness of trapping. -/
  trapped_limit {g : Hy Met} {g₀ : Met} {K : Set (V 3)} {e : Hy Phase}
    (hK : IsCompact K) {U : Set (V 4)} (hU : cage K ⊆ U) (hg : Lite uf @g g₀ U)
    (h : Ev (Trapped g K e)) :
    ∃ e₀, Trapped g₀ K e₀ ∧ Near (𝓝 e₀) e

namespace Root
export RootsAPI (of_shot periodic mult_repeated)
end Root

namespace Trapped
export RootsAPI (shifted)
end Trapped

section
variable [RootsAPI] {g : Met} {P : ℝ} {K : Set (V 3)} {e : Phase}

lemma Root.repeated (h : Root g P K e) (hper : shift P g = g) (n : ℕ) :
    Root g (n * P) K e where
  toTrapped := h.toTrapped
  fixed := by
    calc
      _ = pRay g 0 e 0 := by simpa using (h.periodic hper).nat_mul n 0
      _ = pRay g 0 e P := by simpa using (h.periodic hper 0).symm
      _ = _ := h.fixed

lemma Up.shifted (h : Up g P K e) (hper : shift P g = g) (t : ℝ) :
    Up (shift t g) P K (pRay g 0 e t) :=
  RootsAPI.up_shifted h hper t

lemma Up.repeated (h : Up g P K e) (hper : shift P g = g) (n : ℕ) :
    Up g (n * P) K e where
  toRoot := h.toRoot.repeated hper n
  le := by
    rw [h.mult_repeated hper n]
    exact pow_le_one₀ (div_nonneg (rad_nonneg _) (rad_nonneg _)) h.le

lemma Split.repeated (h : Split g P K e) (hper : shift P g = g) {n : ℕ} (hn : 0 < n)
    (hc : Crossing g (n * P) K) : Split g (n * P) K e := by
  rcases hc.cases_up (h.toUp.repeated hper n) with hs|ht
  · exact hs
  · have : mult g 0 e (n * P) < 1 := by
      rw [h.mult_repeated hper n]
      exact pow_lt_one₀ (div_nonneg (rad_nonneg _) (rad_nonneg _)) h.lt hn.ne'
    exact (this.ne ht.neutral).elim

lemma Tangency.repeated (h : Tangency g P K e)
    (hper : shift P g = g) {n : ℕ} (hn : 0 < n) :
    Tangency g (n * P) K e :=
  RootsAPI.tangency_repeated h hper hn

lemma Crossing.fixed_of_stationary (hc : Crossing g P K) (h : Up g P K e)
    (hsta : ∀ t, shift t g = g) (t : ℝ) :
    pRay g 0 e t = e :=
  hc.unique_up (by simpa only [hsta t] using h.shifted (hsta P) t) h

end

export RootsAPI (trapped_limit)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin
