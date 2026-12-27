module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press.Touch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Sweep

/-!
# The geometric bounds

We estimate the score costs for the access arrows, using
the grid amplification and sweep theorem in G. Then assemble:
access to the masked plate at the indicated temperature profile
gives the bounds on scores.
[Delivery](../Middle/Delivery.lean) uses these bounds
with the adèlic comparison to establish `Inscription`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press

open Ad Macro Roll _root_.Filter Filter

variable {p : Press} {N : ℤ} {C : ℝ} {W : p.Board}

section

variable (F : p.e.Frame N C W) (h : p.s.Shift)
include F

lemma base_loss :
    (W 0 0).deficiency (p.burst h) (W 1 1) ≤ p.d (2*h.b) := by
  have a : p.d (1-2*h.b) ≤ ((W 1 1).dilate (p.burst h)).full.D (W 0 0).full := by
    apply F.amp h.d h.b h.less
    apply h.depth.congr'
    filter_upwards [p.eventually_r] with n hn
    rw [hn,add_comm]
  rw [Obj.D_len_sup,sup_comm] at a
  rw [deficiency,F.grid.len F.grid.one F.grid.one,show Span.core.width = 1/2 by norm_num]
  dlinarith [a]

lemma total_loss :
    (W (-N) (-N)).deficiency (p.burst h) (W N N) ≤ p.d ((postmark N C).N * h.b) := by
  refine (F.grid.corners (Eventually.of_forall (p.burst_nonneg h))).trans ?_
  have hN : (0:ℝ) ≤ N := by exact_mod_cast F.grid.zero.2
  rw [← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  refine (smul_le_smul_of_nonneg_left (base_loss F h) (by positivity)).trans ?_
  change _ ≤ p.d (8*N*h.b)
  dlinarith [mul_nonneg hN h.nonneg]

variable {i : ℤ} {a q : ℝ}

lemma lower_cost (hi : i ∈ Lane N) (le : a ≤ q) :
    let x := slide q (badge .lower N W h i)
    let y := slide a (W i i)
    x.full ≤ y.full ∧
    y.full.len - x.full.len ≤ p.d ((postmark N C).N * h.b + (q-a)) := by
  dsimp only [badge, corner, toe, merge, orient]
  obtain ⟨l,r⟩ := F.grid.mem hi hi
  constructor
  · refine (slide_mono _ ?_).trans (slide_anti le (W i i))
    rw [full_high]
    exact sup_le l (dilate_le _ (Eventually.of_forall (p.burst_nonneg h)))
  · rw [slide_len,slide_len,full_high]
    have t := (deficiency_mono le_rfl r).trans (total_loss F h)
    rw [deficiency] at t
    dlinarith [t]

lemma upper_cost (hi : i ∈ Lane N) (le : a ≤ q) :
    let y := slide (-q) (badge .upper N W h i)
    let x := slide (-a) (W i i)
    x.full ≤ y.full ∧
    y.full.len - x.full.len ≤ p.d ((postmark N C).N * h.b + (q-a)) := by
  dsimp only [badge, corner, toe, merge, orient]
  obtain ⟨l,r⟩ := F.grid.mem hi hi
  constructor
  · refine (slide_anti (neg_le_neg le) _).trans (slide_mono _ ?_)
    rw [full_low]
    exact le_inf r (le_dilate _ (Eventually.of_forall fun _ =>
      neg_nonpos.mpr (p.burst_nonneg h _)))
  · rw [slide_len,slide_len,full_low,inf_comm]
    have t := (deficiency_mono l le_rfl).trans (total_loss F h)
    rw [deficiency_dual] at t
    dlinarith [t]

lemma lit_badge (v : ℕ) (hv : v ≤ p.r) (le : (v:ℝ) ≤ q) :
    Lit (slide q (badge .lower N W h 0)) (p.ℓ + v)
      ((postmark N C).N * h.b + (q-v)) := by
  obtain ⟨l,c⟩ := lower_cost F h F.grid.zero le
  refine Lit.pay (marker_lit F (by unfold breadth; omega) ?_) l c
  push_cast
  linarith

lemma dimmed_badge (v : ℕ) (hv : v ≤ p.ℓ) (le : (v:ℝ) ≤ q) :
    Dimmed (slide (-q) (badge .upper N W h 0)) (p.ℓ - v)
      ((postmark N C).N * h.b + (q-v)) := by
  obtain ⟨l,c⟩ := upper_cost F h F.grid.zero le
  refine Dimmed.pay (marker_dimmed F (by unfold breadth; omega) ?_) l c
  rw [Nat.cast_sub hv]
  linarith

lemma bite_badge (hl : resolution N ≤ p.ℓ) (hr : resolution N ≤ p.r)
    (le : 0 ≤ q) :
    p.d (2 * (p.r + 1 - ((postmark N C).N * h.b + q))) ≤
      bite (slide q (badge .lower N W h 1)) ⊤ := by
  obtain ⟨l,c⟩ := lower_cost F h F.grid.one le
  rw [slide_zero] at l c
  dlinarith [bite_top_bound l,c, extra_bite F hl hr]

lemma lit_corner (v : ℕ) (hl : resolution N ≤ p.ℓ) (hr : resolution N + v ≤ p.r) :
    Lit (slide v (corner .lower N W)) (p.ℓ + (resolution N + v)) 0 := by
  have h := lit_lo F v (m := p.ℓ + (resolution N + v)) (by unfold breadth; omega)
    (by omega) (by omega)
  push_cast at h
  exact h

lemma dimmed_corner (v : ℕ) (hl : resolution N + v ≤ p.ℓ) (hr : resolution N ≤ p.r) :
    Dimmed (slide (-v) (corner .upper N W)) (p.ℓ - (resolution N + v)) 0 := by
  have h := dimmed_hi F (-v) (m := p.ℓ - (resolution N + v)) (by unfold breadth; omega)
    (by omega) (by omega)
  push_cast at h
  exact h

end

theorem printing : Printing := by
  intro p ι _ _ N C W w g H F t h
  refine ⟨score_law .., ?_⟩
  have m := F.maskable
  have hl := le_trans (Nat.le_add_left _ _) F.left
  have hr := le_trans (Nat.le_add_left _ _) F.right
  constructor
  · intro x q hq meter
    exact m.hot (F.measured (off_lower t x) meter) (lit_corner F.toFrame q hl hq)
  · intro x q hq meter
    exact m.cold (F.measured (off_upper t x) meter) (dimmed_corner F.toFrame q hq hr)
  · intro x v q hv le meter sees
    exact m.hot (F.access (off_lower t x) F.grid.zero meter sees) (lit_badge F.toFrame h v hv le)
  · intro x v q hv le meter sees
    exact m.cold (F.access (off_upper t x) F.grid.zero meter sees)
      (dimmed_badge F.toFrame h v hv le)
  · intro j q le meter sees
    exact m.extra (F.access (off_extra t j) F.grid.one meter sees)
      (bite_badge F.toFrame h hl hr le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press
