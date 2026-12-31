module

public import OAI.NumberTheory.Langlands.WireSys.Sample
public import OAI.NumberTheory.Langlands.WireSys.Triple
public import OAI.NumberTheory.Langlands.Meter.Split

/-!
# Diagnosis by distance
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open NumberTheory.Langlands

open scoped Ac

open WireSys

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

open Meter Sample

section
variable {x y z : S.pred X}

theorem dist_le_iff :
    dist z x ≤ rk z - rk x ↔ x ≤ z := by
  rw [← gap_nonpos (x := x), dist_eq_rdist]
  unfold rdist gap
  rw [inf_comm z]
  constructor <;> intro <;> linarith

theorem dist_max_iff :
    S.mass X ≤ dist x y ↔ IsCompl x y := by
  rw [dist_eq_rdist, rdist_eq]
  constructor
  · intro h
    have h₁ := rk_mono (le_top (a := x ⊔ y))
    have h₂ := rk_mono (bot_le (a := x ⊓ y))
    rw [S.rk_top] at h₁
    rw [S.rk_bot] at h₂
    exact ⟨disjoint_iff.mpr (eq_of_le_of_rk_ge bot_le (by rw [S.rk_bot]; linarith)).symm,
      codisjoint_iff.mpr (eq_of_le_of_rk_ge le_top (by rw [S.rk_top]; linarith))⟩
  · intro h
    rw [h.sup_eq_top, h.inf_eq_bot, S.rk_top, S.rk_bot, sub_zero]

theorem add_dist_bound (h : IsCompl x y) (z) : S.mass X ≤ dist z x + dist z y :=
  (dist_max_iff.mpr h).trans (by rw [dist_comm z x]; exact dist_triangle ..)

theorem add_dist_iff (h : IsCompl x y) :
    dist z x + dist z y ≤ S.mass X ↔ Binary x y z := by
  rw [dist_eq_rdist, dist_eq_rdist]
  unfold rdist gap Binary
  rw [inf_comm x z, inf_comm y z]
  have h₁ := rk_sup_add_rk_inf x y
  rw [h.sup_eq_top, h.inf_eq_bot, S.rk_top, S.rk_bot] at h₁
  have h₂ := rk_sup_add_rk_inf (z ⊓ x) (z ⊓ y)
  rw [(h.disjoint.mono inf_le_right inf_le_right).eq_bot, S.rk_bot] at h₂
  constructor
  · intro
    exact eq_of_le_of_rk_ge (sup_le inf_le_left inf_le_left) (by linarith)
  · intro h'
    rw [h'] at h₂
    linarith

end

/-- A pair of complementary samples on the same spectator. -/
structure Buoy (S : WireSys C) (X : C) where
  Y : C
  pos : 0 < S.mass Y
  p : S.pred (X ⊗ₒ Y)
  q : S.pred (X ⊗ₒ Y)
  compl : IsCompl p q

namespace Buoy

variable (a : Buoy S X)

abbrev yes : S.Sample X := ⟨a.Y, a.pos, a.p⟩
abbrev no : S.Sample X := ⟨a.Y, a.pos, a.q⟩

theorem avg_add : a.yes.avg + a.no.avg = S.mass X := by
  simp only [yes, no, avg]
  rw [← add_div, ← rk_sup_add_rk_inf, a.compl.sup_eq_top, a.compl.inf_eq_bot,
    S.rk_top, S.rk_bot, mass_tensor, add_zero, mul_div_cancel_right₀ _ a.pos.ne']

theorem left (Z) : IsCompl (S.ten.cyl12 Z a.p) (S.ten.cyl12 Z a.q) := by
  have := mul_le_mul_of_nonneg_right (dist_max_iff.mpr a.compl) (S.mass_nonneg Z)
  rw [← dist_max_iff, S.dist_cyl12, mass_tensor, mass_tensor, ← mul_assoc, ← mass_tensor]
  exact this

theorem right (Z) : IsCompl (S.ten.cyl13 Z a.p) (S.ten.cyl13 Z a.q) := by
  have := mul_le_mul_of_nonneg_right (dist_max_iff.mpr a.compl) (S.mass_nonneg Z)
  rw [← dist_max_iff, S.dist_cyl13, mass_tensor, mass_tensor, mul_comm (S.mass Z), ← mul_assoc, ← mass_tensor]
  exact this

variable (c : S.Sample X)

theorem add_D_bound : S.mass X ≤ c.D a.yes + c.D a.no := by
  rw [D, D, ← add_div, le_div_iff₀ (mul_pos c.pos a.yes.pos), ← mass_tensor, ← mass_tensor]
  exact add_dist_bound (a.right _) _

/-- Observer split by a buoy in replica comparison. -/
def Reads := c.D a.yes + c.D a.no ≤ S.mass X

theorem reads_right :
    a.Reads c ↔ Binary (S.ten.cyl13 c.Y a.p) (S.ten.cyl13 c.Y a.q) (S.ten.cyl12 a.Y c.p) := by
  rw [Reads, D, D, ← add_div, div_le_iff₀ (mul_pos c.pos a.yes.pos),
    ← mass_tensor, ← mass_tensor]
  exact add_dist_iff (a.right _)

theorem reads_left :
    a.Reads c ↔ Binary (S.ten.cyl12 c.Y a.p) (S.ten.cyl12 c.Y a.q) (S.ten.cyl13 a.Y c.p) := by
  rw [Reads, c.D_comm, c.D_comm, D, D, ← add_div, div_le_iff₀ (mul_pos a.yes.pos c.pos),
    ← mass_tensor, ← mass_tensor]
  rw [replicaDist, replicaDist, dist_comm (S.ten.cyl12 ..), dist_comm (S.ten.cyl12 ..)]
  exact add_dist_iff (a.left _)


/-- Compatible in replicas. -/
def Joint (b : Buoy S X) := a.Reads b.yes ∧ a.Reads b.no

theorem Joint.symm {a b : Buoy S X} (h : a.Joint b) : b.Joint a := by
  obtain ⟨h₁, h₂⟩ := h
  unfold Reads at h₁ h₂
  rw [b.yes.D_comm, b.yes.D_comm] at h₁
  rw [b.no.D_comm, b.no.D_comm] at h₂
  constructor <;> unfold Reads <;> linarith [b.add_D_bound a.yes, b.add_D_bound a.no]

end Buoy

section
variable (a c : S.Sample X)

theorem D_ge : c.avg - a.avg ≤ c.D a := by
  rw [D, replicaDist, le_div_iff₀ (mul_pos c.pos a.pos), avg, avg,
    sub_mul, ← mul_assoc, div_mul_cancel₀ _ c.pos.ne',
    mul_comm (S.mass c.Y) (S.mass a.Y), ← mul_assoc, div_mul_cancel₀ _ a.pos.ne',
    ← S.rk_cyl12, ← S.rk_cyl13, dist_eq_rdist]
  exact le_trans (le_abs_self _) (abs_rk_sub_le_rdist ..)

theorem D_le_right :
    c.D a ≤ c.avg - a.avg ↔ S.ten.cyl13 c.Y a.p ≤ S.ten.cyl12 a.Y c.p := by
  rw [← dist_le_iff, D, replicaDist, div_le_iff₀ (mul_pos c.pos a.pos), avg, avg,
    sub_mul, ← mul_assoc, div_mul_cancel₀ _ c.pos.ne',
    mul_comm (S.mass c.Y) (S.mass a.Y), ← mul_assoc, div_mul_cancel₀ _ a.pos.ne',
    S.rk_cyl12, S.rk_cyl13]

theorem D_le_left :
    c.D a ≤ c.avg - a.avg ↔ S.ten.cyl12 c.Y a.p ≤ S.ten.cyl13 a.Y c.p := by
  rw [← dist_le_iff, D_comm, D, replicaDist, div_le_iff₀ (mul_pos a.pos c.pos), avg, avg,
    sub_mul, mul_comm (S.mass a.Y) (S.mass c.Y), ← mul_assoc, div_mul_cancel₀ _ c.pos.ne',
    mul_comm (S.mass c.Y) (S.mass a.Y), ← mul_assoc, div_mul_cancel₀ _ a.pos.ne',
    S.rk_cyl12, S.rk_cyl13, dist_comm]

theorem avg_join_add_meet : (a.join c).avg + (a.meet c).avg = a.avg + c.avg := by
  unfold avg join meet
  dsimp only
  rw [← add_div, rk_sup_add_rk_inf, S.rk_cyl12, S.rk_cyl13, mass_tensor,
    add_div, mul_div_mul_right _ _ c.pos.ne', mul_comm (S.mass a.Y),
    mul_div_mul_right _ _ a.pos.ne']

end

end OAI.CategoryTheory.Langlands.Fishing
