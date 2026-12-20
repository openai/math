module
public import OAI.NumberTheory.HeckeWeil.G.Latitude

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Optics

open AR Web

variable {F : Frame} {W : Web F} [Lat W] {A B C : F}

/-- Scalar probe via interaction with a motion. -/
def probe (y z : W A) (x : W B) : ℝ := coupling y z 0 x / 2

omit [Lat W] in
lemma probe_zero (y z : W A) : probe y z (0 : W B) = 0 := by
  simp [probe, coupling]

lemma probe_mono {y z : W A} (h : y ≤ z) : Monotone (probe y z (B := B)) := by
  intro x u hx
  have g := cross_nonneg (ten_mono h (le_refl (0 : W B))) (ten_mono (le_refl z) hx)
  rw [cross, dist_ten_l, dist_ten_l] at g
  unfold probe coupling
  linarith

lemma probe_swap (y z : W A) (x : W B) : probe z y x = -probe y z x := by
  unfold probe coupling
  rw [dist_comm (z ⊗ᵍ _), dist_comm z]
  linarith [(short y z).box 0 x]

omit [Lat W] in
lemma probe_act (y z : W A) (g : B ⟶ᵍ C) (x : W B) :
    probe y z (g ▷ᵍ x) = probe y z x := by
  symm
  unfold probe coupling
  rw [← W.dist_act g 0 x, ← W.dist_act (F.id A ⊠ᵍ g) (y ⊗ᵍ _)]
  simp only [act_par, act_id, act_zero]

lemma probe_ten (y z : W A) (x : W B) (u : W C) :
    probe y z (x ⊗ᵍ u) = probe y z x + probe y z u := by
  unfold probe
  rw [← ten_zero, coupling_comm, (short ..).couple_ten (short ..),
      coupling_comm _ x, coupling_comm _ u, add_div]

lemma probe_shift (y z : W A) (x : W B) (t : ℝ) :
    probe y z (shift x t) = probe y z x + (len z - len y) * t := by
  unfold probe coupling
  rw [ten_shift, dist_comm _ (shift ..), dist_comm _ (shift ..),
      dist_sq_shift, dist_sq_shift, len_ten, len_ten, Lat.rate_one, Lat.rate_one,
      dist_comm x, dist_comm (z ⊗ᵍ x)]
  ring

lemma probe_end (y z : W A) (x : W B) (t : ℝ) :
    probe y (shift z t) x = probe y z x + t * len x := by
  unfold probe coupling
  rw [Lat.shift_ten, dist_comm _ (shift ..), dist_comm _ (shift ..),
      dist_sq_shift, dist_sq_shift, len_ten, len_ten, Lat.rate_one, Lat.rate_one,
      len_zero, dist_comm z, dist_comm (z ⊗ᵍ x)]
  ring

private lemma amp {a b : ℝ} (h : ∀ n : ℕ, n * a ≤ b) : a ≤ 0 := by
  by_contra! p
  obtain ⟨n, e⟩ := exists_nat_gt (b / a)
  exact ((div_lt_iff₀ p).mp e).not_ge (h n)

lemma probe_submod (y z : W A) (x u : W B) :
    probe y z (x ⊓ u) + probe y z (x ⊔ u) ≤ probe y z x + probe y z u := by
  rw [← sub_nonpos]
  apply amp (b := (dist 0 x ^ 2 + dist 0 u ^ 2 -
      dist 0 (x ⊓ u) ^ 2 - dist 0 (x ⊔ u) ^ 2) / 2)
  intro n
  have h := WBT.dist_sq_sort (powPt y n ⊗ᵍ 0) (powPt y n ⊗ᵍ 0)
    (powPt z n ⊗ᵍ x) (powPt z n ⊗ᵍ u)
  rw [inf_idem, sup_idem, ← ten_inf, ← ten_sup] at h
  simp only [dist_sq_ten, (short y z).couple_pow] at h
  unfold probe
  linear_combination h / 2

lemma probe_modular (y z : W A) (x u : W B) :
    probe y z (x ⊓ u) + probe y z (x ⊔ u) = probe y z x + probe y z u := by
  refine le_antisymm (probe_submod ..) ?_
  have h := probe_submod z y x u
  simp only [probe_swap y z] at h
  linarith

end OAI.NumberTheory.HeckeWeil.G.Optics
