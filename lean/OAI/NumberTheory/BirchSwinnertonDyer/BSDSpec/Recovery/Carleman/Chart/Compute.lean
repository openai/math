module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Exp

/-!
# FP approximability
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart

open Complex Filter Set
open scoped Real Topology

open BSDSpec.FP

variable {α : Type} [Code α] {H N : α → ℕ} {z : α → ℂ}

open scoped Classical

private def swap (p : ℂ) : ℂ := ⟨p.im, p.re⟩

private lemma sector_swap {p : ℂ} : swap p ∈ sector ↔ p ∈ sector := or_comm

private lemma root_swap (p : ℂ) : (root3 (swap p)).re = -(root3 p).im := by
  by_cases hp : p ∈ sector
  · obtain ⟨hr, hc⟩ := root3_spec hp
    obtain ⟨hs, hd⟩ := root3_spec (sector_swap.mpr hp)
    have h (x : ℝ) : x ≤ (root3 (swap p)).re ↔ x ≤ -(root3 p).im := by
      rw [← below_cube hs, ← below_turn hr, hd, hc]
      rfl
    exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
  · rw [root3_out (mt sector_swap.mp hp), root3_out hp]
    simp

private lemma root_size {p : ℂ} {B : ℕ} (h : ‖p‖ ≤ 2^B) :
    ‖root3 p‖ ≤ 2^B := by
  by_cases hp : p ∈ sector
  · apply (Odd.pow_le_pow (by decide : Odd 3)).mp
    rw [← norm_pow, (root3_spec hp).2]
    exact h.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
  · rw [root3_out hp, norm_zero]
    positivity

@[local fun_prop] private lemma below_F (hz : FC z) {x : α → ℝ} (hx : FR x) :
    F fun i => below (z i) (x i) := by
  simp only [below, normSq_apply]
  with_reducible_and_instances fun_prop

private lemma root_le_F (hz : FC z) {x : α → ℝ} (hx : FR x) :
    F fun i => x i ≤ (root3 (z i)).re := by
  refine F.congr (f := fun i => if (z i).re < 0 ∨ (z i).im < 0 then
    below (z i) (x i) else x i ≤ 0) ?_ ?_
  · with_reducible_and_instances fun_prop
  · intro i
    split
    next hp =>
      obtain ⟨hq,hc⟩ := root3_spec (show z i ∈ sector from hp)
      simpa only [hc] using propext (below_cube hq (x i))
    next hp =>
      rw [root3_out (show z i ∉ sector from hp), zero_re]

private lemma root_re_AR (hz : FC z) : AR fun i => (root3 (z i)).re := by
  obtain ⟨b,hb,h⟩ := hz.size
  refine AF.bisect (p := fun x => x.2.2 ≤ (root3 (z x.1)).re) hb
    (fun i => (abs_re_le_norm _).trans (root_size (h i))) ?_ ?_ ?_
  · apply root_le_F <;> with_reducible_and_instances fun_prop
  · exact fun _ n _ h => h.trans (le_add_of_nonneg_right (ulp_pos n).le)
  · exact fun _ n _ h => (not_le.mp h).le.trans (le_add_of_nonneg_right (ulp_pos n).le)

private lemma root_AC (hz : FC z) : AC fun i => root3 (z i) := by
  have hs : FC fun i => swap (z i) := hz.im.mk hz.re
  have hi : AR fun i => (root3 (z i)).im :=
    (root_re_AR hs).neg.congr fun _ => by rw [root_swap, neg_neg]
  exact (root_re_AR hz).mk hi

@[local fun_prop] private lemma frac_FC (hz : FC z) : FC fun i => frac (z i) := by
  unfold frac
  with_reducible_and_instances fun_prop

@[local fun_prop] private lemma w_AC (hz : FC z) : AC fun i => w (z i) :=
  root_AC (frac_FC hz)

@[local fun_prop] private lemma g_AC (hz : FC z) : AC fun i => g (z i) := by
  refine AF.congr (f := fun i =>
    if (frac (z i)).re < 0 ∨ (frac (z i)).im < 0 then
      2/3 * ((w (z i) + invClip 0 (1+w (z i))) * (z i+I) - I)
    else 2*I/3) ?_ ?_
  · with_reducible_and_instances fun_prop
  · intro i
    split
    next h =>
      rw [g_alt (frac_sector.mp h), invClip_eq, L]
      simpa [ulp] using add_big (w_quad (frac_sector.mp h))
    next h =>
      rw [g_out (mt frac_sector.mpr h)]

private lemma exact_rawV (hH : F H) (hN : F N) (hz : FC z) :
    AC fun i => rawV (H i) (N i) (z i) := by
  unfold rawV masked mask clear chart
  with_reducible_and_instances fun_prop

lemma rawV_AC (hH : F H) (hN : F N) (hz : AC z) :
    AC fun i => rawV (H i) (N i) (z i) := by
  obtain ⟨u,hu,e⟩ := hz.approx
  refine AF.limit (g := fun j => rawV (H j.1) (N j.1) (u (j.1, j.2 + H j.1 ^ 7))) ?_ ?_
  · apply exact_rawV <;> with_reducible_and_instances fun_prop
  · intro i m
    rw [← dist_eq_norm]
    refine (rawV_lip ..).trans (le_trans ?_ (pay_bits (H i ^ 7) m).le)
    rw [dist_eq_norm]
    exact mul_le_mul (by exact_mod_cast (Nat.lt_two_pow_self (n:=H i ^ 7)).le)
      (e _ _) (by positivity) (by positivity)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart
