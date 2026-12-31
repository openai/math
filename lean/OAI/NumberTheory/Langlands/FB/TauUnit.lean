module

public import OAI.NumberTheory.Langlands.Bundle
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.FB.FBIso
import OAI.NumberTheory.Langlands.BF.BFComplete
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Recognizing associates of the depth parameter -/

public section

namespace OAI.NumberTheory.Langlands.FB

open CategoryTheory.Langlands

open scoped Ac
open BF

variable {C : Ac} [Abel C] [Tau C] {A : FB C} {t : ℝ}

/-- An integral map vanishing at width t ≥ 0 is divisible by τ_t. -/
theorem div_tau {B : FB C} (f : Mor A B) (ht : 0 ≤ t)
    (h : (win t).map f = 0) : ∃ g, f = g ≫ₐ tau t B := by
  obtain ⟨g,e⟩ := (bound_win f t).mpr h
  refine ⟨g, bd_faithful ?_⟩
  rw [AF.map_seq, bd_tau, e, Mor.seq_assoc, ←tauIso_hom ht, ←IsoA.trans_hom,
    ←tauIso_add]
  simp

/-- Exact same tail sequence on every large window implies associate. -/
theorem tau_unit [Measured C] (f : Mor A A) (ht : 0 ≤ t)
    (h : ∀ {e : ℝ} (he : t ≤ e), ExactA ((win e).map f) (down A he)) :
    ∃ i : IsoA A A, f = i.hom ≫ₐ tau t A := by
  obtain ⟨g,rfl⟩ := div_tau f ht (by
    refine Mor.ext fun x => ?_
    simpa [down_rfl] using (h (le_refl t) _).mpr ⟨x,rfl⟩)
  suffices r : ∀ d, ((win d).map g).IsIso from
    ⟨mkIso (fun d => (r d).iso) (down_nat g), rfl⟩
  intro d
  suffices s : ((win d).map g).Epic from
    ((len_faithful C).monic_iff.mpr ((len C).rk_epic s)).isIso s
  intro x
  rcases le_total d 0 with hd|hd
  · exact ⟨0, (Mor.map_zero _).trans (el_win_of_nonpos A hd x).symm⟩
  have u : d ≤ t + d := le_add_of_nonneg_left ht
  have v : t ≤ t + d := le_add_of_nonneg_right hd
  have a : down A u ≫ₐ up A u = tau t _ := by rw [down_up, add_sub_cancel_right]
  obtain ⟨y,rfl⟩ := epic_down A u x
  obtain ⟨z,hz⟩ := (h v _).mp ((exact_tau_down A v _).mpr ⟨y,rfl⟩)
  refine ⟨down A u z, monic_up A u ?_⟩
  rw [← Mor.seq_apply (down A u) ((win d).map g), down_nat, Mor.seq_apply]
  simp only [← Mor.seq_apply (down A u) (up A u), a]
  rwa [AF.map_seq, win_tau, Mor.seq_apply] at hz

end OAI.NumberTheory.Langlands.FB
