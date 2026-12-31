module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.LitBasic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Volume

/-!
# Uniform literal ranges and blend approximation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Edge Filter

variable {μ : Type}

namespace Dial

open Classical in
/-- Upper endpoint for literal cuts (can fall below ebb for empty decks). -/
def flood (w : ℝ) (a : μ → ℝ) : Dial μ → ℝ
  | .const c => c
  | .site i _ => a i
  | .pin q => if 0 < q then w / Pin.width q else 0
  | .shift c d => d.flood w a + c
  | .scale c d => if 0 < c then d.flood w a * c else 0
  | .min d e => d.flood w a ⊓ e.flood w a
  | .plus d e => d.flood w a + e.flood w a

end Dial

variable {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
include hu

lemma tame_fin_sup {ι : Type*} (s : Finset ι) (f : ι → Word μ u)
    (hf : ∀ i ∈ s, Tame (f i)) : Tame (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact tame_bot
  | @insert i s _ ih =>
    rw [Finset.sup_insert]
    exact (hf _ (Finset.mem_insert_self ..)).sup hu (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

variable [Finite μ] [BookAPI]
variable {F : GField} {p : Pin} {a : μ → ℝ} {d e : Dial μ} {s t : ℝ}

namespace Dial

lemma lit_high (h : d.flood (Pin.width p) a < t) : d.lit u F p a t = ⊥ := by
  induction d generalizing t with
  | const => exact ite_eq_right h.not_ge
  | pin q =>
    by_cases hq : 0 < q
    · rw [lit_pin hq]
      rw [flood, ite_eq_left hq] at h
      apply deck_neg hu
      rw [tuck_width]
      exact sub_neg.mpr ((div_lt_iff₀ (Pin.width_pos hq)).mp (h.trans_le (le_max_left ..)))
    · rw [flood, ite_eq_right hq] at h
      rw [lit_pin_invalid hq, lit_const, ite_eq_right h.not_ge]
  | site =>
    rw [lit_site]
    rw [flood] at h
    exact bot_unique ((inf_le_inf deck_rect le_rfl).trans (close_sprig_high hu h).le)
  | shift _ _ ih =>
    rw [lit_shift]
    exact ih (lt_sub_iff_add_lt.mpr h)
  | scale c _ ih =>
    rcases lt_or_ge 0 c with hc|hc
    · rw [flood, ite_eq_left hc] at h
      rw [lit_scale hc]
      exact ih ((lt_div_iff₀ hc).mpr h)
    · rw [flood, ite_eq_right hc.not_gt] at h
      rw [lit_scale_nonpos hc, lit_const, ite_eq_right h.not_ge]
  | min _ _ ih ig =>
    rw [flood, inf_lt_iff] at h
    rw [lit_min]
    rcases h with h|h
    · rw [ih h, bot_inf_eq]
    · rw [ig h, inf_bot_eq]
  | plus _ _ ih ig =>
    rw [lit_plus]
    exact blend_high (fun _ => ih) (fun _ => ig) h

lemma tame_lit : Tame (d.lit u F p a t) := by
  induction d generalizing t with
  | const =>
    rw [lit_const]
    split
    · exact tame_deck
    · exact tame_bot
  | pin q =>
    by_cases hq : 0 < q
    · rw [lit_pin hq]; exact tame_deck
    · rw [lit_pin_invalid hq, lit_const]
      split
      · exact tame_deck
      · exact tame_bot
  | site =>
    rw [lit_site]; exact tame_deck.inf tame_close_sprig

  | shift _ _ ih => rw [lit_shift]; exact ih
  | scale c _ ih =>
    rcases lt_or_ge 0 c with hc|hc
    · rw [lit_scale hc]; exact ih
    · rw [lit_scale_nonpos hc, lit_const]
      split
      · exact tame_deck
      · exact tame_bot
  | min _ _ ih ig => rw [lit_min]; exact ih.inf ig
  | plus _ _ ih ig =>
    rw [lit_plus]
    exact blend_rule Tame (fun _ _ => tame_iInf_nat) lit_anti lit_anti
      (fun _ => lit_high hu) (fun _ => lit_high hu)
      (fun _ => tame_fin_sup hu _ _ fun _ _ => ih.inf ig) _

lemma legal_lit : Legal (d.lit u F p a t) :=
  ⟨tame_lit hu, (legal_deck hu).fits.mono lit_le⟩

lemma lit_plus_finite (F : GField) (p : Pin) (a : μ → ℝ) (d e : Dial μ) (h : s < t) :
    ∃ S : Finset (ℝ × ℝ), (∀ z ∈ S, s < z.1 + z.2) ∧
      (d.plus e).lit u F p a t ≤
        S.sup (fun z => d.lit u F p a z.1 ⊓ e.lit u F p a z.2) := by
  obtain ⟨r,hs,ht⟩ := exists_between h
  obtain ⟨z⟩ := mesh (d.flood (Pin.width p) a) (e.flood (Pin.width p) a) hs
  refine ⟨z.nodes, fun _ => z.above _ _, ?_⟩
  rw [lit_plus]
  exact (blend_le _ _ ht).trans (z.sandwich lit_anti lit_anti
    (fun _ => lit_high hu) (fun _ => lit_high hu)).1

end Dial

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
