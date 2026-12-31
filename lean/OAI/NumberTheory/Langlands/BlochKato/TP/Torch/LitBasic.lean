module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Lit

/-!
# Left regularity of literal levels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Edge Filter

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField} {p : Pin} {a : μ → ℝ}

/-- Closure principle under small speck error. -/
lemma bound_harden {z : Raw μ u}
    (h : ∀ ε : ℝ, 0 < ε → ∃ q : Pin, z ∈ bound u q ∧
      ∀ x, q x ≤ p x + ε * speck x) :
    z ∈ bound u p := by
  rw [← film_ok z]
  refine mem_bound'.mpr fun hu ε hε => ?_
  obtain ⟨q,hz,hq⟩ := h _ (half_pos hε)
  exact (mem_bound_film hu |>.mp hz _ (half_pos hε)).mono
    fun _ hn x e => (hn x e).trans (cap_le (by linarith [hq x]))

lemma tuck_near (p e : Pin) (t : ℝ) {ε} (hε : 0 < ε) :
    ∃ s < t, ∀ x, tuck p e s x ≤ tuck p e t x + ε * speck x := by
  obtain ⟨C,hC,h⟩ := speck_bdd e
  let s := t - ε/C
  have hs : s < t := sub_lt_self _ (by positivity)
  refine ⟨s,hs,fun x => ?_⟩
  change p x - max s 0 * e x ≤ p x - max t 0 * e x + _
  have hb : max t 0 - max s 0 ≤ ε/C := by
    rw [sub_le_iff_le_add]
    refine max_le ?_ (add_nonneg (by positivity) (le_max_right ..))
    linarith [show t - ε/C ≤ max s 0 from le_max_left s 0]
  have hm : (max t 0 - max s 0) * e x ≤ ε * speck x := by
    calc
      _ ≤ (max t 0 - max s 0) * (C * speck x) := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (h x))
          (sub_nonneg.mpr (max_le_max hs.le le_rfl))
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hC).mp hb) (speck_pos _).le
  linarith

lemma closed_deck_tuck {e : Pin} (he : 0 ≤ e) :
    Closed (fun t => deck u F (tuck p e t) a) := by
  intro t
  refine le_antisymm (le_close_iff.mpr fun _ h => deck_mono (tuck_anti he p h.le)) ?_
  intro z hz
  have hz' (s : ℝ) (h : s < t) : z ∈ deck u F (tuck p e s) a :=
    close_le (fun s => deck u F (tuck p e s) a) h hz
  obtain ⟨s,hs⟩ := exists_lt t
  refine mem_deck.mpr ⟨deck_over (hz' s hs), bound_harden ?_, deck_rect (hz' s hs)⟩
  intro ε hε
  obtain ⟨v,hv,h⟩ := tuck_near p e t hε
  exact ⟨_, deck_bound (hz' v hv), h⟩

namespace Dial

variable {d : Dial μ} {s t : ℝ}

lemma lit_closed : Closed (d.lit u F p a) := by
  induction d with
  | const c => exact closed_test _ c
  | pin e =>
    rw [lit]
    split
    · rename_i he; exact closed_deck_tuck he.le
    · exact closed_test _ _
  | site => exact (closed_const _).inf (closed_close _)

  | shift c _ ih => exact ih.shift c
  | scale _ _ ih =>
    rw [lit]
    split
    · exact ih.div ‹_›
    · exact closed_test _ _
  | min _ _ ih ig => exact ih.inf ig
  | plus => exact closed_blend _ _

lemma lit_anti : Antitone (d.lit u F p a) := lit_closed.anti

lemma lit_left : d.lit u F p a t = ⨅ s, ⨅ (_ : s < t), d.lit u F p a s :=
  lit_closed t

lemma lit_le : d.lit u F p a t ≤ deck u F p a := by
  induction d generalizing t with
  | const => rw [lit_const]; split <;> simp
  | pin e =>
    by_cases he : 0 < e
    · rw [lit_pin he]; exact deck_mono (tuck_le he.le _ _)
    · rw [lit_pin_invalid he, lit_const]; split <;> simp
  | site => rw [lit_site]; exact inf_le_left
  | shift _ _ ih => rw [lit_shift]; exact ih
  | scale c _ ih =>
    rcases lt_or_ge 0 c with h|h
    · rw [lit_scale h]; exact ih
    · rw [lit_scale_nonpos h, lit_const]; split <;> simp
  | min _ _ ih _ => rw [lit_min]; exact inf_le_left.trans ih
  | plus _ _ ih _ =>
    obtain ⟨s,hs⟩ := exists_lt t
    rw [lit_plus]
    exact blend_le_of hs fun _ _ _ => inf_le_left.trans ih


/-- Lower endpoint of a uniform literal range. -/
def ebb : Dial μ → ℝ
  | .const c => c
  | .site .. | .pin _ => 0
  | .shift c d => d.ebb + c
  | .scale c d => if 0 < c then d.ebb * c else 0
  | .min d e => d.ebb ⊓ e.ebb
  | .plus d e => d.ebb + e.ebb

lemma lit_low (ht : t ≤ d.ebb) : d.lit u F p a t = deck u F p a := by
  induction d generalizing t with
  | const => exact ite_eq_left ht
  | pin e =>
    change t ≤ 0 at ht
    by_cases he : 0 < e
    · rw [lit_pin he, tuck_nonpos ht]
    · rw [lit_pin_invalid he, lit_const, ite_eq_left ht]
  | site =>
    rw [lit_site]
    exact inf_eq_left.mpr (deck_rect.trans (close_sprig_low ht))
  | shift _ _ ih =>
    rw [lit_shift]
    exact ih (sub_le_iff_le_add.mpr ht)
  | scale c _ ih =>
    rcases lt_or_ge 0 c with h|h
    · rw [ebb, ite_eq_left h] at ht
      rw [lit_scale h]; exact ih ((div_le_iff₀ h).mpr ht)
    · rw [ebb, ite_eq_right h.not_gt] at ht
      rw [lit_scale_nonpos h, lit_const, ite_eq_left ht]
  | min _ _ ih ig =>
    rw [ebb, le_inf_iff] at ht
    rw [lit_min, ih ht.1, ig ht.2, inf_idem]
  | plus d e ih ig =>
    refine le_antisymm lit_le ?_
    rw [lit_plus]
    rw [ebb] at ht
    exact (le_inf (ih le_rfl).ge (ig le_rfl).ge).trans (le_blend _ _ ht)


lemma lit_mono {E : GField} {q : Pin} {b : μ → ℝ}
    (hF : F ≤ E) (hp : p ≤ q) (ha : a ≤ b) :
    d.lit u F p a t ≤ d.lit u E q b t := by
  have dd : deck u F p a ≤ deck u E q b :=
    (book_up hF).trans (book_mono hp le_rfl ha)
  induction d generalizing t with
  | const =>
    rw [lit_const, lit_const]
    split
    · exact dd
    · exact le_rfl
  | pin e =>
    by_cases he : 0 < e
    · rw [lit_pin he, lit_pin he]
      exact (book_up hF).trans (book_mono (sub_le_sub hp le_rfl) le_rfl ha)
    · rw [lit_pin_invalid he, lit_pin_invalid he, lit_const, lit_const]
      split
      · exact dd
      · exact le_rfl
  | site i x =>
    rw [lit_site, lit_site]
    refine inf_le_inf dd (iInf₂_mono fun s _ => ?_)
    cases x
    · refine rect_mono le_rfl (fun j => ?_)
      by_cases h : j = i
      · rw [h, shorten_here, shorten_here]
        exact sub_le_sub (ha i) le_rfl
      · rw [shorten_other h, shorten_other h]
        exact ha j
    · exact le_rfl
  | shift _ _ ih => rw [lit_shift, lit_shift]; exact ih
  | scale c _ ih =>
    rcases lt_or_ge 0 c with h|h
    · rw [lit_scale h, lit_scale h]; exact ih
    · rw [lit_scale_nonpos h, lit_scale_nonpos h, lit_const, lit_const]
      split
      · exact dd
      · exact le_rfl
  | min _ _ ih ig => rw [lit_min,lit_min]; exact inf_le_inf ih ig

  | plus _ _ ih ig =>
    rw [lit_plus, lit_plus]
    unfold blend close burst
    exact iInf₂_mono fun _ _ => iSup₂_mono fun _ _ => inf_le_inf ih ig

lemma lit_up {E : GField} (hF : F ≤ E) :
    d.lit u F p a t ≤ d.lit u E p a t := lit_mono hF le_rfl le_rfl

end Dial

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
