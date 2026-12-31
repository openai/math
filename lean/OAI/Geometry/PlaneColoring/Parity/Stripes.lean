module

public import OAI.Geometry.PlaneColoring.Parity.Shots

/-!
# Stripe patterns of a word

Parity arithmetic; rotating, reflecting and recoloring words with stripe
patterns. Used to normalize changes of parity in Case U.
-/

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Parity
open Words
open scoped ComplexConjugate

lemma parity_add (k l : Hex) : parity (k+l) = (parity k ^^ parity l) := by
  revert k l
  decide +kernel

lemma parity_neg (k : Hex) : parity (-k) = parity k := by
  revert k
  decide +kernel

lemma parity_succ (k : Hex) : parity (k+1) = !parity k := by
  revert k
  decide +kernel

lemma parity_pred (k : Hex) : parity (k-1) = !parity k := by
  revert k
  decide +kernel

lemma parity_surjective (b : Bool) : ∃ k, parity k = b := by
  cases b
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

variable {b : Bool} {w : Word} {k l : Hex}

lemma Stripe.at_mem (h : Stripe b w) (h5 : 5 ∈ w k) : parity k = b :=
  by_contra fun hn => (h k hn).1 h5

lemma Stripe.has (h : Stripe b w) : ∃ k, 5 ∈ w k := by
  obtain ⟨l,hl⟩ := parity_surjective (!b)
  exact (h l (by simp [hl])).2.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)

lemma Stripe.unique {c : Bool} (h : Stripe b w) (h' : Stripe c w) : b = c := by
  obtain ⟨_,hk⟩ := h.has
  exact (h.at_mem hk).symm.trans (h'.at_mem hk)

lemma Stripe.opposite (h : Stripe b w) : ¬ Stripe (!b) w := by
  intro hn
  exact (by simp : (!b) ≠ b) (hn.unique h)

private lemma off_two (hne : k ≠ l) (eq : parity k = parity l) :
    k+1+1 = l ∨ l+1+1 = k := by
  revert k l
  decide +kernel

lemma Stripe.one_of (h : Stripe b w) (hk : parity k = b) (hl : parity l = b) (hne : k ≠ l) :
    5 ∈ w k ∨ 5 ∈ w l := by
  rcases off_two hne (hk.trans hl.symm) with e|e
  · simpa [e] using (h (k+1) (by simp [parity_succ,hk])).2
  · simpa [e] using (h (l+1) (by simp [parity_succ,hl])).2.symm

lemma Stripe.choose_shift (h : Stripe b w) :
    ∃ k, parity k = b ∧ 5 ∈ w (2+k) ∧ 5 ∈ w (4+k) := by
  by_cases hall : FullStripe b w
  · obtain ⟨k,hk⟩ := parity_surjective b
    exact ⟨k,hk,hall _ (by rw [parity_add,hk]; cases b <;> rfl),
      hall _ (by rw [parity_add,hk]; cases b <;> rfl)⟩
  · unfold FullStripe at hall
    push Not at hall
    obtain ⟨k,hk,hf⟩ := hall
    refine ⟨k,hk,?_,?_⟩
    all_goals exact (h.one_of hk
      (by rw [parity_add,hk]; cases b <;> rfl)
      (by simp; decide)).resolve_left hf

private lemma parity_translate :
    parity l = (b ^^ parity k) ↔ parity (l+k) = b := by
  rw [parity_add]
  cases parity l <;> cases parity k <;> cases b <;> decide

lemma Stripe.rot (h : Stripe b w) (k : Hex) :
    Stripe (b ^^ parity k) (rho k w) := by
  intro l hl
  rw [Ne, parity_translate] at hl
  simp only [rho_apply, sub_eq_add_neg, add_right_comm l _ k]
  simpa only [sub_eq_add_neg] using h (l+k) hl

lemma fullStripe_rot (k : Hex) :
    FullStripe (b ^^ parity k) (rho k w) ↔ FullStripe b w := by
  constructor
  · intro h l hl
    have hp : parity (l-k) = (b ^^ parity k) := parity_translate.mpr (by simpa)
    simpa using h _ hp
  · intro h l hl
    exact h _ (parity_translate.mp hl)

lemma Stripe.reflect (h : Stripe b w) : Stripe b (mirror w) := by
  intro k hk
  obtain ⟨n,s⟩ := h (-k) (by simpa [parity_neg] using hk)
  refine ⟨n,?_⟩
  rw [mirror_apply, mirror_apply, show -(k-1) = -k+1 by abel,
    show -(k+1) = -k-1 by abel]
  exact s.symm

lemma fullStripe_reflect : FullStripe b (mirror w) ↔ FullStripe b w := by
  constructor
  · intro h k hk
    simpa using h (-k) (by rw [parity_neg,hk])
  · intro h k hk
    exact h (-k) (by rw [parity_neg,hk])

variable {σ : Equiv.Perm Color}

lemma five_mem_rename (hσ : σ 5 = 5) :
    5 ∈ rename σ w k ↔ 5 ∈ w k := by
  have e : σ 5 ∈ (w k).image σ ↔ 5 ∈ w k := by simp
  rwa [hσ] at e

lemma Stripe.relabel (h : Stripe b w) (hσ : σ 5 = 5) : Stripe b (rename σ w) := by
  simpa only [Stripe, five_mem_rename hσ] using h

lemma fullStripe_relabel (hσ : σ 5 = 5) :
    FullStripe b (rename σ w) ↔ FullStripe b w := by
  simp only [FullStripe, five_mem_rename hσ]

variable {H : Cover} {x : ℂ} {p : Shot} {θ : ℝ} {t : Bool}

lemma AllStriped.cluster (h : AllStriped H x) (hw : w ∈ (H.plot x).cl θ t) :
    ∃ b, Stripe b w := by
  obtain ⟨θ',hw'⟩ := (H.plot x).exists_of_mem_cl hw
  exact h θ' w hw'

lemma AllStriped.reflect (h : AllStriped H x) : AllStriped H.reflect (conj x) := by
  intro θ w
  obtain ⟨θ,rfl⟩ := neg_surjective θ
  obtain ⟨w,rfl⟩ := mirror.surjective w
  rw [Cover.plot_reflect]
  intro hw
  obtain ⟨_,hs⟩ := h θ w hw
  exact ⟨_,hs.reflect⟩

lemma AllStriped.relabel (h : AllStriped H x) (hσ : σ 5 = 5) :
    AllStriped (H.relabel σ) x := by
  intro θ w
  obtain ⟨w,rfl⟩ := (rename σ).surjective w
  rw [Cover.plot_relabel]
  intro hw
  obtain ⟨_,hs⟩ := h θ w hw
  exact ⟨_,hs.relabel hσ⟩

lemma Firm.sample (h : Firm H x p t b) (hp : Valid H x p) : Stripe b (p.w t) :=
  (h _ (hp t)).1

lemma Firm.rot (h : Firm H x p t b) (k : Hex) :
    Firm H x (p.rot k) t (b ^^ parity k) := by
  intro w
  obtain ⟨w,rfl⟩ := (rho k).surjective w
  dsimp only [Shot.rot]
  rw [Cover.cl_add_hex,fullStripe_rot,fullStripe_rot]
  intro hw
  obtain ⟨hs,hf⟩ := h w hw
  exact ⟨hs.rot k,hf⟩

lemma Firm.reflect (h : Firm H x p t b) : Firm H.reflect (conj x) p.reflect (!t) b := by
  intro w
  obtain ⟨w,rfl⟩ := mirror.surjective w
  dsimp only [Shot.reflect]
  rw [Cover.cl_reflect,Bool.not_not,fullStripe_reflect,fullStripe_reflect]
  intro hw
  obtain ⟨hs,hf⟩ := h w hw
  exact ⟨hs.reflect,hf⟩

lemma Firm.relabel (h : Firm H x p t b) (hσ : σ 5 = 5) :
    Firm (H.relabel σ) x (p.relabel σ) t b := by
  intro w
  obtain ⟨w,rfl⟩ := (rename σ).surjective w
  dsimp only [Shot.relabel]
  rw [Cover.cl_relabel,fullStripe_relabel hσ,fullStripe_relabel hσ]
  intro hw
  obtain ⟨hs,hf⟩ := h w hw
  exact ⟨hs.relabel hσ,hf⟩

lemma Anchor.rot (h : Anchor H x p b) (k : Hex) :
    Anchor H x (p.rot k) (b ^^ parity k) := by
  have e : (!(b ^^ parity k)) = ((!b) ^^ parity k) := by
    cases b <;> cases parity k <;> rfl
  refine ⟨h.left.rot k,?_,?_⟩
  · rw [e]; exact h.right.rot k
  · dsimp only [Shot.rot]
    rw [e,fullStripe_rot,fullStripe_rot]
    exact h.full

lemma Anchor.relabel (h : Anchor H x p b) (hσ : σ 5 = 5) :
    Anchor (H.relabel σ) x (p.relabel σ) b := by
  refine ⟨h.left.relabel hσ,h.right.relabel hσ,?_⟩
  dsimp only [Shot.relabel]
  rw [fullStripe_relabel hσ,fullStripe_relabel hσ]
  exact h.full

end OAI.Geometry.PlaneColoring.Parity
