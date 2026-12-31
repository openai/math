module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Patch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Spray

/-!
# Spray by peeling one axis at a time
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type}

structure Scrap (x : μ → K) (f : Poly μ) (i : μ) (g : Poly μ) : Prop where
  int : Integral g
  box : width g ≤ width f
  mass (σ : Emb) : MPoly.mass g σ ≤ 2 * part f
  dvd : bar i (x i) ∣ g

variable {x : μ → K} {s : Finset μ} {f : Poly μ}

lemma scrap_zero (i : μ) : Scrap x f i 0 where
  int := integral_zero
  box := by rw [width_zero]; exact width_nonneg _
  mass σ := by rw [mass_zero]; exact mul_nonneg (by norm_num) (part_pos _).le
  dvd := dvd_zero _

variable [Fintype μ]

lemma scrap_insert [DecidableEq μ] {i : μ}
    (hx : ∀ j ∈ insert i s, Low (x j)) (hf : Integral f) :
    Scrap x f i (patch x s f - patch x (insert i s) f) := by
  have hxs : ∀ j ∈ s, Low (x j) := fun j hj => hx j (Finset.mem_insert_of_mem hj)
  refine ⟨(patch_integral hxs hf).sub (patch_integral hx hf), ?_, fun σ => ?_, ?_⟩
  · rw [sub_eq_add_neg]
    refine (width_add_le _ _).trans ?_
    rw [width_neg]
    exact sup_le (patch_width _ _ _) (patch_width _ _ _)
  · rw [two_mul,sub_eq_add_neg]
    refine (mass_add_le ..).trans ?_
    rw [mass_neg]
    exact add_le_add (patch_mass hxs _) (patch_mass hx _)
  · rw [patch_insert]; exact dvd_sub_plug ..

lemma scraps (hx : ∀ i ∈ s, Low (x i)) (hf : Integral f) :
    ∃ g : μ → Poly μ, (∀ i ∈ s, Scrap x f i (g i)) ∧ patch x s f + ∑ i ∈ s, g i = f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [patch_empty]⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,e⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    let d := patch x s f - patch x (insert i s) f
    have ne j (hj : j ∈ s) : j ≠ i := by rintro rfl; exact hi hj
    refine ⟨Function.update g i d, fun j hj => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [Function.update_self]; exact scrap_insert hx hf
      · rw [Function.update_of_ne (ne _ hj)]; exact hg _ hj
    · rw [Finset.sum_insert hi,Function.update_self,
        Finset.sum_congr rfl (fun j hj => Function.update_of_ne (ne _ hj) d g)]
      dsimp [d]
      rwa [← add_assoc,add_sub_cancel]

open Classical in
def tag (i : μ) (k : ℕ) (j : μ) := if j = i then k else 0

lemma tag_dot (w : μ → ℝ) (i : μ) (k : ℕ) :
    dot w (fun j => tag i k j) = w i * k := by
  classical
  simp [tag,dot]

omit [Fintype μ] in
lemma tag_dvd (i : μ) (k : ℕ) (hd : bar i (x i) ^ k ∣ f) (j : μ) :
    bar j (x j) ^ tag i k j ∣ f := by
  by_cases h : j = i
  · subst j; simpa [tag]
  · simp [tag,h]

lemma scrap_total {g : μ → Poly μ} (hg : ∀ i ∈ s, Scrap x f i (g i)) (σ : Emb) :
    part f + ∑ i : s, mass (g i) σ ≤ Real.exp (premium f) := by
  have h : ∑ i : s, mass (g i) σ ≤ (Fintype.card μ : ℝ) * (2 * part f) := calc
    _ ≤ ∑ _i : s, 2 * part f := Finset.sum_le_sum fun i _ => (hg _ i.2).mass _
    _ = Fintype.card s * (2 * part f) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.card_subtype_le (· ∈ s))
      (mul_nonneg (by norm_num) (part_pos _).le)
  rw [premium_exp]; linarith

variable {S : Spot μ}

lemma discountTag_le (S : Spot μ) (l : μ → ℕ) : discountTag S l ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ =>
    mul_nonneg (S.nonneg i) (Nat.cast_nonneg _)))

/-- Peeling yields a spray if the specialized endpoint has a valid tag.
All peeled axes here have common weight `r`. -/
theorem scatter (hf : Integral f) (hx : ∀ i ∈ s, Low (S.x i))
    {c : ℝ} (r : ℝ) (hw : ∀ i ∈ s, S.w i = r) (hr : S.hard → -c ≤ r)
    (l : μ → ℕ)
    (endtag : ∀ i, bar i (S.x i) ^ l i ∣ patch S.x s f)
    (endhigh : patch S.x s f ≠ 0 → S.hard → -c ≤ dot S.w (fun i => l i))
    (watch : ∀ σ ∈ S.watch,
      mass (patch S.x s f) σ + Real.exp (premium f - r) ≤ Real.exp c) :
    ∀ᶠ F in atTop, Spray S F (width f) (premium f) c f := by
  obtain ⟨g,hg,e⟩ := scraps hx hf
  let G : Option s → Poly μ := fun j => Option.elim j (patch S.x s f) (fun i : s => g i)
  let L : Option s → μ → ℕ := fun j => Option.elim j l (fun i : s => tag i 1)
  filter_upwards [eventually_all.mpr (fun j => over_eventually_poly (G j))] with F ho
  refine ⟨Option s, inferInstance, G, L, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_option]
    change patch S.x s f + ∑ i ∈ s.attach, g i = f
    rwa [Finset.sum_attach]
  · rintro (_|i)
    · exact ⟨ho _, patch_integral hx hf, patch_width _ _ _, endtag, endhigh⟩
    · have hi := hg i i.2
      refine ⟨ho _, hi.int, hi.box, tag_dvd (i:μ) 1 (by rw [pow_one]; exact hi.dvd), fun _ hh => ?_⟩
      change -c ≤ dot S.w (fun j => tag (i:μ) 1 j)
      simpa [tag_dot,hw i i.2] using hr hh
  · intro σ
    rw [Fintype.sum_option]
    refine le_trans ?_ (scrap_total hg σ)
    exact add_le_add (patch_mass hx σ) le_rfl
  · intro σ hσ
    rw [Fintype.sum_option]
    refine le_trans (add_le_add ?_ ?_) (watch σ hσ)
    · exact mul_le_of_le_one_right (mass_nonneg ..) (discountTag_le _ _)
    change (∑ i : s, mass (g i) σ * discountTag S (tag i 1)) ≤ _
    have b := le_trans (le_add_of_nonneg_left (part_pos _).le) (scrap_total hg σ)
    rw [sub_eq_add_neg,Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => le_of_eq (by simp [discountTag,tag_dot,hw i i.2])

section soft

variable {r : ℝ} {W : Set Emb}

def dusk (x : μ → K) (W : Set Emb) (hr : 0 ≤ r) : Spot μ :=
  ⟨x, fun _ => r, fun _ => hr, False, W⟩

def echo (x : μ → K) (r : ℝ) (σ : Emb) (f : Poly μ) : ℝ :=
  Real.log (‖σ (eval x f)‖ + Real.exp (premium f - r))

open Classical in
/-- A soft charge. Claim discount only when evaluation absolute value
is common throughout the cell. -/
def duskRate (x : μ → K) (W : Set Emb) (r : ℝ) (σ : Emb) (f : Poly μ) : ℝ :=
  if ∀ τ ∈ W, ‖τ (eval x f)‖ = ‖σ (eval x f)‖
  then min (h f) (echo x r σ f)
  else h f

omit [Fintype μ] in
lemma duskRate_cap (x : μ → K) (W : Set Emb) (r : ℝ) (σ : Emb) (f : Poly μ) :
    duskRate x W r σ f ≤ h f := by
  unfold duskRate; split
  · exact min_le_left ..
  · exact le_rfl

omit [Fintype μ] in
lemma duskRate_discount (r : ℝ) {σ : Emb} (hσ : ∀ τ ∈ W, ‖τ (eval x f)‖ = ‖σ (eval x f)‖) :
    duskRate x W r σ f ≤ echo x r σ f := by
  rw [duskRate,ite_eq_left hσ]; exact min_le_right ..

theorem pays_dusk (hx : ∀ i, Low (x i)) (W : Set Emb) (hr : 0 ≤ r) (σ : Emb) :
    Pays (dusk x W hr) (duskRate x W r σ) := by
  intro f hf
  have full : ∀ᶠ F in atTop, Spray (dusk x W hr) F (width f) (premium f) (h f) f := by
    filter_upwards [over_eventually_poly f] with F hF
    apply Spray.single (l := 0)
    · exact ⟨hF,hf.1,le_rfl,by simp,fun _ hh => hh.elim⟩
    · exact fun τ => (mass_exp _ _).trans (Real.exp_le_exp.mpr (le_premium _))
    · intro τ _
      exact (mul_le_of_le_one_right (mass_nonneg ..) (discountTag_le _ _)).trans (mass_exp ..)
  unfold duskRate
  split
  case isFalse => exact full
  rename_i eq
  rcases le_total (h f) (echo x r σ f) with h|h
  · rwa [min_eq_left h]
  rw [min_eq_right h]
  refine scatter (s:=Finset.univ) hf.1 (fun i _ => hx i) r (fun _ _ => rfl)
    (fun hh => hh.elim) 0 (by simp) (fun _ hh => hh.elim) ?_
  intro τ hτ
  change mass (patch x _ f) τ + _ ≤ _
  rw [patch_all,mass_C,eq τ hτ,echo,Real.exp_log (by positivity)]

end soft

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
