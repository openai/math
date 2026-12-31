module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Stoke
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Glow
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Regular multipliers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter MPoly MvPolynomial

variable {μ : Type} {f : Poly μ} {u : Ultrafilter ℕ}

lemma find_field (f : Poly μ) : ∃ F, overAt F f := by
  have h : ∀ᶠ F : GField in atTop, ∀ e ∈ f.support, f.coeff e ∈ F.subfield :=
    (eventually_all_finset f.support).mpr fun _ _ => over_eventually _
  obtain ⟨F,hF⟩ := h.exists
  refine ⟨F,fun e => ?_⟩
  by_cases he : f.coeff e = 0
  · rw [he]; exact F.subfield.zero_mem
  · exact hF e (mem_support_iff.mpr he)

lemma bright_far (hf : f ≠ 0) :
    ∃ s : Finset (Place ℚ), ∀ x : PinPoint, x.rational ∉ s → Bright x f := by
  have h : ∀ᶠ v : Place ℚ in cofinite,
      ∀ e ∈ f.support, ∀ x : PinPoint, x.rational = v → flake (f.coeff e) x = 0 :=
    (eventually_all_finset f.support).mpr fun _ _ => (flake _).finite
  rw [eventually_cofinite] at h
  refine ⟨h.toFinset, fun x hx => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hx
  have heq (e) (he : e ∈ f.support) : x.abv (f.coeff e) = 1 := by
    rw [← flake_exp (mem_support_iff.mp he), hx e he x rfl, Real.exp_zero]
  have hs : f.support.Nonempty := by simpa using hf
  obtain ⟨i,hi⟩ := hs
  refine ⟨fun e => ?_, i, heq i hi⟩
  by_cases he : f.coeff e = 0
  · rw [he,map_zero]; exact zero_le_one
  · exact (heq e (mem_support_iff.mpr he)).le

lemma film_same (z : ℕ → Poly μ) :
    ∀ᶠ n in u, film (↑z : Raw μ u) n = z n := Germ.coe_eq.mp (film_ok _)

lemma reg_pow (hf : f ≠ 0) {k : ℕ → ℕ} {D : ℝ}
    (hk : ∀ᶠ n in u, k n ≤ (n.factorial : ℝ) * D) :
    Regular (↑(fun n => f ^ (k n)) : Raw μ u) := by
  classical
  obtain ⟨F,hF⟩ := find_field f
  obtain ⟨p,_,hp⟩ := coal_exists hF
  obtain ⟨s,hs⟩ := bright_far hf
  refine ⟨raw_ne.mpr (.of_forall fun _ => pow_ne_zero _ hf),
    ⟨_, mem_over.mpr (.of_forall fun _ => hF.pow _)⟩,
    ⟨_, mem_bound'.mpr (fun _ _ he => hk.mono fun _ hn => (hp.vapor hn).mono le_rfl he.le)⟩,
    ⟨0, fun i => D * degreeOf i f + 1, mem_rect.mpr (hk.mono ?_)⟩, insert noon s, ?_⟩
  · intro n hn e he i
    simp only [Pi.zero_apply, mul_zero, Nat.cast_nonneg, true_and]
    have hd := monomial_le_degreeOf i he
    rw [degreeOf_pow_eq _ _ _ hf] at hd
    have hd' := (Nat.cast_le (α := ℝ)).mpr hd
    rw [Nat.cast_mul] at hd'
    apply lt_of_le_of_lt (hd'.trans (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)))
    rw [mul_add, ← mul_assoc]
    linarith [fac_pos n]
  · filter_upwards [film_same (u := u) (fun n => f ^ (k n))] with n hn x hx
    simp only [Finset.mem_insert, not_or] at hx
    rw [hn]
    exact bright_pow hx.1 (hs x hx.2) _

lemma reg_times [Finite μ] {z w : Raw μ u} (hz : Regular z) (hw : Regular w) :
    Regular (z*w) := by
  classical
  obtain ⟨F,hzF,hwF⟩ := (hz.eventually_over.and hw.eventually_over).exists
  obtain ⟨p,hp⟩ := hz.bound
  obtain ⟨q,hq⟩ := hw.bound
  obtain ⟨_,_,hr⟩ := hz.rect
  obtain ⟨_,_,hs⟩ := hw.rect
  obtain ⟨s,h⟩ := hz.bright
  obtain ⟨t,h'⟩ := hw.bright
  refine ⟨mul_ne_zero hz.ne hw.ne, ⟨_, over_mul hzF hwF⟩, ⟨_, bound_mul hp hr hq⟩,
    ⟨_,_, rect_mul hr hs⟩, insert noon (s ∪ t), ?_⟩
  have he := film_same (u := u) (film z * film w)
  rw [Germ.coe_mul, film_ok, film_ok] at he
  filter_upwards [he,h,h'] with _ he h h' x hx
  rw [he]
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hx
  exact bright_mul hx.1 (h x hx.2.1) (h' x hx.2.2)

theorem regularAPI : RegularAPI where
  regular_monomial {_} _ {u} _ e he := by
    classical
    obtain ⟨D,hD⟩ := he
    refine ⟨raw_ne.mpr (.of_forall ?_),
      ⟨⊥, mem_over.mpr (.of_forall fun _ => overAt_monomial _ (by apply one_mem))⟩,
      ⟨0, mem_bound'.mpr (fun _ _ he => .of_forall fun _ => boundAt_monomial ?_ _)⟩,
      ⟨0, fun _ => D + 1, mem_rect.mpr (hD.mono ?_)⟩, ∅, ?_⟩
    · simp
    · intro x
      rw [map_one, ← cap_zero]
      exact cap_mono le_rfl he.le
    · intro n hn d hd i
      rw [mem_support_iff, coeff_monomial] at hd
      split at hd
      · subst d
        simp only [Pi.zero_apply, mul_zero, Nat.cast_nonneg, true_and]
        linarith [hn i, fac_pos n]
      · contradiction
    · exact (film_same _).mono fun _ hn x _ => by rw [hn]; exact bright_monomial x _
  regular_pow _ _ hf _ hk := by
    obtain ⟨D,hD⟩ := hk
    exact reg_pow (D := D) hf (hD.mono fun _ hn => hn.trans_eq (mul_comm ..))
  regular_mul := reg_times

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
