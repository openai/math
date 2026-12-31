module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Bin

/-!
# Ordinary slot on shifted slit
-/

public section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Digit Filter

namespace Bin

variable {o : OrdFrame} {F : GField} (b : Bin F) {p : Nat.Primes}
  (ι : F →+* Cp p)

theorem word_slit (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioc b.x (b.x + logP p)) :
    word ι (rollN b.profile p u n.factorial) =
      if u ≤ b.y then AinfOrder.branch p (readColor ι b.g) 0 ^ (b.q n) else 1 := by
  split
  next hy =>
    rw [b.hit ι n (k := 0) (mem_hits.mpr (by simpa using And.intro hu.1 hy))]
    rw [seed, neg_zero]
  next hy =>
    apply b.miss
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    have h := mem_hits.mp hk
    have he : hits p u b.x (b.x + logP p) = {0} :=
      hit_only (by simp) (mem_hits.mpr (by simpa using hu))
    have hm : k ∈ hits p u b.x (b.x + logP p) :=
      mem_hits.mpr ⟨h.1, h.2.trans (by linarith [b.length_bound p])⟩
    rw [he, Finset.mem_singleton] at hm
    subst k
    exact hy (by simpa using h.2)


theorem eventually_mem_boxSlice [BoxBranchAPI] {W : o.Width} (hp : W.Pure p)
    {H : ℝ} (hw : b.precision p H < W.w) :
    ∀ᶠ n in o.U.f, ∃ a : ℚ, n.factorial * H * Real.exp (-b.x) ≤ a * logP p ∧
      ((W.L n : ℕ) : AinfOrder p F) ∈
        boxSlice p (AinfOrder.branch p (readColor ι b.g) 0 ^ (b.q n)) a := by
  obtain ⟨k, he, hk⟩ := hp.exists_trend
  have hq : o.Trend p (fun n => ↑(b.q n)) (b.active p) := o.trend_ceil p b.h_pos.le
  rw [precision, ← lt_sub_iff_add_lt'] at hw
  filter_upwards [(hk.sub hq).eventually (lt_mem_nhds hw)] with n hn
  refine ⟨k n - (b.q n : ℚ), ?_, ?_⟩
  · push_cast
    rw [mul_assoc]
    exact (lt_div_iff₀' (by positivity)).mp hn |>.le
  · rw [he, Nat.cast_pow]
    refine power_hit _ _ _ _ zero_le_one ?_ (by simp)
    refine slice_anti ?_ le_rfl (bud_univ_contact ι 0 (by simp)).1
    change seed ι (0, b.g) ∣ _
    exact Finset.dvd_prod_of_mem _ (by simp)

end Bin
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First


namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Digit

variable {p : ℕ} [Fact p.Prime] {F : GField} (ι : F →+* Cp p) [BoxBranchAPI]

lemma phi_word_rollN (X : Profile F.G) (u : ℝ) (n : ℕ) (i : ℤ) :
    Associated (AinfOrder.phi p F i (word ι (rollN X p u n)))
      (word ι (rollN X p (u - i • logP p) n)) := by
  let e := Equiv.prodCongr (Equiv.addRight i) (Equiv.refl F.G)
  have h z : rollN X p (u - i • logP p) n (e z) = rollN X p u n z := by
    rw [rollN_apply, rollN_apply, Profile.roll_apply, Profile.roll_apply]
    rw [show (e z).1 = z.1 + i by rfl, show (e z).2 = z.2 by rfl,
      Int.cast_add, zsmul_eq_mul]
    rw [show u - ↑i * logP p + (z.1 + i : ℝ) * logP p = u + z.1 * logP p by ring]
  have hg : ∏ z ∈ (rollN X p u n).support, seed ι (e z) ^ rollN X p u n z =
      word ι (rollN X p (u - i • logP p) n) :=
    Finset.prod_equiv e (fun _ ↦ by simp only [Finsupp.mem_support_iff, h])
      (fun _ _ ↦ by rw [h])
  rw [← hg, word, Finsupp.prod, map_prod]
  apply Associated.prod
  intro z _
  rw [map_pow]
  apply Associated.pow_pow
  have hp := (BoxBranchAPI.branch (readColor ι z.2) (-z.1)).phi i
  rw [show -z.1 - i = -(z.1+i) by omega] at hp
  exact hp


lemma map_slotIdeal (X : Profile F.G) (v : ℕ → ℕ) (H : ℝ) (n : ℕ) (u : ℝ) (i : ℤ) :
    Ideal.map (AinfOrder.phi p F i) (slotIdeal ι X v H n u) =
      slotIdeal ι X v H n (u - i • logP p) := by
  have h (x y) :
      Ideal.map (AinfOrder.phi p F i) (boxPair x y) =
        boxPair (AinfOrder.phi p F i x) (AinfOrder.phi p F i y) := by
    simp [boxPair, Ideal.map_span, Set.image_insert_eq]
  rw [slotIdeal, slotIdeal, boxSlice, boxSlice, h, boxScale, boxScale, AinfOrder.phi_left,
    boxPhi_boxBracket, roundDepth_sub_zsmul, map_mul, map_pow, map_natCast]
  exact le_antisymm
    (boxPair_mono (mul_dvd_mul_left _ (phi_word_rollN ..).symm.dvd) (dvd_refl _))
    (boxPair_mono (mul_dvd_mul_left _ (phi_word_rollN ..).dvd) (dvd_refl _))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
