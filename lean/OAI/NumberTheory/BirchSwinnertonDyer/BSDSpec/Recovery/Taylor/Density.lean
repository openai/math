module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor.Taylor
import Mathlib.Data.ZMod.Units

/-!
# Positive upper Banach density and periodic samples
-/

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor

@[expose] public noncomputable section

open Filter
open scoped Topology ENNReal

open Set

private def score (J : Set ℕ) (l u : ℕ) : ℝ := (J ∩ Ioc u (u+l)).ncard

private def Hits (J : Set ℕ) (δ : ℝ) : Prop :=
  ∃ᶠ l in atTop, ∃ u, δ * l < score J l u

variable {J K S : Set ℕ} {δ : ℝ}

private theorem thick : Thick J ↔ ∃ δ, 0 < δ ∧ Hits J δ := Iff.rfl

private theorem score_cover (h : J ⊆ K ∪ S) (l u : ℕ) :
    score J l u ≤ score K l u + score S l u := by
  unfold score
  norm_cast
  refine le_trans ?_ (ncard_union_le ..)
  rw [← union_inter_distrib_right]
  exact ncard_le_ncard (inter_subset_inter_left _ h) ((finite_Ioc ..).inter_of_right _)

private theorem low (h : ¬ Thick S) (hδ : 0 < δ) :
    ∀ᶠ l in atTop, ∀ u, score S l u ≤ δ * l := by
  have : ¬ Hits S δ := fun a => h (thick.mpr ⟨δ, hδ, a⟩)
  simpa [Hits, not_frequently] using this

private theorem residual (hδ : 0 < δ) (hj : Hits J δ)
    (h : J ⊆ K ∪ S) (hs : ¬ Thick S) : Hits K (δ/2) := by
  apply (hj.and_eventually (low hs (half_pos hδ))).mono
  rintro l ⟨⟨u, hu⟩, hle⟩
  exact ⟨u, by linarith [hle u, score_cover h l u]⟩

private theorem survives (hj : Thick J) (h : J ⊆ K ∪ S) (hs : ¬ Thick S) :
    Thick K := by
  obtain ⟨δ, d, hit⟩ := thick.mp hj
  exact thick.mpr ⟨_, half_pos d, residual d hit h hs⟩

theorem Thick.diff (hj : Thick J) (hs : ¬ Thick S) : Thick (J \ S) :=
  survives hj (by grind) hs

private theorem finite_low (hf : S.Finite) : ¬ Thick S := by
  intro hs
  obtain ⟨δ, d, hit⟩ := thick.mp hs
  obtain ⟨n, hn⟩ := exists_nat_gt (S.ncard / δ)
  obtain ⟨l, ⟨u, hu⟩, hl⟩ := (hit.and_eventually (eventually_ge_atTop n)).exists
  have : score S l u ≤ S.ncard :=
    Nat.cast_le.mpr (ncard_le_ncard inter_subset_left hf)
  rw [div_lt_iff₀' d] at hn
  exact (lt_asymm (hu.trans_le this)) (hn.trans_le (by gcongr))

private theorem union_low (hk : ¬ Thick K) (hs : ¬ Thick S) :
    ¬ Thick (K ∪ S) :=
  fun h => hk (survives h (Subset.refl _) hs)

private theorem unions_low (f : ℕ → Set ℕ) (s : Finset ℕ)
    (h : ∀ i ∈ s, ¬ Thick (f i)) : ¬ Thick (⋃ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simpa using finite_low finite_empty
  | @insert i s _ ih =>
    simp only [Finset.set_biUnion_insert]
    exact union_low (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Thick.neBot (hj : Thick J) : (atTop ⊓ 𝓟 J).NeBot := by
  refine frequently_iff_neBot (p := (· ∈ J)) |>.mp ?_
  intro hn
  obtain ⟨n, hn⟩ := eventually_atTop.1 hn
  apply finite_low _ hj
  exact (finite_Iio n).subset fun m hm => lt_of_not_ge fun le => hn m le hm

private theorem size (u l : ℕ) : (Ioc u (u+l)).ncard = l := by
  rw [← Finset.coe_Ioc, ncard_coe_finset, Nat.card_Ioc, Nat.add_sub_cancel_left]

private theorem iio (n : ℕ) : (Iio n).ncard = n := by
  rw [← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio]

private theorem spaced (H : ℕ) (h : ∀ a ∈ K, ∀ b ∈ K, a < b → a + H ≤ b)
    (l u : ℕ) : score K l u * H ≤ l + (H : ℝ) := by
  have : ((K ∩ Ioc u (u+l)) ×ˢ Iio H).ncard ≤ (Ioc u (u+(l+H))).ncard := by
    apply ncard_le_ncard_of_injOn (fun p => p.1 + p.2) _ _ (finite_Ioc ..)
    · rintro ⟨a, i⟩ ⟨⟨-, h₁, h₂⟩, hi : i < H⟩
      constructor <;> omega
    · rintro ⟨a, i⟩ ⟨⟨ha, -⟩, hi : i < H⟩ ⟨b, j⟩ ⟨⟨hb, -⟩, hj : j < H⟩ he
      have := h a ha b hb
      have := h b hb a ha
      dsimp at he
      congr 1 <;> omega
  rw [size, ncard_prod, iio] at this
  unfold score
  exact_mod_cast this

/-- A positive translate-overlap still thick. Otherwise, for large H,
discard all sites with a forward neighbor closer than H; this costs
zero density but leaves an H-spaced set. -/
theorem Thick.overlap (hj : Thick J) : ∃ i > 0, Thick {a | a ∈ J ∧ a+i ∈ J} := by
  by_contra! hn
  obtain ⟨δ, d, hit⟩ := thick.mp hj
  obtain ⟨H, hH⟩ := exists_nat_gt (2/(δ/2))
  let S := ⋃ i ∈ Finset.Ioo 0 H, {a | a ∈ J ∧ a+i ∈ J}
  have hs : ¬ Thick S := unions_low _ _ fun i hi => hn i (Finset.mem_Ioo.mp hi).1
  have k := residual (K := J \ S) d hit (by grind) hs
  have gap' : ∀ a ∈ J \ S, ∀ b ∈ J \ S, a < b → a + H ≤ b := by
    rintro a ⟨ja, sa⟩ b ⟨jb, -⟩ lt
    by_contra! small
    apply sa
    apply mem_iUnion₂_of_mem (show b-a ∈ Finset.Ioo 0 H from
      Finset.mem_Ioo.mpr (by omega))
    exact ⟨ja, (show a + (b-a) = b by omega).symm ▸ jb⟩
  obtain ⟨l, ⟨u, hu⟩, hl⟩ := (k.and_eventually (eventually_gt_atTop H)).exists
  rw [div_lt_iff₀ (half_pos d)] at hH
  have hl' : (H : ℝ) < l := by exact_mod_cast hl
  linarith [spaced H gap' l u,
    mul_le_mul_of_nonneg_right hH.le (Nat.cast_nonneg l),
    mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg H)]

private theorem thick_progression {m : ℕ} (hm : 0 < m) (a : ZMod m)
    (h : ∀ᶠ n : ℕ in atTop, (n : ZMod m) = a → n ∈ J) : Thick J := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let u := N*m + a.val
  have un : N ≤ u := (Nat.le_mul_of_pos_right _ hm).trans (Nat.le_add_right ..)
  refine ⟨1/(2*m), by positivity, frequently_atTop.2 fun b => ?_⟩
  let k := b + 1
  refine ⟨k*m, (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hm), u, ?_⟩
  have : (Ioc 0 (0+k)).ncard ≤ (J ∩ Ioc u (u+k*m)).ncard := by
    refine ncard_le_ncard_of_injOn (fun i => u + i*m) ?_ ?_ ((finite_Ioc ..).inter_of_right _)
    · rw [zero_add]
      rintro i ⟨lo, hi⟩
      refine ⟨hN _ (un.trans (Nat.le_add_right ..)) ?_,
        Nat.lt_add_of_pos_right (Nat.mul_pos lo hm), ?_⟩
      · simp [u]
      · gcongr
    · exact fun i _ j _ e => Nat.eq_of_mul_eq_mul_right hm (Nat.add_left_cancel e)
  rw [size] at this
  apply lt_of_lt_of_le _ (Nat.cast_le.mpr this)
  push_cast
  have : 0 < (k : ℝ) := by unfold k; positivity
  field_simp
  norm_num

private theorem lift_enlarge {d m : ℕ} (div : d ∣ m) (hm : 0 < m)
    (A : Set (ZMod d)) (h : ∀ᶠ n : ℕ in atTop, (n : ZMod d) ∈ A → n ∈ J) (rat : Prop) :
    ZMod.castHom div (ZMod d) ⁻¹' enlarge rat A ⊆ enlarge rat (classes J m) := by
  have : NeZero m := ⟨hm.ne'⟩
  let f := ZMod.castHom div (ZMod d)
  have mem (x : ZMod m) (hx : f x ∈ A) : x ∈ classes J m := by
    apply thick_progression hm x
    filter_upwards [h] with n hn e
    exact ⟨hn (by rwa [← map_natCast f, e]), e⟩
  rintro x (hx|hx|⟨r, b, hb, u, e⟩)
  · exact Or.inl (mem x hx)
  · exact Or.inr (Or.inl (mem (-x) (by rw [map_neg]; exact hx)))
  · obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective div u
    refine Or.inr (Or.inr ⟨r, (↑v⁻¹ : ZMod m) * x, mem _ ?_, v, by simp⟩)
    change f x = f v * b at e
    rw [map_mul, e, ← mul_assoc, ← map_mul]
    simpa

private theorem preimage_count {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (div : d ∣ k*d) (A : Set (ZMod d)) :
    A.ncard * k ≤ (ZMod.castHom div (ZMod d) ⁻¹' A).ncard := by
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero (k*d) := ⟨(Nat.mul_pos hk hd).ne'⟩
  let g (x : ZMod d) (i : ℕ) : ZMod (k*d) := (↑(i*d + x.val) : ZMod (k*d))
  let f := ZMod.castHom div (ZMod d)
  have fg x i : f (g x i) = x := by
    unfold g
    rw [map_natCast]
    simp
  have val x i (hi : i < k) : (g x i).val = i*d + x.val := by
    apply ZMod.val_natCast_of_lt
    calc i*d + x.val < i*d + d := Nat.add_lt_add_left (ZMod.val_lt x) _
         _ = (i+1)*d := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ hi
  have size' : (A ×ˢ Iio k).ncard = A.ncard * k := by rw [ncard_prod, iio]
  rw [← size']
  refine ncard_le_ncard_of_injOn (Function.uncurry g) ?_ ?_
  · rintro ⟨x, i⟩ ⟨hx, -⟩
    show f (g x i) ∈ A
    rwa [fg]
  · rintro ⟨x, i⟩ ⟨-, hi⟩ ⟨y, j⟩ ⟨-, hj⟩ (e : g x i = g y j)
    have : x = y := by rw [← fg x i, e, fg]
    subst y
    have := congrArg ZMod.val e
    rw [val _ _ hi, val _ _ hj] at this
    congr 1
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel this)

theorem periodic (rat : Prop) (J : Set ℕ) (d : ℕ) (A : Set (ZMod d))
    (hd : 0 < d) (h : ∀ᶠ n : ℕ in atTop, (n : ZMod d) ∈ A → n ∈ J) :
    Wide rat J ((enlarge rat A).ncard / (d : ℝ)) := by
  intro k hk
  have hm := Nat.mul_pos hk hd
  have : NeZero (k*d) := ⟨hm.ne'⟩
  refine ⟨k*d, hm, dvd_mul_right _ _, ?_⟩
  have div := dvd_mul_left d k
  have lower := (preimage_count hd hk div (enlarge rat A)).trans
    (ncard_le_ncard (lift_enlarge div hm A h rat))
  apply le_trans _ (Nat.cast_le.mpr lower)
  push_cast
  apply le_of_eq
  field_simp

/-- Eliminate all other exponentials. Block overlaps allow consecutive
eliminations even when the original set has only upper Banach density. -/
theorem isolate {ι : Type*} (hj : Thick J) (s : Finset ι) (d y : ℂ) (a f : ι → ℂ)
    (hy : ‖y‖ = 1)
    (sep : ∀ i ∈ s, ∀ h : ℕ, 0 < h → y^h ≠ f i ^ h)
    (ht : Tendsto (fun n => d * y^n + ∑ i ∈ s, a i * f i ^ n)
      (atTop ⊓ 𝓟 J) (𝓝 0)) :
    d = 0 := by
  classical
  induction s using Finset.induction generalizing J d a with
  | empty =>
    have := hj.neBot
    apply norm_eq_zero.mp
    apply tendsto_nhds_unique (f := fun _ => ‖d‖) (l := atTop ⊓ 𝓟 J) tendsto_const_nhds
    simpa [norm_mul, norm_pow, hy] using ht.norm
  | @insert i s hi ih =>
    obtain ⟨h, hp, hk⟩ := hj.overlap
    let l := atTop ⊓ 𝓟 {n | n ∈ J ∧ n+h ∈ J}
    have le : l ≤ atTop ⊓ 𝓟 J := inf_le_inf_left _ (principal_mono.mpr fun _ h => h.1)
    have shift : Tendsto (· + h) l (atTop ⊓ 𝓟 J) := by
      refine (tendsto_add_atTop_nat h).inf ?_
      rw [tendsto_principal]
      exact fun _ h => h.2
    have t := (ht.comp shift).sub ((ht.mono_left le).mul_const (f i ^ h))
    rw [zero_mul, sub_self] at t
    have sn := sep i (Finset.mem_insert_self ..) h hp
    refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr sn)
    apply ih hk _ (fun j => a j * (f j ^ h - f i ^ h))
      (fun j hj => sep j (Finset.mem_insert_of_mem hj))
    refine t.congr fun n => ?_
    have sum : (∑ j ∈ s, a j * (f j ^ h - f i ^ h) * f j ^ n) =
        (∑ j ∈ s, a j * f j ^ (n+h)) - (∑ j ∈ s, a j * f j ^ n) * f i ^ h := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [pow_add]; ring
    simp only [Function.comp_apply, Finset.sum_insert hi, sum, pow_add]
    ring

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor
