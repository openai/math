module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Bin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PoolMatch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Blocks

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pools
import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds

/-!
# Aligned slit ideals: depth inclusion

Inside an increment, a contact bound on **pools** controls exactly
the pooled branch elements (by passage to the corresponding subfield).
Compare two words made of these elements with a common prefix. Each
source element meets each target element modulo a known depth. Thus a
surplus of target factors gives membership modulo the depth times the
surplus. This works with arbitrary other factors present as prefix,
and despite the rounding errors (strict depth bound here).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open ArithmeticGeometry.Langlands

open First Digit

variable {F : GField} {p : Nat.Primes}
  (σ : F →+* Cp p) (u : ℝ) (n : ℕ)
  {x y a : ℝ} {s : Set F.G}

/-- Word at a scale. -/
@[expose] noncomputable def glyph (f : Profile F.G) :=
  word σ (rollN f p u n)

lemma slotIdeal_eq (f : Profile F.G) (H : ℝ) :
    slotIdeal σ f 0 H n u =
      boxSlice p (glyph σ u n.factorial f) (roundDepth p n.factorial H u) := by
  simp [slotIdeal,glyph]

lemma glyph_mono {f g : Profile F.G} (h : f ≤ g) :
    glyph σ u n f ∣ glyph σ u n g :=
  word_dvd σ (rollN_mono _ _ _ h)

lemma glyph_add (f g : Profile F.G) :
    glyph σ u n (f + g) ∣ glyph σ u n f * glyph σ u n g := by
  unfold glyph
  rw [← word_add]
  refine word_dvd _ (fun z => ?_)
  simp only [Finsupp.add_apply, rollN_apply, Profile.roll_add, mul_add]
  exact Nat.ceil_add_le ..

lemma glyph_empty (he : hits p u x y = ∅) (ha : 0 ≤ a) (f : Profile F.G) :
    glyph σ u n (f + .colored x y s a) ∣ glyph σ u n f := by
  refine (glyph_add ..).trans ?_
  unfold glyph
  rw [word_bar _ _ _ _ _ ha,he,Finset.prod_empty,mul_one]

lemma glyph_upper (hw : y - x ≤ logP p) {k : ℤ} (hk : k ∈ hits p u x y)
    (ha : 0 ≤ a) (f : Profile F.G) :
    glyph σ u n (f + .colored x y s a) ∣ glyph σ u n f * bud σ k s ^ ⌈n*a⌉₊ := by
  refine (glyph_add ..).trans ?_
  unfold glyph
  rw [word_bar _ _ _ _ _ ha,
    hit_only hw hk,Finset.prod_singleton]

private lemma ceil_lo {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ⌈x⌉₊ + (⌈y⌉₊ - 1) ≤ ⌈x+y⌉₊ := by
  have h₁ := Nat.ceil_mono (le_add_of_nonneg_right hy (a := x))
  have h₂ : ⌈x⌉₊ + ⌈y⌉₊ < ⌈x+y⌉₊ + 2 := by
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    linarith [Nat.ceil_lt_add_one hx, Nat.ceil_lt_add_one hy, Nat.le_ceil (x+y)]
  omega

lemma glyph_lower (hw : y - x ≤ logP p) {k : ℤ} (hk : k ∈ hits p u x y)
    (ha : 0 ≤ a) (f : Profile F.G) :
    glyph σ u n f * bud σ k s ^ (⌈n*a⌉₊ - 1) ∣ glyph σ u n (f + .colored x y s a) := by
  unfold glyph
  rw [← word_layer, ← word_add]
  let g : Profile F.G := .colored x y s a
  have e : rollN g p u n = layer k s ⌈n*a⌉₊ := by
    unfold g
    rw [ rollN_bar _ _ _ _ _ ha,hit_only hw hk, Finset.sum_singleton]
  apply word_dvd
  rintro ⟨j,z⟩
  have e' : layer k s (⌈n*a⌉₊ - 1) (j,z) = rollN g p u n (j,z) - 1 := by
    classical
    rw [e,layer_apply,layer_apply]
    unfold Set.indicator
    split_ifs <;> rfl
  simp only [Finsupp.add_apply,e',rollN_apply, Profile.roll_add,mul_add]
  exact ceil_lo (mul_nonneg (Nat.cast_nonneg _) (f.roll_nonneg ..))
    (mul_nonneg (Nat.cast_nonneg _) (g.roll_nonneg ..))

variable {S : Subgroup F.G} {A : Finset F.G}

lemma bud_pool (i : ℤ) (g : F.G) :
    bud σ i (pool S g) = poolSeed σ S i g := by
  classical
  let := Fintype.ofFinite (pool S g)
  rw [poolSeed_eq, bud]
  refine (Finset.prod_bij (fun h _ => h.val) (fun h _ => by simp)
    (fun _ _ _ _ e => Subtype.ext e) (fun h hh => ?_) (fun _ _ => rfl)).symm
  simp only [Set.Finite.mem_toFinset] at hh
  exact ⟨⟨h,hh⟩, Finset.mem_univ _, rfl⟩

lemma bud_pools (hA : PoolReps S A) (i : ℤ) :
    bud σ i (pools S A) = ∏ g ∈ A, bud σ i (pool S g) := by
  classical
  unfold bud
  rw [← Finset.prod_biUnion]
  · congr 1
    ext
    simp [pools]
  intro g hg h hh ne
  apply Finset.disjoint_left.mpr
  simp only [Set.Finite.mem_toFinset]
  intro z hg' hh'
  refine ne (hA.2 g hg h hh ?_)
  rw [← pool_eq hh', pool_eq hg']
  simp [pool]

private lemma bundle (hA : PoolReps S A) (i : ℤ) (d : ℕ) :
    ∃ L : List (AinfOrder p F), L.length = d * A.card ∧
      L.prod = bud σ i (pools S A) ^ d ∧
      ∀ x ∈ L, ∃ g ∈ A, x = bud σ i (pool S g) := by
  refine ⟨(List.replicate d (A.toList.map fun g => bud σ i (pool S g))).flatten, ?_, ?_, ?_⟩
  · simp [List.length_flatten]
  · simp [List.prod_flatten, bud_pools _ hA]
  · intro x hx
    obtain ⟨_,h₁,h₂⟩ := List.mem_flatten.mp hx
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp h₁
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h₂
    exact ⟨g, Finset.mem_toList.mp hg, rfl⟩

lemma common_prefix {T : Type*} [CommRing T] [Algebra (AinfC p) T] {x y : T} {r : ℚ}
    (h : y ∈ boxSlice p x r) (z : T) :
    boxSlice p (z * y) r ≤ boxSlice p (z * x) r := by
  refine (boxPair_le _).mpr ⟨?_, boxPair_right _ _⟩
  let I := Submodule.comap (LinearMap.mulLeft T z) (boxSlice p (z*x) r)
  have le : boxSlice p x r ≤ I := (boxPair_le _).mpr ⟨boxPair_left (z*x) _,
    Ideal.mul_mem_left _ z (boxPair_right _ _)⟩
  exact le h

variable {B : Finset F.G} {j i : ℤ} {k : ℝ}
  {v : FinPlace F} {σ : F →+* Cp p} [BoxBranchAPI]

private lemma mouths (hp : PlaceNorm v σ)
    (hA : PoolReps S A) (hB : PoolReps S B)
    (hc : ∀ g ∈ A, ∀ h ∈ B,
      (j ≠ 0 ∨ g ∉ pool S h) → k ≤ poolCoeff (coeff v) S j g h)
    (hk : 0 ≤ k) (l m : ℕ) (d : ℚ)
    (hd : (d:ℝ) * logP p ≤ (m * B.card - l * A.card : ℝ) * ((p.val:ℝ)^i * k)) :
    bud σ (i+j) (pools S B) ^ m ∈ boxSlice p (bud σ i (pools S A) ^ l) d := by
  obtain ⟨L,lenL,eqL,hL⟩ := bundle σ hA i l
  obtain ⟨M,lenM,eqM,hM⟩ := bundle σ hB (i+j) m
  rw [← eqM, ← eqL]
  rcases le_or_gt d 0 with h|h
  · rw [boxSlice_of_nonpos _ _ h]
    trivial
  have pp : 0 ≤ (p.val:ℝ)^i := by positivity
  let b : ℚ := M.length - (L.length : ℚ)
  have hbcast : (b:ℝ) = m * B.card - l * A.card := by simp [b,lenL,lenM]
  rw [← hbcast] at hd
  have hb' := pos_of_mul_pos_left ((mul_pos (Rat.cast_pos.mpr h)
    (logP_pos p)).trans_le hd) (mul_nonneg pp hk)
  have hb := Rat.cast_pos.mp hb'
  refine boxPair_lower L M (div_nonneg h.le hb.le) ?_ ?_
  · intro x hx y hy
    obtain ⟨g,hg,rfl⟩ := hL x hx
    obtain ⟨t,ht,rfl⟩ := hM y hy
    by_cases ne : j ≠ 0 ∨ g ∉ pool S t
    · obtain ⟨r,hr,e⟩ := pooled (i:=i) hp ne
      rw [bud_pool,bud_pool]
      apply hr.mem_of_le
      rw [div_le_iff₀' hb, ← Rat.cast_le (K:=ℝ), Rat.cast_mul,
        ← mul_le_mul_iff_left₀ (logP_pos p), mul_assoc]
      rw [show (_:ℝ) * logP p = _ from e]
      exact hd.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hc g hg t ht ne) pp) hb'.le)
    push Not at ne
    rw [ne.1, add_zero,pool_eq ne.2]
    exact boxPair_left _ _
  · rw [add_sub_right_comm,add_mul, mul_div_cancel₀ _ hb.ne']
    exact le_add_of_nonneg_right (by positivity)

theorem sees_blocks (hp : PlaceNorm v σ) (o : OrdFrame) (f : Profile F.G)
    (hA : PoolReps S A) (hB : PoolReps S B)
    (hc : ∀ g ∈ A, ∀ h ∈ B,
      (j ≠ 0 ∨ g ∉ pool S h) → k ≤ poolCoeff (coeff v) S j g h)
    (hk : 0 ≤ k) {b H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : y - x ≤ logP p)
    (hH : H < (b * B.card - a * A.card) * (Real.exp x * k)) :
    Sees o σ (f + .colored x y (pools S A) a)
      (f + .colored (x + j * logP p) (y + j * logP p) (pools S B) b) H := by
  have hl := logP_pos p
  have t := ((((o.trend_ceil p hb).sub (o.trend_const p 1)).right B.card).sub
    ((o.trend_ceil p ha).right A.card)).right (Real.exp x * k / logP p)
  rw [sub_zero, mul_right_comm b, mul_right_comm a, ← sub_mul, mul_assoc,
    mul_div_cancel₀ _ hl.ne'] at t
  filter_upwards [t.depth_lt hH] with n hn u
  rw [slotIdeal_eq, slotIdeal_eq]
  rcases le_or_gt (roundDepth p n.factorial H u) 0 with hd|hd
  · rw [boxSlice_of_nonpos _ _ hd, boxSlice_of_nonpos _ _ hd]
  rcases (hits p u x y).eq_empty_or_nonempty with he|⟨i,hi⟩
  · exact slice_anti ((glyph_empty σ u _ he ha _).trans
      (glyph_mono σ u _ (le_add_of_nonneg_right (fun _ => Profile.nonneg ..)))) le_rfl
  refine (slice_anti (glyph_lower σ u _ (by simpa using hw) ((mem_hits_add (j:=j)).mpr hi) hb f) le_rfl).trans ?_
  refine le_trans ?_ (slice_anti (glyph_upper σ u _ hw hi ha f) le_rfl)
  apply common_prefix
  apply mouths hp hA hB hc hk
  apply le_of_mul_le_mul_left _ (Real.exp_pos u)
  specialize hn u
  rw [← mul_div_assoc,lt_div_iff₀ hl] at hn
  rw [← mul_assoc, mul_left_comm (Real.exp u) (_ - _)]
  refine hn.le.trans ?_
  have hp' := (mul_pos (mul_pos (Real.exp_pos u)
    (Rat.cast_pos.mpr hd)) hl).trans hn
  have pos := pos_of_mul_pos_left hp' (by positivity)
  refine (mul_le_mul_of_nonneg_left ?_ pos.le).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  swap
  · gcongr
    rw [sub_le_iff_le_add]
    norm_cast
    omega
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hits_pow hi).1.le hk

theorem sees_single (hp : PlaceNorm v σ) (o : OrdFrame) (f : Profile F.G)
    {g h : F.G} {b H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : y - x ≤ logP p)
    (hH : H < (b-a) * (Real.exp x * coeff v j g h)) :
    Sees o σ (f + .colored x y {g} a)
      (f + .colored (x + j * logP p) (y + j * logP p) {h} b) H := by
  have hr (g : F.G) : PoolReps ⊥ {g} := by simp [PoolReps]
  simpa [pools,pool_bot] using sees_blocks (j:=j) (H:=H) hp o f (hr g) (hr h)
    (by simp [poolCoeff_bot]) (coeff_nonneg v j g h) ha hb hw (by simpa using hH)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
