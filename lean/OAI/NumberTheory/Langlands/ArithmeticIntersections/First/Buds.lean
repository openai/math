module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Word
public import OAI.NumberTheory.Langlands.RectangularProfile
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
public import OAI.ArithmeticGeometry.Langlands.TwoGeneratorIdeals

/-!
# Roll of a bar; layer of a roll

At any radius u, `hits` indexes the layers active in a bar.
-/

@[expose] public section

open OAI.ArithmeticGeometry.Langlands

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Digit Multiplicative

section
variable (p : ℕ) [Fact p.Prime] (u : ℝ)

def hits (x y : ℝ) : Finset ℤ :=
  Finset.Ioc ⌊(x-u)/logP p⌋ ⌊(y-u)/logP p⌋

variable {p u} {x y : ℝ}

theorem mem_hits {k} :
    k ∈ hits p u x y ↔ u + k * logP p ∈ Set.Ioc x y := by
  rw [hits, Finset.mem_Ioc, Int.floor_lt, Int.le_floor, div_lt_iff₀ (logP_pos p),
    le_div_iff₀ (logP_pos p)]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem mem_hits_add {k j : ℤ} :
    k + j ∈ hits p u (x + j * logP p) (y + j * logP p) ↔ k ∈ hits p u x y := by
  simp only [mem_hits, Set.mem_Ioc, Int.cast_add, add_mul, ← add_assoc,
    add_lt_add_iff_right, add_le_add_iff_right]

theorem exp_period (k : ℤ) :
    Real.exp (u + k * logP p) = Real.exp u * (p : ℝ)^k := by
  rw [Real.exp_add, logP, ← Real.log_zpow, Real.exp_log]
  exact zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem hits_pow {k} (h : k ∈ hits p u x y) :
    Real.exp u * (p : ℝ)^k ∈ Set.Ioc (Real.exp x) (Real.exp y) := by
  simpa [← exp_period] using mem_hits.mp h

theorem hits_card_le {N : ℕ} (h : y - x ≤ N * logP p) :
    (hits p u x y).card ≤ N := by
  have ha : (y-u)/logP p ≤ (x-u)/logP p + N := by
    apply (div_le_iff₀ (logP_pos p)).mpr
    rw [add_mul, div_mul_cancel₀ _ (logP_pos p).ne']
    linarith
  have := Int.floor_mono ha
  rw [Int.floor_add_natCast] at this
  rw [hits, Int.card_Ioc]
  omega

theorem hit_only (h : y - x ≤ logP p) {k} (hk : k ∈ hits p u x y) :
    hits p u x y = {k} :=
  (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hk)
    (by rw [Finset.card_singleton]; exact hits_card_le (by simpa using h))).symm

theorem hits_period : (hits p u x (x + logP p)).card = 1 := by
  have e : (x + logP p - u)/logP p = (x-u)/logP p + 1 := by
    field_simp [(logP_pos p).ne']
    ring
  rw [hits, Int.card_Ioc, e, Int.floor_add_one]
  omega

end

variable {F : GField}

/-- Layer at lag k, colors S. -/
def layer (k : ℤ) (S : Set F.G) (a : ℕ) : ℤ × F.G →₀ ℕ :=
  ∑ g ∈ S.toFinite.toFinset, Finsupp.single (k,g) a

theorem layer_apply (k : ℤ) (S : Set F.G) (a : ℕ) (j : ℤ) (g : F.G) :
    layer k S a (j,g) = (if k = j then S.indicator (fun _ => a) g else 0) := by
  classical
  simp [-Set.Finite.toFinset_ofPred, layer, Finsupp.single_apply, ite_and, Set.indicator]

@[simp] theorem layer_singleton (k : ℤ) (g : F.G) (a : ℕ) :
    layer k {g} a = Finsupp.single (k,g) a := by
  classical
  simp [-Set.Finite.toFinset_ofPred, layer]

theorem layer_add (k : ℤ) (S : Set F.G) (a b : ℕ) :
    layer k S (a+b) = layer k S a + layer k S b := by
  simp [layer, Finset.sum_add_distrib]

theorem layer_mono (k : ℤ) {S T : Set F.G} (h : S ⊆ T) {a b : ℕ} (hab : a ≤ b) :
    layer k S a ≤ layer k T b := by
  rintro ⟨j,g⟩
  rw [layer_apply, layer_apply]
  split
  · by_cases hg : g ∈ S
    · simpa [hg, h hg]
    simp [hg]
  · exact le_rfl

variable {p : ℕ} [Fact p.Prime]

theorem word_sum (ι : F →+* Cp p) {I : Type*} (s : Finset I) (m : I → ℤ × F.G →₀ ℕ) :
    word ι (∑ i ∈ s, m i) = ∏ i ∈ s, word ι (m i) := by
  classical
  induction s using Finset.induction_on <;> simp [*, word_add]

def bud (ι : F →+* Cp p) (k : ℤ) (S : Set F.G) : AinfOrder p F :=
  ∏ g ∈ S.toFinite.toFinset, seed ι (k,g)

@[simp] theorem bud_singleton (ι : F →+* Cp p) (k : ℤ) (g : F.G) :
    bud ι k {g} = seed ι (k,g) := by
  classical
  simp [-Set.Finite.toFinset_ofPred, bud]

theorem word_layer (ι : F →+* Cp p) (k : ℤ) (S : Set F.G) (a : ℕ) :
    word ι (layer k S a) = bud ι k S ^ a := by
  simp [layer, word_sum, bud, Finset.prod_pow]

variable (p) in
theorem rollN_bar (u x y : ℝ) (S : Set F.G) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    rollN (.colored x y S a) p u n =
      ∑ k ∈ hits p u x y, layer k S ⌈n*a⌉₊ := by
  classical
  refine Finsupp.ext ?_
  rintro ⟨k,g⟩
  simp only [rollN_apply, Profile.roll_apply, Profile.colored, Profile.coe_bar, Set.indicator,
    TimeGroup.mem_rect, toAdd_ofAdd, max_eq_left ha,
    Finsupp.finsetSum_apply, layer_apply, Finset.sum_ite_eq', mem_hits]
  split_ifs <;> simp_all

theorem word_bar (ι : F →+* Cp p) (u x y : ℝ) (S : Set F.G) {a : ℝ}
    (ha : 0 ≤ a) (n : ℕ) :
    word ι (rollN (.colored x y S a) p u n) =
      ∏ k ∈ hits p u x y, bud ι k S ^ ⌈n*a⌉₊ := by
  simp only [rollN_bar p u x y S ha, word_sum, word_layer]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

end

/-!
# Full layer
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Digit

section
variable {p : ℕ} [Fact p.Prime] {T : Type*} [CommRing T]

private theorem many (y z : T) (xs : Multiset T) (n : ℕ)
    (h : ∀ x ∈ xs, y ∈ boxPair x z) :
    y ^ (n + xs.card) ∈ boxPair xs.prod (z^n) := by
  induction xs using Multiset.induction_on generalizing n with
  | empty =>
    rw [Multiset.prod_zero, boxPair_one_left]
    trivial
  | @cons x xs ih =>
    obtain ⟨a,b,eq⟩ := mem_boxPair.mp (h x (Multiset.mem_cons_self ..))
    specialize ih (h := fun t ht => h t (Multiset.mem_cons_of_mem ht))
    rw [Multiset.card_cons, Multiset.prod_cons]
    induction n with
    | zero =>
      rw [pow_zero, boxPair_comm, boxPair_one_left]
      trivial
    | succ n ih' =>
      have e : y ^ (n + 1 + (xs.card + 1)) =
          a * (x * y^(n+1+xs.card)) + b * (z * y^(n+(xs.card+1))) := by
        rw [show n + (xs.card + 1) = n + 1 + xs.card by omega,
          ← mul_assoc, ← mul_assoc b, ← add_mul, eq, ← add_assoc, pow_succ']
      rw [e]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (boxPair_mul_mem x (ih (n+1))))
        (Ideal.mul_mem_left _ _ ?_)
      rw [boxPair_comm, pow_succ']
      rw [boxPair_comm] at ih'
      exact boxPair_mul_mem _ ih'

variable [Algebra (AinfC p) T]

theorem many_hits (y : T) (xs : Multiset T) (m l : ℕ) {r d : ℚ} (hr : 0 ≤ r)
    (h : ∀ x ∈ xs, y ∈ boxSlice p x r)
    (hl : xs.card ≤ l) (hd : d ≤ (m-l : ℚ) * r) :
    y ^ m ∈ boxSlice p xs.prod d := by
  by_cases ho : d ≤ 0
  · rw [boxSlice, boxPair_comm, boxScale, boxBracket_nonpos _ ho, map_one, boxPair_one_left]
    trivial
  have hm : l ≤ m := by
    have : 0 < ((m:ℚ)-l) := pos_of_mul_pos_left ((not_le.mp ho).trans_le hd) hr
    exact_mod_cast (sub_nonneg.mp this.le)
  let n := m - xs.card
  have h' : boxScale p T d ∣ boxScale p T r ^ n := by
    have hdn : d ≤ n * r := by
      apply hd.trans
      gcongr
      rw [show n = _ from rfl, Nat.cast_sub (hl.trans hm)]
      exact sub_le_sub_left (by exact_mod_cast hl) _
    simpa only [boxScale, boxBracket_nat_mul _ _ hr, map_pow] using
      map_dvd (algebraMap (AinfC p) T) (boxBracket_dvd p hdn)
  rw [show m = n + xs.card from (Nat.sub_add_cancel (hl.trans hm)).symm]
  exact boxPair_mono (dvd_refl _) h' (many y _ xs n h)

theorem power_hit (y x : T) (m l : ℕ) {r d : ℚ} (hr : 0 ≤ r)
    (h : y ∈ boxSlice p x r)
    (hd : d ≤ (m-l : ℚ) * r) :
    y ^ m ∈ boxSlice p (x^l) d := by
  simpa using many_hits y (Multiset.replicate l x) m l hr
    (fun _ hx => (Multiset.mem_replicate.mp hx).2.symm ▸ h) (by simp) hd

theorem slice_anti {x y : T} {r d : ℚ} (h : x ∣ y) (hd : d ≤ r) :
    boxSlice p y r ≤ boxSlice p x d :=
  boxPair_mono h (map_dvd _ (boxBracket_dvd p hd))

end

variable {F : GField} {p : ℕ} [Fact p.Prime] (ι : F →+* Cp p)

theorem readColor_bijective : Function.Bijective (readColor ι) := by
  constructor
  · intro g h he
    refine inv_injective (AlgEquiv.ext fun x => ι.injective ?_)
    exact DFunLike.congr_fun he x
  · intro σ
    let := ι.toAlgebra
    let f := σ.toRatAlgHom
    refine ⟨(f.restrictNormal' F)⁻¹, ?_⟩
    rw [readColor, inv_inv]
    ext x
    exact f.restrictNormal_commutes F x

variable [BoxBranchAPI]
local notation "T" => AinfOrder p F

theorem bud_univ (k : ℤ) : Associated (bud ι k Set.univ)
    ((p : T) - boxScale p T ((p : ℚ)^k)) := by
  let := Fintype.ofFinite F.G
  let e := Equiv.ofBijective _ (readColor_bijective ι)
  let := Fintype.ofEquiv _ e
  have h := BoxBranchAPI.product p F (-k)
  rw [← e.prod_comp, neg_neg] at h
  rw [bud, Set.Finite.toFinset_univ]
  exact h

theorem bud_univ_contact (k : ℤ) {r : ℚ} (h : r ≤ (p : ℚ)^k) :
    (p : T) ∈ boxSlice p (bud ι k Set.univ) r ∧
      bud ι k Set.univ ∈ boxSlice p (p : T) r := by
  constructor
  · apply slice_anti (bud_univ ι k).dvd h
    exact mem_boxPair.mpr ⟨1,1, by ring⟩
  · apply Ideal.mem_of_dvd _ (bud_univ ι k).symm.dvd
    apply slice_anti (dvd_refl _) h
    exact mem_boxPair.mpr ⟨1,-1, by ring⟩


theorem precision_word {X : Profile F.G} {x y h u : ℝ} {N : ℕ}
    (hh : 0 ≤ h) (hw : y - x ≤ N * logP p)
    (hX : X ≤ .slab x y h) (m n : ℕ) {d : ℚ}
    (hd : Real.exp u * d ≤ (m - N * (⌈n*h⌉₊:ℝ)) * Real.exp x) :
    (p : T)^m ∈ boxSlice p (word ι (rollN X p u n)) d := by
  by_cases ho : d ≤ 0
  · rw [boxSlice, boxPair_comm, boxScale, boxBracket_nonpos _ ho, map_one, boxPair_one_left]
    trivial
  apply slice_anti (word_dvd ι (rollN_mono _ _ _ hX)) le_rfl
  change _ ∈ boxSlice _ (word ι (rollN (.colored x y Set.univ h) _ _ _)) _
  rw [word_bar _ _ _ _ _ hh]
  let s := hits p u x y
  by_cases hs : ¬ s.Nonempty
  · rw [show hits _ _ _ _ = ∅ from Finset.not_nonempty_iff_eq_empty.mp hs, Finset.prod_empty, boxSlice, boxPair_one_left]
    trivial
  obtain ⟨k,hk,hmin⟩ := s.exists_min_image (fun k => (p : ℚ)^k) (not_not.mp hs)
  let b := ⌈n*h⌉₊
  let xs := s.val.map (fun j => bud ι j Set.univ)
  change _ ∈ boxSlice _ (s.prod (fun j => bud ι j Set.univ ^ b)) d
  rw [Finset.prod_pow]
  change _ ∈ boxSlice _ (xs.prod ^ b) d
  rw [← Multiset.prod_nsmul]
  have hp : 0 < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply many_hits _ _ _ (N*b) (zpow_nonneg hp.le k)
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_nsmul ha)
    exact (bud_univ_contact ι j (hmin _ hj)).1
  · simpa [xs, mul_comm] using Nat.mul_le_mul_left b (hits_card_le (u := u) hw)
  · have : 0 < (m - N * (b:ℝ)) :=
      pos_of_mul_pos_left ((mul_pos (Real.exp_pos _) (by exact_mod_cast (not_le.mp ho))).trans_le hd)
        (Real.exp_pos _).le
    have hdk := hd.trans (mul_le_mul_of_nonneg_left (hits_pow hk).1.le this.le)
    rw [mul_left_comm _ (Real.exp u)] at hdk
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact le_of_mul_le_mul_left hdk (Real.exp_pos _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
