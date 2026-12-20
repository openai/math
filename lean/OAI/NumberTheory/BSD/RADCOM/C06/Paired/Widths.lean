module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Play
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic

/-!
# Paired widths

Block support arithmetic and the closed fit domain. Spectator
widths will be separate from active widths; combining them is
addition on disjoint support.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired

open SF HMat

variable {p r : Finset Pos} {A B : HMat ℕ} {x : Pos} {a b : ℚ}

section Axes

lemma marks_eq (p) : marks p = yAxes p ∪ zAxes p :=
  Finset.union_comm ..

lemma yAxes_subset : yAxes p ⊆ marks p := Finset.subset_union_right
lemma zAxes_subset : zAxes p ⊆ marks p := Finset.subset_union_left

@[simp] lemma b_mem_yAxes : x.b ∈ yAxes p ↔ x ∈ p := by simp [yAxes]
@[simp] lemma a_mem_zAxes : x.a ∈ zAxes p ↔ x ∈ p := by simp [zAxes]

@[simp] lemma a_notMem_yAxes : x.a ∉ yAxes p := by simp [yAxes]
@[simp] lemma b_notMem_zAxes : x.b ∉ zAxes p := by simp [zAxes]

@[simp] lemma card_yAxes (p) : (yAxes p).card = p.card :=
  Finset.card_image_of_injective _ Pos.b_injective

@[simp] lemma card_zAxes (p) : (zAxes p).card = p.card :=
  Finset.card_image_of_injective _ Pos.a_injective

@[simp] lemma axes_disjoint (p r) : Disjoint (yAxes p) (zAxes r) := by
  rw [Finset.disjoint_left]
  intro i hi
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
  exact b_notMem_zAxes

lemma yAxes_mono (h : p ⊆ r) : yAxes p ⊆ yAxes r := Finset.image_subset_image h
lemma zAxes_mono (h : p ⊆ r) : zAxes p ⊆ zAxes r := Finset.image_subset_image h

@[simp] lemma yAxes_union (p r) : yAxes (p ∪ r) = yAxes p ∪ yAxes r :=
  Finset.image_union ..

@[simp] lemma zAxes_union (p r) : zAxes (p ∪ r) = zAxes p ∪ zAxes r :=
  Finset.image_union ..

lemma yAxes_disjoint (d : Disjoint p r) : Disjoint (yAxes p) (yAxes r) :=
  Disjoint.mono yAxes_subset yAxes_subset (disjoint_marks d)

lemma zAxes_disjoint (d : Disjoint p r) : Disjoint (zAxes p) (zAxes r) :=
  Disjoint.mono zAxes_subset zAxes_subset (disjoint_marks d)

end Axes

section Disjoint

lemma b_diag_zero (d : Disjoint p r) (ha : A.On (marks p)) (hx : x ∈ r) :
    A.diagonal x.b = 0 :=
  ha.diagonal_eq_zero (fun h => Finset.disjoint_left.mp d (b_mem_marks.mp h) hx)

lemma a_diag_zero (d : Disjoint p r) (ha : A.On (marks p)) (hx : x ∈ r) :
    A.diagonal x.a = 0 :=
  ha.diagonal_eq_zero (fun h => Finset.disjoint_left.mp d (a_mem_marks.mp h) hx)

lemma weight_add_left (d : Disjoint p r) (ha : A.On (marks p)) (B) :
    weight r (A+B) = weight r B := by
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [diagonal_add, diagonal_add, b_diag_zero d ha hx, a_diag_zero d ha hx,
    zero_add, zero_add]

lemma weight_union (d : Disjoint p r) (A) :
    weight (p ∪ r) A = weight p A * weight r A :=
  Finset.prod_union d

lemma weight_add_union (ha : A.On (marks p)) (hb : B.On (marks r)) (d : Disjoint p r) :
    weight (p ∪ r) (A+B) = weight p A * weight r B := by
  rw [weight_union d, weight_add_left d ha, add_comm A, weight_add_left d.symm hb]

lemma Full.add_left (h : Full r B) (ha : A.On (marks p)) (d : Disjoint p r) :
    Full r (A+B) := by
  intro x hx
  rw [diagonal_add, diagonal_add, b_diag_zero d ha hx, a_diag_zero d ha hx,
    zero_add, zero_add]
  exact h x hx

lemma Full.add_union (fa : Full p A) (fb : Full r B)
    (ha : A.On (marks p)) (hb : B.On (marks r)) (d : Disjoint p r) :
    Full (p ∪ r) (A+B) := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · rw [add_comm A]
    exact fa.add_left hb d.symm x h
  · exact fb.add_left ha d x h

lemma Fit.add_union (ha : Fit p A) (hb : Fit r B) (d : Disjoint p r) :
    Fit (p ∪ r) (A+B) := by
  refine ⟨by rw [marks_union]; exact ha.toDP.add_union hb.toDP, ?_⟩
  intro x hx
  rw [diagonal_add, diagonal_add]
  rcases Finset.mem_union.mp hx with h | h
  · rw [b_diag_zero d.symm hb.on h, a_diag_zero d.symm hb.on h, add_zero, add_zero]
    exact ha.bal _ h
  · rw [b_diag_zero d ha.on h, a_diag_zero d ha.on h, zero_add, zero_add]
    exact hb.bal _ h

end Disjoint

lemma Fit.weight_pos (h : Fit p A) : 0 < weight p A :=
  Finset.prod_pos fun _ hx =>
    add_pos (h.pos (b_mem_marks.mpr hx)) (h.pos (a_mem_marks.mpr hx))

lemma Full.weight_eq (h : Full p A) : weight p A = volume p A :=
  Finset.prod_congr rfl h

lemma Fit.mem (h : Fit p A) : A ∈ arena p :=
  ⟨h.width, A, h, le_rfl⟩

lemma arena_upper (p) : Upper (marks p) (arena p) where
  width h := h.1
  upper h hw hle := by
    obtain ⟨D,hd,hle'⟩ := h.2
    exact ⟨hw, D, hd, hle'.trans hle⟩

private lemma sum_le_mul {α : Type} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {a b : α} (ha : 2 ≤ a) (hb : 2 ≤ b) : a + b ≤ a * b := by
  nlinarith only [ha,hb]

lemma fit_of_two (h : A.DP (marks p)) (hle : ∀ i ∈ marks p, 2 ≤ A.diagonal i) :
    Fit p A :=
  ⟨h, fun _ hx => sum_le_mul (hle _ (b_mem_marks.mpr hx)) (hle _ (a_mem_marks.mpr hx))⟩

lemma fit_of_high (h : A ∈ high p) (hd : A.Diagonal) : Fit p A := by
  refine fit_of_two ⟨high_pd h, hd⟩ ?_
  intro i hi
  have hle := diagonal_mono (le_of_high h) i
  rw [diagonal_rat_smul, diagonal_diagId, ite_eq_left hi, mul_one] at hle
  exact le_trans (by norm_num) hle

section Band

lemma diagonal_band_b (hx : x ∈ p) (a b) :
    (band p a b).diagonal x.b = a := by
  simp [band, diagonal_rat_smul, diagonal_diagId, hx]

lemma diagonal_band_a (hx : x ∈ p) (a b) :
    (band p a b).diagonal x.a = b := by
  simp [band, diagonal_rat_smul, diagonal_diagId, hx]

lemma weight_band (p a b) :
    weight p (band p a b) = ((a:ℝ) + b)^p.card := by
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl fun x hx => by rw [diagonal_band_b hx, diagonal_band_a hx]

lemma band_same (p a) : band p a a = a • diagId (marks p) := by
  rw [band, marks_eq, diagId_union (axes_disjoint ..), smul_add]

lemma band_width (p a b) : (band p a b).Width (marks p) :=
  (((Width.diagId _).rat_smul a).mono yAxes_subset).add
    (((Width.diagId _).rat_smul b).mono zAxes_subset)

lemma band_dp (p) (ha : 0 < a) (hb : 0 < b) : (band p a b).DP (marks p) := by
  rw [marks_eq]
  exact ((DP.diagId _).rat_smul ha).add_union ((DP.diagId _).rat_smul hb)

lemma band_fit (p) (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ a * b) :
    Fit p (band p a b) := by
  refine ⟨band_dp p ha hb, fun x hx => ?_⟩
  rw [diagonal_band_b hx, diagonal_band_a hx]
  exact_mod_cast hab

lemma band_fit_two (p) (ha : 2 ≤ a) (hb : 2 ≤ b) : Fit p (band p a b) :=
  band_fit p (zero_lt_two.trans_le ha) (zero_lt_two.trans_le hb) (sum_le_mul ha hb)

lemma band_full (p) (hab : a + b = a * b) : Full p (band p a b) := by
  intro x hx
  rw [diagonal_band_b hx, diagonal_band_a hx]
  exact_mod_cast hab

lemma band_mono (p) {a' b'} (ha : a ≤ a') (hb : b ≤ b') :
    band p a b ≤ band p a' b' :=
  add_le_add (smul_le_smul_of_nonneg_right ha (diagId_nonneg _))
    (smul_le_smul_of_nonneg_right hb (diagId_nonneg _))

lemma band_union (d : Disjoint p r) (a b) :
    band (p ∪ r) a b = band p a b + band r a b := by
  unfold band
  rw [yAxes_union, zAxes_union, diagId_union (yAxes_disjoint d), diagId_union (zAxes_disjoint d),
    smul_add, smul_add, add_add_add_comm]

@[simp] lemma band_empty (a b) : band ∅ a b = 0 := by simp [band, yAxes, zAxes]

lemma band_add (p a a' b b') :
    band p (a + a') (b + b') = band p a b + band p a' b' := by
  unfold band
  rw [add_smul, add_smul, add_add_add_comm]

lemma high_subset_arena (p) : high p ⊆ arena p := by
  intro A ha
  have hb := band_fit_two p (by norm_num : (2:ℚ) ≤ 100) (by norm_num : (2:ℚ) ≤ 100)
  rw [band_same] at hb
  exact (arena_upper _).upper hb.mem (high_pd ha).width (le_of_high ha)

end Band

namespace Pin

variable (σ : Pin p)

lemma x_mem : σ.x ∈ p := σ.sw.left
lemma y_mem : σ.y ∈ p := σ.sw.right

lemma pair_subset : σ.pair ⊆ p :=
  Finset.insert_subset σ.x_mem (Finset.singleton_subset_iff.mpr σ.y_mem)

lemma card_pair : σ.pair.card = 2 := by simp [pair, σ.ne]

lemma rest_subset : σ.rest ⊆ p := Finset.sdiff_subset

lemma disjoint : Disjoint σ.pair σ.rest := Finset.disjoint_sdiff

lemma union : σ.pair ∪ σ.rest = p :=
  Finset.union_sdiff_of_subset σ.pair_subset

lemma card_split : p.card = 2 + σ.rest.card := by
  have h := Finset.card_union_of_disjoint σ.disjoint
  rwa [σ.union, σ.card_pair] at h

lemma fit_add (ha : Fit σ.pair A) (hb : Fit σ.rest B) : Fit p (A+B) :=
  σ.union ▸ ha.add_union hb σ.disjoint

lemma split_band (a b) :
    band p a b = band σ.pair a b + band σ.rest a b := by
  rw [← band_union σ.disjoint, σ.union]

lemma pair_sw : Sw σ.pair σ.x σ.y :=
  ⟨by simp [pair], by simp [pair], σ.sw.kind⟩

lemma fit_probe (h : Fit σ.rest A) : Fit p (σ.probe A) :=
  σ.fit_add (band_fit_two _ (by unfold wide copies; norm_num) (by norm_num)) h

end Pin
end OAI.NumberTheory.BSD.RADCOM.Paired
