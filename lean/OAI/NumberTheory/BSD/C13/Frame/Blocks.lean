module

public import OAI.NumberTheory.BSD.C13.Frame.Defs
public import OAI.NumberTheory.BSD.FParts

/-!
## Split blocks: algebraic identities

Also inclusions, partitions and paired markers. No positivity
or validity of widths is needed here.

Highlights:
* `S.ext_blocks` extensionality; simp rules for `S.mm`, etc.
* `S.shrink` split on a sub-scope; `S.join`.
* `Parts₂ R T S` partition; `R.Extends S K` for S extending
  R with extra markers K. APIs including `Extends.sub`,
  `Extends.parts`.
* `P.vol_coef`, `P.center_sum`, `P.center_change`,
  `P.conserved_of_update`.

-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.Split
variable {I J : Scope} (S : Split J) {W : Width} {x : MarkRow}

lemma not_u {i} (hi : i ∈ S.m) : i ∉ S.u :=
  Finset.disjoint_left.mp S.disjoint hi

lemma not_m {i} (hi : i ∈ S.u) : i ∉ S.m :=
  Finset.disjoint_left.mp S.disjoint.symm hi

/-! ### Width blocks -/

lemma block_apply (I W i j) :
    block I W i j = if i ∈ I ∧ j ∈ I then W i j else 0 :=
  FMat.restrict_apply ..

lemma mm_apply (W i j) :
    S.mm W i j = if i ∈ S.m ∧ j ∈ S.m then W i j else 0 :=
  block_apply ..

lemma uu_apply (W i j) :
    S.uu W i j = if i ∈ S.u ∧ j ∈ S.u then W i j else 0 :=
  block_apply ..

lemma block_supp (I W) : (block I W).In I :=
  FMat.In.restrict

lemma mm_supp (W) : (S.mm W).In S.m := block_supp ..
lemma uu_supp (W) : (S.uu W).In S.u := block_supp ..

lemma mu_supp (h : W.In J) : (S.mu W).In J := by
  rw [mu_def]
  exact (h.sub ((S.mm_supp W).mono S.m_sub)).sub ((S.uu_supp W).mono S.u_sub)

lemma block_eq (h : W.In I) : block I W = W := h.restrict_eq

lemma block_zero (h : W.In J) (disj : Disjoint I J) : block I W = 0 := by
  apply (block_supp ..).ext .zero
  intro i hi j hj
  simp [block_apply, hi, hj, h.1 (Finset.disjoint_left.mp disj hi)]

lemma mm_of_m (h : W.In S.m) : S.mm W = W := block_eq h
lemma uu_of_m (h : W.In S.m) : S.uu W = 0 := block_zero h S.disjoint.symm
lemma mm_of_u (h : W.In S.u) : S.mm W = 0 := block_zero h S.disjoint
lemma uu_of_u (h : W.In S.u) : S.uu W = W := block_eq h

lemma mu_of_m (h : W.In S.m) : S.mu W = 0 := by
  simp [mu_def, S.mm_of_m h, S.uu_of_m h]

lemma mu_of_u (h : W.In S.u) : S.mu W = 0 := by
  simp [mu_def, S.mm_of_u h, S.uu_of_u h]

@[simp] lemma mm_mm (W) : S.mm (S.mm W) = S.mm W := S.mm_of_m (S.mm_supp W)
@[simp] lemma mm_uu (W) : S.mm (S.uu W) = 0 := S.mm_of_u (S.uu_supp W)
@[simp] lemma uu_mm (W) : S.uu (S.mm W) = 0 := S.uu_of_m (S.mm_supp W)
@[simp] lemma uu_uu (W) : S.uu (S.uu W) = S.uu W := S.uu_of_u (S.uu_supp W)
@[simp] lemma mu_mm (W) : S.mu (S.mm W) = 0 := S.mu_of_m (S.mm_supp W)
@[simp] lemma mu_uu (W) : S.mu (S.uu W) = 0 := S.mu_of_u (S.uu_supp W)

@[simp] lemma mm_mu (W) : S.mm (S.mu W) = 0 := by simp [mu_def]
@[simp] lemma uu_mu (W) : S.uu (S.mu W) = 0 := by simp [mu_def]
@[simp] lemma mu_mu (W) : S.mu (S.mu W) = S.mu W := by rw [mu_def]; simp

lemma parts (W) : S.mm W + S.mu W + S.uu W = W := by rw [mu_def]; abel

lemma ext_blocks {X Y} (hm : S.mm X = S.mm Y)
    (hd : S.mu X = S.mu Y) (hu : S.uu X = S.uu Y) : X = Y := by
  rw [← S.parts X, hm, hd, hu, S.parts]

lemma scale_of_m (h : W.In S.m) (t) : S.scale t W = W := by
  simp [scale_def, S.mm_of_m h, S.mu_of_m h, S.uu_of_m h]

lemma scale_of_u (h : W.In S.u) (t) : S.scale t W = t^2 • W := by
  simp [scale_def, S.mm_of_u h, S.mu_of_u h, S.uu_of_u h]

@[simp] lemma mm_scale (t W) : S.mm (S.scale t W) = S.mm W := by
  simp [scale_def]

@[simp] lemma mu_scale (t W) : S.mu (S.scale t W) = t • S.mu W := by
  simp [scale_def]

@[simp] lemma uu_scale (t W) : S.uu (S.scale t W) = t^2 • S.uu W := by
  simp [scale_def]

@[simp] lemma scale_mm (t W) : S.scale t (S.mm W) = S.mm W :=
  S.scale_of_m (S.mm_supp W) _

@[simp] lemma scale_uu (t W) : S.scale t (S.uu W) = t^2 • S.uu W :=
  S.scale_of_u (S.uu_supp W) _

@[simp] lemma scale_mu (t W) : S.scale t (S.mu W) = t • S.mu W := by
  simp [scale_def]

@[simp] lemma scale_one (W) : S.scale 1 W = W := by simp [scale_def, parts]
@[simp] lemma scale_zero (W) : S.scale 0 W = S.mm W := by simp [scale_def]

lemma scale_scale (s t W) : S.scale s (S.scale t W) = S.scale (s*t) W := by
  apply S.ext_blocks <;> simp [mul_pow, mul_smul]

lemma scale_supp (t) (h : W.In J) : (S.scale t W).In J :=
  (((S.mm_supp _).mono S.m_sub).add ((S.mu_supp h).smul _)).add
    (((S.uu_supp _).mono S.u_sub).smul _)

lemma mm_projW : S.mm (projW J) = projW S.m := by
  apply (S.mm_supp _).ext FMat.In.proj
  intro i hi j hj
  simp [mm_apply, hi, hj, projW, FMat.proj_apply, S.m_sub hi]

lemma uu_projW : S.uu (projW J) = projW S.u := by
  apply (S.uu_supp _).ext FMat.In.proj
  intro i hi j hj
  simp [uu_apply, hi, hj, projW, FMat.proj_apply, S.u_sub hi]

lemma parts_projW : projW S.m + projW S.u = projW J := by
  apply ((FMat.In.proj.mono S.m_sub).add (FMat.In.proj.mono S.u_sub)).ext FMat.In.proj
  intro i hi j _
  rcases S.m_or_u hi with h | h
  · simp [FMat.proj_apply, h, hi, S.not_u h]
  · simp [FMat.proj_apply, h, hi, S.not_m h]

lemma mu_projW : S.mu (projW J) = 0 := by
  rw [mu_def, mm_projW, uu_projW, sub_sub, S.parts_projW, sub_self]

/-! ### Row blocks -/

lemma rowBlock_apply (I x i) :
    rowBlock I x i = if i ∈ I then x i else 0 := rfl

lemma rowBlock_supp (I x) : (rowBlock I x).support ⊆ I := by
  intro i hi
  by_contra h
  simp [rowBlock_apply, h] at hi

lemma mRow_supp (x) : (S.mRow x).support ⊆ S.m := rowBlock_supp ..
lemma uRow_supp (x) : (S.uRow x).support ⊆ S.u := rowBlock_supp ..

lemma rowBlock_eq (h : x.support ⊆ I) : rowBlock I x = x := by
  ext i : 1
  rw [rowBlock_apply]
  split
  · rfl
  · rename_i hn
    exact (Finsupp.notMem_support_iff.mp (fun e => hn (h e))).symm

lemma rowBlock_zero (h : x.support ⊆ J) (disj : Disjoint I J) : rowBlock I x = 0 := by
  ext i : 1
  rw [rowBlock_apply]
  split
  · rename_i hi
    exact Finsupp.notMem_support_iff.mp (fun e => Finset.disjoint_left.mp disj hi (h e))
  · rfl

lemma mRow_of_m (h : x.support ⊆ S.m) : S.mRow x = x := rowBlock_eq h
lemma uRow_of_u (h : x.support ⊆ S.u) : S.uRow x = x := rowBlock_eq h
lemma mRow_of_u (h : x.support ⊆ S.u) : S.mRow x = 0 := rowBlock_zero h S.disjoint
lemma uRow_of_m (h : x.support ⊆ S.m) : S.uRow x = 0 := rowBlock_zero h S.disjoint.symm

@[simp] lemma mRow_mRow (x) : S.mRow (S.mRow x) = S.mRow x :=
  S.mRow_of_m (S.mRow_supp x)

@[simp] lemma mRow_uRow (x) : S.mRow (S.uRow x) = 0 :=
  S.mRow_of_u (S.uRow_supp x)

@[simp] lemma uRow_mRow (x) : S.uRow (S.mRow x) = 0 :=
  S.uRow_of_m (S.mRow_supp x)

@[simp] lemma uRow_uRow (x) : S.uRow (S.uRow x) = S.uRow x :=
  S.uRow_of_u (S.uRow_supp x)

lemma row_parts (h : x.support ⊆ J) : S.mRow x + S.uRow x = x := by
  rw [← rowBlock_eq h]
  ext i : 1
  by_cases hi : i ∈ J
  · rcases S.m_or_u hi with hm | hu
    · simp [mRow_apply, uRow_apply, hm, S.not_u hm]
    · simp [mRow_apply, uRow_apply, hu, S.not_m hu]
  · simp [mRow_apply, uRow_apply, rowBlock_apply, hi]

lemma block_outer (I x) : block I (FMat.outer x) = FMat.outer (rowBlock I x) := by
  ext i j : 1
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
    simp [block_apply, rowBlock_apply, hi, hj]

lemma mm_outer (x) : S.mm (FMat.outer x) = FMat.outer (S.mRow x) :=
  block_outer ..

lemma uu_outer (x) : S.uu (FMat.outer x) = FMat.outer (S.uRow x) :=
  block_outer ..

lemma mu_outer (h : x.support ⊆ J) :
    S.mu (FMat.outer x) = crossW (S.mRow x) (S.uRow x) := by
  rw [mu_def, mm_outer, uu_outer, crossW, S.row_parts h]

lemma block_crossW (I x y) : block I (crossW x y) = crossW (rowBlock I x) (rowBlock I y) := by
  simp [crossW, block_outer]

lemma mm_crossW (x y) : S.mm (crossW x y) = crossW (S.mRow x) (S.mRow y) :=
  block_crossW ..

lemma uu_crossW (x y) : S.uu (crossW x y) = crossW (S.uRow x) (S.uRow y) :=
  block_crossW ..

/-! ### Diagonal weights -/

variable {a b : Axis → ℚ}

lemma diag_congr (h : ∀ i ∈ S.m, a i = b i) : S.diag a = S.diag b :=
  Finset.sum_congr rfl fun i hi => by rw [h i hi]

lemma diag_eq (a) : S.diag a = FMat.diag S.m (fun i => (a i : ℂ)) := by
  apply Finset.sum_congr rfl
  intro i _
  ext j k : 1
  simp [Axis.row, Finsupp.single_apply, FMat.single_apply, eq_comm]
  simp only [← ite_and, and_comm]

lemma diag_apply (a i j) :
    S.diag a i j = if i ∈ S.m ∧ i = j then ↑(a i) else 0 := by
  rw [diag_eq, FMat.diag_apply]

lemma diag_supp (a) : (S.diag a).In S.m := by rw [diag_eq]; exact .diag

@[simp] lemma mm_diag (a) : S.mm (S.diag a) = S.diag a :=
  S.mm_of_m (S.diag_supp a)

@[simp] lemma uu_diag (a) : S.uu (S.diag a) = 0 :=
  S.uu_of_m (S.diag_supp a)

@[simp] lemma mu_diag (a) : S.mu (S.diag a) = 0 :=
  S.mu_of_m (S.diag_supp a)

@[simp] lemma scale_diag (t a) : S.scale t (S.diag a) = S.diag a :=
  S.scale_of_m (S.diag_supp a) _

@[simp] lemma diag_zero : S.diag 0 = 0 := by simp [diag]

lemma diag_one : S.diag 1 = projW S.m := by simp [diag_eq, projW, FMat.proj]

lemma diag_add (a b) : S.diag (a + b) = S.diag a + S.diag b := by
  simp [diag, add_smul, Finset.sum_add_distrib]

lemma diag_sub (a b) : S.diag (a - b) = S.diag a - S.diag b := by
  simp [diag, sub_smul, Finset.sum_sub_distrib]

lemma diag_smul (q : ℚ) (a) : S.diag (q • a) = q • S.diag a := by
  simp [diag, mul_smul, Finset.smul_sum]

lemma diag_const (q) : S.diag (fun _ => q) = q • projW S.m := by
  rw [← S.diag_one, ← S.diag_smul]
  apply S.diag_congr
  simp

lemma vol_congr (h : ∀ i ∈ S.m, a i = b i) : S.vol a = S.vol b :=
  Finset.prod_congr rfl fun i hi => by rw [h i hi]

@[simp] lemma vol_one : S.vol 1 = 1 := by simp [vol]

lemma vol_mul (a b) : S.vol (a*b) = S.vol a * S.vol b := by
  simp [vol, Finset.prod_mul_distrib]

lemma vol_const (q) : S.vol (fun _ => q) = (q : ℝ)^S.m.card := by simp [vol]

lemma vol_smul (q : ℚ) (a) :
    S.vol (q • a) = (q : ℝ)^S.m.card * S.vol a := by
  rw [← S.vol_const q, ← S.vol_mul]
  rfl

lemma vol_update {i} (hi : i ∈ S.m) (a q) :
    S.vol (Function.update a i q) =
      (q : ℝ) * ∏ j ∈ S.m.erase i, (a j : ℝ) := by
  rw [vol, ← Finset.mul_prod_erase _ _ hi, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

lemma vol_update_ratio {i} (hi : i ∈ S.m) (h : a i ≠ 0) (q) :
    S.vol (Function.update a i q) =
      (q : ℝ) / (a i : ℝ) * S.vol a := by
  rw [vol_update S hi, vol, ← Finset.mul_prod_erase _ _ hi, ← mul_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast h)]

lemma positive_const {q : ℚ} (hq : 0 < q) : S.Positive (fun _ => q) := fun _ _ => hq

lemma positive_one : S.Positive 1 := S.positive_const one_pos

section
variable {S}

lemma Positive.mono (h : S.Positive a) (hab : ∀ i ∈ S.m, a i ≤ b i) :
    S.Positive b := fun i hi => (h i hi).trans_le (hab i hi)

lemma Positive.smul (h : S.Positive a) {q : ℚ} (hq : 0 < q) :
    S.Positive (q • a) := fun i hi => mul_pos hq (h i hi)

lemma Positive.add (ha : S.Positive a) (hb : S.Positive b) :
    S.Positive (a+b) := fun i hi => add_pos (ha i hi) (hb i hi)

lemma Positive.update (h : S.Positive a) (i) {q : ℚ} (hq : 0 < q) :
    S.Positive (Function.update a i q) := by
  intro j hj
  by_cases e : j = i
  · simpa [e] using hq
  · rw [Function.update_of_ne e]
    exact h j hj

lemma Positive.vol_pos (h : S.Positive a) : 0 < S.vol a :=
  Finset.prod_pos fun i hi => by exact_mod_cast h i hi

end

/-! ### Centered widths -/

variable {p p' : Axis → MarkRow}

lemma center_congr (hab : ∀ i ∈ S.m, a i = b i)
    (hp : ∀ i ∈ S.m, p i = p' i) : S.center a p = S.center b p' :=
  Finset.sum_congr rfl fun i hi => by rw [hab i hi, hp i hi]

@[simp] lemma zero_center (p) : S.center 0 p = 0 := by simp [center]

lemma center_add (a b p) : S.center (a+b) p = S.center a p + S.center b p := by
  simp [center, add_smul, Finset.sum_add_distrib]

lemma center_sub (a b p) : S.center (a-b) p = S.center a p - S.center b p := by
  simp [center, sub_smul, Finset.sum_sub_distrib]

lemma center_smul (q : ℚ) (a p) : S.center (q • a) p = q • S.center a p := by
  simp [center, mul_smul, Finset.smul_sum]

lemma center_change {i} (hi : i ∈ S.m)
    (hab : ∀ j ∈ S.m, j ≠ i → a j = b j)
    (hp : ∀ j ∈ S.m, j ≠ i → p j = p' j) :
    S.center a p - S.center b p' =
      a i • FMat.outer (i.row - p i) - b i • FMat.outer (i.row - p' i) := by
  rw [center, center, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_single_of_mem _ hi fun j hj hji => by rw [hab j hj hji, hp j hj hji, sub_self]

lemma center_update {i} (hi : i ∈ S.m) (a q p) :
    S.center (Function.update a i q) p =
      S.center a p + (q - a i) • FMat.outer (i.row - p i) := by
  rw [← sub_eq_iff_eq_add', S.center_change hi, Function.update_self, sub_smul]
  · exact fun _ _ h => Function.update_of_ne h _ _
  · exact fun _ _ _ => rfl

lemma center_update_right {i} (hi : i ∈ S.m) (a p row) :
    S.center a (Function.update p i row) =
      S.center a p + a i • (FMat.outer (i.row - row) - FMat.outer (i.row - p i)) := by
  rw [← sub_eq_iff_eq_add', S.center_change hi, Function.update_self, smul_sub]
  · exact fun _ _ _ => rfl
  · exact fun _ _ h => Function.update_of_ne h _ _

lemma diag_update {i} (hi : i ∈ S.m) (a q) :
    S.diag (Function.update a i q) =
      S.diag a + (q - a i) • FMat.outer i.row := by
  simpa using S.center_update hi a q 0

/-! ### Inclusion of split scopes -/

lemma block_block (I K W) : block I (block K W) = block (I ∩ K) W := by
  ext i j : 1
  simp only [block_apply, ← ite_and, Finset.mem_inter, and_and_and_comm]

namespace Sub

variable {R : Split I} {S : Split J}

protected lemma refl (R : Split I) : R.Sub R := ⟨le_rfl, le_rfl⟩

protected lemma trans {K} {T : Split K} (h : R.Sub S) (k : S.Sub T) :
    R.Sub T :=
  ⟨h.m.trans k.m, h.u.trans k.u⟩

lemma subset (h : R.Sub S) : I ⊆ J := by
  rw [← R.union, ← S.union]
  exact Finset.union_subset_union h.m h.u

lemma mem_m (h : R.Sub S) {i} (hi : i ∈ I) : i ∈ S.m ↔ i ∈ R.m := by
  refine ⟨fun hm => ?_, fun hj => h.m hj⟩
  exact (R.m_or_u hi).resolve_right fun hu => S.not_u hm (h.u hu)

lemma mem_u (h : R.Sub S) {i} (hi : i ∈ I) : i ∈ S.u ↔ i ∈ R.u := by
  refine ⟨fun hu => ?_, fun hj => h.u hj⟩
  exact (R.m_or_u hi).resolve_left fun hm => S.not_m hu (h.m hm)

lemma m_eq (h : R.Sub S) : R.m = I ∩ S.m := by
  ext i
  rw [Finset.mem_inter]
  exact ⟨fun hi => ⟨R.m_sub hi, h.m hi⟩, fun hi => (h.mem_m hi.1).mp hi.2⟩

lemma u_eq (h : R.Sub S) : R.u = I ∩ S.u := by
  ext i
  rw [Finset.mem_inter]
  exact ⟨fun hi => ⟨R.u_sub hi, h.u hi⟩, fun hi => (h.mem_u hi.1).mp hi.2⟩

lemma block_mm (h : R.Sub S) (W) : block I (S.mm W) = R.mm W := by
  rw [Split.mm, block_block, ← h.m_eq]
  rfl

lemma block_uu (h : R.Sub S) (W) : block I (S.uu W) = R.uu W := by
  rw [Split.uu, block_block, ← h.u_eq]
  rfl

lemma mm (h : R.Sub S) (s : W.In I) : S.mm W = R.mm W := by
  calc
    _ = block S.m (block I W) := by rw [block_eq s]; rfl
    _ = _ := by rw [block_block, Finset.inter_comm, ← h.m_eq]; rfl

lemma uu (h : R.Sub S) (s : W.In I) : S.uu W = R.uu W := by
  calc
    _ = block S.u (block I W) := by rw [block_eq s]; rfl
    _ = _ := by rw [block_block, Finset.inter_comm, ← h.u_eq]; rfl

lemma mu (h : R.Sub S) (s : W.In I) : S.mu W = R.mu W := by
  rw [mu_def, mu_def, h.mm s, h.uu s]

lemma scale (h : R.Sub S) (s : W.In I) (q) :
    S.scale q W = R.scale q W := by
  rw [scale_def, scale_def, h.mm s, h.mu s, h.uu s]

lemma block_diag (h : R.Sub S) (a) : block I (S.diag a) = R.diag a := by
  apply (block_supp ..).ext ((R.diag_supp _).mono R.m_sub)
  intro i hi j hj
  simp [block_apply, hi, hj, diag_apply, h.mem_m hi]

lemma positive (h : R.Sub S) (ha : S.Positive a) : R.Positive a :=
  fun i hi => ha i (h.m hi)

end Sub

lemma mm_block (W) : S.mm (block J W) = S.mm W := by
  rw [mm, block_block, Finset.inter_eq_left.mpr S.m_sub]

lemma uu_block (W) : S.uu (block J W) = S.uu W := by
  rw [uu, block_block, Finset.inter_eq_left.mpr S.u_sub]

/-- Inherit marker/unrestricted status from a larger scope. -/
def shrink (I) (h : I ⊆ J) : Split I :=
  ⟨I ∩ S.m, Finset.inter_subset_left, S.uniform.mono h⟩

lemma shrink_m (h : I ⊆ J) : (S.shrink I h).m = I ∩ S.m := rfl

lemma shrink_sub (h : I ⊆ J) : (S.shrink I h).Sub S := by
  refine ⟨Finset.inter_subset_right, ?_⟩
  intro i hi
  obtain ⟨hi, hm⟩ := (S.shrink I h).mem_u.mp hi
  exact S.mem_u.mpr ⟨h hi, fun e => hm (Finset.mem_inter.mpr ⟨hi, e⟩)⟩

lemma shrink_u (h : I ⊆ J) : (S.shrink I h).u = I ∩ S.u :=
  (S.shrink_sub h).u_eq

lemma Sub.eq_shrink {R : Split I} {S : Split J} (h : R.Sub S) :
    R = S.shrink I h.subset :=
  Split.ext h.m_eq

@[simp] lemma shrink_self : S.shrink J le_rfl = S :=
  (Sub.refl S).eq_shrink.symm

/-! ### Construction and binary partitions -/

lemma parts_mu : FParts₂ S.m S.u J := ⟨S.disjoint, S.union⟩

def allM (J) (h : Uniform J .E) : Split J :=
  ⟨J, le_rfl, h⟩

def allU (J) (h : Uniform J .E) : Split J :=
  ⟨∅, Finset.empty_subset _, h⟩

@[simp] lemma allM_m (h : Uniform J .E) : (allM J h).m = J := rfl
@[simp] lemma allM_u (h : Uniform J .E) : (allM J h).u = ∅ := by simp [u]

@[simp] lemma allU_m (h : Uniform J .E) : (allU J h).m = ∅ := rfl
@[simp] lemma allU_u (h : Uniform J .E) : (allU J h).u = J := by simp [u]

lemma allM_sub (hi : I ⊆ S.m) : (allM I (S.uniform_m.mono hi)).Sub S :=
  ⟨hi, by simp⟩

lemma allU_sub (hi : I ⊆ S.u) : (allU I (S.uniform_u.mono hi)).Sub S :=
  ⟨by simp, by simpa⟩

variable {K : Scope}

/-- A partition into two split subscopes. -/
structure Parts₂ (R : Split I) (T : Split K) (S : Split J) : Prop
    extends FParts₂ I K J where
  left_sub : R.Sub S
  right_sub : T.Sub S

namespace Parts₂
variable {R : Split I} {T : Split K} {S : Split J}

lemma swap (h : Parts₂ R T S) : Parts₂ T R S :=
  ⟨h.toFParts₂.swap, h.right_sub, h.left_sub⟩

lemma m (h : Parts₂ R T S) : FParts₂ R.m T.m S.m := by
  refine ⟨h.disj.mono R.m_sub T.m_sub, ?_⟩
  rw [h.left_sub.m_eq, h.right_sub.m_eq, ← Finset.union_inter_distrib_right]
  simpa only [h.union] using (Finset.inter_eq_right.mpr S.m_sub)

lemma u (h : Parts₂ R T S) : FParts₂ R.u T.u S.u := by
  refine ⟨h.disj.mono R.u_sub T.u_sub, ?_⟩
  rw [h.left_sub.u_eq, h.right_sub.u_eq, ← Finset.union_inter_distrib_right]
  simpa only [h.union] using (Finset.inter_eq_right.mpr S.u_sub)

lemma positive (h : Parts₂ R T S) : S.Positive a ↔ R.Positive a ∧ T.Positive a := by
  refine ⟨fun ha => ⟨h.left_sub.positive ha, h.right_sub.positive ha⟩, ?_⟩
  rintro ⟨hr, ht⟩ i hi
  exact ((h.m.mem _).mp hi).elim (hr i) (ht i)

lemma center (h : Parts₂ R T S) (a p) :
    S.center a p = R.center a p + T.center a p := by
  unfold Split.center
  rw [← h.m.union, Finset.sum_union h.m.disj]

lemma diag (h : Parts₂ R T S) (a) : S.diag a = R.diag a + T.diag a := by
  simpa using h.center a 0

lemma vol (h : Parts₂ R T S) (a) : S.vol a = R.vol a * T.vol a := by
  unfold Split.vol
  rw [← h.m.union, Finset.prod_union h.m.disj]

end Parts₂

lemma parts_shrink (h : FParts₂ I K J) :
    Parts₂ (S.shrink I h.left) (S.shrink K h.right) S :=
  ⟨h, S.shrink_sub _, S.shrink_sub _⟩

lemma parts_m_u : Parts₂ (allM _ S.uniform_m) (allU _ S.uniform_u) S :=
  ⟨S.parts_mu, S.allM_sub le_rfl, S.allU_sub le_rfl⟩

/-- Join two scopes (disjointness only needed for compatibility). -/
def join (T : Split K) : Split (J ∪ K) where
  m := S.m ∪ T.m
  m_sub := Finset.union_subset_union S.m_sub T.m_sub
  uniform := ⟨fun _ hi => (Finset.mem_union.mp hi).elim (fun h => S.uniform.1 h) (fun h => T.uniform.1 h),
    fun _ hi => (Finset.mem_union.mp hi).elim (fun h => S.uniform.2 h) (fun h => T.uniform.2 h)⟩

lemma join_m (T : Split K) : (S.join T).m = S.m ∪ T.m := rfl

lemma parts_join (T : Split K) (h : Disjoint J K) :
    Parts₂ S T (S.join T) := by
  refine ⟨.of_disjoint h, ⟨Finset.subset_union_left, ?_⟩, ⟨Finset.subset_union_right, ?_⟩⟩
  · intro i hi
    obtain ⟨hi, hm⟩ := S.mem_u.mp hi
    rw [mem_u, join_m]
    exact ⟨Finset.mem_union_left _ hi, fun hh =>
      Finset.disjoint_left.mp h hi (T.m_sub ((Finset.mem_union.mp hh).resolve_left hm))⟩
  · intro i hi
    obtain ⟨hi, hm⟩ := T.mem_u.mp hi
    rw [mem_u, join_m]
    exact ⟨Finset.mem_union_right _ hi, fun hh =>
      Finset.disjoint_left.mp h (S.m_sub ((Finset.mem_union.mp hh).resolve_right hm)) hi⟩

lemma join_u (T : Split K) (h : Disjoint J K) : (S.join T).u = S.u ∪ T.u :=
  (S.parts_join T h).u.union.symm

/-- Extension by extra markers K. -/
structure Extends (R : Split I) (S : Split J) (K : Scope) : Prop extends FParts₂ I K J where
  u_eq : S.u = R.u

namespace Extends
variable {R : Split I} {S : Split J}

lemma sub (h : R.Extends S K) : R.Sub S := by
  refine ⟨?_, h.u_eq.ge⟩
  intro i hi
  exact (S.m_or_u (h.left (R.m_sub hi))).resolve_right (h.u_eq.symm ▸ R.not_u hi)

lemma uniform (h : R.Extends S K) : Uniform K .E :=
  S.uniform.mono h.right

lemma subset_m (h : R.Extends S K) : K ⊆ S.m := by
  intro i hi
  refine (S.m_or_u (h.right hi)).resolve_right ?_
  rw [h.u_eq]
  exact fun hu => Finset.disjoint_left.mp h.disj (R.u_sub hu) hi

lemma parts (h : R.Extends S K) : Parts₂ R (allM K h.uniform) S :=
  ⟨h.toFParts₂, h.sub, S.allM_sub h.subset_m⟩

lemma m (h : R.Extends S K) : FParts₂ R.m K S.m := h.parts.m

lemma m_eq (h : R.Extends S K) : S.m = R.m ∪ K := h.m.union.symm

protected lemma refl (S : Split J) : S.Extends S ∅ :=
  ⟨.empty_right _, rfl⟩

lemma scale (h : R.Extends S K) {W V : Width} (hw : W.In I) (hv : V.In K) (q) :
    S.scale q (W+V) = R.scale q W + V := by
  rw [map_add, h.sub.scale hw, S.scale_of_m (hv.mono h.subset_m)]

lemma mm (h : R.Extends S K) {W V : Width} (hw : W.In I) (hv : V.In K) :
    S.mm (W+V) = R.mm W + V := by
  rw [map_add, h.sub.mm hw, S.mm_of_m (hv.mono h.subset_m)]

lemma uu (h : R.Extends S K) {W V : Width} (hw : W.In I) (hv : V.In K) :
    S.uu (W+V) = R.uu W := by
  rw [map_add, h.sub.uu hw, S.uu_of_m (hv.mono h.subset_m), add_zero]

lemma mu (h : R.Extends S K) {W V : Width} (hw : W.In I) (hv : V.In K) :
    S.mu (W+V) = R.mu W := by
  rw [map_add, h.sub.mu hw, S.mu_of_m (hv.mono h.subset_m), add_zero]

end Extends

def extend (K) (hK : Uniform K .E) : Split (J ∪ K) :=
  S.join (allM K hK)

lemma extend_m (hK : Uniform K .E) :
    (S.extend K hK).m = S.m ∪ K := rfl

lemma extends_extend (hK : Uniform K .E) (h : Disjoint J K) :
    S.Extends (S.extend K hK) K := by
  refine ⟨.of_disjoint h, ?_⟩
  simp [extend, S.join_u _ h]

end OAI.NumberTheory.BSD.Split

/-!
## Paired markers: algebraic identities
-/

namespace OAI.NumberTheory.BSD.C13.Pairs

variable {J : Scope} {S : Split J} {ι : Type*} (P : Pairs S ι)
variable {β : Type*}

include P in
lemma finite : Finite ι :=
  Finite.of_injective (fun i => (⟨P.y i, P.y_mem i⟩ : S.m))
    (fun _ _ e => P.y_inj (congrArg Subtype.val e))

@[implicit_reducible]
def fintype : Fintype ι := by
  letI := P.finite
  exact Fintype.ofFinite _

lemma mem_iff {j} : j ∈ S.m ↔ (∃ i, P.y i = j) ∨ (∃ i, P.z i = j) := by
  refine ⟨P.cover j, ?_⟩
  rintro (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact P.y_mem i
  · exact P.z_mem i

lemma forall_mem {p : Axis → Prop} :
    (∀ j ∈ S.m, p j) ↔ (∀ i, p (P.y i)) ∧ (∀ i, p (P.z i)) := by
  simp [P.mem_iff, or_imp, forall_and]

lemma paste_of_notMem [Zero β] (a c : ι → β) {j} (h : j ∉ S.m) :
    P.paste a c j = 0 := by
  rw [P.mem_iff, not_or] at h
  rw [paste, dite_eq_right h.1, dite_eq_right h.2]

lemma coef_of_notMem (a c) {j} (h : j ∉ S.m) :
    P.coef a c j = 0 := P.paste_of_notMem a c h

lemma shift_of_notMem (t) {j} (h : j ∉ S.m) :
    P.shift t j = 0 := P.paste_of_notMem _ _ h

lemma paste_eq [Zero β] {a c : ι → β} {f : Axis → β}
    (hy : ∀ i, f (P.y i) = a i) (hz : ∀ i, f (P.z i) = c i)
    (h : ∀ j ∉ S.m, f j = 0) :
    P.paste a c = f := by
  funext j
  by_cases hj : j ∈ S.m
  · rcases P.cover j hj with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [hy, paste_y]
    · rw [hz, paste_z]
  · rw [h j hj, P.paste_of_notMem _ _ hj]

lemma coef_eq {a c} {f : Axis → ℚ}
    (hy : ∀ i, f (P.y i) = a i) (hz : ∀ i, f (P.z i) = c i)
    (h : ∀ j ∉ S.m, f j = 0) :
    P.coef a c = f := P.paste_eq hy hz h

lemma positive_coef {a c} :
    S.Positive (P.coef a c) ↔ (∀ i, 0 < a i) ∧ (∀ i, 0 < c i) := by
  simp [Split.Positive, P.forall_mem]

@[simp] lemma coef_zero : P.coef 0 0 = 0 := by apply P.coef_eq <;> simp

lemma coef_add (a c a' c') :
    P.coef (a+a') (c+c') = P.coef a c + P.coef a' c' := by
  refine P.coef_eq (by simp) (by simp) (fun j hj => ?_)
  simp [P.coef_of_notMem _ _ hj]

lemma coef_sub (a c a' c') :
    P.coef (a-a') (c-c') = P.coef a c - P.coef a' c' := by
  refine P.coef_eq (by simp) (by simp) (fun j hj => ?_)
  simp [P.coef_of_notMem _ _ hj]

lemma coef_smul (q : ℚ) (a c) : P.coef (q • a) (q • c) = q • P.coef a c := by
  refine P.coef_eq (by simp) (by simp) (fun j hj => ?_)
  simp [P.coef_of_notMem _ _ hj]

lemma shift_add (s t) : P.shift (s+t) = P.shift s + P.shift t := by
  refine P.paste_eq ?_ ?_ (fun j hj => ?_)
  · simp [add_smul]
  · simp [add_smul]
  · simp [P.shift_of_notMem _ hj]

lemma shift_smul (q : ℚ) (t) : P.shift (q • t) = q • P.shift t := by
  refine P.paste_eq ?_ ?_ (fun j hj => ?_)
  · simp [mul_smul]
  · simp [mul_smul]
  · simp [P.shift_of_notMem _ hj]

lemma center_add (a c a' c' t) :
    P.center (a+a') (c+c') t = P.center a c t + P.center a' c' t := by
  rw [center, coef_add, Split.center_add]; rfl

lemma center_sub (a c a' c' t) :
    P.center (a-a') (c-c') t = P.center a c t - P.center a' c' t := by
  rw [center, coef_sub, Split.center_sub]; rfl

lemma center_smul (q : ℚ) (a c t) :
    P.center (q • a) (q • c) t = q • P.center a c t := by
  rw [center, coef_smul, Split.center_smul]; rfl

section
variable [DecidableEq ι]

lemma paste_update_y [Zero β] (a c : ι → β) (i q) :
    P.paste (Function.update a i q) c = Function.update (P.paste a c) (P.y i) q := by
  apply P.paste_eq
  · intro j
    simp [Function.update_apply, P.y_inj.eq_iff]
  · intro j
    rw [Function.update_of_ne (P.apart i j).symm, paste_z]
  · intro j hj
    rw [Function.update_of_ne _, P.paste_of_notMem a c hj]
    exact (ne_of_mem_of_not_mem (P.y_mem i) hj).symm

lemma paste_update_z [Zero β] (a c : ι → β) (i q) :
    P.paste a (Function.update c i q) = Function.update (P.paste a c) (P.z i) q := by
  apply P.paste_eq
  · intro j
    rw [Function.update_of_ne (P.apart j i), paste_y]
  · intro j
    simp [Function.update_apply, P.z_inj.eq_iff]
  · intro j hj
    rw [Function.update_of_ne _, P.paste_of_notMem a c hj]
    exact (ne_of_mem_of_not_mem (P.z_mem i) hj).symm

lemma coef_update_y (a c i q) :
    P.coef (Function.update a i q) c = Function.update (P.coef a c) (P.y i) q :=
  P.paste_update_y ..

lemma coef_update_z (a c i q) :
    P.coef a (Function.update c i q) = Function.update (P.coef a c) (P.z i) q :=
  P.paste_update_z ..

lemma center_update_y (a c t i q) :
    P.center (Function.update a i q) c t =
      P.center a c t + (q - a i) • FMat.outer ((P.y i).row - t i • P.lam.row) := by
  rw [center, coef_update_y, Split.center_update _ (P.y_mem i), coef_y, shift_y]; rfl

lemma center_update_z (a c t i q) :
    P.center a (Function.update c i q) t =
      P.center a c t + (q - c i) • FMat.outer ((P.z i).row - t i • (P.mu i).row) := by
  rw [center, coef_update_z, Split.center_update _ (P.z_mem i), coef_z, shift_z]; rfl

end

/-- Pair contribution at widths b,w and center parameter q. -/
def tile (i : ι) (b w q : ℚ) : Width :=
  b • FMat.outer ((P.y i).row - q • P.lam.row) +
  w • FMat.outer ((P.z i).row - q • (P.mu i).row)

lemma tile_zero (i b w) :
    P.tile i b w 0 =
      b • FMat.outer (P.y i).row + w • FMat.outer (P.z i).row := by
  simp [tile]

section
variable [Fintype ι]

lemma images :
    FParts₂ (Finset.univ.image P.y) (Finset.univ.image P.z) S.m := by
  constructor
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image]
    rintro _ ⟨i, _, rfl⟩ ⟨j, _, e⟩
    exact P.apart i j e.symm
  · ext i
    simp [P.mem_iff]

lemma prod_m [CommMonoid β] (f : Axis → β) :
    ∏ i ∈ S.m, f i = ∏ j, (f (P.y j) * f (P.z j)) := by
  rw [← P.images.union, Finset.prod_union P.images.disj,
      Finset.prod_image P.y_inj.injOn, Finset.prod_image P.z_inj.injOn, Finset.prod_mul_distrib]

lemma sum_m [AddCommMonoid β] (f : Axis → β) :
    ∑ i ∈ S.m, f i = ∑ j, (f (P.y j) + f (P.z j)) := by
  rw [← P.images.union, Finset.sum_union P.images.disj,
      Finset.sum_image P.y_inj.injOn, Finset.sum_image P.z_inj.injOn, Finset.sum_add_distrib]

lemma vol_coef (a c) :
    S.vol (P.coef a c) = ∏ i, ((a i : ℝ) * (c i : ℝ)) := by
  simp [Split.vol, P.prod_m]

lemma vol_coef_const (b w) :
    S.vol (P.coef (fun _ => b) (fun _ => w)) = ((b : ℝ) * (w : ℝ)) ^ Fintype.card ι := by
  simp [P.vol_coef]

lemma center_sum (a c t) :
    P.center a c t = ∑ i, P.tile i (a i) (c i) (t i) := by
  simp [center, Split.center, P.sum_m, tile]

end

lemma center_change {a c t a' c' t'} (i : ι)
    (ha : ∀ j ≠ i, a j = a' j) (hc : ∀ j ≠ i, c j = c' j)
    (ht : ∀ j ≠ i, t j = t' j) :
    P.center a c t - P.center a' c' t' =
      P.tile i (a i) (c i) (t i) - P.tile i (a' i) (c' i) (t' i) := by
  let := P.fintype
  rw [center_sum, center_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj => ?_
  rw [ha j hj, hc j hj, ht j hj, sub_self]

lemma center_update [DecidableEq ι] (a c t i q) :
    P.center a c (Function.update t i q) =
      P.center a c t + (P.tile i (a i) (c i) q - P.tile i (a i) (c i) (t i)) := by
  rw [← sub_eq_iff_eq_add', P.center_change i, Function.update_self]
  · intros; rfl
  · intros; rfl
  · exact fun _ hj => Function.update_of_ne hj _ _

lemma center_update_of_zero [DecidableEq ι] (a c) {t i} (h : t i = 0) (q) :
    P.center a c (Function.update t i q) =
      P.center a c t + (P.center a c (Pi.single i q) - P.center a c 0) := by
  rw [center_update, h, P.center_change i, Pi.single_eq_same, Pi.zero_apply]
  · intros; rfl
  · intros; rfl
  · exact fun _ hj => Pi.single_eq_of_ne hj _

lemma conserved_of_update [DecidableEq ι] (a c d)
    (h : ∀ t i, t i = 0 → ∀ q,
      d (P.center a c (Function.update t i q)) = d (P.center a c t)) :
    P.Conserved a c d := by
  let := P.fintype
  intro t
  suffices ∀ s : Finset ι, ∀ t, (∀ i ∉ s, t i = 0) →
      d (P.center a c t) = d (P.center a c 0) from
    this Finset.univ t (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro t ht
    rw [show t = 0 from funext fun i => ht i (by simp)]
  | @insert i s _ ih =>
    intro t ht
    have hh := h (Function.update t i 0) i (by simp) (t i)
    rw [Function.update_idem, Function.update_eq_self] at hh
    rw [hh]
    apply ih
    intro j hj
    by_cases e : j = i
    · simp [e]
    rw [Function.update_of_ne e]
    exact ht j (by simp [e, hj])

end OAI.NumberTheory.BSD.C13.Pairs
