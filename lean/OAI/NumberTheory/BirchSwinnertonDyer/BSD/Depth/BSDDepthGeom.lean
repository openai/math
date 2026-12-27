module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MatSystem

/-!
# Geometric sums on depth sequences

For a depth matrix `F` which is triangular for signed depth and also
advances by ≥ 1 for some real potential, there is a two-sided inverse
to `1 - F` given by an entrywise finite geometric series. This file is
purely algebraic (apart from standard assumptions on the ambient
category used for matrix calculations); weight control in relevant
special cases is dealt with elsewhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Depth

namespace Mat

variable {C : Type*} [Category C] [Preadditive C]
    {X Y Z W : DSeq C}

/-- Triangular for signed depth. -/
def Nondec (F : Mat X Y) : Prop :=
  ∀ ⦃i j⦄, F i j ≠ 0 → X.d j ≤ Y.d i

lemma nondec_iff (F : Mat X Y) :
    F.Nondec ↔ ∀ i j, Y.d i < X.d j → F i j = 0 :=
  forall₂_congr fun _ _ => not_imp_comm.trans (by simp)

/-- Triangular and advancing at least one unit of potential. -/
structure Raises (F : Mat X X) (q : X.ι → ℝ) : Prop where
  nondec : F.Nondec
  step : ∀ ⦃i j⦄, F i j ≠ 0 → q j + 1 ≤ q i

lemma raises_of_strict (F : Mat X X)
    (h : ∀ i j, F i j ≠ 0 → X.d j < X.d i) :
    F.Raises (fun i => X.d i) where
  nondec := fun i j hj => (h i j hj).le
  step := fun i j hj => by exact_mod_cast Int.add_one_le_iff.mpr (h i j hj)


open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound in
lemma raises_of_double (F : Mat X X)
    (h : ∀ i j, F i j ≠ 0 → 1 ≤ X.d j ∧ 2 * X.d j ≤ X.d i) :
    F.Raises (fun i => (Real.log (3/2))⁻¹ * ell (X.d i)) where
  nondec := by
    intro i j hj
    obtain ⟨_, _⟩ := h i j hj
    omega
  step := by
    intro i j hj
    obtain ⟨h₁, h₂⟩ := h i j hj
    have h₃ : 1 ≤ (X.d j : ℝ) := by exact_mod_cast h₁
    have h₄ : 2 * (X.d j : ℝ) ≤ X.d i := by exact_mod_cast h₂
    have hlog : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
    rw [← mul_le_mul_iff_right₀ hlog, mul_add, mul_inv_cancel_left₀ hlog.ne',
      mul_one, mul_inv_cancel_left₀ hlog.ne', ← Real.exp_le_exp, Real.exp_add,
      Real.exp_log (by norm_num), exp_ell, exp_ell,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-! ### Triangular matrices -/

namespace Nondec

variable {F G : Mat X Y}

lemma eq_zero (h : F.Nondec) {i j} (h' : Y.d i < X.d j) : F i j = 0 :=
  (nondec_iff _).1 h i j h'

lemma zero : Nondec (0 : Mat X Y) :=
  (nondec_iff _).2 fun _ _ _ => rfl

lemma add (h : F.Nondec) (h' : G.Nondec) : (F + G).Nondec := by
  rw [nondec_iff]
  intro i j hj
  simp [h.eq_zero hj, h'.eq_zero hj]

lemma neg (h : F.Nondec) : (-F).Nondec := by
  simpa [nondec_iff] using h

lemma sub (h : F.Nondec) (h' : G.Nondec) : (F - G).Nondec := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma id (X : DSeq C) : (id X).Nondec := by
  rw [nondec_iff]
  intro i j hj
  exact id_ne (ne_of_apply_ne _ hj.ne)

end Nondec

variable [∀ a b : C, TopologicalSpace (a ⟶ b)]

lemma exists_of_comp_ne_zero {F : Mat X Y} {G : Mat Y Z}
    {i j} (h : F.comp G i j ≠ 0) : ∃ k, F k j ≠ 0 ∧ G i k ≠ 0 := by
  by_contra! h'
  have he (k) : F k j ≫ G i k = 0 := by
    by_cases hk : F k j = 0
    · simp [hk]
    · simp [h' k hk]
  simp [comp_apply, he] at h

namespace Nondec

variable {F : Mat X Y} {G : Mat Y Z} {H : Mat Z W}

lemma comp (h : F.Nondec) (h' : G.Nondec) : (F.comp G).Nondec := by
  intro i j he
  obtain ⟨k, h₁, h₂⟩ := exists_of_comp_ne_zero he
  exact (h h₁).trans (h' h₂)

lemma exists_span (S : Shape) (a b : ℤ) :
    ∃ s : Finset S.ι, ∀ k, a ≤ S.d k → S.d k ≤ b → k ∈ s := by
  have h : {k | (S.d k).natAbs ≤ a.natAbs + b.natAbs}.Finite :=
    Set.finite_coe_iff.mp (S.finite _)
  exact ⟨h.toFinset, fun k hl hr => h.mem_toFinset.mpr
    (show (S.d k).natAbs ≤ a.natAbs + b.natAbs by omega)⟩

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] in
lemma vanishing (h : F.Nondec) (h' : G.Nondec) {i j} {s : Finset Y.ι}
    (hs : ∀ k, X.d j ≤ Y.d k → Y.d k ≤ Z.d i → k ∈ s)
    (k) (hk : k ∉ s) : F k j ≫ G i k = 0 := by
  by_cases hf : F k j = 0
  · simp [hf]
  by_cases hg : G i k = 0
  · simp [hg]
  exact (hk (hs k (h hf) (h' hg))).elim

lemma comp_eq_sum (h : F.Nondec) (h' : G.Nondec) {i j} {s : Finset Y.ι}
    (hs : ∀ k, X.d j ≤ Y.d k → Y.d k ≤ Z.d i → k ∈ s) :
    F.comp G i j = ∑ k ∈ s, F k j ≫ G i k :=
  tsum_eq_sum (vanishing h h' hs)

lemma pair (h : F.Nondec) (h' : G.Nondec) : F.Pair G := by
  intro i j
  obtain ⟨s, hs⟩ := exists_span Y.toShape (X.d j) (Z.d i)
  exact (hasSum_sum_of_ne_finset_zero (vanishing h h' hs)).summable

lemma triple (h : F.Nondec) (h' : G.Nondec) (h'' : H.Nondec) : F.Triple G H := by
  intro i j
  obtain ⟨s, hs⟩ := exists_span Y.toShape (X.d j) (W.d i)
  obtain ⟨t, ht⟩ := exists_span Z.toShape (X.d j) (W.d i)
  refine (hasSum_sum_of_ne_finset_zero (s := s ×ˢ t) ?_).summable
  rintro ⟨k, l⟩ hkl
  by_cases hf : F k j = 0
  · simp [hf]
  by_cases hg : G l k = 0
  · simp [hg]
  by_cases hh : H i l = 0
  · simp [hh]
  exact (hkl (Finset.mem_product.mpr
    ⟨hs _ (h hf) ((h' hg).trans (h'' hh)), ht _ ((h hf).trans (h' hg)) (h'' hh)⟩)).elim

variable [IsTopCat C] {ι : Type*}

lemma assoc (h : F.Nondec) (h' : G.Nondec) (h'' : H.Nondec) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  (h.triple h' h'').assoc (h.pair h') (h'.pair h'')

lemma hasSum {f : ι → Mat X Y} (h : ∀ i, (f i).Nondec) (hf : HasSum f F) :
    F.Nondec := by
  rw [nondec_iff]
  intro i j hij
  rw [← (hasSum_iff.mp hf i j).tsum_eq]
  simp [fun a => (h a).eq_zero hij]

lemma post_hasSum {f : ι → Mat X Y} (h : ∀ i, (f i).Nondec) (hf : HasSum f F)
    (h' : G.Nondec) : HasSum (fun i => (f i).comp G) (F.comp G) := by
  rw [hasSum_iff]
  intro i j
  obtain ⟨s, hs⟩ := exists_span Y.toShape (X.d j) (Z.d i)
  simp only [(hasSum h hf).comp_eq_sum h' hs, fun a => (h a).comp_eq_sum h' hs]
  exact hasSum_sum fun k _ => (hasSum_iff.mp hf k j).post _

lemma pre_hasSum {g : ι → Mat Y Z} (h : F.Nondec) (h' : ∀ i, (g i).Nondec)
    (hg : HasSum g G) : HasSum (fun i => F.comp (g i)) (F.comp G) := by
  rw [hasSum_iff]
  intro i j
  obtain ⟨s, hs⟩ := exists_span Y.toShape (X.d j) (Z.d i)
  simp only [h.comp_eq_sum (hasSum h' hg) hs, fun a => h.comp_eq_sum (h' a) hs]
  exact hasSum_sum fun k _ => (hasSum_iff.mp hg i k).pre _

end Nondec

/-! ### Geometric series -/

def repeatComp (F : Mat X X) : ℕ → Mat X X
  | 0 => id X
  | n+1 => F.comp (repeatComp F n)

@[simp] lemma repeatComp_zero (F : Mat X X) : F.repeatComp 0 = id X := by
  rw [repeatComp]

lemma repeatComp_succ (F : Mat X X) (n : ℕ) :
    F.repeatComp (n+1) = F.comp (F.repeatComp n) := by
  rw [repeatComp]

def geom (F : Mat X X) : Mat X X :=
  ∑' n, F.repeatComp n

variable {F : Mat X X} {q : X.ι → ℝ}

lemma Nondec.repeatComp (h : F.Nondec) (n : ℕ) : (F.repeatComp n).Nondec := by
  induction n with
  | zero => rw [repeatComp_zero]; exact Nondec.id X
  | succ n ih => rw [repeatComp_succ]; exact h.comp ih

lemma Nondec.repeatComp_snoc [IsTopCat C] (h : F.Nondec) (n : ℕ) :
    F.repeatComp (n+1) = (F.repeatComp n).comp F := by
  induction n with
  | zero => simp [repeatComp_succ]
  | succ n ih =>
    rw [repeatComp_succ, ih]
    rw [← h.assoc (h.repeatComp n) h, ← repeatComp_succ, ih]

namespace Raises

variable (h : F.Raises q)
include h

lemma reach {i j} {n : ℕ} (hn : F.repeatComp n i j ≠ 0) :
    q j + n ≤ q i := by
  induction n generalizing j with
  | zero =>
    rw [repeatComp_zero] at hn
    have : i = j := by by_contra he; exact hn (id_ne he)
    simp [this]
  | succ n ih =>
    rw [repeatComp_succ] at hn
    obtain ⟨k,h₁,h₂⟩ := exists_of_comp_ne_zero hn
    rw [Nat.cast_succ, add_comm (n : ℝ), ← add_assoc]
    exact (add_le_add_left (h.step h₁) _).trans (ih h₂)

lemma vanishing (i j n) (hn : n ∉ Finset.range (⌊q i - q j⌋₊ + 1)) :
    F.repeatComp n i j = 0 := by
  by_contra he
  apply hn
  exact Finset.mem_range.mpr (Nat.lt_add_one_iff.mpr
    (Nat.le_floor (le_sub_iff_add_le'.mpr (h.reach he))))

lemma summable_repeatComp : Summable F.repeatComp := by
  rw [summable_iff]
  intro i j
  exact (hasSum_sum_of_ne_finset_zero (h.vanishing i j)).summable

lemma hasSum : HasSum F.repeatComp F.geom :=
  h.summable_repeatComp.hasSum

variable [IsTopCat C]

lemma geom_apply (i j) :
    F.geom i j = ∑ n ∈ Finset.range (⌊q i - q j⌋₊ + 1), F.repeatComp n i j := by
  rw [geom, tsum_apply h.summable_repeatComp]
  exact tsum_eq_sum (h.vanishing i j)

lemma nondec_geom : F.geom.Nondec :=
  Nondec.hasSum h.nondec.repeatComp h.hasSum

lemma geom_eq : F.geom = id X + F.comp F.geom := by
  have hs : HasSum (fun n => F.repeatComp (n+1)) (F.comp F.geom) :=
    (h.nondec.pre_hasSum h.nondec.repeatComp h.hasSum).congr_fun (repeatComp_succ F)
  simpa only [repeatComp_zero] using h.hasSum.unique hs.zero_add

lemma geom_eq' : F.geom = id X + F.geom.comp F := by
  have hs : HasSum (fun n => F.repeatComp (n+1)) (F.geom.comp F) :=
    (Nondec.post_hasSum h.nondec.repeatComp h.hasSum h.nondec).congr_fun
      h.nondec.repeatComp_snoc
  simpa only [repeatComp_zero] using h.hasSum.unique hs.zero_add

lemma comp_geom : (id X - F).comp F.geom = id X := by
  rw [sub_eq_add_neg, add_comp (pair_id_left _) (h.nondec.neg.pair h.nondec_geom),
      id_comp, neg_comp, ← sub_eq_add_neg]
  exact sub_eq_iff_eq_add.mpr h.geom_eq

lemma geom_comp : F.geom.comp (id X - F) = id X := by
  rw [sub_eq_add_neg, comp_add (pair_id_right _) (h.nondec_geom.pair h.nondec.neg),
      comp_id, comp_neg, ← sub_eq_add_neg]
  exact sub_eq_iff_eq_add.mpr h.geom_eq'

lemma geom_step {i j} (he : F.geom i j ≠ 0) : q j ≤ q i := by
  by_contra! h'
  apply he
  rw [h.geom_apply]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_contra hn
  exact not_le_of_gt h' ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (h.reach hn))

lemma geom_sub : (F.geom - id X).Raises q := by
  rw [h.geom_eq, add_sub_cancel_left]
  exact {
    nondec := h.nondec.comp h.nondec_geom
    step := by
      intro i j he
      obtain ⟨_,h₁,h₂⟩ := exists_of_comp_ne_zero he
      exact (h.step h₁).trans (h.geom_step h₂)
  }

end Raises

end Mat

namespace MatSystem

variable {C O : Type*} [Category C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)]
    {S : MatSystem C O} [S.Law] {X : S.Cat} (f : X ⟶ X)
    {q : X.ι → ℝ}

/-- In a matrix category admitting the geometric series, it gives an inverse. -/
@[simps]
def geomIso (h : f.mat.Raises q) (hg : S.good f.mat.geom) : X ≅ X where
  hom := 𝟙 _ - f
  inv := ⟨_, hg⟩
  hom_inv_id := by
    have := Law.isTop S
    exact hom_ext h.comp_geom
  inv_hom_id := by
    have := Law.isTop S
    exact hom_ext h.geom_comp

lemma isIso_sub_of_geom (h : f.mat.Raises q) (hg : S.good f.mat.geom) :
    IsIso (𝟙 _ - f) :=
  (geomIso f h hg).isIso_hom

end MatSystem
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
