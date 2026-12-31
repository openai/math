module

public import OAI.NumberTheory.Langlands.AG.Length
public import OAI.NumberTheory.Langlands.AG.ExactAPI
public import OAI.NumberTheory.Langlands.AG.QC.Abelian

/-!
# Generic length weight and thin objects
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.G.Dev

variable {k : Type} [Field k] {X : Space k} {i : ℤ} {x : X.Pt} {M N P : QC X}

/-- Support dimension < i except possibly x. -/
abbrev Focus (i : ℤ) (x : X.Pt) := QC.CohOn (insert x (dimLE X (i-1)))

abbrev High (i : ℤ) := QC.CohOn (dimLE X i)
abbrev Low (i : ℤ) := High (X := X) (i-1)

lemma rein (hx : iDim x = i) (hm : Focus i x M) : High i M :=
  hm.mono (Set.insert_subset hx.le (dimLE_mono (by omega)))

lemma focusLow (hm : Low i M) (x : X.Pt) : Focus i x M :=
  hm.mono (Set.subset_insert _ _)

lemma highLow (hm : Low i M) : High i M :=
  hm.mono (dimLE_mono (by omega))

/-- Simple in quotient (tracked at x). -/
structure Pearl (i : ℤ) (x : X.Pt) (M : QC X) : Prop where
  dim : iDim x = i
  focus : Focus i x M
  length : M.stalkLength x = 1

lemma Pearl.high (hm : Pearl i x M) : High i M := rein hm.dim hm.focus

def count (i : ℤ) (M : QC X) (x : X.Pt) : ℕ :=
  if iDim x = i then (M.stalkLength x).toNat else 0

def wt (i : ℤ) (M : QC X) : ℕ := ∑ᶠ x, count i M x

open GLengthAPI
variable [FTSep X] [GLengthAPI k]

lemma count_ne (hm : High i M) (x : X.Pt) :
    count i M x ≠ 0 ↔ x ∈ M.smallSupport ∧ iDim x = i := by
  unfold count
  split
  · rename_i h
    simp [h, ne_eq, ENat.toNat_eq_zero, hm.length_ne_top h, length_zero hm.finite]
  · simp [*]

lemma count_finite (hm : High i M) : (Function.support (count i M)).Finite :=
  (M.cycle i).support.finite_toSet.subset fun _ h =>
    (hm.cycle_support _).mpr ((count_ne hm _).mp h)

lemma wt_zero (hm : Low i M) : wt i M = 0 := by
  have : count i M = fun _ => 0 := by
    funext x
    by_contra h
    obtain ⟨h,e⟩ := (count_ne (highLow hm) x).mp h
    have : iDim x ≤ i-1 := hm.support h
    omega
  simp [wt, this]

lemma exists_dim (hm : High i M) (h : wt i M ≠ 0) :
    ∃ x ∈ M.smallSupport, iDim x = i := by
  by_contra! hf
  refine h (wt_zero ⟨hm.finite, fun x hx => ?_⟩)
  show iDim x ≤ i-1
  exact Int.le_sub_one_of_lt (lt_of_le_of_ne (hm.support hx) (hf x hx))

lemma low_of_wt (hm : High i M) (h : wt i M = 0) : Low i M := by
  refine ⟨hm.finite, fun x hx => Int.le_sub_one_of_lt (lt_of_le_of_ne (hm.support hx) fun e => ?_)⟩
  have nz := (count_ne hm x).mpr ⟨hx,e⟩
  rw [wt, finsum_eq_sum _ (count_finite hm)] at h
  exact nz ((Finset.sum_eq_zero_iff_of_nonneg (by intros; omega)).mp h x
    (Set.Finite.mem_toFinset _ |>.mpr nz))

lemma Focus.low (hm : Focus i x M) (h : M.stalkLength x = 0) : Low i M :=
  ⟨hm.finite, fun _ hy => (hm.support hy).resolve_left
    (fun e => (length_zero hm.finite x).mp h (e ▸ hy))⟩

lemma pearl_point (h : iDim x = i) : Pearl i x (pointSheaf x) := by
  have := t0 X
  refine ⟨h, (point_coh x).mono (fun y hy => ?_), point_length x⟩
  by_cases e : x = y
  · simp [e]
  · right
    exact Int.le_sub_one_of_lt ((iDim_lt (dim_finite X) ((pt_le_iff.mpr hy).lt_of_ne e)).trans_eq h)

lemma wt_focus (hm : Focus i x M) (hd : iDim x = i) :
    (wt i M : ℕ∞) = M.stalkLength x := by
  rw [wt, finsum_eq_single _ x, count, ite_eq_left hd,
    ENat.natCast_toNat ((rein hd hm).length_ne_top hd)]
  intro y ne
  by_contra h
  obtain ⟨h,e⟩ := (count_ne (rein hd hm) y).mp h
  have : iDim y ≤ i-1 := (hm.support h).resolve_left ne
  omega

lemma Pearl.weight (hm : Pearl i x M) : wt i M = 1 := by
  exact_mod_cast (wt_focus hm.focus hm.dim).trans hm.length

lemma Pearl.mem (hm : Pearl i x M) : x ∈ M.smallSupport := by
  by_contra h
  simpa [hm.length] using (length_zero hm.focus.finite x).mpr h

lemma Pearl.unique {y : X.Pt} (hm : Pearl i x M) (hn : Pearl i y M) : x = y := by
  by_contra h
  have : iDim x ≤ i-1 := (hn.focus.support hm.mem).resolve_left h
  have := hm.dim
  omega

lemma pearl_of_wt (hm : High i M) (h : wt i M = 1) :
    ∃ x, Pearl i x M := by
  classical
  obtain ⟨x,hx,hd⟩ := exists_dim hm (by omega)
  have hf : Focus i x M := by
    refine ⟨hm.finite, fun y hy => ?_⟩
    by_cases e : y = x
    · simp [e]
    right
    apply Int.le_sub_one_of_lt
    refine lt_of_le_of_ne (hm.support hy) fun dy => ?_
    have nx := (count_ne hm x).mpr ⟨hx, hd⟩
    have ny := (count_ne hm y).mpr ⟨hy, dy⟩
    have : ∑ z ∈ ({y,x} : Finset _), count i M z ≤ wt i M := by
      rw [wt, finsum_eq_sum _ (count_finite hm)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · simp [Set.insert_subset_iff, nx, ny]
      · intros; omega
    simp [h,e] at this
    omega
  exact ⟨x,hd,hf,by rw [← wt_focus hf hd, h, Nat.cast_one]⟩

structure Thin (i : ℤ) (M : QC X) : Prop where
  high : High i M
  wt_le : wt i M ≤ 1

lemma Thin.cases (h : Thin i M) : Low i M ∨ ∃ x, Pearl i x M := by
  rcases lt_or_eq_of_le h.wt_le with h'|h'
  · exact .inl (low_of_wt h.high (by omega))
  · exact .inr (pearl_of_wt h.high h')

lemma thin_low (h : Low i M) : Thin i M :=
  ⟨highLow h, by simp [wt_zero h]⟩

lemma Pearl.thin (h : Pearl i x M) : Thin i M :=
  ⟨h.high, h.weight.le⟩

variable [GBasic k]

lemma wt_ses {a : M ⟶ N} {b : N ⟶ P} (hs : SEPair a b) (hn : High i N) :
    wt i N = wt i M + wt i P := by
  have hm := (sq _).mono _ hs.mono_f hn
  have hp := (sq _).epi _ hs.epi_g hn
  unfold wt
  rw [← finsum_add_distrib (count_finite hm) (count_finite hp)]
  congr 1
  funext x
  unfold count
  split
  · rename_i h
    rw [length_ses hs, ENat.toNat_add (hm.length_ne_top h) (hp.length_ne_top h)]
  · rfl

lemma thin_sq (X : Space k) [FTSep X] (i : ℤ) : K0.SQ (Thin (X := X) i) where
  mono f hf h := by
    refine ⟨(sq _).mono _ hf h.high, le_trans ?_ h.wt_le⟩
    rw [wt_ses (SEPair.cokernel f) h.high]
    omega
  epi f hf h := by
    refine ⟨(sq _).epi _ hf h.high, le_trans ?_ h.wt_le⟩
    rw [wt_ses (SEPair.kernel f) h.high]
    omega

end OAI.NumberTheory.Langlands.AG.G.Dev
