module

public import OAI.NumberTheory.Langlands.AG.SupMul
public import OAI.NumberTheory.Langlands.AG.EulerOn
public import OAI.NumberTheory.Langlands.AG.Chern
import OAI.NumberTheory.Langlands.AG.ZerosTensor
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions

/-! # Euler products and a residual intersection formula -/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.SupMul

open Space locus QC

variable {k : Type} [Field k] {X Y : Space k} {ι : Type}
variable {E : QC X}

/-- Joint vanishing locus. -/
def zeros (x : ι → E.Sec) : List ι → Set X.Pt
  | [] => Set.univ
  | i :: l => (x i).zeroSet ∩ zeros x l

lemma mem_zeros (x : ι → E.Sec) (l : List ι) (a : X.Pt) :
    a ∈ zeros x l ↔ ∀ i ∈ l, a ∈ (x i).zeroSet := by
  induction l with
  | nil => simp [zeros]
  | cons _ _ ih => simpa [zeros] using and_congr Iff.rfl ih

lemma zeros_pull (x : ι → E.Sec) (l : List ι) (f : Y ⟶ X) :
    zeros (fun i ↦ (x i).pull f) l = ptMap f ⁻¹' zeros x l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [zeros, zeros, ih, Sec.zeroSet_pull]; rfl

lemma closed_zeros (he : E.IsBundle) (x : ι → E.Sec) (l : List ι) :
    IsClosed (zeros x l) := by
  induction l with
  | nil => exact isClosed_univ
  | cons _ _ ih => exact (Sec.isClosed_zeroSet _ he).inter ih

section
variable [ChowBM k] [Biv (Space k)] [Orientation k]

abbrev single (x : E.Sec) : Op (incl x.zeroSet) := eulerOn x _

/-- Product of supported Euler operations. -/
def eulerList (x : ι → E.Sec) : (l : List ι) → Op (incl (zeros x l))
  | [] => unit X
  | i :: l => pair (u := zeros x (i :: l)) rfl (single (x i)) (eulerList x l)

variable [CycleAPI k] [FlatAPI k] {r : ℕ}

lemma eulerList_pull [TotalChowAPI k] (he : E.HasRank r) (x : ι → E.Sec) (l : List ι) (f : Y ⟶ X) :
    (eulerList x l).base (pbEq f (zeros_pull x l f).symm) =
      eulerList (fun i ↦ (x i).pull f) l := by
  induction l with
  | nil => exact base_unit _
  | cons i l ih =>
    have e {s} (es : ptMap f ⁻¹' (x i).zeroSet = s) :
        (single (x i)).base (pbEq f es) = eulerOn ((x i).pull f) s := by
      subst s
      exact eulerOn_base he _ f (Sec.isClosed_zeroSet _ he.isBundle) subset_rfl
    erw [eulerList, eulerList, base_pair f (Sec.isClosed_zeroSet _ he.isBundle)
      (closed_zeros he.isBundle _ _) _ rfl (Sec.zeroSet_pull _ _).symm
      (zeros_pull _ _ _).symm (zeros_pull x (i :: l) f).symm,
      e (Sec.zeroSet_pull _ _).symm, ih]
    rfl

lemma erase_single [EulerAPI k] (he : E.HasRank r) (x : E.Sec) :
    erase (single x) = chern E r :=
  eulerOn_top he x (x.isClosed_zeroSet he.isBundle) subset_rfl

lemma erase_eulerList [EulerAPI k] (he : E.HasRank r) (x : ι → E.Sec) (l : List ι) :
    erase (eulerList x l) = (chern E r)^l.length := by
  induction l with
  | nil => rw [List.length_nil, pow_zero]; exact erase_unit _
  | cons i l ih =>
    erw [eulerList, erase_pair ((x i).isClosed_zeroSet he.isBundle)
      (closed_zeros he.isBundle _ _) rfl, ih, erase_single he, List.length_cons, pow_succ]

lemma wide_single [TotalChowAPI k] (he : E.HasRank r) (x : E.Sec) {s} (hs : IsClosed s)
    (h : x.zeroSet ⊆ s) :
    wide h (single x) = eulerOn x s :=
  eulerOn_sub he x (x.isClosed_zeroSet he.isBundle) hs subset_rfl h

omit [Orientation k] [FlatAPI k] in
lemma op_zero {s : Set X.Pt} (h : s = ∅) (α : Op (incl s)) : α = 0 := by
  apply Op.ext
  intro T U _ u v p sq x
  have : Good U := (proper (s := s) (h ▸ isClosed_empty)).rep sq
  suffices ∀ a b : CH U, a = b from this _ _
  intro a b
  obtain ⟨a, rfl⟩ := Cy.classMap_surjective _ a
  obtain ⟨b, rfl⟩ := Cy.classMap_surjective _ b
  congr 1
  ext q
  have e := locus.mem (ptMap v q)
  subst s
  contradiction

end

lemma zero_iso {F : QC X} (e : E ≅ F) (x : E.Sec) :
    (x.map e.hom).zeroSet = x.zeroSet := by
  refine Set.Subset.antisymm ?_ (x.zeroSet_map e.hom)
  simpa only [← Sec.map_comp, e.hom_inv_id, Sec.map_id] using
    (x.map e.hom).zeroSet_map e.inv

private lemma mul_eq (x y : (QC.unit X).Sec) :
    x * y = (x.tensor y).map (tensorLid _).hom := by
  ext
  rw [Sec.eval_mul, Sec.eval_map, Sec.eval_tensor, tensorLid_hom_tmul]
  rfl

lemma zero_pow (x : (QC.unit X).Sec) {n : ℕ} (hn : 0 < n) :
    (x ^ n).zeroSet = x.zeroSet := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one]
  | succ n _ ih => rw [pow_succ, mul_eq, zero_iso, Sec.zeroSet_tensor, ih, Set.union_self]

/-- A common factor D of positive powers with specified residual sections. -/
structure Common (L N : Line X) (D : L.sheaf.Sec) (x : ι → (QC.unit X).Sec)
    (r : ι → N.sheaf.Sec) (n : ι → ℕ) where
  eval : (L.mul N).sheaf ≅ QC.unit X
  pos (i) : 0 < n i
  power (i) : x i ^ n i = (D.tensor (r i)).map eval.hom

namespace Common

variable {L N : Line X} {D : L.sheaf.Sec} {x : ι → (QC.unit X).Sec}
  {r : ι → N.sheaf.Sec} {n : ι → ℕ}
  (h : Common L N D x r n)

include h

lemma zeros_eq (l : List ι) :
    zeros x l = D.zeroSet ∪ zeros r l := by
  induction l with
  | nil => rw [zeros, zeros, Set.union_univ]
  | cons i l ih =>
    erw [zeros, zeros, ← zero_pow _ (h.pos i), h.power, zero_iso, Sec.zeroSet_tensor, ih,
      Set.union_inter_distrib_left]

lemma zero_eq (i : ι) :
    (x i).zeroSet = D.zeroSet ∪ (r i).zeroSet := by
  simpa only [zeros, Set.inter_univ] using h.zeros_eq [i]

lemma left (i : ι) : D.zeroSet ⊆ (x i).zeroSet := by rw [h.zero_eq]; exact Set.subset_union_left
lemma right (i : ι) : (r i).zeroSet ⊆ (x i).zeroSet := by
  rw [h.zero_eq]
  exact Set.subset_union_right

lemma leftList (l) : D.zeroSet ⊆ zeros x l := by rw [h.zeros_eq]; exact Set.subset_union_left
lemma rightList (l) : zeros r l ⊆ zeros x l := by rw [h.zeros_eq]; exact Set.subset_union_right

end Common

private lemma one_rank : (QC.unit X).HasRank 1 := (Line.one X).isLine

variable [ChowBM k] [Biv (Space k)] [Orientation k]

lemma chern_unit [ChernAPI k] (X : Space k) : chern (QC.unit X) 1 = 0 := by
  have e : c1 ((Line.one X).mul (Line.one X)) = c1 (Line.one X) :=
    c1_iso (tensorLid _)
  rw [c1_mul] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

lemma euler_pow [EulerOnAPI k] (x : (QC.unit X).Sec) {n : ℕ} (hn : 0 < n)
    {s : Set X.Pt} (hs : IsClosed s) (hx : x.zeroSet ⊆ s) :
    eulerOn (x ^ n) s = (n : ℚ) • eulerOn x s := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one, Nat.cast_one, one_smul]
  | succ n hn ih =>
    have h : ((QC.unit X).tensor (QC.unit X)).HasRank 1 :=
      ((Line.one X).mul (Line.one X)).isLine
    rw [pow_succ, mul_eq, eulerOn_iso _ h _ hs,
      eulerOn_tensor one_rank one_rank _ _ hs (by rwa [zero_pow _ hn]) hx,
      ih, Nat.cast_succ, add_smul, one_smul]

namespace Common

variable [CycleAPI k] [FlatAPI k] [EulerAPI k] [EulerOnAPI k]
variable {L N : Line X} {D : L.sheaf.Sec} {x : ι → (QC.unit X).Sec}
  {r : ι → N.sheaf.Sec} {n : ι → ℕ} (h : Common L N D x r n)

lemma split (i) :
    (n i : ℚ) • single (x i) = wide (h.left i) (single D) + wide (h.right i) (single (r i)) := by
  have c := (x i).isClosed_zeroSet one_rank.isBundle
  erw [single, ← euler_pow _ (h.pos i) c subset_rfl, h.power, wide_single L.isLine _ c,
    wide_single N.isLine _ c, eulerOn_iso _ (L.mul N).isLine _ c,
    eulerOn_tensor L.isLine N.isLine _ _ c (h.left i) (h.right i)]

/-- Expand the head factor against the residual tail. -/
lemma step (i : ι) (l : List ι) :
    pair (u := zeros x (i :: l)) rfl ((n i : ℚ) • single (x i))
      (wide (h.rightList l) (eulerList r l)) =
    wide (h.leftList _) (act (c1 N ^ l.length) (single D)) +
      wide (h.rightList _) (eulerList r (i :: l)) := by
  have cs := (x i).isClosed_zeroSet one_rank.isBundle
  have ct := closed_zeros one_rank.isBundle x l
  have cv := closed_zeros one_rank.isBundle x (i :: l)
  have cr := closed_zeros N.isLine.isBundle r l
  have cd := D.isClosed_zeroSet L.isLine.isBundle
  refine (wide_id cv _).symm.trans ?_
  erw [wide_pair, cross_wide_right cs cr ct cv, h.split, map_add, LinearMap.add_apply,
    cross_wide_left cd cs cr cv,
    cross_wide_left ((r i).isClosed_zeroSet N.isLine.isBundle) cs cr cv,
    cross_left cd cr cv (h.leftList (i :: l)), erase_eulerList N.isLine, wide_act cd cv,
    eulerList, wide_pair]
  rfl

variable [ChernAPI k]

omit [EulerOnAPI k] in
/-- Any correction supported on D in the tail gives zero, as the head
factor loses its support. -/
lemma cancel (i : ι) (l : List ι) (α : Op (incl D.zeroSet)) :
    pair (u := zeros x (i :: l)) rfl ((n i : ℚ) • single (x i)) (wide (h.leftList l) α) = 0 := by
  have cs := (x i).isClosed_zeroSet one_rank.isBundle
  have ct := closed_zeros one_rank.isBundle x l
  have cv := closed_zeros one_rank.isBundle x (i :: l)
  have cd := D.isClosed_zeroSet L.isLine.isBundle
  refine (wide_id cv _).symm.trans ?_
  erw [wide_pair, cross_wide_right cs cd ct cv, cross_right cs cd cv (h.leftList (i :: l)),
    map_smul, erase_single one_rank, chern_unit, smul_zero, map_zero, LinearMap.zero_apply]

lemma expansion (l : List ι) (hl : l ≠ []) :
    ((l.map n).prod : ℚ) • eulerList x l =
    wide (h.leftList l) (act (c1 N ^ (l.length - 1)) (single D)) +
      wide (h.rightList l) (eulerList r l) := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    erw [eulerList, List.length_cons, Nat.add_sub_cancel, List.map_cons, List.prod_cons,
      Nat.cast_mul,
      mul_smul,
      ← map_smul, ← LinearMap.smul_apply, ← map_smul, ← h.step]
    by_cases hy : l = []
    · subst l
      erw [wide_id isClosed_univ, List.map_nil, List.prod_nil, Nat.cast_one, one_smul]
      rfl
    · erw [ih hy, map_add, h.cancel, zero_add]

include h in
/-- If positive powers of the given functions vary by a common factor,
and the residual sections are jointly basepoint-free,
reduce Euler product to a self-intersection with that factor. -/
lemma residual (l : List ι) (hl : l ≠ []) (hr : zeros r l = ∅) :
    ((l.map n).prod : ℚ) • eulerList x l =
      act ((-c1 L) ^ (l.length - 1)) (eulerOn D _) := by
  have e : c1 (L.mul N) = c1 (Line.one X) := c1_iso h.eval
  rw [c1_mul] at e
  rw [h.expansion l hl, op_zero hr (eulerList r l), map_zero, add_zero,
    wide_act (D.isClosed_zeroSet L.isLine.isBundle) (closed_zeros one_rank.isBundle _ _),
    wide_single L.isLine _ (closed_zeros one_rank.isBundle _ _),
    show -c1 L = c1 N from neg_eq_of_add_eq_zero_right (e.trans (chern_unit X))]

end Common

end OAI.NumberTheory.Langlands.AG.SupMul
