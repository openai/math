module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade.Part
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Monomial bases

Products in increasing order, indexed by finite sets.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

variable {ι : Type*} [LinearOrder ι]

section OrderedProduct

variable {A B : Type*} [Monoid A] [Monoid B]

/-- Product in increasing order. -/
@[expose] def pword (v : ι → A) (s : Finset ι) : A := ((s.sort (· ≤ ·)).map v).prod

@[simp] lemma pword_empty (v : ι → A) : pword v ∅ = 1 := by simp [pword]
@[simp] lemma pword_singleton (v : ι → A) (i) : pword v {i} = v i := by simp [pword]

lemma map_pword {H : Type*} [FunLike H A B] [MonoidHomClass H A B] (f : H) (v : ι → A)
    (s) : f (pword v s) = pword (fun i => f (v i)) s := by simp [pword,map_list_prod,Function.comp_def]

lemma pword_congr {v w : ι → A} {s : Finset ι} (h : ∀ i ∈ s, v i = w i) :
    pword v s = pword w s := by
  unfold pword
  congr 1
  simpa [List.map_inj_left]

lemma sort_insert_lt {i} {s : Finset ι} (h : ∀ j ∈ s, i < j) :
    (insert i s).sort (· ≤ ·) = i :: s.sort (· ≤ ·) :=
  Finset.sort_insert _ (fun j hj => (h j hj).le) (fun hi => lt_irrefl _ (h i hi))

lemma pword_insert (v : ι → A) {i : ι} {s : Finset ι} (h : ∀ j ∈ s, i < j) :
    pword v (insert i s) = v i * pword v s := by simp [pword,sort_insert_lt h]

lemma pword_union (v : ι → A) {s t : Finset ι} (h : ∀ i ∈ s, ∀ j ∈ t, i < j) :
    pword v (s ∪ t) = pword v s * pword v t := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    have g : ∀ j ∈ s ∪ t, i < j := by
      simp only [Finset.mem_union]
      exact fun j => Or.rec (hi j) (h.1 j)
    rw [Finset.insert_union,pword_insert _ g,pword_insert _ hi,ih h.2,mul_assoc]

lemma pword_image {κ : Type*} [LinearOrder κ] {f : κ → ι} (hf : StrictMono f)
    (v : ι → A) (s : Finset κ) :
    pword v (s.image f) = pword (v ∘ f) s := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert i s hi ih =>
    have h : ∀ j ∈ s.image f, f i < j := by
      intro j hj; obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj; exact hf (hi k hk)
    rw [Finset.image_insert,pword_insert _ h,pword_insert _ hi,ih]
    rfl

lemma sort_ofFn (s : Finset ι) {n} (h : s.card = n) :
    s.sort (· ≤ ·) = List.ofFn (s.orderEmbOfFin h) := by
  rw [← Finset.listMap_orderEmbOfFin_finRange s h]
  simp [List.finRange,List.map_ofFn,Function.comp_def]

lemma pword_ofFn (v : ι → A) (s : Finset ι) {n} (h : s.card = n) :
    pword v s = (List.ofFn (v ∘ s.orderEmbOfFin h)).prod := by
  rw [pword,sort_ofFn s h,List.map_ofFn]

lemma Tint.deg_pword {R : Type} [Ring R] [Algebra ℂ R] (c : Tint R) {v : ι → R} {d : ι → ℤ}
    {s : Finset ι} (h : ∀ i ∈ s, c.Deg (d i) (v i)) : c.Deg (∑ i ∈ s, d i) (pword v s) := by
  induction s using Finset.induction_on_min with
  | empty => simpa using c.deg_one
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [pword_insert _ hi,Finset.sum_insert (fun hip => lt_irrefl _ (hi i hip))]
    exact h.1.mul (ih h.2)

end OrderedProduct

namespace Blade

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable (v : ι → Cov E) {s t : Finset ι} {i : ι}

/-- Ordered monomial. -/
@[expose] def mono (s : Finset ι) : Blade E := pword (fun i => of (v i)) s

@[simp] lemma mono_empty : mono v ∅ = 1 := pword_empty _
@[simp] lemma mono_singleton (i) : mono v {i} = of (v i) := pword_singleton _ i

lemma mono_wedge {n} (h : s.card = n) :
    mono v s = wedge n (v ∘ s.orderEmbOfFin h) := by
  rw [mono,pword_ofFn _ _ h,wedge_apply]
  rfl

lemma deg_mono (s) : Deg s.card (mono v s) := by
  rw [mono_wedge v rfl]
  exact deg_wedge _

lemma mono_insert (h : ∀ j ∈ s, i < j) : mono v (insert i s) = of (v i) * mono v s :=
  pword_insert _ h

lemma map_mono (f : Cov E →ₗ[ℂ] Cov F) (s) :
    map f (mono v s) = mono (fun i => f (v i)) s := by simp [mono,map_pword]

lemma pull_mono (f : F →ₗ[ℝ] E) (s) :
    pull f (mono v s) = mono (fun i => (v i).comp f) s := by simp [mono,map_pword]

lemma bar_mono (s) : bar (mono v s) = mono (fun i => barCov (v i)) s := by simp [mono,map_pword]

lemma of_mul_mono_zero (h : i ∈ s) : of (v i) * mono v s = 0 := by
  induction s using Finset.induction_on_min with
  | empty => simp at h
  | insert j s hj ih =>
    rw [mono_insert _ hj,← mul_assoc]
    rcases Finset.mem_insert.mp h with rfl|h
    · rw [of_sq,zero_mul]
    · rw [of_swap,neg_mul,mul_assoc,ih h,mul_zero,neg_zero]

/-- Number of indices to cross when multiplying `i` by `s`. -/
@[expose] def crossings (i : ι) (s : Finset ι) := (s.filter (· < i)).card

lemma crossings_union (i : ι) (d : Disjoint s t) :
    crossings i (s ∪ t) = crossings i s + crossings i t := by
  unfold crossings
  rw [Finset.filter_union,Finset.card_union_of_disjoint
    (d.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]

lemma crossings_insert_lt {j : ι} (hj : j ∉ s) (h : j < i) :
    crossings i (insert j s) = crossings i s + 1 := by
  unfold crossings
  rw [Finset.filter_insert,_root_.ite_eq_left h, Finset.card_insert_of_notMem]
  simp [hj]

lemma crossings_zero (h : ∀ j ∈ s, i ≤ j) : crossings i s = 0 := by
  unfold crossings
  simpa [Finset.filter_eq_empty_iff] using h

lemma of_mul_mono (hi : i ∉ s) :
    of (v i) * mono v s = (-1:ℂ)^crossings i s • mono v (insert i s) := by
  induction s using Finset.induction_on_min with
  | empty => simp [crossings]
  | insert j s hj ih =>
    simp only [Finset.mem_insert, not_or] at hi
    rcases lt_or_gt_of_ne hi.1 with h|h
    · have g : ∀ k ∈ insert j s, i < k := by
        simp only [Finset.forall_mem_insert]
        exact ⟨h,fun k hk => h.trans (hj k hk)⟩
      rw [mono_insert _ g,crossings_zero (fun k hk => (g k hk).le),pow_zero,one_smul]
    · have g : ∀ k ∈ insert i s, j < k := by simpa using And.intro h hj
      rw [crossings_insert_lt (fun hs => lt_irrefl _ (hj j hs)) h,Finset.insert_comm,
        mono_insert _ g, mono_insert _ hj,← mul_assoc,of_swap, neg_mul,mul_assoc,ih hi.2]
      simp [pow_succ]

lemma mono_insert_any (hi : i ∉ s) :
    mono v (insert i s) = (-1:ℂ)^crossings i s • (of (v i) * mono v s) := by
  rw [of_mul_mono _ hi,smul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul]

lemma mono_mul_zero (h : ¬Disjoint s t) : mono v s * mono v t = 0 := by
  obtain ⟨i,hs,ht⟩ := Finset.not_disjoint_iff.mp h
  rw [← Finset.insert_erase hs,mono_insert_any _ (Finset.notMem_erase _ _),
    smul_mul_assoc,mul_assoc]
  -- move generator to the right
  rw [← mul_assoc,of_mul,mul_assoc,of_mul_mono_zero _ ht,mul_zero,smul_zero]

lemma mono_mul (h : Disjoint s t) :
    mono v s * mono v t = (-1:ℂ)^(∑ i ∈ s, crossings i t) • mono v (s ∪ t) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨ht,d⟩ := Finset.disjoint_insert_left.mp h
    have hs : i ∉ s := fun hm => lt_irrefl _ (hi i hm)
    rw [mono_insert _ hi,mul_assoc,ih d,mul_smul_comm,of_mul_mono _ (by simp [hs,ht]),
      crossings_union i d,crossings_zero (fun j hj => (hi j hj).le),zero_add,
      Finset.sum_insert hs,add_comm,smul_smul,← pow_add,Finset.insert_union]

lemma contract_mono (u : CVec E) (s) :
    contract u (mono v s) =
      ∑ i ∈ s, ((-1:ℂ)^crossings i s * u (v i)) • mono v (s.erase i) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert i s hi ih =>
    have hs : i ∉ s := fun hm => lt_irrefl _ (hi i hm)
    have h0 : crossings i (insert i s) = 0 := by
      apply crossings_zero
      simpa using fun j hj => (hi j hj).le
    rw [mono_insert _ hi,contract_of_mul,ih,Finset.sum_insert hs,h0,pow_zero,one_mul,
      Finset.erase_insert hs,sub_eq_add_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)
    have g : ∀ k ∈ s.erase j, i < k := fun k hk => hi k (Finset.mem_of_mem_erase hk)
    rw [crossings_insert_lt hs (hi j hj),pow_succ,Finset.erase_insert_of_ne (hi j hj).ne,
      mono_insert _ g,mul_smul_comm]
    simp

/-- Ordered contractions pair dually with monomials. -/
lemma scan_mono_dual (u : ι → CVec E) (h : ∀ i j, u i (v j) = if i = j then 1 else 0)
    (s t : Finset ι) :
    scan ((s.sort (· ≤ ·)).map u) (mono v t) = if s = t then 1 else 0 := by
  by_cases e : s.card = t.card
  · rw [sort_ofFn s e,List.map_ofFn,mono_wedge _ rfl,scan_wedge]
    obtain rfl|ne := eq_or_ne s t
    · rw [_root_.ite_eq_left rfl,← Matrix.det_one (R := ℂ) (n := Fin s.card)]
      congr 1
      ext i j
      simp [h,Matrix.one_apply,eq_comm]
    · rw [_root_.ite_eq_right ne]
      obtain ⟨x,hx,ht⟩ : ∃ x ∈ s, x ∉ t := by
        by_contra! hst
        exact ne (Finset.eq_of_subset_of_card_le (fun x hx => hst x hx) e.ge)
      obtain ⟨j,rfl⟩ : x ∈ Set.range (s.orderEmbOfFin e) := by simpa
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro i
      simp only [Matrix.of_apply,Function.comp_apply,h]
      apply _root_.ite_eq_right
      intro w
      exact ht (w.symm ▸ t.orderEmbOfFin_mem rfl i)
  · rw [_root_.ite_eq_right (fun d => e (congrArg _ d))]
    apply scan_zero_of_deg (deg_mono _ _)
    simpa using Ne.symm e

lemma linearIndependent_mono (hv : LinearIndependent ℂ v) :
    LinearIndependent ℂ (mono v) := by
  obtain ⟨g,hg⟩ := hv.repr.exists_extend
  let u (i) : CVec E := (Finsupp.lapply i).comp g
  have h (i j) : u i (v j) = if i = j then 1 else 0 := by
    let x : Submodule.span ℂ (Set.range v) := ⟨v j, Submodule.subset_span ⟨j,rfl⟩⟩
    have e : g (v j) = Finsupp.single j 1 :=
      (DFunLike.congr_fun hg x).trans (hv.repr_eq_single _ _ rfl)
    change g (v j) i = _
    simp [e,Finsupp.single_apply,eq_comm]
  rw [linearIndependent_iff']
  intro S f hf s hs
  have := congrArg (scan ((s.sort (· ≤ ·)).map u)) hf
  simpa [scan_mono_dual v u h,hs] using this

open Submodule

lemma mem_span_mono_mul {a b} (ha : a ∈ span ℂ (Set.range (mono v)))
    (hb : b ∈ span ℂ (Set.range (mono v))) :
    a * b ∈ span ℂ (Set.range (mono v)) := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ p q => rw [add_mul]; exact add_mem p q
  | smul _ _ _ p => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ p
  | mem x hx =>
    induction hb using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ p q => rw [mul_add]; exact add_mem p q
    | smul _ _ _ p => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ p
    | mem y hy =>
      obtain ⟨s,rfl⟩ := hx
      obtain ⟨t,rfl⟩ := hy
      by_cases d : Disjoint s t
      · rw [mono_mul _ d]
        exact Submodule.smul_mem _ _ (subset_span ⟨_,rfl⟩)
      · rw [mono_mul_zero _ d]
        exact zero_mem _

lemma one_mem_span_mono : 1 ∈ span ℂ (Set.range (mono v)) :=
  subset_span ⟨∅,mono_empty _⟩

lemma of_mem_span_mono {l} (h : l ∈ span ℂ (Set.range v)) :
    of l ∈ span ℂ (Set.range (mono v)) := by
  suffices span ℂ (Set.range v) ≤ comap of (span ℂ (Set.range (mono v))) from this h
  rw [span_le]
  rintro _ ⟨i,rfl⟩
  exact mem_comap.mpr (subset_span ⟨_,mono_singleton _ i⟩)

lemma span_mono_top (h : span ℂ (Set.range v) = ⊤) :
    span ℂ (Set.range (mono v)) = ⊤ := by
  apply eq_top_iff.mpr
  intro a ha
  clear ha
  induction a using Blade.induction with
  | scalar => exact Submodule.smul_mem _ _ (one_mem_span_mono v)
  | add _ _ p q => exact add_mem p q
  | mul _ _ p => exact mem_span_mono_mul _ (of_mem_span_mono v (by rw [h]; trivial)) p

open Module

variable (b : Basis ι ℂ (Cov E))

/-- Ordered monomial basis. -/
def basis : Basis (Finset ι) ℂ (Blade E) :=
  Basis.mk (linearIndependent_mono b b.linearIndependent) (span_mono_top b b.span_eq).ge

@[simp] lemma basis_apply (s) : basis b s = mono b s := by simp [basis]

lemma basis_coord (u : ι → CVec E) (h : ∀ i j, u i (b j) = if i = j then 1 else 0) (s) :
    (basis b).coord s = scan ((s.sort (· ≤ ·)).map u) := by
  apply (basis b).ext
  intro t
  rw [Basis.coord_apply,Basis.repr_self,basis_apply,scan_mono_dual b u h]
  simp [Finsupp.single_apply,eq_comm]

@[simp] lemma basis_repr_mono (s) :
    (basis b).repr (mono b s) = Finsupp.single s 1 := by
  rw [← basis_apply, Basis.repr_self]

@[elab_as_elim]
lemma mono_induction {P : Blade E → Prop}
    (term : ∀ s, P (mono b s))
    (add : ∀ a a', P a → P a' → P (a+a'))
    (smul : ∀ z : ℂ, ∀ a, P a → P (z • a))
    (a) : P a := by
  have h : a ∈ span ℂ (Set.range (mono b)) := by rw [span_mono_top b b.span_eq]; trivial
  induction h using Submodule.span_induction with
  | mem _ hx => obtain ⟨s,rfl⟩ := hx; exact term s
  | zero => simpa using smul 0 _ (term ∅)
  | add _ _ _ _ p q => exact add _ _ p q
  | smul _ _ _ p => exact smul _ _ p

end Blade
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
