import Mathlib.Analysis.Real.Cardinality
import OAI.CategoryTheory.DG.Grassmann.Basic

/-!
Chain maps are recovered from even-linear maps commuting with generator signs, grading characters
and differential symmetries.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

namespace Grassmann
variable {X Y : Cochain}

inductive Symmetry where
  | flip (a : ℝ)
  | weight (n m : ℤ)
  | diff (a : ℝ) (c : ℂ)

instance : Inv Symmetry := ⟨fun
  | .flip a => .flip a
  | .weight n m => .weight (-n) (-m)
  | .diff a c => .diff a (-c)⟩

instance : InvolutiveInv Symmetry where
  inv_inv
    | .flip _ => rfl
    | .weight n m => by
      change Symmetry.weight (- -n) (- -m) = _
      rw [neg_neg, neg_neg]
    | .diff a c => by
      change Symmetry.diff a (- -c) = _
      rw [neg_neg]

def generatorSign (a : ℝ) (s : Support) : ℂ := if a ∈ s then -1 else 1

lemma generatorSign_symmDiff (a : ℝ) (s t : Support) :
    generatorSign a (s ∆ t) = generatorSign a s * generatorSign a t := by
  by_cases h : a ∈ s <;> by_cases k : a ∈ t <;> simp [generatorSign, Finset.mem_symmDiff, h, k]

def weight (n m : ℤ) (i : Degree) : ℂ := 2 ^ (n * i.1 + m * i.2)

lemma weight_add (n m : ℤ) (i j : Degree) :
    weight n m (i+j) = weight n m i * weight n m j := by
  unfold weight
  rw [← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  ring

@[simp] lemma weight_zero (n m : ℤ) : weight n m 0 = 1 := by simp [weight]

def scale (n m : ℤ) : X →ₗ[ℂ] X :=
  X.cx.sumMaps (fun i => weight n m i • LinearMap.id)

lemma scale_apply {i} {x : X} (hx : x ∈ X.G i) (n m : ℤ) :
    scale n m x = weight n m i • x := by
  rw [scale, X.cx.sumMaps_apply hx]; rfl

lemma scale_parity (n m : ℤ) (x : X) :
    scale n m (X.parity x) = X.parity (scale n m x) := by
  induction x using X.cx.toGrading.induction with
  | A => simp [*]
  | H i x hx =>
    rw [X.parity_G hx, _root_.map_smul, scale_apply hx, _root_.map_smul, X.parity_G hx, smul_comm]

def wedgeDiff (a : ℝ) : Grassmann X →ₗ[ℂ] Grassmann X :=
  extend (fun s => wedgeSign {a} s • (monomial ({a} ∆ s)).comp X.d)

lemma wedgeDiff_monomial (a : ℝ) (s) (x : X) :
    wedgeDiff a (monomial s x) = wedgeSign {a} s • monomial ({a} ∆ s) (X.d x) := by
  induction x using X.cx.toGrading.induction with
  | A => simp [*,smul_add]
  | H i x hx =>
    by_cases h : sign ℂ i = paritySign s
    · rw [wedgeDiff, extend_monomial (matchesParity hx h)]
      rfl
    have h' : sign ℂ (i+step) ≠ paritySign ({a} ∆ s) := by
      simpa [sign_add, paritySign_symmDiff] using h
    rw [monomial_mismatch hx h, monomial_mismatch (X.cx.d_mem hx) h', map_zero, smul_zero]

lemma wedgeDiff_sq (a) (x : Grassmann X) : wedgeDiff a (wedgeDiff a x) = 0 := by
  induction x using induction with
  | add => simp [*]
  | gen => simp [wedgeDiff_monomial]

/-- Fundamental symmetries of the Grassmann model of complexes. -/
def transform : Symmetry → Grassmann X →ₗ[ℂ] Grassmann X
  | .flip a => extend (fun s => generatorSign a s • monomial s)
  | .weight n m => linearMap (scale n m) (scale_parity n m)
  | .diff a c => LinearMap.id + c • wedgeDiff a

lemma transform_flip (a s) (x : X) :
    transform (.flip a) (monomial s x) = generatorSign a s • monomial s x := by
  induction x using X.cx.toGrading.induction with
  | A => simp [*,smul_add]
  | H i x hx =>
    by_cases h : sign ℂ i = paritySign s
    · rw [transform, extend_monomial (matchesParity hx h)]
      rfl
    · rw [monomial_mismatch hx h, map_zero, smul_zero]

lemma coeff_transform_flip (a s) (x : Grassmann X) :
    coeff s (transform (.flip a) x) = generatorSign a s • coeff s x := by
  induction x using induction with
  | add => simp [*,smul_add]
  | gen t x _ =>
    rw [transform_flip, _root_.map_smul]
    by_cases h : t = s
    · rw [h]
    · simp [h]

lemma transform_weight {i} {x : X} (hx : x ∈ X.G i) (n m : ℤ) (s) :
    transform (.weight n m) (monomial s x) = weight n m i • monomial s x := by
  rw [transform, linearMap_monomial, scale_apply hx, _root_.map_smul]

lemma transform_diff (a c) (x : Grassmann X) :
    transform (.diff a c) x = x + c • wedgeDiff a x := rfl

@[simp] lemma transform_retract (t : Symmetry) (x : Grassmann X) :
    transform t⁻¹ (transform t x) = x := by
  cases t with
  | flip a =>
    change transform (.flip a) (transform (.flip a) x) = x
    ext
    rw [coeff_transform_flip, coeff_transform_flip, smul_smul]
    unfold generatorSign
    split <;> simp
  | weight n m =>
    change transform (.weight (-n) (-m)) (transform (.weight n m) x) = x
    induction x using induction_graded with
    | add => simp [*]
    | gen s i x hx _ =>
      rw [transform_weight hx, _root_.map_smul, transform_weight hx, smul_smul]
      have : weight n m i * weight (-n) (-m) i = 1 := by
        unfold weight
        rw [← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
        ring_nf
        simp
      rw [this, one_smul]
  | diff a c =>
    change transform (.diff a (-c)) (transform (.diff a c) x) = x
    simp [transform_diff, wedgeDiff_sq]

@[simp] lemma transform_cancel (t : Symmetry) (x : Grassmann X) :
    transform t (transform t⁻¹ x) = x := by simpa using transform_retract t⁻¹ x

@[simp] lemma transform_map (t : Symmetry) (f : X ⟶ Y) (x : Grassmann X) :
    transform t (map f x) = map f (transform t x) := by
  induction x using induction_graded with
  | add => simp [*]
  | gen s i v hv _ =>
    rw [map_monomial]
    cases t with
    | flip => rw [transform_flip,transform_flip,Grassmann.map_smul,map_monomial]
    | weight => rw [transform_weight hv,transform_weight (x := chainHom f v) ((chainHom f).preservesDegree hv),Grassmann.map_smul,map_monomial]
    | diff => rw [transform_diff,transform_diff,wedgeDiff_monomial,wedgeDiff_monomial,Grassmann.map_add,
        Grassmann.map_smul, Grassmann.map_smul, map_monomial, map_monomial, (chainHom f).commute_d]

lemma wedgeDiff_wedgeMul (a) {s} (hs : paritySign s = 1) (x : Grassmann X) :
    wedgeDiff a (wedgeMul s x) = wedgeMul s (wedgeDiff a x) := by
  induction x using induction with
  | add => simp [*]
  | gen t x _ =>
    rw [wedgeMul_monomial hs, wedgeDiff_monomial, _root_.map_smul, wedgeDiff_monomial,
        _root_.map_smul, wedgeMul_monomial hs,
      smul_smul, smul_smul, ← wedgeSign_assoc, ← wedgeSign_assoc,
      ← symmDiff_assoc, ← symmDiff_assoc, symmDiff_comm s {a}, wedgeSign_even hs]

def Symmetry.wedgeSign (t : Symmetry) (s : Support) : ℂ := match t with
  | .flip a => generatorSign a s
  | _ => 1

lemma wedgeSign_inv (t : Symmetry) (s : Support) : t.wedgeSign s * t⁻¹.wedgeSign s = 1 := by
  cases t with
  | flip a =>
    change generatorSign a s * generatorSign a s = 1
    unfold generatorSign
    split <;> simp
  | _ => exact one_mul _

lemma transform_wedgeMul (t : Symmetry) {s} (hs : paritySign s = 1) (x : Grassmann X) :
    transform t (wedgeMul s x) = t.wedgeSign s • wedgeMul s (transform t x) := by
  cases t with
  | flip a =>
    induction x using induction with
    | add => simp [*,smul_add]
    | gen u x _ =>
      rw [transform_flip, _root_.map_smul, wedgeMul_monomial hs, _root_.map_smul, transform_flip,
        generatorSign_symmDiff, Symmetry.wedgeSign, smul_comm (wedgeSign s u), mul_smul]

  | weight =>
    simp only [Symmetry.wedgeSign, one_smul, transform]
    exact (evenLinear_linearMap _ _).wedgeMul hs x
  | diff =>
    simp only [transform_diff, wedgeDiff_wedgeMul _ hs, Symmetry.wedgeSign, one_smul,
        _root_.map_add, _root_.map_smul]

end Grassmann
open Grassmann
variable {X Y : Cochain}

/-- For proving compatibility with `transform` by uniqueness on generators. -/
lemma EvenLinear.conj {f : Grassmann X → Grassmann Y} (hf : EvenLinear f) (t : Symmetry) :
    EvenLinear (fun x => transform t⁻¹ (f (transform t x))) where
  add _ _ := by rw [_root_.map_add,hf.add,_root_.map_add]
  smul _ _ := by rw [_root_.map_smul,hf.smul,_root_.map_smul]
  wedgeMul h _ := by
    rw [transform_wedgeMul _ h, hf.smul, hf.wedgeMul h, _root_.map_smul, transform_wedgeMul _ h,
        smul_smul,
      wedgeSign_inv, one_smul]

end

end OAI.CategoryTheory.DG

/-! Soft + commutes with turns iff chain map. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

namespace Grassmann
variable {X Y : Cochain}

lemma isolate (x : Grassmann X) (s : Support)
    (h : ∀ a, transform (.flip a) x = generatorSign a s • x) :
    monomial s (coeff s x) = x := by
  ext t
  rw [coeff_monomial, parityProj_eq (coeff_spec _ _)]
  split
  · subst t; rfl
  · rename_i ne
    symm
    by_contra hn
    apply ne
    ext a
    have h₁ := congrArg (coeff t) (h a)
    rw [coeff_transform_flip, _root_.map_smul] at h₁
    have e := (smul_left_inj hn).mp h₁
    unfold generatorSign at e
    split_ifs at e <;> first | tauto | norm_num at e

lemma weight_ext {i j : Degree} (h : ∀ n m, weight n m i = weight n m j) : i = j := by
  have inj : ∀ a b : ℤ, (2 : ℂ) ^ a = (2 : ℂ) ^ b → a = b := by
    intro a b e
    apply (zpow_right_strictMono₀ (by norm_num : 1 < (2 : ℝ))).injective
    change (2 : ℝ) ^ a = (2 : ℝ) ^ b
    apply Complex.ofReal_injective
    push_cast
    exact e
  ext
  · apply inj; simpa [weight] using h 1 0
  · apply inj; simpa [weight] using h 0 1

lemma proj_scale (i) (n m) (x : X) :
    X.cx.proj i (scale n m x) = weight n m i • X.cx.proj i x := by
  induction x using X.cx.toGrading.induction with
  | A => simp [*,smul_add]
  | H j x hx =>
    rw [scale_apply hx, _root_.map_smul]
    by_cases h : i = j
    · rw [h]
    · simp [X.cx.toGrading.proj_eq_zero_of_ne h hx]

lemma graded_of_scale (x : X) (i)
    (h : ∀ n m, scale n m x = weight n m i • x) : x ∈ X.G i := by
  refine X.cx.toGrading.induction_proj (fun x => x ∈ X.G i) (X.G i).zero_mem
    (fun _ _ => (X.G i).add_mem) _ (fun j => ?_)
  by_cases hi : j = i
  · subst j; exact ⟨_, rfl⟩
  suffices X.cx.proj j x = 0 from this.symm ▸ (X.G i).zero_mem
  by_contra hn
  apply hi
  apply weight_ext
  intro n m
  apply (smul_left_inj hn).mp
  rw [← proj_scale, h, _root_.map_smul]

lemma coeff_graded (x : Grassmann X) (i)
    (h : ∀ n m, transform (.weight n m) x = weight n m i • x) (s : Support) :
    coeff s x ∈ X.G i := by
  apply graded_of_scale
  intro n m
  have e := congrArg (coeff s) (h n m)
  rw [transform, coeff_linearMap, _root_.map_smul] at e
  exact e

lemma coeff_wedgeMul {s : Support} (hs : paritySign s = 1) (t : Support) (x : Grassmann X) :
    coeff (s ∆ t) (wedgeMul s x) = wedgeSign s t • coeff t x := by
  induction x using induction with
  | add => simp [*,smul_add]
  | gen u x hx =>
    rw [wedgeMul_monomial hs, _root_.map_smul, coeff_monomial, coeff_monomial,
      parityProj_eq (by rw [hx,paritySign_symmDiff,hs,one_mul]),parityProj_eq hx]
    by_cases h : u = t
    · simp [h]
    have h' : s ∆ u ≠ s ∆ t := by
      intro e
      have := congrArg (fun z => s ∆ z) e
      exact h (by simpa using this)
    rw [ite_eq_right h', ite_eq_right h, smul_zero, smul_zero]

local instance : Infinite ℝ := Infinite.of_injective _ Nat.cast_injective

lemma grow_support (s : Support) (i : Degree) : ∃ u, s ⊆ u ∧ paritySign u = sign ℂ i := by
  by_cases h : paritySign s = sign ℂ i
  · exact ⟨s, le_rfl, h⟩
  obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset s
  refine ⟨{r} ∆ s, fun a ha => Finset.mem_symmDiff.mpr (.inr ⟨ha, ?_⟩), ?_⟩
  · simpa using (by rintro rfl; contradiction : a ≠ r)
  · rw [paritySign_symmDiff, paritySign_singleton]
    rcases eps_cases i with g | g <;> rcases paritySign_cases s with k | k <;>
      rw [g, k] at h ⊢ <;> simp_all

variable {f : Grassmann X → Grassmann Y}

def extract (hf : EvenLinear f) : X →ₗ[ℂ] Y :=
  X.cx.sumMaps (fun i => (coeff (exists_support i).choose).comp
    (hf.linear.comp (monomial (exists_support i).choose)))

lemma diagonal_grow (hf : EvenLinear f) {s t : Support} (h : s ⊆ t)
    (g : paritySign s = paritySign t)
    (x : X) :
    coeff s (f (monomial s x)) = coeff t (f (monomial t x)) := by
  have e : paritySign (s ∆ t) = 1 := by rw [paritySign_symmDiff,g,paritySign_mul_self]
  have dis : Disjoint (s ∆ t) s := by
    rw [symmDiff_of_le h]
    exact Finset.disjoint_sdiff.symm
  apply (smul_right_inj (wedgeSign_ne dis)).mp
  rw [← coeff_wedgeMul e, ← hf.wedgeMul e, wedgeMul_monomial e, hf.smul, _root_.map_smul,
    symmDiff_comm (s ∆ t) s, symmDiff_symmDiff_cancel_left]

lemma extract_apply (hf : EvenLinear f) {x : X} {i} (hx : x ∈ X.G i)
    {s} (hs : paritySign s = sign ℂ i) :
    extract hf x = coeff s (f (monomial s x)) := by
  rw [extract, X.cx.sumMaps_apply hx]
  let t := (exists_support i).choose
  change coeff t (f (monomial t x)) = _
  obtain ⟨u, hu, ku⟩ := grow_support (t ∪ s) i
  rw [diagonal_grow hf (s := t)
        (Finset.Subset.trans Finset.subset_union_left hu)
        ((exists_support i).choose_spec.trans ku.symm),
      diagonal_grow hf (s := s)
        (Finset.Subset.trans Finset.subset_union_right hu) (hs.trans ku.symm)]

section
variable (hf : EvenLinear f) (ht : ∀ t x, transform t (f x) = f (transform t x))
include ht

lemma extract_graded {i} {x : X} (hx : x ∈ X.G i) : extract hf x ∈ Y.G i := by
  obtain ⟨s, hs⟩ := exists_support i
  rw [extract_apply hf hx hs]
  exact coeff_graded _ i (fun n m => by rw [ht, transform_weight hx, hf.smul]) _

lemma monomial_extract {i} {x : X} (hx : x ∈ X.G i) {s} (hs : paritySign s = sign ℂ i) :
    monomial s (extract hf x) = f (monomial s x) := by
  rw [extract_apply hf hx hs]
  exact isolate _ _ (fun a => by rw [ht, transform_flip, hf.smul])

include hf in
lemma wedgeDiff_through (a) (x : Grassmann X) : wedgeDiff a (f x) = f (wedgeDiff a x) := by
  have e := ht (.diff a 1) x
  rw [transform_diff, transform_diff, one_smul, one_smul, hf.add] at e
  exact add_left_cancel e

lemma extract_diff (x : X) : extract hf (X.d x) = Y.d (extract hf x) := by
  induction x using X.cx.toGrading.induction with
  | A => simp [*]
  | H i x hx =>
    obtain ⟨s, hs⟩ := exists_support i
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset s
    have k : Disjoint ({a} : Support) s := by simpa
    have m : paritySign ({a} ∆ s) = sign ℂ (i + step) := by
      rw [paritySign_symmDiff, paritySign_singleton, hs, sign_add, sign_step, mul_comm]
    have e := wedgeDiff_through hf ht a (monomial s x)
    rw [← monomial_extract hf ht hx hs, wedgeDiff_monomial, wedgeDiff_monomial, hf.smul] at e
    have g := congrArg (coeff ({a} ∆ s)) ((smul_right_inj (wedgeSign_ne k)).mp e)
    rw [coeff_same (matchesParity (Y.cx.d_mem (extract_graded hf ht hx)) m.symm)] at g
    exact (extract_apply hf (X.cx.d_mem hx) m).trans g.symm

end

def form (f : Grassmann X → Grassmann Y) (hf : EvenLinear f) (ht : ∀ t x, transform t (f x) =
      f (transform t x)) :
    X ⟶ Y :=
  (⟨extract hf, fun _ _ hx => extract_graded hf ht hx, extract_diff hf ht⟩ : Hom X Y)

@[simp] lemma map_form (hf : EvenLinear f) (ht : ∀ t x, transform t (f x) = f (transform t x))
    (x : Grassmann X) : map (form f hf ht) x = f x := by
  induction x using induction_graded with
  | gen s i x hx h => rw [map_monomial]; exact monomial_extract hf ht hx h.symm
  | add => simp [*,hf.add]

end Grassmann

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

namespace Grassmann
variable {X : Cochain}

structure OddPair where
  l : Support
  r : Support
  left_odd : paritySign l = -1
  right_odd : paritySign r = -1
  wedgeSign_one : wedgeSign l r = 1

namespace OddPair

def support (a : OddPair) : Support := a.l ∆ a.r

lemma paritySign_support (a : OddPair) : paritySign a.support = 1 := by
  simp [support, paritySign_symmDiff, a.left_odd, a.right_odd]

lemma exists_pair {s t : Support} (hs : paritySign s = -1) (ht : paritySign t = -1)
    (d : Disjoint s t) :
    ∃ a : OddPair, a.support = s ∆ t := by
  have e : wedgeSign s t = 1 ∨ wedgeSign s t = -1 := by
    rw [wedgeSign, ite_eq_left d]
    exact neg_one_pow_eq_or _ _
  rcases e with e | e
  · exact ⟨⟨s, t, hs, ht, e⟩, rfl⟩
  · have g : wedgeSign t s = 1 := by rw [wedgeSign_odd ht s,hs,e]; ring
    exact ⟨⟨t, s, ht, hs, g⟩, symmDiff_comm t s⟩

private lemma fresh {S : Set ℝ} (h : S.Countable) : ∃ x, x ∉ S :=
  (Set.ne_univ_iff_exists_notMem _).mp (fun e => Set.not_countable_univ (e ▸ h))

lemma exists_disjoint_many {S : Set Support} (h : S.Countable) :
    ∃ a : OddPair, ∀ s ∈ S, Disjoint a.support s := by
  have k : (⋃ s ∈ S, (s : Set ℝ)).Countable :=
    h.biUnion (fun s _ => Finset.countable_toSet s)
  obtain ⟨r, hr⟩ := fresh k
  obtain ⟨t, ht⟩ := fresh (k.insert r)
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Finset.mem_coe, not_or, not_exists] at hr ht
  obtain ⟨a, e⟩ :=
    exists_pair (paritySign_singleton t) (paritySign_singleton r) (by simpa using ht.1)
  refine ⟨a, fun s hs => ?_⟩
  rw [e, Finset.disjoint_left]
  intro x hx
  rw [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_singleton] at hx
  rcases hx with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact ht.2 s hs
  · exact hr s hs

lemma exists_disjoint (s : Support) : ∃ a : OddPair, Disjoint a.support s := by
  simpa using exists_disjoint_many (Set.countable_singleton s)

lemma ext_wedgeMul {x y : Grassmann X} (h : ∀ a : OddPair, wedgeMul a.support x =
      wedgeMul a.support y) :
    x = y := by
  ext s
  obtain ⟨a, d⟩ := exists_disjoint s
  apply (smul_right_inj (wedgeSign_ne d)).mp
  rw [← coeff_wedgeMul a.paritySign_support, h, coeff_wedgeMul a.paritySign_support]

variable (x : OddPair → Grassmann X)
  (h : ∀ a b, wedgeMul a.support (x b) = wedgeMul b.support (x a))
include h

private lemma coeff_independent (s : Support) (v : X) (a b : OddPair)
    (ha : coeff (a.support ∆ s) (x a) = wedgeSign a.support s • v)
    (d : Disjoint a.support (b.support ∆ s)) :
    coeff (b.support ∆ s) (x b) = wedgeSign b.support s • v := by
  apply (smul_right_inj (wedgeSign_ne d)).mp
  rw [← coeff_wedgeMul a.paritySign_support, h, ← symmDiff_assoc,
    symmDiff_comm a.support b.support, symmDiff_assoc,
    coeff_wedgeMul b.paritySign_support, ha, smul_smul, smul_smul,
    mul_comm (wedgeSign b.support (a.support ∆ s)), mul_comm (wedgeSign a.support (b.support ∆ s)),
    ← wedgeSign_assoc, ← wedgeSign_assoc, symmDiff_comm b.support a.support, wedgeSign_even b.paritySign_support a.support]

private lemma exists_coeff (s : Support) :
    ∃ v : X, X.parity v = paritySign s • v ∧
      ∀ b : OddPair, coeff (b.support ∆ s) (x b) = wedgeSign b.support s • v := by
  obtain ⟨a, d⟩ := exists_disjoint s
  let v := (wedgeSign a.support s)⁻¹ • coeff (a.support ∆ s) (x a)
  refine ⟨v, ?_, fun b => ?_⟩
  · unfold v
    rw [_root_.map_smul, coeff_spec, paritySign_symmDiff, a.paritySign_support, one_mul, smul_comm]
  · have ha : coeff (a.support ∆ s) (x a) = wedgeSign a.support s • v := by
      unfold v; rw [smul_smul, mul_inv_cancel₀ (wedgeSign_ne d), one_smul]
    obtain ⟨c, e⟩ := exists_disjoint (a.support ∪ (b.support ∆ s))
    rw [Finset.disjoint_union_right] at e
    refine coeff_independent x h s v c b (coeff_independent x h s v a c ha ?_) e.2
    rw [Finset.disjoint_left]
    intro r hr k
    rcases Finset.mem_symmDiff.mp k with g | g
    · exact Finset.disjoint_left.mp e.1 g.1 hr
    · exact Finset.disjoint_left.mp d hr g.1

lemma exists_of_compatible : ∃ y : Grassmann X, ∀ a : OddPair, wedgeMul a.support y = x a := by
  choose v hv ev using exists_coeff x h
  have fin : (Function.support v).Finite := by
    by_contra k
    obtain ⟨S, sub, cs, inf⟩ := Set.Infinite.exists_subset_countable_infinite k
    obtain ⟨a, d⟩ := exists_disjoint_many cs
    have fk : ((fun s => a.support ∆ s) '' S).Finite := by
      refine (val (x a)).support.finite_toSet.subset ?_
      rintro _ ⟨s, hs, rfl⟩
      refine Finsupp.mem_support_iff.mpr ?_
      change coeff (a.support ∆ s) (x a) ≠ 0
      rw [ev s a]
      exact smul_ne_zero (wedgeSign_ne (d s hs)) (sub hs)
    apply inf
    apply Set.Finite.of_finite_image fk
    intro r _ s _ e
    change a.support ∆ r = a.support ∆ s at e
    rw [← symmDiff_symmDiff_cancel_left a.support r, e, symmDiff_symmDiff_cancel_left]
  let y : Grassmann X := ⟨Finsupp.ofSupportFinite v fin, hv⟩
  refine ⟨y, fun a => ?_⟩
  ext s
  rw [← symmDiff_symmDiff_cancel_left a.support s, coeff_wedgeMul a.paritySign_support, ev]
  rfl

end OddPair

end Grassmann

end

end OAI.CategoryTheory.DG
