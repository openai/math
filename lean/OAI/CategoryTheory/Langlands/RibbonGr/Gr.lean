module

public import Mathlib.Algebra.BigOperators.Finprod
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import OAI.NumberTheory.Langlands.AcReassociation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# The ℝ-grading construction on additive categories

Rather than finitely supported functions `ℝ → C`, we use finitely supported
families of orthogonal projectors on an object summing to the identity.
The forgetful functor `U` can then strictly preserve tensor structure.
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.RibbonGr

open NumberTheory.Langlands
open scoped Ac

variable {C D : Ac}

structure Decomp (X : C) where
  p : ℝ → Mor X X
  orth (i j : ℝ) : p i ≫ₐ p j = if i = j then p i else 0
  exists_sum : ∃ s : Finset ℝ, ∑ i ∈ s, p i = aid _

namespace Decomp
variable {X Y Z : C}

def single (X : C) (i : ℝ) : Decomp X where
  p j := if i = j then aid _ else 0
  orth j k := by
    by_cases hj : i = j
    · subst j; simp
    · simp [hj]
  exists_sum := ⟨{i}, by simp⟩

variable (A : Decomp X)

theorem ext_out {f g : Mor X Y} (h : ∀ i, A.p i ≫ₐ f = A.p i ≫ₐ g) : f = g := by
  obtain ⟨s, hs⟩ := A.exists_sum
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← hs, Mor.sum_seq, Mor.sum_seq]
  simp_rw [h]

theorem sum_iff (s : Finset ℝ) :
    ∑ i ∈ s, A.p i = aid X ↔ ∀ i ∉ s, A.p i = 0 := by
  constructor
  · intro h i hi
    rw [← Mor.seq_aid (A.p i), ← h, Mor.seq_sum]
    simp [A.orth, hi]
  · intro h
    apply A.ext_out
    intro i
    by_cases hi : i ∈ s
    · simp [Mor.seq_sum, A.orth, hi]
    · simp [h i hi]

theorem finite : (Function.support A.p).Finite := by
  obtain ⟨s, hs⟩ := A.exists_sum
  apply s.finite_toSet.subset
  intro i hi
  by_contra h
  exact hi ((A.sum_iff _).mp hs i h)

def supp : Finset ℝ := A.finite.toFinset

theorem mem_supp {i : ℝ} : i ∈ A.supp ↔ A.p i ≠ 0 := Set.Finite.mem_toFinset _

theorem sum {s : Finset ℝ} (h : A.supp ⊆ s) : ∑ i ∈ s, A.p i = aid _ := by
  apply (A.sum_iff _).mpr
  intro i hi
  by_contra h'
  exact hi (h (A.mem_supp.mpr h'))

variable (B : Decomp Y)

def plus : Decomp (bip X Y) where
  p i := bip.map (A.p i) (B.p i)
  orth i j := by
    rw [bip.map_seq_map, A.orth, B.orth]
    split
    · rfl
    · apply bip.ext_in <;> simp
  exists_sum := by
    use A.supp ∪ B.supp
    apply bip.ext_in
    · simp [Mor.sum_seq, ← Mor.seq_sum, A.sum Finset.subset_union_left]
    · simp [Mor.sum_seq, ← Mor.seq_sum, B.sum Finset.subset_union_right]

def hom : AddSubgroup (Mor X Y) where
  carrier := {f | ∀ i, A.p i ≫ₐ f = f ≫ₐ B.p i}
  zero_mem' i := by simp
  add_mem' hf hg i := by rw [Mor.seq_add, Mor.add_seq, hf, hg]
  neg_mem' hf i := by rw [Mor.seq_neg, Mor.neg_seq, hf]

def map (F : AF C D) : Decomp (F X) where
  p i := F.map (A.p i)
  orth i j := by rw [← F.map_seq, A.orth]; split <;> simp
  exists_sum := ⟨A.supp, by rw [← F.map_sum, A.sum (by rfl), F.map_aid]⟩

end Decomp

/-- Additive category of ℝ-graded objects with finite support. -/
def Gr (C : Ac) : Ac where
  Carrier := Σ X : C, Decomp X
  Hom X Y := X.2.hom Y.2
  id X := ⟨aid _, fun i => by simp⟩
  seq f g := ⟨f.val ≫ₐ g.val, fun i => by rw [raₐ% f.property, g.property, Mor.seq_assoc]⟩
  id_seq f := Subtype.ext (Mor.aid_seq f.val)
  seq_id f := Subtype.ext (Mor.seq_aid f.val)
  seq_assoc f g h := Subtype.ext (Mor.seq_assoc f.val g.val h.val)
  add_seq f g h := Subtype.ext (Mor.add_seq f.val g.val h.val)
  seq_add f g h := Subtype.ext (Mor.seq_add f.val g.val h.val)
  zero := ⟨0, .single _ 0⟩
  id_zero := Subtype.ext (Mor.aid_zero C)
  plus X Y := ⟨_, X.2.plus Y.2⟩
  fst := ⟨bip.fst, fun _ => bip.map_fst ..⟩
  snd := ⟨bip.snd, fun _ => bip.map_snd ..⟩
  inl := ⟨bip.inl, fun _ => (bip.inl_map ..).symm⟩
  inr := ⟨bip.inr, fun _ => (bip.inr_map ..).symm⟩
  inl_fst X Y := Subtype.ext (bip.inl_fst X.1 Y.1)
  inl_snd X Y := Subtype.ext (bip.inl_snd X.1 Y.1)
  inr_fst X Y := Subtype.ext (bip.inr_fst X.1 Y.1)
  inr_snd X Y := Subtype.ext (bip.inr_snd X.1 Y.1)
  total X Y := Subtype.ext (bip.total X.1 Y.1)

/-- Forget the grading. -/
@[instance_reducible] def U : AF (Gr C) C where
  obj X := X.1
  map f := f.1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

variable {X Y Z : Gr C}

@[instance_reducible] def dec (X : Gr C) : Decomp (U X) := X.2

theorem faithful : (U (C := C)).Faithful := fun _ _ _ _ h => Subtype.ext h

theorem p_nat (f : Mor X Y) (i : ℝ) :
    (dec X).p i ≫ₐ U.map f = U.map f ≫ₐ (dec Y).p i := f.2 i

def arrow (f : Mor (U X) (U Y))
    (h : ∀ i, (dec X).p i ≫ₐ f = f ≫ₐ (dec Y).p i) : Mor X Y :=
  ⟨f, h⟩

def iso (e : IsoA (U X) (U Y))
    (h : ∀ i, (dec X).p i ≫ₐ e.hom = e.hom ≫ₐ (dec Y).p i) : IsoA X Y where
  hom := arrow e.hom h
  inv := arrow e.inv fun i => by
    apply e.hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc, ← h, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid, IsoA.hom_inv_seq]
  hom_inv := faithful e.hom_inv
  inv_hom := faithful e.inv_hom

theorem of_isIso {f : Mor X Y} (hf : (U.map f).IsIso) : f.IsIso :=
  (iso hf.iso (p_nat f)).hom_isIso

theorem isZero_iff : IsZeroA X ↔ IsZeroA (U X) := ⟨U.map_isZero, fun h => faithful h⟩

instance [QLinear C] : QLinear (Gr C) where
  isIso_nsmul_aid X n hn := of_isIso (by
    change ((U.mapHom X X) (n • aid X)).IsIso
    rw [map_nsmul]
    exact QLinear.isIso_nsmul_aid (U X) n hn)

def proj (X : Gr C) (i : ℝ) : Mor X X :=
  arrow ((dec X).p i) fun j => by
    rw [(dec X).orth, (dec X).orth]
    by_cases h : i = j
    · subst j; rfl
    · simp [h, Ne.symm h]

theorem U_proj (X : Gr C) (i : ℝ) : U.map (proj X i) = (dec X).p i := rfl

theorem proj_nat (f : Mor X Y) (i : ℝ) :
    proj X i ≫ₐ f = f ≫ₐ proj Y i :=
  faithful (p_nat f i)

@[simp] theorem proj_idem (X : Gr C) (i : ℝ) : proj X i ≫ₐ proj X i = proj X i :=
  faithful (by rw [U.map_seq, U_proj, Decomp.orth, ite_eq_left rfl])

/-- Concentrated in one grade. -/
def Single (X : Gr C) (i : ℝ) := proj X i = aid _

variable {i j : ℝ}

theorem single_iff : Single X i ↔ (dec X).p i = aid _ :=
  ⟨fun h => congrArg U.map h, fun h => faithful h⟩

namespace Single

theorem proj (h : Single X i) : proj X i = aid _ := h

theorem p (h : Single X i) : (dec X).p i = aid _ := single_iff.mp h

theorem formula (h : Single X i) (j : ℝ) : (dec X).p j = if i = j then aid _ else 0 := by
  simpa only [h.p, Mor.aid_seq] using (dec X).orth i j

theorem allows (hx : Single X i) (hy : Single Y i) (f : Mor (U X) (U Y)) (j : ℝ) :
    (dec X).p j ≫ₐ f = f ≫ₐ (dec Y).p j := by
  rw [hx.formula, hy.formula]
  split <;> simp

end Single

/-- Embed in a single grade. -/
@[instance_reducible] def inc (i : ℝ) : AF C (Gr C) where
  obj A := ⟨A, .single A i⟩
  map f := ⟨f, fun j => by dsimp [Decomp.single]; split <;> simp⟩
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

theorem single_inc (i : ℝ) (A : C) : Single (inc i A) i :=
  single_iff.mpr (ite_eq_left rfl)

def Single.incIso (h : Single X i) : IsoA (inc i (U X)) X :=
  iso (IsoA.refl (U X)) ((single_inc ..).allows h _)

/-- Apply a functor gradewise. -/
@[instance_reducible] def map (F : AF C D) : AF (Gr C) (Gr D) where
  obj X := ⟨_, (dec X).map F⟩
  map {X Y} f := ⟨F.map (U.map f), fun i => by
    change F.map _ ≫ₐ F.map _ = F.map _ ≫ₐ F.map _
    rw [← F.map_seq, ← F.map_seq, p_nat]⟩
  map_aid X := faithful (F.map_aid (U X))
  map_seq f g := faithful (F.map_seq (U.map f) (U.map g))
  map_add f g := faithful (F.map_add (U.map f) (U.map g))

theorem map_proj (F : AF C D) (X : Gr C) (i : ℝ) :
    (map F).map (proj X i) = proj (map F X) i := rfl

theorem Single.map (h : Single X i) (F : AF C D) : Single (map F X) i := by
  rw [Single, ← map_proj, h.proj, AF.map_aid]
