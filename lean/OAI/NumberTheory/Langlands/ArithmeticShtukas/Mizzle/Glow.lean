module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row
public import OAI.NumberTheory.Langlands.Mask.Basic

/-!
# Marked splittings without uniqueness

Use for inheriting splittings through an additive functor even when
the resulting cash arrows are no longer jointly epic.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open CategoryTheory LatticeModifications.Cache

variable {M C : Type*} [GeneralizedBooleanAlgebra M] [Category* C] [Preadditive C]

structure Glow (P : M → Prop) (r : M → Row M C) (m : M) where
  tap : M → ((r m).tgt ⟶ (r m).tgt)
  unit : tap m = 𝟙 _
  add : Mask.Add tap
  mul (c d) : tap c ≫ tap d = tap (c ⊓ d)
  mark (c d) : (r m).cash c ≫ tap d = (r m).cash (c ⊓ d)
  null (d) : d ≤ m → ¬ P d → tap d = 0
  split (d) : d ≤ m → P d →
    ∃ (q : (r m).tgt ⟶ (r d).tgt) (j : (r d).tgt ⟶ (r m).tgt),
      j ≫ q = 𝟙 _ ∧ q ≫ j = tap d

structure Spotlit (P : M → Prop) (r : M → Row M C) : Prop where
  glow (m) : P m → Nonempty (Glow P r m)

variable {P : M → Prop} {r : M → Row M C} {m : M}

namespace Glow

variable (g : Glow P r m)
include g

lemma cut (c) : (r m).cash (c ⊓ m) = (r m).cash c := by
  rw [← g.mark, g.unit, Category.comp_id]

lemma take (c) : (r m).cash m ≫ g.tap c = (r m).cash c := by
  rw [g.mark, inf_comm, g.cut]

lemma cash_add : Mask.Add (r m).cash where
  bot := by rw [← g.take, g.add.bot, Limits.comp_zero]
  add _ _ d := by rw [← g.take, g.add.add d, Preadditive.comp_add, g.take, g.take]

lemma void (d) (l : d ≤ m) (n : ¬ P d) (c) (le : c ≤ d) : (r m).cash c = 0 := by
  have e := g.mark c d
  rw [g.null d l n, Limits.comp_zero, inf_eq_left.mpr le] at e
  exact e.symm

lemma pack [DecidablePred P] (p : Finpartition m) :
    let I := p.parts.filter P
    ∃ q : ∀ i : I, (r m).tgt ⟶ (r i).tgt, ∃ j : ∀ i : I, (r i).tgt ⟶ (r m).tgt,
      (∀ i, j i ≫ q i = 𝟙 _) ∧
      (∀ i k, i ≠ k → j i ≫ q k = 0) ∧
      ∑ i, q i ≫ j i = 𝟙 _ ∧
      ∀ i, q i ≫ j i = g.tap i := by
  let I := p.parts.filter P
  have mem (i : I) := Finset.mem_filter.mp i.prop
  choose q j diag mark using fun i => g.split _ (p.le (mem i).1) (mem i).2
  refine ⟨q, j, diag, ?_, ?_, mark⟩
  · intro i k ne
    have d : Disjoint i.val k.val := p.disjoint (mem i).1 (mem k).1 (Subtype.val_injective.ne ne)

    have z : (q i ≫ j i) ≫ (q k ≫ j k) = 0 := by
      rw [mark, mark, g.mul, d.eq_bot, g.add.bot]
    have := congrArg (fun a => j i ≫ a ≫ q k) z
    simpa [reassoc_of% diag, diag] using this
  · simp_rw [mark]
    rw [Finset.sum_coe_sort _ g.tap, ← g.unit, ← g.add.sum_parts p]
    exact Finset.sum_subset (Finset.filter_subset ..) (fun i a n =>
      g.null i (p.le a) (fun u => n (Finset.mem_filter.mpr ⟨a, u⟩)))

end Glow

variable {D : Type*} [Category* D] [Preadditive D]

def Glow.map (g : Glow P r m) (F : C ⥤ D) [F.Additive] :
    Glow P (fun m => (r m).map F) m where
  tap c := F.map (g.tap c)
  unit := by rw [g.unit, F.map_id]
  add := g.add.comp F.mapAddHom
  mul c d := by rw [← F.map_comp, g.mul]
  mark c d := (F.map_comp _ _).symm.trans (congrArg F.map (g.mark c d))
  null d l n := by rw [g.null d l n, F.map_zero]
  split d l p := by
    obtain ⟨q, j, e, w⟩ := g.split d l p
    exact ⟨F.map q, F.map j, by rw [← F.map_comp, e, F.map_id], by rw [← F.map_comp, w]⟩

def Glow.change (g : Glow P r m) {s : M → Row M C} (p : P m)
    (e : ∀ d, P d → ((r d).tgt ≅ (s d).tgt))
    (a : (r m).src ⟶ (s m).src) [Epi a]
    (w : ∀ c, (r m).cash c ≫ (e m p).hom = a ≫ (s m).cash c) :
    Glow P s m where
  tap c := (e m p).inv ≫ g.tap c ≫ (e m p).hom
  unit := by rw [g.unit, Category.id_comp, Iso.inv_hom_id]
  add := ⟨by rw [g.add.bot, Limits.zero_comp, Limits.comp_zero],
    fun _ _ d => by rw [g.add.add d, Preadditive.add_comp, Preadditive.comp_add]⟩
  mul c d := by simp [← g.mul]
  mark c d := by
    rw [← cancel_epi a, ← Category.assoc, ← w, ← w]
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, g.mark]
  null d l n := by rw [g.null d l n, Limits.zero_comp, Limits.comp_zero]
  split d l h := by
    obtain ⟨q, j, eq, k⟩ := g.split d l h
    exact ⟨(e m p).inv ≫ q ≫ (e d h).hom, (e d h).inv ≫ j ≫ (e m p).hom,
      by simp [reassoc_of% eq], by simp [← k]⟩

lemma Spotlit.map (h : Spotlit P r) (F : C ⥤ D) [F.Additive] :
    Spotlit P (fun m => (r m).map F) where
  glow m p := (h.glow m p).map (fun g => g.map F)

lemma Spotlit.change (h : Spotlit P r) {s : M → Row M C}
    (i : ∀ d, P d → Nonempty (r d ≅ s d)) :
    Spotlit P s where
  glow m p := (h.glow m p).map fun g =>
    g.change p (fun d u => Row.tgtIso (i d u).some)
      (Row.srcIso (i m p).some).hom (i m p).some.hom.comm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
