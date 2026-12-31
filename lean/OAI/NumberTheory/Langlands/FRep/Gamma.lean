module

public import OAI.NumberTheory.Langlands.FRep.Geometry
public import OAI.NumberTheory.Langlands.GaloisReciprocity.HodgeBlock.Arch
public import OAI.NumberTheory.Langlands.FRep.DPlus
public import OAI.NumberTheory.Langlands.FRep.Positive
public import OAI.NumberTheory.Langlands.MerUnits.Local

/-!
# Archimedean contribution to the order

A helper lemma for archimedean gamma orders of a pure representation and
of its Tate dual (given the match of block lists).
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

open _root_.NumberField GaloisReciprocity HodgeBlock

private theorem gamma_singleton (a : ℤ) :
    (MerUnits.ofShifts {(a:ℂ)}).ord 0 = if pole a then -1 else 0 := by
  have h : (∃ n : ℕ, (a:ℂ) = -(2*n)) ↔ pole a := by
    constructor
    · rintro ⟨n, hn⟩
      have e : a = -(2*(n:ℤ)) := by exact_mod_cast hn
      unfold pole
      omega
    · rintro ⟨_,_⟩
      refine ⟨(-a / 2).toNat, ?_⟩
      have e : a = -(2*((-a / 2).toNat:ℤ)) := by omega
      exact_mod_cast e
  rw [MerUnits.ofShifts_singleton, MerUnits.ord_translate, MerUnits.ord_Gammaℝ, zero_add]
  simp only [h]

private theorem gamma_ord (s : Multiset ℤ) :
    (MerUnits.ofShifts (s.map (fun a : ℤ => (a:ℂ)))).ord 0 =
      -(s.countP pole : ℤ) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, ← Multiset.singleton_add, MerUnits.ofShifts_add,
      MerUnits.ord_mul, gamma_singleton, ih, Multiset.countP_cons]
    split_ifs <;> omega

private theorem countP_sum {ι} [Fintype ι] (l : ι → Multiset ℤ)
    (f : ℤ → Prop) [DecidablePred f] :
    (∑ i, l i).countP f = ∑ i, (l i).countP f := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i t h ih =>
    rw [Finset.sum_insert h, Multiset.countP_add, ih, Finset.sum_insert h]

private theorem gamma_sum {ι} [Fintype ι] (l : ι → Multiset ℤ) :
    (MerUnits.ofShifts (∑ i, (l i).map (fun a : ℤ => (a:ℂ)))).ord 0 =
      -(∑ i, ((l i).countP pole : ℤ)) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i t h ih =>
    rw [Finset.sum_insert h, MerUnits.ofShifts_add, MerUnits.ord_mul,
      gamma_ord, ih, Finset.sum_insert h, neg_add]

variable [PeriodRings] {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime]

theorem gamma_reflection (X : FRep (QpBar p) (AbsGal F))
    (l : InfinitePlace F → Multiset HodgeBlock)
    (s t : InfinitePlace F → Multiset ℂ)
    (ha : ∑ τ, X.ht τ = ∑ v, (l v).bind allLabels)
    (hp : ∀ v, X.plusDim v = ((l v).map plus).sum)
    (hs : ∀ v, s v = ((l v).bind shifts).map (fun a : ℤ => (a:ℂ)))
    (ht : ∀ v, t v = (((l v).map HodgeBlock.dagger).bind shifts).map (fun a : ℤ => (a:ℂ))) :
    (MerUnits.ofShifts (∑ v, s v)).ord 0 - (MerUnits.ofShifts (∑ v, t v)).ord 0 =
    (X.posHT : ℤ) - X.dPlus := by
  change _ = (X.posHT:ℤ) - ((∑ v, X.plusDim v):ℕ)
  simp_rw [hs, ht, hp]
  rw [gamma_sum, gamma_sum, neg_sub_neg, posHT, ← countP_sum,
    ha, countP_sum, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun v _ => dagger_poles (l v))

end OAI.NumberTheory.Langlands.FRep
