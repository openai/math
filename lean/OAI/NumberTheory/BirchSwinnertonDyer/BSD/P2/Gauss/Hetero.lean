module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Safe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Heterogeneous arrays: safety via grade-disjoint splitting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

variable {C : Type*} [Category* C] [Abelian C]
  {X Y Z A B : C}

namespace Hetero

/-- Orthogonality in the sense of having no common nonzero subquotient. -/
def Apart (X Y : C) : Prop :=
  ∀ ⦃A B : C⦄ (a : A ⟶ X) (b : X ⟶ B) (c : A ⟶ Y) (d : Y ⟶ B),
    a ≫ b = c ≫ d → c ≫ d = 0

theorem Apart.symm (h : Apart X Y) : Apart Y X :=
  fun _ _ c d a b e => e.symm.trans (h a b c d e.symm)


theorem apart_of_split (s : SumFrame X Y Z)
    (h : ∀ u : Subobject Z, u.MapsTo (s.fst ≫ s.inl) u) :
    Apart X Y := by
  intro A B a b c d e
  let f : A ⟶ Z := s.bin.lift a c
  let g : Z ⟶ B := s.bin.desc b (-d)
  have he : imageSubobject f ≤ kernelSubobject g := by
    rw [Subobject.image_le_kernel_iff]
    simp [f, g, e]
  have hp := (h _).push_le.trans he
  rw [← Subobject.image_comp, Subobject.image_le_kernel_iff] at hp
  simpa [f, g, e] using hp

theorem Apart.sum (h : Apart X Y) {ι : Type} (s : Finset ι)
    (a : ι → (A ⟶ X)) (b : ι → (X ⟶ B)) (c : A ⟶ Y) (d : Y ⟶ B)
    (e : ∑ i ∈ s, a i ≫ b i = c ≫ d) : c ≫ d = 0 := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty => rw [← e, Finset.sum_empty]
  | @insert j t hj ih =>
    let q := cokernel.π (b j)
    rw [Finset.sum_insert hj] at e
    have eq : (c ≫ d) ≫ q = 0 := by
      rw [Category.assoc]
      apply ih (fun i => b i ≫ q)
      simpa [q, Preadditive.sum_comp] using congrArg (· ≫ q) e
    obtain ⟨A',p,_,f,hf⟩ :=
      (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
        (cokernelIsCokernel (b j)) _).mp eq
    rw [← cancel_epi p, comp_zero, ← Category.assoc]
    exact h f (b j) _ _ (by rw [Category.assoc, hf])

theorem Apart.copies (h : Apart X Y) (ι : Type) [Fintype ι] :
    Apart (⨁ fun _ : ι => X) Y := by
  intro A B a b c d e
  refine h.sum Finset.univ (fun i => a ≫ biproduct.π _ i)
    (fun i => biproduct.ι (fun _ : ι => X) i ≫ b) c d ?_
  simpa [Preadditive.sum_comp, Preadditive.comp_sum, e, -biproduct.total] using
    congrArg (fun f => a ≫ f ≫ b) biproduct.total


variable [Linear ℚ C] {d : Type}

def block (T : Test d) (a : T.n → (A ⟶ X)) (b : T.m → (X ⟶ B))
    (i : T.I) : A ⟶ B :=
  ∑ z, T.s (i,z) • (a z.1 ≫ b z.2)

theorem block_eq (T : Test d) (a : T.n → (A ⟶ X)) (b : T.m → (X ⟶ B)) (i : T.I) :
    block T a b i = (biproduct.lift (f := fun _ : T.n × T.m => X) (fun z => a z.1)) ≫
      biproduct.desc (fun z => T.s (i,z) • b z.2) := by
  rw [biproduct.lift_desc]
  simp [block]

theorem Apart.factor (h : Apart X Y) (T : Test d)
    (a : T.n → (A ⟶ X)) (b : T.m → (X ⟶ B))
    (c : T.n → (A ⟶ Y)) (d' : T.m → (Y ⟶ B))
    (g : A ⟶ B) (e : ∀ i, T.t i • g = block T a b i + block T c d' i)
    (j : T.I) (hj : T.t j ≠ 0) :
    T.Factors Y ((T.t j)⁻¹ • block T c d' j) := by
  refine ⟨c,d',fun i => ?_⟩
  apply sub_eq_zero.mp
  change _ - block T c d' i = 0
  have comm :
      block T a b i - T.t i • (T.t j)⁻¹ • block T a b j =
      T.t i • (T.t j)⁻¹ • block T c d' j - block T c d' i := by

    rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm, ← smul_add, ← smul_add, ← e, inv_smul_smul₀ hj]
  simp only [block_eq, ← Linear.comp_smul, ← Preadditive.comp_sub] at comm ⊢
  exact ((h.symm.copies _).symm.copies _) _ _ _ _ comm

theorem factor_split (s : SumFrame X Y Z)
    (h : ∀ u : Subobject Z, u.MapsTo (s.fst ≫ s.inl) u)
    {T : Test d} {g : A ⟶ B} (ht : T.t ≠ 0) (hf : T.Factors Z g) :
    ∃ g₁ g₂ : A ⟶ B, g = g₁ + g₂ ∧ T.Factors X g₁ ∧ T.Factors Y g₂ := by
  have hd := apart_of_split s h
  obtain ⟨j,hj⟩ : ∃ j, T.t j ≠ 0 := by simpa [funext_iff] using ht
  obtain ⟨a,b,e⟩ := hf
  have e' (i : T.I) :
      T.t i • g = block T (fun t => a t ≫ s.fst) (fun t => s.inl ≫ b t) i +
        block T (fun t => a t ≫ s.snd) (fun t => s.inr ≫ b t) i := by
    simp only [e,block, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← smul_add]
    congr 1
    simpa only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
      Category.assoc] using congrArg (fun f => a z.1 ≫ f ≫ b z.2) s.total.symm
  refine ⟨_,_,?_,
    hd.symm.factor _ _ _ _ _ g (fun i => (e' i).trans (add_comm ..)) j hj,
    hd.factor _ _ _ _ _ g e' j hj⟩
  rw [← smul_add, ← e', inv_smul_smul₀ hj]

end Hetero


variable [Linear ℚ C] {d : Type} {p : SVal d} [Length C]

theorem Safe.of_sum (hp : Scalar p)
    (s : SumFrame X Y Z)
    (h : ∀ u : Subobject Z, u.MapsTo (s.fst ≫ s.inl) u)
    (hx : Safe p X) (hy : Safe p Y) :
    Safe p Z := by
  intro T A B g hf
  by_cases ht : T.t = 0
  · rw [Test.price, ht, hp.zero, zero_mul]
    exact mul_nonneg (hp.nonneg ..) (len_nonneg _)
  obtain ⟨g₁,g₂,rfl,h₁,h₂⟩ := Hetero.factor_split s h ht hf
  refine (mul_le_mul_of_nonneg_left (rk_add_le g₁ g₂) (hp.nonneg ..)).trans ?_
  rw [show len Z = len X + len Y from
    (len_iso (s.bin.iso (.std ..))).trans (len_biprod ..)]
  rw [mul_add,mul_add]
  exact add_le_add (hx _ _ h₁) (hy _ _ h₂)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss
