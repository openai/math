module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussDefs
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Opposite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Opposite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor.LenPres
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Gauss

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {d : Type} {p : SVal d}
variable {C D : Type*}
  [Category* C] [Abelian C] [Linear ℚ C]
  [Category* D] [Abelian D] [Linear ℚ D]
  {X X' Y Y' Z Z' : C}

namespace Test.Factors

variable {T : Test d} {g : Y ⟶ Z}

theorem map (h : T.Factors X g) (F : C ⥤ D) [F.Additive] :
    T.Factors (F.obj X) (F.map g) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨fun j => F.map (a j), fun k => F.map (b k), fun i => ?_⟩
  simpa using congrArg F.map (h i)

theorem iso (h : T.Factors X g) (e : X ≅ X') : T.Factors X' g := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨fun j => a j ≫ e.hom, fun k => e.inv ≫ b k, fun i => by simp [h]⟩

theorem pre (h : T.Factors X g) (f : Y' ⟶ Y) : T.Factors X (f ≫ g) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨fun j => f ≫ a j, b, fun i => ?_⟩
  simpa [Preadditive.comp_sum] using congrArg (f ≫ ·) (h i)

theorem post (h : T.Factors X g) (f : Z ⟶ Z') : T.Factors X (g ≫ f) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a, fun k => b k ≫ f, fun i => by simpa [Preadditive.sum_comp] using congrArg (· ≫ f) (h i)⟩

/-- Through-object monotonicity for monos: may enlarge the target
via another mono. -/
theorem mono (h : T.Factors X g) (f : X ⟶ X') [Mono f] :
    ∃ (W : C) (e : Z ⟶ W), Mono e ∧ T.Factors X' (g ≫ e) := by
  obtain ⟨a,b,h⟩ := h
  let f₀ := biproduct.map (fun _ : T.m => f)
  let e := pushout.inr f₀ (biproduct.desc b)
  let i := pushout.inl f₀ (biproduct.desc b)
  let b' (k : T.m) := biproduct.ι _ k ≫ i
  have hb (k : T.m) : f ≫ b' k = b k ≫ e := by
    simpa [f₀, b', i, e] using
      congrArg (biproduct.ι _ k ≫ ·) (pushout.condition (f := f₀) (g := biproduct.desc b))
  refine ⟨_,e, inferInstance, fun j => a j ≫ f, b', fun s => ?_⟩
  simpa [hb, Preadditive.sum_comp] using congrArg (· ≫ e) (h s)

/-- Through-object monotonicity for epis: may make a cover of the source. -/
theorem epi (h : T.Factors X g) (f : X' ⟶ X) [Epi f] :
    ∃ (W : C) (e : W ⟶ Y), Epi e ∧ T.Factors X' (e ≫ g) := by
  obtain ⟨a,b,h⟩ := h
  let f₀ := biproduct.map (fun _ : T.n => f)
  let e := pullback.snd f₀ (biproduct.lift a)
  let i := pullback.fst f₀ (biproduct.lift a)
  let a' (j : T.n) := i ≫ biproduct.π _ j
  have ha (j : T.n) : a' j ≫ f = e ≫ a j := by
    simpa [f₀, a', i, e] using
      congrArg (· ≫ biproduct.π _ j) (pullback.condition (f := f₀) (g := biproduct.lift a))
  refine ⟨_,e, inferInstance, a', fun k => f ≫ b k, fun s => ?_⟩
  simpa only [Preadditive.comp_sum, Linear.comp_smul, ← Category.assoc, ha] using
    congrArg (e ≫ ·) (h s)

/-- Direct sum with the same test. -/
theorem biprod_map (h : T.Factors X g) {g' : Y' ⟶ Z'} (h' : T.Factors X' g') :
    T.Factors (X ⊞ X') (biprod.map g g') := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨a',b',h'⟩ := h'
  refine ⟨fun j => biprod.map (a j) (a' j), fun k => biprod.map (b k) (b' k), fun i => ?_⟩
  ext <;> simp [Preadditive.sum_comp, Preadditive.comp_sum, h, h']

end Test.Factors

variable [Length C] [Length D]

theorem Safe.iso (h : Safe p X) (e : X ≅ X') : Safe p X' := by
  intro T Y Z g hf
  rw [← len_iso e]
  exact h T g (hf.iso e.symm)

theorem Safe.of_functor (F : C ⥤ D)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hf : ∀ A, len (F.obj A) = len A)
    (h : Safe p (F.obj X)) : Safe p X := by
  have := F.additive_of_preserves_binary_products
  intro T Y Z g hg
  have hr := Functor.LenPres.rk_map (F := F) hf g
  rw [← hr, ← hf]
  exact h T _ (hg.map F)

theorem Gaussian.of_functor (F : C ⥤ D)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hf : ∀ A, len (F.obj A) = len A)
    (h : Gaussian D) : Gaussian C := by
  intro d _ _
  obtain ⟨p,hp,hd,hs⟩ := h d
  exact ⟨p, hp, hd, fun X => (hs _).of_functor F hf⟩

/-- Splitting by grades (or other additive decomposition). -/
theorem Safe.of_split {ι : Type*} (F : ι → C ⥤ D)
    [∀ i, PreservesFiniteLimits (F i)] [∀ i, PreservesFiniteColimits (F i)]
    (hf : ∀ A, HasSum (fun i => len ((F i).obj A)) (len A))
    (h : ∀ i, Safe p ((F i).obj X)) : Safe p X := by
  intro T Y Z g hg
  change _ * len ((imageSubobject g) : C) ≤ _
  refine hasSum_le (fun i => ?_) ((hf _).mul_left _) ((hf _).mul_left _)
  have := (F i).additive_of_preserves_binary_products
  have hi := h i T _ (hg.map (F i))
  rw [← size_imageSubobject, ← Subobject.fmap_image, Subobject.fmap_eq_mk, size_mk] at hi
  exact hi

end BSD.P2.Gauss

namespace BSD.P2.Gauss

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped Classical

variable {d : Type} {p : SVal d}

namespace Test

/-- Product of tests. -/
def prod (T U : Test d) : Test d where
  I := T.I × U.I
  F := T.F.prod U.F
  n := T.n × U.n
  m := T.m × U.m
  s a := T.s (a.1.1, a.2.1.1, a.2.2.1) * U.s (a.1.2, a.2.1.2, a.2.2.2)
  t a := T.t a.1 * U.t a.2

theorem prod_price (T U : Test d) (hp : Scalar p) :
    (T.prod U).price p = T.price p * U.price p :=
  hp.mul ..

theorem prod_budget (T U : Test d) (hp : Scalar p) :
    (T.prod U).budget p = T.budget p * U.budget p := by
  unfold budget
  rw [← hp.mul]
  dsimp only [prod]
  apply hp.reindex_of_eq
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodProdProdComm ..)).trans
      (Equiv.prodProdProdComm ..))
  · simp [ends, Prod.ext_iff, forall_and]
    tauto
  · intro; rfl

/-- Transpose plus mirror. -/
def dual (T : Test d) : Test d where
  I := T.I
  F := T.F.map mirror
  n := T.m
  m := T.n
  s a := T.s (a.1, a.2.2, a.2.1)
  t := T.t

theorem dual_price (T : Test d) (p : SVal d) : T.dual.price p = T.price (reversed p) := rfl

theorem dual_budget (T : Test d) (hp : Scalar p) :
    T.dual.budget p = T.budget (reversed p) := by
  unfold budget reversed
  dsimp only [dual]
  apply hp.reindex_of_eq (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..))
  · simp [ends, and_comm]
  · intro; rfl

namespace Factors

variable {C D : Type*} [Category* C] [Abelian C] [Linear ℚ C]
  [Category* D] [Abelian D] [Linear ℚ D]
variable {X Y Z X' Y' Z' : C} {T U : Test d}

/-- Achievable rank persists through a monomorphism. -/
theorem of_mono [Length C] {g : Y ⟶ Z} (h : T.Factors X g) (u : X ⟶ X') [Mono u] :
    ∃ (W : C) (g' : Y ⟶ W), rk g' = rk g ∧ T.Factors X' g' := by
  obtain ⟨W,e,_,he⟩ := h.mono u
  exact ⟨W, _, rk_comp_mono .., he⟩

/-- Similarly through an epimorphism. -/
theorem of_epi [Length C] {g : Y ⟶ Z} (h : T.Factors X g) (u : X' ⟶ X) [Epi u] :
    ∃ (W : C) (g' : W ⟶ Z), rk g' = rk g ∧ T.Factors X' g' := by
  obtain ⟨W,e,_,he⟩ := h.epi u
  exact ⟨W, _, rk_epi_comp .., he⟩

theorem op {g : Y ⟶ Z} (h : T.Factors X g) :
    T.dual.Factors (Opposite.op X) g.op := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨fun j => (b j).op, fun i => (a i).op, fun i => ?_⟩
  dsimp only [dual]
  rw [← op_smul, e, op_sum]
  exact Fintype.sum_equiv (Equiv.prodComm ..) _ _ (fun _ => rfl)

theorem unop {X Y Z : Cᵒᵖ} {g : Y ⟶ Z} (h : T.Factors X g) :
    T.dual.Factors X.unop g.unop := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨fun j => (b j).unop, fun i => (a i).unop, fun i => ?_⟩
  dsimp only [dual]
  rw [← unop_smul, e, unop_sum]
  exact Fintype.sum_equiv (Equiv.prodComm ..) _ _ (fun _ => rfl)

end Factors
end Test

variable {C : Type*} [Category* C] [Abelian C] [Linear ℚ C]
  [MonoidalCategory C] [MonoidalPreadditive C]
variable {X Y Z X' Y' Z' : C} {T U : Test d}

theorem q_tensor_q (r : ℚ) (f : Y ⟶ Z) (s : ℚ) (g : Y' ⟶ Z') :
    (r • f) ⊗ₘ (s • g) = (r*s) • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def]
  have hf : (r • f) ▷ Y' = r • f ▷ Y' := (tensorRight Y').map_smul r f
  have hg : Z ◁ (s • g) = s • Z ◁ g := (tensorLeft Z).map_smul s g
  rw [hf, hg, Linear.smul_comp, Linear.comp_smul, mul_smul]

omit [Linear ℚ C] in
theorem sum_tensor_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → (Y ⟶ Z)) (g : κ → (Y' ⟶ Z')) :
    (∑ i, f i) ⊗ₘ (∑ j, g j) = ∑ z : ι × κ, (f z.1 ⊗ₘ g z.2) := by
  rw [sum_tensor, Fintype.sum_prod_type]
  simp only [tensor_sum]

namespace Test.Factors

theorem tensor {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (h : T.Factors X g) (h' : U.Factors X' g') :
    (T.prod U).Factors (X ⊗ X') (g ⊗ₘ g') := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨a',b',e'⟩ := h'
  refine ⟨fun z => a z.1 ⊗ₘ a' z.2, fun z => b z.1 ⊗ₘ b' z.2, ?_⟩
  rintro ⟨i,j⟩
  dsimp only [prod]
  rw [← q_tensor_q, e, e', sum_tensor_sum]
  refine Fintype.sum_equiv (Equiv.prodProdProdComm ..) _ _ fun z => ?_
  rw [q_tensor_q, tensorHom_comp_tensorHom]
  rfl

theorem whiskerLeft {g : Y ⟶ Z} (h : T.Factors X g) (B : C) :
    T.Factors (B ⊗ X) (B ◁ g) :=
  h.map (tensorLeft B)

theorem whiskerRight {g : Y ⟶ Z} (h : T.Factors X g) (B : C) :
    T.Factors (X ⊗ B) (g ▷ B) :=
  h.map (tensorRight B)

end Test.Factors
end BSD.P2.Gauss

namespace BSD.P2.Gauss

open _root_.CategoryTheory CategoryTheory Limits Opposite SharedCat

variable {d : Type} {p : SVal d}
variable {C : Type*} [Category* C] [Abelian C] [Linear ℚ C] [Length C]

theorem Safe.op {X : C} (h : Safe p X) (hp : Scalar p) : Safe (reversed p) (op X) := by
  intro T Y Z g f
  rw [← T.dual_price, ← T.dual_budget hp, ← rk_unop]
  exact h _ _ f.unop

theorem Safe.unop {X : Cᵒᵖ} (h : Safe p X) (hp : Scalar p) : Safe (reversed p) X.unop := by
  intro T Y Z g f
  rw [← T.dual_price, ← T.dual_budget hp, ← rk_op]
  exact h _ _ f.op

theorem Gaussian.op (h : Gaussian C) : Gaussian Cᵒᵖ := by
  intro d _ _
  obtain ⟨p,hp,hd,hs⟩ := h d
  exact ⟨reversed p, hd, by rw [reversed_involutive]; exact hp, fun X => (hs _).op hp.toScalar⟩

end BSD.P2.Gauss

end OAI.NumberTheory.BirchSwinnertonDyer
