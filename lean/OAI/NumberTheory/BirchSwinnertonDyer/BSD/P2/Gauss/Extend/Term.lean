module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mul
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Arrays up to local reindexing and isomorphism
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat Format
open scoped Classical

universe u v

/-- Any format and array. -/
structure Bundle (d : Type) (C : Type u) [Category.{v} C] where
  {I : Type}
  (F : Format (Point d) I)
  {Y Z : C}
  A : I → (Y ⟶ Z)

variable {d : Type} {C : Type u} [Category.{v} C]
  {I J : Type} {F : Format (Point d) I} {G : Format (Point d) J}
  {Y Z U V : C} {s t : Finset (Point d)}

def Similar (A B : Bundle d C) : Prop :=
  ∃ (e : A.I ≃ B.I) (a : A.Y ≅ B.Y) (b : A.Z ≅ B.Z),
    (∀ x i j, A.F.agrees x i j ↔ B.F.agrees x (e i) (e j)) ∧
    ∀ i, A.A i ≫ b.hom = a.hom ≫ B.A (e i)

instance : Setoid (Bundle d C) where
  r := Similar
  iseqv := by
    constructor
    · exact fun A => ⟨.refl _, .refl _, .refl _, fun _ _ _ => .rfl, by simp⟩
    · rintro A B ⟨e,a,b,h,f⟩
      refine ⟨e.symm,a.symm,b.symm, ?_, ?_⟩
      · intro x i j; simpa using (h x (e.symm i) (e.symm j)).symm
      · intro i
        obtain ⟨j,rfl⟩ := e.surjective i
        simp only [Iso.symm_hom, Equiv.symm_apply_apply]
        rw [Iso.eq_inv_comp, ← Category.assoc, ← f]
        simp
    · rintro A B D ⟨e,a,b,h,f⟩ ⟨e',a',b',h',f'⟩
      refine ⟨e.trans e',a ≪≫ a',b ≪≫ b',fun _ _ _ => (h ..).trans (h' ..),?_⟩
      intro
      simp only [Iso.trans_hom, Equiv.trans_apply]
      rw [← Category.assoc, f, Category.assoc, f', Category.assoc]

def Term (d : Type) (C : Type u) [Category.{v} C] :=
  Quotient (inferInstance : Setoid (Bundle d C))

def term (F : Format (Point d) I) (A : I → (Y ⟶ Z)) : Term d C :=
  Quotient.mk' ⟨F,A⟩

lemma term_eq {A : I → (Y ⟶ Z)} {B : J → (U ⟶ V)} :
    term F A = term G B ↔ ∃ (e : I ≃ J) (a : Y ≅ U) (b : Z ≅ V),
      (∀ x i j, F.agrees x i j ↔ G.agrees x (e i) (e j)) ∧
      ∀ i, A i ≫ b.hom = a.hom ≫ B (e i) := by
  unfold term
  exact ⟨Quotient.exact, fun h => Quotient.sound h⟩

@[elab_as_elim, induction_eliminator]
lemma Term.induct {motive : Term d C → Prop}
    (term : ∀ {I} (F : Format (Point d) I) {Y Z : C} (A : I → (Y ⟶ Z)), motive (term F A))
    (x : Term d C) : motive x :=
  Quotient.ind (fun B => term B.F B.A) x

variable {x y z : Term d C}

section Product
variable [MonoidalCategory C]

def prodArr (A : I → (Y ⟶ Z)) (B : J → (U ⟶ V)) (ij : I × J) : Y ⊗ U ⟶ Z ⊗ V :=
  A ij.1 ⊗ₘ B ij.2

instance : Mul (Term d C) where
  mul := Quotient.lift₂ (fun A B => term (A.F.prod B.F) (prodArr A.A B.A)) <| by
    rintro A B D E ⟨e,a,b,h,f⟩ ⟨e',a',b',h',f'⟩
    refine term_eq.mpr ⟨.prodCongr e e',a ⊗ᵢ a',b ⊗ᵢ b',
      fun _ _ _ => and_congr (h ..) (h' ..), ?_⟩
    simp [prodArr,f,f']

lemma term_mul (F : Format (Point d) I) (G : Format (Point d) J)
    (A : I → (Y ⟶ Z)) (B : J → (U ⟶ V)) :
    term F A * term G B = term (F.prod G) (prodArr A B) := rfl

instance : One (Term d C) where
  one := term (leg e Unit) (fun _ => 𝟙 (𝟙_ C))

lemma rUnit (x : Term d C) : x * 1 = x := by
  induction x
  refine term_eq.mpr ⟨.prodPUnit _,ρ_ _,ρ_ _, by simp,?_⟩
  simp [prodArr]

variable [SymmetricCategory C]

lemma product_comm (x y : Term d C) : x * y = y * x := by
  induction x; induction y
  refine term_eq.mpr ⟨.prodComm _ _,β_ _ _, β_ _ _, fun _ _ _ => and_comm, ?_⟩
  simp [prodArr]

instance : CommMonoid (Term d C) where
  mul_one := rUnit
  one_mul _ := (product_comm ..).trans (rUnit _)
  mul_comm := product_comm
  mul_assoc x y z := by
    induction x; induction y; induction z
    refine term_eq.mpr ⟨.prodAssoc _ _ _,α_ _ _ _,α_ _ _ _,fun _ _ _ => and_assoc, ?_⟩
    simp [prodArr]

end Product

def OK (s : Finset (Point d)) : Prop := e ∈ s ∧ 0 ∈ s

inductive Here (s : Finset (Point d)) : Term d C → Prop
  | mk {I : Type} {F : Format (Point d) I} (h : F.On s) {Y Z : C} (A : I → (Y ⟶ Z)) : Here s (term F A)

lemma Here.mono (h : Here s x) (e : s ⊆ t) : Here t x :=
 by cases h with | mk h _ => exact .mk (fun _ a => e (h a)) _

lemma Here.mul [MonoidalCategory C] (h : Here s x) (k : Here s y) :
    Here s (x*y) := by
  cases h; cases k
  exact .mk (.prod ‹_› ‹_›) _

lemma Here.one [MonoidalCategory C] : Here s (1 : Term d C) := by
  refine .mk (fun x hx => (hx ?_).elim) _
  simp

lemma Here.pow [MonoidalCategory C] [SymmetricCategory C] (h : Here s x) (n : ℕ) :
    Here s (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ _ ih => rw [pow_succ]; exact ih.mul h

lemma here_somewhere (x : Term d C) : ∃ s, Here s x := by
  induction x with
  | term F A => exact ⟨F.finite_support.toFinset,.mk (by simp [Format.On,Format.support]) A⟩

variable [Abelian C]

inductive SumHere (s : Finset (Point d)) : Term d C → Term d C → Term d C → Prop
  | mk {I : Type} {F : Format (Point d) I} (h : F.On s)
      {Y Z : C} (A B : I → (Y ⟶ Z)) : SumHere s (term F A) (term F B) (term F (A+B))

lemma SumHere.here (h : SumHere s x y z) : Here s x ∧ Here s y ∧ Here s z := by
  cases h with | mk h _ _ => exact ⟨.mk h _,.mk h _,.mk h _⟩

lemma SumHere.mono (h : SumHere s x y z) (e : s ⊆ t) : SumHere t x y z := by
  cases h with | mk h _ _ => exact .mk (fun _ a => e (h a)) _ _

variable [Linear ℚ C]
  {A : I → (Y ⟶ Z)} {B : J → (U ⟶ V)}

lemma gets_of_eq [Fintype I] (h : term F A = term G B) :
    Gets F A G B := by
  obtain ⟨e,a,b,k,f⟩ := term_eq.mp h.symm
  have hB : B = fun j => a.hom ≫ A (e j) ≫ b.inv := by
    ext
    rw [← Category.assoc, ← f]
    simp
  rw [hB]
  exact .morph_arrow _ _ (fun v => (k ..).mp v) _ _ (fun _ => rfl) (fun _ => rfl)

inductive Yields : Term d C → Term d C → Prop
  | gets {I J : Type} [Fintype I] {F : Format (Point d) I} {G : Format (Point d) J}
    {Y Z U V : C} {A : I → (Y ⟶ Z)} {B : J → (U ⟶ V)}
    (h : Gets F A G B) : Yields (term F A) (term G B)
  | refl (x : Term d C) : Yields x x
  | trans {x y z : Term d C} : Yields x y → Yields y z → Yields x z

variable [MonoidalCategory C] [TensorExact C]

lemma q_tensor (q : ℚ) (f : Y ⟶ Z) (g : U ⟶ V) :
    (q • f) ⊗ₘ g = q • (f ⊗ₘ g) := by
  let m : (Y ⟶ Z) →+ _ := ⟨⟨(· ⊗ₘ g), by simp⟩, fun _ _ => MonoidalPreadditive.add_tensor ..⟩
  exact map_rat_smul m q f

lemma tensor_q (q : ℚ) (f : Y ⟶ Z) (g : U ⟶ V) :
    f ⊗ₘ (q • g) = q • (f ⊗ₘ g) := by
  let m : (U ⟶ V) →+ _ := ⟨⟨(f ⊗ₘ ·), by simp⟩, fun _ _ => MonoidalPreadditive.tensor_add ..⟩
  exact map_rat_smul m q g

lemma gets_prod [Fintype I] (h : Gets F A G B) {K : Type} [Fintype K]
    (H : Format (Point d) K) {P Q : C} (W : K → (P ⟶ Q)) :
    Gets (F.prod H) (prodArr A W) (G.prod H) (prodArr B W) := by
  obtain ⟨S,a,b,hS,ha,hb,r⟩ := h
  let f (z : (J × K) × I × K) := (z.1.1,z.2.1)
  have hf : ((G.prod H).prod (F.prod H)).Morph (G.prod F) f := fun g => ⟨g.1.1,g.2.1⟩
  refine ⟨fun z => S (f z) * if z.1.2 = z.2.2 then 1 else 0,
    fun z => a (f z) ⊗ₘ 𝟙 _, fun z => b (f z) ⊗ₘ 𝟙 _,
    (hS.comp f hf).mul
      (.eq_test (G:=H) _ _ (fun g => g.1.2) (fun g => g.2.2)),
    fun g => congrArg (· ⊗ₘ 𝟙 _) (ha (hf g)), fun g => congrArg (· ⊗ₘ 𝟙 _) (hb (hf g)), ?_⟩
  unfold prodArr
  intro
  rw [r,sum_tensor]
  simp only [tensorHom_comp_tensorHom]
  simp [Fintype.sum_prod_type,f,q_tensor]

lemma Yields.mul_right (h : Yields x y) (z : Term d C) : Yields (x*z) (y*z) := by
  induction h with
  | gets h =>
    induction z with
    | @term K H P Q W =>
      have := H.finite
      let := Fintype.ofFinite K
      exact .gets (gets_prod h H W)
  | refl => exact .refl _
  | trans _ _ h k => exact h.trans k

lemma Yields.pow [SymmetricCategory C] (h : Yields x y) (n : ℕ) : Yields (x^n) (y^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .refl _
  | succ n ih =>
    rw [pow_succ,pow_succ]
    refine (ih.mul_right x).trans ?_
    rw [mul_comm _ x, mul_comm _ y]
    exact h.mul_right _

omit [Linear ℚ C] in
lemma prodArr_add (A : I → (Y ⟶ Z)) (B B' : J → (U ⟶ V)) :
    prodArr A (B + B') = prodArr A B + prodArr A B' :=
  funext fun _ => MonoidalPreadditive.tensor_add ..

omit [Linear ℚ C] in
lemma add_prodArr (A A' : I → (Y ⟶ Z)) (B : J → (U ⟶ V)) :
    prodArr (A + A') B = prodArr A B + prodArr A' B :=
  funext fun _ => MonoidalPreadditive.add_tensor ..

omit [Linear ℚ C] in
lemma SumHere.mul_right (h : SumHere s x y z) {u} (k : Here s u) :
    SumHere s (x*u) (y*u) (z*u) := by
  cases h; cases k
  rw [term_mul,term_mul,term_mul,add_prodArr]
  exact .mk (.prod ‹_› ‹_›) _ _

variable [Length C]

inductive Price (p : SVal d) : Term d C → ℝ → Prop
  | mk {I : Type} (F : Format (Point d) I) (a : I → ℚ) {Y Z : C} (g : Y ⟶ Z) :
    Price p (term F (fun i => a i • g)) (p F a * rk g)

variable [Length.Multiplicative C] {p : SVal d} {a b : ℝ}

lemma Price.mul (hp : Scalar p) (h : Price p x a) (k : Price p y b) :
    Price p (x*y) (a*b) := by
  obtain ⟨F,r,f⟩ := h
  obtain ⟨G,s,g⟩ := k
  rw [term_mul, mul_mul_mul_comm]
  unfold prodArr
  simp_rw [q_tensor,tensor_q]
  simpa only [hp.mul,rk_tensorHom,mul_smul]
    using Price.mk (p:=p) (F.prod G) (fun z => r z.1 * s z.2) (f ⊗ₘ g)

omit [TensorExact C] in
lemma Price.unit (F : Format (Point d) I) (a : I → ℚ) :
    Price p (term F (fun i => a i • 𝟙 (𝟙_ C))) (p F a) := by
  simpa [Length.Multiplicative.len_unit] using Price.mk (p:=p) F a (𝟙 (𝟙_ C))

omit [TensorExact C] in
lemma Price.one (hp : Scalar p) : Price p (1 : Term d C) 1 := by
  simpa [hp.one] using! Price.unit (C:=C) (p:=p) (leg e Unit) (fun _ => 1)

lemma Price.pow [SymmetricCategory C] (hp : Scalar p) (h : Price p x a) (n : ℕ) :
    Price p (x^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact .one hp
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hp h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend
