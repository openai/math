module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact

/-!
# Elements from finite modules and their relations

Suppose `W : ModuleCat R ⥤ C` exact. An element x of W X is supported if it
can be expressed as a single symbol W(p : A ⟶ X)(z) for a finite module A.
We can even take z detecting, so that every equation f(x)=0 which holds in W
already holds on A.

Finiteness matters here: in general we are not asking for compatibility
with infinite constructions. No need to assume W cocontinuous either.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.FM

universe u

variable {S : Type u} [Ring S]
variable {C : Type*} [Category* C] [Abelian C]
variable (W : ModuleCat.{u} S ⥤ C) {X Y : ModuleCat.{u} S}

def Supported (x : El (W.obj X)) : Prop :=
  ∃ (A : ModuleCat.{u} S) (_ : Finite A) (z : El (W.obj A)) (p : A ⟶ X), ap (W.map p) z = x

def Detecting (x : El (W.obj X)) : Prop :=
  ∀ {Y} (p : X ⟶ Y), ap (W.map p) x = 0 → p = 0

private lemma shrink [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    [Finite X] (z : El (W.obj X)) :
    ∃ (A : ModuleCat.{u} S) (_ : Finite A) (y : El (W.obj A)) (p : A ⟶ X),
      Detecting W y ∧ ap (W.map p) y = z := by
  classical
  induction h : Nat.card X using Nat.strong_induction_on generalizing X with
  | h n ih =>
  let := Fintype.ofFinite X
  by_cases hmin : ∀ {Y} (f : X ⟶ Y), ap (W.map f) z = 0 → f = 0
  · exact ⟨X,inferInstance,z,𝟙 _,hmin,by simp⟩
  push Not at hmin
  obtain ⟨Y,f,hz,hf⟩ := hmin
  let k := kernel.ι f
  have kinj := (ModuleCat.mono_iff_injective k).mp inferInstance
  have : Finite (kernel f : ModuleCat S) := Finite.of_injective _ kinj
  let := Fintype.ofFinite (kernel f : ModuleCat S)
  have lt : Nat.card (kernel f : ModuleCat S) < n := by
    rw [← h,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    refine Fintype.card_lt_of_injective_not_surjective _ kinj (fun s => hf ?_)
    have := (ModuleCat.epi_iff_surjective k).mpr s
    rw [← cancel_epi k,comp_zero]; exact kernel.condition _
  obtain ⟨y,rfl⟩ := (exact_mk_iff ..).mp ((ExactPair.kernel f).map W).exact z hz
  obtain ⟨A,hA,w,p,d,rfl⟩ := ih _ lt y rfl
  exact ⟨A,hA,w,p ≫ k,d,by rw [W.map_comp,ap_comp]⟩

lemma supported [Finite X] (x : El (W.obj X)) : Supported W x :=
  ⟨X,inferInstance,x,𝟙 X,by simp⟩

lemma supported_zero : Supported W (0 : El (W.obj X)) :=
  ⟨ModuleCat.of S PUnit, inferInstanceAs (Finite PUnit), 0,0,map_zero _⟩

variable {W} {x y : El (W.obj X)}

lemma Supported.map (s : Supported W x) (f : X ⟶ Y) : Supported W (ap (W.map f) x) :=
  let ⟨A,h,z,p,e⟩ := s
  ⟨A,h,z,p ≫ f,by rw [W.map_comp,ap_comp,e]⟩

variable [W.Additive]

lemma Detecting.eq (d : Detecting W x) {f g : X ⟶ Y}
    (h : ap (W.map f) x = ap (W.map g) x) : f = g :=
  sub_eq_zero.mp (d _ (by rw [W.map_sub,ap_sub,h,sub_self]))

lemma Supported.neg (s : Supported W x) : Supported W (-x) :=
  let ⟨A,h,z,p,e⟩ := s
  ⟨A,h,z,-p,by rw [W.map_neg,ap_neg,e]⟩

lemma Supported.finite_family {I : Type u} [Finite I] {X : I → ModuleCat.{u} S}
    {x : ∀ i, El (W.obj (X i))} (s : ∀ i, Supported W (x i)) :
    ∃ (A : ModuleCat.{u} S) (_ : Finite A) (z : El (W.obj A)) (p : ∀ i, A ⟶ X i),
      ∀ i, ap (W.map (p i)) z = x i := by
  choose B h y q e using s
  classical
  let := Fintype.ofFinite I
  let A := ModuleCat.of S (∀ i, B i)
  let a (i) : B i ⟶ A := ModuleCat.ofHom (LinearMap.single S (fun i => B i) i)
  let b (i) : A ⟶ B i := ModuleCat.ofHom (LinearMap.proj i)
  refine ⟨A, inferInstanceAs (Finite (∀ i, B i)), ∑ i, ap (W.map (a i)) (y i),
    fun i => b i ≫ q i, fun i => ?_⟩
  rw [W.map_comp,ap_comp,map_sum,Finset.sum_eq_single i]
  · have : a i ≫ b i = 𝟙 _ := ConcreteCategory.hom_ext _ _
      (fun v => Pi.single_eq_same (M:=fun i => B i) i v)
    rw [← ap_comp (W.map (a i)),← W.map_comp,this,W.map_id,ap_id,e]
  · intro j _ ne
    have : a j ≫ b i = 0 := ConcreteCategory.hom_ext _ _
      (fun v => Pi.single_eq_of_ne (M:=fun i => B i) ne.symm _)
    rw [← ap_comp,← W.map_comp,this,W.map_zero,ap_zero]
  · simp

lemma Supported.add (s : Supported W x) (t : Supported W y) : Supported W (x+y) := by
  let f (i : ULift.{u} Bool) := if i.down then x else y
  obtain ⟨A,h,z,p,e⟩ := finite_family (x:=f) (by rintro ⟨_|_⟩; exact t; exact s)
  exact ⟨A,h,z,p ⟨true⟩ + p ⟨false⟩, by rw [W.map_add,ap_add,e,e]; rfl⟩

lemma Supported.sub (s : Supported W x) (t : Supported W y) : Supported W (x-y) :=
  sub_eq_add_neg x y ▸ s.add t.neg

variable [PreservesFiniteLimits W] [PreservesFiniteColimits W]

lemma Supported.detect (s : Supported W x) :
    ∃ (A : ModuleCat.{u} S) (_ : Finite A) (z : El (W.obj A)) (p : A ⟶ X),
      Detecting W z ∧ ap (W.map p) z = x := by
  obtain ⟨B,_,y,q,rfl⟩ := s
  obtain ⟨A,h,z,p,d,rfl⟩ := shrink W y
  exact ⟨A,h,z,p ≫ q,d, by rw [W.map_comp,ap_comp]⟩

theorem Supported.zero (s : Supported W x)
    (h : ∀ t : X, (∀ {Y} (f : X ⟶ Y), ap (W.map f) x = 0 → f t = 0) → t = 0) :
    x = 0 := by
  obtain ⟨_,_,_,p,d,rfl⟩ := s.detect
  have e : p = 0 := ConcreteCategory.hom_ext _ _ (fun v =>
    h (p v) (fun f hf => ConcreteCategory.congr_hom
      (d (p ≫ f) (by rwa [W.map_comp,ap_comp])) v))
  rw [e,W.map_zero,ap_zero]

lemma Supported.lift (s : Supported W x) (g : Y ⟶ X)
    (h : ∀ t : X, (∀ {Z} (f : X ⟶ Z), ap (W.map f) x = 0 → f t = 0) → ∃ a, g a = t) :
    ∃ y, ap (W.map g) y = x := by
  obtain ⟨_,_,_,p,d,rfl⟩ := s.detect
  apply (exact_mk_iff ..).mp ((ExactPair.cokernel g).map W).exact
  have e : p ≫ cokernel.π g = 0 := by
    apply ConcreteCategory.hom_ext
    intro v
    obtain ⟨a,ea⟩ := h (p v) (fun f hf => ConcreteCategory.congr_hom
      (d (p ≫ f) (by rwa [W.map_comp,ap_comp])) v)
    change (cokernel.π g) (p v) = 0
    rw [← ea]
    exact ConcreteCategory.congr_hom (cokernel.condition g) a
  rw [← ap_comp,← W.map_comp,e,W.map_zero,ap_zero]

variable (W)

theorem zero_of_relations [Finite X] (z : El (W.obj X))
    (h : ∀ x : X, (∀ {Y} (f : X ⟶ Y), ap (W.map f) z = 0 → f x = 0) → x = 0) :
    z = 0 :=
  (supported W z).zero h

end BSD.SharedCat.FM

end OAI.NumberTheory.BirchSwinnertonDyer
