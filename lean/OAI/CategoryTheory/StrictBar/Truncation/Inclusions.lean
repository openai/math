import OAI.CategoryTheory.DG.DGCat.Limits

/-!
We give tests for a DG functor to factor through a subcategory and for such factorizations to
commute with tensor products.
-/

namespace OAI.CategoryTheory.StrictBar.Truncation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory
open DG DG.DGCat
open OAI.Algebra.BigradedComplex BigradedDG DGCat
open BigradedDG.Subquotient

variable {A B C : DG.DGCat}

def FactorsVia (f : C ⟶ A) (v : B ⟶ A) : Prop :=
  ∃ g, g ≫ v = f

structure Inclusion (A : DG.DGCat) where
  src : DG.DGCat
  ι : src ⟶ A
  pick : A.Obj → src.Obj
  onto : ∀ x, ι.obj (pick x) = x
  one : Function.Injective ι.obj
  inj : ∀ a b, Function.Injective (ι.map a b)

section
variable {X Y Z W : Cochain}

private theorem tp_inj (f : X ⟶ Y) (g : Z ⟶ W)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (f ⊗ₘ g) := by
  change Function.Injective (TensorProduct.map f.map g.map)
  obtain ⟨p, hp⟩ := f.map.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨q, hq⟩ := g.map.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  apply Function.LeftInverse.injective (g := TensorProduct.map p q)
  intro x
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hp, hq, TensorProduct.map_id]
  rfl

lemma project (f : X ⟶ Y) (i : Degree) (x : X) :
    f (X.cx.proj i x) = Y.cx.proj i (f x) :=
  hom_proj ..

private theorem factorsVia_of_range (f : X ⟶ Y) (v : Z ⟶ Y)
    (inj : Function.Injective v)
    (h : ∀ x, ∃ z, v z = f x) :
    ∃ k : X ⟶ Z, ∀ x, v (k x) = f x := by
  choose g hg using h
  exact ⟨{
    map := {
      toFun := g
      map_add' := fun x y => inj (by rw [hg, map_add, map_add, hg, hg])
      map_smul' := fun c x => inj (by rw [hg,map_smul,map_smul,hg]; rfl) }
    preservesDegree := fun i x hx =>
      Z.cx.mem_component.mpr (inj (by
        change v (Z.cx.proj _ (g x)) = v (g x)
        rw [project, hg, ← project, X.cx.mem_component.mp hx]))
    comm := fun x => inj (by
      change v (g _) = _
      rw [hg]
      exact (f.comm x).trans ((congrArg Y.d (hg x).symm).trans (v.comm _).symm))
  }, hg⟩

end

namespace Inclusion

variable (L : Inclusion A)

abbrev fib (x y : A.Obj) :=
  on L.ι (L.onto x) (L.onto y)

theorem injective_on {a b x y} (ha : L.ι.obj a = x) (hb : L.ι.obj b = y) :
    Function.Injective (on L.ι ha hb) := by
  cases ha; cases hb; exact L.inj ..

theorem factorsVia_iff (f : C ⟶ A) :
    FactorsVia f L.ι ↔ ∀ a b x, ∃ z, L.fib _ _ z = f.map a b x := by
  constructor
  · rintro ⟨g, rfl⟩ a b x
    let eqn (c : C.Obj) : g.obj c = L.pick ((g ≫ L.ι).obj c) :=
      L.one (L.onto _).symm
    exact ⟨on g (eqn a) (eqn b) x, on_comp_map ..⟩
  · intro h
    choose k hk using fun a b =>
      factorsVia_of_range _ (L.fib (f.obj a) (f.obj b)) (L.injective_on ..) (h a b)
    refine ⟨{
      obj := fun a => L.pick (f.obj a)
      map := k
      map_comp := ?_
      map_unit := ?_ }, ?_⟩
    · intro a b c x y
      apply L.injective_on (L.onto _) (L.onto _)
      refine (hk a c _).trans (Eq.trans ?_ (on_mul _ _ (L.onto (f.obj b)) _ _ _).symm)
      exact (f.map_comp x y).trans (congrArg₂ (fun u v => (A.comp _ _ _).e u v) (hk b c x).symm
          (hk a b y).symm)
    · intro a
      apply L.injective_on (L.onto _) (L.onto _)
      exact (hk a a _).trans ((f.map_unit a).trans (on_unit ..).symm)
    · refine hom_ext (fun a => L.onto _) fun a b => ?_
      rw [← on_comp _ _ rfl rfl (L.onto _) (L.onto _)]
      exact DFunLike.ext _ _ (hk a b)

theorem mono : Mono L.ι where
  right_cancellation g h e := by
    apply hom_ext (fun a => L.one (obj_congr e a))
    intro a b
    refine DFunLike.ext _ _ fun x => ?_
    apply L.inj
    exact (on_comp_map _ _ _ _ rfl rfl _).trans
      ((DFunLike.congr_fun (on_congr e _ _ rfl rfl) x))

def full (A : DG.DGCat) : Inclusion A where
  src := A
  ι := 𝟙 _
  pick := id
  onto _ := rfl
  one := fun _ _ => id
  inj _ _ := fun _ _ => id

def tensor (M : Inclusion B) : Inclusion (A ⊗ B) where
  src := L.src ⊗ M.src
  ι := L.ι ⊗ₘ M.ι
  pick := Prod.map L.pick M.pick
  onto x := Prod.ext (L.onto x.1) (M.onto x.2)
  one _ _ h := Prod.ext (L.one (congrArg Prod.fst h)) (M.one (congrArg Prod.snd h))
  inj a b := tp_inj (L.ι.map ..) (M.ι.map ..) (L.inj a.1 b.1) (M.inj a.2 b.2)

theorem fib_tensor (M : Inclusion B) (x y : (A ⊗ B).Obj) :
    (L.tensor M).fib x y = L.fib x.1 y.1 ⊗ₘ M.fib x.2 y.2 :=
  on_tensor ..

def slice (S : Slice A A.Obj) (fix : ∀ x, S.obj x = x) : Inclusion A where
  src := S.cat
  ι := S.inclusion
  pick := id
  onto := fix
  one x y e := (fix x).symm.trans (e.trans (fix y))
  inj _ _ _ _ e := Subtype.ext e

end Inclusion

structure RestrictionTest (A : DG.DGCat) where
  tgt : DG.DGCat
  f : A ⟶ tgt
  inclusion : Inclusion tgt

universe u v
variable {I : Sort u} {J : Sort v}

section
variable (T : I → RestrictionTest A)

private def part (a b : A.Obj) : Subcomplex (A.homComplex a b) where
  σ := {
    carrier := {x | ∀ i, ∃ y, (T i).inclusion.fib _ _ y = on (T i).f (a := a) (b := b) rfl rfl x}
    add_mem' := by
      intro _ _ h k i
      obtain ⟨x, hx⟩ := h i
      obtain ⟨y, hy⟩ := k i
      exact ⟨x+y, by rw [map_add, map_add, hx, hy]⟩
    zero_mem' := fun _ => ⟨0, by rw [map_zero, map_zero]⟩
    smul_mem' := by
      intro c _ h i
      obtain ⟨x, hx⟩ := h i
      exact ⟨c • x, by rw [map_smul,map_smul,hx]⟩ }
  graded := by
    intro k x hx i
    obtain ⟨y, hy⟩ := hx i
    exact ⟨_, (project _ k y).trans (by rw [hy, project])⟩
  d_mem := by
    intro x hx i
    obtain ⟨y, hy⟩ := hx i
    exact ⟨_, ((T i).inclusion.fib _ _ |>.comm y).trans
      ((congrArg _ hy).trans ((T i).f.map a b |>.comm x).symm)⟩

private def sliceT : Slice A A.Obj where
  obj := id
  part := part T
  mul := by
    intro a b c x y hx hy i
    obtain ⟨p, hp⟩ := hx i
    obtain ⟨q, hq⟩ := hy i
    refine ⟨_, (on_mul _ _ ((T i).inclusion.onto _) _ p q).trans ?_⟩
    exact (congrArg₂ (fun u v => ((T i).tgt.comp _ _ _).e u v) hp hq).trans
      ((T i).f.map_comp x y).symm
  unit _ i := ⟨_, (on_unit ..).trans ((T i).f.map_unit _).symm⟩

def simultaneousRestriction : Inclusion A :=
  Inclusion.slice (sliceT T) (fun _ => rfl)

theorem factorsVia_simultaneousRestriction (f : C ⟶ A) :
    FactorsVia f (simultaneousRestriction T).ι ↔ ∀ i, FactorsVia (f ≫ (T i).f)
      (T i).inclusion.ι := by
  rw [Inclusion.factorsVia_iff]
  constructor
  · intro h i
    refine ((T i).inclusion.factorsVia_iff _).mpr fun a b x => ?_
    obtain ⟨y, hy⟩ := h a b x
    change ∃ z, (T i).inclusion.fib _ _ z = (T i).f.map _ _ (f.map a b x)
    rw [← hy]
    exact y.property i
  · intro h a b x
    exact ⟨⟨_, fun i => ((T i).inclusion.factorsVia_iff _).mp (h i) a b x⟩, rfl⟩

end

section Coefficients

open scoped Classical
variable {X Y Z : Cochain}

private abbrev coeff :
    TensorProduct ℂ X Y ≃ₗ[ℂ] (Module.Free.ChooseBasisIndex ℂ Y →₀ X) :=
  TensorProduct.equivFinsuppOfBasisRight (Module.Free.chooseBasis ..)

private theorem coeff_map (f : X →ₗ[ℂ] Z) (z : TensorProduct ℂ X Y) (k) :
    coeff (X := Z) (Y := Y) (TensorProduct.map f LinearMap.id z) k =
      f (coeff (X := X) (Y := Y) z k) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    unfold coeff
    rw [TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul]
  | add u v hu hv =>
    rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, map_add, hu, hv]

private theorem coeff_lands (v : X ⟶ Z) (inj : Function.Injective v)
    (z : (Z ⊗ Y : Cochain)) :
    (∃ w, (v ⊗ₘ 𝟙 Y) w = z) ↔
      ∀ k, ∃ t, v t = coeff (X := Z) (Y := Y) z k := by
  constructor
  · rintro ⟨w, rfl⟩ k
    exact ⟨_, (coeff_map v.map w k).symm⟩
  · intro h
    obtain ⟨p, hp⟩ := v.map.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr inj)
    refine ⟨TensorProduct.map p LinearMap.id z, ?_⟩
    change TensorProduct.map v.map LinearMap.id _ = z
    apply (coeff (X := Z) (Y := Y)).injective
    refine Finsupp.ext fun k => ?_
    obtain ⟨t, ht⟩ := h k
    rw [coeff_map, coeff_map, ← ht]
    exact congrArg v (DFunLike.congr_fun hp t)

private abbrev cutCoeff (x y : (A ⊗ B).Obj) :=
  coeff (X := A.homComplex x.1 y.1) (Y := B.homComplex x.2 y.2)

private theorem factorsVia_whisker (L : Inclusion A) (f : C ⟶ A ⊗ B) :
    FactorsVia f (L.ι ▷ B) ↔ ∀ a b x k,
      ∃ z, L.fib (f.obj a).1 (f.obj b).1 z =
        cutCoeff (f.obj a) (f.obj b) (f.map a b x) k := by
  refine ((L.tensor (Inclusion.full B)).factorsVia_iff f).trans ?_
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun x => ?_
  rw [Inclusion.fib_tensor]
  exact coeff_lands _ (L.injective_on ..) _

theorem factorsVia_whisker_simultaneousRestriction (T : I → RestrictionTest A) (f : C ⟶ A ⊗ B)
    (h : ∀ i, FactorsVia (f ≫ (T i).f ▷ B) ((T i).inclusion.ι ▷ B)) :
    FactorsVia f ((simultaneousRestriction T).ι ▷ B) := by
  rw [factorsVia_whisker]
  intro a b x k
  refine ⟨⟨_, ?_⟩, rfl⟩
  intro i
  obtain ⟨z, hz⟩ := (factorsVia_whisker _ _).mp (h i) a b x k
  exact ⟨z, hz.trans (coeff_map ((T i).f.map _ _).map (f.map a b x) k)⟩

end Coefficients

private theorem both {X Y Z W : Cochain} (v : X ⟶ Z) (w : Y ⟶ W)
    (inj : Function.Injective v)
    (z : (Z ⊗ W : Cochain))
    (left : ∃ t, (v ⊗ₘ 𝟙 W) t = z)
    (right : ∃ t, (𝟙 Z ⊗ₘ w) t = z) :
    ∃ t, (v ⊗ₘ w) t = z := by
  obtain ⟨p, hp⟩ := v.map.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨x, hx⟩ := left
  obtain ⟨y, hy⟩ := right
  change TensorProduct.map v.map LinearMap.id x = z at hx
  change TensorProduct.map LinearMap.id w.map y = z at hy
  refine ⟨TensorProduct.map p LinearMap.id y, ?_⟩
  calc
    _ = TensorProduct.map v.map w.map (TensorProduct.map p LinearMap.id y) := rfl
    _ = TensorProduct.map (v.map ∘ₗ p) LinearMap.id z := by
      rw [← hy]
      simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp,
        LinearMap.id_comp, LinearMap.comp_id]
    _ = z := by
      rw [← hx, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
        LinearMap.comp_assoc, hp, LinearMap.comp_id, LinearMap.comp_id]

theorem factorsVia_tensor (L : Inclusion A) (M : Inclusion B) (f : C ⟶ A ⊗ B)
    (left : FactorsVia f (L.ι ▷ B)) (right : FactorsVia f (A ◁ M.ι)) :
    FactorsVia f (L.ι ⊗ₘ M.ι) := by
  refine ((L.tensor M).factorsVia_iff _).mpr fun a b x => ?_
  have h := ((L.tensor (Inclusion.full B)).factorsVia_iff f).mp left a b x
  have k := (((Inclusion.full A).tensor M).factorsVia_iff f).mp right a b x
  rw [Inclusion.fib_tensor] at h k ⊢
  exact both _ _ (L.injective_on ..) _ h k

open BraidedCategory

theorem factorsVia_tensor_simultaneousRestriction (T : I → RestrictionTest A)
    (U : J → RestrictionTest B)
    (f : C ⟶ A ⊗ B)
    (left : ∀ i, FactorsVia (f ≫ (T i).f ▷ B) ((T i).inclusion.ι ▷ B))
    (right : ∀ j,
      FactorsVia ((f ≫ (β_ A B).hom) ≫ (U j).f ▷ A) ((U j).inclusion.ι ▷ A)) :
    FactorsVia f ((simultaneousRestriction T).ι ⊗ₘ (simultaneousRestriction U).ι) := by
  refine factorsVia_tensor _ _ f (factorsVia_whisker_simultaneousRestriction _ f left) ?_
  obtain ⟨g, hg⟩ := factorsVia_whisker_simultaneousRestriction _ _ right
  refine ⟨g ≫ (β_ _ _).inv, ?_⟩
  rw [Category.assoc, ← braiding_inv_naturality_left, ← Category.assoc, hg,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

end

end OAI.CategoryTheory.StrictBar.Truncation
