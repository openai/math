import OAI.CategoryTheory.BigradedDG.TensorTwists

/-!
Functors preserving the potential act on twisted objects and commute with specialization and
localization.
-/

/-! ## Categories with potential -/

namespace OAI.CategoryTheory.BigradedDG.Curved

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

section
open OAI.Algebra.BigradedComplex BigradedDG
open DG _root_.CategoryTheory Category MonoidalCategory

section Legs

variable {A B C D : DG.DGCat}
 {i j : A.Obj} {s t : B.Obj} {v w : C.Obj}

lemma run_hcongr {f g : A ⟶ B} (h : f = g) (a : A.homComplex i j) :
    f.map _ _ a ≍ g.map _ _ a :=
  h ▸ HEq.refl _

lemma leg_ext {f g : A ⊗ B ⟶ C}
    (w : ∀ s, includeLeft A s ≫ f = includeLeft A s ≫ g)
    (e : ∀ i, includeRight i B ≫ f = includeRight i B ≫ g) : f = g := by
  have o : f.obj = g.obj := funext fun i =>
    congrArg (fun h => h.obj i.1) (w i.2)
  rcases f with ⟨u, F, fu, fc⟩
  rcases g with ⟨v, G, gu, gc⟩
  cases (o : u = v)
  suffices F = G by cases this; rfl
  funext x y
  rcases x with ⟨i, s⟩
  rcases y with ⟨j, t⟩
  apply CochainMap.eq_of_apply_eq
  intro z
  induction z using Tensor.ind with
  | ha _ _ h k => rw [CochainMap.map_add,h,k,CochainMap.map_add]
  | hp a b _ _ _ _ =>
    have ew : F _ _ ((includeLeft A t).map _ _ a) = G _ _ ((includeLeft A t).map _ _ a) :=
      eq_of_heq (run_hcongr (w t) a)
    have ee : F _ _ ((includeRight i B).map _ _ b) = G _ _ ((includeRight i B).map _ _ b) :=
      eq_of_heq (run_hcongr (e i) b)
    erw [← includeLeft_includeRight a b, fu, gu, ew, ee]

lemma includeLeft_nat_map (s : B.Obj) (f : A ⟶ C) (g : B ⟶ D) (a : A.homComplex i j) :
    (f ⊗ₘ g).map _ _ ((includeLeft A s).map _ _ a) =
      (includeLeft C (g.obj s)).map _ _ (f.map _ _ a) :=
  (Tensor.map_prod (f.map i j) (g.map s s) a (B.unit s)).trans
    (congrArg _ (g.map_unit s))

lemma includeRight_nat_map (i : A.Obj) (f : A ⟶ C) (g : B ⟶ D) (b : B.homComplex s t) :
    (f ⊗ₘ g).map _ _ ((includeRight i B).map _ _ b) =
      (includeRight (f.obj i) D).map _ _ (g.map _ _ b) :=
  (Tensor.map_prod (f.map i i) (g.map s t) (A.unit i) b).trans
    (congrArg (fun x => seriesTensor.e x (g.map _ _ b)) (f.map_unit i))

@[reassoc]
lemma includeLeft_nat (s : B.Obj) (f : A ⟶ C) (g : B ⟶ D) :
    includeLeft A s ≫ (f ⊗ₘ g) = f ≫ includeLeft C (g.obj s) :=
  DGCat.DGFunctor.ext' rfl fun _ _ => heq_of_eq (CochainMap.eq_of_apply_eq
      (includeLeft_nat_map s f g))

@[reassoc]
lemma includeRight_nat (i : A.Obj) (f : A ⟶ C) (g : B ⟶ D) :
    includeRight i B ≫ (f ⊗ₘ g) = g ≫ includeRight (f.obj i) D :=
  DGCat.DGFunctor.ext' rfl fun _ _ => heq_of_eq (CochainMap.eq_of_apply_eq
      (includeRight_nat_map i f g))

@[reassoc]
lemma assoc_includeLeft (s : B.Obj) (v : C.Obj) :
    includeLeft A s ≫ includeLeft _ v ≫ (α_ A B C).hom = includeLeft A (B := B ⊗ C) (s, v) :=
  DGCat.DGFunctor.ext' rfl fun _ _ => heq_of_eq <| CochainMap.eq_of_apply_eq fun a =>
    Tensor.assocIso_prod _ _ a (B.unit s) (C.unit v)

@[reassoc]
lemma assoc_mid (i : A.Obj) (v : C.Obj) :
    includeRight i B ≫ includeLeft _ v ≫ (α_ A B C).hom = includeLeft B v ≫ includeRight i _ :=
  DGCat.DGFunctor.ext' rfl fun _ _ => heq_of_eq <| CochainMap.eq_of_apply_eq fun b =>
    Tensor.assocIso_prod _ _ (A.unit i) b (C.unit v)

@[reassoc]
lemma assoc_includeRight (i : A.Obj) (s : B.Obj) :
    includeRight (i, s) C ≫ (α_ A B C).hom = includeRight s C ≫ includeRight i _ :=
  DGCat.DGFunctor.ext' rfl fun _ _ => heq_of_eq <| CochainMap.eq_of_apply_eq fun c =>
    Tensor.assocIso_prod _ _ (A.unit i) (B.unit s) c

lemma left_includeRight : includeRight (A := 𝟙_ DG.DGCat) () B ≫ (λ_ B).hom = 𝟙 B :=
  DGCat.DGFunctor.ext' rfl fun s t => heq_of_eq <| CochainMap.eq_of_apply_eq fun b =>
    (DGCat.TensorUnit.leftUnitor_hom (B.homComplex s t) (1 : ℂ) b).trans (one_smul ℂ b)

lemma right_includeLeft : includeLeft A (B := 𝟙_ DG.DGCat) () ≫ (ρ_ A).hom = 𝟙 A :=
  DGCat.DGFunctor.ext' rfl fun i j => heq_of_eq <| CochainMap.eq_of_apply_eq fun a =>
    (DGCat.TensorUnit.rightUnitor_hom (A.homComplex i j) a (1 : ℂ)).trans (one_smul ℂ a)

lemma left_includeRight_inv : (λ_ B).inv = includeRight (A := 𝟙_ DG.DGCat) () B := by
  rw [← cancel_mono (λ_ B).hom, Iso.inv_hom_id, left_includeRight]

lemma right_includeLeft_inv : (ρ_ A).inv = includeLeft A (B := 𝟙_ DG.DGCat) () := by
  rw [← cancel_mono (ρ_ A).hom, Iso.inv_hom_id, right_includeLeft]

@[reassoc]
lemma braid_includeLeft (s : B.Obj) :
    includeLeft A s ≫ (β_ A B).hom = includeRight s A := by
  refine DGCat.DGFunctor.ext' rfl (fun i j => heq_of_eq <| CochainMap.eq_of_apply_eq fun a => ?_)
  induction a using (A.homComplex i j).cx.toGrading.induction with
  | A _ _ h k => erw [CochainMap.map_add,h,k,CochainMap.map_add]; rfl
  | H _ _ ha =>
    exact (Tensor.symmH_eq _ _ ha (B.units.deg s)).trans (by rw [koszulSign_zero, one_smul]; rfl)

@[reassoc]
lemma braid_includeRight (i : A.Obj) :
    includeRight i B ≫ (β_ A B).hom = includeLeft B i := by
  rw [← braid_includeLeft, Category.assoc, SymmetricCategory.symmetry, comp_id]

/-- Add endomorphisms along independent legs. -/
abbrev tensorSum (a : A.homComplex i i) (b : B.homComplex s s) : (A ⊗ B).homComplex (i, s) (i, s) :=
  (includeLeft A s).map _ _ a + (includeRight i B).map _ _ b

lemma tensorSum_nat (a : A.homComplex i i) (b : B.homComplex s s)
    (f : A ⟶ C) (g : B ⟶ D) :
    (f ⊗ₘ g).map _ _ (Curved.tensorSum a b) = Curved.tensorSum (f.map _ _ a) (g.map _ _ b) := by
  rw [Curved.tensorSum, CochainMap.map_add, includeLeft_nat_map, includeRight_nat_map]

lemma tensorSum_assoc (a : A.homComplex i i) (b : B.homComplex s s) (c : C.homComplex v v) :
    (α_ A B C).hom.map _ _ (Curved.tensorSum (Curved.tensorSum a b) c) = Curved.tensorSum a
      (Curved.tensorSum b c) := by
  unfold Curved.tensorSum
  rewrite (transparency := .default) [CochainMap.map_add, CochainMap.map_add, CochainMap.map_add, CochainMap.map_add, add_assoc]
  exact congrArg₂ (· + ·) (eq_of_heq (run_hcongr (assoc_includeLeft s v) a)) <|
    congrArg₂ (· + ·) (eq_of_heq (run_hcongr (assoc_mid i v) b))
      (eq_of_heq (run_hcongr (assoc_includeRight i s) c))

lemma tensorSum_left (b : B.homComplex s s) :
    (λ_ B).hom.map ((), s) _ (Curved.tensorSum 0 b) = b := by
  rw [Curved.tensorSum, CochainMap.map_zero, zero_add]
  exact eq_of_heq (run_hcongr left_includeRight b)

lemma tensorSum_right (a : A.homComplex i i) :
    (ρ_ A).hom.map (i, ()) _ (Curved.tensorSum a 0) = a := by
  rw [Curved.tensorSum, CochainMap.map_zero, add_zero]
  exact eq_of_heq (run_hcongr right_includeLeft a)

lemma tensorSum_braid (a : A.homComplex i i) (b : B.homComplex s s) :
    (β_ A B).hom.map _ _ (Curved.tensorSum a b) = Curved.tensorSum b a := by
  rw [Curved.tensorSum, CochainMap.map_add, add_comm]
  exact congrArg₂ (· + ·) (eq_of_heq (run_hcongr (braid_includeRight i) b))
    (eq_of_heq (run_hcongr (braid_includeLeft s) a))

end Legs

lemma PreservesPotential.inv {A B : DG.DGCat} {P : Potential A} {Q : Potential B}
    {e : A ≅ B} (h : PreservesPotential P Q e.hom) :
    PreservesPotential Q P e.inv := by
  have surj : Function.Surjective e.hom.obj := fun j => ⟨e.inv.obj j,
    congrArg (fun f => f.obj j) e.inv_hom_id⟩
  have k : PreservesPotential P P (e.hom ≫ e.inv) := e.hom_inv_id.symm ▸ PreservesPotential.id P
  intro j
  obtain ⟨i, rfl⟩ := surj j
  rw [← h i]
  exact k i

/-- Dg category with strict potential. -/
structure WithPotential where
  cat : DG.DGCat
  P : Potential cat

namespace WithPotential

variable {X Y Z W : WithPotential}

structure Hom (X Y : WithPotential) where
  hom : X.cat ⟶ Y.cat
  sends : PreservesPotential X.P Y.P hom

instance : Category WithPotential where
  Hom := WithPotential.Hom
  id X := ⟨𝟙 X.cat, .id X.P⟩
  comp f g := ⟨_, f.sends.comp g.sends⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma Hom.ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

def forget : WithPotential ⥤ DG.DGCat where
  obj := cat
  map := Hom.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : forget.Faithful where
  map_injective := Hom.ext

def iso (e : X.cat ≅ Y.cat) (h : PreservesPotential X.P Y.P e.hom) : X ≅ Y where
  hom := ⟨_, h⟩
  inv := ⟨_, h.inv⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

instance : forget.ReflectsIsomorphisms where
  reflects f hf := by
    let e := iso (asIso (forget.map f)) f.sends
    exact (inferInstance : IsIso e.hom)

abbrev pair (X Y : WithPotential) : WithPotential := ⟨_, X.P.externalTensor Y.P⟩

abbrev pairMap (f : X ⟶ Z) (g : Y ⟶ W) : pair X Y ⟶ pair Z W :=
  ⟨f.hom ⊗ₘ g.hom, fun i =>
    (tensorSum_nat (X.P.val i.1) (Y.P.val i.2) f.hom g.hom).trans
      (congrArg₂ Curved.tensorSum (f.sends _) (g.sends _))⟩

instance : MonoidalCategory WithPotential where
  tensorObj := pair
  tensorHom := pairMap
  whiskerLeft X _ _ := pairMap (𝟙 X)
  whiskerRight f Y := pairMap f (𝟙 Y)
  tensorUnit := ⟨𝟙_ DG.DGCat, .zero _⟩
  associator X Y Z := iso (α_ X.cat Y.cat Z.cat) fun i =>
    tensorSum_assoc (X.P.val i.1.1) (Y.P.val i.1.2) (Z.P.val i.2)
  leftUnitor X := iso (λ_ X.cat) fun i => tensorSum_left (X.P.val i.2)
  rightUnitor X := iso (ρ_ X.cat) fun i => tensorSum_right (X.P.val i.1)
  tensorHom_def f g := Hom.ext (MonoidalCategory.tensorHom_def f.hom g.hom)
  id_tensorHom_id X Y := Hom.ext (id_tensorHom_id X.cat Y.cat)
  tensorHom_comp_tensorHom f g h k := Hom.ext
    (tensorHom_comp_tensorHom f.hom g.hom h.hom k.hom)
  whiskerLeft_id X Y := Hom.ext (whiskerLeft_id X.cat Y.cat)
  id_whiskerRight X Y := Hom.ext (id_whiskerRight X.cat Y.cat)
  associator_naturality f g h := Hom.ext (associator_naturality f.hom g.hom h.hom)
  leftUnitor_naturality f := Hom.ext (leftUnitor_naturality f.hom)
  rightUnitor_naturality f := Hom.ext (rightUnitor_naturality f.hom)
  pentagon W X Y Z := Hom.ext (pentagon W.cat X.cat Y.cat Z.cat)
  triangle X Y := Hom.ext (triangle X.cat Y.cat)

instance : SymmetricCategory WithPotential where
  braiding X Y := iso (β_ X.cat Y.cat) fun i =>
    tensorSum_braid (X.P.val i.1) (Y.P.val i.2)
  braiding_naturality_right X _ _ f := Hom.ext (BraidedCategory.braiding_naturality_right X.cat f.hom)
  braiding_naturality_left f Z := Hom.ext (BraidedCategory.braiding_naturality_left f.hom Z.cat)
  hexagon_forward X Y Z := Hom.ext (BraidedCategory.hexagon_forward X.cat Y.cat Z.cat)
  hexagon_reverse X Y Z := Hom.ext (BraidedCategory.hexagon_reverse X.cat Y.cat Z.cat)
  symmetry X Y := Hom.ext (SymmetricCategory.symmetry X.cat Y.cat)

instance : forget.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal {
    εIso := .refl _
    μIso _ _ := .refl _
    μIso_hom_natural_left _ _ := rfl
    μIso_hom_natural_right _ _ := rfl
    associativity X Y Z := by
      erw [Iso.refl_hom, Iso.refl_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id]
      rfl
    left_unitality X := by
      rw [Iso.refl_hom, id_whiskerRight]
      rfl
    right_unitality X := by
      rw [Iso.refl_hom, whiskerLeft_id]
      rfl
  }
  braided _ _ := rfl

/-- Category of curved twists. -/
def Tw (l : Bool) : WithPotential ⥤ DG.DGCat where
  obj X := X.P.twisted l
  map f := f.sends.func l
  map_id _ := rfl
  map_comp _ _ := rfl

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

open _root_.CategoryTheory.Functor.LaxMonoidal

/-- Lift a lax braided functor to one with potentials. -/
structure MonoidalPotential (F : C ⥤ DG.DGCat) [F.LaxBraided] where
  P (x : C) : Potential (F.obj x)
  map {x y : C} (f : x ⟶ y) : PreservesPotential (P x) (P y) (F.map f)
  unit : PreservesPotential (.zero _) (P _) (Functor.LaxMonoidal.ε F)
  tensor (x y : C) : PreservesPotential ((P x).externalTensor (P y)) (P _) (μ F x y)

variable {F : C ⥤ DG.DGCat}

def MonoidalPotential.lift [F.LaxBraided] (g : MonoidalPotential F) : C ⥤ WithPotential where
  obj x := ⟨_, g.P x⟩
  map f := ⟨_, g.map f⟩
  map_id x := Hom.ext (F.map_id x)
  map_comp f h := Hom.ext (F.map_comp f h)

instance [F.LaxBraided] (g : MonoidalPotential F) : g.lift.LaxBraided where
  ε := ⟨_, g.unit⟩
  μ x y := ⟨_, g.tensor x y⟩
  μ_natural_left f y := Hom.ext (μ_natural_left F f y)
  μ_natural_right x f := Hom.ext (μ_natural_right F x f)
  associativity x y z := Hom.ext (associativity F x y z)
  left_unitality x := Hom.ext (left_unitality F x)
  right_unitality x := Hom.ext (right_unitality F x)
  braided x y := Hom.ext (Functor.LaxBraided.braided (F := F) x y)

@[implicit_reducible] def MonoidalPotential.strong [F.Braided] (g : MonoidalPotential F) :
    g.lift.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal {
    εIso := iso (Functor.Monoidal.εIso F) g.unit
    μIso x y := iso (Functor.Monoidal.μIso F x y) (g.tensor x y)
    μIso_hom_natural_left f y := μ_natural_left g.lift f y
    μIso_hom_natural_right x f := μ_natural_right g.lift x f
    associativity := associativity g.lift
    left_unitality := left_unitality g.lift
    right_unitality := right_unitality g.lift
  }
  braided := Functor.LaxBraided.braided (F := g.lift)

end WithPotential
end

/-! ## Twisting is lax symmetric monoidal -/

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace WithPotential

open BigradedDG DG _root_.CategoryTheory Category MonoidalCategory

variable (l : Bool) {X Y Z W : WithPotential}

lemma unit_isZero : (𝟙_ WithPotential).P.IsZero := .none _

def unitMap : 𝟙_ DG.DGCat ⟶ (Tw l).obj (𝟙_ WithPotential) := unit_isZero.entry l

def tensorMap (X Y : WithPotential) :
    (Tw l).obj X ⊗ (Tw l).obj Y ⟶ (Tw l).obj (X ⊗ Y) :=
  tensorFunctor X.P Y.P l

@[reassoc]
lemma includeLeft_tensorMap (y : ((Tw l).obj Y).Obj) :
    includeLeft _ y ≫ tensorMap l X Y = (twistedLeft X.P y l : (Tw l).obj X ⟶ (Tw l).obj (X ⊗ Y)) :=
  twistedLeft_tensorFunctor ..

@[reassoc]
lemma includeRight_tensorMap (x : ((Tw l).obj X).Obj) :
    includeRight x _ ≫ tensorMap l X Y = (twistedRight x Y.P l : (Tw l).obj Y ⟶
        (Tw l).obj (X ⊗ Y)) :=
  twistedRight_tensorFunctor ..

lemma tensorMap_nat (f : X ⟶ Z) (g : Y ⟶ W) :
    tensorMap l X Y ≫ (Tw l).map (f ⊗ₘ g) =
      ((Tw l).map f ⊗ₘ (Tw l).map g) ≫ tensorMap l Z W := by
  apply leg_ext
  · intro y
    rw [includeLeft_nat_assoc, includeLeft_tensorMap_assoc, includeLeft_tensorMap]
    exact tw_ext _ _ (fun _ => rfl)
      (fun x => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n =>
        tensorSum_nat (x.cochain.val n) (y.cochain.val n) f.hom g.hom)
      (fun _ _ a => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n =>
        includeLeft_nat_map y.obj f.hom g.hom (toSeries a n))
  · intro x
    rw [includeRight_nat_assoc, includeRight_tensorMap_assoc, includeRight_tensorMap]
    exact tw_ext _ _ (fun _ => rfl)
      (fun y => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n =>
        tensorSum_nat (x.cochain.val n) (y.cochain.val n) f.hom g.hom)
      (fun _ _ a => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n =>
        includeRight_nat_map x.obj f.hom g.hom (toSeries a n))

lemma tensorMap_assoc (X Y Z : WithPotential) :
    (tensorMap l X Y ⊗ₘ 𝟙 ((Tw l).obj Z)) ≫ tensorMap l (X ⊗ Y) Z ≫ (Tw l).map (α_ X Y Z).hom =
    (α_ _ _ _).hom ≫ (𝟙 ((Tw l).obj X) ⊗ₘ tensorMap l Y Z) ≫ tensorMap l X (Y ⊗ Z) := by
  apply leg_ext
  · intro z
    rw [includeLeft_nat_assoc, includeLeft_tensorMap_assoc]
    apply leg_ext
    · intro y
      rw [includeLeft_tensorMap_assoc, assoc_includeLeft_assoc, includeLeft_nat_assoc, id_comp,
          includeLeft_tensorMap]
      exact tw_ext _ _ (fun _ => rfl)
        (fun x => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n =>
          tensorSum_assoc (x.cochain.val n) (y.cochain.val n) (z.cochain.val n))
        (fun _ _ a => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n =>
          eq_of_heq (run_hcongr (assoc_includeLeft y.obj z.obj) (toSeries a n)))
    · intro x
      rw [includeRight_tensorMap_assoc, assoc_mid_assoc, includeRight_nat_assoc,
          includeRight_tensorMap, includeLeft_tensorMap_assoc]
      exact tw_ext _ _ (fun _ => rfl)
        (fun y => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n =>
          tensorSum_assoc (x.cochain.val n) (y.cochain.val n) (z.cochain.val n))
        (fun _ _ a => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n =>
          eq_of_heq (run_hcongr (assoc_mid x.obj z.obj) (toSeries a n)))
  · rintro ⟨x, y⟩
    rw [includeRight_nat_assoc, id_comp, includeRight_tensorMap_assoc,
      assoc_includeRight_assoc, includeRight_nat_assoc, includeRight_tensorMap, includeRight_tensorMap_assoc]
    exact tw_ext _ _ (fun _ => rfl)
      (fun z => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n =>
        tensorSum_assoc (x.cochain.val n) (y.cochain.val n) (z.cochain.val n))
      (fun _ _ a => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n =>
        eq_of_heq (run_hcongr (assoc_includeRight x.obj y.obj) (toSeries a n)))

lemma tensorMap_left (X : WithPotential) :
    (unitMap l ⊗ₘ 𝟙 ((Tw l).obj X)) ≫ tensorMap l (𝟙_ WithPotential) X ≫ (Tw l).map (λ_ X).hom =
    (λ_ _).hom := by
  rw [← cancel_epi (λ_ _).inv, Iso.inv_hom_id, left_includeRight_inv,
    includeRight_nat_assoc, id_comp, includeRight_tensorMap_assoc]
  exact tw_ext _ _ (fun _ => rfl)
    (fun x => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n => tensorSum_left (x.cochain.val n))
    (fun _ _ a => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n =>
      eq_of_heq (run_hcongr left_includeRight (toSeries a n)))

lemma tensorMap_right (X : WithPotential) :
    (𝟙 ((Tw l).obj X) ⊗ₘ unitMap l) ≫ tensorMap l X (𝟙_ WithPotential) ≫ (Tw l).map (ρ_ X).hom =
    (ρ_ _).hom := by
  rw [← cancel_epi (ρ_ _).inv, Iso.inv_hom_id, right_includeLeft_inv,
    includeLeft_nat_assoc, id_comp, includeLeft_tensorMap_assoc]
  exact tw_ext _ _ (fun _ => rfl)
    (fun x => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n => tensorSum_right (x.cochain.val n))
    (fun _ _ a => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n =>
      eq_of_heq (run_hcongr right_includeLeft (toSeries a n)))

lemma tensorMap_braid (X Y : WithPotential) :
    tensorMap l X Y ≫ (Tw l).map (β_ X Y).hom =
    (β_ _ _).hom ≫ tensorMap l Y X := by
  apply leg_ext
  · intro y
    rw [includeLeft_tensorMap_assoc, braid_includeLeft_assoc, includeRight_tensorMap]
    exact tw_ext _ _ (fun _ => rfl)
      (fun x => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n => tensorSum_braid (x.cochain.val n) (y.cochain.val n))
      (fun _ _ a => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n =>
        eq_of_heq (run_hcongr (braid_includeLeft y.obj) (toSeries a n)))
  · intro x
    rw [includeRight_tensorMap_assoc, braid_includeRight_assoc, includeLeft_tensorMap]
    exact tw_ext _ _ (fun _ => rfl)
      (fun y => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n => tensorSum_braid (x.cochain.val n) (y.cochain.val n))
      (fun _ _ a => heq_of_eq <| Algebra.LaurentSeriesAtInfinity.ext fun n =>
        eq_of_heq (run_hcongr (braid_includeRight x.obj) (toSeries a n)))

instance : (Tw l).LaxBraided where
  ε := unitMap l
  μ := tensorMap l
  μ_natural_left f Y := (tensorMap_nat l f (𝟙 Y)).symm
  μ_natural_right X g := (tensorMap_nat l (𝟙 X) g).symm
  associativity := tensorMap_assoc l
  left_unitality X := (tensorMap_left l X).symm
  right_unitality X := (tensorMap_right l X).symm
  braided := tensorMap_braid l

def specialize : Tw false ⟶ forget where
  app X := X.P.specialize
  naturality _ _ _ := rfl

/-- Laurent inclusion. -/
def localize : Tw false ⟶ Tw true where
  app X := X.P.toLaurent
  naturality _ _ _ := rfl

lemma tensorMap_specialize (X Y : WithPotential) :
    tensorMap false X Y ≫ WithPotential.specialize.app _ = WithPotential.specialize.app X ⊗ₘ
      WithPotential.specialize.app Y := by
  apply leg_ext
  · intro y; rw [includeLeft_tensorMap_assoc, includeLeft_nat]; rfl
  · intro x; rw [includeRight_tensorMap_assoc, includeRight_nat]; rfl

instance : NatTrans.IsMonoidal WithPotential.specialize where
  unit := rfl
  tensor := tensorMap_specialize

instance : NatTrans.IsMonoidal localize where
  unit := rfl
  tensor X Y := by
    change tensorMap false X Y ≫ localize.app _ = (localize.app X ⊗ₘ localize.app Y) ≫
      tensorMap true X Y
    apply leg_ext
    · intro y; rw [includeLeft_nat_assoc, includeLeft_tensorMap_assoc, includeLeft_tensorMap]; rfl
    · intro x; rw [includeRight_nat_assoc, includeRight_tensorMap_assoc, includeRight_tensorMap]; rfl

lemma Tw_parameterClass (f : X ⟶ Y) (x : ((Tw l).obj X).Obj) (n : ℤ)
    (hn : l = false → n ≤ 0) :
    mapH (((Tw l).map f).map x x) (parameterClass x n hn) =
      parameterClass (((Tw l).map f).obj x) n hn :=
  f.sends.func_parameterClass ..

lemma tensorMap_parameterClass (x : ((Tw l).obj X).Obj) (y : ((Tw l).obj Y).Obj) (n m : ℤ)
    (hn : l = false → n ≤ 0) (hm : l = false → m ≤ 0) :
    mapH ((tensorMap l X Y).map (x, y) (x, y))
        ((seriesTensor (i := x) (s := y) (j := x) (t := y)).H.e (parameterClass x n hn)
            (parameterClass y m hm)) =
      parameterClass ((tensorMap l X Y).obj (x, y)) (n+m) (fun h => add_nonpos (hn h) (hm h)) := by
  erw [parameterClass, parameterClass, Pairing.H_cl, mapH_cl, parameterClass]
  exact Cochain.cl_congr _ (raw_inj
    ((tensorFunctor_raw (parameterCycle x hn) (parameterCycle y hm)).trans (zip_parameterPower ..)))

end WithPotential

end

end OAI.CategoryTheory.BigradedDG.Curved
