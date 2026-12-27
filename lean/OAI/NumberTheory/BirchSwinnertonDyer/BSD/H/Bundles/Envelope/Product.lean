module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.Interval.IntervalCategory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Scheme.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Binary

/-!
# Tensor product of intervals

We verify that the span tensor product represents the lattice box,
hence inherits the cylinder degrees and Frame localization.
Then construct strong structural isomorphisms.
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.H.Bundles

namespace Envelope

open Functor.LaxMonoidal

open SharedCat

variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive]
    {s : Scheme D F}
    [MonoidalCategory G] [SymmetricCategory G] [TensorExact G]
    [F.Braided]


namespace Band

@[instance_reducible]
def mul (A B : Band s) : Band s where
  r := A.r ⊗ B.r
  a := D.mul A.a B.a
  g := A.g ⊗ B.g
  m := A.m ⊗ B.m
  i := (A.i ⊗ₘ B.i) ≫ μ F A.r B.r
  q := A.q ⊗ₘ B.q

variable (A B : Band s)

omit [Preadditive R] [HasBinaryBiproducts R] [MonoidalPreadditive R] [Length G] [F.Additive] in
lemma rectangle {X Y : R} (a : Subobject (F.obj X)) (b : Subobject (F.obj Y)) :
    leftCut F Y a ⊓ rightCut F X b = (a.tensor b).push (μ F X Y) := by
  rw [Subobject.tensor_eq_inf, Subobject.push_inf,
    Subobject.tensor_top, Subobject.top_tensor]
  unfold leftCut rightCut
  rw [Subobject.image_comp, Subobject.image_comp]
  rfl

lemma mul_top : (A.mul B).lift ⊤ = leftCut F _ (A.lift ⊤) ⊓ rightCut F _ (B.lift ⊤) := by
  dsimp only [mul]
  rw [rectangle,lift_top,lift_top,lift_top,Subobject.tensor_image]
  exact Subobject.image_comp ..

lemma mul_bot :
    (A.mul B).lift ⊥ =
    leftCut F _ (A.lift ⊥) ⊓ rightCut F _ (B.lift ⊤) ⊔
    leftCut F _ (A.lift ⊤) ⊓ rightCut F _ (B.lift ⊥) := by
  simp only [rectangle,lift,mul,Subobject.pull_bot,Subobject.pull_top]
  rw [Subobject.kernel_tensor, Subobject.push_comp, Subobject.push_sup,
    Subobject.push_tensor, Subobject.push_tensor, Subobject.push_sup]

lemma mul_tensor (u : Subobject A.g) (v : Subobject B.g) :
    (A.mul B).lift (u.tensor v) =
    (A.mul B).lift ⊥ ⊔ leftCut F _ (A.lift u) ⊓ rightCut F _ (B.lift v) := by
  simp only [rectangle,lift,mul,Subobject.pull_bot]
  rw [Subobject.pull_tensor,Subobject.push_sup,Subobject.push_comp,Subobject.push_comp,
    Subobject.push_tensor]

def orderIso : Subobject A.g ≃o Set.Icc (A.lift ⊥) (A.lift ⊤) :=
  OrderIso.ofSurjective
    { toFun x := ⟨A.lift x, A.lift_mono bot_le,A.lift_mono le_top⟩
      inj' := fun _ _ h => A.lift_injective (congrArg Subtype.val h)
      map_rel_iff' := A.lift_le_lift _ _ }
    (fun y => by
      obtain ⟨x,e⟩ := (A.range_lift y).mpr y.property
      exact ⟨x,Subtype.ext e⟩)

end Band

namespace Interval

variable (A B : Interval s)

omit [MonoidalCategory G] [SymmetricCategory G] [TensorExact G] [F.Braided] in
lemma dg_iso [Fact (A.lift ⊥ ≤ A.lift ⊤)] :
    A.dg.Iso ((s.degree A.a).interval A.bot A.top) A.orderIso where
  deg_eq _ := rfl
  size_eq x := by
    rw [← dist_bot_eq_size, ← dist_bot_eq_size]
    exact A.lift_dist x ⊥

variable [hf : Fact s.Framed]

@[instance_reducible]
def mul : Interval s where
  toBand := A.toBand.mul B.toBand
  bot := by
    have h := hf.out A.a B.a
    rw [Band.mul_bot]
    exact ((h.l_rat A.bot).inf (h.r_rat B.top)).sup
      ((h.l_rat A.top).inf (h.r_rat B.bot))
  top := by
    have h := hf.out A.a B.a
    rw [Band.mul_top]
    exact (h.l_rat A.top).inf (h.r_rat B.top)

lemma frame [Length.Complete G] :
    Frame A.dg B.dg (A.mul B).dg (fun a => a.tensor ⊤) (fun b => Subobject.tensor ⊤ b) := by
  have (X : Interval s) : Fact (X.lift ⊥ ≤ X.lift ⊤) := ⟨X.lift_mono bot_le⟩
  let h := hf.out A.a B.a
  exact h.box_iso A.bot A.top B.bot B.top (A.mul B).bot (A.mul B).top
    (A.mul_bot _) (A.mul_top _)
    A.dg_iso B.dg_iso (A.mul B).dg_iso
    (fun _ => A.mul_tensor ..) (fun _ => A.mul_tensor ..)

lemma d_mul [Length.Complete G] :
    (A.mul B).d = A.d * len B.g + len A.g * B.d := by
  simpa [d] using (A.frame B).val_top

section
omit [Fact s.Framed] [TensorExact G]

@[instance_reducible]
def oneBand (s : Scheme D F) : Band s where
  r := 𝟙_ R
  a := D.one
  g := 𝟙_ G
  m := 𝟙_ G
  i := ε F
  q := 𝟙 _

@[instance_reducible]
def one (s : Scheme D F) : Interval s where
  toBand := oneBand s
  bot := by
    dsimp only [Band.lift, oneBand]
    rw [Subobject.pull_id, Subobject.push_bot]
    exact Degree.rat_bot _
  top := by
    rw [Band.lift_top]
    have w : Epi (oneBand s).i := inferInstanceAs (Epi (ε F))
    rw [Subobject.image_eq_top_iff.mpr w]
    exact Degree.rat_top _

lemma strong_one :
    Strong (one s) (of s D.one) (Functor.Monoidal.εIso F) := by
  have : IsIso (one s).i := inferInstanceAs (IsIso (ε F))
  apply strong_to_of
  exact Category.id_comp _

end

lemma strong_mul_of {X Y} (x : D.Mark X) (y : D.Mark Y) :
    Strong ((of s x).mul (of s y)) (of s (D.mul x y)) (Functor.Monoidal.μIso F X Y) := by
  have : IsIso ((of s x).mul (of s y)).i := by
    dsimp only [mul,Band.mul,of,Band.of]; rw [id_tensorHom_id,Category.id_comp]; infer_instance
  apply strong_to_of
  dsimp only [mul,Band.mul,of,Band.of]
  rfl

lemma strong_braid :
    Strong (A.mul B) (B.mul A) (β_ A.g B.g) := by
  refine ⟨_,β_ A.m B.m,D.braid A.a B.a,?_,?_⟩ <;> dsimp only [mul,Band.mul]
  · rw [Category.assoc, Functor.LaxBraided.braided,
      BraidedCategory.braiding_naturality_assoc]
  · exact BraidedCategory.braiding_naturality _ _

lemma strong_left :
    Strong ((one s).mul A) A (λ_ A.g) := by
  refine ⟨_,λ_ A.m,D.left A.a,?_,?_⟩ <;> dsimp only [mul,Band.mul,one,oneBand]
  · rw [Category.assoc, tensorHom_def', Category.assoc, ← left_unitality, leftUnitor_naturality]
  · rw [id_tensorHom,leftUnitor_naturality]

lemma strong_right :
    Strong (A.mul (one s)) A (ρ_ A.g) := by
  refine ⟨_,ρ_ A.m,D.right A.a,?_,?_⟩ <;> dsimp only [mul,Band.mul,one,oneBand]
  · rw [Category.assoc, tensorHom_def, Category.assoc, ← right_unitality, rightUnitor_naturality]
  · rw [tensorHom_id,rightUnitor_naturality]

variable (C : Interval s)

lemma strong_alpha :
    Strong ((A.mul B).mul C) (A.mul (B.mul C)) (α_ A.g B.g C.g) := by
  refine ⟨_,α_ A.m B.m C.m,D.alpha A.a B.a C.a,?_,?_⟩ <;> dsimp only [mul,Band.mul]
  · have e : ((A.i ⊗ₘ B.i) ≫ μ F _ _) ⊗ₘ C.i =
        ((A.i ⊗ₘ B.i) ⊗ₘ C.i) ≫ μ F _ _ ▷ _ := by
      rw [← tensorHom_id,tensorHom_comp_tensorHom,Category.comp_id]
    have g : A.i ⊗ₘ ((B.i ⊗ₘ C.i) ≫ μ F _ _) =
        (A.i ⊗ₘ B.i ⊗ₘ C.i) ≫ _ ◁ μ F _ _ := by
      rw [← id_tensorHom,tensorHom_comp_tensorHom,Category.comp_id]
    rw [e,g]
    simp only [Category.assoc]
    rw [Functor.LaxMonoidal.associativity, associator_naturality_assoc]
  · exact associator_naturality _ _ _

section Dist

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

variable {P : Type*} [Category* P] [Preadditive P] [HasBinaryBiproducts P]
  [MonoidalCategory P] [MonoidalPreadditive P] (X Y Z : P)

def distrib : (X ⊞ Y) ⊗ Z ≅ (X ⊗ Z) ⊞ (Y ⊗ Z) := (tensorRight Z).mapBiprod _ _

lemma distrib_fst : (distrib X Y Z).hom ≫ biprod.fst = biprod.fst ▷ Z := by
  exact (show ((tensorRight Z).mapBiprod X Y).hom ≫ biprod.fst =
    (tensorRight Z).map biprod.fst by rw [Functor.mapBiprod_hom,biprod.lift_fst])

lemma distrib_snd : (distrib X Y Z).hom ≫ biprod.snd = biprod.snd ▷ Z := by
  exact (show ((tensorRight Z).mapBiprod X Y).hom ≫ biprod.snd =
    (tensorRight Z).map biprod.snd by rw [Functor.mapBiprod_hom,biprod.lift_snd])

end Dist

section Pack

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

omit [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R] [Length G]
  [MonoidalCategory G] [SymmetricCategory G] [TensorExact G] [F.Braided] [Fact s.Framed]

variable {X Y : R} {U V : G} (i : U ⟶ F.obj X) (j : V ⟶ F.obj Y)

lemma pack_fst : pack F i j ≫ F.map biprod.fst = biprod.fst ≫ i := by
  ext <;> simp [pack, ← Functor.map_comp]
lemma pack_snd : pack F i j ≫ F.map biprod.snd = biprod.snd ≫ j := by
  ext <;> simp [pack, ← Functor.map_comp]

lemma pack_ext {f g : U ⟶ F.obj (X ⊞ Y)}
    (h : f ≫ F.map biprod.fst = g ≫ F.map biprod.fst)
    (k : f ≫ F.map biprod.snd = g ≫ F.map biprod.snd) :
    f = g := by
  rw [← cancel_mono (F.mapBiprod X Y).hom,F.mapBiprod_hom]
  ext <;> simp [h,k]

end Pack

section
omit [Abelian G] [Length G] [SymmetricCategory G] [TensorExact G]

@[reassoc] lemma tensor_slide {U V U' V' W W' : G} {i : U ⟶ V} {j : U' ⟶ V'}
    {u : U ⟶ U'} {v : V ⟶ V'} (h : i ≫ v = u ≫ j) (k : W ⟶ W') :
    (i ⊗ₘ k) ≫ v ▷ W' = u ▷ W ≫ (j ⊗ₘ k) := by
  rw [← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,h,Category.id_comp,Category.comp_id]

end

lemma strong_distrib :
    Strong ((A.add B).mul C) ((A.mul C).add (B.mul C)) (distrib A.g B.g C.g) := by
  refine ⟨distrib A.r B.r C.r,distrib A.m B.m C.m,D.distrib A.a B.a C.a,?_,?_⟩ <;>
    dsimp only [mul,Band.mul,add,Band.add]
  · apply pack_ext
    · rw [Category.assoc, ← F.map_comp, distrib_fst, Category.assoc,
        ← μ_natural_left, tensor_slide_assoc (pack_fst _ _),
        Category.assoc, pack_fst]
      rw [← distrib_fst, Category.assoc]
    · rw [Category.assoc, ← F.map_comp, distrib_snd, Category.assoc,
        ← μ_natural_left, tensor_slide_assoc (pack_snd _ _),
        Category.assoc, pack_snd]
      rw [← distrib_snd, Category.assoc]
  · ext
    · rw [Category.assoc,distrib_fst,tensor_slide (biprod.map_fst _ _),
        Category.assoc,biprod.map_fst, ← distrib_fst,Category.assoc]
    · rw [Category.assoc,distrib_snd,tensor_slide (biprod.map_snd _ _),
        Category.assoc,biprod.map_snd, ← distrib_snd,Category.assoc]

/-! ## Tensoring integral maps -/

omit [Length G] [SymmetricCategory G] in
lemma distrib_graph {X Y : G} (f : X ⟶ Y) (Z : G) :
    ((graphSub f).tensor (⊤ : Subobject Z)).push (distrib X Y Z).hom = graphSub (f ▷ Z) := by
  have e : imageSubobject (𝟙 Z) = ⊤ := Subobject.image_eq_top_iff.mpr inferInstance
  rw [graphSub_eq_image, ← e, Subobject.tensor_image,
    tensorHom_id, ← Subobject.image_comp, graphSub_eq_image]
  congr 1
  ext
  · rw [Category.assoc,distrib_fst, ← comp_whiskerRight]
    simp [graphIncl]
  · rw [Category.assoc,distrib_snd, ← comp_whiskerRight]
    simp [graphIncl]

variable [Length.Complete G]

lemma l_rat {x} (hx : A.dg.Rat x) : (A.mul B).dg.Rat (x.tensor ⊤) := (A.frame B).l_rat hx

lemma l_val {x} (hx : A.dg.Rat x) :
    (A.mul B).dg.val (x.tensor ⊤) = A.dg.val x * len B.g + size x * B.d := by
  rw [← size_top]
  exact (A.frame B).val_l hx

variable {A B} {f : A.g ⟶ B.g}

lemma Integral.whiskerRight (hf : Integral A B f) :
    Integral (A.mul C) (B.mul C) (f ▷ C.g) := by
  have d : (A.add B).dg (graphSub f) = ↑A.d := hf.dg_graph.trans A.coe_d.symm
  have r : (A.add B).dg.Rat (graphSub f) := by rw [Degree.Rat,d]; simp
  have v : (A.add B).dg.val (graphSub f) = A.d := WithBot.coe_eq_coe.mp (r.coe.trans d)
  have s' : size (graphSub f) = len A.g := size_mk (graphIncl f)
  rw [Integral, ← distrib_graph, (A.strong_distrib B C).push, ← (l_rat _ C r).coe,
    l_val _ C r,v,s', ← d_mul, coe_d]

lemma Integral.whiskerLeft (hf : Integral A B f) :
    Integral (C.mul A) (C.mul B) (C.g ◁ f) := by
  have e : C.g ◁ f = (β_ C.g A.g).hom ≫ f ▷ C.g ≫ (β_ C.g B.g).inv := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality_right, Category.assoc,
      Iso.hom_inv_id,Category.comp_id]
  rw [e]
  exact (C.strong_braid A).integral.comp
    ((hf.whiskerRight C).comp (C.strong_braid B).integral_inv)

lemma Integral.tensor {C D' : Interval s} {g : C.g ⟶ D'.g}
    (hf : Integral A B f) (hg : Integral C D' g) :
    Integral (A.mul C) (B.mul D') (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact (hf.whiskerRight C).comp (hg.whiskerLeft B)

/-! ## Symmetric monoidal structure -/

@[instance_reducible] def mulRaw : MonoidalCategoryStruct (Interval s) where
  tensorObj A B := A.mul B
  tensorUnit := one s
  associator A B C := (A.strong_alpha B C).iso
  leftUnitor A := A.strong_left.iso
  rightUnitor A := A.strong_right.iso
  whiskerLeft C _ _ f := ⟨C.g ◁ f.1, Integral.whiskerLeft C f.2⟩
  whiskerRight f C := ⟨f.1 ▷ C.g, Integral.whiskerRight C f.2⟩
  tensorHom f g := ⟨f.1 ⊗ₘ g.1,Integral.tensor f.2 g.2⟩

instance : MonoidalCategory (Interval s) where
  toMonoidalCategoryStruct := mulRaw
  tensorHom_def f g := Subtype.ext (tensorHom_def f.1 g.1)
  id_tensorHom_id X Y := Subtype.ext (id_tensorHom_id X.g Y.g)
  tensorHom_comp_tensorHom f g i j :=
    Subtype.ext (tensorHom_comp_tensorHom f.1 g.1 i.1 j.1)
  whiskerLeft_id X Y :=
    Subtype.ext (whiskerLeft_id X.g Y.g)
  id_whiskerRight X Y :=
    Subtype.ext (id_whiskerRight X.g Y.g)
  associator_naturality f g h :=
    Subtype.ext (associator_naturality f.1 g.1 h.1)
  leftUnitor_naturality f :=
    Subtype.ext (leftUnitor_naturality f.1)
  rightUnitor_naturality f :=
    Subtype.ext (rightUnitor_naturality f.1)
  pentagon W X Y Z :=
    Subtype.ext (pentagon W.g X.g Y.g Z.g)
  triangle X Y :=
    Subtype.ext (triangle X.g Y.g)

open BraidedCategory SymmetricCategory in
instance : SymmetricCategory (Interval s) where
  braiding A B := (A.strong_braid B).iso
  braiding_naturality_right X _ _ f :=
    Subtype.ext (braiding_naturality_right X.g f.1)
  braiding_naturality_left f X :=
    Subtype.ext (braiding_naturality_left f.1 X.g)
  hexagon_forward X Y Z :=
    Subtype.ext (hexagon_forward X.g Y.g Z.g)
  hexagon_reverse X Y Z :=
    Subtype.ext (hexagon_reverse X.g Y.g Z.g)
  symmetry X Y :=
    Subtype.ext (symmetry X.g Y.g)

open MonoidalPreadditive in
instance : MonoidalPreadditive (Interval s) where
  whiskerLeft_zero {X Y Z} :=
    Subtype.ext (whiskerLeft_zero (X := X.g) (Y := Y.g) (Z := Z.g))
  zero_whiskerRight {X Y Z} :=
    Subtype.ext (zero_whiskerRight (X := X.g) (Y := Y.g) (Z := Z.g))
  whiskerLeft_add {X _ _} f g :=
    Subtype.ext (whiskerLeft_add (X := X.g) f.1 g.1)
  add_whiskerRight {X _ _} f g :=
    Subtype.ext (add_whiskerRight (X := X.g) f.1 g.1)

def genericCore (s : Scheme D F) [Fact s.Framed] : (generic s).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f X := (Category.comp_id (f.1 ▷ X.g)).trans (Category.id_comp _).symm
  μIso_hom_natural_right X f := (Category.comp_id (X.g ◁ f.1)).trans (Category.id_comp _).symm
  associativity X Y Z := by
    change 𝟙 (X.g ⊗ Y.g) ▷ Z.g ≫ 𝟙 _ ≫ (α_ X.g Y.g Z.g).hom =
      (α_ X.g Y.g Z.g).hom ≫ X.g ◁ 𝟙 (Y.g ⊗ Z.g) ≫ 𝟙 _
    simp
  left_unitality X := by
    change (λ_ X.g).hom = 𝟙 (𝟙_ G) ▷ X.g ≫ 𝟙 _ ≫ (λ_ X.g).hom
    simp
  right_unitality X := by
    change (ρ_ X.g).hom = X.g ◁ 𝟙 (𝟙_ G) ≫ 𝟙 _ ≫ (ρ_ X.g).hom
    simp

instance : (generic s).Braided where
  toMonoidal := (genericCore s).toMonoidal
  braided X Y :=
    (Category.id_comp (β_ X.g Y.g).hom).trans (Category.comp_id _).symm

end Interval
end Envelope
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
