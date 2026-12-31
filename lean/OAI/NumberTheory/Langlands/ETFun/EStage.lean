module

public import OAI.NumberTheory.Langlands.ETFun.EFrame
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Reframed pullback of an eventual tensor functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ETFun

open scoped Ac

open Filter

variable {I : Type*} {l : Filter I} {A B C : Ac} [Tensor A] [Tensor B] [Tensor C]

variable {G : ETFun l B C} (F : TFun A B) {o : A → I → C} (x : ∀ X, G.Frame (F X) (o X))
variable {X Y : A}

/-- Functor pulled back along F, with frames specified. -/
def stage : ETFun l A C where
  obj := o
  map {X Y} f := (x X).lift (x Y) (F.map f)
  map_aid X := ((x X).link ..).equal (x X).ident (F.map_aid _)
  map_seq f g :=
    ((x _).link ..).equal (((x _).link ..).seq ((x _).link ..)) (F.map_seq f g)
  map_add f g :=
    ((x _).link ..).equal (((x _).link ..).add ((x _).link ..)) (F.map_add f g)
  mul X Y := ((x X).mul (x Y)).lift (x _) (F.mul X Y).hom
  unit := G.unitFrame.lift (x _) F.unit.hom
  iso_mul X Y := (Frame.link ..).isIso (F.mul X Y).hom_isIso
  iso_unit := (Frame.link ..).isIso F.unit.hom_isIso
  mul_nat f g :=
    (((Frame.link ..).tensor (Frame.link ..)).seq (Frame.link ..)).equal
      ((Frame.link ..).seq (Frame.link ..)) (F.mul_nat f g)
  assoc X Y Z :=
    (((Frame.link ..).tensor (Frame.ident ..)).seq
      ((Frame.link ..).seq (Frame.link ..))).equal
        (((x X).assoc (x Y) (x Z)).seq (((Frame.ident ..).tensor (Frame.link ..)).seq
          (Frame.link ..))) (F.assoc X Y Z)
  braid X Y :=
    ((Frame.link ..).seq (Frame.link ..)).equal
      (((x X).braid (x Y)).seq (Frame.link ..)) (F.braid X Y)
  lunit X :=
    (((Frame.link ..).tensor (Frame.ident ..)).seq
      ((Frame.link ..).seq (Frame.link ..))).equal (x X).lunit (F.lunit X)
  runit X :=
    (((Frame.ident ..).tensor (Frame.link ..)).seq
      ((Frame.link ..).seq (Frame.link ..))).equal (x X).runit (F.runit X)

lemma stage_map (f : Mor X Y) :
    (x X).Link (x Y) (F.map f) ((stage F x).map f) := Frame.link ..

lemma stage_mul (X Y : A) :
    ((x X).mul (x Y)).Link (x _) (F.mul X Y).hom ((stage F x).mul X Y) := Frame.link ..

lemma stage_unit : G.unitFrame.Link (x _) F.unit.hom (stage F x).unit := Frame.link ..

theorem stage_exact [Abel A] [Abel B] [Abel C] (h : F.Exact) (h' : G.Exact) :
    (stage F x).Exact := by
  intro X Y Z f g hfg
  filter_upwards [h' (h hfg), (x X).iso, (x Y).iso, (x Z).iso, stage_map F x f, stage_map F x g]
    with i hi a b c hf hg
  exact hi.of_iso a.iso.symm b.iso.symm c.iso.symm
    (IsoA.inv_natural (e := a.iso) (e' := b.iso) hf)
    (IsoA.inv_natural (e := b.iso) (e' := c.iso) hg)

end OAI.NumberTheory.Langlands.ETFun
