import OAI.CategoryTheory.DG.DGCat.Opposite
import OAI.CategoryTheory.DG.HasObjectLabels
import OAI.CategoryTheory.DG.MonoidalInvolution

/-!
Reflection combines the involution on the indexing category with passage to the opposite DG
category.
-/

namespace OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG.DGCat
open Functor.OplaxMonoidal

attribute [local instance] relativeDK

namespace DG.DGCat

/-- dg opposite involution. -/
def opInvolution : MonoidalInvolution DGCat :=
  MonoidalInvolution.ofIso opp oppSquare (fun _ => rfl)

end DG.DGCat

universe u v w z
variable {J : Type u} [Category.{v} J] [DG.HasProjections J] [DG.HasObjectLabels J]
variable {i : DG.CutInvolution J}
variable {F G : DG.SplitDiagram J DG.DGCat}

namespace DG.HasObjectLabels

lemma mark_post {x : J} (n : Labels (T := J) x) :
    mark ((SplitDiagram.post J opp).obj F) n = mark F n := by
  let := (unique_obj F (empty_baseObj (T := J))).some
  exact congrArg (F.map (active_ofLabel n)).obj (Subsingleton.elim ..)

lemma mark_flip {x : J} (r : Relabelling i.swap) (n : Labels x) :
    mark ((opInvolution.flip i).obj F) n = mark F (r.go n) :=
  (mark_post (F := i.preservesCuts.pullObj F) n).trans (mark_pull i.preservesCuts r F n)

variable (r : Relabelling i.swap) (e : F ⟶ (opInvolution.flip i).obj G)

def flipApp (x : J) :
    (labelledDiagram F).obj x ⟶ opp.obj ((labelledDiagram G).obj (i.swap.obj x)) :=
  liftToInduced (A := opp.obj (G.obj _)) (mark G)
    ((labelInclusion F).app x ≫ e.app x) r.go
    (fun n => (mark_natural e n).trans (mark_flip r n))

@[reassoc] lemma flipApp_inclusion (x : J) :
    flipApp r e x ≫ opp.map ((labelInclusion G).app _) =
      (labelInclusion F).app x ≫ e.app x :=
  liftToInduced_point (A := opp.obj (G.obj _)) ..

lemma inclusion_flip_ext {x : J} {A : DG.DGCat}
    {f g : A ⟶ ((opInvolution.flip i).obj (labelledDiagram G)).obj x}
    (obj : ∀ a, f.obj a = g.obj a)
    (ptr : f ≫ ((opInvolution.flip i).map (labelInclusion G)).app x =
      g ≫ ((opInvolution.flip i).map (labelInclusion G)).app x) :
    f = g :=
  inducedInclusion_ext (A := opp.obj (G.obj _)) (mark G) obj ptr

lemma inclusion_flip_ext₂ {x y : J} {A : DG.DGCat}
    {f g : A ⟶ ((opInvolution.flip i).obj (labelledDiagram G)).obj x ⊗
        ((opInvolution.flip i).obj (labelledDiagram G)).obj y}
    (obj : ∀ a, f.obj a = g.obj a)
    (ptr : f ≫ (((opInvolution.flip i).map (labelInclusion G)).app x ⊗ₘ
          ((opInvolution.flip i).map (labelInclusion G)).app y) =
      g ≫ (((opInvolution.flip i).map (labelInclusion G)).app x ⊗ₘ ((opInvolution.flip i).map (labelInclusion G)).app y)) :
    f = g := by
  erw [inducedInclusion_tensor (A := opp.obj (G.obj (i.swap.obj x)))
    (B := opp.obj (G.obj (i.swap.obj y))) (mark G) (mark G)] at ptr
  exact inducedInclusion_ext _ obj ptr

abbrev nativeFlipApp (x : J) :
    (labelledDiagram F).obj x ⟶ ((opInvolution.flip i).obj (labelledDiagram G)).obj x :=
  flipApp r e x

@[reassoc] lemma flipApp_inclusion' (x : J) :
    nativeFlipApp r e x ≫ ((opInvolution.flip i).map (labelInclusion G)).app x =
      (labelInclusion F).app x ≫ e.app x :=
  flipApp_inclusion ..

def labelledDiagramFlip : labelledDiagram F ⟶ (opInvolution.flip i).obj (labelledDiagram G) where
  app := nativeFlipApp r e
  natural hf := by
    refine inclusion_flip_ext (fun _ => (r.nat ..).symm) ?_
    rw [assoc, assoc, flipApp_inclusion', SplitDiagram.Hom.natural,
      (labelInclusion F).natural_assoc, flipApp_inclusion'_assoc, e.natural]
  unit h := by
    rw [← ((opInvolution.flip i).map (labelInclusion G)).unit, flipApp_inclusion'_assoc,
      e.unit, (labelInclusion F).unit]
  split c := by
    refine inclusion_flip_ext₂
      (fun _ => Prod.ext (r.nat ..) (r.nat ..)) ?_
    rw [assoc, assoc, tensorHom_comp_tensorHom, flipApp_inclusion', flipApp_inclusion',
      ← tensorHom_comp_tensorHom, ← (labelInclusion F).split_assoc,
      ← ((opInvolution.flip i).map (labelInclusion G)).split, flipApp_inclusion'_assoc, e.split]

@[reassoc] lemma labelledDiagramFlip_inclusion :
    labelledDiagramFlip r e ≫ (opInvolution.flip i).map (labelInclusion G) = labelInclusion F ≫ e :=
  SplitDiagram.Hom.ext (funext (flipApp_inclusion' r e))

lemma labelledDiagram_parallel {H : SplitDiagram J DG.DGCat} (f g : labelledDiagram F ⟶ H) (x : J)
    (n : Labels x) : (f.app x).obj n = (g.app x).obj n := by
  simpa only [labelledDiagram_mark] using (mark_natural f n).trans (mark_natural g n).symm

lemma labelledDiagram_turn_ext
    {f g : labelledDiagram F ⟶ (opInvolution.flip i).obj ((opInvolution.flip i).obj
          (labelledDiagram G))}
    (eq : f ≫ (opInvolution.flip i).map ((opInvolution.flip i).map (labelInclusion G)) =
      g ≫ (opInvolution.flip i).map ((opInvolution.flip i).map (labelInclusion G))) :
    f = g := by
  refine SplitDiagram.Hom.ext (funext fun x => inducedInclusion_ext
    (A := opp.obj (opp.obj (G.obj _))) (mark G)
    (labelledDiagram_parallel f g x) ?_)
  exact congrArg (fun a => SplitDiagram.Hom.app a x) eq

end DG.HasObjectLabels

namespace DG.InvolutionData.Equivariant
open HasObjectLabels

variable (u : (opInvolution.diagramInvolution i).Equivariant F)

def labelledDiagram (r : Relabelling i.swap) :
    (opInvolution.diagramInvolution i).Equivariant (HasObjectLabels.labelledDiagram F) where
  hom := labelledDiagramFlip r u.hom
  law := by
    refine labelledDiagram_turn_ext ?_
    erw [assoc, ← (opInvolution.flip i).map_comp, labelledDiagramFlip_inclusion,
      (opInvolution.flip i).map_comp, labelledDiagramFlip_inclusion_assoc, u.law,
      (opInvolution.diagramInvolution i).natural]
    rfl

lemma equivariant_labelInclusion (r : Relabelling i.swap) :
    (u.labelledDiagram r).Intertwines u (labelInclusion F) :=
  (labelledDiagramFlip_inclusion r u.hom).symm

@[reassoc] lemma component_labelInclusion (r : Relabelling i.swap) (x : J) :
    (u.labelledDiagram r).component x ≫ opp.map ((labelInclusion F).app _) =
      (labelInclusion F).app x ≫ u.component x :=
  flipApp_inclusion ..

variable {K : Type w} [Category.{z} K] [HasProjections K] [HasObjectLabels K]
variable {A : J ⥤ K} {k : CutInvolution K} {H : SplitDiagram K DG.DGCat}

lemma equivariant_send (v : (opInvolution.diagramInvolution k).Equivariant H) (p : PreservesCuts A)
    (e : A ⋙ k.swap = i.swap ⋙ A)
    (f : F ⟶ p.pullObj H)
    (h : u.Intertwines ((opInvolution.pullBetween i k p e).fixed v) f)
    (r : Relabelling i.swap) (s : Relabelling k.swap) (t : Relabelling A) :
    (u.labelledDiagram r).Intertwines
      ((opInvolution.pullBetween i k p e).fixed (v.labelledDiagram s))
      (t.send p f) := by
  let w := opInvolution.pullBetween i k p e
  let a :
      HasObjectLabels.labelledDiagram F ⟶ (opInvolution.diagramInvolution i).R.obj
        (p.pullObj (HasObjectLabels.labelledDiagram H)) :=
    t.send p f ≫ (w.fixed (v.labelledDiagram s)).hom
  let b := (u.labelledDiagram r).hom ≫ (opInvolution.diagramInvolution i).R.map (t.send p f)
  change a = b
  have hp := w.equivariant (v.equivariant_labelInclusion s)
  have eq :
      a ≫ (opInvolution.diagramInvolution i).R.map ((p.pull DG.DGCat).map (labelInclusion H)) =
      b ≫ (opInvolution.diagramInvolution i).R.map ((p.pull DG.DGCat).map (labelInclusion H)) := by
    have hk :
        (u.labelledDiagram r).Intertwines (w.fixed v) (t.send p f ≫ (p.pull DG.DGCat).map
            (labelInclusion H)) := by
      erw [t.send_inclusion]
      exact (u.equivariant_labelInclusion r).comp h
    unfold a b
    erw [assoc, ← hp.eq, ← assoc, hk.eq, assoc,
      Functor.map_comp]
  refine SplitDiagram.Hom.ext (funext fun x => inducedInclusion_ext
    (A := opp.obj (H.obj _)) (mark H) (labelledDiagram_parallel a b x) ?_)
  exact congrArg (fun c => SplitDiagram.Hom.app c x) eq

end DG.InvolutionData.Equivariant

section Kit
open BigradedDG OAI.Algebra.BigradedComplex
variable {I : Type} {A : Morita.IndexedCategory I} {i j k : I}

lemma BigradedDG.Morita.IndexedCategory.op_mul_zero {x : A.cohomHom k j} {y : A.cohomHom j i}
    (hx : Morita.Homogeneous 0 x) (hy : Morita.Homogeneous 0 y) :
    A.op.mul (i := i) (j := j) (k := k) x y = A.mul y x := by

  obtain ⟨_, xg, _, rfl⟩ := hx.representative
  obtain ⟨_, yg, _, rfl⟩ := hy.representative
  have e := (A.compPair ..).braided_apply yg xg
  simp [koszulSign] at e
  exact Cochain.cl_congr _ e

def BigradedDG.Morita.CohomologyIso.toOpp (t : Morita.CohomologyIso A i j) :
    Morita.CohomologyIso A.op j i where
  val := t.val
  degree := t.degree
  inv := t.inv
  inv_degree := t.inv_degree
  inverse_laws :=
    ⟨(Morita.IndexedCategory.op_mul_zero t.degree t.inv_degree).trans t.inverse_laws.2,
     (Morita.IndexedCategory.op_mul_zero t.inv_degree t.degree).trans t.inverse_laws.1⟩

end Kit

variable {A B : DG.DGCat}

lemma DG.DGCat.isomorphicH₀_op_bundled {S : BigradedDG.Morita.BundledCategory} {x y : S}
    (h : S.Isomorphic x y) : S.op.Isomorphic x y :=
  let ⟨a⟩ := h
  let b := a.toOpp
  ⟨⟨b.inv, b.inv_degree, b.val, b.degree, b.inverse_laws.2, b.inverse_laws.1⟩⟩

lemma DG.DGCat.isomorphicH₀_opp {x y : A.Obj} (h : A.bundled.Isomorphic x y) :
    (opp.obj A).bundled.Isomorphic x y :=
  isomorphicH₀_op_bundled h

lemma DG.DGCat.qff_opp_iff (f : A ⟶ B) :
    QuasiFullyFaithful (opp.map f) ↔ QuasiFullyFaithful f :=
  ⟨fun w x y => w y x, fun w x y => w y x⟩

lemma DG.DGCat.EssSurjH₀.opp {f : A ⟶ B} (h : EssSurjH₀ f) :
    EssSurjH₀ (opp.map f) := by
  intro x
  obtain ⟨y, k⟩ := h x
  exact ⟨y, isomorphicH₀_opp k⟩

lemma DG.DGCat.DKEquivalence.opp {f : A ⟶ B} (h : DKEquivalence f) :
    DKEquivalence (opp.map f) :=
  ⟨(qff_opp_iff _).mpr h.1, h.2.opp⟩

lemma DG.DGCat.dk_opp_iff (f : A ⟶ B) :
    DKEquivalence (opp.map f) ↔ DKEquivalence f := by
  refine ⟨fun w => ?_, DKEquivalence.opp⟩
  rw [← weakEq_dk, ← DG.WeakEq.left (DG.WeakEq.iso (opInvolution.step B)), opInvolution.natural]
  exact DG.WeakEq.comp (DG.WeakEq.iso _) w.opp

lemma DG.DGCat.homotopicalOppDK : DG.Homotopical opp :=
  fun _ _ _ w => DKEquivalence.opp w

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open _root_.OAI.CategoryTheory.DG.DGCat

universe u v u' v'

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]

attribute [local instance] DGCat.relativeDK

namespace PreservesCuts

variable {F G : J ⥤ K}

def oppositePull (p : PreservesCuts F) : SplitDiagram K DG.DGCat ⥤ SplitDiagram J DGCat :=
  p.pull DG.DGCat ⋙ SplitDiagram.post J opp

theorem homotopical_oppositePull (p : PreservesCuts F) : Homotopical p.oppositePull :=
  fun _ _ _ w _ => DKEquivalence.opp (w _)

lemma pullObj_eq_of (p : PreservesCuts F) (q : PreservesCuts G) (e : F = G)
    (X : SplitDiagram K DG.DGCat) :
    p.pullObj X = q.pullObj X := by cases e; rfl

end PreservesCuts

namespace SplitDiagram

variable {X Y : SplitDiagram J DG.DGCat}

def castHom (e : X = Y) : X ⟶ Y where
  app x := eqToHom (congrArg (fun Z => SplitDiagram.obj Z x) e)
  natural := by cases e; exact Hom.natural (𝟙 X)
  unit := by cases e; exact Hom.unit (𝟙 X)
  split := by cases e; exact Hom.split (𝟙 X)

lemma castHom_eq (e : X = Y) : castHom e = eqToHom e := by cases e; rfl

instance (e : X = Y) : IsIso (castHom e) := by rw [castHom_eq]; infer_instance

end SplitDiagram

namespace PreservesCuts

variable {r : J ⥤ J} {s : K ⥤ K} {F : J ⥤ K}

/-- Reflection of restriction agrees strictly with restriction of reflection. -/
lemma oppositePull_comm (p : PreservesCuts r) (q : PreservesCuts s) (u : PreservesCuts F)
    (e : r ⋙ F = F ⋙ s) (X : SplitDiagram K DG.DGCat) :
    p.oppositePull.obj (u.pullObj X) = u.pullObj (q.oppositePull.obj X) :=
  pullObj_eq_of (p.comp u) (u.comp q) e ((SplitDiagram.post K opp).obj X)

end PreservesCuts

end

end OAI.CategoryTheory.DG
