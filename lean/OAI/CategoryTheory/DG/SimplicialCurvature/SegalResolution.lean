import OAI.CategoryTheory.BigradedDG.CurvedLifting
import OAI.CategoryTheory.DG.SimplicialCurvature.TwistedSystem

/-!
Twisting preserves quasi-equivalences. A Segal resolution yields compatible underlying and twisted
section systems.
-/

namespace OAI.CategoryTheory.DG.SimplicialCurvature

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG.Curved
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

variable {X Y : WithPotential} {f : X ⟶ Y}

lemma twist_ff (h : DGCat.QuasiFullyFaithful (WithPotential.forget.map f)) (l : Bool) :
    DGCat.QuasiFullyFaithful ((WithPotential.Tw l).map f) := by
  intro x y
  rw [quasi_iff_total]
  exact f.sends.func_ff ((quasi_iff_total _).mp (h x.obj y.obj)) l

lemma iso_of_homologyInverse {A : DG.DGCat} {x y : A.Obj} {a : A.bundled.cohomology x y}
    (ha : Morita.Homogeneous 0 a) (i : Morita.IsInvertible a) : A.bundled.Isomorphic x y := by
  have hi := ((invh_iff a).mp i y).1
  obtain ⟨b, hb⟩ := i
  refine ⟨⟨a, ha, b, ?_, hb⟩⟩
  let l : Morita.CohomologyMap (A.homComplex y x) (A.homComplex y y) :=
    ⟨A.bundled.underlying.mul a, fun _ _ h => by simpa only [zero_add] using ha.mul h⟩
  apply l.reflects_degree hi
  exact hb.1.symm ▸ A.bundled.underlying.one_degree y

lemma twist_dk (h : DGCat.DKEquivalence (WithPotential.forget.map f)) (l : Bool) :
    DGCat.DKEquivalence ((WithPotential.Tw l).map f) := by
  refine ⟨twist_ff h.1 l, fun (y : TwistedObject Y.P) => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := h.2 y.obj
  obtain ⟨α, mc, a, ag, ai, _⟩ := f.sends.pull (y := y) e.degree ⟨_, e.inverse_laws⟩
    ((quasi_iff_total _).mp (h.1 i i))
  let x : TwistedObject X.P := ⟨i, α, mc⟩
  refine ⟨x, ?_⟩
  have e := iso_of_homologyInverse (A := Y.P.twisted false) (x := f.sends.give x) (y := y) ag ai
  cases l
  · exact e
  · obtain ⟨ii⟩ := e
    exact ⟨DGCat.HCategory.toIso ((DGCat.HCategory.map true Y.P.toLaurent).mapIso
      (DGCat.HCategory.ofIso (A := Y.P.twisted false) (a := ⟨f.sends.give x⟩) (b := ⟨y⟩) ii))⟩

end

end OAI.CategoryTheory.DG.SimplicialCurvature

namespace OAI.CategoryTheory.DG.SimplicialCurvature

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG.Curved
open BarGluing CoherentSections
set_option genInjectivity false

universe w v u
variable {J : Type u} [Category.{v} J] [HasProjections J]

open SimplicialDGCat _root_.OAI.CategoryTheory.DG.DGCat
open Functor.LaxMonoidal (μ)

attribute [local instance] DGCat.relativeDK

abbrev realizedBase := realizePotential ⋙ WithPotential.forget

abbrev realizedTwist := realizePotential ⋙ twist

def vertexInclusion : vertexBase ⟶ realizedBase :=
  Functor.whiskerRight vertexMap WithPotential.forget

instance : vertexInclusion.IsMonoidal := by unfold vertexInclusion; infer_instance

lemma realizedBase_μ (P Q : SimplicialCurvedCat) :
    μ realizedBase P Q = WithPotential.forget.map (μ realizePotential P Q) :=
  (Functor.LaxMonoidal.comp_μ ..).trans (id_comp _)

lemma realizedBase_μ_weakEq (P Q : SimplicialCurvedCat) : WeakEq (μ realizedBase P Q) := by
  rw [realizedBase_μ]; exact realizePotential_dk_μ P Q

def reduceTwist : realizedTwist ⟶ realizedBase :=
  Functor.whiskerLeft realizePotential WithPotential.specialize

instance : reduceTwist.IsMonoidal := by unfold reduceTwist; infer_instance

namespace Resolution
variable {G : SplitDiagram J DG.DGCat} (X : Resolution G)
  {x a b : J} {p : x ⟶ a} {q : x ⟶ b}

lemma vertexMap_split (d : Cuts p q) :
    X.vertexMap.app x ≫ vertexBase.map (X.diagram.split d) =
      G.split d ≫ (X.vertexMap.app a ⊗ₘ X.vertexMap.app b) :=
  X.vertexMap.split d

lemma vertexInclusion_tensor (P Q : SimplicialCurvedCat) {A B : DG.DGCat}
    (f : A ⟶ vertexBase.obj P) (g : B ⟶ vertexBase.obj Q) :
    (f ⊗ₘ g) ≫ vertexInclusion.app (P ⊗ Q) =
      ((f ≫ vertexInclusion.app P) ⊗ₘ (g ≫ vertexInclusion.app Q)) ≫ μ realizedBase P Q := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, ← NatTrans.IsMonoidal.tensor]
  rfl

universe k m
lemma paste_square {C : Type k} [Category.{m} C]
    {A B C₁ D E F : C} {a : A ⟶ B} {b : A ⟶ C₁}
    {c : B ⟶ D} {d : C₁ ⟶ D} {e : B ⟶ E} {f : D ⟶ F} {g : E ⟶ F} {h : C₁ ⟶ F}
    (α : a ≫ c = b ≫ d) (β : c ≫ f = e ≫ g)
    (γ : d ≫ f = h) :
    (a ≫ e) ≫ g = b ≫ h := by
  rw [Category.assoc, ← β, ← Category.assoc, α, Category.assoc, γ]

lemma entry_vertexInclusion (x : J) :
    X.entry x = X.vertexMap.app x ≫ vertexInclusion.app (X.diagram.obj x) := rfl

lemma entry_split (d : Cuts p q) :
    X.entry x ≫ realizedBase.map (X.diagram.split d) =
      G.split d ≫ (X.entry a ⊗ₘ X.entry b) ≫ μ realizedBase (X.diagram.obj a)
        (X.diagram.obj b) := by
  rewrite [X.entry_vertexInclusion, X.entry_vertexInclusion, X.entry_vertexInclusion]
  have k := paste_square (X.vertexMap_split d) (vertexInclusion.naturality (X.diagram.split d))
    (vertexInclusion_tensor (X.diagram.obj a) (X.diagram.obj b) (X.vertexMap.app a) (X.vertexMap.app b))
  exact k

lemma entry_active {y : J} {f : x ⟶ y} (h : Active f) :
    G.map h ≫ X.entry y = X.entry x ≫ realizedBase.map (X.diagram.map h) := by
  change G.map h ≫ X.vertexMap.app y ≫ vertexInclusion.app (X.diagram.obj y) =
    (X.vertexMap.app x ≫ vertexInclusion.app (X.diagram.obj x)) ≫ _
  erw [Category.assoc, ← vertexInclusion.naturality, ← Category.assoc, X.vertexMap.natural]
  exact Category.assoc ..

namespace SegalResolution
variable {X} (k : X.SegalResolution)

include k
lemma entry_weakEq : WeakEq (X.entry x) := k.dk x

lemma split_weakEq (d : Cuts p q) : WeakEq (realizedBase.map (X.diagram.split d)) := by
  apply (WeakEq.right (k.entry_weakEq (x := x))).mp
  erw [entry_split]
  exact (k.segal d).comp ((k.entry_weakEq.tensor k.entry_weakEq).comp (realizedBase_μ_weakEq _ _))

lemma active_weakEq {y : J} {f : x ⟶ y} (h : Active f) (w : WeakEq (G.map h)) :
    WeakEq (realizedBase.map (X.diagram.map h)) := by
  apply (WeakEq.right (k.entry_weakEq (x := x))).mp
  erw [← entry_active]
  exact w.comp k.entry_weakEq

lemma tensorSegal_realizedBase : TensorSegal X.diagram realizedBase where
  split := k.split_weakEq
  split_right d A := by
    apply (weakEq_dk _).mp
    apply (WeakEq.right (realizedBase_μ_weakEq _ _)).mp
    rw [← Functor.LaxMonoidal.μ_natural_left]
    exact ((k.split_weakEq d).whiskerRight _).comp (realizedBase_μ_weakEq _ _)

lemma tensorSegal_realizedTwist : TensorSegal X.diagram realizedTwist where
  split d := twist_dk (k.tensorSegal_realizedBase.split d) _
  split_right d A := twist_dk (k.tensorSegal_realizedBase.split_right d A) _

end SegalResolution

end Resolution

namespace TwistedSystem

variable {x a b : J} {p : x ⟶ a} {q : x ⟶ b}

private lemma reduce_map {A B : WithPotential} (u : A ⟶ B)
    (m : BundledGrassmannHom (WithPotential.forget.obj A))
    (n : BundledGrassmannHom (twist.obj A)) (h : m = n.map (WithPotential.specialize.app A)) :
    m.map (WithPotential.forget.map u) = (n.map (twist.map u)).map
      (WithPotential.specialize.app B) := by
  rw [h, ← BundledGrassmannHom.map_comp, ← BundledGrassmannHom.map_comp,
      WithPotential.specialize.naturality]

def splitOfIso {L : SectionSystem.{w} J} (X : TwistedSystem L) {P : WithPotential}
    (d : X.curvedFiber x ⟶ P) (hd : WeakEq (WithPotential.forget.map d))
    (j : X.curvedFiber a ⊗ X.curvedFiber b ⟶ P) [IsIso j]
    (plain : SectionSplit X.baseSystem p q (WithPotential.forget.map d)
      (μ WithPotential.forget _ _ ≫ WithPotential.forget.map j))
    (twisted : SectionSplit X.twistSystem p q (twist.map d)
      (μ twist _ _ ≫ twist.map j))
    (square : ∀ e, plain.splitIso (X.reduction.castLiftedObject e) =
      (twisted.splitIso e).map (WithPotential.specialize.app _)) :
    X.Split p q where
  δ := d ≫ inv j
  dk := by
    change WeakEq (WithPotential.forget.map (d ≫ inv j))
    rw [WithPotential.forget.map_comp]
    exact hd.comp (WeakEq.iso _)
  baseSplit := plain.post (WithPotential.forget.map (inv j))
    (WithPotential.forget.map_comp ..).symm
    (by
      rw [Category.assoc, ← WithPotential.forget.map_comp, IsIso.hom_inv_id,
        WithPotential.forget.map_id, comp_id]
      rfl)
  twistSplit := twisted.post (twist.map (inv j))
    (twist.map_comp ..).symm
    (by
      rw [Category.assoc, ← twist.map_comp, IsIso.hom_inv_id,
        twist.map_id, comp_id]
      rfl)
  reduction e := reduce_map (inv j) _ _ (square e)

end TwistedSystem

namespace Resolution.SegalResolution

variable {G : SplitDiagram J DG.DGCat} {X : Resolution G} (k : X.SegalResolution)

abbrev ReductionMap :=
  SystemMapOn false (𝟭 J) k.tensorSegal_realizedTwist.sectionSystem
    k.tensorSegal_realizedBase.sectionSystem
    (fun x => WithPotential.specialize.app (realizePotential.obj (X.diagram.obj x)))

abbrev LiftSystemMap :=
  SystemMapOn false (𝟭 J) (sections k.segal) k.tensorSegal_realizedBase.sectionSystem X.entry

abbrev SplitReduction (redOn : k.ReductionMap) : Prop :=
  ∀ {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    (e : k.tensorSegal_realizedTwist.sectionSystem.LiftedObject x),
    (initialSectionSplit k.tensorSegal_realizedBase d).splitIso (redOn.castEntry e) =
      ((initialSectionSplit k.tensorSegal_realizedTwist d).splitIso e).map
        (WithPotential.specialize.app (realizePotential.obj (X.diagram.obj a ⊗ X.diagram.obj b)))

structure SystemLift where
  reductionOn : k.ReductionMap
  liftOn : k.LiftSystemMap
  sectionSplit : k.SplitReduction reductionOn

namespace SystemLift
variable {k} (M : k.SystemLift)

def twistedSystem : TwistedSystem (sections k.segal) where
  curvedFiber x := realizePotential.obj (X.diagram.obj x)
  activeMap h := realizePotential.map (X.diagram.map h)
  baseOn := SectionSystemOn.pack k.tensorSegal_realizedBase.sectionSystem
  twistOn := SectionSystemOn.pack k.tensorSegal_realizedTwist.sectionSystem
  reductionOn := M.reductionOn
  lift := M.liftOn.systemMap

lemma compatible : M.twistedSystem.Compatible where
  dk := k.dk
  blank z e := section_nil (Ω := realizePotential) e z
  monomial_of_unary s h p n hn hp hq :=
    sectionHom_monomial (Ω := realizePotential) k.tensorSegal_realizedTwist (Arrow.hom s) h p n hn hp hq

def split {x a b : J} {p : x ⟶ a} {q : x ⟶ b}
    (d : Cuts p q) (pa : IsoTransitions (X.diagram.obj a)) (pb : IsoTransitions (X.diagram.obj b)) :
    M.twistedSystem.Split p q :=
  letI := IsoTransitions.μ_isIso pa pb
  TwistedSystem.splitOfIso M.twistedSystem
    (realizePotential.map (X.diagram.split d)) (k.split_weakEq d)
    (μ realizePotential (X.diagram.obj a) (X.diagram.obj b))
    (initialSectionSplit k.tensorSegal_realizedBase d)
      (initialSectionSplit k.tensorSegal_realizedTwist d)
    (M.sectionSplit d)

end SystemLift
end Resolution.SegalResolution

end

end OAI.CategoryTheory.DG.SimplicialCurvature
