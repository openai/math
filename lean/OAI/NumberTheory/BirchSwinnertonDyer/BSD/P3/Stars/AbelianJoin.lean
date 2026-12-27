module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.StationSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceTower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.ReadThread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mix.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rail.Core.RailExact

/-!
# Source approximation for large joins (abelian version)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts

variable [LinearOrder ι] [Abelian C] {ℓ : ℝ} {bw : ι → ℝ}
variable {A B : Sample p} {X : Subtype p ⥤ C}

namespace Join

lemma hasView (j : Join A B) (hp : Domain b p) (hx : Subdivision X) :
    Nonempty (j.View X) :=
  ⟨⟨fun _ => (Reading.nonempty hp.habitat hx _).some⟩⟩

namespace View

variable {j : Join A B} (R : j.View X)
  (large : j.Large ℓ bw) (hx : Tests13 X ℓ bw)

include large hx

lemma row_exact (a) (i : ℤ) (hi : i < (A.block \ a.val).card) :
    ((cubeFr _).cochain (Mix.rowDiag R.diagram a)).ExactAt i := by
  refine (Rail.Core.of_app (R.core a)).cell_exact ?_ _ _
    (fun k => hx.insert _ ((large a).piece k) _ hi)
    (fun k => hx.insert _ ((large a).overlap k) _ (by omega))
  intro k
  have : ∀ s, Epi ((((j.tape a).eval X).right k).app s) := fun s =>
    hx.epic (homOfLE ((j.tape a).right k s.val s.property)) rfl rfl
  exact NatTrans.epi_of_epi_app _


lemma edges (d k : ℤ) (size : k - d + 1 ≤ A.block.card) :
    Mono (homologyMap (R.source d) k) ∧ Epi (homologyMap (R.source d) (k-1)) := by
  obtain ⟨m,e⟩ := Mix.mono_epi_source d R.diagram k fun a =>
    R.row_exact large hx a _ (by
      have := Finset.le_card_sdiff a.val A.block
      omega)
  let u := ((Mix.sourceMap _ _).offset d).res R.diagram
  let v := ((simplex A.block).offset d).cochainFunctor.mapIso R.sourceIso
  have iso (i) : IsIso (homologyMap v.hom i) := by
    change IsIso ((homologyFunctor C _ i).map _)
    infer_instance
  have : Mono (homologyMap u k) := m
  have : Epi (homologyMap u (k-1)) := e
  change Mono (homologyMap (u ≫ v.hom) k) ∧ Epi (homologyMap (u ≫ v.hom) (k-1))
  rw [homologyMap_comp, homologyMap_comp]
  exact ⟨inferInstance,inferInstance⟩

lemma source_iso (d k : ℤ) (size : k - d + 2 ≤ A.block.card) :
    IsIso (homologyMap (R.source d) k) := by
  have := (R.edges large hx d k (by omega)).1
  have e := (R.edges large hx d (k+1) (by omega)).2
  rw [add_sub_cancel_right] at e
  exact isIso_of_mono_of_epi _

end View
end Join

lemma Tests13.largeIso (hx : Tests13 X ℓ bw) (hp : Domain b p)
    (d k : ℤ) (size : k - d + 2 ≤ A.block.card) :
    LargeIso A ℓ bw d (homologyFunctor C _ k) X :=
  fun _ j l => let ⟨R⟩ := j.hasView hp hx.toSubdivision; ⟨R,R.source_iso l hx d k size⟩

namespace Tests

def sweep (p : Aster ι G → Prop) (J : Finset ι) :
    Sweep p (Tests p J) (faceIncl J) where
  stars := starDiagram
  face M := M.val.face

omit [LinearOrder ι] in
lemma sweep_full {J : Finset ι} (axes : (↑J : Set ι) ⊆ b.axes) :
    (sweep b.Valid J).Full := by
  intro a T e
  obtain ⟨r,bnd⟩ := T.property.eventually_bounded.exists
  obtain ⟨M,h⟩ := Tests.exists_dominant axes r r
  exact ⟨M,h a T.val e.ge bnd⟩

end Tests

namespace FaceLimit

private abbrev tower (J) (d i) (X : Subtype p ⥤ C) :=
  ((Tests.sweep p J).diag X ⋙ ((simplex J).offset d).cochainFunctor) ⋙
    homologyFunctor C _ i


variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
  {X : Subtype b.Valid ⥤ C} (F : FaceLimit X) (d i : ℤ)
  {J : Finset ι}

lemma ext_eval (axes : (↑J : Set ι) ⊆ b.axes) {T : C}
    {f g : T ⟶ ((faceCochain d J).obj F.diagram).homology i}
    (h : ∀ M : Tests b.Valid J, f ≫ homologyMap (F.eval d M.sample) i =
      g ≫ homologyMap (F.eval d M.sample) i) : f = g := by
  have := Tests.isCofiltered axes
  exact ((Tests.sweep _ J).limitH F ((simplex J).offset d) (Tests.sweep_full axes) i).some.hom_ext h

lemma lift_eval (axes : (↑J : Set ι) ⊆ b.axes) {T : C}
    (f : ∀ M : Tests b.Valid J, T ⟶ ((M.sample.cochain d).obj X).homology i)
    (h : ∀ {M N} (g : M ⟶ N),
      f M ≫ homologyMap ((Sample.tower d X).map ((Sample.ofTests _ J).map g)) i = f N) :
    ∃ r : T ⟶ ((faceCochain d J).obj F.diagram).homology i,
      ∀ M : Tests b.Valid J, r ≫ homologyMap (F.eval d M.sample) i = f M := by
  have := Tests.isCofiltered axes
  let u : Cone (tower J d i X) :=
    { pt := T
      π :=
        { app := f
          naturality := by
            intro M N g
            erw [Functor.const_obj_map, Category.id_comp]
            have e := (h g).symm
            erw [Sample.tower_map_ofTests] at e
            exact e } }
  let L := ((Tests.sweep _ J).limitH F ((simplex J).offset d) (Tests.sweep_full axes) i).some
  exact ⟨L.lift u,L.fac u⟩

variable {A : Sample b.Valid}

omit [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C] in
/-- Joint lift of two evaluations through a join. -/
lemma fork (M : Tests b.Valid A.block) (j : Join A M.sample) (R : j.View X) :
    ∃ u, u ≫ homologyMap (R.source d) i = homologyMap (F.eval d A) i ∧
      u ≫ homologyMap (R.target d) i = homologyMap (F.eval d M.sample) i := by
  obtain ⟨N,h⟩ := j.exists_fold A.axes le_rfl le_rfl
  refine ⟨homologyMap (F.evalFrom d N.sample (show N.sample.block ⊆ A.block from le_rfl) ≫
    R.fromFold d h) i, ?_, ?_⟩
  · erw [← homologyMap_comp, Category.assoc, R.fromFold_source, evalFrom_map, evalFrom_refl]
  · erw [← homologyMap_comp, Category.assoc, R.fromFold_target, evalFrom_map, evalFrom_refl]

lemma mono_eval_long (σ : Station A ℓ bw) (hx : Tests13 X ℓ bw)
    (size : i - d + 1 ≤ A.block.card) :
    Mono (homologyMap (F.eval d A) i) := by
  constructor
  intro T f g h
  refine F.ext_eval d i A.axes (fun M => ?_)
  let j := σ.choice M.sample
  obtain ⟨R⟩ := j.hasView (.long b) hx.toSubdivision
  have := (R.edges (σ.large (σ.likes_choice M.sample)) hx d i size).1
  obtain ⟨u,s,t⟩ := F.fork d i M j R
  have e : f ≫ u = g ≫ u := by
    rw [← cancel_mono (homologyMap (R.source d) i), Category.assoc, s,
      Category.assoc, s, h]
  erw [← t, ← Category.assoc, e, Category.assoc]

variable (σ : Station A ℓ bw)
  (x : LargeIso A ℓ bw d (homologyFunctor C _ i) X)

include x in
lemma returnExists :
    ∃ r : ((A.cochain d).obj X).homology i ⟶
      ((faceCochain d A.block).obj F.diagram).homology i,
      ∀ M : Tests b.Valid A.block,
        r ≫ homologyMap (F.eval d M.sample) i = σ.transfer x M.sample :=
  F.lift_eval d i A.axes _ fun g => σ.naturality x ((Sample.ofTests _ _).map g)

/-- Stationary return from a sample to formal cohomology. -/
def back : ((A.cochain d).obj X).homology i ⟶
    ((faceCochain d A.block).obj F.diagram).homology i :=
  (F.returnExists d i σ x).choose

lemma back_eval (M : Tests b.Valid A.block) :
    F.back d i σ x ≫ homologyMap (F.eval d M.sample) i = σ.transfer x M.sample :=
  (F.returnExists d i σ x).choose_spec M

lemma back_section :
    homologyMap (F.eval d A) i ≫ F.back d i σ x = 𝟙 _ := by
  refine F.ext_eval d i A.axes (fun M => ?_)
  obtain ⟨u,s,t⟩ := F.fork d i M (σ.choice M.sample) (σ.view x M.sample)
  have k : homologyMap ((σ.view x M.sample).source d) i ≫ σ.transfer x M.sample =
      homologyMap ((σ.view x M.sample).target d) i :=
    (σ.view x M.sample).source_transfer d _ (σ.iso x M.sample)
  erw [Category.id_comp, Category.assoc, back_eval, ← s, Category.assoc, k, t]

lemma back_natural {Y : Subtype b.Valid ⥤ C} (H : FaceLimit Y)
    (y : LargeIso A ℓ bw d (homologyFunctor C _ i) Y) (η : X ⟶ Y) :
    homologyMap ((A.cochain d).map η) i ≫ H.back d i σ y =
      F.back d i σ x ≫ homologyMap ((faceCochain d A.block).map (F.map H η)) i := by
  refine H.ext_eval d i A.axes (fun M => ?_)
  erw [Category.assoc, back_eval, Category.assoc, ← homologyMap_comp,
    F.eval_naturality d H η M.sample, homologyMap_comp, ← Category.assoc (F.back ..), back_eval]
  exact (σ.split_map x y η M.sample).symm

end FaceLimit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
