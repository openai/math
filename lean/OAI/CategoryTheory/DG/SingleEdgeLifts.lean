import OAI.CategoryTheory.DG.CenteredLifts
import OAI.CategoryTheory.DG.MarkedSections
import OAI.CategoryTheory.DG.OperationSquares

/-!
A lift of the doubled algebra on a single edge has a natural comparison with the representation
associated to that path.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open RepLift TotalRepOver

variable {m : Bool} {V W : Type} {j : V → W}
  {X : PathColor.Diagram V} {Y : PathColor.Diagram W}

namespace CenteredDiagram

section
variable {A B : DG.DGCat} {M : DGModule A} {N : DGModule B} (u : A ⟶ B)
    (h : ofRep M ⟶ ofRep N) (e : h.base = u)

@[elab_without_expected_type] def homOver : HomOver M N u :=
  (exists_mkHomOver M N u h e).choose

lemma mkHomOver_homOver : mkHomOver M N u (homOver u h e) = h :=
  (exists_mkHomOver M N u h e).choose_spec

end

variable {A : CenteredString m V ⥤ DG.DGCat}

lemma BicartesianLift.contract (T : BicartesianLift A) (a : PathColor.SingleEdge V) :
    Cartesian forgetRep (T.total.map (Edge.contract m a)) := by
  rw [Edge.contract_eq, T.total.map_comp]
  exact (T.cartesian_c _).comp (Cartesian.ofIso (T.total.mapIso (Edge.tailIso m a)).hom)

lemma BicartesianLift.insertCenter (T : BicartesianLift A) (v : V) :
    Cocartesian forgetRep (T.total.map (Edge.insertCenter m v)) :=
  T.cocartesian_e (Edge.centerObj_e m v)

namespace AlgebraLift

variable (H : DoubledAlgebra.AlgebraLift X) (H' : DoubledAlgebra.AlgebraLift Y)
  (a : PathColor.SingleEdge V)

abbrev edgeObj : DGModule (a.pointedTarget X).src :=
  H.bicartesianLift.lift.rep (Edge.edgeObj false a)

abbrev centerObj : DGModule (a.pointedTarget X).tgt :=
  H.bicartesianLift.lift.rep (Edge.centerObj false a.tgt)

abbrev seed : 𝟙_ TotalRep ⟶ ofRep (H.centerObj a) :=
  inv (H.total.unitData.unit a.tgt) ≫ H.bicartesianLift.total.map (Edge.insertCenter false a.tgt)

private theorem seed_base :
    forgetRep.map (H.seed a) =
      (X.unit a.pointedCospan.emptyBase).inv ≫ X.map a.pointedCospan.pointMap_active := by
  unfold seed
  rw [forgetRep.map_comp, forgetRep.map_inv]
  change inv (X.unit a.pointedCospan.emptyBase).hom ≫
    (DoubledAlgebra.base X).map (Edge.insertCenter false a.tgt) = _
  rw [Edge.doubledAlgebra_seed]; simp

def representableLift : RepresentableLift (a.pointedTarget X) (H.edgeObj a) (H.centerObj a) where
  stack := homOver (M := H.edgeObj a) (N := H.centerObj a)
    (a.pointedTarget X).arrow (H.bicartesianLift.total.map (Edge.contract false a)) (Edge.doubledAlgebra_stack a X)
  unit := H.seed a
  point := DGCat.obj_congr (seed_base H a) ()
  cartesian := by rw [mkHomOver_homOver]; exact H.bicartesianLift.contract a
  cocartesian := (Cocartesian.ofIso _).comp (H.bicartesianLift.insertCenter _)

theorem contract :
    (H.representableLift a).stackMap = H.bicartesianLift.total.map (Edge.contract false a) :=
  mkHomOver_homOver _ _ (Edge.doubledAlgebra_stack a X)

def classEquiv (x) :
    (a.pointedTarget X).PointedHom x ≃ GrassmannH ((H.algebraRep.obj a.vertexString).C x) :=
  (H.representableLift a).classEquiv x

private lemma seed_natural (u : PathColor.DiagramMap j X Y) :
    H.seed a ≫ (H.send H' (DoubledAlgebra.preserves u)).total.app (Edge.centerObj false a.tgt) =
      H'.seed (a.relabel j) := by
  unfold seed
  erw [Category.assoc, (H.send H' (DoubledAlgebra.preserves u)).total.naturality,
    ← Category.assoc]
  congr 1
  apply (cancel_mono (H'.total.unitData.unit (j a.tgt))).mp
  erw [Category.assoc, (H.preserves H' (DoubledAlgebra.preserves u)).unit,
    IsIso.inv_hom_id, IsIso.inv_hom_id]

theorem classEquiv_nat (u : PathColor.DiagramMap j X Y)
    (x) (f : (a.pointedTarget X).PointedHom x) :
    GrassmannH.arrow (((H.map H' (DoubledAlgebra.preserves u)).app a.vertexString).app x)
      (H.classEquiv a x f) =
      H'.classEquiv (a.relabel j) _ ((u.compositionMap a).send rfl f) := by
  let s := H.send H' (DoubledAlgebra.preserves u)
  refine (H.representableLift a).classEquiv_natural (H'.representableLift (a.relabel j))
    (u.compositionMap a)
    (s.repr (Edge.edgeObj false a)) (s.repr (Edge.centerObj false a.tgt)) ?_
    (seed_natural H H' a u) rfl f
  rw [contract, contract]
  exact s.total.naturality (Edge.contract false a)

theorem bridge_classEquiv (G : DoubledAlgebra.AlgebraLift X) (x)
    (f : (a.pointedTarget X).PointedHom x) :
    GrassmannH.arrow (((H.bridge G).app a.vertexString).app x) (H.classEquiv a x f) =
      G.classEquiv a x f :=
  (H.classEquiv_nat G a (.refl X) x f).trans
    (congrArg (G.classEquiv a x) (PointedTarget.Map.refl_send f))

end AlgebraLift

end CenteredDiagram

/-! ## Quasi by ring -/

theorem AlgebraRep.Map.quasi_of_edges {A : AlgebraDiagram V DG.DGCat}
    {B : AlgebraDiagram W DG.DGCat}
    {K : AlgebraRep A} {L : AlgebraRep B} {v : AlgebraDiagram.Map j A B}
    (h : K.Segal) (h' : L.Segal) (f : AlgebraRep.Map v K L)
    (w : ∀ a : PathColor.SingleEdge V, WeakEq (f.app a.vertexString)) :
    f.Quasi := by
  rw [segal_iff] at h h'
  rw [quasi_iff]
  intro x
  induction x using VertexString.snocInduction with
  | one p =>
    apply (FiberQuasi.ofIso (L.total.unit (j p))).cancel
    rw [f.total.maps.unit]
    exact .ofIso _
  | more x p ih =>
    let a := PathColor.SingleEdge.literal x.finalColor p
    have P : VertexString.CutAt (x.snoc p) x a.vertexString := (VertexString.CutAt.finish x).snoc p
    apply (h' (P.relabel j)).cancel
    rw [f.total.maps.split]
    exact (h P).comp (ih.tensor (show FiberQuasi (f.total.app a.vertexString) from w a))

namespace PathRepFunctor

private lemma homologyEquiv_bijective {P Q R S : Type*}
    (u : P ≃ Q) (v : R ≃ S) (f : P → R) (g : Q → S)
    (nat : ∀ p, g (u p) = v (f p)) (bij : Function.Bijective f) :
    Function.Bijective g := by
  have : g = v ∘ f ∘ u.symm :=
    funext fun q => by obtain ⟨p,rfl⟩ := u.surjective q; simp [nat]
  rw [this]
  exact v.bijective.comp (bij.comp u.symm.bijective)

theorem quasi_homologyEquiv {K : AlgebraRep ((PathColor.double V).realize X)}
    {L : AlgebraRep ((PathColor.double W).realize Y)}
    (h : K.Segal) (h' : L.Segal)
    (r : ∀ (a : PathColor.SingleEdge V) (x), (a.pointedTarget X).PointedHom x ≃ GrassmannH
        ((K.obj a.vertexString).C x))
    (r' : ∀ (a : PathColor.SingleEdge W) (x), (a.pointedTarget Y).PointedHom x ≃ GrassmannH
        ((L.obj a.vertexString).C x))
    (u : PathColor.DiagramMap j X Y) (f : AlgebraRep.Map u.doubled K L)
    (nat : ∀ (a : PathColor.SingleEdge V) x b,
      GrassmannH.arrow ((f.app a.vertexString).app x) (r a x b) =
        r' (a.relabel j) _ ((u.compositionMap a).send rfl b))
    (w : ∀ a : PathColor.SingleEdge V, DGCat.QuasiFullyFaithful (u.app a.pointedCospan.tgt)) :
    f.Quasi := by
  refine AlgebraRep.Map.quasi_of_edges h h' f ?_
  intro a x
  refine (GrassmannH.arrow_bij _).mp (homologyEquiv_bijective (r a x) (r' (a.relabel j) _) _
    _ (nat a x) ((u.compositionMap a).send_bijective (w a) rfl))

theorem quasi_ff (K : PathRepFunctor)
    (h : X.SegalCof) (h' : Y.SegalCof) (u : PathColor.DiagramMap j X Y)
    (w : ∀ a : PathColor.SingleEdge V, DGCat.QuasiFullyFaithful (u.app a.pointedCospan.tgt)) :
    (K.map u).Quasi :=
  quasi_homologyEquiv (K.segal h) (K.segal h') (K.homologyEquiv X) (K.homologyEquiv Y)
    u _ (K.homologyEquiv_nat u) w

end PathRepFunctor

namespace CenteredDiagram.AlgebraLift

theorem quasi {H : DoubledAlgebra.AlgebraLift X} {H' : DoubledAlgebra.AlgebraLift Y}
    (h : H.algebraRep.Segal) (h' : H'.algebraRep.Segal)
    (u : PathColor.DiagramMap j X Y)
    (w : ∀ a : PathColor.SingleEdge V, DGCat.QuasiFullyFaithful (u.app a.pointedCospan.tgt)) :
    (H.map H' (DoubledAlgebra.preserves u)).Quasi :=
  PathRepFunctor.quasi_homologyEquiv h h' H.classEquiv H'.classEquiv u _
    (fun a => H.classEquiv_nat H' a u) w

end CenteredDiagram.AlgebraLift

namespace CenteredDiagram
open GrassmannH

/-! ## Single-edge module-action computation, in `TotalRep` -/

variable {f : PointedTarget} {P : DGModule f.src} {Q : DGModule f.tgt}

/-- Local module diagram for a generated edge shape, over a `RepresentableLift`. -/
structure EdgeLift (s : RepresentableLift f P Q) (R L T : TotalRep) where
  insertCenter : T ⟶ L
  contract : R ⟶ L
  cocartesian : Cocartesian forgetRep insertCenter
  cartesian : Cartesian forgetRep contract
  split : R ⟶ ofRep P ⊗ T
  splitCenter : L ⟶ ofRep Q ⊗ T
  insertCenter_splitCenter : insertCenter ≫ splitCenter = (λ_ T).inv ≫ (s.unit ⊗ₘ 𝟙 T)
  contract_splitCenter : contract ≫ splitCenter = split ≫ (s.stackMap ⊗ₘ 𝟙 T)

variable {s : RepresentableLift f P Q} {R L T : TotalRep}

structure EdgeCocone (r : EdgeLift s R L T) (S Z : TotalRep) where
  action : R ⟶ S
  target : T ⟶ Z
  source : S ⟶ Z
  close : L ⟶ Z
  insertCenter : r.insertCenter ≫ close = target
  contract : r.contract ≫ close = action ≫ source
  cartesian_target : Cartesian forgetRep target
  cartesian_source : Cartesian forgetRep source

lemma via_of_heq {A B : DG.DGCat} {a b : A.Obj} {x y : B.Obj}
    (u : A ⟶ B) (h : u.obj a = x) (k : u.obj b = y)
    {g : GrassmannHomH A a b} {j : GrassmannHomH B x y} (e : HEq (via u g) j) :
    arrow (DGCat.on u h k) g = j := by
  subst h k
  exact eq_of_heq e

lemma transportH_over {A B D : TotalRep} {a : A.base.Obj} {b : B.base.Obj} {d : D.base.Obj}
    {u : A ⟶ B} {v : B ⟶ D} {w : A ⟶ D}
    (e : u ≫ v = w)
    (i : u.base.obj a = b) (j : v.base.obj b = d) (k : w.base.obj a = d)
    (h : FiberH A a) :
    transportH v j (transportH u i h) = transportH w k h := by
  rw [transportH_comp]
  exact transportH_congr e h

lemma transportH_unitor_inv {a : T.base.Obj} (h : FiberH T a) :
    @transportH T (𝟙_ TotalRep ⊗ T) a (Prod.mk () a) (λ_ T).inv rfl h =
      tensorClass unitClass h := by

  apply (transportH_bijective (FiberQuasi.ofIso (λ_ T).hom)
    (a := Prod.mk () a) (b := a) rfl).injective
  rw [transportH_unitor, transportH_over (λ_ T).inv_hom_id _ _ rfl, transportH_id]

namespace EdgeLift

variable (r : EdgeLift s R L T)
  {d : R.base.Obj} {x : f.src.Obj} {u : T.base.Obj}

theorem splitCenterObj_insertCenter (u : T.base.Obj) :
    r.splitCenter.base.obj (r.insertCenter.base.obj u) = (f.basepoint, u) :=
  (DGCat.obj_congr (congrArg forgetRep.map r.insertCenter_splitCenter) u).trans
    (congrArg (Prod.mk · u) s.point)

theorem splitCenterObj_contract (i : r.split.base.obj d = (x, u)) :
    r.splitCenter.base.obj (r.contract.base.obj d) = (f.arrow.obj x, u) :=
  (DGCat.obj_congr (congrArg forgetRep.map r.contract_splitCenter) d).trans
    (congrArg (s.stackMap ⊗ₘ 𝟙 T).base.obj i)

theorem splitCenter_insertCenter (h : FiberH T u) :
    transportH r.splitCenter (r.splitCenterObj_insertCenter u) (mapH r.insertCenter h) =
      tensorClass s.universalClass h := by
  have a : (s.unit ⊗ₘ 𝟙 T).base.obj ((), u) = (f.basepoint, u) :=
    congrArg (Prod.mk · u) s.point
  refine (transportH_square r.insertCenter_splitCenter rfl (r.splitCenterObj_insertCenter u)
    (b' := Prod.mk () u) rfl a h).trans ?_
  rw [transportH_unitor_inv, transportH_tensor s.unit (𝟙 T) s.point rfl, transportH_id]
  rfl

/-- The element that goes around the loop. -/
@[elab_without_expected_type]
def transportAction (g : GrassmannHomH L.base (r.insertCenter.base.obj u) (r.contract.base.obj d))
    (h : FiberH T u) : FiberH L (r.contract.base.obj d) :=
  act L.rep g (mapH r.insertCenter h)

variable (i : r.split.base.obj d = (x, u))
  (w : f.PointedHom x)
  (g : GrassmannHomH L.base (r.insertCenter.base.obj u) (r.contract.base.obj d))
  (good : HEq (via r.splitCenter.base g) (tensorHom w (ident T.base u)))

include good

lemma splitCenter_transportAction (h : FiberH T u) :
    transportH r.splitCenter (r.splitCenterObj_contract i) (r.transportAction g h) =
      tensorClass (X := ofRep Q) (act Q w s.universalClass) h := by
  unfold transportAction
  rw [transportH_act r.splitCenter (r.splitCenterObj_insertCenter u), r.splitCenter_insertCenter,
    via_of_heq _ _ _ good, tensorClass_act]
  exact congrArg (tensorClass (act (ofRep Q).rep w s.universalClass)) (act_ident h)

lemma split_of_contract (h : FiberH T u) (b : FiberH R d)
    (e : mapH r.contract b = r.transportAction g h) :
    transportH r.split i b = tensorClass (s.classEquiv x w) h := by
  have p : (s.stackMap ⊗ₘ 𝟙 T).base.obj (x, u) = (f.arrow.obj x, u) := rfl
  apply (transportH_bijective ((FiberQuasi.ofCartesian s.cartesian).tensor (FiberQuasi.ofIso (𝟙 T)))
      p).injective
  rw [transportH_square r.contract_splitCenter.symm i p rfl (r.splitCenterObj_contract i),
    transportH_rfl, e, r.splitCenter_transportAction i w g good,
    transportH_tensor s.stackMap (𝟙 T) (a' := f.arrow.obj x) rfl rfl, s.transportH_classEquiv, transportH_id]

end EdgeLift

namespace EdgeCocone

variable {S Z : TotalRep} {r : EdgeLift s R L T} (C : EdgeCocone r S Z)
  {d : R.base.Obj} {x : f.src.Obj} {u : T.base.Obj} {v : S.base.Obj}

theorem closeObj_insertCenter (u : T.base.Obj) :
    C.close.base.obj (r.insertCenter.base.obj u) = C.target.base.obj u :=
  DGCat.obj_congr (congrArg forgetRep.map C.insertCenter) u

theorem closeObj_contract (j : C.action.base.obj d = v) :
    C.close.base.obj (r.contract.base.obj d) = C.source.base.obj v :=
  (DGCat.obj_congr (congrArg forgetRep.map C.contract) d).trans
    (congrArg C.source.base.obj j)

theorem close_insertCenter (h : FiberH T u) :
    transportH C.close (C.closeObj_insertCenter u) (mapH r.insertCenter h) = mapH C.target h :=
  transportH_over C.insertCenter rfl (C.closeObj_insertCenter u) rfl h

variable
  (i : r.split.base.obj d = (x, u)) (j : C.action.base.obj d = v)
  (w : f.PointedHom x)
  (g : GrassmannHomH L.base (r.insertCenter.base.obj u) (r.contract.base.obj d))
  (ν : GrassmannHomH Z.base (C.target.base.obj u) (C.source.base.obj v))
  (loft : HEq (via r.splitCenter.base g) (tensorHom w (ident T.base u)))
  (go : HEq (via C.close.base g) ν)

include go

lemma close_transportAction (h : FiberH T u) :
    transportH C.close (C.closeObj_contract j) (r.transportAction g h) =
      act Z.rep ν (mapH C.target h) := by
  unfold EdgeLift.transportAction
  rw [transportH_act C.close (C.closeObj_insertCenter u), C.close_insertCenter, via_of_heq _ _ _ go]

include loft

theorem realizes_edgeAction (h : FiberH T u) :
    ∃ b : FiberH R d,
      transportH r.split i b = tensorClass (s.classEquiv x w) h ∧
      mapH C.source (transportH C.action j b) = act Z.rep ν (mapH C.target h) := by
  obtain ⟨b, e⟩ := (transportH_bijective (FiberQuasi.ofCartesian r.cartesian)
    (a := d) (b := r.contract.base.obj d) rfl).surjective (r.transportAction g h)
  refine ⟨b, r.split_of_contract i w g loft h b e, ?_⟩
  exact (transportH_square C.contract.symm j rfl rfl (C.closeObj_contract j) b).trans (by
    rw [e, C.close_transportAction j g ν go])

end EdgeCocone

namespace EdgeLift

variable (r : EdgeLift s R L T) (B : DGModule T.base)

abbrev liftLoop := (DGModule.push r.insertCenter.base).obj B

abbrev liftEdge := DGModule.restrict r.contract.base (r.liftLoop B)

abbrev insertCenterLift : ofRep B ⟶ ofRep (r.liftLoop B) :=
  pushArrow (𝟭 DG.DGCat) r.insertCenter.base B

abbrev contractLift : ofRep (r.liftEdge B) ⟶ ofRep (r.liftLoop B) :=
  pullArrow (𝟭 DG.DGCat) r.contract.base _

lemma cocartesian_unit : Cocartesian forgetRep (r.insertCenterLift B) :=
  cocartesian_pushArrow _ _

lemma cartesian_restriction : Cartesian forgetRep (r.contractLift B) :=
  cartesian_pullArrow _ _

open TotalRep (tensorArrow)

structure ComparisonData where
  splitCenter : HomOver (r.liftLoop B) (Q.externalTensor B) r.splitCenter.base
  split : HomOver (r.liftEdge B) (P.externalTensor B) r.split.base
  insertCenter : r.insertCenterLift B ≫ tensorArrow r.splitCenter.base splitCenter =
    (λ_ _).inv ≫ (s.unit ⊗ₘ 𝟙 _)
  contract : r.contractLift B ≫ tensorArrow r.splitCenter.base splitCenter =
    tensorArrow r.split.base split ≫ (s.stackMap ⊗ₘ 𝟙 _)

lemma comparisonData : Nonempty (ComparisonData r B) := by
  obtain ⟨l, e, hl⟩ := (r.cocartesian_unit B
    ((λ_ _).inv ≫ (s.unit ⊗ₘ 𝟙 (ofRep B))) r.splitCenter.base
    (congrArg forgetRep.map r.insertCenter_splitCenter)).exists
  obtain ⟨a, rfl⟩ := exists_mkHomOver (r.liftLoop B) (Q.externalTensor B) r.splitCenter.base l e
  obtain ⟨p, d, hp⟩ := (cartesian_tensor s.cartesian (Cartesian.ofIso (𝟙 (ofRep B)))
    (r.contractLift B ≫ tensorArrow r.splitCenter.base a) r.split.base
    (congrArg forgetRep.map r.contract_splitCenter.symm)).exists
  obtain ⟨b, rfl⟩ := exists_mkHomOver (r.liftEdge B) (P.externalTensor B) r.split.base p d
  exact ⟨⟨a, b, hl, hp.symm⟩⟩

/-- Vertical arrow to a given target. -/
abbrev into (D : TotalRep) {N : DGModule D.base} (h : N ⟶ D.rep) :
    ofRep N ⟶ D :=
  mkHomOver N D.rep (𝟙 _) h

variable {r B}

lemma ComparisonData.transfer (H : ComparisonData r B) (u : B ⟶ T.rep) :
    ∃ (v : r.liftLoop B ⟶ L.rep) (w : r.liftEdge B ⟶ R.rep),
      r.insertCenterLift B ≫ into L v = into T u ≫ r.insertCenter ∧
      r.contractLift B ≫ into L v = into R w ≫ r.contract ∧
      into R w ≫ r.split =
        tensorArrow r.split.base H.split ≫ (𝟙 (ofRep P) ⊗ₘ into T u) := by
  obtain ⟨l, e, hl⟩ := (r.cocartesian_unit B (into T u ≫ r.insertCenter) (𝟙 _)
    ((comp_id _).trans (id_comp _).symm)).exists

  obtain ⟨v, rfl⟩ := exists_mkHomOver (r.liftLoop B) L.rep (𝟙 _) l e
  change _ ≫ into L v = _ at hl
  obtain ⟨p, d, hp⟩ := (r.cartesian (r.contractLift B ≫ into L v) (𝟙 _)
    ((id_comp _).trans (comp_id _).symm)).exists
  obtain ⟨w, rfl⟩ := exists_mkHomOver (r.liftEdge B) R.rep (𝟙 _) p d
  change into R w ≫ _ = _ at hp
  have loft : into L v ≫ r.splitCenter =
      tensorArrow r.splitCenter.base H.splitCenter ≫ (𝟙 (ofRep Q) ⊗ₘ into T u) := by
    apply (r.cocartesian_unit B).ext
    · change 𝟙 _ ≫ r.splitCenter.base = r.splitCenter.base ≫ (𝟙 _ ⊗ₘ 𝟙 _)
      simp; exact (comp_id _).symm
    · rw [← assoc, hl, assoc, r.insertCenter_splitCenter, ← assoc (r.insertCenterLift B),
          H.insertCenter]
      have un : into T u ≫ (λ_ T).inv = (λ_ _).inv ≫ (𝟙 _ ⊗ₘ into T u) := by simp
      rw [← assoc, un, assoc, assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      simp
  refine ⟨v, w, hl, hp.symm, ?_⟩
  apply (cartesian_tensor s.cartesian (Cartesian.ofIso (𝟙 T))).ext
  · change 𝟙 _ ≫ r.split.base = r.split.base ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    simp; exact (comp_id _).symm
  · rw [assoc, ← r.contract_splitCenter, ← assoc, hp, assoc, loft, ← assoc, H.contract,
      assoc, assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp

end EdgeLift
end CenteredDiagram

end

end OAI.CategoryTheory.DG
