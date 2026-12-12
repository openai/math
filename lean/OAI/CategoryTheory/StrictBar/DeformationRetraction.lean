import OAI.CategoryTheory.DG.SimplicialTotal.HomotopyInvariance
import OAI.CategoryTheory.StrictBar.MatchingLimits
import OAI.CategoryTheory.StrictBar.StateLimit

/-!
A simplicial deformation retraction of the loose expansion proves the quasi-isomorphism criterion
for the bar augmentation.
-/

/-! Simplicial contraction criterion for `QuasiIsoOnTotal`. -/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

open Limits DG.SimplicialTotal Simplicial Opposite

variable {D E : SimplexOp ⥤ DG.DGCat}

lemma quasiIsoOnTotal_pair (c : Cone D) (d : Cone E)
    (u : c.pt ⟶ d.pt) [IsIso u] (v : D ⟶ E)
    (w : ∀ n, c.π.app n ≫ v.app n = u ≫ d.π.app n)
    (h : ∀ n, QuasiFullyFaithful (v.app n))
    (a b : c.pt.Obj) :
    WeakEq (realize.map (diagonalCone c a b).π) ↔
      WeakEq (realize.map (diagonalCone d (u.obj a) (u.obj b)).π) := by
  let g := fiberMap (x := coneSection c a) (y := coneSection c b)
    (x' := coneSection d (u.obj a)) (y' := coneSection d (u.obj b)) v
    (fun n => obj_congr (w n) a) (fun n => obj_congr (w n) b)
  have wg : WeakEq (realize.map g) := homotopical_realize fun n => (h n).on _ _
  let f := on u (a := a) (b := b) rfl rfl
  have t : (diagonalCone c a b).π ≫ g =
      (Functor.const SimplexOp).map f ≫ (diagonalCone d _ _).π := by
    refine NatTrans.ext (funext fun n => ?_)
    change on _ _ _ ≫ on _ _ _ = on _ _ _ ≫ on _ _ _
    rw [on_comp, on_comp]
    exact on_congr (w n) ..

  rw [← wg.left, ← realize.map_comp, t, realize.map_comp]
  exact (WeakEq.iso _).right

lemma quasiIsoOnTotal_iff (c : Cone D) (d : Cone E)
    (u : c.pt ⟶ d.pt) [IsIso u] (v : D ⟶ E)
    (w : ∀ n, c.π.app n ≫ v.app n = u ≫ d.π.app n)
    (h : ∀ n, QuasiFullyFaithful (v.app n)) :
    QuasiIsoOnTotal c ↔ QuasiIsoOnTotal d := by
  constructor <;> intro k a b
  · obtain ⟨a, rfl⟩ := (obj_bijective u).2 a
    obtain ⟨b, rfl⟩ := (obj_bijective u).2 b
    exact (quasiIsoOnTotal_pair c d u v w h a b).mp (k a b)
  · exact (quasiIsoOnTotal_pair c d u v w h a b).mpr (k _ _)

/-- `SimplicialRetraction` from id at t=0 to the constant cone at t=1. -/
structure SimplicialRetraction (c : Cone D) where
  back : D ⟶ (Functor.const SimplexOp).obj c.pt
  retract (n) : c.π.app n ≫ back.app n = 𝟙 _
  path : IntervalHomotopy D D
  over {i} (t : i ⟶ ⦋1⦌) : c.π.app (op i) ≫ path.atTime t = c.π.app (op i)
  zero (i) : path.atTime (constantEndpoint i 0) = 𝟙 _
  one (i) : path.atTime (constantEndpoint i 1) = back.app (op i) ≫ c.π.app (op i)

namespace SimplicialRetraction

variable {c : Cone D} (h : SimplicialRetraction c) (a b : c.pt.Obj)

abbrev diag := fiber (coneSection c a) (coneSection c b)

def returnMap :
    diag a b ⟶ (Functor.const SimplexOp).obj (c.pt.homComplex a b) where
  app n := on (h.back.app n)
    (obj_congr (h.retract n) a) (obj_congr (h.retract n) b)
  naturality i j g := by
    change on _ _ _ ≫ on _ _ _ = _ ≫ 𝟙 _
    rw [comp_id, on_comp]
    exact on_congr ((h.back.naturality g).trans (comp_id _)) ..

def slide : IntervalHomotopy (diag a b) (diag a b) where
  atTime t := on (h.path.atTime t) (obj_congr (h.over t) a) (obj_congr (h.over t) b)
  nat g t := by
    change on _ _ _ ≫ on _ _ _ = on _ _ _ ≫ on _ _ _
    rw [on_comp, on_comp]
    exact on_congr (h.path.nat g t) ..

lemma return_retract :
    (diagonalCone c a b).π ≫ h.returnMap a b = 𝟙 _ := by
  refine NatTrans.ext (funext fun n => ?_)
  change on _ _ _ ≫ on _ _ _ = 𝟙 _
  rw [on_comp]
  exact on_congr (h.retract n) _ _ rfl rfl

lemma fold : DeformationRetract (h.returnMap a b) := by
  refine ⟨(diagonalCone c a b).π, h.return_retract a b, h.slide a b, 1, 0, ?_, ?_⟩
  · refine NatTrans.ext (funext fun n => ?_)
    change _ = on _ _ _ ≫ on _ _ _
    rw [on_comp]
    exact on_congr (h.one n.unop) ..
  · exact NatTrans.ext (funext fun n => on_congr (h.zero n.unop) _ _ rfl rfl)

include h in
lemma quasiIsoOnTotal : QuasiIsoOnTotal c := by
  intro a b
  rw [← (deformationRetract_weakEq (h.fold a b)).left,
      ← realize.map_comp, return_retract, realize.map_id]
  exact WeakEq.iso _

end SimplicialRetraction

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace FreeExpansion

variable {x : WeightedSites C true} {n m k : ℕ}
  (P : SplitDiagram (MarkedContext C) DG.DGCat)
  (A : FreeExpansion x n) (B : FreeExpansion x m) (H : FreeExpansion x k)

abbrev unmarkedContext := (unmarked C).obj A.context

abbrev unmarkedTerm := P.obj A.unmarkedContext

abbrev markedMap (φ : MonotoneRoute m n) : A.unmarkedContext ⟶ B.unmarkedContext :=
  (unmarked C).map (A.expansionMap B φ)

lemma active (φ : MonotoneRoute m n) : Active (A.markedMap B φ) :=
  A.expansionMap_active B φ

def move (φ : MonotoneRoute m n) : A.unmarkedTerm P ⟶ B.unmarkedTerm P := P.map (A.active B φ)

lemma move_id : A.move P A (MonotoneRoute.self n) = 𝟙 _ := by
  simp only [move, markedMap, A.expansionMap_id, P.map_id]

lemma move_comp (φ : MonotoneRoute m n) (ψ : MonotoneRoute k m) :
    A.move P B φ ≫ B.move P H ψ = A.move P H (φ.comp ψ) := by
  simp only [move, ← P.map_comp, markedMap, ← Functor.map_comp, A.expansionMap_comp]

abbrev enter : P.obj ((unmarkedSites C).obj x) ⟶ A.unmarkedTerm P :=
  (start x).move P A (MonotoneRoute.end n 0)

abbrev home : A.unmarkedTerm P ⟶ P.obj ((unmarkedSites C).obj x) :=
  A.move P (start x) (MonotoneRoute.end 0 n)

lemma enter_home : A.enter P ≫ A.home P = 𝟙 _ := by
  rw [enter, home, move_comp,
    show (MonotoneRoute.end n 0).comp (MonotoneRoute.end 0 n) = MonotoneRoute.self 0
      from MonotoneRoute.ext (fun _ => @Subsingleton.elim (Fin 1) _ ..), move_id]
  rfl

lemma home_enter :
    A.home P ≫ B.enter P = A.move P B (MonotoneRoute.end m n) :=
  move_comp ..

lemma enter_move (φ : MonotoneRoute m n) :
    A.enter P ≫ A.move P B φ = B.enter P :=
  move_comp ..

lemma move_home (φ : MonotoneRoute m n) :
    A.move P B φ ≫ B.home P = A.home P := by
  rw [home, home, move_comp,
    show φ.comp (MonotoneRoute.end 0 m) = MonotoneRoute.end 0 n
    from MonotoneRoute.ext (fun _ => φ.top)]

end FreeExpansion

namespace DecoratedExpansion

open DG.SimplicialTotal (SimplexOp)
open FreeExpansion

variable (P : SplitDiagram (MarkedContext C) DG.DGCat)
  {n m k : SimplexOp}
  {x : WeightedSites C true}

abbrev looseTerm (n : SimplexOp) (x : WeightedSites C true) := model n (loose x)

abbrev looseExpansion (n : SimplexOp) (x : WeightedSites C true) : LooseExpansion x (dimension n) :=
  (looseTerm n x).toMatchedExpansion

abbrev freeDiagram (n : SimplexOp) (x : WeightedSites C true) := (looseExpansion n x).freeExpansion

abbrev monotoneRoute (φ : n ⟶ m) := MonotoneRoute.add (levelMap φ) (levelMap_mono φ)

lemma monotoneRoute_id : monotoneRoute (𝟙 n) = MonotoneRoute.self _ := by
  refine MonotoneRoute.ext fun i => ?_
  cases i using Fin.lastCases
  · rw [MonotoneRoute.top, MonotoneRoute.top]
  exact MonotoneRoute.add_cast ..

lemma monotoneRoute_comp (φ : n ⟶ m) (ψ : m ⟶ k) :
    monotoneRoute (φ ≫ ψ) = (monotoneRoute φ).comp (monotoneRoute ψ) := by
  refine MonotoneRoute.ext fun i => ?_
  cases i using Fin.lastCases
  · rw [MonotoneRoute.top, MonotoneRoute.top]
  change _ = (monotoneRoute φ).depth ((monotoneRoute ψ).depth _)
  rw [monotoneRoute, monotoneRoute, monotoneRoute, MonotoneRoute.add_cast, MonotoneRoute.add_cast,
      MonotoneRoute.add_cast]
  rfl

def freeDiagramFunctor (x : WeightedSites C true) : SimplexOp ⥤ DG.DGCat where
  obj n := (freeDiagram n x).unmarkedTerm P
  map φ := (freeDiagram _ x).move P (freeDiagram _ x) (monotoneRoute φ)
  map_id n := by rw [monotoneRoute_id,move_id]
  map_comp φ ψ := by rw [move_comp,monotoneRoute_comp]

open Limits

def freeDiagramFunctorCone (x : WeightedSites C true) : Cone (freeDiagramFunctor P x) where
  pt := P.obj ((unmarkedSites C).obj x)
  π := ⟨fun n => (freeDiagram n x).enter P,
    fun n m φ => (id_comp _).trans
      ((freeDiagram n x).enter_move P (freeDiagram m x) (monotoneRoute φ)).symm⟩

end DecoratedExpansion

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace DecoratedExpansion

open DG.SimplicialTotal (SimplexOp)
open FreeExpansion

variable (P : SplitDiagram (MarkedContext C) DG.DGCat)
  {n m k : SimplexOp}
  {x : WeightedSites C true}

open Simplicial Opposite
open DG.SimplicialTotal (constantEndpoint)

abbrev vertexCount (i : SimplexCategory) := dimension (op i) + 1

def contractionRoute {i : SimplexCategory} (t : i ⟶ ⦋1⦌) :
    MonotoneRoute (vertexCount i) (vertexCount i) where
  depth := Fin.lastCases (Fin.last _)
    (fun j => if t.toOrderHom j = 0 then j.castSucc else Fin.last _)
  mono := by
    intro a b h
    beta_reduce
    cases b using Fin.lastCases
    · rw [Fin.lastCases_last]
      exact Fin.le_last _
    cases a using Fin.lastCases
    · exact ((Fin.castSucc_lt_last _).not_ge h).elim
    next b a =>
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      by_cases e : t.toOrderHom b = 0
      · have k : t.toOrderHom a = 0 :=
          le_antisymm (e ▸ t.toOrderHom.monotone (show a ≤ b from h)) (Fin.zero_le _)
        rw [ite_eq_left e, ite_eq_left k]
        exact h
      · rw [ite_eq_right e]
        exact Fin.le_last _
  top := Fin.lastCases_last

variable {i j : SimplexCategory}

lemma contractionRoute_cast (t : i ⟶ ⦋1⦌) (a : Level i.len) :
    (contractionRoute t).depth a.castSucc =
      if t.toOrderHom a = 0 then a.castSucc else Fin.last _ := by
  simp only [contractionRoute, Fin.lastCases_castSucc]

lemma contractionRoute_comp (g : i ⟶ j) (t : j ⟶ ⦋1⦌) :
    (contractionRoute t).comp (monotoneRoute g.op) = (monotoneRoute g.op).comp
      (contractionRoute (g ≫ t)) := by
  refine MonotoneRoute.ext fun a => ?_
  cases a using Fin.lastCases
  · rw [MonotoneRoute.top, MonotoneRoute.top]
  next a =>
    change (contractionRoute t).depth ((monotoneRoute g.op).depth _) =
      (monotoneRoute g.op).depth ((contractionRoute (g ≫ t)).depth _)
    rw [monotoneRoute, MonotoneRoute.add_cast, contractionRoute_cast, contractionRoute_cast]
    change (if (g ≫ t).toOrderHom a = 0 then _ else _) = _
    split
    · exact (MonotoneRoute.add_cast ..).symm
    · exact (MonotoneRoute.top _).symm

lemma contractionRoute_zero : contractionRoute (constantEndpoint i 0) = MonotoneRoute.self _ := by
  refine MonotoneRoute.ext fun a => ?_
  cases a using Fin.lastCases
  · rw [MonotoneRoute.top, MonotoneRoute.top]
  rw [contractionRoute_cast]
  exact ite_eq_left rfl

lemma contractionRoute_one : contractionRoute (constantEndpoint i 1) = MonotoneRoute.end _ _ := by
  refine MonotoneRoute.ext fun a => ?_
  cases a using Fin.lastCases
  · rw [MonotoneRoute.top, MonotoneRoute.top]
  next a =>
    have h : (constantEndpoint i 1).toOrderHom a ≠ 0 := by change (1 : Fin 2) ≠ 0; decide
    rw [contractionRoute_cast, ite_eq_right h]

def freeDiagramFunctorSimplicialRetraction (x : WeightedSites C true) :
    SimplicialRetraction (freeDiagramFunctorCone P x) where
  back := {
    app n := (freeDiagram n x).home P
    naturality n m f := ((freeDiagram n x).move_home P (freeDiagram m x) (monotoneRoute f)).trans (comp_id _).symm }
  retract n := (freeDiagram n x).enter_home P
  path := {
    atTime t := (freeDiagram _ x).move P (freeDiagram _ x) (contractionRoute t)
    nat g t := by
      simp only [freeDiagramFunctor, move_comp, contractionRoute_comp] }
  over t := (freeDiagram _ x).enter_move P (freeDiagram _ x) (contractionRoute t)
  zero i := by
    change (freeDiagram _ x).move P (freeDiagram _ x) (contractionRoute _) = 𝟙 _
    rw [contractionRoute_zero]
    exact move_id ..
  one i := by
    change (freeDiagram _ x).move P (freeDiagram _ x) (contractionRoute _) = _
    rw [contractionRoute_one]
    exact (home_enter ..).symm

end DecoratedExpansion

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace DecoratedExpansion

open DG.SimplicialTotal (SimplexOp)
open FreeExpansion

variable (P : SplitDiagram (MarkedContext C) DG.DGCat)
  {n m k : SimplexOp}
  {x : WeightedSites C true}

open Limits

def looseDiagram (x : WeightedSites C true) : SimplexOp ⥤ DG.DGCat where
  obj n := (looseTerm n x).term P
  map φ := (looseTerm _ x).componentMap P (looseTerm _ x) φ (.id _) (.id _)
  map_id _ := componentMap_id ..
  map_comp φ ψ := by simp only [componentMap_comp,id_comp]

def looseDiagramCone (x : WeightedSites C true) : Cone (looseDiagram P x) where
  pt := P.obj ((unmarkedSites C).obj x)
  π := ⟨fun n => (looseTerm n x).inclComponent P, fun _ _ _ => by
    change 𝟙 _ ≫ _ = _ ≫ componentMap _ _ _ _ (.id _) (.id _)
    rw [inclComponent_componentMap, SplitDiagram.map_id]
    rfl⟩

abbrev markLoose (x : WeightedSites C true) (n : SimplexOp) :
    (freeDiagram n x).unmarkedContext ⟶ (looseTerm n x).markedContext :=
  ⟨𝟙 _, fun _ _ _ e => e.elim⟩

lemma markLoose_active : Active (markLoose x n) := Active.id (freeDiagram n x).context

lemma marking_motion (φ : n ⟶ m) :
    (freeDiagram n x).markedMap (freeDiagram m x) (monotoneRoute φ) ≫ markLoose x m =
      markLoose x n ≫ (looseTerm n x).extensionMap (looseTerm m x) φ (.id _) := by
  apply MarkedContext.arrow_ext
  change (freeDiagram n x).expansionMap (freeDiagram m x) (monotoneRoute φ) ≫ 𝟙 _ = 𝟙 _ ≫ _
  rw [comp_id, id_comp]
  exact ((looseExpansion n x).eq_expansionMap (looseExpansion m x) (levelMap_mono φ)
    ((looseTerm n x).compatibleExtension (looseTerm m x) φ (.id _))).symm

lemma marking_start :
    (start x).markedMap (freeDiagram n x) (MonotoneRoute.end _ _) ≫ markLoose x n =
      (looseTerm n x).inclStrands :=
  MarkedContext.arrow_ext ((comp_id ((start x).expansionMap _ _)).trans (expansionMap_start ..))

def markNatural (x : WeightedSites C true) : freeDiagramFunctor P x ⟶ looseDiagram P x where
  app _ := P.map markLoose_active
  naturality _ _ _ := by
    simp only [freeDiagramFunctor, looseDiagram, componentMap, move, ← P.map_comp, marking_motion]

lemma markNatural_comm (n) :
    (freeDiagramFunctorCone P x).π.app n ≫ (markNatural P x).app n =
      (looseDiagramCone P x).π.app n := by
  change P.map _ ≫ P.map _ = P.map _
  simp only [← P.map_comp, marking_start]

lemma markNatural_ff (h : AdmissibleReduction P) (n) :
    DGCat.QuasiFullyFaithful ((markNatural P x).app n) :=
  (h.trivialCover markLoose_active
    (inferInstanceAs (IsIso (𝟙 (freeDiagram n x).context)))).fiberTrivialFib.ff

def projectLoose (x : WeightedSites C true) : run P ⋙ evaluate x ⟶ looseDiagram P x where
  app n := (looseTerm n x).componentProj P
  naturality n m φ := activeMap_componentProj P φ (.id x) (looseTerm n x) (looseTerm m x) (.id _)

lemma projectLoose_ff (h : AdmissibleReduction P) (n) :
    DGCat.QuasiFullyFaithful ((projectLoose P x).app n) :=
  (loose_componentProj P h n x).fiberTrivialFib.ff

lemma projectLoose_comm (n) :
    DecoratedExpansion.augmentation P n x ≫ (projectLoose P x).app n =
      (looseDiagramCone P x).π.app n :=
  augmentation_componentProj P _

lemma quasiIsoOnTotal_run (h : AdmissibleReduction P) (c : Cone (run P ⋙ evaluate x))
    (u : c.pt ⟶ P.obj ((unmarkedSites C).obj x)) [IsIso u]
    (e : ∀ n, c.π.app n = u ≫ DecoratedExpansion.augmentation P n x) :
    QuasiIsoOnTotal c := by
  have q : QuasiIsoOnTotal (looseDiagramCone P x) :=
    (@quasiIsoOnTotal_iff _ _ (freeDiagramFunctorCone P x) (looseDiagramCone P x)
      (𝟙 (P.obj ((unmarkedSites C).obj x)))
      (inferInstanceAs (IsIso (𝟙 (P.obj ((unmarkedSites C).obj x))))) (markNatural P x)
      (fun n => (markNatural_comm P n).trans (id_comp _).symm)
      (markNatural_ff P h)).mp (freeDiagramFunctorSimplicialRetraction P x).quasiIsoOnTotal
  exact (quasiIsoOnTotal_iff c (looseDiagramCone P x) u (projectLoose P x)
    (fun n => by rw [e,assoc,projectLoose_comm]) (projectLoose_ff P h)).mpr q

end DecoratedExpansion

end

end OAI.CategoryTheory.StrictBar
