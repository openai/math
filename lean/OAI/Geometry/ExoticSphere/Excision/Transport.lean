import OAI.Geometry.ExoticSphere.Excision.CylinderMonodromy
import OAI.Geometry.Skein.SpatialAlgebra.PhasePair

/-!
Cylinder sampling gives transport for families and its compatibility with binary operations.
-/

/-! ## Transport using prism sampling -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.Monodromy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG.MarkedDG OAI.CategoryTheory.DG.ArrowMonoid
  OAI.CategoryTheory.DG.ArrowUnit

attribute [local irreducible] CategoryTheory.BigradedDG.tensor CategoryTheory.BigradedDG.Cochain.coh

open Skein.SpatialAlgebra Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber

variable {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M}
  {c : Background h N}
variable {F : GlobalDiagram h} (s : IsLocal F)
variable {P : Topology.Prism} (e : Bool → P)

def ends : Bool → Topology.Prism.interval :=
  fun x => if x then (1 : unitInterval) else 0

def pathCylinder (b : Background h M) : Cylinder (actual F b).toCategory where
  tube := (fiber F (constantFamily P b)).toCategory
  constantPath := extendConstant F b P
  eval i := sample F (constantFamily P b) (e i)
  eval_constant _ := extendConstant_sample ..
  dk := s.extendConstant ..

def labelTransport (n : ObjectFamily (constantFamily P b)) : ArrowUnit (actual F b) :=
  (pathCylinder s e b).transport n

lemma labelTransport_steady (a : DecoratedTangle b) :
    labelTransport s e (constantFamilyObjectFamily P a) = 1 :=
  (pathCylinder s e b).transport_constantPath a

lemma labelTransport_push (f : Skein.PhasedTangle.Unary b c)
    (n : ObjectFamily (constantFamily P b)) :
    (strict (push F f)).arrowUnit (labelTransport s e n) =
      labelTransport s e ((show Skein.SpatialAlgebra.Unary _ _ from constantFamilyOperationFamily P
            f).apply n) :=
  (pathCylinder s e b).transport_map (pathCylinder s e c) (push F f)
    (fiberUnary F (constantFamilyOperationFamily P f))
    (push_extendConstant ..).symm (fun _ => (sample_push ..).symm) _

def chamberCylinder (x : PhasedSite h) : Cylinder (phasedFiber F x).toCategory :=
  (pathCylinder s e (site x)).rebase (enterPhasedFiber F x)

def familyTransport {x : PhasedSite h} (a : P → PhasedTangle x)
    (pp : DecoratedTanglePlot (fun t => decoratedTangle (a t))) : ArrowUnit (phasedFiber F x) :=
  (chamberCylinder s e x).transport (show ObjectFamily (constantFamily P (site x)) from ⟨_, pp⟩)

lemma chamberCylinder_eval {x : PhasedSite h} (a : P → PhasedTangle x)
    (pp : DecoratedTanglePlot (fun t => decoratedTangle (a t))) (i) :
    ((chamberCylinder s e x).eval i).obj (show ObjectFamily (constantFamily P (site x)) from ⟨_,
          pp⟩) = a (e i) := by
  change (enterPhasedFiber F x ≫ inv (enterPhasedFiber F x)).obj (a (e i)) = _
  rw [IsIso.hom_inv_id]
  rfl

lemma says_familyTransport {x : PhasedSite h} (a : P → PhasedTangle x)
    (pp : DecoratedTanglePlot (fun t => decoratedTangle (a t))) :
    RepresentsIso (a (e false)) (a (e true)) (familyTransport s e a pp) := by
  rw [← chamberCylinder_eval s e a pp, ← chamberCylinder_eval s e a pp]
  exact (chamberCylinder s e x).transport_says _

lemma familyTransport_labelTransport {x : PhasedSite h} (a : P → PhasedTangle x)
    (pp : DecoratedTanglePlot (fun t => decoratedTangle (a t))) :
    (strict (enterPhasedFiber F x)).arrowUnit (familyTransport s e a pp) =
      labelTransport s e (show ObjectFamily (constantFamily P (site x)) from ⟨_, pp⟩) :=
  (pathCylinder s e (site x)).rebase_transport ..

variable {S : PhasePair}

def constantPath (R : S.Reflection) (h : PhaseMode) {M : Manifold.Collars.CollaredPiece 2}
    (x : unitInterval → PhasedTangle (nil h M)) (pp : DecoratedTanglePlot
        (fun t => decoratedTangle (x t))) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso (R.diskAction.emptyBoundaryCategory h M) (x 0)
      (x 1) :=
  (says_familyTransport (S.isLocal h) ends x pp).iso

lemma constantPath_tone (R : S.Reflection) (x : unitInterval → PhasedTangle (nil h M)) (pp) :
    ofIso (constantPath R h x pp) = familyTransport (S.isLocal h) ends x pp :=
  (says_familyTransport ..).arrowUnit_iso

end Excision.Monodromy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.Monodromy
open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open Skein.SpatialAlgebra Skein.SpatialAlgebra.Index Skein.SpatialAlgebra.BinaryArrow
  Skein.EnhancedSewing Skein.PhasedTangle

variable {h : PhaseMode} {P Q : Topology.Prism} {ι : Type}
variable {d : ι → Color (allSignatures h) P} {c : Color (allSignatures h) P}

lemma eq_of_evaluate_placement [Finite ι] {m n : Operation d c} (u : m.used = n.used)
    (x : ∀ i, ObjectFamily (d i))
    (say : m.evaluate x = n.evaluate x)
    (spot : ∀ p i (r : i ∈ m.used) (s : i ∈ n.used), m.placement p r = n.placement p s) :
    m = n := by
  cases m; cases n; cases u
  congr 1
  refine OperationFamily.ext (fun p => Insertion.insertionSample_ext
      (funext fun i => spot p i.1 i.2 i.2)
    (fun i => (x i).get p) (congrArg (fun n => ObjectFamily.get n p) say)) (funext fun _ => funext fun _ => show ( _ : Unit) = _ from Subsingleton.elim ..)

lemma path_seed {b : Color (allSignatures h) P} {f g : Skein.SpatialAlgebra.Unary b c}
    (x : ObjectFamily b) (say : f.apply x = g.apply x) (spot : ∀ p, f.embedding p = g.embedding p) :
    f = g :=
  OperationFamily.ext (fun p => Insertion.insertionSample_ext (funext fun _ => spot p)
      (fun _ => x.get p)
    (congrArg (fun n => ObjectFamily.get n p) say)) (funext fun _ => funext fun _ => show ( _ : Unit) = _ from Subsingleton.elim ..)

variable {x : Index (allSignatures h)}

lemma projection_step (r : P ⟶ x.cell) (i : x.Pos) :
    x.step r ≫ projectComponent (x.pull r) i =
      projectComponent x i ≫ (singleton _).step r := by
  refine ext rfl (fun _ => ?_)
  rw [operations_step_comp, operations_comp_step]

  exact (Operation.pull_var ..).symm

lemma spot_volley (f : ∀ i, Skein.SpatialAlgebra.Unary (x.colors i) (x.colors i)) (i) :
    unaryTuple (x := x) f ≫ projectComponent x i = projectComponent x i ≫ (f i).toArrow := by
  refine ext rfl (fun j => ?_)
  rw [operations_comp, operations_comp]
  refine (Operation.var_sub i _ _).trans ?_
  refine Eq.trans ?_ ((f i).sub_atInput (u := (singleton (x.colors i)).colors) j _ _).symm
  change (f i).atInput x.colors i = (f i).post (Operation.var x.colors i)
  rw [← Unary.atInput_id, Unary.post_atInput, Unary.id_seq]

variable {b : Bool → Color (allSignatures h) P}

lemma total_pull (m : OperationFamily b c) (r : Q ⟶ P) :
    m.total.pull r = (m.pull r).total := by
  refine Operation.ext rfl ?_ ?_ ?_
  · intro p _ _ e
    exact congrArg (m.op (r p)).insertRaw (funext fun i =>
      e i (m.used_total.symm ▸ Set.mem_univ _) ((m.pull r).used_total.symm ▸ Set.mem_univ _))
  · intro p _ _ e
    exact congrArg (m.op (r p)).insert (funext fun i =>
      e i (m.used_total.symm ▸ Set.mem_univ _) ((m.pull r).used_total.symm ▸ Set.mem_univ _))
  · intro p i _ _
    rw [OperationFamily.leg_total]
    exact m.leg_total ..

lemma projection_pull (b : Bool → Color (allSignatures h) P) (r : Q ⟶ P) (i) :
    (inputVar b i).pull r = inputVar (fun j => (b j).pull r) i := by
  cases i <;> exact Operation.pull_var _ _ _

lemma binaryArrow_step (m : OperationFamily b c) (r : Q ⟶ P) :
    (binaryArrow b).step r ≫ arrow (m.pull r) = arrow m ≫ (singleton c).step r := by
  refine ext rfl (fun _ => ?_)
  rw [operations_step_comp, operations_comp_step]
  change binaryOp (m.pull r) = (binaryOp m).pull r
  rw [binaryOp, binaryOp, Operation.pull_sub, total_pull]
  simp only [projection_pull]

private abbrev bit (i : Fin 2) := i == 1

private lemma pin_uses (b : Bool → Color (allSignatures h) P) (i : Fin 2) :
    i ∈ (inputVar b (bit i)).used := by fin_cases i <;> rfl

private lemma pin_segment (b : Bool → Color (allSignatures h) P) (i : Fin 2) (p : P) :
    (inputVar b (bit i)).leg p (pin_uses b i) = .id _ _ := by fin_cases i <;> rfl

private lemma chord_used (m : OperationFamily b c) (i : Fin 2) : i ∈ (binaryOp m).used :=
  (used m).symm ▸ Set.mem_univ _

private lemma chord_segment (m : OperationFamily b c) (i : Fin 2) (p) :
    (binaryOp m).leg p (chord_used m i) = m.leg p (bit i) := by
  refine (Operation.leg_sub m.total (inputVar b) (BinaryArrow.disjointUses b) p
      (m.used_total.symm ▸ Set.mem_univ _) (pin_uses b i)).trans ?_
  rw [pin_segment, m.leg_total, Leg.id_seq]

private lemma chord_say (m : OperationFamily b c) (n : ObjectTuple (binaryArrow b)) :
    (binaryOp m).evaluate n = m.evaluate (both (n (0 : Fin 2)) (n (1 : Fin 2))) :=
  congrFun (actOnObjects_arrow m n) (0 : Fin 1)

private lemma binaryOp_sub_eq_post (m : OperationFamily b c)
    (f : ∀ i, Skein.SpatialAlgebra.Unary (b i) (b i))
    (g : Skein.SpatialAlgebra.Unary c c)
    (x : ∀ i, ObjectFamily (b i))
    (say : m.evaluate (fun i => (f i).apply (x i)) = g.apply (m.evaluate x))
    (spot : ∀ p i, ((f i).embedding p).comp ((m.op p).placements i) =
      ((m.op p).placements i).comp (g.embedding p)) :
    (binaryOp m).sub _ (unary_disjointUses (x := binaryArrow b) (fun i => f (bit i))) =
      g.post (binaryOp m) := by
  refine eq_of_evaluate_placement ?_ (fun i => x (bit i)) ?_ ?_
  · rw [Unary.used_post, used, Operation.used_sub]
    apply Set.eq_univ_of_forall
    intro i
    exact ⟨i, chord_used .., Unary.mem_atInput ..⟩
  ·

    have q (x : ∀ i, ObjectFamily (b i)) :
        (binaryOp m).evaluate (fun i => x (bit i)) = m.evaluate x :=
      (chord_say ..).trans (congrArg m.evaluate (funext (both rfl rfl)))
    exact (q (fun i => (f i).apply (x i))).trans
      (say.trans (congrArg g.apply (q x).symm))
  · intro p i _ _
    have hl := Operation.leg_sub (binaryOp m) _
      (unary_disjointUses (x := binaryArrow b) (fun i => f (bit i)))
      p (chord_used m i) (Unary.mem_atInput ..)
    have hr := g.leg_post _ p (chord_used m i)
    rw [chord_segment, Unary.leg_atInput] at hl
    rw [chord_segment] at hr
    exact (congrArg Leg.embedding hl).trans ((spot ..).trans (congrArg Leg.embedding hr).symm)

def pairEndo (f : ∀ i, Skein.SpatialAlgebra.Unary (b i) (b i)) : binaryArrow b ⟶ binaryArrow b :=
  unaryTuple (x := binaryArrow b) (fun i => f (bit i))

lemma bow_volley (m : OperationFamily b c)
    (f : ∀ i, Skein.SpatialAlgebra.Unary (b i) (b i))
    (g : Skein.SpatialAlgebra.Unary c c)
    (x : ∀ i, ObjectFamily (b i))
    (say : m.evaluate (fun i => (f i).apply (x i)) = g.apply (m.evaluate x))
    (spot : ∀ p i, ((f i).embedding p).comp ((m.op p).placements i) =
      ((m.op p).placements i).comp (g.embedding p)) :
    pairEndo f ≫ arrow m = arrow m ≫ g.toArrow := by
  refine ext rfl (fun i => ?_)
  refine (binaryOp_sub_eq_post m f g x say spot).trans ?_
  exact (g.sub_atInput (u := (singleton c).colors) i _ (Index.disjointUses (arrow m))).symm

end Excision.Monodromy

end

end OAI.Geometry.ExoticSphere

/-! ## Equivariant spans -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.Monodromy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG.MarkedDG OAI.CategoryTheory.DG.ArrowMonoid
  OAI.CategoryTheory.DG.ArrowUnit

attribute [local irreducible] CategoryTheory.BigradedDG.tensor CategoryTheory.BigradedDG.Cochain.coh

open Skein.SpatialAlgebra Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber ordinaryUnary

namespace CylinderLoop
variable {X Y Z : DGCat} {A : Cylinder X} {B : Cylinder Y} {C : Cylinder Z}
variable {s : CylinderLoop A} {t : CylinderLoop B} {u : CylinderLoop C}

structure Span (s : CylinderLoop A) (t : CylinderLoop B) (m : X.marked ⟶ Y.marked) where
  intermediate : DGCat
  cylinderData : Cylinder intermediate
  monodromy : CylinderLoop cylinderData
  l : intermediate ⟶ X
  r : intermediate ⟶ Y
  x : cylinderData.tube ⟶ A.tube
  y : cylinderData.tube ⟶ B.tube
  left : monodromy.Across s l x
  right : monodromy.Across t r y
  dk : DGCat.DKEquivalence l
  square : strict l ≫ m = strict r

variable {X' Y' : DGCat} {A' : Cylinder X'} {B' : Cylinder Y'}
variable {s' : CylinderLoop A'} {t' : CylinderLoop B'}
variable {m : X.marked ⟶ Y.marked} {m' : X'.marked ⟶ Y'.marked}

lemma Span.preserves_monodromy (brush : MoritaCancellation)
    (d : Span s t m)
    {w x z y}
    (left : s.Across s' w x)
    (right : t.Across t' z y)
    (h : DGCat.MoritaEquivalence w)
    (square : ∃ p, Comparison (strict w ≫ m') (m ≫ strict z) p) :
    s'.monodromy.Intertwines t'.monodromy m' := by
  apply transportIntertwines brush (d.left.comp left) (d.right.comp right)
    (WeakEq.comp (f := d.l) (g := w) d.dk.morita h)
  obtain ⟨p, v⟩ := square

  rw [strict_comp, strict_comp, ← d.square, assoc, assoc]
  exact ⟨_, v.pre _⟩

lemma Across.id (s : CylinderLoop A) : s.Across s (𝟙 _) (𝟙 _) :=
  ⟨(comp_id _).trans (id_comp _).symm, fun _ => (id_comp _).trans (comp_id _).symm,
    (comp_id _).trans (id_comp _).symm⟩

def Across.span {f g} (h : s.Across t f g) : Span s t (strict f) :=
  ⟨_, _, _, _, _, _, _, .id s, h, DGCat.dk_iso _, by rw [strict_id, id_comp]⟩

lemma Across.iso {f g} (h : s.Across t f g) [IsIso f] [IsIso g] :
    t.Across s (inv f) (inv g) where
  constantPath := by rw [IsIso.eq_inv_comp,← assoc,← h.constantPath,assoc,IsIso.hom_inv_id,comp_id]
  eval i := by rw [IsIso.inv_comp_eq,← assoc,h.eval,assoc,IsIso.hom_inv_id,comp_id]
  endomorphism := by rw [IsIso.eq_inv_comp,← assoc,← h.endomorphism,assoc,IsIso.hom_inv_id,comp_id]

/-- Transport a span along two isos. -/
def Span.pull (d : Span s t m)
    {w : X' ⟶ X} {z : Y' ⟶ Y} [IsIso w] [IsIso z]
    {x : A'.tube ⟶ A.tube} {y : B'.tube ⟶ B.tube}
    [IsIso x] [IsIso y]
    (left : s'.Across s w x)
    (right : t'.Across t z y)
    (square : m' ≫ strict z = strict w ≫ m) :
    Span s' t' m' where
  intermediate := d.intermediate
  cylinderData := d.cylinderData
  monodromy := d.monodromy
  l := d.l ≫ inv w

  r := d.r ≫ inv z
  x := _
  y := _
  left := d.left.comp left.iso
  right := d.right.comp right.iso
  dk := by
    rw [← dk_strict, strict_comp]
    exact ((dk_strict _).mpr d.dk).comp ((dk_strict _).mpr (DGCat.dk_iso _))
  square := by
    rw [← cancel_mono (Q.map z)]
    change (_ ≫ _) ≫ strict z = _ ≫ strict z
    rw [assoc, square, ← assoc, ← strict_comp, ← strict_comp,
      assoc, IsIso.inv_hom_id, comp_id, assoc, IsIso.inv_hom_id, comp_id, d.square]

end CylinderLoop

/-! ## Orbit loops in spatial diagrams -/

open Skein.SpatialAlgebra.BinaryArrow Skein.SpatialAlgebra.Index

variable {h : PhaseMode} {P : Topology.Prism} {e : Bool → P}
variable {M N : Manifold.Collars.CollaredPiece 2} {a : Background h M} {b : Background h N}
variable {F : GlobalDiagram h} (s : IsLocal F)

def endpoint (e : Bool → P) (i) := Topology.Prism.const Topology.Prism.unit (e i)

def terminalMap (P : Topology.Prism) := Topology.Prism.const P Topology.Prism.unit.point

structure Loop (e : Bool → P) (a : Background h M) where
  path : Skein.SpatialAlgebra.Unary (constantFamily P a) (constantFamily P a)
  endpoint_eq_id i : Unary.pull path (endpoint e i) = Unary.id _

def Loop.pathLoop (b : Loop e a) : CylinderLoop (pathCylinder s e a) where
  endomorphism := fiberUnary F b.path
  fixesEnds i := by
    change _ ≫ sample F _ _ = sample F _ _
    erw [← cancel_mono (toVertexFiber F a), assoc, sample_enter F (constantFamily P a) (e i),
      fiberUnary_pull]
    erw [b.endpoint_eq_id i, fiberUnary_id, comp_id]

lemma slide_unary {p : Loop e a} {q : Loop e b} (f : Skein.PhasedTangle.Unary a b)
    (ho : p.path.seq (constantFamilyOperationFamily P f) = Unary.seq
        (constantFamilyOperationFamily P f) q.path) :
    (p.pathLoop s).Across (q.pathLoop s) (push F f) (fiberUnary F
        (constantFamilyOperationFamily P f)) :=
  ⟨(push_extendConstant ..).symm,
    fun i => (sample_push (f := constantFamilyOperationFamily P f) F (e i)).symm,
    (fiberUnary_seq ..).symm.trans ((congrArg (fiberUnary F) ho).trans (fiberUnary_seq ..))⟩

namespace ActiveMaps
variable {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} (d : ∀ i, Background h (L i))

def indices (P : Topology.Prism) : Index (allSignatures h) :=
  atCell ⟨n, fun i => constantFamily P (d i)⟩

abbrev value (F : GlobalDiagram h) (P) := (HasObjectLabels.labelledDiagram F).obj (indices d P)

abbrev pullback (F : GlobalDiagram h) {Q : Topology.Prism} (r : Q ⟶ P) :
    value d F P ⟶ value d F Q :=
  (HasObjectLabels.labelledDiagram F).map ((indices d P).active_step r)

lemma map_congr {J Z : Type*} [Category* J] [Category* Z] [HasProjections J]
    [MonoidalCategory Z] [SymmetricCategory Z] (F : SplitDiagram J Z)
    {x y} {f g : x ⟶ y} {a : Active f} {b : Active g} (h : f = g) :
    F.map a = F.map b := by cases h; rfl

lemma map_square {J Z : Type*} [Category* J] [Category* Z] [HasProjections J]
    [MonoidalCategory Z] [SymmetricCategory Z] (F : SplitDiagram J Z)
    {x y z w : J} {f : x ⟶ y} {g : y ⟶ z} {l : x ⟶ w} {k : w ⟶ z}
    {af : Active f} {ag : Active g} {al : Active l} {ak : Active k}
    (e : f ≫ g = l ≫ k) :
    F.map af ≫ F.map ag = F.map al ≫ F.map ak := by
  rw [← F.map_comp, ← F.map_comp]
  exact map_congr F e

def cylinder (e : Bool → P) : Cylinder (value d F Topology.Prism.unit) where
  tube := value d F P
  constantPath := pullback d F (terminalMap P)
  eval i := pullback d F (endpoint e i)
  eval_constant i := by
    unfold pullback
    rw [← SplitDiagram.map_comp, ← SplitDiagram.map_id]
    refine map_congr _ ((step_comp (indices d Topology.Prism.unit) (terminalMap P)
          (endpoint e i)).symm.trans ?_)
    have a : endpoint e i ≫ terminalMap P = 𝟙 _ :=
      Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..
    let step : (Topology.Prism.unit ⟶ Topology.Prism.unit) →
        (indices d Topology.Prism.unit ⟶ indices d Topology.Prism.unit) := (indices d Topology.Prism.unit).step
    exact congrArg step a
  dk := s.labelledDiagram.prismLocal _ _

abbrev combinedLoop (f : ∀ i, Loop e (d i)) : indices d P ⟶ indices d P :=
  unaryTuple (x := indices d P) (fun i => (f i).path)

def inducedLoop (f : ∀ i, Loop e (d i)) : CylinderLoop (cylinder s d e) where
  endomorphism := (HasObjectLabels.labelledDiagram F).map (show Active (combinedLoop d f) from active_unaryTuple _)
  fixesEnds i := by
    change _ ≫ pullback _ _ _ = pullback _ _ _
    unfold pullback
    rw [← SplitDiagram.map_comp]
    apply map_congr

    refine (unaryTuple_step (x := indices d P) _ (endpoint e i)).trans ?_
    let pulse : (∀ j, Skein.SpatialAlgebra.Unary (vertex (d j)) (vertex (d j))) →
        (indices d P ⟶ indices d Topology.Prism.unit) := fun g =>
      (indices d P).step (endpoint e i) ≫ unaryTuple (x := indices d Topology.Prism.unit) g
    have c : pulse (fun _ => Unary.id _) = (indices d P).step (endpoint e i) := by
      unfold pulse
      erw [unaryTuple_id, comp_id]
    exact (congrArg pulse (funext fun j => (f j).endpoint_eq_id i)).trans c

abbrev unaryIndex (u : Background h M) := fun _ : Fin 1 => u

abbrev binaryIndex {W : Bool → Manifold.Collars.CollaredPiece 2} (u : ∀ i, Background h (W i)) :=
  fun i : Fin 2 => u (i == (1 : Fin 2))

abbrev unaryLoop (p : Loop e a) := inducedLoop s (unaryIndex a) (fun _ => p)

lemma unary_comparison (p : Loop e a) : (p.pathLoop s).Across (unaryLoop s p)
    (toVertexFiber F a ≫ enterFiber F _)
    (enterFiber F (constantFamily P a)) where
  constantPath := by
    refine (assoc ..).trans ?_
    erw [fiberPull_enter, assoc]
    rfl
  eval i := by
    erw [← assoc, sample_enter, fiberPull_enter]
  endomorphism := fiberUnary_enter ..

variable {W : Bool → Manifold.Collars.CollaredPiece 2} {d' : ∀ i, Background h (W i)}
variable (p : ∀ i, Loop e (d' i)) (q : Loop e a) (m : Insertion d' a)

abbrev binaryLoop := inducedLoop s (binaryIndex d') (fun i => p (i == (1 : Fin 2)))

abbrev split (F : GlobalDiagram h) (u : ∀ i, Background h (W i)) (P) :=
  (HasObjectLabels.labelledDiagram F).split (cuts (fun i => constantFamily P (u i)))

attribute [local irreducible] HasObjectLabels.labelledDiagram
lemma binary_comparison :
    (binaryLoop s p).Across ((unaryLoop s (p false)).pair (unaryLoop s (p true)))
    (ActiveMaps.split F d' Topology.Prism.unit) (ActiveMaps.split F d' P) where
  constantPath := by
    have h := (HasObjectLabels.labelledDiagram F).natural
      (cuts (fun i => vertex (d' i))) (cuts (fun i => constantFamily P (d' i)))
      (active_step _ (terminalMap P)) (active_step _ (terminalMap P)) (active_step _ (terminalMap P))
      (projection_step (x := binaryArrow (fun i => vertex (d' i))) (terminalMap P) (0 : Fin 2)) (projection_step (x := binaryArrow (fun i => vertex (d' i))) (terminalMap P) (1 : Fin 2))
    exact h
  eval i := by
    have h := ( (HasObjectLabels.labelledDiagram F).natural
      (cuts (fun i => constantFamily P (d' i))) (cuts (fun i => vertex (d' i)))
      (active_step _ (endpoint e i)) (active_step _ (endpoint e i)) (active_step _ (endpoint e i))
      (projection_step (x := binaryArrow (fun i => constantFamily P (d' i))) (endpoint e i) (0 : Fin 2)) (projection_step (x := binaryArrow (fun i => constantFamily P (d' i))) (endpoint e i) (1 : Fin 2))).symm
    exact h
  endomorphism := by
    have h := (HasObjectLabels.labelledDiagram F).natural
      (cuts (fun i => constantFamily P (d' i))) (cuts (fun i => constantFamily P (d' i)))
      (active_unaryTuple (x := binaryArrow (fun i => constantFamily P (d' i))) (fun (i : Fin 2) => (p (i == (1 : Fin 2))).path))
      (Unary.active_toArrow (p false).path) (Unary.active_toArrow (p true).path)
      (spot_volley (x := binaryArrow (fun i => constantFamily P (d' i))) (fun (i : Fin 2) => (p (i == (1 : Fin 2))).path) (0 : Fin 2)) (spot_volley (x := binaryArrow (fun i => constantFamily P (d' i))) (fun (i : Fin 2) => (p (i == (1 : Fin 2))).path) (1 : Fin 2))
    exact h

def BinaryCompatibility : Prop :=
  pairEndo (fun i => (p i).path) ≫ arrow (constantFamilyOperationFamily P m) =
    arrow (constantFamilyOperationFamily P m) ≫ q.path.toArrow

abbrev act (F : GlobalDiagram h) {Q : Topology.Prism} (m : Insertion d' a) :=
  (HasObjectLabels.labelledDiagram F).map (active (constantFamilyOperationFamily Q m))

lemma respectsBinary (h₀ : BinaryCompatibility p q m) :
    (binaryLoop s p).Across (unaryLoop s q)
      (act F (Q := Topology.Prism.unit) m) (act F (Q := P) m) where
  constantPath := by
    unfold act
    change pullback _ _ _ ≫ _ = _ ≫ pullback _ _ _
    exact map_square _ (binaryArrow_step (binaryAtVertex m) (terminalMap P))
  eval i := by
    unfold act
    change _ ≫ pullback _ _ _ = pullback _ _ _ ≫ _
    exact map_square _ (binaryArrow_step (constantFamilyOperationFamily P m) (endpoint e i)).symm
  endomorphism := by
    unfold act
    dsimp only [binaryLoop, inducedLoop, unaryLoop]
    exact map_square _ h₀

def binarySquare (h₀ : BinaryCompatibility p q m) :
    ((unaryLoop s (p false)).pair (unaryLoop s (p true))).Span (unaryLoop s q)
      (s.labeledPair (binaryAtVertex m)) where
  intermediate := _
  cylinderData := _
  monodromy := binaryLoop s p
  l := _
  r := _
  x := _
  y := _
  left := binary_comparison s p
  right := respectsBinary s p q m h₀
  dk := s.labelledDiagram.segal _
  square := s.labeledPair_pre (binaryAtVertex m)

private lemma square :
    s.pair m ≫ strict (toVertexFiber F a ≫ enterFiber F _) =
      strict ((toVertexFiber F (d' false) ≫ enterFiber F _) ⊗ₘ
        (toVertexFiber F (d' true) ≫ enterFiber F _)) ≫ s.labeledPair (binaryAtVertex m) := by
  rw [strict_tensor, strict_comp, strict_comp, strict_comp]
  rw [← assoc, s.pair_enter, assoc, s.fiberPair_enter, ← assoc, tensorHom_comp_tensorHom]

def binarySpan (h₀ : BinaryCompatibility p q m) :
    (((p false).pathLoop s).pair ((p true).pathLoop s)).Span (q.pathLoop s)
      (s.pair m) :=
  (binarySquare s p q m h₀).pull
    ((unary_comparison s (p false)).tensor (unary_comparison s (p true)))
    (unary_comparison s q)
    (square s m)

end ActiveMaps

variable {x y z : PhasedSite h}

def Loop.chamberLoop (p : Loop e (site x)) :
    CylinderLoop (chamberCylinder s e x) :=
  (p.pathLoop s).rebase (enterPhasedFiber F x)

lemma local_to_active (p : Loop e (site x)) :
    (p.chamberLoop s).Across (p.pathLoop s) (enterPhasedFiber F x) (𝟙 _) :=
  (p.pathLoop s).slide_back _

variable {S : PhasePair} (R : S.Reflection)

def unarySpan (p : Loop e (site x)) (q : Loop e (site y)) (f : UnaryOp x y)
    (ho : p.path.seq (constantFamilyOperationFamily P (Skein.PhasedTangle.phasedUnary f)) =
      Unary.seq (constantFamilyOperationFamily P (Skein.PhasedTangle.phasedUnary f)) q.path) :
    (p.chamberLoop (S.isLocal h)).Span (q.chamberLoop (S.isLocal h))
      (R.diskAction.one f).markedMap :=
  (slide_unary (S.isLocal h) (Skein.PhasedTangle.phasedUnary f) ho).span.pull
    (local_to_active (S.isLocal h) p) (local_to_active (S.isLocal h) q) (by
      rw [R.diskAction_unary_markedMap, ← strict_comp, phasedUnary_enter, strict_comp])

def span_two (p : ∀ i, Loop e (site (pairAt x y i))) (q : Loop e (site z))
    (m : BinaryOp x y z)
    (ho : ActiveMaps.BinaryCompatibility p q (phasedBinary m)) :
    (((p false).chamberLoop (S.isLocal h)).pair ((p true).chamberLoop (S.isLocal h))).Span
      (q.chamberLoop (S.isLocal h)) (R.diskAction.binaryOp m).markedMap :=
  (ActiveMaps.binarySpan (S.isLocal h) p q (phasedBinary m) ho).pull
    ((local_to_active (S.isLocal h) (p false)).tensor (local_to_active (S.isLocal h) (p true)))
    (local_to_active (S.isLocal h) q)
    (by rw [R.diskAction_binary_markedMap, strict_tensor]; exact (S.isLocal h).phasedBinary_enter m)

end Excision.Monodromy

end

end OAI.Geometry.ExoticSphere
