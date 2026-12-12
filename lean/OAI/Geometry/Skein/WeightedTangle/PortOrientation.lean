import OAI.Geometry.Skein.SpatialAlgebra.Reflection
import OAI.Geometry.Skein.WeightedTangle.DecoratedOperations
import OAI.Geometry.Skein.WeightedTangle.PortAction.Renaming
import OAI.Geometry.Skein.WeightedTangle.Reweighting

/-!
Choosing orientations on the ports defines a reweighting of partial and decorated operations
compatible with reversal.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra.InverseReflection

structure OrientationChoice where
  orientation : SpatialAlgebra.InverseReflection.OrientationChoice
  orientation_ok : orientation = givenOrientation
  toggle : Bool → Bool
  toggle_ok : toggle = id

namespace OrientationChoice

def standard : OrientationChoice := ⟨_, rfl, _, rfl⟩

def doubleReflection : OrientationChoice :=
  ⟨twiceReversed, twiceReversed_eq, fun b => !(!b), funext Bool.not_not⟩

lemma eq (r : WeightedTangle.OrientationChoice) : r = standard := by
  obtain ⟨_, rfl, _, rfl⟩ := r; rfl

variable (r : WeightedTangle.OrientationChoice)

abbrev chamber := reorient r.orientation

def port (u : Port M) : Port (r.chamber M) :=
  ⟨u.weight, u.ne, u.chart, r.toggle u.out, by rw [r.eq]; exact u.pos⟩

def site (s : WeightedTangle.Site M) : WeightedTangle.Site (r.chamber M) where
  boundary := background r.orientation s.boundary
  fiber c := background r.orientation (s.fiber c)
  mergesWeights := s.mergesWeights
  count := s.count
  port i := r.port (s.port i)
  injective_center := s.injective_center
  marked := s.marked
  covers := s.covers
  realizable := by rw [r.eq]; exact s.realizable

variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}

def coloredOp (A : ColoredOp t s) : ColoredOp (fun i => r.site (t i)) (r.site s) where
  placements i := place r.orientation r.orientation_ok (A.placements i)
  fiber c := op r.orientation r.orientation_ok (A.fiber c)
  placements_eq c := by rw [r.eq]; exact A.placements_eq c
  profile := A.profile
  out c _ := A.out c _
  finiteWeights := A.finiteWeights
  nondegenerateInputs := A.nondegenerateInputs

def admissibleOp (A : AdmissibleOp t s) : AdmissibleOp (fun i => r.site (t i)) (r.site s) :=
  ⟨r.coloredOp A.toColoredOp, by rw [r.eq]; exact A.clear⟩

def regularOp (A : RegularOp t s) : RegularOp (fun i => r.site (t i)) (r.site s) :=
  ⟨r.admissibleOp A.toAdmissibleOp, A.disjointWeights⟩

lemma regularOp_doubleReflection (A : RegularOp t s) :
    doubleReflection.regularOp A = A.minus.minus := rfl

end OrientationChoice

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace EnumeratedSiteFamily

def minus (s : EnumeratedSiteFamily M P) : EnumeratedSiteFamily M.neg P where
  s p := (s.s p).minus
  plot := s.plot.minus
  n := s.n
  weight := s.weight
  side n := !(s.side n)
  count := s.count
  data i p := ⟨(s.data i p).1, congrArg Bool.not (s.data i p).2⟩

lemma shape_minus (s : EnumeratedSiteFamily M P) : s.minus.shape = s.shape.mirror := by
  refine PortShape.ext rfl rfl (funext fun n => ?_)
  by_cases h : n < s.n <;> simp [shape, PortShape.site, PortShape.mirror, minus, h]

def orientationChoice (s : EnumeratedSiteFamily M P) (r : OrientationChoice) :
    EnumeratedSiteFamily (r.chamber M) P where
  s p := r.site (s.s p)
  plot := by rw [r.eq]; exact s.plot
  n := s.n
  weight := s.weight
  side n := r.toggle (s.side n)
  count := s.count
  data i p := ⟨(s.data i p).1, congrArg _ (s.data i p).2⟩

end EnumeratedSiteFamily

variable {K : ChamberFamily}

def IndexedSite.minus (x : IndexedSite (ChamberFamily.inputPoints K) P) :
    IndexedSite (ChamberFamily.inputPoints K) P :=
  ⟨K.neg x.key, x.interior.minus⟩

def IndexedSite.orientationChoice (x : IndexedSite (ChamberFamily.inputPoints K) P)
    (r : OrientationChoice) :
    IndexedSite (ChamberFamily.inputPoints K) P :=
  ⟨K.turn r.orientation x.key, x.interior.orientationChoice r⟩

lemma IndexedSite.minus_minus (x : IndexedSite (ChamberFamily.inputPoints K) P) :
    x.minus.minus = x :=
  congrArg x.orientationChoice OrientationChoice.doubleReflection.eq

namespace PartialOp
variable {x : ∀ i, EnumeratedSiteFamily (L i) P} {s : EnumeratedSiteFamily M P}

def minus (A : PartialOp x s) : PartialOp (fun i => (x i).minus) s.minus where
  dom := A.dom
  admissibleOp p := (A.admissibleOp p).minus
  plot := A.plot.minus
  finiteNonzeroFibers := A.finiteNonzeroFibers

def orientationChoice (A : PartialOp x s) (r : OrientationChoice) :
    PartialOp (fun i => (x i).orientationChoice r) (s.orientationChoice r) where
  dom := A.dom
  admissibleOp p := r.regularOp (A.admissibleOp p)
  plot := by rw [r.eq]; exact A.plot
  finiteNonzeroFibers := A.finiteNonzeroFibers

lemma eq_of_admissibleOp {A B : PartialOp x s} (d : A.dom = B.dom)
    (h : ∀ p, HEq (A.admissibleOp p) (B.admissibleOp p)) : A = B := by
  cases A; cases B; cases d
  cases funext (fun p => eq_of_heq (h p))
  rfl

lemma minus_minus (A : PartialOp x s) : HEq A.minus.minus A :=
  by
    have h : HEq (A.orientationChoice OrientationChoice.doubleReflection) A := by rw [OrientationChoice.doubleReflection.eq]; rfl
    have e : A.minus.minus = A.orientationChoice OrientationChoice.doubleReflection :=
      eq_of_admissibleOp rfl fun p => heq_of_eq (OrientationChoice.regularOp_doubleReflection (A.admissibleOp p)).symm
    rw [e]; exact h

lemma minus_var (i : I) :
    (var x i).minus = var (fun j => (x j).minus) i :=
  eq_of_admissibleOp rfl fun _ => heq_of_eq (RegularOp.minus_var (I := ({i} : Set I)) _ _)

variable [Finite I]

lemma minus_sub {J : Type} [Finite J] {R : J → Manifold.Collars.CollaredPiece 2}
    {y : ∀ j, EnumeratedSiteFamily (R j) P}
    (A : PartialOp x s) (B : ∀ i, PartialOp y (x i)) (h) :
    (A.sub B h).minus = A.minus.sub (fun i => (B i).minus) h :=
  eq_of_admissibleOp rfl fun p => heq_of_eq (RegularOp.minus_graft (A.admissibleOp p) _ _ _)

lemma operationFamily_minus (A : PartialOp x s) :
    A.minus.operationFamily = A.operationFamily.minus :=
  congrArg (SpatialAlgebra.Operation.mk A.dom)
    (SpatialAlgebra.OperationFamily.ext (fun p => RegularOp.minus_pack (A.admissibleOp p)) rfl)

def UsedPort.minus {A : PartialOp x s} (a : A.UsedPort) : A.minus.UsedPort := ⟨a.arm, a.n⟩

lemma outline_minus (A : PartialOp x s) :
    A.minus.outline = A.outline.mirror := by
  have v := A.minus.valid_outline
  simp only [EnumeratedSiteFamily.shape_minus] at v
  refine Eq.symm (Wiring.Valid.ext_lines A.valid_outline.mirror v rfl ?_)
  intro t l e
  obtain ⟨_, w, rfl⟩ := Wiring.mirror_line.mp e
  induction w using lines with
  | loose a n k =>
    exact (show a.minus.ConnectsToOutput n from k).line
  | past n h =>
    exact (v.past h).symm
  | knot a b k _ hb =>
    have km : a.minus.Joins b.minus :=
      fun p => ⟨fun e => (k p).1 ((Function.LeftInverse.injective Bool.not_not) e), (k p).2⟩
    exact km.symm.joinsInputs (congrArg Bool.not hb)

end PartialOp

variable (K)

private def negativeChamberMap :
    ChamberMap (ChamberFamily.inputPoints K) (ChamberFamily.inputPoints K) where
  key := K.neg
  enumeratedSiteFamily := EnumeratedSiteFamily.minus
  partialOp := PartialOp.minus

private lemma validNegative : (negativeChamberMap K).Valid where
  natural _ _ := rfl
  support _ := rfl
  var := PartialOp.minus_var
  sub A B h _ := PartialOp.minus_sub A B h
  pull _ _ := HEq.rfl

def indexedSitePresheafMinus :
    IndexedSubstitution.Map (IndexedSitePresheaf (ChamberFamily.inputPoints K))
      (IndexedSitePresheaf (ChamberFamily.inputPoints K)) (𝟭 _) :=
  (validNegative K).toScript

lemma indexedSitePresheaf_raw_sq (i : Topology.Prismᵒᵖ) :
    ((indexedSitePresheafMinus K).map i).raw ⋙ ((indexedSitePresheafMinus K).map i).raw = 𝟭 _ :=
  by
    apply SubstitutionMap.square_raw _ IndexedSite.minus_minus
    intro _ _ A
    have h := PartialOp.minus_minus A
    exact h

def indexedSitePresheafFlop :
    CutInvolution (TotalContext (IndexedSitePresheaf (ChamberFamily.inputPoints K))) where
  swap := (indexedSitePresheafMinus K).totalMap
  preservesCuts := (indexedSitePresheafMinus K).strictOnSlots.preservesSlots.toPreservesCuts
  sq := (indexedSitePresheafMinus K).change.square_totalMap (indexedSitePresheaf_raw_sq K)

lemma project_minus :
    (project (ChamberFamily.inputPoints K)).totalMap ⋙ SpatialAlgebra.minus .bare =
      (indexedSitePresheafMinus K).totalMap ⋙ (project (ChamberFamily.inputPoints K)).totalMap := by
  unfold SpatialAlgebra.minus
  rw [← IndexedSubstitution.Map.totalMap_comp, ← IndexedSubstitution.Map.totalMap_comp]
  exact IndexedSubstitution.Map.totalMap_eq_of_term (fun _ _ => rfl)
    (fun _ _ _ A => heq_of_eq (PartialOp.operationFamily_minus A).symm)

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section
set_option Elab.async false

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable (r t : Reweighting)

namespace EnumeratedSiteFamily

def reweighting (s : EnumeratedSiteFamily M P) : EnumeratedSiteFamily M P where
  s p := r.site (s.s p)
  plot := r.site_plot s.plot
  n := s.n
  weight i := r (s.weight i)
  side := s.side
  count := s.count
  data i p := ⟨congrArg r (s.data i p).1, (s.data i p).2⟩

lemma reweighting_then (s : EnumeratedSiteFamily M P) :
    (s.reweighting r).reweighting t = s.reweighting (r.compose t) :=
  ext _ _ (funext fun _ => r.site_then t _)

lemma reweighting_minus (s : EnumeratedSiteFamily M P) :
    s.minus.reweighting r = (s.reweighting r).minus :=
  ext _ _ (funext fun _ => r.site_minus _)

end EnumeratedSiteFamily

lemma FiniteNonzeroFibers.reweighting [Finite I] {s : WeightedTangle.Site M}
    {x : ∀ i, WeightedTangle.Site (L i)} (A : RegularOp x s)
    (h : FiniteNonzeroFibers A.toColoredOp) :
    FiniteNonzeroFibers (r.regularOp A).toColoredOp := by
  have u : (support A.profile \ {0}).Finite :=
    (show (_root_.Function.support A.profile).Finite from A.finiteWeights).sdiff
  intro b hb
  rw [r.regularOp_w]
  refine (u.biUnion (t := fun c => _root_.Function.support (A.profile c))
      (fun c hc => h c hc.2)).subset ?_
  intro y hy
  obtain ⟨c, rfl, n⟩ := Reweighting.pushforward_obtain hy
  exact mem_biUnion (x := c) ⟨fun e => n (congrFun e _), fun e => hb ((r.zero _).mpr e)⟩ n

namespace PartialOp
variable [Finite I] {x : ∀ i, EnumeratedSiteFamily (L i) P} {s : EnumeratedSiteFamily M P}

def reweighting (A : PartialOp x s) :
    PartialOp (fun i => (x i).reweighting r) (s.reweighting r) where
  dom := A.dom
  admissibleOp p := r.regularOp (A.admissibleOp p)
  plot := r.regularOp_plot A.plot
  finiteNonzeroFibers p := (A.finiteNonzeroFibers p).reweighting r _

lemma reweighting_var (i : I) :
    (var x i).reweighting r = var (fun j => (x j).reweighting r) i :=
  eq_of_admissibleOp rfl fun _ => heq_of_eq (r.regularOp_var (I := ({i} : Set I)) _ _)

omit [Finite I] in
theorem bareOperation_ext {u : I → SpatialAlgebra.Color (SpatialAlgebra.allSignatures .bare) P} {c}
    (a b : SpatialAlgebra.Operation u c) (e : a.used = b.used) (h : ∀ p, HEq (a.op p) (b.op p)) :
      a = b := by
  cases a; cases b; cases e
  exact congrArg (SpatialAlgebra.Operation.mk _)
    (SpatialAlgebra.OperationFamily.ext (fun p => eq_of_heq (h p)) (by funext _ _; rfl))

lemma operationFamily_reweighting (A : PartialOp x s) :
    (A.reweighting r).operationFamily = A.operationFamily :=
  bareOperation_ext _ _ rfl (fun p => heq_of_eq (r.pack (A.admissibleOp p)))

omit [Finite I] in
lemma heq_of_admissibleOp {x' : ∀ i, EnumeratedSiteFamily (L i) P} {s' : EnumeratedSiteFamily M P}
    (A : PartialOp x s) (B : PartialOp x' s')
    (e : ∀ i, x i = x' i) (g : s = s') (d : A.dom = B.dom)
    (h : ∀ p, HEq (A.admissibleOp p) (B.admissibleOp p)) : HEq A B := by
  cases g; cases funext e
  exact heq_of_eq (eq_of_admissibleOp d h)

lemma reweighting_then (A : PartialOp x s) :
    HEq ((A.reweighting r).reweighting t) (A.reweighting (r.compose t)) :=
  heq_of_admissibleOp _ _ (fun _ => EnumeratedSiteFamily.reweighting_then ..)
    (EnumeratedSiteFamily.reweighting_then ..)
    rfl (fun p => r.regularOp_then t (A.admissibleOp p))

lemma reweighting_minus (A : PartialOp x s) :
    HEq (A.minus.reweighting r) (A.reweighting r).minus :=
  heq_of_admissibleOp _ _ (fun _ => EnumeratedSiteFamily.reweighting_minus ..)
    (EnumeratedSiteFamily.reweighting_minus ..)
    rfl (fun p => r.regularOp_minus (A.admissibleOp p))

lemma reweighting_sub {J : Type} [Finite J] {R : J → Manifold.Collars.CollaredPiece 2}
    {y : ∀ j, EnumeratedSiteFamily (R j) P}
    (A : PartialOp x s) (B : ∀ i, PartialOp y (x i)) (h) :
    (A.sub B h).reweighting r = (A.reweighting r).sub (fun i => (B i).reweighting r) h :=
  eq_of_admissibleOp rfl (fun p => heq_of_eq (r.regularOp_graft (A.admissibleOp p) _ _ _))

lemma pull_reweighting (A : PartialOp x s) (f : Q ⟶ P) :
    (A.reweighting r).pull f = (A.pull f).reweighting r := rfl

def UsedPort.reweighting {A : PartialOp x s} (a : A.UsedPort) :
    (A.reweighting r).UsedPort := ⟨a.arm, a.n⟩

lemma outline_reweighting (A : PartialOp x s) :
    (A.reweighting r).outline = A.outline := by
  have v := (A.reweighting r).valid_outline
  refine Eq.symm (Wiring.Valid.ext_lines A.valid_outline v rfl ?_)
  intro t l e
  induction e using lines with
  | loose a n k =>
    exact (show (a.reweighting r).ConnectsToOutput n from k).line
  | past n h =>
    exact (v.past h).symm
  | knot a b k ha =>
    exact (show (a.reweighting r).Joins (b.reweighting r) from k).joinsInputs ha

end PartialOp

variable {K : ChamberFamily}

namespace IndexedSite

def reweighting (x : IndexedSite K P) : IndexedSite K P :=
  ⟨x.key, x.interior.reweighting r⟩

lemma reweighting_then (x : IndexedSite K P) :
    (x.reweighting r).reweighting t = x.reweighting (r.compose t) :=
  congrArg (mk x.key) (EnumeratedSiteFamily.reweighting_then ..)

lemma reweighting_minus (x : IndexedSite (ChamberFamily.inputPoints K) P) :
    x.minus.reweighting r = (x.reweighting r).minus :=
  congrArg (mk x.minus.key) (EnumeratedSiteFamily.reweighting_minus ..)

end IndexedSite

variable (K)

private def reweightChambers : ChamberMap K K where
  key := id
  enumeratedSiteFamily := EnumeratedSiteFamily.reweighting r
  partialOp := PartialOp.reweighting r

private lemma reweightChambers_valid : (reweightChambers r K).Valid where
  natural _ _ := rfl
  support _ := rfl
  var := PartialOp.reweighting_var r
  sub A B h _ := PartialOp.reweighting_sub r A B h
  pull A f := heq_of_eq (PartialOp.pull_reweighting r A f).symm

def reweight : IndexedSubstitution.Map (IndexedSitePresheaf K) (IndexedSitePresheaf K) (𝟭 _) :=
  (reweightChambers_valid r K).toScript

lemma reweight_raw_then (i : Topology.Prismᵒᵖ) :
    ((reweight r K).map i).raw ⋙ ((reweight t K).map i).raw =
      ((reweight (r.compose t) K).map i).raw := by
  rw [← SubstitutionMap.raw_comp]
  apply SubstitutionMap.raw_eq_of_term (IndexedSite.reweighting_then r t)
  intro x s A
  have e := PartialOp.reweighting_then r t A
  exact e

lemma reweight_raw_minus (i : Topology.Prismᵒᵖ) :
    ((indexedSitePresheafMinus K).map i).raw ⋙ ((reweight r (ChamberFamily.inputPoints K)).map
        i).raw =
      ((reweight r (ChamberFamily.inputPoints K)).map i).raw ⋙
        ((indexedSitePresheafMinus K).map i).raw := by
  rw [← SubstitutionMap.raw_comp, ← SubstitutionMap.raw_comp]
  apply SubstitutionMap.raw_eq_of_term (IndexedSite.reweighting_minus r)
  intro x s A
  have e := PartialOp.reweighting_minus r A
  exact e

lemma reweight_then : (reweight r K).totalMap ⋙ (reweight t K).totalMap =
    (reweight (r.compose t) K).totalMap := by
  rw [← IndexedSubstitution.Map.totalMap_comp]
  exact IndexedCat.Change.totalMap_eq_of_fiberMap (reweight_raw_then r t K)

lemma reweight_minus :
    (indexedSitePresheafMinus K).totalMap ⋙ (reweight r (ChamberFamily.inputPoints K)).totalMap =
      (reweight r (ChamberFamily.inputPoints K)).totalMap ⋙
        (indexedSitePresheafMinus K).totalMap := by
  rw [← IndexedSubstitution.Map.totalMap_comp, ← IndexedSubstitution.Map.totalMap_comp]
  exact IndexedCat.Change.totalMap_eq_of_fiberMap (reweight_raw_minus r K)

lemma ChamberMap.Valid.project {T : ChamberFamily} {d : ChamberMap K T}
    (v : d.Valid)
    (color : ∀ {P} {i : K.Index} (s : EnumeratedSiteFamily (K.chamber i) P),
      (d.enumeratedSiteFamily s).showColor = s.showColor)
    (notes : ∀ {P} {i : K.Index} {s : EnumeratedSiteFamily (K.chamber i) P}
      {I : Type} [Finite I]
      {j : I → K.Index} {x : ∀ a, EnumeratedSiteFamily (K.chamber (j a)) P}
      (A : PartialOp x s), HEq (d.partialOp A).operationFamily A.operationFamily) :
    v.toScript.totalMap ⋙ (project T).totalMap = (project K).totalMap := by
  rw [← IndexedSubstitution.Map.totalMap_comp]
  exact IndexedSubstitution.Map.totalMap_eq_of_term (fun _ c => color c.interior)
    (fun _ _ _ => notes)

lemma EnumeratedSiteFamily.reweighting_showColor (s : EnumeratedSiteFamily M P) :
    (s.reweighting r).showColor = s.showColor := rfl

lemma project_reweight : (reweight r K).totalMap ⋙ (project K).totalMap = (project K).totalMap := by
  apply ChamberMap.Valid.project K (reweightChambers_valid r K)
  · exact EnumeratedSiteFamily.reweighting_showColor r
  intro P i s I h j x A
  have e := PartialOp.operationFamily_reweighting r A
  exact heq_of_eq e

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable (K : ChamberFamily)
namespace ExtendedSite

private def siteBack (u : Option (ChamberFamily.inputPoints K).Index) :
    WeightedTangle.Site ((ChamberFamily.inputPoints K).cell u) → WeightedTangle.Site
      ((ChamberFamily.inputPoints K).cell (u.map K.neg)) :=
  match u with
  | none => id
  | some _ => Site.minus

private def sideBack (u : Option (ChamberFamily.inputPoints K).Index) : Bool → Bool :=
  match u with
  | none => id
  | some _ => Bool.not

private def interiorBack (u : Option (ChamberFamily.inputPoints K).Index)
    (s : EnumeratedSiteFamily ((ChamberFamily.inputPoints K).cell u) P) :
    EnumeratedSiteFamily ((ChamberFamily.inputPoints K).cell (u.map K.neg)) P where
  s p := siteBack K u (s.s p)
  plot := by cases u; exact s.plot; exact s.minus.plot
  n := s.n
  weight := s.weight
  side i := sideBack K u (s.side i)
  count p := by cases u <;> exact s.count p
  data i p := by cases u; exact s.data i p; exact s.minus.data i p

variable {K}

def minus (c : ExtendedSite (ChamberFamily.inputPoints K) P) :
    ExtendedSite (ChamberFamily.inputPoints K) P where
  key := c.key.map K.neg
  interior := interiorBack K c.key c.interior
  special := by
    induction c using ExtendedSite.cases with
    | actor => exact fun _ => rfl
    | site => intro h; cases h

lemma shape_minus (c : ExtendedSite (ChamberFamily.inputPoints K) P) :
    c.minus.shape = c.shape.mirror := by
  induction c using ExtendedSite.cases with
  | actor => exact mirror_strand.symm
  | site _ x => exact x.shape_minus

lemma minus_minus (c : ExtendedSite (ChamberFamily.inputPoints K) P) : c.minus.minus = c := by
  induction c using ExtendedSite.cases with
  | actor => rfl
  | site i x =>
    exact congrArg IndexedSite.extendedSite (IndexedSite.minus_minus (K := K) ⟨i, x⟩)

end ExtendedSite

lemma includeSites_leaf (i : Topology.Prismᵒᵖ) :
    StrandGrammar.PreservesSites ((includeSites K).map i) where
  injective := by
    rintro ⟨u, x⟩ ⟨v, y⟩ e
    cases e
    rfl
  image := by
    intro c
    refine ⟨?_, ?_⟩
    · rintro ⟨v, rfl⟩
      exact IndexedSite.extendedSite_ne v
    induction c using ExtendedSite.cases with
    | actor => exact fun h => (h rfl).elim
    | site u x => exact fun _ => ⟨⟨u,x⟩,rfl⟩
  resolvedTangle _ _ :=
    ⟨fun _ _ e => congrArg DecoratedOp.underlyingOp e, fun w => ⟨DecoratedOp.underlyingOp w, IndexedSite.decoratedOp_underlyingOp w⟩⟩

def extendedSitePresheafCover :
    StrandGrammar.LiftedRenaming true (includeSites (ChamberFamily.inputPoints K)) (𝟭 _)
    (D := ExtendedSitePresheaf (ChamberFamily.inputPoints K)) (fun _ => ExtendedSite.minus) where
  site := ((indexedSitePresheafMinus K).comp (includeSites _)).map
  extendRenaming i := {
    source := includeSites_leaf _ i
    size := ExtendedSite.shape_minus
    page A := PartialOp.outline_minus A
  }
  natural := ((indexedSitePresheafMinus K).comp (includeSites _)).nat

section
open OAI.CategoryTheory.DG.SubstitutionSystem
universe u u' v v'
variable {C : Type u} [SubstitutionSystem.{v} C] {D : Type u'} [SubstitutionSystem.{v'} D]
  {p : C → D}
  (s : SubstitutionMap p)
  (t : (x : TermContext C) → (c : C) → Term x c → Term (x.post p) (p c))
  (h : ∀ x c w, t x c w = s.term w)

private def copyRename : SubstitutionMap p where
  term := t _ _
  support w := by rw [h,s.support]
  variable_eq x i := by rw [h,s.variable_eq]
  substitution := by
    obtain rfl : t = fun _ _ w => s.term w := by funext _ _ w; exact h _ _ w
    exact s.substitution

private lemma copy_eq : copyRename s t h = s := by
  obtain rfl : t = fun _ _ w => s.term w := by funext _ _ w; exact h _ _ w
  rfl

end

namespace DecoratedOp
variable {K} {n : ℕ} {x : Fin n → ExtendedSite (ChamberFamily.inputPoints K) P}
  {c : ExtendedSite (ChamberFamily.inputPoints K) P}

private def reflected (W : DecoratedOp x c) : DecoratedOp (fun i => (x i).minus) c.minus :=
  ((extendedSitePresheafCover K).sub.map (.op P)).term (x := ⟨_, x⟩) W

private theorem reflected_wiring (W : DecoratedOp x c) :
    W.reflected.wiring = W.wiring.mirror :=
  (extendedSitePresheafCover K).preservesWiring.wiring_send (i := .op P) (x := ⟨_, x⟩) W

def minus (W : DecoratedOp x c) : DecoratedOp (fun i => (x i).minus) c.minus :=
  { W.reflected with
    wiring := W.wiring.mirror
    valid := by rw [← reflected_wiring]; exact W.reflected.valid
    underlyingWiring := by rw [← reflected_wiring]; exact W.reflected.underlyingWiring }

private lemma minus_eq (W : DecoratedOp x c) : W.minus = W.reflected :=
  ext rfl W.reflected_wiring.symm

end DecoratedOp

private def extendedSitePresheafSub (i : Topology.Prismᵒᵖ) :
    SubstitutionMap (ExtendedSite.minus : ExtendedSitePresheaf (ChamberFamily.inputPoints K) i →
        _) :=
  copyRename ((extendedSitePresheafCover K).sub.map i) (fun _ _ => DecoratedOp.minus)
    (fun _ _ => DecoratedOp.minus_eq)

private lemma extendedSitePresheafSub_eq (i : Topology.Prismᵒᵖ) :
    extendedSitePresheafSub K i = (extendedSitePresheafCover K).sub.map i :=
  copy_eq _ _ _

def extendedSitePresheafMinus :
    IndexedSubstitution.Map (ExtendedSitePresheaf (ChamberFamily.inputPoints K))
      (ExtendedSitePresheaf (ChamberFamily.inputPoints K)) (𝟭 _) where
  send _ := ExtendedSite.minus
  map := extendedSitePresheafSub K
  nat f := by
    rw [extendedSitePresheafSub_eq, extendedSitePresheafSub_eq]
    exact (extendedSitePresheafCover K).sub.nat f

lemma extendedSitePresheafMinus_preservesWiring :
    StrandGrammar.PreservesWiring true (extendedSitePresheafMinus K) where
  shape_send := ExtendedSite.shape_minus
  wiring_send _ := rfl

lemma includeSites_minus_term (i : Topology.Prismᵒᵖ)
    (x : TermContext (IndexedSitePresheaf (ChamberFamily.inputPoints K) i)) (c)
    (A : SubstitutionSystem.Term x c) :
    (extendedSitePresheafMinus K |>.map i).term ((includeSites _ |>.map i).term A) =
      (includeSites _ |>.map i).term ((indexedSitePresheafMinus K |>.map i).term A) := by
  change (extendedSitePresheafSub K i).term _ = _
  rw [extendedSitePresheafSub_eq]
  have e := ((extendedSitePresheafCover K).extendRenaming i).extend_term A
  exact e

lemma includeSites_minus_raw (i : Topology.Prismᵒᵖ) :
    ((includeSites _).map i).raw ⋙ ((extendedSitePresheafMinus K).map i).raw =
      ((indexedSitePresheafMinus K).map i).raw ⋙ ((includeSites _).map i).raw := by
  rw [← SubstitutionMap.raw_comp, ← SubstitutionMap.raw_comp]
  exact SubstitutionMap.raw_eq_of_term (fun _ => rfl)
    (fun x c A => heq_of_eq (includeSites_minus_term K i x c A))

lemma extendedSitePresheaf_raw_sq (i : Topology.Prismᵒᵖ) :
    ((extendedSitePresheafMinus K).map i).raw ⋙ ((extendedSitePresheafMinus K).map i).raw =
      𝟭 _ := by
  have a := (StrandGrammar.preservesWiring_iff ..).mp (extendedSitePresheafMinus_preservesWiring K) i
  apply (includeSites_leaf _ i).detect_raw (a.then a) StrandGrammar.Agrees.id
  rw [SubstitutionMap.raw_comp, SubstitutionMap.raw_id, ← CategoryTheory.Functor.assoc,
    includeSites_minus_raw, CategoryTheory.Functor.assoc, includeSites_minus_raw,
    ← CategoryTheory.Functor.assoc, indexedSitePresheaf_raw_sq]
  rfl

def extendedSitePresheafFlop :
    CutInvolution (TotalContext (ExtendedSitePresheaf (ChamberFamily.inputPoints K))) where
  swap := (extendedSitePresheafMinus K).totalMap
  preservesCuts := (extendedSitePresheafMinus K).strictOnSlots.preservesSlots.toPreservesCuts
  sq := (extendedSitePresheafMinus K).change.square_totalMap (extendedSitePresheaf_raw_sq K)

lemma includeSites_minus :
    (includeSites _).totalMap ⋙ (extendedSitePresheafMinus K).totalMap =
      (indexedSitePresheafMinus K).totalMap ⋙ (includeSites _).totalMap := by
  rw [← IndexedSubstitution.Map.totalMap_comp, ← IndexedSubstitution.Map.totalMap_comp]
  exact IndexedSubstitution.Map.totalMap_eq_of_term (fun _ _ => rfl)
    (fun i x c A => heq_of_eq (includeSites_minus_term K i x c A))

namespace DecoratedOp
variable {K} {n : ℕ} {x : Fin n → ExtendedSite (ChamberFamily.inputPoints K) P}
  {c : ExtendedSite (ChamberFamily.inputPoints K) P}

lemma pull_minus (W : DecoratedOp x c) (f : Q ⟶ P) : W.minus.pull f = (W.pull f).minus :=
  let s := (extendedSitePresheafMinus K).map
  let r := IndexedSubstitution.rename (C := ExtendedSitePresheaf (ChamberFamily.inputPoints K)) f.op
  Raw.term (s := (s _).comp r) (s' := r.comp (s _))
    ((extendedSitePresheafMinus K).nat f.op) (x := ⟨_, x⟩) W

end DecoratedOp

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
