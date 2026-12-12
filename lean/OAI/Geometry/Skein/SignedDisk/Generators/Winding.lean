import OAI.Geometry.Skein.SignedDisk.Generators.CircleSplitting
import OAI.Geometry.Skein.SignedDisk.Generators.CupsCaps

/-!
Moving one boundary point around another transports the generating maps in both sectors.
-/

namespace OAI.Geometry.Skein.SignedDisk.Generators

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false
open OAI.CategoryTheory.TwistedComplex OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T U : CategoryTheory.BigradedDG.Morita.BundledCategory} {t : Base}

variable {r s g h : Boundary}
set_option backward.isDefEq.lazyProjDelta false

def movieSpan (x y : MovieMap.BasedTangle p q) :
    Submodule ℂ (HomologyMap x.formalComplex y.formalComplex) :=
  Submodule.span ℂ (range (fun m : BasedMovie x y => m.formalMap))

lemma map_mem_span {x y : MovieMap.BasedTangle p q} (m : BasedMovie x y) :
    m.formalMap ∈ movieSpan x y :=
  Submodule.subset_span ⟨m, rfl⟩

structure TransportFamily (p q r s : Boundary) where
  op (t : Base) : OrderedBoundaryCategory t p q ⥤₀ OrderedBoundaryCategory t r s
  send : MovieMap.BasedTangle p q → MovieMap.BasedTangle r s
  formalIso (x : MovieMap.BasedTangle p q) : HomologyIso ((op .formal).obj x.formalComplex) (send x).formalComplex
  formalNatural {x x'} (m : BasedMovie x x') : ∃ n : BasedMovie (send x) (send x'),
    Square (formalIso x) (formalIso x') (StrictFunctor.mapCohomology (op .formal) m.formalMap) n.formalMap
  reductionIso (x) : HomologyIso ((op .special).obj (ResolutionCube.reduce x)) (ResolutionCube.reduce ((op .formal).obj x))
  specializedIso {x x'} (f : HomologyMap x x') :
    Square (reductionIso x) (reductionIso x') (StrictFunctor.mapCohomology (op .special) (reduceMap f)) (reduceMap (StrictFunctor.mapCohomology (op .formal) f))

namespace TransportFamily

variable (F : TransportFamily p q r s)

def next (G : TransportFamily r s g h) : TransportFamily p q g h where
  op t := compFunctor (G.op t) (F.op t)
  send x := G.send (F.send x)
  formalIso x := ((F.formalIso x).mapFunctor (G.op .formal)).trans (G.formalIso _)

  formalNatural m := by
    rw [h_joinFn]
    obtain ⟨n, u⟩ := F.formalNatural m
    obtain ⟨k, v⟩ := G.formalNatural n
    exact ⟨k, (u.mapFunctor _).trans v⟩
  reductionIso x := ((F.reductionIso x).mapFunctor (G.op .special)).trans (G.reductionIso _)
  specializedIso f := by rw [h_joinFn,h_joinFn]; exact ((F.specializedIso f).mapFunctor _).trans (G.specializedIso _)

def reduction_square (x : MovieMap.BasedTangle p q) :
    HomologyIso ((F.op .special).obj (ResolutionCube.reduce x.formalComplex))
      (ResolutionCube.reduce (F.send x).formalComplex) :=
  (F.reductionIso _).trans (reduceIso (F.formalIso x))

def slide (x y : MovieMap.BasedTangle p q) : CategoryTheory.BigradedDG.Morita.CohomologyMap
    ((OrderedBoundaryCategory .formal p q).homComplex x.formalComplex y.formalComplex)
    ((OrderedBoundaryCategory .formal r s).homComplex (F.send x).formalComplex (F.send y).formalComplex) :=
  ((F.formalIso x).transportHom (F.formalIso y)).comp (StrictFunctor.mapCohomology _)

lemma slide_mem {x y : MovieMap.BasedTangle p q} {f} (hf : f ∈ movieSpan x y) :
    F.slide x y f ∈ movieSpan (F.send x) (F.send y) := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨m, rfl⟩ := m
    obtain ⟨n, e⟩ := F.formalNatural m
    exact show F.slide x y m.formalMap ∈ _ from
      (show F.slide x y m.formalMap = n.formalMap from e.transportHom).symm ▸ map_mem_span n
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | smul _ _ _ i => rw [map_smul]; exact Submodule.smul_mem _ _ i

variable (d : ∀ t, EquivalenceOnHomology (F.op t))
include d

lemma span {x y : MovieMap.BasedTangle p q} (e : movieSpan x y = ⊤) :
    movieSpan (F.send x) (F.send y) = ⊤ := by
  have b : Bijective (F.slide x y) :=
    ((F.formalIso x).transportHom_bijective (F.formalIso y)).comp
      ((d .formal).bij x.formalComplex y.formalComplex)
  refine top_unique (fun f _ => ?_)
  obtain ⟨g, rfl⟩ := b.surjective f
  exact F.slide_mem (e.symm ▸ Submodule.mem_top)

lemma surj {x y : MovieMap.BasedTangle p q}
    (s : Surjective (reduceMap (u := x.formalComplex) (u' := y.formalComplex))) :
    Surjective (reduceMap (u := (F.send x).formalComplex) (u' := (F.send y).formalComplex)) := by
  intro f
  obtain ⟨g, rfl⟩ :=
    ((F.reduction_square x).transportHom_bijective (F.reduction_square y)).surjective f
  obtain ⟨f, rfl⟩ := ((d _).bij ..).surjective g
  obtain ⟨f, rfl⟩ := s f
  exact ⟨F.slide x y f, ((F.specializedIso f).trans
    (reduceMap_square (OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso.transportHom_square ..))).transportHom.symm⟩

lemma scalar {x} (e : BrickAtBothBases x) : BrickAtBothBases (F.send x) :=
  ⟨(e.1.equivalenceOnHomology (d _)).turn (F.formalIso _), (e.2.equivalenceOnHomology (d _)).turn
      (F.reduction_square _)⟩

omit d in
def array (d : ∀ t, EquivalenceOnHomology (F.op t)) (a : GeneratingFamily p q) :
    GeneratingFamily r s where
  Index := a.Index
  finite_index := a.finite_index
  tangle i := F.send (a.tangle i)
  formal i j := ((a.formal i j).equivalenceOnHomology (d _)).turn (F.formalIso _) (F.formalIso _)
  special i j := ((a.special i j).equivalenceOnHomology (d _)).turn (F.reduction_square _) (F.reduction_square _)

  scalar i := F.scalar d (a.scalar i)
  gen z := by
    obtain ⟨x, ⟨p⟩⟩ := (d _).dense z
    exact ((a.gen x).map (F.op _) (fun i =>
      GeneratedByCones.turnMove (.start i) (F.formalIso _).symm)).turnMove p
  gen_special z := by
    obtain ⟨x, ⟨p⟩⟩ := (d _).dense z
    exact ((a.gen_special x).map (F.op _) (fun i =>
      GeneratedByCones.turnMove (.start i) (F.reduction_square _).symm)).turnMove p
  span i j := F.span d (a.span i j)
  surj i j := F.surj d (a.surj i j)

end TransportFamily

namespace GeneratorLayouts

open TangleAction

variable (H : GeneratorLayouts)

def west (u : MovieMap.BasedTangle p q) (r : Boundary) : TransportFamily q r p r where
  op t := stackLeft (tangleValue t u) _
  send x := u.stack x .mid
  formalIso x := H.stackIso u x
  formalNatural m := by
    refine ⟨u.still.stack m .mid, ?_⟩
    rw [h_fixLeft]
    have w := H.stackIso_sq u.still m
    rw [stationary_map u] at w; exact w
  reductionIso x := reduceStackIso u.formalComplex x
  specializedIso f := by
    rw [h_fixLeft, h_fixLeft]
    have w := reduceX_square (identityMap u.formalComplex) f
    rw [reduceMap_identityMap u.formalComplex] at w; exact w

def east (p : Boundary) (u : MovieMap.BasedTangle q r) : TransportFamily p q p r where
  op t := stackRight _ (tangleValue t u)
  send x := x.stack u .mid
  formalIso x := H.stackIso x u
  formalNatural m := by
    refine ⟨m.stack u.still .mid, ?_⟩
    rw [h_fixRight]
    have w := H.stackIso_sq m u.still
    rw [stationary_map u] at w; exact w
  reductionIso x := reduceStackIso x u.formalComplex
  specializedIso f := by
    rw [h_fixRight, h_fixRight]
    have w := reduceX_square f (identityMap u.formalComplex)
    rw [reduceMap_identityMap u.formalComplex] at w; exact w

def south (u : MovieMap.BasedTangle p q) (r s : Boundary) :
    TransportFamily r s (p.join r .mid) (q.join s .mid) where
  op t := sideBelow (tangleValue t u) _ _
  send x := u.join x .mid
  formalIso x := H.sideIso u x
  formalNatural m := by
    refine ⟨u.still.join m .mid, ?_⟩
    rw [h_fixLeft]
    have w := H.sideIso_sq u.still m
    rw [stationary_map u] at w; exact w
  reductionIso x := reduceSideIso _ _ u.formalComplex x
  specializedIso f := by
    rw [h_fixLeft, h_fixLeft]
    have w :=
      reduceY_square (degree_both p.boundary r.boundary) (degree_both q.boundary s.boundary)
        (identityMap u.formalComplex) f
    rw [reduceMap_identityMap u.formalComplex] at w; exact w

include H
lemma west_array {u : MovieMap.BasedTangle p q} (c : StackInvertible u.formalComplex) :
    Nonempty (GeneratingFamily q r) → Nonempty (GeneratingFamily p r) :=
  Nonempty.map ((H.west u r).array (by rintro (_|_); exact c.pre; exact c.reduce.pre))

lemma east_array {u : MovieMap.BasedTangle q r} (c : StackInvertible u.formalComplex) :
    Nonempty (GeneratingFamily p q) → Nonempty (GeneratingFamily p r) :=
  Nonempty.map ((H.east p u).array (by rintro (_|_); exact c.post; exact c.reduce.post))

end GeneratorLayouts

end

end OAI.Geometry.Skein.SignedDisk.Generators

/-! Transport across winding one foot. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false
open OAI.CategoryTheory.TwistedComplex OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T U : CategoryTheory.BigradedDG.Morita.BundledCategory} {t : Base}

variable {r s g h : Boundary}
set_option backward.isDefEq.lazyProjDelta false

local infixr:68 " ⋋ " => PlanarQuotient.DiagramSystem.Class.comp
local infixr:70 " ⋓ " => PlanarQuotient.DiagramSystem.Class.tensor

namespace TangleAction

abbrev basedAction (S : CategoryTheory.BigradedDG.Morita.BundledCategory) (t) (p q : Boundary) :=
  TangleAction S t p.boundary q.boundary

def transport (F : TransportFamily p q r s) (v : basedAction S t p q) : basedAction S t r s :=
  v.post (F.op t)

lemma encode_next (F : TransportFamily p q g h) (G : TransportFamily g h r s)
    (v : basedAction S t p q) :
    (transport (F.next G) v).encode = (transport G (transport F v)).encode :=
  encode_post_join (F.op t) (G.op t) v

end TangleAction

namespace GeneratorLayouts

open TangleAction

variable (H : GeneratorLayouts)

lemma encodeW (u : MovieMap.BasedTangle r p) (v : basedAction S t p q) :
    (transport (H.west u q) v).encode = (H.copy S t).map u.isotopyClass ⋋ v.encode :=
  encode_postW (tangleValue t u) v

lemma encodeE (v : basedAction S t p q) (u : MovieMap.BasedTangle q s) :
    (transport (H.east p u) v).encode = v.encode ⋋ (H.copy S t).map u.isotopyClass :=
  encode_postE v (tangleValue t u)

lemma encodeS (u : MovieMap.BasedTangle r s) (v : basedAction S t p q) :
    (transport (H.south u p q) v).encode = (H.copy S t).map u.isotopyClass ⋓ v.encode :=
  encode_postS (tangleValue t u) v

private lemma exists_transportFamily (low : List Bool) (w e : placementModel.Class)
    (wr : w.source = r.row) (wp : w.target = low ++ p.row)
    (eq : e.source = low ++ q.row) (es : e.target = s.row) :
    ∃ F : TransportFamily p q r s, ∀ (S : CategoryTheory.BigradedDG.Morita.BundledCategory) (t)
      (v : basedAction S t p q),
      (transport F v).encode =
      ((H.copy S t).map w ⋋ (actionModel S t).id low ⋓ v.encode) ⋋ (H.copy S t).map e := by
  obtain ⟨l, rfl⟩ := Boundary.row_onto low
  obtain ⟨u, hu⟩ : ∃ u : MovieMap.BasedTangle r (l.join p .mid), u.isotopyClass = w :=
    placementModel.reread w wr (wp.trans (l.row_join ..).symm)
  obtain ⟨z, hz⟩ : ∃ z : MovieMap.BasedTangle (l.join q .mid) s, z.isotopyClass = e :=
    placementModel.reread e (eq.trans (l.row_join ..).symm) es
  let y : MovieMap.BasedTangle l l := connector rfl
  have hy : y.isotopyClass = placementModel.id l.row := BasedTangle.isotopyClass_connector _
  refine ⟨((H.south y p q).next (H.west u _)).next (H.east r z), ?_⟩
  intro S t v
  rw [encode_next, encodeE, encode_next, encodeW, encodeS, hu, hz, hy,
      PlanarQuotient.DiagramSystem.Comparison.map_id]

variable {d : Bool}

lemma send_wrap (c : placementModel.DualPair d)
    (w : p.row = d :: r.row) (e : s.row = (!d) :: q.row) :
    ∃ F : TransportFamily p q r s, ∀ (S : CategoryTheory.BigradedDG.Morita.BundledCategory) (t)
      (v : basedAction S t p q),
      (transport F v).encode = ((H.copy S t).dualPair c).bend r.row v.encode := by
  obtain ⟨F, f⟩ := H.exists_transportFamily (p := p) (q := q) (r := r) (s := s) [!d]
    (c.cup ⋓ placementModel.id r.row) (placementModel.id s.row)
    (by simp) (by simp [w]) (by simp [e]) (by simp)
  refine ⟨F, ?_⟩
  intro S t v
  rw [f]
  simp only [PlanarQuotient.DiagramSystem.Comparison.map_id,
      PlanarQuotient.DiagramSystem.Comparison.map_tensor, (actionModel S t).comp_id]
  rfl

lemma send_unwrap (c : placementModel.DualPair d)
    (w : p.row = d :: r.row) (e : s.row = (!d) :: q.row) :
    ∃ F : TransportFamily r s p q, ∀ (S : CategoryTheory.BigradedDG.Morita.BundledCategory) (t)
      (v : basedAction S t r s),
      (transport F v).encode = ((H.copy S t).dualPair c).unbend q.row v.encode := by
  obtain ⟨F, f⟩ := H.exists_transportFamily (p := r) (q := s) (r := p) (s := q) [d]
    (placementModel.id p.row) (c.cap ⋓ placementModel.id q.row)
    (by simp) (by simp [w]) (by simp [e]) (by simp)
  refine ⟨F, ?_⟩
  intro S t v
  rw [f]
  simp only [PlanarQuotient.DiagramSystem.Comparison.map_id,
      PlanarQuotient.DiagramSystem.Comparison.map_tensor]
  rw [(actionModel S t).id_comp]
  · rfl
  · simp [encode_west]; exact w

include H

lemma array_unwrap
    (w : p.row = d :: r.row) (e : s.row = (!d) :: q.row) :
    Nonempty (GeneratingFamily r s) → Nonempty (GeneratingFamily p q) := by
  obtain ⟨F, f⟩ := H.send_unwrap (zigzagData d) w e
  obtain ⟨G, g⟩ := H.send_wrap (zigzagData d) w e
  refine Nonempty.map (F.array fun t => LeftInverseUpToIso.equivalenceOnHomology
      (G := G.op t) ?_ ?_)
  · let x : basedAction _ t r s := identityAction _ _ _
    apply loop_encode
    change (transport G (transport F x)).encode = x.encode
    rw [g, f]
    exact PlanarQuotient.DiagramSystem.DualPair.bend_unbend _ _ _ _ rfl e
  · let x : basedAction _ t p q := identityAction _ _ _
    apply loop_encode
    change (transport F (transport G x)).encode = x.encode
    rw [f, g]
    exact PlanarQuotient.DiagramSystem.DualPair.unbend_bend _ _ _ _ w rfl

lemma array_from_empty_left
    (base : ∀ r s : Boundary, r.boundary.n = 0 → Nonempty (GeneratingFamily r s))
    (p q : Boundary) : Nonempty (GeneratingFamily p q) := by
  generalize e : p.row = w
  induction w generalizing p q with
  | nil =>
    apply base
    rw [← direction_length]
    exact congrArg List.length e
  | cons d u ih =>
    obtain ⟨r, rfl⟩ := Boundary.row_onto u
    obtain ⟨s, w⟩ := Boundary.row_onto ((!d) :: q.row)
    exact H.array_unwrap e w (ih r s rfl)

end GeneratorLayouts

end

end OAI.Geometry.Skein.SignedDisk.Generators
