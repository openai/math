import OAI.Geometry.Skein.CoefficientAction
import OAI.Geometry.Skein.EvaluationTransport

/-!
Semilinear changes of ball labels commute with boundary reparametrization and enclosure.
-/

namespace OAI.Geometry.Skein.CoefficientAction

open scoped Matrix _root_.Topology Classical DirectSum
open Function Filter _root_.Topology
noncomputable section

open Skein Khovanov
open SignedMovie Lee Lee.Khovanov Lee.Khovanov.ClosedTangles Projection Lee.BasedTangle Lee.Diagram
variable (ρ : ℂ ≃+* ℂ) (Pr : FixesLeeRoots ρ)
include Pr

lemma map_closedMovie {W a b p} (h : ClosedMovieMap W a b p) :
    ClosedMovieMap W a b (mapMovie _ Pr p) := by
  obtain ⟨Z, u, h⟩ := h
  exact ⟨_, u, closedTiling_mapMovie _ Pr h⟩

lemma map_surface {l m W p} (h : SurfaceMap l m W p) : SurfaceMap l m W (mapMovie _ Pr p) := by
  obtain ⟨r, Z, f, b, v, p⟩ := h
  exact ⟨r, Z, f, b, v, p.mono fun _ h => h.mono fun _ d => map_closedMovie _ Pr d⟩

variable {G : Type} [Fintype G] [DecidableEq G] {n : ℕ} {C : Cube G n} {T : NormalizedCube C}

lemma fixedBasis_of_fixedPhase {X : ClosedTangles.ClosedWord}
    (a : CubeComparison T X.basedComplex.complex) (h : ∀ r, ρ (a.phase r) = a.phase r) :
    FixedBasis ρ { word := X, realization := a.chainEquiv : ClosedTangles.RealizedComplex T.reesComplex } := by
  change mapMatrix ρ a.signedColumns.matrix = a.signedColumns.matrix
  ext ⟨t, x⟩ z
  obtain ⟨r, z⟩ := z
  by_cases q : a.vertexEquiv t = r; swap
  · erw [mapMatrix_apply, a.signedColumns_other_vertex q, map_zero]
  subst r
  erw [mapMatrix_apply, a.signedColumns_same_vertex, map_mul, h]
  exact congrArg (a.phase _ * ·) (map_monomial _ Pr z (a.stateEquiv t x))

open Khovanov
variable {D : CrossingDiagram} {E : D.Realization}

lemma fixedBasis_of_representation {x : Word ClosedTangles.emptyBoundary
      ClosedTangles.emptyBoundary} {l r} (u : ContainsDiagram E l r) a
    (e : E.StateCorrespondence l r x) :
    FixedBasis ρ (u.presentation (T := T) a e) := by
  apply fixedBasis_of_fixedPhase _ Pr (u.comparison a e)
  intro r
  unfold ContainsDiagram.comparison StateCoordinates.Complete.comparison CrossingOrder.phase
  simp only [Complexes.χ, map_mul, map_zpow₀, map_neg, map_one]

end

end OAI.Geometry.Skein.CoefficientAction

namespace OAI.Geometry.Skein.CoefficientAction

noncomputable section
open scoped ContDiff _root_.Topology Matrix DirectSum
open Function

open SignedMovie Lee Lee.Khovanov Lee.Khovanov.ClosedTangles Projection Projection.BallEvaluation
open Skein Khovanov BallOperations
variable (ρ : ℂ ≃+* ℂ) (Pr : FixesLeeRoots ρ)

lemma represents_mapMovie {p : ClosedMap} {d : ConePresentation} {l : List InputBall}
    {S : FramedSheet}
    (h : RepresentsMap d l S p) : RepresentsMap d l S (mapMovie _ Pr p) := by
  obtain ⟨k, w, z⟩ := h; exact ⟨k, w, map_surface _ Pr z⟩

variable {ρ} {L R : FramedLink} {s : LinkPresentation L} {t : LinkPresentation R}
    (i : FixedComplex ρ s.complex) (j : FixedComplex ρ t.complex)
    (a : FixedBasis ρ s.realization) (b : FixedBasis ρ t.realization)
include i j a b Pr
lemma mapChainMap_isReparam (r : LinkEquiv L R) (h : MovieEvaluation.RealizableReparam r)
    {x : FilteredMap _ _} (e : LinkPresentation.RepresentsBoundary s t r h x) :
    (mapChainMap i j x).homologyMap = x.homologyMap := by
  apply FilteredMap.homologyMap_eq
  apply LinkPresentation.RepresentsBoundary.homotopic _ e
  obtain ⟨p, ⟨l, m⟩, v⟩ := e
  exact ⟨mapMovie _ Pr p, ⟨l, map_surface _ Pr m⟩, realizes_mapChainMap Pr a b v⟩
omit i j a b Pr

variable {V : GradedSpaces} {v : LabelSystem V} (k : ∀ L, FixedBasis ρ
    (v.presentation L).realization)
include k Pr
lemma fixed_linkComplex (L : FramedLink) : FixedComplex ρ (v.presentation L).complex :=
  fixedComplex _ Pr (k L)

def mapLabel (L : FramedLink) (j : Skein.Bidegree) :
    V.Component L j →ₛₗ[ρ.toRingHom] V.Component L j :=
  ((v.pieceEquiv L j).symm.toLinearMap.comp (mapGradedHomology (fixed_linkComplex Pr k L) j)).comp
    (v.pieceEquiv L j).toLinearMap

lemma mapLabel_inclusion {u : Skein.Bidegree} (x : V.Component L u) :
    v.homologyEquiv L (V.includeComponent L _ (mapLabel Pr k L _ x)) =
      mapHomology (fixed_linkComplex Pr k L) (v.homologyEquiv L (V.includeComponent L _ x)) := by
  rw [LabelSystem.homologyEquiv_incl, LabelSystem.homologyEquiv_incl, mapHomology_inclusion]
  apply congrArg (Homology.incl _ u)
  exact LinearEquiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
lemma mapLabel_reparam (r : LinkEquiv L R) (j : Skein.Bidegree) (x : V.Component L j) :
    mapLabel Pr k R j (v.boundaryAction.gradedReparam r j x) = v.boundaryAction.gradedReparam r j
      (mapLabel Pr k L j x) := by
  classical
  apply V.include_injective R j
  apply (v.homologyEquiv R).injective
  rw [mapLabel_inclusion, Axioms.RimMaps.include_gradedReparam,
      Axioms.RimMaps.include_gradedReparam]
  change mapHomology _ (v.homologyEquiv R (v.boundaryMap r _)) = v.homologyEquiv R
    (v.boundaryMap r _)
  by_cases h : MovieEvaluation.RealizableReparam r
  · let f := (v.presentation L).boundaryMap (v.presentation R) r h
    rw [LabelSystem.homologyEquiv_boundaryMap _ h, LabelSystem.homologyEquiv_boundaryMap _ h,
        mapLabel_inclusion, LabelSystem.homologyEquiv_incl]
    exact (mapHomology_natural _ _ f j _).trans (DFunLike.congr_fun
        (mapChainMap_isReparam Pr _ _ (k L) (k R) r h ((v.presentation L).represents_boundaryMap (v.presentation R) r h)) _)
  rw [LabelSystem.boundaryMap, dite_eq_right h]; simp

end

end OAI.Geometry.Skein.CoefficientAction

namespace OAI.Geometry.Skein.CoefficientAction

noncomputable section
open scoped ContDiff _root_.Topology Matrix DirectSum
open Function

open SignedMovie Lee Lee.Khovanov Lee.Khovanov.ClosedTangles Projection Projection.BallEvaluation
open Skein Khovanov BallOperations BallOperations.Transport BallOperations.Transport.Projection
variable (ρ : ℂ ≃+* ℂ) (Pr : FixesLeeRoots ρ)
include Pr

variable (F : DiagramChoice)

lemma fixedBasis_link (L : FramedLink) :
    FixedBasis ρ (((labelSystem (complexPresentations F)).presentation L).realization) :=
  let s := (genericProjections F L).sweep
  fixedBasis_of_representation ρ Pr s.contains (ArcDiagram.coloredDiagram _) s.correspondence

variable {ρ F} {V : LabelSystem (gradedSpaces F)}
variable (k : ∀ L, FixedBasis ρ (V.presentation L).realization)
include k
omit Pr in
lemma fixedBasis_inputs (l : List FramedLink) :
    FixedBasis ρ ((movieData V).inputRepresentatives l) := by
  induction l with
  | nil => exact fixedBasis_zero _
  | cons a _ ih => exact fixedBasis_pair _ (k a) ih

variable {n : ℕ} {l : Fin n → FramedLink} {L : FramedLink}
variable (D : BallDiagram l L)

lemma fixedComplex_inputs : FixedComplex ρ (inputBlock V l) :=
  fixedComplex _ Pr (fixedBasis_inputs k _)

lemma projects_mapChainMap {f} (e : Projects V D f) :
    Projects V D (mapChainMap (fixedComplex_inputs Pr k) (fixed_linkComplex Pr k L) f) := by
  obtain ⟨p, t, r⟩ := e
  exact ⟨_, represents_mapMovie _ Pr t, realizes_mapChainMap Pr (fixedBasis_inputs k _) (k L) r⟩

lemma homologyMap_invariant (f) (e : Projects V D f) :
    (mapChainMap (fixedComplex_inputs Pr k) (fixed_linkComplex Pr k L) f).homologyMap =
      f.homologyMap :=
  FilteredMap.homologyMap_eq (unique V D (projects_mapChainMap Pr k D e) e)

lemma mapLabel_enclose (p : Fin n → Skein.Bidegree) (x : ∀ i, (gradedSpaces F).Component (l i)
      (p i)) :
    mapLabel Pr k L _ ((operations V).enclose D p x) = (operations V).enclose D p
      (fun i => mapLabel Pr k (l i) (p i) (x i)) := by
  let w := Projection.input V p (l := l) x
  let w' : CycleList (MovieEvaluation.chainFamily (projectionSpaces V)) (List.ofFn l) :=
    mapInputs (fun i => fixed_linkComplex Pr k i) w
  have j : Represents V p (l := l) (fun i => mapLabel Pr k (l i) (p i) (x i)) w' := by
    let g : Represents V p (l := l) x w := Projection.represents_input V p x
    refine (mapInputs_classes (k := fun i => fixed_linkComplex Pr k i) l p _ (by exact g)).trans ?_
    refine congrArg (CycleList.ofFamily (f := MovieEvaluation.chainFamily (projectionSpaces V))
        (b := l) (j := p)) (funext fun i => ?_)
    exact (LinearEquiv.apply_symm_apply (V.pieceEquiv (l i) (p i)) _).symm
  apply (gradedSpaces F).include_injective
  apply (V.homologyEquiv L).injective
  let φ := adjustedMap V D
  have c : Projects V D φ := projects_adjustedMap V D
  have c' := homologyMap_invariant Pr k D φ c
  rw [mapLabel_inclusion, Projection.enclose_eq V D p x (Projection.represents_input ..) c,
      Projection.enclose_eq V D p _ j c]
  exact (mapHomology_natural _ _ φ w.grade _).trans ((congrArg (fun f : _ →ₗ[ℂ] _ => f _) c').trans
    (congrArg φ.homologyMap (mapHomology_input (k := fun i => fixed_linkComplex Pr k i) (i := fixedComplex_inputs Pr k) w)))

def ballAction : BallCoefficientAction ρ (F.labels (operations V)) where
  mapLabel := mapLabel Pr k
  map_reparam := mapLabel_reparam Pr k
  map_enclose D := mapLabel_enclose Pr k D

end

end OAI.Geometry.Skein.CoefficientAction

namespace OAI.Geometry.Skein.CoefficientAction.FixedLabels

open Function Set Filter Manifold.PartialDiffeomorph
open scoped ContDiff _root_.Manifold _root_.Topology Function DirectSum
open Skein DiskReading
open Skein CoefficientAction
open Lee Lee.Khovanov

noncomputable section

-- Retain only definition at concrete signed data at end.
section
open Khovanov BallOperations BallOperations.Transport

abbrev LeeAutomorphism := { ρ : ℂ ≃+* ℂ // FixesLeeRoots ρ }

variable (f : DiagramChoice) (φ : SignedMovie.LabelSystem (gradedSpaces f))
    (r : ∀ (α : LeeAutomorphism) L, FixedBasis α.val (φ.presentation L).realization)

private lemma commute_rim {G : DiagramChoice.BallOperations f} (v : G = operations φ)
    (α : LeeAutomorphism) :
    ∀ {K L : FramedLink} (x : LinkEquiv K L) (j) (y),
      mapLabel α.prop (r α) _ _ (G.reparam x j y) = G.reparam x j
        (mapLabel α.prop (r α) _ _ y) := by
  subst G
  exact fun {_ _} x j y => (ballAction α.prop (r α)).map_reparam x j y

private lemma commute_enclose {G : DiagramChoice.BallOperations f} (w : G = operations φ)
    (α : LeeAutomorphism) :
    ∀ {n : ℕ} {l : Fin n → FramedLink} {L} (d : BallDiagram l L) j (x : (f.labels G).Labels l j),
      mapLabel α.prop (r α) _ _ ((f.labels G).enclose d j x) =
         (f.labels G).enclose d j (fun i => mapLabel α.prop (r α) _ _ (x i)) := by
  subst G
  exact fun {_ _ _} d j x => (ballAction α.prop (r α)).map_enclose d j x

private def coefficientAction {G : DiagramChoice.BallOperations f} (w : G = operations φ)
    (α : LeeAutomorphism) :
    BallCoefficientAction α.val (f.labels G) := {
  mapLabel := mapLabel α.prop (r α)
  map_reparam x := commute_rim f φ r w α x
  map_enclose d := commute_enclose f φ r w α d }

private lemma span_invariants {G : DiagramChoice.BallOperations f} (e : G = operations φ)
    (L : FramedLink) (j : Skein.Bidegree) :
    Submodule.span ℂ {x : (f.labels G).Label L j | ∀ α : LeeAutomorphism, (coefficientAction f φ r e α).mapLabel L j x=x} = ⊤ := by
  let X := (φ.presentation L).complex
  let g := φ.pieceEquiv L j
  let v := Submodule.span ℂ {x : (f.labels G).Label L j | ∀ α : LeeAutomorphism, (coefficientAction f φ r e α).mapLabel L j x=x}
  have p :=
    span_fixedHomology (fun α : LeeAutomorphism => α.val) X (fun α => fixed_linkComplex α.prop
        (r α) L) j
  apply top_unique
  intro x _
  have i : g x ∈ _ := p.symm ▸ (Submodule.mem_top (x := g x) (R := ℂ))
  suffices z : g.symm (g x) ∈ v by erw [g.symm_apply_apply x] at z; exact z
  have l : Submodule.span ℂ {x : SignedMovie.HomologyPiece (φ.presentation L).complex j | ∀ i : LeeAutomorphism, mapGradedHomology (fixed_linkComplex i.prop (r i) L) j x=x} ≤ v.comap g.symm.toLinearMap := Submodule.span_le.mpr (by
    intro y k
    apply Submodule.subset_span (s:={x : (f.labels G).Label L j | ∀ α : LeeAutomorphism, (coefficientAction f φ r e α).mapLabel L j x=x}) (a:=(g.symm y)) (R:=ℂ)
    intro α
    change g.symm (mapGradedHomology _ j (g (g.symm y))) = g.symm y
    rw [g.apply_symm_apply, show mapGradedHomology (fixed_linkComplex α.prop (r α) L) j y = y from k α])
  exact l i

end

open OAI.Geometry.Skein.Khovanov.SignedOperations (ballOperations)

private lemma fixedBasis_signedBall (α : LeeAutomorphism) (L : FramedLink) :
    FixedBasis α.val (SignedMovie.standardLabels.presentation L).realization :=
      fixedBasis_link α.val α.prop Khovanov.SignedOperations.diagrams L

def action (α : LeeAutomorphism) : BallCoefficientAction α.val ballOperations :=
  coefficientAction Khovanov.SignedOperations.diagrams SignedMovie.standardLabels fixedBasis_signedBall Khovanov.SignedOperations.operations_eq_model α

def fixedLabels (L j) : Set (ballOperations.Label L j) := {x| ∀ α, (action α).mapLabel L j x=x}

theorem span_fixedLabels (L j) : Submodule.span ℂ (fixedLabels L j)=⊤ :=
  span_invariants Khovanov.SignedOperations.diagrams SignedMovie.standardLabels fixedBasis_signedBall Khovanov.SignedOperations.operations_eq_model L j

-- **complete** basis of each local bidegree.
lemma finite_labelModule (L : FramedLink) (j : Skein.Bidegree) :
    Module.Finite ℂ (ballOperations.Label L j) := by
  let : Module.Finite ℂ (Fiber ballOperations L) :=
    BallOperations.Transport.finiteDimensional (f := Khovanov.SignedOperations.diagrams) L
  exact Module.Finite.of_injective (includeLabel ballOperations L j) (DFinsupp.single_injective)

abbrev BasisIndex (L j) := Fin (Module.finrank ℂ (ballOperations.Label L j))

theorem exists_fixedBasis (L : FramedLink) (j : Skein.Bidegree) :
    ∃ b : Module.Basis (BasisIndex L j) ℂ (ballOperations.Label L j), range b ⊆ fixedLabels L j :=
  haveI := finite_labelModule L j
  LinearAlgebra.exists_basis_subset (span_fixedLabels L j)

def fixedBasis (L : FramedLink) (j : Skein.Bidegree) := (exists_fixedBasis L j).choose

def basisLabels (L : FramedLink) (j : Skein.Bidegree) := range (fixedBasis L j)

end

end OAI.Geometry.Skein.CoefficientAction.FixedLabels
