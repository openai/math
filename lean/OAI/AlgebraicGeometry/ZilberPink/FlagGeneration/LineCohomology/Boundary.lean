module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Width

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Boundary conclusion and SweepEstimates

Assemble the first-period PeriodVariation (non-economic claims).
-/

lemma LaurentComplex.still {d : ℕ} {n : Type} [DecidableEq n] [Fintype n] {U V : LaurentComplex ℂ d n}
    (a : U.δ = V.δ) (b : U.grade = V.grade)
    (g : U.g = V.g) (m : U.N = V.N) (s : U.s = V.s) :
    U.D = V.D ∧ U.cl = V.cl ∧ U.F = V.F := by
  cases U; cases V
  dsimp only at a b g m s; subst_vars
  refine ⟨rfl,rfl,?_⟩
  funext k; ext v
  constructor <;>
    rintro ⟨x,f,p,c⟩ <;> exact ⟨x,f,p,⟨⟨c.plus,c.minus⟩,c.ha,c.hf⟩⟩

open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)
open Geometry

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M) {p : B.H.Pt}
include h

lemma cohomologyVariation_scales {q} (s : G.Scales p q) :
    h.cohomologyVariation.Fd p = h.cohomologyVariation.Fd q ∧ (L.gaussManinMatrix none).map p = (L.gaussManinMatrix none).map q := by
  obtain ⟨n,t⟩ := h.static p q s
  have g := h.geom.static p q s
  obtain ⟨d,c,f⟩ := LaurentComplex.still (U := L.page p) (V := L.page q) rfl rfl
    (by rw [page_g,page_g,g]) (by rw [page_N,page_N,n]) (by rw [page_s,page_s,t])
  refine ⟨f,Matrix.ext_of_mulVec_single fun j => ?_⟩
  rw [h.residueCollision s.1,h.residueCollision s.2.1,nodeClass_eq,nodeClass_eq,d,c,R,R,g]

lemma cohomologyVariation_boundary (e : Edge p) : L.Boundary h.cohomologyVariation p where
  onto := h.R_onto e
  kernel := h.residueCollision_ker e
  commute := h.residueCollision_comm e
  filt := h.R_filt e
  speed := h.residueCollision_speed e
  width _ := h.clef e

lemma rise : L.SweepEstimates M h.cohomologyVariation where
  rod := rfl
  good := h.cohomologyVariation_good_of fun y => h.residueCollision_nil (congrFun (B.coord_base y) none)
  weight := rfl
  primitive := ⟨_,h.primitive⟩
  boundary _ := h.cohomologyVariation_boundary
  scales _ _ := h.cohomologyVariation_scales
