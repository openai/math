module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LatticeConnection
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Coefficients
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PositivityCriterion

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Display the input line

Also defines `Setup` collecting all our hypotheses except economics.
-/
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

def laurentComplex : LaurentComplex B.A G.d n := display _ L.V.grade L.V.w L.K G.poly

def page (p : B.H.Pt) : LaurentComplex ℂ G.d n :=
  display _ L.V.grade L.V.w (L.rack p) (G.eval p)

lemma map_laurentComplex (p : B.H.Pt) :
    L.laurentComplex.map p.toRingHom = L.page p :=
  Display.map ..

section
variable (p : B.H.Pt)

@[simp] lemma page_grade : (L.page p).grade = L.V.grade := rfl
@[simp] lemma page_w : (L.page p).w = L.V.w := rfl
@[simp] lemma page_δ : (L.page p).δ = L.K.δ := rfl
lemma page_g : (L.page p).g = (G.eval p).toLaurent := rfl
lemma page_N : (L.page p).N = (L.num p).map toLaurent := rfl
lemma page_s : (L.page p).s = GeneralLinearGroup.map toLaurent (L.rack p).S := rfl
lemma page_Q : (L.page p).Q = GeneralLinearGroup.map toLaurent (L.rack p).Q := rfl

end

structure Setup (M : G.Choice) : Prop extends L.Good M where
  geom : G.Good
  choice : M.Good
  pos : Pos

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h
variable (p : B.H.Pt)

lemma monic : (G.eval p).Monic := h.geom.monic.map _

lemma degree : (G.eval p).natDegree = G.d+1 :=
  (h.geom.monic.natDegree_map _).trans h.geom.degree

lemma eval_zero : (G.eval p).coeff 0 = 0 := by
  change (G.poly.map _).coeff _ = _
  rw [coeff_map, h.geom.zero, map_zero]

lemma deg_eval : (L.rack p).NumDeg (G.eval p) (G.d+1) (LaurentComplex.half ℂ) := by
  have e := h.deg.map p.toRingHom
  have c : p.toRingHom (algebraMap ℚ B.A 2⁻¹) = LaurentComplex.half ℂ :=
    RingHom.congr_fun (Subsingleton.elim (p.toRingHom.comp _) _) _
  rw [c] at e
  exact e

lemma QDeg : (L.rack p).QDeg (G.d+2) := h.pol.map _

lemma reg : (L.page p).Reg :=
  Display.reg _ _ _ _ _ (h.monic p) (h.degree p) (h.deg_eval p)

lemma patch : (L.page p).Patch :=
  Display.patch _ _ _ _ _ (LogLattice.SplitBundle.Adapted.map h.adapted _)

lemma reg_laurentComplex : L.laurentComplex.Reg :=
  Display.reg _ _ _ _ _ h.geom.monic h.geom.degree h.deg
