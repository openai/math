module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Comparison
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.HolomorphicPlots
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PeriodDerivative
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Transversality

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Compass

The connection and period motions along plots.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)
open Geometry

/-- A low representative. -/
abbrev low {d : ℕ} {R : Type} [CommRing R] (j : Idx n d) : Col n R :=
  peg j.1.val j.2

omit [Fintype n] in
lemma low_plus {d : ℕ} {R : Type} [CommRing R] (j : Idx n d) :
    Plus (low (R := R) j) :=
  Caps.peg (Int.natCast_nonneg _)

/-- Connection coefficients. -/
def gaussManinMatrix (i : Option ι) : Matrix (G.Index n) (G.Index n) B.A :=
  .of fun k j => L.laurentComplex.cl (L.wind i (low j)) k

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h

lemma wet_cl (p : B.H.Pt) (x) : carry p.toRingHom (L.laurentComplex.cl x) = (L.page p).cl (wet p x) := by
  rw [LaurentComplex.carry_cl,map_laurentComplex]
  rw [map_laurentComplex]; exact h.reg p

lemma gaussManinMatrix_col (i) (p : B.H.Pt) (j) :
    ((L.gaussManinMatrix i).map p).col j = (L.page p).cl (wet p (L.wind i (low j))) :=
  h.wet_cl _ _

/-- Field of periods of x. -/
def sectionPeriod (x) (b : B.U.Mark) := h.fiberPeriod b (specializeColumn b x)

lemma sun_plotHolomorphic (x) : PlotHolomorphic (h.sectionPeriod x) :=
  fun g => h.hol_fiberPeriod g.glass _

lemma sun_light (b) {x} (p : Plus x) :
    h.sectionPeriod x b = (h.light b).val *ᵥ (L.page (place B b)).cl (specializeColumn b x) :=
  (h.light_cl b (p.carry _)).symm

lemma sun_low (j) (b) : h.sectionPeriod (low j) b = (h.light b).val.col j := by
  have e := h.light_mul b (Pi.single j 1)
  rw [mulVec_single_one,pack_single,one_smul,zero_add] at e
  rw [sectionPeriod,low,specializeColumn,wash,carry_peg]
  exact e.symm

omit h in
def pulse (B : BoundaryPair E ι) (g : Plot B.U) (i : Option ι) :=
  g.hit (KaehlerDifferential.D ℚ _ (B.open.X i)) /
    i.elim (B.U.eval (g.pt 0) (B.open.X none)) (fun _ => 1)

lemma sun_der (x) (g : Plot B.U) :
    HasDerivAt (h.sectionPeriod x ∘ g.pt)
        (∑ i, pulse B g i • h.sectionPeriod (L.wind i x) (g.pt 0)) 0 ∧
    ∀ i, ∃ y, FourierGates B y 0 i ∧ y 0 = g.pt 0 := by
  let p := place B (g.pt 0)
  let v i := p (fac B i)
  have n (i) : v i ≠ 0 := by
    cases i
    · exact place_off _
    · change p 1 ≠ 0; simp
  obtain ⟨d,a,r⟩ := PlotHolomorphic.split B.open (h.sun_plotHolomorphic x) g v n
  choose y gy e k using r
  have gust i : FourierGates B (y i) 0 i := by
    rw [FourierGates,e]; exact gy i
  refine ⟨a.congr_deriv (Finset.sum_congr rfl (fun i _ => ?_)),
    fun i => ⟨_,gust i,e i⟩⟩
  have eq : d i = h.sectionPeriod (L.wind i x) (g.pt 0) := by
    rw [← e i]; exact (k i).unique (h.fiberPeriod_wind (gust i) x)
  have vi : v i = i.elim (B.U.eval (g.pt 0) (B.open.X none)) (fun _ => 1) := by
    cases i
    · exact congrFun (B.coord_loc (B.U.loc (g.pt 0))) none
    · exact map_one p
  rw [eq,vi]; rfl

lemma light_plotHolomorphic : PlotHolomorphic (fun b => (h.light b).val) := by
  intro g
  refine analyticAt_op_iff.mpr fun i j =>
    (analyticAt_pi_iff.mp (h.sun_plotHolomorphic (low j) g) i).congr
      (.of_forall fun _ => congrFun (h.sun_low j _) i)

lemma light_cont : Continuous h.light :=
  Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr h.light_plotHolomorphic.cont

lemma light_der (g : Plot B.U) :
    HasDerivAt (fun z => (h.light (g.pt z)).val)
      ((h.light (g.pt 0)).val *
        ∑ i, pulse B g i • (L.gaussManinMatrix i).map (place B (g.pt 0))) 0 := by
  refine der_mat.mpr fun k j => ?_
  have d := hasDerivAt_pi.mp (h.sun_der (low j) g).1 k
  refine (d.congr_of_eventuallyEq (.of_forall fun z => congrFun (h.sun_low j _).symm k)).congr_deriv ?_
  rw [Finset.sum_apply,Matrix.mul_sum,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,h.sun_light _ (L.wind_plus i (low_plus j)),
    Matrix.mul_smul,Matrix.smul_apply]
  change _ • ((h.light _).val *ᵥ (L.page _).cl (wet _ _)) _ = _
  rw [← h.gaussManinMatrix_col]; rfl
