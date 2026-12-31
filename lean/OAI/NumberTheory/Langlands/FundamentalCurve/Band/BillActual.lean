module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Wells
public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Bill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.BandBudget
public import OAI.NumberTheory.Langlands.BaseAmbient

import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.Profile.FiberCrossing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat

/-! # Budget for scalar bands -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band

open ArithmeticIntersections Arith Tower Vertical _root_.MeasureTheory TimeGroup _root_.Filter
open scoped Ac

class BillCore : Prop where
  depContactCore : ContactCore
  depActiveAPI : ActiveAPI
  depKernelAPI : KernelAPI
  depGammaAPI : GammaAPI
  depJetLevelAPI : JetLevelAPI
  depHaveTiltTrick : HaveTiltTrick

namespace BillCore
attribute [instance] depContactCore
attribute [instance] depActiveAPI
attribute [instance] depKernelAPI
attribute [instance] depGammaAPI
attribute [instance] depJetLevelAPI
attribute [instance] depHaveTiltTrick
end BillCore


variable {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y i : J} [BillCore]
    (A : T.Atlas) [A.Valid] [A.Unit] {w : NNReal} {P Q : Scalar}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal


variable (hi : i ≠ y)
    (e : T.Active y) [e.Valid]

variable (d : e.Diagonal) [d.Good]

abbrev screen (j : J) (P : Scalar) (w : NNReal) :=
  e.cut (wall A j w P)

omit [e.Valid] in
private theorem col_screen (j : J) (h : P.mass ≤ w) :
    (e.F.bundle (A.tapeWire w)).rank - e.R.rank (screen A e j P w).obj = P.mass := by
  have f := col_wall A j h
  rw [col, ← e.emb.rk_app, ← e.emb.rk_app (wall A j w P), e.emb.app_top] at f
  change rk (⊤ : (e.F.bundle _).Cut) - rk (screen A e j P w) = _ at f
  rw [Sb.rk_top] at f
  exact f

omit [A.Unit] [e.Valid] in
private theorem rad_screen (j : J) (p) {u : NNReal} (hu : w ≤ u) :
    let f := e.R.obj.map (e.F.map (A.rad p w.property u.property))
    ((e.F.bundle (A.tapeWire w)).map (e.F.bundle (A.tapeWire u)) f).pull
      (screen A e j P u) = screen A e j P w := by
  have h := (e.emb.app_pre (A.rad p w.property u.property) (wall A j u P)).symm
  rw [wall_rad A j hu] at h
  exact h

variable (hq : (A.label.post 1).Regular Q) (hc : LowerSemicontinuous Q.toFun)
include hi hq hc

private theorem cash (hw : P.mass + Q.mass < w) :
    let V := e.F.bundle (A.tapeWire w)
    let X := screen A e i P w
    let Y := screen A e y Q w
    let M := (V.sat X ⊔ V.sat Y).quot
    V.Clear X ∧ V.Rational Y ∧ e.R.rk M = 0 ∧ e.R.deg M = P.mass * Q.moment := by
  have g : Jet.Firm A.label (Q.pull 1) := by
    have q := (A.labelValid.regular_post A.tapeValid 1 onto₁ Q).mp hq
    let π := (⊥ : LieQuotient T.K)
    exact A.isTape.firm_pull_lie ((A.labelValid.regular_post A.tapeValid
      π.proj π.proj_surjective (Q.pull 1)).mpr q)
  have r := g.regular.kernel_rat A.labelValid A.tapeValid w.property
  obtain ⟨t,m⟩ := A.budget (x := P.pull 1) w.property e hi
    ⟨Q.pull 1, hc.comp (TimeGroup.map _).continuous, .rfl⟩ (by simpa [mass_repeat] using hw.le) r
  refine ⟨(e.clear_iff _).mpr (wall_const A hi), A.kernel_rat_active w.property e r,
    t,m.trans ?_⟩
  rw [g.affine,A.mult,Profile.moment_pull _ _ onto₁,sub_sub_cancel,mass_repeat,
    one_mul,mul_comm]
  · rwa [mass_repeat,mass_repeat,lt_sub_iff_add_lt']
  · rw [mass_repeat]; exact (le_add_of_nonneg_left P.mass_nonneg).trans_lt hw

omit hi hq hc

omit [BillCore] in
private theorem booked {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    {U : Profile.Cell Unit} (h : Covers U P Q) (s : ℝ) :
    ∃ V : Profile.Cell G, V.layer s = (U.layer s).pull 1 ∧
      ∫ z in (V : Set _), ((Q.crossing P).pull 1) z ∂kappa G = P.mass * Q.moment := by
  open Set in
  let V : Profile.Cell G :=
    { carrier := TimeGroup.map 1 ⁻¹' U.carrier
      measurableSet := U.measurableSet.preimage (TimeGroup.map _).continuous.measurable
      compact := ((U.compact.image continuous_fst).prod isCompact_univ).closure_of_subset
        fun z hz => ⟨⟨TimeGroup.map 1 z,subset_closure hz,rfl⟩,trivial⟩ }
  refine ⟨V, ?_, ?_⟩
  · ext
    rw [Profile.pull_apply,Profile.Cell.coe_layer,Profile.Cell.coe_layer]
    rfl
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  · change ((Q.crossing P).pull (1 : G →ₜ* Unit)).mass = _
    rw [mass_repeat, Profile.mass_crossing,mul_comm]
  filter_upwards [mp_repeat.quasiMeasurePreserving.ae h] with z hz
  intro n
  change Q.interaction P (atTime z.1.toAdd) = 0
  rw [interact]
  exact integral_eq_zero_of_ae (by
    filter_upwards [hz.resolve_left n] with a ha
    rw [mul_assoc,ha,mul_zero,Pi.zero_apply])

include hi hq hc

theorem realized {k}
    (h : ∀ {w : NNReal}, P.mass + Q.mass < w → ∀ z, Formula A y i k w P Q z) :
    Budget A e.F (screen A e i P) (screen A e y Q)
      (fun r => d.negative i hi (r.pull 1)) P Q where
  budget hw := by
    obtain ⟨x,u⟩ := cash A hi e hq hc hw
    exact ⟨x.asRat,u⟩
  radix p w u hw le := by
    have a := NNReal.coe_le_coe.mpr le
    obtain ⟨x,_,t,f⟩ := cash A hi e hq hc hw
    obtain ⟨x',v,_,g⟩ := cash A hi e hq hc (hw.trans_le a)
    have b := (le_add_of_nonneg_right Q.mass_nonneg).trans hw.le
    exact bill _ (e.neutral_bundle _) (e.neutral_bundle _) x x' v
      ((col_screen A e i b).trans (col_screen A e i (b.trans a)).symm)
      (rad_screen A e i p le) (rad_screen A e y p le) t (f.trans g.symm)
  kill {w U s} hw cov cut := by
    obtain ⟨x,v,t,f⟩ := cash A hi e hq hc hw
    obtain ⟨V,g,m⟩ := booked (G := T.K) cov s
    rw [← g]
    refine ⟨(d.lines i hi).negative_le _, exhaust _ _ (d.lines i hi) V t cut.1
      ((Q.crossing P).pull 1) (m.trans f.symm) ?_⟩
    intro _ ζ
    refine ((d.evalLaws ζ).trace x.asRat v s).trans ?_
    let z := d.addr ζ
    have a : length A y i w P Q z s = Q.interaction P (atTime z.1.toAdd) :=
      ((h hw z).long cut).trans (interact ..).symm
    simp only [length, ((diag_heads hi z).good s).rk_top] at a
    exact a

end OAI.NumberTheory.Langlands.FundamentalCurve.Band
