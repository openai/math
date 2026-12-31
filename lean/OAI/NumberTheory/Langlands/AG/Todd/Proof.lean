module

public import OAI.NumberTheory.Langlands.AG.Todd.Certificate
public import OAI.NumberTheory.Langlands.AG.Todd.Equation
public import OAI.NumberTheory.Langlands.AG.Todd.Splitting

/-! Certificate proof. -/

public section

namespace OAI.NumberTheory.Langlands.AG.Todd

open Space ChowRat

variable {k : Type} [Field k] {X : Space k} {n : ℕ}

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  [TargetLocal (k := k) FiniteMap]

private lemma jet (sm : Smooth (toPt X)) (dim : PureDim X n)
    {B} (x : X B) :
    Jet p n ((QC.frobPull p X).obj ((QC.frobPush p X).obj (QC.unit X))) x := by
  obtain ⟨D, ⟨e⟩, nil, cot⟩ := fiber p (affine p sm) x
  have r := (rank_push p sm dim x).baseChange (QC.isBC_toFrobPull p _ x)
  exact ⟨D, ⟨e⟩, r.equiv e, nil, cot⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k] [ChernAPI k] [FlatCyclesAPI k]
  [HomogeneousSeeds (Space k)] [FlatAPI k] [ChowPointAPI k]

open PowerSeries in
omit [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  [TargetLocal (k := k) FiniteMap] in
private lemma record_inverse [QP X] (h : BSmooth (toPt X) n) (pos : Positive X)
    (L : QC.Line X) :
    recordHom pos (inverseFactor n (c1 L)) = factor (c1 L) := by
  let v := c1 L
  have d (j : ℕ) : (v ^ j).HasDegree j := by simpa using (c1_degree L).pow j
  have recd (j : ℕ) (r : ℚ) :
      recordHom pos (r • v ^ j) = monomial j (r • v ^ j) :=
    record_deg ((Op.graded _ _).smul_mem r (d j))
  apply ext
  intro i
  rw [inverseFactor, map_sum, map_sum, factor, coeff_mk]
  simp_rw [← show v = c1 L from rfl, recd, coeff_monomial]
  simp only [Finset.sum_ite_eq, Finset.mem_range]
  split
  · rw [Algebra.smul_def, mul_comm]
  · have e : v ^ i = 0 := by
      apply h.duality.ext
      have m := (d i).eval h.duality.degree
      rw [grade_eq_bot (fun x => by have := iDim_nonneg x; omega), Submodule.mem_bot] at m
      rw [m, Op.eval, Op.zero_act, LinearMap.zero_apply]
    rw [e, zero_mul]

variable [ChowCharge k] [QPFlatAPI k]
  [QPCycleAPI k] [ProjChowAPI k] [AffineHomotopyAPI k] [GComparison k] [GPushAPI k]
  [CapResolveAPI k] [ChargeAPI k] [ChargeRRAPI k] [ChargeScale k] [LineChargeAPI k]

lemma certificate (eqp : ringChar k = p) (v : AnchorRR k)
    [QP X] (sm : Smooth (toPt X)) (dim : PureDim X n) : Certificate X n := by
  have h := sm.bsmooth_pt dim
  constructor
  · rintro B x L _ sm' d dim' split
    let E : Bund X := ⟨_, QC.frobPush_unit_isBundle p sm⟩
    have hd := sm'.bsmooth_pt dim'
    have pos := positive_of_smooth hd
    have inject : Function.Injective (recordHom pos) := pos.injective
    apply inject
    rw [map_mul, map_one, map_prod]
    simp_rw [record_inverse hd]
    exact bridge isChar pos
      (equation p eqp v h E rfl) (jet p sm dim x) L split
  · obtain ⟨B, x, L, ⟨d, hd⟩, hi, hc⟩ := splitting p h
    obtain ⟨qp, s, e⟩ := (QPFlatAPI.smooth_pt _ _).mp hd
    exact ⟨B, x, L, qp, s, ⟨_, e⟩, hc, hi⟩

end OAI.NumberTheory.Langlands.AG.Todd
