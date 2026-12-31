module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RInfinityArrival
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Extensions.Filter.Tendsto
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Peano
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RInfinityWeight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conformal tubes, existence through edge and physical geodesic parametrization

Low-regularity ODE and asymptotic analysis for [V] R4.1–2.
Next (`Match`) we apply this machinery simultaneously in two completions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false

noncomputable section

open scoped Accelerate
open Set Filter Topology

@[expose] public section

/-!
## Low-regularity conformal geodesic tubes (V.R4)

In coordinates across the edge, parametrizing by the conformal factor itself.
Peano/compactness at this regularity (weighted Christoffel bound). In the canonical coordinates
there is even uniqueness back from prescribed terminal transverse state, by
looking at tangential momentum. At alternative boundaries only need uniqueness
with prescribed state at a positive parameter.
-/

section

/-- Conformal data in a coordinate patch (including across the boundary). -/
structure Rim where
  D : Set (X 4)
  openD : IsOpen D
  h : X 4 → Mat 4
  omega : X 4 → ℝ
  regular : ∀ x ∈ D, MetricAt 0 h x
  bound : ∀ x ∈ D, HalfBound h omega x
  inner_reg : ∀ x ∈ D, 0 < omega x → MetricAt 2 h x
  smooth : ∀ x ∈ D, CAt 2 omega x

namespace Rim
open Extensions

lemma eventually_choose {ι E : Type*} [Nonempty E] {l : Filter ι} {P : ι → E → Prop}
    (h : ∀ᶠ i in l, ∃ x, P i x) : ∃ f : ι → E, ∀ᶠ i in l, P i (f i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

abbrev State := X 4 × X 4
abbrev Path := C(ℝ, State)

variable (R : Rim)

def side := {x ∈ R.D | 0 ≤ R.omega x}
def edge := {x ∈ R.D | R.omega x = 0}
def inner := {x ∈ R.D | 0 < R.omega x}

def level (z : State) := R.omega z.1
def q (z : State) := -fderiv ℝ R.omega z.1 z.2
def mass (z : State) := (R.h z.1).bil z.2 z.2

def field (z : State) : State :=
  (-(R.q z)⁻¹) • (z.2, -(conn R.h z.1 z.2).mv z.2)

/-- Transverse null state, in interior or on edge. -/
structure Good (z : State) : Prop where
  dom : z.1 ∈ R.D
  level : 0 ≤ R.level z
  pos : 0 < R.q z
  null : R.mass z = 0

/-- Trace, in conformal state coordinates, with parameter the defining function. -/
structure Trace (p : Path) (b : ℝ) : Prop where
  good : ∀ ⦃s⦄, s ∈ Icc 0 b → R.Good (p s)
  level : ∀ ⦃s⦄, s ∈ Icc 0 b → R.level (p s) = s
  solves : ∀ ⦃s⦄, s ∈ Ioc 0 b → HasDerivAt p (R.field (p s)) s

/-- Compact family of conformal traces. -/
structure Tube where
  b : ℝ
  pos : 0 < b
  paths : Set Path
  compact : IsCompact paths
  traces : ∀ ⦃p⦄, p ∈ paths → R.Trace p b

def Full : Prop := ∀ x ∈ R.D, MetricAt 1 R.h x

/-- Extra horizontal C¹ and a horizontal tangent plane criterion on the edge. -/
structure Rigidity : Prop where
  full : R.Full
  horizontal : ∀ x ∈ R.edge, ∀ i : Fin 3, CAt 1 (pd i.succ R.h) x
  plane : ∀ x ∈ R.edge, ∀ v, fderiv ℝ R.omega x v = 0 ↔ v 0 = 0

lemma open_inner : IsOpen R.inner :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    inter_mem (R.openD.mem_nhds hx.1)
      ((R.smooth _ hx.1).continuousAt.eventually (lt_mem_nhds hx.2))

variable {z : State}

lemma level_c (hz : z.1 ∈ R.D) : ContinuousAt R.level z :=
  (R.smooth _ hz).continuousAt.comp continuousAt_fst

lemma q_reg (hz : z.1 ∈ R.D) : CAt 1 R.q z :=
  (((R.smooth _ hz).fderiv_c (l := 1) le_rfl).chain contDiffAt_fst).clm_apply
    contDiffAt_snd |>.neg

lemma mass_reg (hz : z.1 ∈ R.D) : CAt 0 R.mass z :=
  ((R.regular _ hz).reg.chain contDiffAt_fst).bil contDiffAt_snd contDiffAt_snd

private lemma field_reg {k} (hk : k ≤ 1) (hz : z.1 ∈ R.D)
    (pos : 0 < R.q z) (hr : MetricAt (k+1) R.h z.1) : CAt k R.field z :=
  (((R.q_reg hz).lower hk).inv pos.ne').neg.smul
    (contDiffAt_snd.prodMk ((conn_reg hr z.2).mv contDiffAt_snd).neg)

variable {p : Path} {s : ℝ}

lemma deriv_fst (hd : HasDerivAt p (R.field (p s)) s) :
    HasDerivAt (fun t => (p t).1) ((-(R.q (p s))⁻¹) • (p s).2) s :=
  hd.fst

lemma cov_snd (hd : HasDerivAt p (R.field (p s)) s) :
    Coord.CovAt R.h (p s).1 ((-(R.q (p s))⁻¹) • (p s).2) (fun t => (p t).2) 0 univ s := by
  rw [Coord.CovAt, conn_smul, Mat.smul_mv, zero_sub, ← smul_neg]
  exact hasDerivWithinAt_univ.mpr hd.snd

private lemma level_deriv
    (hd : HasDerivAt (fun t => (p t).1) ((-(R.q (p s))⁻¹) • (p s).2) s)
    (hm : (p s).1 ∈ R.D) (hq : 0 < R.q (p s)) :
    HasDerivAt (fun t => R.level (p t)) 1 s := by
  have ho := ((R.smooth _ hm).lower (show (1 : ℕ∞) ≤ 2 by decide)).diff1
  refine (ho.hasFDerivAt.comp_hasDerivAt s hd).congr_deriv ?_
  rw [map_smul, smul_eq_mul, neg_mul, ← mul_neg]
  exact inv_mul_cancel₀ hq.ne'

private lemma mass_deriv (hd : HasDerivAt p (R.field (p s)) s)
    (hm : MetricAt 1 R.h (p s).1) :
    HasDerivAt (fun t => R.mass (p t)) 0 s := by
  have h := (R.cov_snd hd).bil (R.cov_snd hd) hm
    (q := fun t => (p t).1) (R.deriv_fst hd).hasDerivWithinAt
  rw [Mat.bil_zero_left, Mat.bil_zero_right, add_zero, hasDerivWithinAt_univ] at h
  exact h

variable {R} {b : ℝ}

private lemma const {f : ℝ → ℝ} (c : ContinuousOn f (Icc 0 b))
    (h : ∀ t ∈ Ioc 0 b, HasDerivAt f 0 t)
    {t : ℝ} (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b) : f t = f s := by
  have aux {u} (hu : u ∈ Icc 0 b) : f u = f 0 := by
    rcases hu.1.eq_or_lt with e|pos
    · rw [← e]
    obtain ⟨_, _, eq⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) pos
      (c.mono (Icc_subset_Icc_right hu.2))
      (fun _ hv => h _ ⟨hv.1, (hv.2.trans_le hu.2).le⟩)
    simpa [pos.ne', sub_eq_zero] using eq.symm
  exact (aux ht).trans (aux hs).symm

/-!
Peano construction. To shoot up to the edge we use `t = s^(1/4)`.
The RHS extends continuously off the constraint `Ω = s`: use `4 t³`
in the position equation, but in the velocity equation use the weight
`4 Ω^(3/4)` as required to control the Christoffel symbols.
The consistent-position constraint is then a conserved quantity,
and on it we recover our equation and hence the second conserved
quantity (mass). Both constraints are closed, so imposing them does
not lose compactness of the family.
-/

open Quarter

private def rhs (R : Rim) (u : ℝ × State) : State :=
  let z := u.2
  let a := -(R.q z)⁻¹
  ( (4 * u.1 ^ 3) • a • z.2,
    a • -(speed (R.level z) • conn R.h z.1 z.2).mv z.2 )

private lemma continuous_rhs {t} (hz : z.1 ∈ R.D) (hq : 0 < R.q z) :
    ContinuousAt R.rhs (t, z) := by
  have cz : ContinuousAt Prod.snd (t, z) := continuousAt_snd
  have ca := (((R.q_reg hz).continuousAt.inv₀ hq.ne').neg).comp cz
  have cw := conn_weighted (R.bound _ hz) (R.smooth _ hz).continuousAt
    (fun pos => (R.inner_reg _ hz pos).lower (by decide)) z.2
  have mv := (cw.comp (f := Prod.snd) (x := (t,z)) cz).tendsto.mv cz.snd.tendsto
  exact ((continuousAt_const.mul (continuousAt_fst.pow 3)).smul
    (ca.smul cz.snd)).prodMk (ca.tendsto.smul mv.neg)

private structure Candidate (R : Rim) (p : Path) (b : ℝ) : Prop where
  stays : ∀ s ∈ Icc 0 b, (p s).1 ∈ R.D ∧ 0 < R.q (p s)
  ode : ∀ s ∈ Ioc 0 b, HasDerivAt p ((speed s)⁻¹ • R.rhs (root s, p s)) s

private lemma candidates (hz : R.Good z) :
    ∃ b : ℝ, 0 < b ∧ ∃ K : Set Path, IsCompact K ∧
      (∀ p ∈ K, Candidate R p b) ∧
      ∀ᶠ y in 𝓝 z, ∀ s ∈ Icc 0 b, ∃ p ∈ K, p s = y := by
  let S := {y : State | y.1 ∈ R.D ∧ 0 < R.q y}
  have hn : S ∈ 𝓝 z := inter_mem (continuousAt_fst (R.openD.mem_nhds hz.dom))
    ((R.q_reg hz.dom).continuousAt.eventually (lt_mem_nhds hz.pos))
  have hc : ContinuousOn R.rhs (Prod.snd ⁻¹' S) :=
    fun _ h => (continuous_rhs h.1 h.2).continuousWithinAt
  obtain ⟨P⟩ := Peano.exists_pool hc hn
  let f : C(Path, Path) := ContinuousMap.curry
    ⟨fun z => z.1 (root z.2), continuous_fst.eval (continuous_root.comp continuous_snd)⟩
  have m := maps_root P.pos.le
  refine ⟨_, pow_pos P.pos 4, _, P.compact.image f.continuous, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨fun _ hs => P.stays p hp (m hs), fun s hs => ?_⟩
    exact (P.solves p hp _ (m ⟨hs.1.le, hs.2⟩)).scomp s (deriv_root hs.1)
  · filter_upwards [P.fills] with y h s hs
    obtain ⟨p, hp, e⟩ := h _ (m hs)
    exact ⟨_, ⟨p, hp, rfl⟩, e⟩

private lemma candidate_trace (hp : Candidate R p b) (hs : s ∈ Icc 0 b)
    (h : R.level (p s) = s) (hm : R.mass (p s) = 0) : R.Trace p b := by
  have level' {t} (ht : t ∈ Icc 0 b) : R.level (p t) = t := by
    suffices R.level (p t) - t = R.level (p s) - s by
      simpa [h, sub_eq_zero] using this
    refine const (f := fun u => R.level (p u) - u) (fun _ hu => ?_) ?_ hs ht
    · exact ((R.level_c (hp.stays _ hu).1).comp
        p.continuous.continuousAt).continuousWithinAt.sub continuousWithinAt_id
    · intro u hu
      obtain ⟨m, pos⟩ := hp.stays u ⟨hu.1.le, hu.2⟩
      have dx : HasDerivAt (fun t => (p t).1)
          ((speed u)⁻¹ • speed u • (-(R.q (p u))⁻¹) • (p u).2) u :=
        (hp.ode u hu).fst
      have a := R.level_deriv (dx.congr_deriv
        (inv_smul_smul₀ (speed_pos hu.1).ne' _)) m pos
      exact (a.sub (hasDerivAt_id' u)).congr_deriv (sub_self _)
  have solves {t} (ht : t ∈ Ioc 0 b) : HasDerivAt p (R.field (p t)) t := by
    have eq : R.rhs (root t, p t) = speed t • R.field (p t) := by
      refine Prod.ext rfl ?_
      simp only [rhs, field, Prod.smul_snd, Mat.smul_mv, level' ⟨ht.1.le, ht.2⟩,
        ← smul_neg]
      rw [smul_comm (speed t)]
    have d := hp.ode t ht
    rwa [eq, inv_smul_smul₀ (speed_pos ht.1).ne'] at d
  refine ⟨fun t ht => ?_, @level', @solves⟩
  obtain ⟨m, pos⟩ := hp.stays t ht
  refine ⟨m, ht.1.trans_eq (level' ht).symm, pos, ?_⟩
  refine (const (f := fun u => R.mass (p u)) (fun _ hu => ?_) ?_ hs ht).trans hm
  · exact ((R.mass_reg (hp.stays _ hu).1).continuousAt.comp
      p.continuous.continuousAt).continuousWithinAt
  · intro u hu
    have a := Ioc_subset_Icc_self hu
    exact R.mass_deriv (solves hu) ((R.inner_reg _ (hp.stays u a).1
      (hu.1.trans_eq (level' a).symm)).lower (by decide))

/-- Contains traces passing through all good states near z. -/
def Tube.Plenary (U : R.Tube) (z : State) : Prop :=
  ∀ᶠ y in 𝓝 z, R.Good y → R.level y ≤ U.b ∧ ∃ p ∈ U.paths, p (R.level y) = y

lemma Tube.Plenary.near {U : R.Tube} (h : U.Plenary z) :
    ∀ᶠ y in 𝓝 z, U.Plenary y := eventually_eventually_nhds.mpr h

theorem exists_tube (hz : R.Good z) (hz0 : R.level z = 0) :
    ∃ U : R.Tube, U.Plenary z ∧ ∃ p ∈ U.paths, p 0 = z := by
  suffices ∃ U : R.Tube, U.Plenary z by
    obtain ⟨U, pl⟩ := this
    obtain ⟨_, p, hp, e⟩ := Filter.Eventually.self_of_nhds pl hz
    rw [hz0] at e
    exact ⟨U, pl, p, hp, e⟩
  obtain ⟨b, hb, K, compact, stays, fills⟩ := candidates hz
  have h0 : 0 ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  let err (p : Path) := (R.level (p 0), R.mass (p 0))
  have ce : ContinuousOn err K := by
    intro p hp
    have e : ContinuousAt (fun p : Path => p 0) p :=
      continuousAt_id.eval continuousAt_const
    have he := ((stays p hp).stays 0 h0).1
    have c1 := (R.level_c he).comp (f := fun p : Path => p 0) e
    have c2 := (R.mass_reg he).continuousAt.comp (f := fun p : Path => p 0) e
    exact (c1.prodMk c2).continuousWithinAt
  let L := {p ∈ K | err p = (0, 0)}
  have ck : IsCompact L :=
    compact.of_isClosed_subset
      (ce.preimage_isClosed_of_isClosed compact.isClosed isClosed_singleton) inter_subset_left
  have tr {p} (hp : p ∈ L) : R.Trace p b :=
    candidate_trace (stays _ hp.1) h0 (congrArg Prod.fst hp.2) (congrArg Prod.snd hp.2)
  refine ⟨⟨b, hb, L, ck, @tr⟩, ?_⟩
  filter_upwards [fills, (R.level_c hz.dom).eventually (ge_mem_nhds (hz0.trans_lt hb))]
    with y hy bound good
  have ht : R.level y ∈ Icc 0 b := ⟨good.level, bound⟩
  obtain ⟨p, hp, e⟩ := hy _ ht
  have t := candidate_trace (stays p hp) ht (congrArg R.level e)
    ((congrArg R.mass e).trans good.null)
  exact ⟨bound, p, ⟨hp, Prod.ext (t.level h0) (t.good h0).null⟩, e⟩

/-! ### Uniqueness -/

private lemma auto_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x : E} (hf : CAt 1 f x) (t : ℝ) :
    Ode.Regular (fun _ => f) t x :=
  Ode.regular_of_contDiffAt (hf.chain (f := Prod.snd) (x := (t, x)) contDiffAt_snd) (by simp)

private lemma sol (hp : R.Trace p b) : Ode.Sol (fun _ => R.field) p (Ioc 0 b) := by
  intro t ht
  have ht' := Ioc_subset_Icc_self ht
  have g := hp.good ht'
  have hz : 0 < R.omega (p t).1 := ht.1.trans_eq (hp.level ht').symm
  exact ⟨auto_reg (R.field_reg le_rfl g.dom g.pos (R.inner_reg _ g.dom hz)) t,
    (hp.solves ht).hasDerivWithinAt⟩

theorem Trace.unique_inner {p' : Path} (hp : R.Trace p b) (hp' : R.Trace p' b)
    (hs : s ∈ Ioc 0 b) (he : p s = p' s) : EqOn p p' (Icc 0 b) := by
  rw [← closure_Ioc (hs.1.trans_le hs.2).ne]
  exact ((sol hp).unique (sol hp') ordConnected_Ioc hs he).closure p.continuous p'.continuous

/-!
For uniqueness from terminal states we exploit C¹ regularity of the tangential
metric derivatives. Deal with rougher normal derivatives *without* changing
curve parameter or estimating mixed derivatives: use as new state
(position, mass, spatial momenta). These are local coordinates near the
transverse states of interest (IFT), and in these variables the ODE
field is C¹. The equation for spatial momenta uses only spatial metric
derivatives; there's no need to evolve the remaining momentum.
-/

private def mom (R : Rim) (z : State) := (R.h z.1).mv z.2

private def pack (R : Rim) (z : State) : State :=
  (z.1, X.cons (R.mass z) (X.tail (R.mom z)))

private abbrev cons := (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

private lemma pack_reg (reg : R.Full) (hz : R.Good z) : CAt 1 R.pack z := by
  have c := (reg _ hz.dom).reg.chain (f := Prod.fst) (x := z) contDiffAt_fst
  have cm : CAt 1 R.mass z := c.bil contDiffAt_snd contDiffAt_snd
  exact contDiffAt_fst.prodMk (CAt.clm (cm.prodMk
    ((c.mv contDiffAt_snd).clm (X.tailL 3))) cons)

private lemma pack_deriv {R : Rim} (c : ℝ → State) {t : ℝ} {v w : X 4} {a : ℝ}
    (dx : HasDerivAt (fun s => (c s).1) v t)
    (dm : HasDerivAt (R.mass ∘ c) a t)
    (dp : HasDerivAt (R.mom ∘ c) w t) :
    HasDerivAt (R.pack ∘ c) (v, X.cons a (X.tail w)) t :=
  dx.prodMk (cons.hasFDerivAt.comp_hasDerivAt t
    (dm.prodMk ((X.tailL 3).hasFDerivAt.comp_hasDerivAt t dp)))

/-- In the kernel, first the position variation vanishes.
So differentiating mass and momentum we may treat the metric as constant,
and these differentials at velocity v are `2 v⋅r` and r respectively,
with r the lowered velocity variation. -/
private lemma injective (reg : R.Full) (hz : R.Good z) (ne : z.2 0 ≠ 0) :
    Function.Injective (fderiv ℝ R.pack z) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨v, w⟩ e
  obtain ⟨c, rfl, dc⟩ : ∃ c, z = c (0 : ℝ) ∧ HasDerivAt c (v, w) 0 := by
    refine ⟨fun t => z + t • (v, w), by simp, ?_⟩
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (v, w)).const_add z)
  have d := (pack_reg reg hz).diff1.hasFDerivAt.comp_hasDerivAt 0 dc
  rw [e] at d
  have dx0 : HasDerivAt (fun t => (c t).1) v 0 := dc.fst
  have ev : v = 0 := dx0.unique d.fst
  subst v
  have g := reg _ hz.dom
  have dx : HasDerivWithinAt (fun t => (c t).1) 0 univ 0 := dx0.hasDerivWithinAt
  have cov : Coord.CovAt R.h (c 0).1 0 (fun t => (c t).2) w univ 0 := by
    rw [Coord.CovAt, conn_zero, Mat.zero_mv, sub_zero]
    exact dc.hasDerivWithinAt.snd
  have m := cov.bil (q := fun t => (c t).1) cov g dx
  rw [g.symm.self_of_nhds.bil w, ← two_mul, Mat.bil_eq_dot] at m
  let r := (R.h (c 0).1).mv w
  have j := (Coord.covAt_iff_coAt (q := fun t => (c t).1) g dx).mp cov
  rw [Coord.CoAt, conn_zero, Mat.tp_zero, Mat.zero_mv, add_zero] at j
  have e' := (pack_deriv (R := R) c dx0 (hasDerivWithinAt_univ.mp m)
    (hasDerivWithinAt_univ.mp j)).unique d
  have zero : X.cons (2 * ((c 0).2 ⬝ᵥ r)) (X.tail r) = 0 := congrArg Prod.snd e'
  have tail : X.tail r = 0 := by simpa using congrArg X.tail zero
  rw [X.dot_tail, tail] at zero
  have h0 : r = 0 := X.ext_tail (by simpa [ne] using congrFun zero 0) (by simp [tail])
  refine Prod.ext rfl ?_
  change w = 0
  unfold r at h0
  rw [← Mat.inv_mv_mv g.det w, h0, Mat.mv_zero]

private def spatial (R : Rim) (z : State) : X 3 :=
  (-(R.q z)⁻¹) • fun i => (pd i.succ R.h z.1).bil z.2 z.2 / 2

private def velocity (R : Rim) (z : State) : State :=
  ((-(R.q z)⁻¹) • z.2, X.cons 0 (R.spatial z))

private lemma velocity_reg (rig : R.Rigidity) (hz : R.Good z) (he : R.level z = 0) :
    CAt 1 R.velocity z := by
  have cq := ((R.q_reg hz.dom).inv hz.pos.ne').neg
  have c : CAt 1 R.spatial z := cq.smul (CAt.pi_iff.mpr (fun i => by
    have h := rig.horizontal _ ⟨hz.dom, he⟩ i
    exact ((h.chain contDiffAt_fst).bil contDiffAt_snd contDiffAt_snd).div_const _))
  exact (cq.smul contDiffAt_snd).prodMk (CAt.clm (contDiffAt_const.prodMk c) cons)

private lemma packed_deriv (reg : R.Full)
    (d : HasDerivAt p (R.field (p s)) s) (m : (p s).1 ∈ R.D) :
    HasDerivAt (R.pack ∘ p) (R.velocity (p s)) s := by
  let x t := (p t).1
  let v t := (p t).2
  let a := -(R.q (p s))⁻¹
  have g := reg _ m
  have ham := (Coord.hamAt_mv (x := x) (v := v) (t := s) (a := a) g).mpr
    ⟨(R.deriv_fst d).hasDerivWithinAt, R.cov_snd d⟩
  have full := hasDerivWithinAt_univ.mp (Coord.hamAt_iff.mp ham)
  let force := (Coord.fullRhs R.h (x s, (R.h (x s)).mv (v s))).2
  have eq : R.spatial (p s) = X.tail (a • force) := by
    unfold spatial
    rw [X.tail_smul]
    congr 1
    ext i
    change _ = force i.succ
    dsimp [force]
    rw [Coord.fullRhs_snd g, Mat.inv_mv_mv g.det]
  rw [velocity, eq]
  exact pack_deriv p (R.deriv_fst d) (R.mass_deriv d g) full.snd

private lemma packed_deriv_within (rig : R.Rigidity) (hb : 0 < b) (hp : R.Trace p b)
    (hs : s ∈ Icc 0 b) :
    HasDerivWithinAt (R.pack ∘ p) (R.velocity (p s)) (Icc 0 b) s := by
  have d {t} (ht : t ∈ Ioc 0 b) :=
    packed_deriv rig.full (hp.solves ht) (hp.good ⟨ht.1.le, ht.2⟩).dom
  rcases hs.1.eq_or_lt with e|pos
  · subst s
    have hz := hp.good hs
    have c := ((pack_reg rig.full hz).continuousAt.comp p.continuous.continuousAt)
    refine (hasDerivWithinAt_Ici_of_tendsto_deriv ?_
      c.continuousWithinAt (Ioc_mem_nhdsGT hb) ?_).mono Icc_subset_Ici_self
    · exact fun _ h => (d h).differentiableAt.differentiableWithinAt
    · have a := (velocity_reg rig hz (hp.level hs)).continuousAt.comp p.continuous.continuousAt
      refine (a.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioc_mem_nhdsGT hb] with t ht using (d ht).deriv.symm
  · exact (d ⟨pos, hs.2⟩).hasDerivWithinAt

theorem Trace.unique_terminal (rig : R.Rigidity) {p' : Path}
    (hb : 0 < b) (hp : R.Trace p b) (hp' : R.Trace p' b) (he : p 0 = p' 0) :
    EqOn p p' (Icc 0 b) := by
  have h0 : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  have hz := hp.good h0
  have l := hp.level h0
  have reg := pack_reg rig.full hz
  have transverse : (p 0).2 0 ≠ 0 :=
    fun e => hz.pos.ne' (neg_eq_zero.mpr ((rig.plane _ ⟨hz.dom, l⟩ _).mpr e))
  obtain ⟨g, cg, inv, _⟩ := CAt.exists_inverse reg le_rfl (injective rig.full hz transverse)
  let f := R.velocity ∘ g
  have cf : CAt 1 f (R.pack (p 0)) := by
    apply CAt.chain _ cg
    rw [inv.self_of_nhds]
    exact velocity_reg rig hz l
  let S := {z | g (R.pack z) = z ∧ CAt 1 f (R.pack z)}
  have near : S ∈ 𝓝 (p 0) := inv.and (reg.continuousAt.eventually (CAt.ev_nat (n := 1) cf))
  obtain ⟨t, ht, sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (inter_mem (Icc_mem_nhdsGE hb) (mem_nhdsWithin_of_mem_nhds
      (inter_mem (p.continuous.continuousAt near)
        (p'.continuous.continuousAt (show S ∈ 𝓝 (p' 0) by rwa [← he])))))
  have sol' {q : Path} (tr : R.Trace q b) (here : MapsTo q (Icc 0 t) S) :
      Ode.Sol (fun _ => f) (R.pack ∘ q) (Icc 0 t) := by
    intro s hs
    refine ⟨auto_reg (here hs).2 s, ?_⟩
    change HasDerivWithinAt _ (R.velocity (g (R.pack (q s)))) _ _
    rw [(here hs).1]
    have bs := (sub hs).1
    exact (packed_deriv_within rig hb tr bs).mono fun _ h => (sub h).1
  have ht' := right_mem_Icc.mpr ht.le
  have eq : R.pack (p t) = R.pack (p' t) :=
    (sol' hp (fun _ h => (sub h).2.1)).unique (sol' hp' (fun _ h => (sub h).2.2))
      ordConnected_Icc (left_mem_Icc.mpr ht.le) (congrArg R.pack he) ht'
  obtain ⟨bt, ⟨i, _⟩, ⟨j, _⟩⟩ := sub ht'
  exact hp.unique_inner hp' ⟨ht, bt.2⟩ (i.symm.trans ((congrArg g eq).trans j))

end Rim
end

/-!
## Clocks on transverse tubes (V.R4)

Parameter `s = Ω` on traces decreases towards arrival. Physical time t
(affine, with physical tangent `Ω² v` for conformal velocity v)
satisfies `dt/d(1/s) = rate = 1/(-dΩ(v))`. Need `t s → terminal rate`
(product), uniformly as we vary both trace and interior anchor
(origin of t). Cauchy mean value between s and r gives an interpolation
formula: the product at s is a blend of the product at r and an intermediate
rate value. First r the anchor gives uniform boundedness, then r=√s the limit.

Then invert the time function to reparametrize as a physical geodesic.
-/

namespace Rim

variable {R : Rim} {p : Path} {U : R.Tube}

def rate (R : Rim) (p : Path) (s : ℝ) := (R.q (p s))⁻¹

/-- Elapsed physical affine time, from anchor a to level s. -/
def time (R : Rim) (p : Path) (a s : ℝ) :=
  ∫ r in a..s, (-R.q (p r) * r^2)⁻¹

@[simp] theorem time_self (R : Rim) (p : Path) (a : ℝ) : R.time p a a = 0 := by simp [time]

theorem rate_cont {s : ℝ} (h : R.Good (p s)) :
    ContinuousAt (fun z : Path × ℝ => R.rate z.1 z.2) (p, s) :=
  (((R.q_reg h.dom).continuousAt).comp (x := (p, s)) (f := fun z : Path × ℝ => z.1 z.2)
    (continuousAt_fst.eval continuousAt_snd)).inv₀ h.pos.ne'

variable (U)

namespace Tube

theorem zero : (0 : ℝ) ∈ Icc 0 U.b := left_mem_Icc.mpr U.pos.le

theorem bound : ∃ C : ℝ, ∀ p ∈ U.paths, ∀ s ∈ Icc 0 U.b, ‖R.rate p s‖ ≤ C := by
  obtain ⟨C, hC⟩ := (U.compact.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun z : Path × ℝ => R.rate z.1 z.2)
    (fun z hz => (rate_cont ((U.traces hz.1).good hz.2)).continuousWithinAt)
  exact ⟨C, fun p hp s hs => hC (p, s) ⟨hp, hs⟩⟩

local notation "I" => (Ioo 0 U.b)

variable {a s r : ℝ}

theorem deriv_time (hp : p ∈ U.paths) (ha : a ∈ I) (hs : s ∈ I) :
    HasStrictDerivAt (R.time p a) ((-R.q (p s) * s^2)⁻¹) s := by
  have c : ContinuousOn (fun r => (-R.q (p r) * r^2)⁻¹) I := by
    intro r hr
    have g := (U.traces hp).good (Ioo_subset_Icc_self hr)
    have c := (R.q_reg g.dom).continuousAt.comp p.continuous.continuousAt
    exact ((c.neg.mul (continuousAt_id.pow 2)).inv₀
      (mul_ne_zero (neg_ne_zero.mpr g.pos.ne') (pow_ne_zero _ hr.1.ne'))).continuousWithinAt
  exact intervalIntegral.integral_hasStrictDerivAt_right
    (c.mono (ordConnected_Ioo.uIcc_subset ha hs)).intervalIntegrable
    (c.stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (c.continuousAt (isOpen_Ioo.mem_nhds hs))

theorem negative (hp : p ∈ U.paths) (hs : s ∈ I) : (-R.q (p s) * s^2)⁻¹ < 0 :=
  inv_neg''.mpr (mul_neg_of_neg_of_pos
    (neg_neg_of_pos ((U.traces hp).good (Ioo_subset_Icc_self hs)).pos) (pow_pos hs.1 _))

theorem time_cont (hp : p ∈ U.paths) (ha : a ∈ I) : ContinuousOn (R.time p a) I :=
  fun _ hs => (U.deriv_time hp ha hs).hasDerivAt.continuousAt.continuousWithinAt

theorem time_anti (hp : p ∈ U.paths) (ha : a ∈ I) : StrictAntiOn (R.time p a) I := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo ..) (U.time_cont hp ha) ?_
  intro s hs
  rw [(U.deriv_time hp ha (interior_subset hs)).hasDerivAt.deriv]
  exact U.negative hp (interior_subset hs)

/-! Uniform clock asymptotics. -/

lemma interpolates (hp : p ∈ U.paths) (ha : a ∈ I)
    (hs : s ∈ I) (hr : r ∈ I) (le : s ≤ r) :
    ∃ t ∈ Icc s r, R.time p a s * s =
      (s/r) * (R.time p a r * r) + (1 - s/r) * R.rate p t := by
  have sp := hs.1
  have rp := hr.1
  rcases le.eq_or_lt with rfl | lt
  · exact ⟨s, ⟨le_rfl, le_rfl⟩, by rw [div_self sp.ne']; ring⟩
  have sub := ordConnected_Ioo.out hs hr
  obtain ⟨t, ht, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ lt
    ((U.time_cont hp ha).mono sub)
    (fun _ h => (U.deriv_time hp ha (sub (Ioo_subset_Icc_self h))).hasDerivAt)
    (fun x => x⁻¹) _
    (continuousOn_id.inv₀ (fun _ h => (sub h).1.ne'))
    (fun _ h => hasDerivAt_inv (sp.trans h.1).ne')
  have tp := sp.trans ht.1
  have qp := ((U.traces hp).good
    (Ioo_subset_Icc_self (sub (Ioo_subset_Icc_self ht)))).pos
  refine ⟨t, Ioo_subset_Icc_self ht, ?_⟩
  rw [rate]
  field_simp at e ⊢
  linarith only [e]

lemma time_bound : ∃ C : ℝ, ∀ p ∈ U.paths, ∀ a ∈ I, ∀ s ∈ I, s ≤ a →
    ‖R.time p a s * s‖ ≤ C := by
  obtain ⟨C, hC⟩ := U.bound
  refine ⟨C, fun p hp a ha s hs le => ?_⟩
  obtain ⟨t, ht, e⟩ := U.interpolates hp ha hs ha le
  have nn := sub_nonneg.mpr ((div_le_one ha.1).mpr le)
  rw [e, time_self, zero_mul, mul_zero, zero_add, norm_mul, Real.norm_of_nonneg nn]
  refine (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (div_pos hs.1 ha.1).le)).trans ?_
  exact hC p hp t (Ioo_subset_Icc_self (ordConnected_Ioo.out hs ha ht))

variable {ι : Type*} {l : Filter ι} {P : ι → Path} {S A : ι → ℝ}

/-- Joint convergence on the level interval. No convergence required on the
arbitrary continuation outside that interval (only uniqueness inside matters). -/
structure Trends (P : ι → Path) (l : Filter ι) (p : Path) : Prop where
  base : p ∈ U.paths
  mem : ∀ᶠ i in l, P i ∈ U.paths
  eval : ∀ {A : ι → ℝ} {a}, a ∈ Icc 0 U.b → Tendsto A l (𝓝 a) →
    Tendsto (fun i => P i (A i)) l (𝓝 (p a))

variable {U}

/-- Lift a convergent family of states to a convergent family of traces. -/
lemma Plenary.lift {Z : ι → State} (hp : p ∈ U.paths) (ha : a ∈ Icc 0 U.b)
    (uniq : ∀ p' ∈ U.paths, p' a = p a → EqOn p' p (Icc 0 U.b))
    (h : U.Plenary (p a))
    (hz : Tendsto Z l (𝓝 (p a))) (ez : ∀ᶠ i in l, R.Good (Z i)) :
    Tendsto (R.level ∘ Z) l (𝓝 a) ∧
      ∃ P, U.Trends P l p ∧ ∀ᶠ i in l, P i (R.level (Z i)) = Z i := by
  have hl : Tendsto (R.level ∘ Z) l (𝓝 a) := by
    rw [← (U.traces hp).level ha]
    exact ((R.level_c ((U.traces hp).good ha).dom).tendsto.comp hz)
  obtain ⟨P, e⟩ := eventually_choose ((ez.and (hz.eventually h)).mono
    fun _ hi => (hi.2 hi.1).2)
  have mem := e.mono fun _ hi => hi.1
  have eq := e.mono fun _ hi => hi.2
  refine ⟨hl, P, ⟨hp, mem, fun {T t} ht lim => ?_⟩, eq⟩
  refine (tendsto_iff_ultrafilter ..).mpr fun g hg => ?_
  obtain ⟨q, hq, tend⟩ := isCompact_iff_ultrafilter_le_nhds.mp U.compact (g.map P)
    (le_principal_iff.mpr (hg mem))
  change Tendsto P g (𝓝 q) at tend
  have anchor : q a = p a := tendsto_nhds_unique
    ((tend.eval (hl.mono_left hg)).congr' (eq.filter_mono hg)) (hz.mono_left hg)
  rw [← uniq q hq anchor ht]
  exact tend.eval (lim.mono_left hg)

lemma Plenary.back (rig : R.Rigidity) {Z : ι → State}
    (hp : p ∈ U.paths) (pl : U.Plenary (p 0))
    (hz : Tendsto Z l (𝓝 (p 0))) (ez : ∀ᶠ i in l, R.Good (Z i)) :
    Tendsto (R.level ∘ Z) l (𝓝 0) ∧
      ∃ p', U.Trends p' l p ∧ ∀ᶠ i in l, p' i (R.level (Z i)) = Z i :=
  pl.lift hp U.zero
    (fun _ hm => Trace.unique_terminal rig U.pos (U.traces hm) (U.traces hp)) hz ez

theorem Trends.asymptotic (tr : U.Trends P l p)
    (ha : a ∈ I) (hA : Tendsto A l (𝓝 a)) (hS : Tendsto S l (𝓝 0)) (eS : ∀ᶠ i in l, 0 < S i) :
    Tendsto (fun i => R.time (P i) (A i) (S i) * S i) l (𝓝 (R.rate p 0)) := by
  obtain ⟨C, hC⟩ := U.time_bound
  let r i := Real.sqrt (S i)
  let error i := r i * (R.time (P i) (A i) (r i) * r i)
  have root : Tendsto r l (𝓝 0) := by simpa using hS.sqrt
  have ev : ∀ᶠ i in l, ∃ t ∈ Icc (S i) (r i),
      R.time (P i) (A i) (S i) * S i = error i + (1 - r i) * R.rate (P i) t ∧
      ‖error i‖ ≤ r i * C := by
    filter_upwards [tr.mem, hA.eventually (isOpen_Ioo.mem_nhds ha), eS, root.eventually_lt hA ha.1,
      hS.eventually (ge_mem_nhds zero_lt_one)] with i hpi hai sp lt le1
    have rp : 0 < r i := Real.sqrt_pos.mpr sp
    have ri : r i ∈ I := ⟨rp, lt.trans hai.2⟩
    have le : S i ≤ r i := Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_left sp.le le1)
    have si : S i ∈ I := ⟨sp, le.trans_lt ri.2⟩
    obtain ⟨t, ht, e⟩ := U.interpolates hpi hai si ri le
    have sq : r i * r i = S i := Real.mul_self_sqrt sp.le
    rw [(div_eq_iff rp.ne').mpr sq.symm] at e
    refine ⟨t, ht, e, ?_⟩
    unfold error
    rw [norm_mul, Real.norm_of_nonneg rp.le]
    exact mul_le_mul_of_nonneg_left (hC _ hpi _ hai _ ri lt.le) rp.le
  obtain ⟨t, ht⟩ := eventually_choose ev
  have lv := tendsto_of_tendsto_of_tendsto_of_le_of_le' hS root
    (ht.mono fun _ h => h.1.1) (ht.mono fun _ h => h.1.2)
  have err : Tendsto error l (𝓝 0) :=
    squeeze_zero_norm' (ht.mono fun _ h => h.2.2) (by simpa using root.mul_const C)
  have g := (U.traces tr.base).good U.zero
  have lim : Tendsto (fun i => R.rate (P i) (t i)) l (𝓝 (R.rate p 0)) :=
    ((R.q_reg g.dom).continuousAt.tendsto.comp (tr.eval U.zero lv)).inv₀ g.pos.ne'
  simpa using (err.add ((root.const_sub 1).mul lim)).congr' (ht.mono fun _ h => h.2.1.symm)

theorem rate_pos (U : R.Tube) (hp : p ∈ U.paths) : 0 < R.rate p 0 :=
  inv_pos.mpr ((U.traces hp).good U.zero).pos

theorem Trends.endless (tr : U.Trends P l p)
    (ha : a ∈ I) (hA : Tendsto A l (𝓝 a)) (hS : Tendsto S l (𝓝 0)) (eS : ∀ᶠ i in l, 0 < S i) :
    Tendsto (fun i => R.time (P i) (A i) (S i)) l atTop := by
  have it : Tendsto (fun i => (S i)⁻¹) l atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hS, eS⟩)
  refine ((tr.asymptotic ha hA hS eS).pos_mul_atTop (U.rate_pos tr.base) it).congr' ?_
  filter_upwards [eS] with i hi using mul_inv_cancel_right₀ hi.ne' _

variable (U)

/-- Parameter at the given time (in particular at all times ≥ 0). -/
def mark (p : Path) (a : ℝ) := Function.invFunOn (R.time p a) I

theorem mark_time (hp : p ∈ U.paths) (ha : a ∈ I) (hs : s ∈ I) :
    U.mark p a (R.time p a s) = s :=
  (U.time_anti hp ha).injOn.leftInvOn_invFunOn hs

theorem mark_zero (hp : p ∈ U.paths) (ha : a ∈ I) :
    U.mark p a 0 = a := by
  simpa using U.mark_time hp ha ha

variable {t : ℝ}

theorem marked (hp : p ∈ U.paths) (ha : a ∈ I) (ht : 0 ≤ t) :
    U.mark p a t ∈ I ∧ R.time p a (U.mark p a t) = t ∧ U.mark p a t ≤ a := by
  have tr : U.Trends (fun _ => p) (𝓝[>] (0:ℝ)) p :=
    ⟨hp, eventually_const.mpr hp, fun _ h => p.continuous.continuousAt.tendsto.comp h⟩
  have htend : Tendsto (R.time p a) (𝓝[>] 0) atTop :=
    tr.endless ha tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin
  obtain ⟨s, hs, hst⟩ :=
    ((show ∀ᶠ s in 𝓝[>] 0, s ∈ Ioc 0 a from Ioc_mem_nhdsGT ha.1).and
      (htend.eventually (eventually_ge_atTop t))).exists
  have sub : Icc s a ⊆ I := fun _ hr => ⟨hs.1.trans_le hr.1, hr.2.trans_lt ha.2⟩
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc' hs.2 ((U.time_cont hp ha).mono sub)
    (show t ∈ _ from ⟨by rwa [time_self], hst⟩)
  rw [U.mark_time hp ha (sub hr)]
  exact ⟨sub hr, rfl, hr.2⟩

theorem mark_deriv (hp : p ∈ U.paths) (ha : a ∈ I) (ht : 0 ≤ t) :
    HasDerivAt (U.mark p a) (-R.q (p (U.mark p a t)) * U.mark p a t ^ 2) t := by
  obtain ⟨hs, e, _⟩ := U.marked hp ha ht
  have d := (U.deriv_time hp ha hs).to_local_left_inverse (U.negative hp hs).ne
    (g := U.mark p a) (by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with _ using U.mark_time hp ha)
  rw [e, inv_inv] at d
  exact d.hasDerivAt

theorem mark_tendsto (eP : ∀ᶠ i in l, P i ∈ U.paths) (eA : ∀ᶠ i in l, A i ∈ I)
    {t : ι → ℝ} (ht : Tendsto t l atTop) :
    Tendsto (fun i => U.mark (P i) (A i) (t i)) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := U.time_bound
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop ht (a := C))
  filter_upwards [eP, eA, ht.eventually (eventually_gt_atTop 0)] with i hp ha ti
  obtain ⟨hs, e, le⟩ := U.marked hp ha ti.le
  have h := hC _ hp _ ha _ hs le
  rw [e, norm_mul, Real.norm_of_nonneg ti.le] at h
  exact (le_div_iff₀' ti).mpr h

/-- Trace “playing” on the physical clock. -/
def play (p : Path) (a t : ℝ) := p (U.mark p a t)

theorem play_time (hp : p ∈ U.paths) (ha : a ∈ I) (hs : s ∈ I) :
    U.play p a (R.time p a s) = p s := by rw [play, U.mark_time hp ha hs]

theorem play_zero (hp : p ∈ U.paths) (ha : a ∈ I) :
    U.play p a 0 = p a := by rw [play, U.mark_zero hp ha]

theorem play_tendsto (hp : p ∈ U.paths) (ha : a ∈ I) :
    Tendsto (U.play p a) atTop (𝓝 (p 0)) :=
  (p.continuous.tendsto 0).comp
    (U.mark_tendsto (eventually_const.mpr hp) (eventually_const.mpr ha) tendsto_id)

theorem Trends.play {U : R.Tube} (tr : U.Trends P l p)
    (ha : a ∈ Ioo 0 U.b) (hA : Tendsto A l (𝓝 a))
    {t : ι → ℝ} (ht : Tendsto t l atTop) :
    Tendsto (fun i => U.play (P i) (A i) (t i)) l (𝓝 (p 0)) ∧
      Tendsto (fun i => t i * R.level (U.play (P i) (A i) (t i))) l (𝓝 (R.rate p 0)) := by
  have eA := hA.eventually (isOpen_Ioo.mem_nhds ha)
  have lim := U.mark_tendsto tr.mem eA ht
  refine ⟨tr.eval U.zero lim, ?_⟩
  have ev := (tr.mem.and (eA.and (ht.eventually (eventually_ge_atTop 0)))).mono
    fun _ hi => U.marked hi.1 hi.2.1 hi.2.2
  refine (tr.asymptotic ha hA lim (ev.mono fun _ h => h.1.1)).congr' ?_
  filter_upwards [tr.mem, ev] with i hp hi
  rw [hi.2.1, Tube.play, (U.traces hp).level (Ioo_subset_Icc_self hi.1)]

theorem play_geodesic (hp : p ∈ U.paths) (ha : a ∈ I) :
    Coord.Geodesic (Conf.physical R.h R.omega) (fun t => (U.play p a t).1)
      (fun t => R.level (U.play p a t) ^ 2 • (U.play p a t).2) (Ici 0) := by
  let s := U.mark p a
  let r (t) := -R.q (p (s t)) * s t ^ 2
  let v (b) := R.level (p b) ^ 2 • (p b).2
  have ds (t) (ht : 0 ≤ t) : HasDerivAt s (r t) t := U.mark_deriv hp ha ht
  have ho (t) (ht : 0 ≤ t) : s t ∈ Ioc 0 U.b :=
    Ioo_subset_Ioc_self (U.marked hp ha ht).1
  have hs (t) (ht : 0 ≤ t) := Ioc_subset_Icc_self (ho t ht)
  have tr := U.traces hp
  have e (t) (ht : 0 ≤ t) :
      r t • (-(R.q (p (s t)))⁻¹) • (p (s t)).2 = v (s t) := by
    unfold v
    rw [smul_smul, tr.level (hs t ht)]
    congr 1
    have := (tr.good (hs t ht)).pos
    dsimp [r]
    field_simp
  constructor
  · intro t ht
    exact (((R.deriv_fst (tr.solves (ho t ht))).scomp t (ds t ht)).congr_deriv
      (e t ht)).hasDerivWithinAt
  · intro t ht
    have hz := tr.good (hs t ht)
    have hd := tr.solves (ho t ht)
    have pos : 0 < R.level (p (s t)) := (ho t ht).1.trans_eq (tr.level (hs t ht)).symm
    have c := Conf.cov_physical_null (p := fun b => (p b).1) (v := fun b => (p b).2)
      ((R.inner_reg _ hz.dom pos).lower (by decide)) ((R.smooth _ hz.dom).of_le (by norm_cast))
      pos.ne' (R.deriv_fst hd).hasDerivWithinAt (R.cov_snd hd) hz.null
    have c' := c.comp ((ds t ht).hasDerivWithinAt (s := Ici 0)) (mapsTo_univ _ _)
    rw [e t ht, smul_zero] at c'
    exact c'

end Tube
end Rim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global
