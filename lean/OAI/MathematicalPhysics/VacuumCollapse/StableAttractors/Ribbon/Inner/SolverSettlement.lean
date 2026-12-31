module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverEvolution
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.Spot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonLinOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.LinTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily

/-!
# Equations at a fixed point

For a fixed point up to negligible errors, the equations yield
the corresponding rows of the PDEs. We also give sharper tension and
auxiliary operator bounds, and a more precise Poisson estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public noncomputable section

open scoped Dominance

open ER Filter Topology

variable {P ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]

variable {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)} {b : ℋ (P → Incoming)}
  {q : ℋ (P → State)} {x : ℋ (X 4)} {j : ℕ}

local notation "A" => (Fuse T p x)
local notation "ℓ" => (T.s.ℓ)
local notation "R" => (T.R)
local notation "d" => (T.s.dep x)
local notation "W" => (T.s.W R x)
local notation "F" => (fee T)
local notation "par" => (T.s.par x)
local notation "rc" => (T.s.rc x)
local notation "rh" => (T.s.rh x)

local notation "D" => (purse T x j)
local notation "D₂" => (double T x j)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "lo" => (T.s.lo)
local notation "dtLo" => (T.s.dt lo)

local notation "q₁" => (nextState T g b q)
local notation "met" => (fun v => Tube.met (g v) T.s (State.toFields (q v)))

/-! ## At a fixed point -/

variable (T p g b q) in
structure Settled : Prop extends Crew T p g b q, FP T p g b q

variable (T p g b q x j) in
structure Stem : Prop extends Spot T p g b q x j, Settled T p g b q

lemma Kit.settled (k : Kit T p g b) (h : FP T p g b q) : Settled T p g b q :=
  { k, h with }

lemma Settled.stem (k : Settled T p g b q) (hx : T.In x) (j : ℕ) : Stem T p g b q x j :=
  { k, k.site hx with }

namespace Spot
variable (S : Spot T p g b q x j)
include S

lemma horizon : T.K.Modt ℓ⁻¹ ∧ ¬ T.K.Negl ℓ := by
  constructor <;> dominance only [S.valid.sep]

end Spot

open Phase

namespace Stem
variable (S : Stem T p g b q x j)
include S

lemma fixed_h (L : Ten ℝ →L[ℝ] E) :
    Ash T p x (fun v z => L ((q v).h z) - L ((q₁ v).h z)) D := by
  simp only [← map_sub]
  exact S.fuse_ash (fun n => h_clm (S.fixed n).h L) (fun _ => by
    dominance only [carrier_rate T x j 1.5 (10^10), S.budget])

variable [Fintype ι]

lemma con_formula : (A).Around fun z =>
    (g z.1).con T.s (q z.1) z.2 =
      fastCoef T.s (g z.1) z.2.1 • (whirl (q₁ z.1).h z.2 - whirl (q z.1).h z.2) := by
  evt [S.defect_identity, S.next_whirl, S.fast_nonzero] with h k l
  filter_upwards [h, k, l] with z hi hw hn
  rw [hw, hi, add_sub_cancel_left, smul_inv_smul₀ hn]

/-- Negligible oscillatory constraint: step recomputed the defect
from the other terms in this constraint, and the fixed point makes
step and current defect agree. -/
lemma con_small : Ash T p x (fun v => (g v).con T.s (q v)) D := by
  let f : ℋ (P → CirclePt → X 4) :=
    fun v z => defectL ((q₁ v).h z) - defectL ((q v).h z)
  intro k hk
  have hf : (A).J f (D * (k * ℓ^3)) := by
    simpa only [neg_apply, neg_sub_neg] using
      (S.fixed_h (-defectL)).stash S.valid hk 3
  -- Angular differentiation including the fast coefficient
  have hr := (S.fast_bound hf).slot 0
  refine (hr.mono ?_).congr ?_
  · dominance only [S.budget]
  evt [S.con_formula, hf.cat 1, (S.h.clm defectL).cat 1] with he h k
  filter_upwards [he, h, k] with z he h k
  rw [he, fast, Pi.single_eq_same]
  congr 1
  unfold whirl Phase.spin
  rw [sub_eq_iff_eq_add, ← pd_add _ h.diff1 k.diff1]
  simp only [f, sub_add_cancel]

/-- Thus we may replace tension by its candidate `cAdd`
(the mean of tension plus the trial constraint transport).
This upgrades tension by the same estimate. -/
lemma replacement :
    Ash T p x (fun v z => (g v).tension T.s (q v).toFields z - (g v).cAdd T.s (q v) z)
      (D / d) := by
  intro k hk
  exact (S.untied (S.con_small.stash S.valid hk 1)).mono (by dominance only [S.budget])

lemma tension_sharp :
    (A).J (fun v => (g v).tension T.s (q v).toFields)
      (D * ℓ * R ^ (10 ^ 17 : ℝ) / d) := by
  refine (((S.replacement S.horizon.2).mono ?_).add S.c_add).equal ?_
  · dominance only [S.budget]
  evt []
  exact fun _ _ => (sub_add_cancel ..).symm

end Stem

section
variable {a : ℋ ℝ}
variable {f : ℋ (P → CirclePt → X 4)}

/-! ## The operator change at a fixed point -/

namespace Stem
variable [fι : Fintype ι] (S : Stem T p g b q x j)
include fι S

lemma charge_sharp :
    Charge S.toSpot (D * ℓ * R ^ (10 ^ 17 : ℝ) / d) := by
  refine ⟨?_, ?_, S.tension_sharp⟩ <;> dominance only [S.budget]

lemma cop_gap_sharp (hf : (A).J f a) :
    (A).J (fun v z => (g v).cop T.s (q v).total (f v) z - (g v).cop T.s 0 (f v) z)
      (a * D * ℓ * W^2 * R ^ (10 ^ 18 : ℝ) / d^2) := by
  refine S.charge_sharp.cop_gap hf (S.dD_bound hf) ?_ ?_ <;> dominance only [S.budget]

lemma cop_sharp (hf : (A).J f a) :
    (A).J (fun v => (g v).cop T.s (q v).total (f v)) (a * (R^50 * W^2 / d)) := by
  refine (((S.cop_gap_sharp hf).mono ?_).add (S.circle_sharp S.pricedC hf)).congr ?_
  · dominance only [S.budget]
  evt [hf.cat 2] with h
  filter_upwards [h] with z h
  rw [Tube.cop_zero _ _ h, sub_add_cancel]

lemma op_diff (hf : (A).J f a) :
    (A).J (fun v => (g v).opDiff T.s (q v).toFields (f v))
      (a * D * ℓ * W^2 * R ^ (10 ^ 18 : ℝ) / d^2) := by
  refine (((S.ν'_change.smul (S.ν'_inv.2.smul (S.cop_sharp hf))).mono ?_).sub
    (S.cop_gap_sharp hf)).congr ?_
  · dominance only [S.budget]
  evt [S.regular_around, S.ν'_inv.1, S.total.cat 1, hf.cat 2] with hr hn ht h
  filter_upwards [hr, hn, ht, h] with z hr hn ht h
  rw [hr.opDiff_eq ht h, div_eq_mul_inv, mul_smul, sub_smul, smul_inv_smul₀ hn]
  abel

end Stem

/-! ## For the auxiliary repair

To reexpress the operator difference and tension estimates at modest
reserves, split into carrier and edge parts (AuxAPI). -/

variable [fι : Fintype ι]
include fι

lemma split_aux (v : T.Valid) {e h : ℋ (X 4 → ℝ)}
    (hp : Ev (∀ w, Cyc.Per (f w)))
    (hf : ∀ y : ℋ (X 4), T.In y → ∀ k : ℕ,
      (Fuse T p y).J f (e y * T.s.rc y ^ k))
    (hle : ∀ y : ℋ (X 4), T.In y → T.K.g.Dom (e y) (h y)) :
    Ev (Cyc.Per (f p)) ∧ T.H p (fun w => Cyc.osc (f w)) h ∧
      T.Edg p (fun w => Cyc.mean (f w)) e :=
  ⟨by evt [hp]; exact hp _, h_iff.mpr fun y hy k =>
    core_osc v hy k ((hf y hy k).mono ((hle y hy).mul_right _)) hp,
    fun y hy k => (hf y hy k).mean⟩

end

/-! ## Carrier equations at the fixed point -/

section
variable {f : ℋ (P → CirclePt → E)} {k : ℋ ℝ}

lemma Ash.core (h : Ash T p x f D) (v : T.Valid) (hx : T.In x) (hk : ¬ T.K.Negl k) :
    (Core T p x).J f (T.s.dt (x 3) * T.taper (x 0) * k * (rc * rh)^j) := by
  refine (fuse_core v hx (h.stash v hk j)).mono ?_
  unfold purse
  dominance +defeq only [v.rh hx]

lemma Gone.h (h : Gone T p f) (v : T.Valid) (hk : ¬ T.K.Negl k) :
    T.H p f (fun y => T.s.dt (y 3) * T.taper (y 0) * k) :=
  h_iff.mpr fun _ hx j => (h _ hx j).core v hx hk

lemma Gone.lead (h : Gone T p f) (v : T.Valid)
    {L : ℋ (P → Lead E)} (hL : LeadCost T p L) :
    Gone T p (fun w => (L w).apply T.s (f w)) := by
  intro x hx j k hk
  have hs : ¬ T.K.Negl (k * ℓ^3) := by dominance only [hk, v.sep]
  refine (fuse_h v hx (hL (h.h v hs)) j).mono ?_
  unfold purse
  dominance +defeq only [v.sep]

end

lemma trace_of [Fintype ι] (v : T.Valid) {f : ℋ (P → CirclePt → E)}
    (h : ∀ x : ℋ (X 4), T.In x → Ev (x 3 = lo) →
      ∀ j, Ash T p x f (purse T x j)) :
    Trace T p (fun w z => f w (insert lo z)) := by
  intro n y hy t j
  let x : ℋ (X 4) := Fin.snoc y lo
  have hx : T.In x := ⟨hy, v.lo⟩
  have hn : ¬ T.K.Negl (T.K.val ^ (-(n : ℤ))) := by dominance only
  have hu := (h x hx (Ev.all rfl) j).core v hx hn t
  refine Gauge.Sym.fiber (f := fun z => f z.1 z.2) (g := fun z => insert lo z.2)
    (hu.mono ?_) ?_
  · change T.K.g.Dom (dtLo * T.taper (x 0) * T.K.val ^ (-(n : ℤ)) * (T.s.rc x * T.s.rh x)^j)
      (dtLo * T.K.val ^ (-(n : ℤ)) * (T.s.rc x * T.s.rh x)^j)
    dominance only [taper v (x 0)]
  · apply Gauge.Fits.of_inv
    rintro (i | i)
    · change T.K.g.Drift ⊤ (fun z : P × X 3 × ℝ => (Fin.snoc z.2.1 lo : X 4) i) _ _ _ _
      cases i using Fin.lastCases with
      | last => exact .const _
      | cast i =>
        simp only [Fin.snoc_castSucc]
        refine Gauge.Drift.coord_self (Sum.inr (Sum.inl i) : ι ⊕ Fin 3 ⊕ Unit) ?_
        change T.K.g.Dom _ ((T.s.core R i.castSucc)⁻¹ * T.s.core R i.castSucc)
        dominance +defeq only [v.core i.castSucc]
    · refine Gauge.Drift.coord_self (Sum.inr (Sum.inr i) : ι ⊕ Fin 3 ⊕ Unit) ?_
      change T.K.g.Dom (1 : ℋ ℝ) (1⁻¹ * 1)
      dominance only

section
variable {src y y' : ℋ (P → CirclePt → E)} {L : ℋ (P → Lead E)}
  {u : ℋ (P → X 3 × ℝ → E)} {e l : ℝ}

/-- At a fixed point: the source used in the iteration canceled the lead on
the current iterate. The new solution `y` is close to the current iterate
`y'`; hence the latter solves its row (the oscillatory part). -/
lemma Delivery.finish [Fintype ι] [CompleteSpace E]
    (h : Delivery T p L u src y e l) (v : T.Valid) (hL : LeadCost T p L)
    (row : ℋ (P → CirclePt → E))
    (hsrc : Ev (∀ w, src w = Cyc.osc (fun z => (L w).apply T.s (y' w) z - row w z)))
    (close : Gone T p (fun w z => y' w z - y w z)) :
    Trace T p (fun w z => y' w (insert lo z) - u w z) ∧
    Gone T p (fun w => Cyc.osc (row w)) := by
  constructor
  · have ht := trace_of v (fun x hx _ => close x hx)
    exact (ht.add h.initial).equal (fun _ _ => (sub_add_sub_cancel ..).symm)
  intro x hx j k hk
  apply ((close.lead v hL x hx j hk).add (h.equation x hx j hk)).osc_of
    (fun w a => -Cyc.mean (fun z => (L w).apply T.s (y' w) z - row w z) a)
  evt [hsrc, (close x hx j hk).cat 2, (h_iff.mp h.size x hx j).cat 2] with he a c
  filter_upwards [a, c] with z a c
  rw [← add_sub_assoc, ← Lead.apply_add _ _ a c, he, Cyc.osc]
  simp only [sub_add_cancel]
  abel

end

namespace Settled
variable [fι : Fintype ι] (k : Settled T p g b q)
include fι k

lemma ttSolved :
    Trace T p (fun v z => tt ((q v).h (insert lo z)) -
      (plusIn T.s (b v) z + minusIn T.s (b v) z)) ∧
    Gone T p (fun v => Cyc.osc fun z => ttL (met v z)) := by
  refine k.tt_delivery.finish k.valid k.lead_tt
    (y' := fun v z => tt ((q v).h z)) _ (Ev.all fun _ => rfl) ?_
  intro x hx j
  simp only [← tt_step]
  exact (k.stem hx j).fixed_h ttL

lemma gaugeSolved :
    Trace T p (fun v z => gauge ((q v).h (insert lo z)) -
      gaugeIn T.s (b v) z) ∧
    Gone T p (fun v => Cyc.osc fun z => gaugeL (met v z)) := by
  refine k.gauge_delivery.finish k.valid k.lead_gauge
    (y' := fun v z => gauge ((q v).h z)) _ (Ev.all fun _ => rfl) ?_
  intro x hx j
  simp only [← gauge_step]
  exact (k.stem hx j).fixed_h gaugeL

lemma cSolved :
    Gone T p (fun v => Cyc.osc ((g v).cw T.s (q v))) := by
  refine (k.c_delivery.finish k.valid k.lead_c (y' := fun v => (q v).c)
    _ (Ev.all fun _ => rfl) ?_).2
  intro x hx j
  have S := k.stem hx j
  exact S.fuse_ash (fun n => (k.fixed n).c) (fun _ => by
    dominance only [carrier_rate T x j 1.5 (10^11), S.budget])

end Settled

/-! ## Splitting the mean wave operator

The transverse second derivatives can cost two edge frequencies. With
them erased, we pay for only one.
-/

section
variable (L : Lin E) (f : X 4 → E)

def lower (x : X 4) := (∑ i, L.b x i (pd i f x)) + L.c x (f x)

abbrev longitudinal (i : Fin 4) := i = 0 ∨ i = 3

def erased (x : X 4) :=
  (∑ i, ∑ j, if longitudinal i ∨ longitudinal j
    then L.a x i j • pd i (pd j f) x else 0) + lower L f x

omit [NormedSpace ℝ E] in
lemma cross_sum (r : Fin 4 → Fin 4 → E) :
    (∑ i, ∑ j, r i j) =
      (∑ i, ∑ j, r (tx i) (tx j)) +
      (∑ i, ∑ j, if longitudinal i ∨ longitudinal j then r i j else 0) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_two]
  simp (config := {decide := true}) only [ite_true, ite_false, add_zero]
  rw [show tx 0 = 1 from rfl, show tx 1 = 2 from rfl]
  abel

lemma apply_erased (x : X 4) :
    L.apply f x - erased L f x = ∑ i, ∑ j,
      L.a x (tx i) (tx j) • pds [tx i, tx j] f x := by
  rw [Lin.apply, add_assoc, cross_sum, add_assoc]
  exact add_sub_cancel_right _ _

end

lemma poisson_eq (s : Span) (g : Tube) (b : Incoming) (r : Fields)
    {x : X 4} (h : CAt 2 r.p x) :
    g.poisson s b r x =
      entry s(0, 0) ((g.linM s).apply r.p x - erased (g.linM s) r.p x) +
      (fastCoef s g x)^2 / s.dep x * Complex.normSq (g.chief s b x) := by
  rw [Tube.poisson, apply_erased]
  simp only [map_sum, map_smul]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [← pds_clm _ [tx i, tx j] h]
  rfl

local notation "L" => (fun v => Tube.linM (g v) T.s)

namespace Spot
variable [fι : Fintype ι] (S : Spot T p g b q x j)
include fι S

variable {f : ℋ (P → TenF)} {a : ℋ ℝ}

lemma lower_bound (h : (A).Base f a) :
    (A).Base (fun v => lower (L v) (f v)) (a * R^50 * W) := by
  apply Gauge.Sym.add
  · refine Box.J.total _ fun i _ => ?_
    apply (Gauge.Sym.eval (S.pricedM.b i) (h.partialY i)).mono
    dominance +defeq only [S.spatial i, S.budget]
  · apply (Gauge.Sym.eval S.pricedM.potential h).mono
    dominance only [S.budget]

lemma apply_bound (h : (A).Base f a) :
    (A).Base (fun v => (L v).apply (f v)) (a * R^50 * W^2) := by
  unfold Lin.apply
  simp only [add_assoc]
  refine Gauge.Sym.add ?_ ((S.lower_bound h).mono (by dominance only [S.budget]))
  refine Box.J.total _ fun i _ => Box.J.total _ fun k _ => ?_
  apply (Gauge.Sym.smul (S.pricedM.a i k) ((h.partialY k).partialY i)).mono
  dominance +defeq only [S.spatial i, S.spatial k, S.budget]

omit S fι in
lemma longitudinal_price {i : Fin 4} (hi : longitudinal i) :
    Ev (T.s.edge R x i * par i = R) := by
  rcases hi with rfl|rfl <;> exact Ev.all (mul_one _)

lemma erased_bound (h : (A).Base f a) :
    (A).Base (fun v => erased (L v) (f v)) (a * R^50 * W) := by
  refine Gauge.Sym.add ?_ (S.lower_bound h)
  refine Box.J.total _ fun i _ => Box.J.total _ fun k _ => ?_
  by_cases hi : longitudinal i ∨ longitudinal k
  · simp only [ite_eq_left hi]
    apply (Gauge.Sym.smul (S.pricedM.a i k) ((h.partialY k).partialY i)).mono
    rcases hi with hi|hi <;>
      dominance +defeq only [longitudinal_price (T := T) (x := x) hi,
        S.spatial i, S.spatial k, S.budget]
  · simp only [ite_eq_right hi]
    exact Gauge.Sym.zero

end Spot

/-! ## The mean equation at the fixed point -/

def coeff (s : Span) (g : Tube) (x : X 4) := s.dep x * g.ν x

lemma Spot.coeff_bound (S : Spot T p g b q x j) :
    (A).Base (fun v => coeff T.s (g v)) (d * F^4) := by
  refine Gauge.Sym.mul (S.dep S.ground) ?_
  simpa only [Tube.ν'_zero] using
    (Site.Profile.zero (S := S.toSite) («L» := S.ground)).ν'

section
variable (s : Span) (g : Tube) (b : Incoming) (q : State)

def edgeErr (x : X 4) : Ten ℝ :=
  (g.linM s).apply (edgeStep s g q).1 x - q.y x -
    (edgeStep s g q).2.1 x - (edgeStep s g q).2.2 x

local notation "r" => (step s g b q)

/-- The step solves the linear edge problem up to an error and a
correction to the RHS. Step's new RHS is the current metric-wave
source minus that correction. Thus mean metric-wave error is the
linear solver error, modulo vanishing fixed point differences. -/
lemma mean_identity {x : X 4} (hx : Tube.Regular s g x)
    (hp : CAt 2 q.p x) (hp' : CAt 2 (r).p x) :
    Cyc.mean (g.met s q.toFields) x =
      edgeErr s g q x + (q.y x - (r).y x) +
      (g.linM s).apply (fun y => q.p y - (r).p y) x -
      coeff s g x • (q.η x - (r).η x) := by
  rw [Lin.apply_sub _ hp hp', smul_sub]
  have hn := mul_ne_zero (s.d_pos (x 3)).ne' (show g.ν x ≠ 0 from hx.point.accel)
  simp only [edgeErr, step, Pi.sub_apply, ySrc, coeff, Span.dep, smul_inv_smul₀ hn]
  abel

end

namespace Stem

variable (S : Stem T p g b q x j)
include S

variable (n : ℕ)

local notation "nap" => (T.K.val ^ (-(n : ℤ)))
local notation "dust" => (D₂ 1.6 * nap)
local notation "tiny" => (dust / ℓ ^ 3)

lemma fixed_p :
    (A).Base (fun v y => (q v).p y - (q₁ v).p y) dust := by
  apply Gauge.Sym.pi
  intro i
  refine ((S.fixed n).p i x S.mem j).mono ?_
  dominance only [edge_rate T x j 1.6 (10^16), S.budget]

lemma fixed_eta :
    (A).Base (fun v y => (q v).η y - (q₁ v).η y) dust := by
  refine (((S.fixed n).η x S.mem j).mono ?_).cost ?_
  · dominance only [edge_rate T x j 1.6 (10^16), S.budget]
  · rintro (i | i)
    · exact .refl
    · exact (S.valid.caps S.at_time i).2.2.2.1

lemma fixed_y :
    (A).Base (fun v y => (q v).y y - (q₁ v).y y) tiny := by
  apply Gauge.Sym.pi
  intro a
  let i : Fin 3 := ⟨band a, Nat.lt_succ_of_le (band_le a)⟩
  refine ((((S.fixed n).y i x S.mem j).clm (entry a)).mono ?_).congr ?_
  · unfold yRadius
    have hi : i.val ≤ 2 := band_le a
    have hj : 2 - i.val ≤ 2 := Nat.sub_le ..
    dominance +defeq only [hi, hj, S.valid.V x, S.twice, S.budget, edge_rate T x j 1.8 (10^15)]
  evt []
  apply Eventually.of_forall
  intro z
  simp only [entry, ContinuousLinearMap.proj_apply, Pi.sub_apply, cut_apply,
    ite_eq_left (show i.val = band a from rfl)]

variable [Fintype ι]

lemma edge_error : (A).Base (fun v => edgeErr T.s (g v) (q v)) tiny := by
  have h := (S.wave_m.step S.valid S.tangential (edge_size S.valid) S.y_rhs).2.2.2
  refine (h n x S.mem j).mono ?_
  dominance +defeq only [S.twice, S.budget, edge_rate T x j 1.8 (10^15)]

lemma mean_eqn : (A).Base (fun v => Cyc.mean (met v)) tiny := by
  have hp := S.apply_bound (S.fixed_p n)
  have he := Gauge.Sym.smul S.coeff_bound (S.fixed_eta n)
  refine ((((S.edge_error n).add (S.fixed_y n)).add (hp.mono ?_)).sub (he.mono ?_)).congr ?_
  · dominance only [S.budget]
  · dominance only [S.budget]
  evt [S.regular_base, S.mean_metric.cat 2, (S.fixed_p n).cat 2] with h hr hq
  filter_upwards [h, hr, hq] with z h hr hq
  refine mean_identity _ _ _ _ h hr ?_
  simpa only [sub_sub_cancel] using! hr.sub hq

lemma mean_gone {a : ℋ ℝ} (ha : ¬ T.K.Negl a) :
    (A).Base (fun v => Cyc.mean (met v)) (D₂ 1.6 * a) := by
  have h : ¬ T.K.Negl (a * ℓ^3) := by dominance only [ha, S.valid.sep]
  obtain ⟨m, hm⟩ := negl_base h
  exact (S.mean_eqn m).mono (by dominance only [hm, S.valid.sep])

end Stem

/-! ## Poisson approximation

Use the more precise mean source and the mean equation to obtain the
transverse Poisson relation. The estimate tolerates changing the fields
by ℓ-squared in the bounds class.
-/

def bright (s : Span) (g : Tube) (b : Incoming) (x : X 4) :=
  (fastCoef s g x)^2 / s.dep x * Complex.normSq (g.chief s b x)

lemma poisson_formula (s : Span) (g : Tube) (b : Incoming) (q : State) (u : Fields)
    {x : X 4} (hq : CAt 2 q.p x) (hu : CAt 2 u.p x) :
    g.poisson s b u x =
      (ySrc s g q x s(0, 0) + bright s g b x) +
      entry s(0, 0) (Cyc.mean (g.met s q.toFields) x +
        coeff s g x • q.η x -
        (g.linM s).apply (fun y => q.p y - u.p y) x - erased (g.linM s) u.p x) := by
  rw [poisson_eq _ _ _ _ hu, Lin.apply_sub _ hq hu]
  simp only [ySrc, bright, entry, coeff, Span.dep, ContinuousLinearMap.proj_apply,
    Pi.sub_apply, Pi.add_apply]
  abel

variable {u : ℋ (P → Fields)}

local notation "target" => (D₂ 1.6 * R ^ (10 ^ 30 : ℝ))
local notation "nearby" => (T.Bounds p (fun v => State.toFields (q v) - u v) (ℓ^2))

namespace Stem
variable [fι : Fintype ι] (S : Stem T p g b q x j)
include fι S

theorem poisson (h : nearby) :
    (A).Base (fun v => (g v).poisson T.s (b v) (u v)) target := by
  have rate : Ev (T.pRad x * rc^j = D₂ 1.6 * ℓ * R^(10^30:ℝ)) :=
    edge_rate T x j 1.6 _
  have gap : (A).Base (fun v y => (q v).p y - (u v).p y) (target * ℓ^3) :=
    Gauge.Sym.pi fun i =>
      (h.p i x S.mem j).mono (by dominance only [rate, S.budget])
  have hp : (A).Base (fun v => (q v).p) (D₂ 1.6 * ℓ * R ^ (10 ^ 16 : ℝ)) :=
    Gauge.Sym.pi fun i => (S.p_deep i).mono (by dominance only [S.budget])
  have hu : (A).Base (fun v => (u v).p) (D₂ 1.6 * ℓ * R ^ (10 ^ 16 : ℝ)) := by
    refine (hp.sub (gap.mono (by dominance only [S.budget]))).congr ?_
    evt []
    exact Eventually.of_forall fun _ => (sub_sub_cancel ..).symm
  have precise : (A).Base
      (fun v y => ySrc T.s (g v) (q v) y s(0, 0) + bright T.s (g v) (b v) y) target :=
    S.y_precise.mono (by dominance only [S.twice, S.budget])
  have mean : (A).Base (fun v => Cyc.mean (met v)) target :=
    S.mean_gone (by dominance only [S.valid.sep])
  have main := mean.add
    ((Gauge.Sym.smul S.coeff_bound S.eta_deep).mono (by dominance only [S.budget]))
  replace main := main.sub ((S.apply_bound gap).mono (by dominance only [S.budget]))
  replace main := main.sub ((S.erased_bound hu).mono (by dominance only [S.budget]))
  apply (precise.add (main.clm (entry s(0, 0)))).congr
  evt [hp.cat 2, hu.cat 2] with hp hu
  filter_upwards [hp, hu] with z hp hu
  exact poisson_formula _ _ _ _ _ hp hu

end Stem

theorem Settled.strong [Fintype ι] (k : Settled T p g b q)
    (h : nearby) (hu : T.Bounds p u) :
    T.Strong p g b u where
  toBounds := hu
  chief x hx j := (k.positive.1 x hx j).mono (by
    unfold carrier Test.hRad
    dominance +defeq only [k.valid.sep])
  chief_error := by
    apply h_iff.mpr
    intro x hx j
    have hp := h_iff.mp k.tt_bound x hx j
    have hd := (h_iff.mp h.h x hx j).clm ttL
    refine ((hp.mono ?_).sub (hd.mono ?_)).equal ?_
    · unfold carrier Test.hRad
      dominance +defeq only [k.valid.sep]
    · unfold Test.hRad
      dominance +defeq only [k.valid.sep]
    evt []
    intro v z
    change _ = _ - tt ((q v).h z - (u v).h z)
    rw [tt_linear.map_sub]
    exact (sub_sub_sub_cancel_left ..).symm
  poisson x hx j := by
    refine ((k.stem hx j).poisson h).mono ?_
    unfold double Test.pRad
    dominance +defeq only [k.valid.sep]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner
