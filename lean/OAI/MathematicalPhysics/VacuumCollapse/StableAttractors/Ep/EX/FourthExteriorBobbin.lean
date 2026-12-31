module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Estimates
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralKakutani

/-!
# Nonlinear zone solve for exterior continuation

Here and in `Shuttle` we do EXClose up to the gluing. We take small changes in the
settings ("data") and also small changes in the background metric,
against which we solve by adding a small, supported correction.

This file is the closure part. It gives the invariant ball, the
compactness argument, the iteration small remainder → arbitrarily
small remainder, and the Kakutani argument. We close using
* `Air`, nonlinear mixed estimates,
* `Wind`, one-step approximate linear solver.

Instead of finding a uniform function-space norm for the complete
iteration including the weak limit, we compactify the smooth ball in
just pointwise jet topology. At fixed point the smooth-ball condition
can be dropped; lower finite regularity and the equation pass directly.
There is no uniqueness requirement here.

Main result: `spin`, obtaining `Shuttle` from `Air` and `Wind`.
Here a shuttle carries thread from a bobbin (this file) to make stitches
in the gluing. "Air" and "Wind": bounds on what goes into our linear solve,
and that solve itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section
open scoped Dominance Price

open ER Cyl Set
open Fourth Wave Filter
open scoped Topology

@[expose] public section

section
variable [Epoch]

/-- Radius of fixed point ball is `H^(-quota)`. -/
def quota : Side → ℝ
  | .inner => Epoch.big 23500000
  | .outer => Epoch.big 23300000

def rangeX (s : Side) := nX s + 20
def reach (s : Side) := nX s - 5

/-- Solve the correction problem all the way through the solution zone,
given a background solving through inlet level 4. -/
def Shuttle : Prop :=
  ∀ (s : Side) (S : ℋ Frozen) (g : ℋ TenF),
    Ev (PerX T S.data ∧ PerX T g) →
    (View.all H _).Low (rangeX s) (-10*quota s) (S.data - s.region.frozen.data) →
    (View.all H _).Low (rangeX s) (-10*quota s) (g - gX s) →
    Ev (∀ x ∈ solveZoneX s, startX s x ≤ 4 → S.F g x = 0) →
    ∃ w : ℋ TenF,
      Ev (PerX T w ∧ StartsX s 3 w ∧ EqOn (S.F (g + w)) 0 (solveZoneX s)) ∧
      (View.all H _).Low (reach s) (-quota s) w

theorem duration : Ev (2 ≤ T) := by
  have h : Ev (2 / DB ≤ Real.log K.val) := K.log_tendsto.eventually
    (Filter.eventually_ge_atTop _)
  evt [h]
  exact ((div_le_iff₀' DB_pos).mp h).trans T_bounds.1

variable [Ladder]

theorem quota_large (s : Side) : 10 ≤ quota s := by
  cases s <;> simp only [quota] <;> price only

theorem nX_large (s : Side) : 10 ≤ nX s := by
  cases s <;> simp only [nX] <;> price only

end

/-! ## A ball for smooth fields (and similarly for sources)

Through the construction of the approximate response we work with
smooth fields on the torus, so membership in Sobolev spaces is automatic.
We take the compact closure only at the end. -/

section

abbrev Sheet := Slab.St (Ten ℝ)

/-- The mixed norm, and corresponding regularity, differs between fields
and sources (inputs on the right of a wave equation). -/
inductive Rank | field | source

def Rank.high (n : ℕ) (t : ℝ) (u : Sheet) : Rank → ℝ
  | .field => Ultra.Y n (Ultra.data t u)
  | .source => Slab.H (n-1) (Slab.slice t u)

def Rank.count (n : ℕ) : Rank → ℕ
  | .field => n-4
  | .source => n-5

private theorem jets_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X 4 → F} {k : ℕ∞} {B : ℝ} (h : JetsBd k f univ B) (c : ℝ) :
    JetsBd k (c • f) univ (|c| * B) := by
  refine ⟨fun x hx => (h.smooth x hx).const_smul _, fun w hw x hx => ?_⟩
  have he : pds w (c • f) x = c • pds w f x :=
    pds_clm (c • ContinuousLinearMap.id ℝ F) w ((h.smooth x hx).lower hw)
  rw [he, norm_smul]
  exact mul_le_mul_of_nonneg_left (h.bound w hw x hx) (norm_nonneg _)

variable [Epoch] [Cur]

structure Shaped (s : Side) (u : TenF) : Prop where
  cycle : PerX T u
  starts : StartsX s 3 u

/-- Budget of radius `b` at a fixed index: spacetime sup norms through
`count` derivatives; slice Sobolev control (including time derivative in field case).
Plus support/periodicity. -/
structure Ration (s : Side) (r : Rank) (b : ℝ) (u : Sheet) : Prop extends Shaped s u where
  jets : JetsBd (r.count (nX s)) u univ b
  high (t : ℝ) : r.high (nX s) t u ≤ b

variable {s : Side} {r : Rank} {a b : ℝ} {u v : Sheet}

theorem Ration.zero : Ration s r 0 0 :=
  ⟨⟨.zero _, fun _ _ => rfl⟩,
    by simpa using! jets_const (0 : Ten ℝ),
    fun _ => by cases r <;> simp [Rank.high]⟩

theorem Ration.mono (h : Ration s r a u) (hab : a ≤ b) : Ration s r b u :=
  ⟨h.toShaped, jets_mono h.jets le_rfl hab, fun t => (h.high t).trans hab⟩

theorem Ration.smul (h : Ration s r a u) (c : ℝ) : Ration s r (|c| * a) (c • u) := by
  refine ⟨⟨h.cycle.map (c • ·), fun x hx => by simp [h.starts x hx]⟩,
    jets_smul h.jets c, fun t => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.high t) (abs_nonneg _))
  cases r <;> simp [Rank.high]

theorem Ration.add (h : Ration s r a u) (g : Ration s r b v) :
    Ration s r (a + b) (u + v) := by
  refine ⟨⟨h.cycle.add g.cycle, fun x hx => by simp [h.starts x hx, g.starts x hx]⟩,
    jets_add h.jets g.jets, fun t => le_trans ?_ (add_le_add (h.high t) (g.high t))⟩
  cases r <;> rw [Rank.high, map_add]
  · exact Ultra.Y_add_le ..
  · exact Slab.H_add_le ..

def radius (s : Side) := H.val ^ (-quota s)

/-- The smooth ball at a fixed index. -/
abbrev Pocket (s : Side) := Ration s .field (radius s)

end

/-! ## Mixed bounds -/

section
variable [Epoch] {s : Side}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Rolled [Cur] (f : X 4 → E) := COn ⊤ f univ ∧ PerX T f

def sliceCost (m : ℕ) (t : ℝ) (f : X 4 → E) :=
  hNorm m (f ∘ X.cons t) (Torus.cube 3)

/-- Mixed bounds, on smooth spacetime torus fields. -/
structure Mix (k m : ℕ) (c : ℝ) (f : ℋ (X 4 → E)) : Prop where
  rolled : Ev (Rolled f)
  low : (View.all H _).Low k c f
  slice (t : ℋ ℝ) : H.Bd c (sliceCost m t f)

/-- The `Ration` budget in powers with exponent `c`. -/
structure Paid (s : Side) (r : Rank) (c : ℝ) (u : ℋ Sheet) : Prop where
  shaped : Ev (Shaped s u)
  low : (View.all H _).Low (r.count (nX s)) c u
  high (t : ℋ ℝ) : H.Bd c (r.high (nX s) t u)

theorem radius_bd (s : Side) : H.Bd (-quota s) (radius s) := by
  simp only [radius]
  dominance only

variable {r : Rank} {c d : ℝ} {u v : ℋ Sheet}

omit [Epoch] in
theorem sheet_smooth (v : Slab.St E) : COn ⊤ v univ :=
  fun _ _ => v.smooth.contDiffAt

theorem bundle {f : ℋ (X 4 → E)} (hf : Ev (Rolled f)) :
    ∃ v : ℋ (Slab.St E), Ev (v.val = f) := by
  suffices Ev (∃ v : Slab.St E, v.val = f) from Ev.exists_iff.mp this
  evt [hf]
  exact ⟨⟨f, contDiff_iff_contDiffAt.mpr (fun x => hf.1 x trivial), hf.2.space⟩, rfl⟩

omit [Epoch] in
private theorem high_nonneg (r : Rank) (n : ℕ) (t : ℝ) (w : Sheet) : 0 ≤ r.high n t w := by
  cases r
  · exact Ultra.Y_nonneg ..
  · exact Slab.H_nonneg ..

theorem Paid.mono (h : Paid s r c u) (le : c ≤ d) : Paid s r d u :=
  ⟨h.shaped, h.low.grow le, fun t => (h.high t).mono le⟩

theorem Paid.of_ration {b : ℋ ℝ} (hb : H.Bd c b)
    (h : Ev (Ration s r b u)) : Paid s r c u :=
  ⟨h.mono (fun h => h.toShaped), low_of_global hb (h.mono (fun h => h.jets)),
    fun t => hb.mono_left (by
      evt [h]
      rw [Real.norm_of_nonneg (high_nonneg ..),
        Real.norm_of_nonneg ((high_nonneg ..).trans (h.high t))]
      exact h.high t)⟩

theorem Paid.ration (h : Paid s r c u) (hl : c < d) :
    Ev (Ration s r (H.val ^ d) u) := by
  obtain ⟨b, hb, _, hj⟩ := global_of_low h.low
  have hi : Ev (∀ t, r.high (nX s) t u ≤ H.val ^ d) := by
    refine Ev.forall_iff.mpr fun t => ?_
    dominance only [h.high t, hl]
  have le : Ev (b ≤ H.val ^ d) := by dominance only [hb, hl]
  evt [hj, h.shaped, hi, le] with hj p hi le
  exact ⟨p, jets_mono hj le_rfl le, hi⟩

theorem Paid.pair (h : Paid s r c u) (g : Paid s r c v) (hl : c < d) :
    Ev (Ration s r (H.val ^ d) (u+v)) := by
  obtain ⟨e, lt, lt'⟩ := exists_between hl
  have le : Ev (H.val ^ e + H.val ^ e ≤ H.val ^ d) := by dominance only [lt']
  evt [h.ration lt, g.ration lt, le] with hu hv le
  exact (hu.add hv).mono le

theorem Mix.fund {f : ℋ TenF} (m : Mix (nX s - 5) (nX s - 1) c f)
    (h : Ev (StartsX s 3 f)) :
    ∃ v : ℋ Sheet, Ev (v.val = f) ∧ Paid s .source c v := by
  obtain ⟨v, e⟩ := bundle m.rolled
  refine ⟨v, e, ?_, m.low.congr (e.mono Eq.symm), fun t => (m.slice t).congr ?_⟩
  · evt [m.rolled, e, h] with m e h
    rw [e]
    exact ⟨m.2, h⟩
  · evt [e]
    rw [← e]
    rfl

end

/-! ## Wave operator on jets -/

abbrev CF := Coeff IdS

theorem rhs_lin (G : CF) : IsLinearMap ℝ G.rhs := by
  constructor
  · intro u v
    rw [Coeff.rhs, WP.rhs_add, Coeff.rhs, Coeff.rhs, add_add_add_comm]
    congr 1
    funext i
    simp only [Pi.add_apply, smul_eq_mul, Coeff.lower, Slot.lower, mul_add, Finset.sum_add_distrib]
  · intro c u
    rw [Coeff.rhs, WP.rhs_smul, Coeff.rhs, smul_add]
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Coeff.lower, Slot.lower, Finset.mul_sum, mul_left_comm]

def actR : CF →L[ℝ] Inp ℝ →L[ℝ] Ten ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G => (((rhs_lin G).mk' _).comp (Inp.slot_linear.mk' _)).toContinuousLinearMap
      map_add' := fun _ _ => ContinuousLinearMap.ext fun z => (rhs_linear z.slot).map_add ..
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun z => (rhs_linear z.slot).map_smul .. }

def traceQ : Inp ℝ →L[ℝ] Ten ℝ :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (.q 0 0 i))

/-- Wave action on a jet. -/
def act (G : CF) := traceQ - actR G

theorem act_def (G : CF) (z : Inp ℝ) :
    act G z = z.q 0 0 - G.rhs z.slot := rfl

theorem continuous_act : Continuous act :=
  continuous_const.sub actR.continuous

/-- Pure metric jet, data slots empty. -/
abbrev spoolJet := (0 : Frozen).input

theorem act_field (G : CF) {u : TenF} {x : X 4} (hu : CAt 2 u x) :
    act G (spoolJet u x) = pds [0, 0] u x - G.acc u x := by
  have e : (spoolJet u x).slot = slots u (pd 0 u) x := slotOf_field hu
  rw [act_def, e, Coeff.rhs_slots]
  rfl

abbrev Profiles := X 4 → Inp ℝ

theorem thread_linear : IsLinearMap ℝ (fun u : Sheet => spoolJet u) where
  map_add u v := funext fun x => Frozen.input_add _
    ((sheet_smooth u x trivial).lower le_top)
    ((sheet_smooth v x trivial).lower le_top)
  map_smul _ _ := Frozen.input_smul ..

/-- Send the correction to its profile (pure metric jet as a function of spacetime). -/
def thread : Sheet →ₗ[ℝ] Profiles := thread_linear.mk' _

/-- Action on a smooth candidate. -/
def run (G : X 4 → CF) : Sheet →ₗ[ℝ] TenF :=
  (LinearMap.pi fun x => ((act (G x)).toLinearMap).comp (.proj x)).comp thread

theorem run_def (G : X 4 → CF) (u : Sheet) :
    run G u = fun x => act (G x) (spoolJet u x) := rfl

/-- Intended wave coefficients for the response. `G` supplies the
lower-order terms; `i` is the background jet and `δ` the pure correction. -/
def along (G : CF) (i δ : Inp ℝ) : CF :=
  (ER.wp (i + δ).g, G.low)

/-- Right side for the response equation. -/
def request (G : CF) (χ : ℝ) (i δ : Inp ℝ) :=
  act (along G i δ) δ - (Inp.localF (i + δ) - (1-χ) • Inp.localF i)

/-- Remove second derivatives. -/
def skive (δ : Inp ℝ) := Inp.mk δ.g δ.p 0 δ.data

private theorem lower_slot (δ : Inp ℝ) : Slot.lower δ.slot = ER.lo δ.g δ.p := rfl

private theorem offset (G : CF) (i δ : Inp ℝ) (ht : Temporal (unpack (i+δ).g)) :
    Inp.localF (i + δ) - act (along G i δ) δ =
      i.q 0 0 - (wp (i+δ).g).rhs i.slot -
        qsym.low ((i+δ).data, ER.lo (i+δ).g (i+δ).p) + G.lower (ER.lo δ.g δ.p) := by
  rw [Inp.localF, Inp.F_eq_rhs ht, QSym.rhs, act_def, Coeff.rhs,
    lower_slot, lower_slot, Inp.slot_linear.map_add, WP.rhs_add]
  rw [show (i+δ).q 0 0 = i.q 0 0 + δ.q 0 0 from rfl,
    show qsym.wp ((i+δ).data, ER.lo (i+δ).g (i+δ).p none) = wp (i+δ).g from rfl,
    show (along G i δ).p = wp (i+δ).g from rfl,
    show (along G i δ).lower = G.lower from rfl]
  abel

private theorem act_skive (G : CF) (δ : Inp ℝ) :
    act G (skive δ) = -G.lower (ER.lo δ.g δ.p) := by
  rw [act_def, Coeff.rhs, lower_slot]
  have h : (skive δ).q = 0 := rfl
  simp only [WP.rhs, Inp.slot, slotOf, Slot.hess_make, h, Pi.zero_apply, add_zero, smul_zero,
    Finset.sum_const_zero, zero_add, zero_sub]
  rfl

/-- Taylor remainder after linear order at jet `j`. -/
def remit {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Inp ℝ → F) (j k : Inp ℝ) :=
  f k - f j - fderiv ℝ f j (k-j)

private theorem remit_balance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Inp ℝ → F} {j i d : Inp ℝ} {A B : F} {χ : ℝ}
    (he : B - A = f (i+d) - fderiv ℝ f j d) :
    A - (B - (1-χ) • f i) = remit f j i - remit f j (i+d) - χ • f i := by
  rw [←sub_add, ← neg_sub, he, remit, remit, sub_smul, one_smul,
    add_sub_right_comm i, map_add]
  abel

-- Work at general G here: doing the definitional equalities with j.eCoeff can be expensive.

private theorem swap_offset (G : CF) (i δ : Inp ℝ) (ht : Temporal (unpack (i+δ).g)) :
    Inp.localF (i + δ) - act (along G i δ) δ =
      Inp.localF (i + skive δ) - act G (skive δ) := by
  have along_eq : act G (skive δ) = act (along G i (skive δ)) (skive δ) := by
    rw [act_skive, act_skive]
    rfl
  rw [along_eq, offset _ _ _ ht, offset _ _ _ (show Temporal (unpack (i + skive δ).g) from ht)]
  rfl

/-- Quasilinear cancellation in the request. Only lower jets of the
fixed-point input survive; the Hessian has been taken to the left. -/
theorem request_formula (j i δ : Inp ℝ) (hd : δ.data = 0)
    (hj : Temporal (unpack j.g)) (ht : Temporal (unpack (i+δ).g)) (χ : ℝ) :
    request j.eCoeff χ i δ =
      remit Inp.localF j i - remit Inp.localF j (i + skive δ) - χ • Inp.localF i := by
  apply remit_balance
  rw [swap_offset _ _ _ ht, Inp.fderiv_localF (Inp.good_of_temporal hj),
    Inp.linF_eq_rhs hj (δ := skive δ) hd, act_def]

/-! ## Reduction to one smooth approximate linear solve

Here are the two inputs to our closure argument:
* `Air`: nonlinear estimates, producing a small shaped request, and a medium
  changed only in principal coefficients. The smallness left over after
  paying linear solve costs keeps the correction inside its ball.
* `Wind`: linear solve on the solution zone, to one fixed accuracy. This
  accuracy only needs to give a strict contraction.

We show how to iterate to arbitrary accuracy while preserving both
smoothness and shape (periodicity and strict inlet support).
-/

variable [Epoch]

/-- Nominal metric and data jet. -/
def spool [Cur] (s : Side) := s.region.frozen.input (gX s)

theorem nominal_roll [Kit] (s : Side) : Ev (Rolled (spool s)) := by
  evt [(actual_smooth s).smooth, (actual_smooth s).periodic, region_per_data Kit.weather s.region,
    (Kit.weather.temper s.region).aux.smooth] with hg pg pd a
  exact ⟨fun x hx => Frozen.input_cAt (hg x hx)
    (Frozen.data_cAt (a x hx) contDiffAt_const contDiffAt_const),
    (per_input pd pg).int_mul B⟩

/-- Nominal wave coefficients for the linear solve (reduced linearization). -/
def standardX [Cur] (s : Side) := s.region.frozen.eWave (gX s)

/-- Perturbed coefficients allowed in the linear solve. -/
structure Breeze (s : Side) (G : ℋ (X 4 → CF)) : Prop where
  mix : Mix (nX s - 4) (nX s - 1) (-quota s/2) (G - standardX s)
  wave : Ev (∀ x, (G x).p.Good)
  lower : Ev (∀ x, (G x).low = (standardX s x).low)

def target [Cur] (s : Side) (χ : X 4 → ℝ) (i : X 4 → Inp ℝ) (v : Sheet) : TenF :=
  fun x => request (standardX s x) (χ x) (i x) (spoolJet v x)

def wind [Cur] (s : Side) (i : X 4 → Inp ℝ) (v : Sheet) : X 4 → CF :=
  fun x => along (standardX s x) (i x) (spoolJet v x)

def Intake (s : Side) (G : ℋ (X 4 → CF)) (q : ℋ TenF) : Prop :=
  Breeze s G ∧ Mix (nX s - 5) (nX s - 1) (-1.6 * quota s) q ∧ Ev (StartsX s 3 q)

/-- First input: given a smooth background jet `i` close to the nominal,
and a trial correction `v` in the ball, the problem
`run (wind s i v) u = target s χ i v` is priced to use `Wind`. -/
def Air :=
  ∀ s, ∃ χ : ℋ (X 4 → ℝ),
    Ev (∀ x ∈ solveZoneX s, 4 ≤ startX s x → χ x = 1) ∧
    ∀ i : ℋ (X 4 → Inp ℝ),
    Ev (Rolled (i - spool s)) →
    (View.all H _).Low (nX s) (-10*quota s) (i - spool s) →
    ∀ v : ℋ Sheet, Ev (Pocket s v) →
    Intake s (wind s i v) (target s χ i v)

/-- One-step response property on exact balls (at a large index). -/
def beats [Cur] (s : Side) (G : X 4 → CF) (b : ℝ) :=
  ∀ q : Sheet, Ration s .source 1 q →
    ∃ u r : Sheet, Ration s .field b u ∧ Ration s .source (1/2) r ∧
      EqOn (run G u) ((q : TenF) + (r : TenF)) (solveZoneX s)

/-- Second input: linear solve to one fixed accuracy. -/
def Wind :=
  ∀ s (G : ℋ (X 4 → CF)), Breeze s G →
    Ev (beats s G (H.val ^ (0.1 * quota s)))

end

/-! ## Delivering the smooth approximate response -/

/-- Error in the response equation (background jet `i`, trial `δ`, response `o`). -/
def errorX (G : CF) (χ : ℝ) (i δ o : Inp ℝ) :=
  act (along G i δ) o - request G χ i δ

theorem error_cont {B : Type} [TopologicalSpace B] {x : B} (G : CF) (χ : ℝ)
    {i δ o : B → Inp ℝ} (hi : ContinuousAt i x) (hd : ContinuousAt δ x)
    (ho : ContinuousAt o x)
    (ht : Temporal (unpack (i x).g)) (ht' : Temporal (unpack (i x + δ x).g)) :
    ContinuousAt (fun y => errorX G χ (i y) (δ y) (o y)) x := by
  have hm : ContinuousAt (fun y => (i y + δ y).g) x :=
    JetEst.metricCLM.continuous.continuousAt.comp (f := i + δ) (hi.add hd)
  have ha : ContinuousAt (fun y => act (along G (i y) (δ y))) x :=
    continuous_act.continuousAt.comp
      (((wp_cAt ht').continuousAt.comp (f := fun y => (i y + δ y).g) hm).prodMk
        continuousAt_const)
  exact (ha.clm_apply ho).sub ((ha.clm_apply hd).sub
    (((Inp.vreg_localF.cAt (Inp.good_of_temporal ht')).continuousAt.comp (f := i + δ) (hi.add hd)).sub
      ((continuousAt_const (y := 1-χ)).smul
        ((Inp.vreg_localF.cAt (Inp.good_of_temporal ht)).continuousAt.comp hi))))

section
variable [Epoch] {s : Side} {v : ℋ Sheet}

/-- Smooth response criterion up to any specified accuracy. -/
def answered [Cur] (s : Side) (χ : X 4 → ℝ) (i : X 4 → Inp ℝ)
    (v : Sheet) (ε : ℝ) : Prop :=
  ∃ u, Pocket s u ∧ ∀ x ∈ solveZoneX s,
    ‖errorX (standardX s x) (χ x) (i x) (spoolJet v x) (spoolJet u x)‖ ≤ ε

section
variable [Cur] {G : X 4 → CF} {b : ℝ} (hb : 0 < b) (hg : beats s G b)
include hb hg

/-- Iterate on the unscaled problem (unit budget for the source). -/
theorem many (n : ℕ) (q : Sheet) (hq : Ration s .source 1 q) :
    ∃ u : Sheet, Ration s .field (2*b) u ∧
      ∀ x ∈ solveZoneX s, ‖run G u x - q x‖ ≤ (1/2)^n := by
  induction n generalizing q with
  | zero =>
    refine ⟨0, Ration.zero.mono (by positivity), fun x hx => ?_⟩
    rw [map_zero, Pi.zero_apply, zero_sub, norm_neg, pow_zero]
    exact jets_val hq.jets trivial
  | succ n ih =>
    obtain ⟨u, v, hu, hv, h⟩ := hg q hq
    obtain ⟨w, hw, e⟩ := ih _ ((hv.smul (-2)).mono (by norm_num))
    refine ⟨_, (hu.add (hw.smul (1/2))).mono (by price only), fun x hx => ?_⟩
    rw [map_add, map_smul, Pi.add_apply, h hx, Pi.add_apply, Pi.smul_apply]
    specialize e x hx
    rw [Slab.SM.smul_apply] at e
    have id : q x + v x + (1/2:ℝ) • run G w x - q x =
        (1/2:ℝ) • (run G w x - (-2:ℝ) • v x) := by
      rw [smul_sub, smul_smul]
      norm_num
      abel
    rw [id, norm_smul, pow_succ', Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left e (by norm_num)

theorem turn (a : ℝ) (ha : 0 < a) (hs : a * (2*b) ≤ radius s)
    (q : Sheet) (hq : Ration s .source a q) (ε : ℝ) (he : 0 < ε) :
    ∃ u : Sheet, Pocket s u ∧ ∀ x ∈ solveZoneX s, ‖run G u x - q x‖ ≤ ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos he ha)
    (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨u, hu, h⟩ := many hb hg n _
    ((hq.smul a⁻¹).mono (by rw [abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne']))
  refine ⟨_, (hu.smul a).mono (by rwa [abs_of_pos ha]), ?_⟩
  intro x hx
  rw [map_smul, Pi.smul_apply, ← smul_inv_smul₀ ha.ne' (q x), ← smul_sub,
    norm_smul, Real.norm_of_nonneg ha.le]
  exact (mul_le_mul_of_nonneg_left (h x hx) ha.le).trans ((lt_div_iff₀' ha).mp hn).le

end

variable [Ladder]

theorem deliver (windy : Wind) {χ : ℋ (X 4 → ℝ)} {i : ℋ (X 4 → Inp ℝ)}
    (b : Intake s (wind s i v) (target s χ i v)) (ε : ℋ ℝ) (he : Ev (0 < ε)) :
    Ev (answered s χ i v ε) := by
  obtain ⟨q, hq, h⟩ := b.2.1.fund b.2.2
  have t := windy _ _ b.1
  have hp := quota_large s
  have r := h.ration (show _ < -1.5*quota s by price only [hp])
  have d : Ev (H.val ^ (-1.5*quota s) * (2 * H.val ^ (0.1*quota s)) ≤ radius s) := by
    simp only [radius]
    dominance only [hp]
  evt [hq, r, t, d, he]
  obtain ⟨u, hu, h⟩ := turn (Real.rpow_pos_of_pos H.pos _) t _
    (Real.rpow_pos_of_pos H.pos _) d _ r _ he
  rw [hq] at h
  exact ⟨u, hu, h⟩

end

/-! ## Compactness argument -/

/-- Auxiliary fixed point principle. We solve the linear-response problem
approximately, with slightly changed parameters (smoothing), and initially
only on a dense set. -/
theorem converge
    {E F P I : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E]
    [NormedAddCommGroup F] [TopologicalSpace P]
    {A : Set E} (hne : (closure A).Nonempty) (hcp : IsCompact (closure A))
    (hcv : Convex ℝ (closure A))
    (G : P → E → E → I → F)
    {p : P} {r : ℝ → P} (hp : Tendsto r (𝓝[>] 0) (𝓝 p))
    (ct : ∀ v ∈ closure A, ∀ u ∈ closure A,
      ContinuousAt (fun z => G z.1 z.2.1 z.2.2) (p, v, u))
    (lin : ∀ v, Convex ℝ {u | G p v u = 0})
    (solve : ∀ v ∈ A, ∀ ε > 0, ∃ u ∈ A, ∀ i, ‖G (r ε) v u i‖ ≤ ε) :
    ∃ v ∈ closure A, G p v v = 0 := by
  let graph := {z : E × E | z ∈ closure A ×ˢ closure A ∧ G p z.1 z.2 = 0}
  have hcl : IsClosed graph :=
    (hcp.prod hcp).isClosed.isClosed_eq
      (fun z hz => ((ct _ hz.1 _ hz.2).comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
      continuousOn_const
  have compact : IsCompact graph :=
    (hcp.prod hcp).of_isClosed_subset hcl (fun _ hz => hz.1)
  have dom : closure A ⊆ Prod.fst '' graph := by
    apply closure_minimal _ (compact.image continuous_fst).isClosed
    intro v hv
    obtain ⟨ε, te, he⟩ := exists_follows (l := 𝓝[>] (0:ℝ)) (p := fun t => 0 < t)
      (Eventually.frequently self_mem_nhdsWithin)
    obtain ⟨w, hw⟩ := Ev.exists_iff.mp (he.mono fun he => solve v hv _ he)
    obtain ⟨u, hu, tu⟩ := exists_cv_mem hcp (hw.mono fun h => subset_closure h.1)
    refine ⟨(v, u), ⟨⟨subset_closure hv, hu⟩, funext fun i => ?_⟩, rfl⟩
    have t := (ct v (subset_closure hv) u hu).tendsto.comp
      ((hp.comp te).prodMk_nhds (cv_const.prodMk_nhds tu))
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp t i).norm
      (te.mono_right nhdsWithin_le_nhds) (hw.mono fun h => h.2 i))
  obtain ⟨v, hv, _, he⟩ := kakutani_lcs (F := fun v => closure A ∩ {u | G p v u = 0}) hne hcp hcv
    (by
      rintro _ hv
      obtain ⟨_, ⟨⟨_, hu⟩, e⟩, rfl⟩ := dom hv
      exact ⟨⟨_, hu, e⟩, inter_subset_left, hcv.inter (lin _)⟩)
    (by simpa only [graph, mem_prod, mem_inter_iff, mem_ofPred_eq, and_assoc] using hcl)
  exact ⟨v, hv, he⟩

open TopologicalSpace

/-- Countable projections suffice to compactify in pointwise topology, if sequence limits
along our fixed ultrafilter are continuous (on a separable space). -/
theorem compactify {X Y Z : Type} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
    [NormedAddCommGroup Y] [ProperSpace Y]
    (A : Set Z) (f : Z → X → Y) (P : (X → Y) → Prop)
    (get : ∀ z : ℋ Z, Ev (z ∈ A) → ∃ g, Cv (f z) g ∧ Continuous g ∧ P g) :
    IsCompact (closure (f '' A)) ∧ ∀ h ∈ closure (f '' A), P h := by
  constructor
  · have bd (x : X) : ∃ b, ∀ z ∈ A, ‖f z x‖ ≤ b := by
      refine uniform_of_follows (l := 𝓟 A) (fun _ _ h _ hz => le_trans hz h) (fun z hz => ?_)
      obtain ⟨g, c, _⟩ := get z (hz (mem_principal_self A))
      exact ⟨_, (tendsto_pi_nhds.mp c x).norm.eventually (ge_mem_nhds (lt_add_one _))⟩
    choose b hb using bd
    apply (isCompact_univ_pi fun x => isCompact_closedBall (0 : Y) (b x)).closure_of_subset
    rintro _ ⟨z, hz, rfl⟩ x _
    exact mem_closedBall_zero_iff.mpr (hb x z hz)
  intro h hh
  have fit (d : ℕ → X) : ∃ g, Continuous g ∧ P g ∧ ∀ n, g (d n) = h (d n) := by
    let r : (X → Y) → ℕ → Y := fun g => g ∘ d
    have hr : Continuous r := continuous_pi fun _ => continuous_apply _
    have hmem : r h ∈ closure ((r ∘ f) '' A) := by
      rw [image_comp]
      exact mem_closure_image hr.continuousAt hh
    obtain ⟨v, cv, p⟩ := exists_follows (mem_closure_iff_frequently.mp hmem)
    obtain ⟨z, hz⟩ := Ev.exists_iff.mp p
    obtain ⟨g, c, cg, pg⟩ := get z (hz.mono And.left)
    have e := tendsto_nhds_unique ((c.post hr.continuousAt).congr_ev (hz.mono And.right)) cv
    exact ⟨_, cg, pg, congrFun e⟩
  obtain ⟨g, cg, pg, e⟩ := fit (denseSeq X)
  suffices g = h by rwa [← this]
  funext x
  obtain ⟨u, cu, _, t⟩ := fit (Nat.casesOn · x (denseSeq X))
  have gu : g = u := (denseRange_denseSeq X).equalizer cg cu (funext fun n =>
    (e n).trans (t (n+1)).symm)
  rw [gu]
  exact t 0

/-- Compactify smooth fields in the topology of their second jets, pointwise.
Higher regularity and bounds pass since we can work with sequences, losing one derivative. -/
theorem bank (A : Set Sheet) {b : ℝ} {k : ℕ∞} (hk : 2 ≤ k)
    (h : ∀ u ∈ A, JetsBd (k+1) u univ b) :
    IsCompact (closure (thread '' A)) ∧
    ∀ a ∈ closure (thread '' A), ∃ w, a = spoolJet w ∧ JetsBd k w univ b ∧
      w ∈ closure ((fun u : Sheet => u.val) '' A) := by
  apply compactify
  intro u hu
  have sym (x : ℋ (X 4)) : ordinary.Sym (k+1) u x (fun _ => 1) 1 :=
    .of_one_cost (.of_ev (hu.mono fun ha => (h _ ha).smooth x trivial))
      (fun w hw _ => ⟨b, by simpa using hu.mono (fun ha => (h _ ha).bound w hw x trivial)⟩)
  obtain ⟨w, c⟩ := exists_cvJet isOpen_univ (fun _ _ x _ => sym x)
  have j (x : X 4) := c x trivial x cv_const
  have t (x : X 4) : CvJet 0 (spoolJet u) x (spoolJet w) x :=
    Frozen.input_cvJet ((j x).lower (by simpa)) (by rw [Frozen.data_zero]; exact .const cv_const)
  refine ⟨_, tendsto_pi_nhds.mpr (fun x => (t x).val),
    continuous_iff_continuousAt.mpr (fun x => (t x).reg.continuousAt),
    w, rfl, ⟨fun x _ => (j x).reg, ?_⟩,
    isClosed_closure.mem_of_tendsto (tendsto_pi_nhds.mpr (fun x => (j x).val))
      (hu.mono fun ha => subset_closure ⟨_, ha, rfl⟩)⟩
  exact fun l hl x hx => le_of_tendsto ((j x).cv l hl).norm
    (hu.mono fun ha => (h _ ha).bound l (hl.trans le_self_add) x hx)

variable [Epoch] {s : Side}

section
variable [Cur]

theorem radius_pos (s : Side) : 0 < radius s :=
  Real.rpow_pos_of_pos H.pos _

theorem pocket_convex (s : Side) : Convex ℝ {u | Pocket s u} := by
  intro x hx y hy a b ha hb h
  have v := (Ration.smul hx a).add (Ration.smul hy b)
  rwa [abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, h, one_mul] at v

theorem pocket_shaped {w : TenF}
    (hw : w ∈ closure ((fun u : Sheet => u.val) '' {u | Pocket s u})) : Shaped s w := by
  have holds {P : TenF → Prop} (hc : IsClosed {w | P w}) (h : ∀ u, Pocket s u → P u) : P w :=
    closure_minimal (by rintro _ ⟨u, hu, rfl⟩; exact h u hu) hc hw
  exact ⟨⟨fun x k => holds (isClosed_eq (continuous_apply _) (continuous_apply x))
             (fun _ h => h.cycle.space x k),
          fun x => holds (isClosed_eq (continuous_apply _) (continuous_apply x))
             (fun _ h => h.cycle.time x)⟩,
         fun x hx => holds (isClosed_eq (continuous_apply x) continuous_const)
             (fun _ h => h.starts x hx)⟩

/-- Single-index limit and fixed point. Use `converge` on the compactification of
our ball, with `S.input g` the limit parameter and `r ε` smooth approximations. -/
theorem settle
    (hn : 10 ≤ nX s)
    (χ : X 4 → ℝ) (S : Frozen) (g : TenF)
    (r : ℝ → X 4 → Inp ℝ)
    (hp : Tendsto r (𝓝[>] 0) (𝓝 (S.input g)))
    (hg : COn 2 g univ)
    (ht : ∀ x (z : Ten ℝ), ‖z‖ ≤ radius s → Temporal (unpack (g x + z)))
    (base : ∀ x ∈ solveZoneX s, (1-χ x) • S.F g x = 0)
    (solver : ∀ ε > 0, ∀ v, Pocket s v → answered s χ (r ε) v ε) :
    ∃ w : TenF, (PerX T w ∧ StartsX s 3 w ∧ EqOn (S.F (g+w)) 0 (solveZoneX s)) ∧
      JetsBd (reach s) w univ (radius s) := by
  let D := solveZoneX s
  let G (p a b : Profiles) (x : D) :=
    errorX (standardX s x) (χ x) (p x) (a x) (b x)
  have lin a : Convex ℝ {b | G (S.input g) a b = 0} := by
    intro b hb d hd l m _ _ e
    refine funext fun x => ?_
    have h₁ := congrFun hb x
    have h₂ := congrFun hd x
    simp only [G, errorX, Pi.zero_apply, sub_eq_zero] at h₁ h₂ ⊢
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, h₁, h₂, ← add_smul, e, one_smul]
  have n2 : (2:ℕ∞) ≤ reach s := by exact_mod_cast (show 2 ≤ reach s by unfold reach; omega)
  let A := thread '' {u | Pocket s u}
  obtain ⟨cp, reg⟩ := bank {u | Pocket s u} n2 (fun u (hu : Pocket s u) =>
    jets_mono hu.jets (by simp only [Rank.count, reach]; exact_mod_cast (by omega)) le_rfl)
  have cv : Convex ℝ (closure A) := ((pocket_convex s).linear_image _).closure
  have ne : (closure A).Nonempty :=
    ⟨_, subset_closure ⟨_, Ration.zero.mono (radius_pos s).le, rfl⟩⟩
  have cont (a) (ha : a ∈ closure A) b :
      ContinuousAt (fun z => G z.1 z.2.1 z.2.2) (S.input g, a, b) := by
    refine continuousAt_pi.mpr fun x => error_cont _ _
      (((continuous_apply (x:X 4)).comp continuous_fst).continuousAt)
      ((continuous_apply (x:X 4)).comp (continuous_fst.comp continuous_snd)).continuousAt
      ((continuous_apply (x:X 4)).comp (continuous_snd.comp continuous_snd)).continuousAt ?_ ?_
    · simpa only [add_zero] using! ht x 0 (by rw [norm_zero]; exact (radius_pos s).le)
    · obtain ⟨v, rfl, hv, _⟩ := reg a ha
      exact ht x (v x) (jets_val hv trivial)
  have trial : ∀ a ∈ A, ∀ ε > 0, ∃ b ∈ A, ∀ x, ‖G (r ε) a b x‖ ≤ ε := by
    rintro _ ⟨v, hv, rfl⟩ ε he
    obtain ⟨u, hu, h⟩ := solver ε he v hv
    exact ⟨_, ⟨u, hu, rfl⟩, fun x => h _ x.property⟩
  obtain ⟨a, ha, he⟩ := converge ne cp cv G hp (fun a ha b _ => cont a ha b) lin trial
  obtain ⟨w, rfl, h, hw⟩ := reg a ha
  refine ⟨_, ⟨(pocket_shaped hw).cycle, (pocket_shaped hw).starts, fun x hx => ?_⟩, h⟩
  have eqn := congrFun he ⟨x, hx⟩
  simp only [G, errorX, request, Pi.zero_apply, sub_sub_cancel] at eqn
  rw [localF_eq S g x, base x hx, sub_zero] at eqn
  rw [←localF_eq, Frozen.input_add _ (hg x trivial)
    ((h.smooth x trivial).lower n2)]
  exact eqn

end

/-! ## Smoothing and the smooth-response criterion -/

open MeasureTheory BlurWindow

theorem blur_cv [Cur] {f : Profiles} (hf : COn 0 f univ) :
    Tendsto (fun h => H.blur .omni h f) (𝓝[>] 0) (𝓝 f) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  have hf := continuous_iff_continuousAt.mpr fun y => (hf y trivial).continuousAt
  have e : H.blur .omni 0 f x = f x := by
    simp [Scale.blur, integral_smul_const, H.smoke_mass omni_valid]
  have hc : Continuous (fun h => H.blur .omni h f x) := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (compact_stencil omni)
    · exact (((H.smoke_smooth omni_valid).continuous.comp continuous_snd).smul
        (hf.comp (continuous_const.add (continuous_fst.smul continuous_snd)))).continuousOn
    · intro h y _ hy
      rw [image_eq_zero_of_notMem_tsupport (fun hh =>
        hy (interior_subset (H.smoke_supp omni_valid hh))), zero_smul]
  rw [←e]
  exact hc.continuousAt.continuousWithinAt

variable [Ladder] [Kit]

theorem temp_base {g : ℋ TenF}
    (lg : (View.all H _).Low (rangeX s) (-10*quota s) (g - gX s)) :
    Ev (∀ x z, ‖z‖ ≤ radius s → Temporal (unpack (g x + z))) := by
  refine Ev.forall_iff.mpr fun x => Ev.forall_imp.mpr fun z hz => ?_
  have hp := quota_large s
  have hg := (lg.bd.all_val x).mono (show _ ≤ -quota s by price only [hp])
  have hc' := (healthy (actual_smooth s) x).advance
    (g' := g x) (hg.cv_of_neg (by price only [hp]))
  refine (hc'.advance ?_).temporal
  simp only [add_sub_cancel_left]
  exact ((radius_bd s).mono_left (hz.mono fun h => h.trans (le_abs_self _))).cv_of_neg
    (by price only [hp])

/-- Nonlinear zone solve. -/
public theorem spin (air : Air) (windy : Wind) : Shuttle := by
  intro s S g h ls lg init
  obtain ⟨χ, hχ, alg⟩ := air s
  -- Smooth the background jet, independently of whether it is still realized as a jet.
  let f : ℋ Profiles := S.input g - spool s
  have low : (View.all H _).Low (nX s) (-10*quota s) f :=
    input_gap (fun y _ => (actual_stock s).field.uc y trivial 2 le_top)
      (lg.lower (by unfold rangeX; omega)) (ls.lower (by unfold rangeX; omega))
  have solver : Ev (∀ ε > 0, ∀ v, Pocket s v →
      answered s χ (spool s + H.blur .omni ε f) v ε) := by
    refine Ev.forall_imp.mpr fun ε he => Ev.forall_imp.mpr fun v hv =>
      deliver windy (alg _ ?_ ?_ v hv) ε he
    · evt [h, low.blur_smooth H.blurry_omni he View.all_access, nominal_roll s] with h sm p
      rw [add_sub_cancel_left]
      exact ⟨fun _ _ => sm.contDiffAt, perX_blur ((per_input h.1 h.2).sub p.2) ..⟩
    · simp only [add_sub_cancel_left]
      exact low.blur H.blurry_omni he View.all_access
  have rf := low_regular (low.restrict (View.of_sub_all (s := univ)))
  have rg := low_regular (lg.restrict (View.of_sub_all (s := univ)))
  have e : Ev (∃ w : TenF, (PerX T w ∧ StartsX s 3 w ∧
      EqOn (S.F (g+w)) 0 (solveZoneX s)) ∧ JetsBd (reach s) w univ (radius s)) := by
    evt [hχ, init, temp_base lg, solver, (actual_smooth s).smooth, rf, rg]
      with hχ init temp solver sm rf rg
    refine settle (nX_large s) χ S g _ ?_ ?_ temp ?_ solver
    · simpa only [show spool s + f = S.input g from add_sub_cancel ..] using
        tendsto_const_nhds (x := spool s) |>.add (blur_cv (rf.lower zero_le))
    · rw [← add_sub_cancel (gX s) g]
      exact fun x hx => ((sm x hx).lower le_top).add
        ((rg x hx).lower (by unfold rangeX; norm_cast; omega))
    · intro x hx
      rcases le_total (startX s x) 4 with le|le
      · rw [init x hx le, smul_zero]
      · rw [hχ x hx le, sub_self, zero_smul]
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp e
  exact ⟨w, hw.mono And.left, low_of_global (radius_bd s) (hw.mono And.right)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX
