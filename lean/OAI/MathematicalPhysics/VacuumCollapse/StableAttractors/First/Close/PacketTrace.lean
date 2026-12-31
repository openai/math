module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Program
-- begin internal
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSecondProduct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Here
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePacket
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohPrelude
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfRootSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfVenue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.PrincipalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.StaffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.FirstStatAuxBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatToneAux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.ToneBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCauchyField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Estimate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Energy trace on packets

The pole of the reduced symbol converts `L` to the scalar wave operator modulo
order one, giving the latter the same slab L² budget as first derivatives. In
each annulus apply ordinary wave energy, controlling energy on slices from
spacetime L² norms (no exponential loss). Finally use packet inverse Bernstein
in spacetime with slice norm to pass from differentiated to undifferentiated trace.

Roadmap:

* `scalar_bound` and `boxed`: scalarization by an order-zero multiple of `L`,
  using annular-frequency homogeneity bounds. `adj` uses the pole normalized
  for unit coefficient on the second time derivative; `off` removes low
  frequencies, with harmless remainder `rest`.
* `box_at` and `error_eq`: `Box` is the normalized principal wave times
  radius squared. So on the fixed annulus, applying the wave operator to
  a rescaled, cut off copy of the field (a `piece`) gives the corresponding
  piece of `Box` divided by radius squared, plus lower-order terms involving
  a wider cutoff.
* `local_energy` (ordinary) and `patched` (hyper version, absorbing subpower
  losses from coefficients): spacetime L² budgets on pieces of `Box` and
  wide jets together (`score`) give slice L² bounds on jets.
* `score_ok` provides those budgets and `slice_jet` gets the gain from
  controlling first derivatives too. Combined in `trace_packet`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false
open scoped Accelerate FastAdditive

attribute [local instance] Run.curr

-- begin internal

namespace PacketTrace
open scoped StableAttractors.Price

open Stat Solve Set MeasureTheory Filter
open scoped Topology Matrix.Norms.Elementwise
open scoped FastGear

variable [Cut] [Run] {u : ℋ (X 4)}
open Torus (br)
attribute [local instance] Root.matAxes

/-! ### Scalarization by the pole -/

/-- Composition consequence of the principal symbol of L.
The identity reduces L to a scalar wave modulo an order-one error. -/
theorem scalar_bound {u : ℋ (X 4)} (hu : Here u)
    {a b : ℋ (Loc → Staff)} {c : ℋ (Loc → ℂ)}
    (ha : (DSS.standard N.g).S 0 1 a)
    (hb : (DSS.standard N.g).S 1 1 b)
    (hc : (DSS.standard N.g).S 2 1 c)
    (ra : Ev (Reality per a))
    (rb : Ev (Reality per b))
    (he : Ev (∀ z, z.1 ≠ 0 →
      c z • (1 : Staff) = a z * Solve.principal (bg u z.1) z.2 + b z))
    {f : ℋ Met} {r : ℋ ℝ}
    (hr : Ev (Gear.Has per 30 f))
    (hf : H 1 f r) (hl : H 0 (L u f) r) :
    H 0 (DSS.op c f) r := by
  have h20 : Ev (Gear.Has per 20 f) := hr.mono fun h => h.lower (by price)
  have hpf : H 0 (Solve.op (unc u) f) r :=
    (hl.sub (hu.L_sub h20 (hf.lower (by price)))).congr (.all (sub_sub_cancel ..))
  obtain ⟨hp, rp⟩ := hu.principal_symbol
  have hrp : Ev (Gear.Has per (30-2) (Solve.op (unc u) f)) :=
    (op_bound hp rp (by unfold DSS.Ready; price) hr hr).1
  have hap : H 0 (Solve.op a (Solve.op (unc u) f)) r :=
    (MatOrder.of_standard ha ra).bound_one (by unfold DSS.Ready; price)
      hrp (hpf.lower (by price))
  have hbop : H 0 (Solve.op b f) r :=
    (MatOrder.of_standard hb rb).bound_one (by unfold DSS.Ready; price)
      hr (hf.lower (by price))
  have ready : DSS.Ready 4 2 30 := by unfold DSS.Ready; price
  have herr : H 0 (Solve.op a (Solve.op (unc u) f) - Solve.op (a * unc u) f) r := by
    obtain ⟨hh, hm⟩ := comp_bound ha hp ra rp ha hp ready
      (by unfold DSS.Ready; price) hr hf.has
    rw [show 1 - (0 + 2 - ((DSS.standard N.g).ρ - (DSS.standard N.g).δ)) = 0 by
      norm_num [DSS.standard]] at hh hm
    simp only [one_mul] at hm
    exact ⟨hh, hm.trans hf.norm⟩

  refine ((hap.sub herr).add hbop).congr ?_
  let M : ℂ →L[ℝ] Staff :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (1 : Staff)).restrictScalars ℝ
  obtain ⟨_, _, ht⟩ := hc.temper
  obtain ⟨_, _, hg⟩ := symbol_growth (hc.clm M)
  obtain ⟨_, _, hb⟩ := symbol_growth hb
  evt [ht, hg, hb, he, hr]
  have he' : Solve.op ((fun z => M (c z)) - b) = Solve.op (a * unc u) :=
    op_congr fun z hz => show M (c z) - b z = _ from sub_eq_iff_eq_add.mpr (he z hz)
  erw [sub_sub_cancel, ← he', hg.sub_op (hb.mono (by price) le_rfl) ready hr,
    sub_add_cancel]
  exact op_scalar ht ready hr

omit [Cut] [Run] in
/-- Normalize frequency on high end into a compact annulus. -/
lemma choose_r (ξ : X 4) : ∃ r : ℝ, 1 ≤ r ∧ r ≤ br ξ ∧ br ξ ≤ 4*r ∧
    ‖r⁻¹ • ξ‖ ≤ 4 ∧ (r = 1 ∨ 2 < len (r⁻¹ • ξ)) := by
  let r := max 1 (len ξ/3)
  have h := Torus.len_le_br (x := ξ)
  have h' := Torus.br_le (x := ξ)
  have h'' := Torus.one_le_br (x := ξ)
  have hr : 0 < r := by price!
  refine ⟨r, by price!, by price!, by price!, (norm_le_len _).trans ?_, ?_⟩ <;>
    rw [len_smul, abs_of_pos (inv_pos.mpr hr)]
  · rw [inv_mul_le_iff₀ hr]; price!
  · rw [lt_inv_mul_iff₀ hr]; price!

open Gauge

lemma normalized_inputs (hu : Here u) (z : ℋ Loc) (hz : Ev (z.1 ≠ 0))
    (r : ℋ ℝ) (hr : Ev (br z.2 ≤ 4*r)) :
    N.g.Drift ⊤ (fun y : Loc => (bg u y.1, r⁻¹ • y.2))
      z ((DSS.standard N.g).cap z) 1 := by
  simp only [DSS.Regime.cap, DSS.standard, Real.rpow_zero, Real.rpow_neg_one]
  refine Drift.prodMk ?_
    (Drift.of_linear (r⁻¹ • ContinuousLinearMap.snd ℝ (X 4) (X 4)) ?_)
  · refine (Sym.comp (f := Prod.fst)
      ((wheel_background hu).inputs.metric z.1 hz)
      (Fits.of_linear (ContinuousLinearMap.fst ℝ (X 4) (X 4)) ?_)).drift
    rintro (i|i) j <;> by_cases h : j = i <;> simp [h, Dom.zero, Dom.refl]
  · rintro (i|i)
    · simp [Dom.zero]
    · simp only [axis_inr, smul_apply, ContinuousLinearMap.coe_snd',
        one_div, Sum.elim_inr, one_mul]
      apply (Dom.refl.const_mul (4 * ‖axis (X 4) i‖)).mono_left
      evt [hr]
      have hb := Torus.br_pos z.2
      have hr' : 0 < r := by price
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr').le]
      apply le_trans _ (le_abs_self _)
      field_simp
      price

/-- Standard symbol bound via eventual homogeneity plus compactness;
uses `bank` to absorb nonuniformity w.r.t. the metric. -/
lemma symbol (hu : Here u)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Mat 4 → X 4 → E) (n : ℕ)
    (hs : ∀ g ξ, Temporal g → CAt ⊤ (Function.uncurry F) (g, ξ))
    (hh : ∀ g ξ (r : ℝ), 2 < len ξ → 1 ≤ r →
      F g (r • ξ) = r^n • F g ξ) :
    (DSS.standard N.g).S n 1 (fun y : Loc => F (bg u y.1) y.2) := by
  intro z hz
  choose r r₁ r₂ r₃ r₄ r₅ using fun [Cur] => choose_r z.2
  have hs' : N.g.Sym ⊤ (Function.uncurry F)
      (bg u z.1, r⁻¹ • z.2) (fun _ => 1) 1 := by
    have g := (wheel_background hu).climate.banked hz
    have v : N.g.Safe (Metric.closedBall 0 4) (r⁻¹ • z.2) :=
      Safe.of_compact (isCompact_closedBall ..) (.all (by
        intro; simpa [Metric.mem_closedBall] using r₄))
    exact (g.safe.prod v).sym (fun p hp => hs _ _ hp.1)
  have hr : N.g.Dom (r^n) (br z.2 ^ n) := .of_le (.all (by
    intro
    have hr : 0 ≤ r := one_pos.le.trans r₁
    rw [Real.norm_of_nonneg (pow_nonneg hr _)]
    exact (pow_le_pow_left₀ hr r₂ _).trans (le_abs_self _)))
  have he := (Sym.const hr).smul (hs'.comp (f := fun y : Loc => (bg u y.1, r⁻¹ • y.2))
    (normalized_inputs hu z hz r (.all r₃)).fits_one)
  simp only [one_mul, Real.rpow_natCast]
  simp only [mul_one] at he
  refine he.congr (.all ?_)
  intro
  simp only [Function.comp_apply, Function.uncurry_apply_pair]
  rcases r₅ with he|he
  · simp [he]
  have hc : Continuous (fun y : Loc => len (r⁻¹ • y.2)) := continuous_len.comp (by fun_prop)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds he)] with y hy
  rw [← hh _ _ _ hy r₁, smul_inv_smul₀ (zero_lt_one.trans_le r₁).ne']

section Symbols
omit [Cut] [Run]

def tau (g : Mat 4) : ℝ := -(g.inv 0 0)⁻¹
def bar (g : Mat 4) (ξ : X 4) : ℝ := tau g * Root.q g ξ

def off (ξ : X 4) : ℝ := Real.smoothTransition (len ξ ^ 2 - 1)

def adj (g : Mat 4) (ξ : X 4) : Staff :=
  (off ξ * tau g) • pole g ξ
def rest (g : Mat 4) (ξ : X 4) : Staff :=
  ((1 - off ξ) * bar g ξ) • 1

lemma off_low (ξ : X 4) (h : len ξ < 1) : off ξ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by price [len_nonneg ξ])

lemma off_high (ξ : X 4) (h : 2 < len ξ) : off ξ = 1 :=
  Real.smoothTransition.one_of_one_le (by price)

lemma off_scaled {ξ : X 4} {r : ℝ} (h : 2 < len ξ) (hr : 1 ≤ r) :
    off (r • ξ) = 1 :=
  off_high _ (by rw [len_smul]; price)

lemma bar_homo (g : Mat 4) (ξ : X 4) (t : ℝ) :
    bar g (t • ξ) = t^2 * bar g ξ := by
  simp [bar, Root.q]; ring

lemma smooth (g : Mat 4) (ξ : X 4) (h : Temporal g) :
    CAt ⊤ (Function.uncurry adj) (g, ξ) ∧
    CAt ⊤ (Function.uncurry rest) (g, ξ) ∧
    CAt ⊤ (fun z : Mat 4 × X 4 => (bar z.1 z.2 : ℂ)) (g, ξ) := by
  have fst : CAt ⊤ Prod.fst (g, ξ) := contDiffAt_fst
  have snd : CAt ⊤ Prod.snd (g, ξ) := contDiffAt_snd
  have hi := fst.matInv h.lorentz.det_neg.ne
  have ht := ((hi.entry 0 0).inv h.inv_zero_neg.ne).neg
  have hb : CAt ⊤ (Function.uncurry bar) (g, ξ) := ht.mul (hi.bil snd snd)
  have ho : CAt ⊤ (fun z : Mat 4 × X 4 => off z.2) (g, ξ) :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_len_sq.comp contDiff_snd).sub contDiff_const)).contDiffAt
  refine ⟨?_, ((contDiffAt_const.sub ho).mul hb).smul contDiffAt_const,
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ hb⟩
  by_cases he : ξ = 0
  · refine CAt.congr (f := fun _ => 0) contDiffAt_const ?_
    filter_upwards [(continuous_len.comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds (show len ξ < 1 by simp [he]))] with z hz
    simp [Function.uncurry, adj, off_low _ hz]
  · exact (ho.mul ht).smul (pole_smooth _ h he)

lemma split {g : Mat 4} (h : Temporal g) (ξ : X 4) :
    (bar g ξ : ℂ) • (1 : Staff) = adj g ξ * Solve.principal g ξ + rest g ξ := by
  rw [Complex.coe_smul]
  by_cases he : ξ = 0
  · simp [adj, rest, off_low _ (show len ξ < 1 by simp [he])]
  · unfold adj rest
    rw [smul_mul_assoc, (principal_pole _ h he).2, smul_smul, ← add_smul]
    unfold bar
    congr 1
    ring

lemma phases (g : Mat 4) (ξ : X 4) (i j : IX) :
    adj g (-ξ) i j = star (adj g ξ i j) ∧
    rest g (-ξ) i j = star (rest g ξ i j) := by
  have hb : bar g (-ξ) = bar g ξ := by simpa using bar_homo g ξ (-1)
  have hp : pole g (-ξ) = pole g ξ := by
    simpa using pole_homo g ξ (t := -1) (by norm_num)
  unfold adj rest
  rw [hb, hp]
  by_cases h : i = j <;> simp [off, h, pole]

end Symbols

/-- Scalar normalized wave operator: PDO definition, differential meaning
below via `op_diffpoly`. -/
def Box [Trial] (v : X 4) := DSS.op (E := Mat 4)
    (fun z => bar (bg v z.1) z.2)

lemma boxed (hu : Here u) {f : ℋ Met} {r : ℋ ℝ}
    (hr : Ev (Gear.Has per 30 f)) (hf : H 1 f r) (hl : H 0 (L u f) r) :
    H 0 (Box u f) r := by
  have hP := (wheel_background hu).inputs.per_g
  refine scalar_bound hu (a := fun z => adj (bg u z.1) z.2)
    (b := fun z => rest (bg u z.1) z.2) ?_ ?_ ?_ ?_ ?_ ?_ hr hf hl
  · simpa using symbol hu adj 0 (fun g ξ h => (smooth _ _ h).1)
      (fun g ξ r h hr => by
        simp [adj, off_high _ h, off_scaled h hr, pole_homo _ _ (by price : r ≠ 0)])
  · simpa using symbol hu rest 1 (fun g ξ h => (smooth _ _ h).2.1)
      (fun g ξ r h hr => by simp [rest, off_high _ h, off_scaled h hr])
  · simpa using symbol hu (fun g ξ => (bar g ξ : ℂ)) 2 (fun g ξ h => (smooth _ _ h).2.2)
      (fun g ξ r _ _ => by simp [bar_homo])
  · evt [hP]
    exact fun i j => ⟨fun _ _ _ => (phases _ _ i j).1,
      fun ξ x => congrArg (fun g => adj g ξ i j) (hP x)⟩
  · evt [hP]
    exact fun i j => ⟨fun _ _ _ => (phases _ _ i j).2,
      fun ξ x => congrArg (fun g => rest g ξ i j) (hP x)⟩
  · evt [(wheel_background hu).climate.temporal] with h
    exact fun z hz => split (h _ hz).1 z.2

open Wave

section BoxFormula
omit [Run]
variable [Trial]

lemma box_at (v : X 4) {f : Met} (hf : DSS.Has per 30 f)
    (x : X 4) (hx : x ≠ 0) (ht : Temporal (bg v x)) :
    Box v f x = len x ^ 2 • ∑ i, ∑ j,
      (wpOf (bg v x)).ell i j • pd i (pd j f) x := by
  let c : Fin 4 × Fin 4 → ℝ := fun i => (wpOf (bg v x)).ell i.1 i.2
  rw [Box, DSS.op_diffpoly (fun i : Fin 4 × Fin 4 => [i.1, i.2]) c _ hf hx]
  · simp only [c, pds_cons, pds_nil, List.length_cons, List.length_nil, Fintype.sum_prod_type,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  · intro ξ
    simp only [c, bar, tau, Root.q, Mat.bil, Finset.mul_sum, ht.ell_wpOf,
      Pi.smul_apply, smul_eq_mul, List.length_cons, List.length_nil, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    norm_num
    ring
  · norm_num [DSS.Ready]

end BoxFormula

/-! ### Energy from a vanishing end on the fixed annulus -/

section LocalEnergy
omit [Cut] [Run]
open Wave.Energy
open scoped Real

def ring : Set (X 4) := {x | len x ∈ Ioo (1/2) 2}
def shell : Set (X 4) := {x | len x ∈ Icc (1/2) 2}
def region (t : ℝ) : Set (X 4) := slab (uIcc (-π) t) ∩ ring

lemma shell_cube (x : X 4) (hx : x ∈ shell) : Torus.cube 4 ∈ 𝓝 x :=
  mem_of_superset (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
      (((norm_le_len x).trans hx.2).trans_lt (by price [Real.pi_gt_three]))))
    (Torus.ball_subset_cube _)

lemma shell_compact : IsCompact shell :=
  (isCompact_closedBall 0 2).of_isClosed_subset (isClosed_Icc.preimage continuous_len)
    fun x hx => mem_closedBall_zero_iff.mpr ((norm_le_len x).trans hx.2)

lemma shell_ne {x : X 4} (hx : x ∈ shell) : x ≠ 0 :=
  len_pos.mp (lt_of_lt_of_le (by norm_num) hx.1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def J (q : X 4 → E) := jet q (pd 0 q)

lemma J_cont {q : X 4 → E} (h : ∀ x, CAt 2 q x) : Continuous (J q) :=
  continuous_iff_continuousAt.mpr fun x =>
    ((h x).jet (n := 1) ((h x).pd 0 le_rfl)).continuousAt

lemma J_per {q : X 4 → E} (h : Torus.Per q) : Torus.Per (J q) := by
  intro x k
  funext o
  cases o with
  | none => exact h x k
  | some i => simp only [J, jet_pd]; exact h.pd _ _ _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma slice_shift {F : X 4 → E} (hp : Torus.Per F) (t : ℝ) :
    ∃ s ∈ Ioc (-π) π, (fun y => F (X.cons t y)) = (fun y => F (X.cons s y)) := by
  obtain ⟨k, h⟩ := (Torus.existsUnique_cube (X.cons (d := 3) t 0)).exists
  refine ⟨_, h 0, ?_⟩
  funext y
  symm
  convert hp (X.cons t y) (Fin.cons (k 0) 0)
  ext i
  cases i using Fin.cases <;> simp [Torus.step]

/-- Ordinary energy inequality: jet and residual pointwise dominated by `F`. -/
lemma local_energy [FiniteDimensional ℝ E]
    {p : X 4 → WP} {q : X 4 → E} {M : ℝ} {F : X 4 → ℝ}
    (hp : Regular p shell) (hq : ∀ x, CAt 2 q x) (hper : Torus.Per q)
    (hz : ∀ x ∈ Torus.cube 4, x ∉ tsupport DSS.χ → J q x = 0)
    (hm : 1 ≤ M) (hc : Energy.Cost p shell M)
    (hf : Continuous F)
    (he : ∀ x ∈ shell, ‖J q x‖ ≤ F x ∧ ‖error p q (pd 0 q) x‖ ≤ F x)
    (t : ℝ) :
    Torus.mass (fun y => J q (X.cons t y)) ^ 2 ≤
      tax E * M^10 * (2 * (Torus.cvol 4)⁻¹ * Torus.mass F ^ 2) := by
  obtain ⟨s, hs, hst⟩ := slice_shift (J_per hper) t
  rw [hst]
  let r := region s
  have o : IsOpen ring := isOpen_Ioo.preimage continuous_len
  have cl : IsClosed (slab (uIcc (-π) s)) :=
    isClosed_Icc.preimage (continuous_apply _)
  have sub : r ⊆ shell := fun _ h => Ioo_subset_Icc_self h.2
  have sub' : closure r ⊆ shell := closure_minimal sub shell_compact.isClosed
  have cell : r ⊆ Torus.cube 4 := fun _ h =>
    mem_of_mem_nhds (shell_cube _ (sub h))
  have w : Window (uIcc (-π) s) r :=
    ⟨inter_subset_left, fun x hx => inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (o.mem_nhds hx.2)),
      shell_compact.isBounded.subset sub⟩
  have buf : Buffered r (J q) := by
    intro x hx hn
    have out : x ∉ tsupport DSS.χ :=
      fun h => hn ⟨closure_minimal inter_subset_left cl hx, DSS.tsupport_χ h⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isClosed_tsupport _).isOpen_compl.mem_nhds out)]
      with y hy hout
    exact hz y (cell hy) hout
  have htrace : Estimates (-π) s r (J q) F (tax E * M^10) := by
    refine estimate w (p := p) ?_ (.inr buf)
      (fun x _ => hq x) (fun x _ => (hq x).pd _ le_rfl) hm ?_ hf.continuousOn ?_
    · exact ⟨fun x h => hp.smooth _ (sub' h), fun x h => hp.good _ (sub' h)⟩
    · exact ⟨fun x h => hc.coeff _ (sub' h),
        fun x h => hc.deriv _ (sub' h), fun x h => hc.quad _ (sub' h)⟩
    · intro x hx
      exact (he _ (sub hx)).2.trans (le_add_of_nonneg_left (by price))
  have null : cut r (-π) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => by
    have : -π < X.cons (-π) y 0 := (cell hy 0).1
    simp at this
  rw [Torus.mass_sq, Torus.integral_μ, smul_eq_mul]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := cut r s) (Torus.measurableSet_cube _) _ _]
  · apply (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) (Torus.cvol_le_one _)).trans
    refine htrace.trace.trans (mul_le_mul_of_nonneg_left ?_ (by price [tax_pos E]))
    have intF : IntegrableOn (fun x => F x ^ 2) (Torus.cube 4) :=
      Torus.integrable_μ_iff.mp (Torus.integrable_μ (hf.pow _))
    have dom : (∫ x in r, ‖J q x‖ ^ 2) ≤ ∫ x in r, F x ^ 2 :=
      setIntegral_mono_on (((J_cont hq).norm.pow 2).continuousOn.integrableOn_compact
        shell_compact |>.mono_set sub) (intF.mono_set cell)
          (cl.measurableSet.inter o.measurableSet)
        (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (he _ (sub hx)).1 _)
    have big := setIntegral_mono_set intF (.of_forall fun _ => sq_nonneg _) (.of_forall cell)
    rw [sliceSq, null, setIntegral_empty, zero_add, Torus.mass_sq,
      Torus.integral_μ, smul_eq_mul, mul_assoc, inv_mul_cancel_left₀ (Torus.cvol_pos _).ne']
    simp only [Real.norm_eq_abs, sq_abs]
    rw [two_mul]
    exact add_le_add (dom.trans big) big
  · intro y hy i; simpa using cell hy i.succ
  · intro y hy
    rw [hz]
    · simp
    · intro i; cases i using Fin.cases with
      | zero => simpa using hs
      | succ i => simpa using hy.1 i
    · intro h; exact hy.2 ⟨by simp [slab], DSS.tsupport_χ h⟩

end LocalEnergy

/-! ### Exact rescaling/cutoff calculations -/

section Patch
omit [Run]
open Wave.Energy DSS

abbrev piece (f : Met) (k : ℤ) := loc χ k f
abbrev wide (f : Met) (k : ℤ) := loc χBig k f

variable [Trial]

/-- The two sources controlling the wave equation of `piece`: the localized
scalar residual and first derivatives of the wider localization. -/
def score (v : X 4) (f : Met) (k : ℤ) (x : X 4) : ℝ :=
  ‖piece (Box v f) k x‖ + ‖J (wide f k) x‖

def coeff (v : X 4) (k : ℤ) (x : X 4) : WP :=
  wpOf (DSS.patch k (bg v) x)

def extra (q : Met) (i j : Fin 4) (x : X 4) :=
  pd i (pd j χ) x • q x +
    pd j χ x • pd i q x + pd i χ x • pd j q x

variable (f : Met) (k : ℤ) {x : X 4}

section
omit [Cut] [Trial]

lemma wide_eq (hx : x ∈ shell) :
    wide f k =ᶠ[𝓝 x] DSS.patch k f := by
  have h : len x ∈ Icc (1/3) (5/2) := by
    rcases hx with ⟨h₁, h₂⟩
    constructor <;> price
  filter_upwards [χBig_one h, shell_cube x hx] with y hy hq
  rw [wide, window_χBig.loc_apply _ _ hq, hy, one_smul]

lemma tile_eq (hx : x ∈ shell) :
    piece f k =ᶠ[𝓝 x] fun y => χ y • wide f k y := by
  filter_upwards [wide_eq f k hx, shell_cube x hx] with y hy hq
  rw [piece, window_χ.loc_apply _ _ hq, hy]

lemma χ_smooth (y : X 4) : CAt ⊤ χ y := window_χ.smooth.contDiffAt

lemma tile_pd (hx : x ∈ shell) (hw : CAt 2 (wide f k) x) (i : Fin 4) :
    pd i (piece f k) x = pd i χ x • wide f k x + χ x • pd i (wide f k) x :=
  (pd_congr i (tile_eq f k hx)).trans
    (pd_smul _ ((χ_smooth x).diff le_top) (hw.diff (by decide)))

lemma tile_pd2 (hx : x ∈ shell) (hw : CAt 2 (wide f k) x) (i j : Fin 4) :
    pds [i, j] (piece f k) x =
      χ x • pds [i, j] (DSS.patch k f) x + extra (wide f k) i j x := by
  rw [pds_congr _ (tile_eq f k hx), ← pds_congr [i, j] (wide_eq f k hx)]
  exact (pd_pd_smul i j ((χ_smooth x).lower le_top) hw).trans (add_comm _ _)

end

/-- Localization of `Box`. Only first derivatives of `wide` in the extra term. -/
lemma error_eq (v : X 4) (hx : x ∈ shell) (ht : Temporal (DSS.patch k (bg v) x))
    (hw : CAt 2 (wide f k) x)
    (hp : CAt 2 (piece f k) x) (hf : DSS.Has per 30 f) :
    ‖error (coeff v k) (piece f k) (pd 0 (piece f k)) x‖ =
      ‖(len x ^ 2)⁻¹ • piece (Box v f) k x +
        ∑ i, ∑ j, (coeff v k x).ell i j • extra (wide f k) i j x‖ := by
  rw [norm_error_time]
  simp only [pds_cons, pds_nil]
  rw [WP.acc_eq_trace _ hp, show piece (Box v f) k = loc χ k (Box v f) from rfl,
    window_χ.loc_apply _ (Box v f) (mem_of_mem_nhds (shell_cube x hx)), DSS.patch,
    box_at v hf _ (smul_ne_zero (by positivity) (shell_ne hx)) ht]
  congr 1
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ • pds [i, j] (piece f k) x = _
  rw [tile_pd2 f k hx hw]
  unfold DSS.patch
  rw [pds_comp_smul, show [i, j].length = 2 from rfl, smul_add]
  simp only [pds_cons, pds_nil,
    len_smul, abs_of_pos (show 0 < (2:ℝ)^k by positivity), smul_smul]
  congr 2
  unfold coeff DSS.patch
  have hn := len_pos.mpr (shell_ne hx)
  field_simp

omit [Cut] [Trial] in
lemma tile_zero (hp : Continuous (J (piece f k))) (hx : x ∈ Torus.cube 4)
    (hn : x ∉ tsupport χ) :
    J (piece f k) x = 0 := by
  let z := {y | J (piece f k) y = 0} ∪ tsupport χ
  have cl : IsClosed z := (isClosed_eq hp continuous_const).union (isClosed_tsupport _)
  suffices Metric.ball 0 Real.pi ⊆ z from
    (closure_minimal this cl (by
      rw [closure_ball _ Real.pi_pos.ne']
      exact Torus.cube_subset_ball 4 hx)).resolve_right hn
  intro y hy
  refine or_iff_not_imp_right.mpr fun h => ?_
  have he : piece f k =ᶠ[𝓝 y] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy, notMem_tsupport_iff_eventuallyEq.mp h]
      with t ht hc
    simp [piece, window_χ.loc_apply _ _ (Torus.ball_subset_cube _ ht), hc]
  funext o; cases o with
  | none => exact he.self_of_nhds
  | some i => rw [J, jet_pd, pd_congr i he]; simp [pd]

end Patch

/-! ### Patch bounds for hyper-sequences -/

section Budget
open scoped Dominance
open Wave.Energy DSS

variable (k : ℋ ℤ) {x : ℋ (X 4)}

lemma banked (hu : Here u) (hx : Ev (x ∈ shell)) :
    InBank (DSS.patch k (bg u) x) :=
  (wheel_background hu).climate.banked
    (hx.mono fun h => smul_ne_zero (by positivity) (shell_ne h))

lemma coeff_sym (hu : Here u) (hx : Ev (x ∈ shell)) :
    N.g.Sym ⊤ (coeff u k) x (fun _ => 1) 1 := by
  have hm := (wheel_background hu).inputs.metric ((2 : ℝ)^k • x)
    (hx.mono fun h => smul_ne_zero (by positivity) (shell_ne h))
  have hp : N.g.Sym ⊤ (DSS.patch k (bg u)) x (fun _ => 1) 1 := by
    refine hm.comp (f := fun y => (2 : ℝ)^k • y)
      (Fits.of_linear ((2 : ℝ)^k • ContinuousLinearMap.id ℝ (X 4)) fun i j => ?_)
    simp only [len_smul, smul_apply, ContinuousLinearMap.id_apply, map_smul]
    dominance only [hx.mono fun h => h.1]
  exact ((banked k hu hx).safe.sym (f := wpOf)
    (fun _ hg => hg.cAt_wpOf)).comp hp.drift.fits_one

lemma coeff_cost (hu : Here u) {e : ℝ} (he : 0 < e) :
    Ev (Regular (coeff u k) shell ∧ Energy.Cost (coeff u k) shell (powN e)) := by
  have h : Ev (∀ x ∈ shell,
      (CAt 1 (coeff u k) x ∧ (coeff u k x).Good) ∧ ‖coeff u k x‖ ≤ powN e ∧
      (∀ i, ‖pd i (coeff u k) x‖ ≤ powN e) ∧
      ∀ ξ, ‖ξ‖ ^ 2 ≤ powN e * (coeff u k x).quad ξ) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have s := banked k hu hx
    have hs := coeff_sym k hu hx
    refine Ev.and ((hs.uc.ev_one le_top).and (s.temporal.mono fun h => h.wpOf_good))
      (Ev.and (Scale.Bd.zero_iff.mpr hs.val _ he) (Ev.and ?_ ?_))
    · refine Ev.forall_finite.mpr fun i => ?_
      have hd := (hs.pd (l := 0) i le_top).val
      simp only [mul_one] at hd
      exact Scale.Bd.zero_iff.mpr hd e he
    · have hd := s.cost.pow 2
      simp only [one_pow] at hd
      evt [s.temporal, Scale.Bd.zero_iff.mpr hd e he] with t h
      intro ξ
      exact (t.wpOf_quad_lo ξ).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans h) (t.wpOf_good.quad_nonneg _))
  evt [h]
  exact ⟨⟨fun x hx => (h x hx).1.1, fun x hx => (h x hx).1.2⟩,
    fun x hx => (h x hx).2.1, fun x hx => (h x hx).2.2.1, fun x hx => (h x hx).2.2.2⟩

variable {f : ℋ Met}

lemma point (hu : Here u) (hx : Ev (x ∈ shell))
    (hp : Ev (∀ y, CAt 2 (piece f k) y))
    (hw : Ev (∀ y, CAt 2 (wide f k) y))
    (hf : Ev (DSS.Has per 30 f)) :
    N.g.Dom (J (piece f k) x) (score u f k x) ∧
      N.g.Dom (error (coeff u k) (piece f k) (pd 0 (piece f k)) x) (score u f k x) := by
  let s : ℋ ℝ := score u f k x
  have d : N.g.Dom (J (wide f k) x) s :=
    Dom.of_le (.all ((le_add_of_nonneg_left (norm_nonneg _)).trans (le_abs_self _)))
  have v : N.g.Dom (wide f k x) s := d.clm (.proj none)
  have w (i) : N.g.Dom (pd i (wide f k) x) s := by
    simpa only [ContinuousLinearMap.proj_apply, J, jet_pd] using d.clm (.proj (some i))
  have hs : N.g.Safe shell x := Safe.of_compact shell_compact hx
  have c (l : List (Fin 4)) : N.g.Dom (pds l χ x) 1 := by
    simpa using (hs.sym (fun y _ => χ_smooth y)).bound l le_top
  have c1 (i) : N.g.Dom (pd i χ x) 1 := c [i]
  have c0 : N.g.Dom (χ x) 1 := c []
  constructor
  · apply Dom.pi
    rintro (_|i)
    · exact (c0.smul v).congr_right (.all (one_mul _)) |>.congr
        (hx.mono fun h => (tile_eq _ _ h).self_of_nhds.symm)
    · refine ((((c1 i).smul v).add (c0.smul (w i))).congr_right (.all (one_mul _))).congr ?_
      evt [hw, hx]
      rw [J, jet_pd, tile_pd _ _ hx (hw _)]
  have hext (i j) : N.g.Dom (extra (wide f k) i j x) s :=
    ((((c [i, j]).smul v).add ((c1 j).smul (w i))).add ((c1 i).smul (w j))).congr_right
      (.all (one_mul _))
  have hb : N.g.Dom (piece (Box u f) k x) s :=
    Dom.of_le (.all ((le_add_of_nonneg_right (norm_nonneg _)).trans (le_abs_self _)))
  have hr : N.g.Dom (len x ^ 2)⁻¹ 1 :=
    hs.dom_of_continuousOn (fun _ h => ((continuous_len.pow 2).continuousAt.inv₀
      (pow_ne_zero _ (len_ne_zero.mpr (shell_ne h)))).continuousWithinAt)
  have sf := banked k hu hx
  have hm i j : N.g.Dom ((coeff u k x).ell i j) 1 :=
    (((sf.safe.sym (fun g h => (WP.cAt_ell _).comp g h.cAt_wpOf)).apply i).apply j).val
  have hsum : N.g.Dom (∑ i, ∑ j,
      (coeff u k x).ell i j • extra (wide f k) i j x) (1*s) :=
    Dom.sum _ fun i _ => Dom.sum _ fun j _ => (hm i j).smul (hext i j)
  apply (((hr.smul hb).add hsum).congr_right (.all (one_mul _))).mono_left
  evt [sf.temporal, hp, hw, hx, hf] with t hp hw hx hf
  exact (error_eq _ _ _ hx t (hw _) (hp _) hf).le

/-- Revised utility of `score`: local energy bounds the slice L² of the jet
if `score` has controlled spacetime L². -/
lemma patched (hu : Here u)
    (hp : Ev (∀ y, CAt 2 (piece f k) y))
    (hw : Ev (∀ y, CAt 2 (wide f k) y))
    (hf : Ev (DSS.Has per 30 f))
    {b : ℝ} (hc : Ev (Continuous (score u f k)))
    (hs : N.Bd b (Torus.mass (score u f k))) (t : ℋ ℝ) :
    N.Bd b (Torus.mass fun y => J (piece f k) (X.cons t y)) := by
  obtain ⟨M, h1, hM, h⟩ := take_loss (fun M =>
    (Regular (coeff u k) shell ∧ Energy.Cost (coeff u k) shell M) ∧
    ∀ x ∈ shell,
      ‖J (piece f k) x‖ ≤ M * score u f k x ∧
      ‖error (coeff u k) (piece f k) (pd 0 (piece f k)) x‖ ≤ M * score u f k x)
    fun e he => (coeff_cost k hu he).and (by
      refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
      obtain ⟨p, q⟩ := point k hu hx hp hw hf
      evt [p e he, q e he] with p q
      rw [abs_of_nonneg (show 0 ≤ score u f k x by unfold score; positivity)] at p q
      exact ⟨p, q⟩)
  have : Ev (Torus.mass (fun y => J (piece f k) (X.cons t y)) ^ 2 ≤
      tax (Mat 4) * M^10 * (2 * (Torus.cvol 4)⁻¹ * (M * Torus.mass (score u f k))^2)) := by
    evt [hp, hc, h1, h]
    simpa only [Torus.mass_smul, abs_of_nonneg (zero_le_one.trans h1)] using
      local_energy (F := M • score u f k) h.1.1 hp (per_loc _ _ _)
        (fun _ => tile_zero _ _ (J_cont hp)) h1 h.1.2 (continuous_const.smul hc) h.2 t
  dominance only [this, hM, hs]

end Budget

open Torus

variable {a b : ℝ}

/-! ### Packet/Sobolev norm bookkeeping and conclusion -/

variable {f : ℋ Met}

lemma score_ok (k : ℋ ℤ) (hw : Ev (∀ y, CAt 2 (wide f k) y))
    (hf : H 1 f (powN b)) (hl : H 0 (Box u f) (powN b)) :
    Ev (Continuous (score u f k)) ∧ N.Bd b (mass (score u f k)) := by
  obtain ⟨C, _, hC⟩ := DSS.window_χBig.loc_ub (E := Mat 4) 1
  have w : Ev (Bd 0 (J (wide f k)) (Fintype.card (Option (Fin 4)) * (C * Gear.norm per 1 f))) := by
    evt [hf.has, hw] with hf hw
    have h := hC (hf.2.bd.ub (NeZero.pos _)) k
    have hc : ContDiff ℝ 1 (wide f k) :=
      contDiff_iff_contDiffAt.mpr fun y => (hw y).of_le (by decide)
    apply bd_pi'
    rintro (_|i)
    · exact h.lower (by price)
    · simp only [J, jet_pd]; exact (h.pd_of_c1 hc i).lower (by price)
  have l := hl.has.mono fun h => h.2.bd.ub (NeZero.pos _) k
  constructor
  · evt [w, l]
    exact l.has.cont.norm.add w.has.cont.norm
  refine Scale.Bd.of_dom ((hl.norm.const_mul (Module.finrank ℝ (Mat 4))).add
    (((hf.norm.const_mul C).const_mul (Fintype.card (Option (Fin 4)))).const_mul
      (Module.finrank ℝ (Option (Fin 4) → Mat 4))) |>.mono_left ?_)
  evt [w, l]
  rw [Real.norm_of_nonneg (mass_nonneg _)]
  have hm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {x : X 4 → E} {r : ℝ} (hx : Bd 0 x r) :
      mass (fun y => ‖x y‖) ≤ Module.finrank ℝ E * r :=
    (mass_mono hx.has.cont.norm hx.has.cont (fun _ => by simp)).trans hx.mass_le
  exact (mass_add l.has.cont.norm w.has.cont.norm).trans
    ((add_le_add (hm l) (hm w)).trans (le_abs_self _))

section
omit [Cut]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℋ (X 4 → E)}

lemma local_reg (hq : N.BandT a a q) : Ev (∀ y, CAt 2 q y) :=
  Ev.forall_iff.mpr fun y => hq.reg.uc y 2 le_top

abbrev Pr (a b : ℝ) (q : ℋ (X 4 → E)) :=
  PriceT N a a .slice b (fun (_ _ _ : Unit) => q)

local instance : Unique (Unit × Unit) := ⟨inferInstance, fun _ => rfl⟩

/-- Inverse Bernstein in spacetime, measuring L² on slices. -/
lemma slice_jet [FiniteDimensional ℝ E] (hq : N.BandT a a q)
    (h : ∀ t : ℋ ℝ, N.Bd (b+a) (mass fun y => J q (X.cons t y))) :
    Pr a b q := by
  have hJ : N.BandT a a (J q) := Scale.BandT.pi_iff.mpr (by
    rintro (_|i)
    · exact hq
    · simp only [J, jet_pd]; exact hq.pd i)
  have hp : Pr a (b+a) (J q) := by
    refine ⟨fun _ _ _ => hJ, ToneT.slice_iff.mpr ⟨?_, fun _ t => ?_⟩⟩
    · evt [hJ.reg.per, local_reg hq] with hper hc
      exact fun _ _ _ => ⟨J_cont hc, hper⟩
    · simpa only [rss_unique, Real.norm_of_nonneg (mass_nonneg _)] using h t
  have hv : Pr a (b+a) q := hp.clm (.proj none)
  rw [← add_sub_cancel_right b a]
  exact hv.of_jet (.const _) (.const _) fun i =>
    (hp.clm (.proj (some i))).congr (.all (by
      intro; funext _ _ _ x; exact jet_pd ..))

end

omit [Cut] in
lemma costing (h : Cost a a .slab b f) (t : ℝ) :
    H t f (powN (b+t*a)) := by
  have p := h.packet
  exact ⟨p.zero.and (p.has t), by
    have x := (h.sob t).dom
    rw [max_self] at x
    exact x⟩

lemma main (hu : Here u)
    (hf : Cost a a .slab b f) (hl : Cost a a .slab (b+a) (L u f)) :
    Cost a a .slice b f := by
  refine ⟨fun _ _ _ => hf.packet, fun k => ?_⟩
  have h1 : H 1 f (powN (b+a)) := by simpa using costing hf 1
  have box := boxed hu (costing hf 30).has h1 (by simpa using costing hl 0)
  have hw := local_reg (hf.packet.loc DSS.window_χBig k)
  obtain ⟨hc, hs⟩ := score_ok k hw h1 box
  have hp := hf.packet.band k
  exact (slice_jet hp (patched k hu (local_reg hp) hw (hf.packet.has _) hc hs)).tone

end PacketTrace

-- end internal

/-- On packets localized at frequency exponent `a`, a slab L² budget `b`
plus slab budget `b+a` for `L` upgrades to slice L² budget `b`.
As in the Pass rules we state the nonnegative frequency case
(the only one of interest), though that hypothesis isn't needed. -/
public theorem trace_packet [Cut] [Run] {u : ℋ (X 4)} (hu : Here u)
    {a b : ℝ} (_ha : 0 ≤ a)
    {f : ℋ Met} (hf : Cost a a .slab b f)
    (hl : Cost a a .slab (b+a) (L u f)) :
    Cost a a .slice b f := /-impl-/
  PacketTrace.main hu hf hl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
