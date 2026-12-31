module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Score
public import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.SpeedJetTheory
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.RealTheory
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Tame
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices
import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.GevreyRemainder
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Regular

/-!
# Cost regime for the periodic validation estimates

All losses here are in fixed orders. The period and duration are
controlled and viscosity positive. We charge high norms even when
only using them through a logarithm.

* `Cost`: high-order periodic costs
* `Config` from `Climate`
* `stable`: linear stability, pricing velocity gradient using logs
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.RN.Audit

open Set VX Chamber
open scoped ContDiff FastVector

section

/-- Cumulative jet cost with smooth right-regularity. -/
structure Cost (L : ℝ) (I : Set ℝ) (k : ℕ) (u : Wind) (R : ℝ) : Prop where
  pos : 0 < L
  cx : CxRPer ∞ L u I
  jet : ∀ t ∈ I, JetBoundOn k 1 1 (u t) univ R

structure Rate (I : Set ℝ) (a : ℝ → ℝ) (R : ℝ) : Prop where
  reg : BRCOn a I
  le : ∀ t ∈ I, |a t| ≤ R

/-- A simultaneous price for all parts of a load. -/
structure Tested (L : ℝ) (I : Set ℝ) (k : ℕ) (A : Load) (R : ℝ) : Prop where
  ambient : Cost L I k A.H R
  speed : Rate I A.σ R
  visc : Rate I A.ν R

export RHS (drag selfField rhs rhs₀ rhs₁ rhs₂ linear dt₀ dt₁ dt₂)

variable {L : ℝ} {I J : Set ℝ} {k j : ℕ} {A : Load} {a : ℝ → ℝ}
variable {u v : Wind} {R S : ℝ}

namespace Cost

lemma bc (hu : Cost L I k u R) (t) (ht : t ∈ I) : bcNorm k (u t) ≤ R :=
  (hu.jet t ht).sup_le univ_nonempty

lemma le (hu : Cost L I k u R) (t) (ht : t ∈ I) (x) : ‖u t x‖ ≤ R :=
  (hu.jet t ht x trivial).norm_le

lemma mono (hu : Cost L I k u R) (h : J ⊆ I) : Cost L J k u R :=
  ⟨hu.pos, hu.cx.mono h, fun t ht => hu.jet t (h ht)⟩

lemma weaken (hu : Cost L I k u R) (h : R ≤ S) : Cost L I k u S :=
  ⟨hu.pos, hu.cx, fun t ht => (hu.jet t ht).weaken h⟩

lemma order (hu : Cost L I k u R) (h : j ≤ k) : Cost L I j u R :=
  ⟨hu.pos, hu.cx, fun t ht => (hu.jet t ht).order h⟩

lemma congr (hu : Cost L I k u R) (e : EqOn v u I) : Cost L I k v R :=
  ⟨hu.pos, hu.cx.congr e, fun t ht => e ht ▸ hu.jet t ht⟩

lemma add (hu : Cost L I k u R) (hv : Cost L I k v S) :
    Cost L I k (u + v) (R + S) :=
  ⟨hu.pos, hu.cx.add hv.cx hu.pos, fun t ht => (hu.jet t ht).add (hv.jet t ht)⟩

lemma neg (hu : Cost L I k u R) : Cost L I k (-u) R :=
  ⟨hu.pos, hu.cx.neg hu.pos, fun t ht => (hu.jet t ht).neg⟩

lemma sub (hu : Cost L I k u R) (hv : Cost L I k v S) :
    Cost L I k (u - v) (R + S) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

lemma rot (hu : Cost L I (k + 1) u R) :
    Cost L I k (rot u) (3 * (k + 1 : ℝ) * R) :=
  ⟨hu.pos, hu.cx.lin hu.pos .curl (by decide),
    fun t ht => by simpa [RN.rot] using (hu.jet t ht).curl zero_lt_one⟩

lemma lap (hu : Cost L I (k + 2) u R) :
    Cost L I k (fun t => coordLaplacian (u t)) ((3 * (k + 1 : ℝ) * (k + 1 + 1)) * R) :=
  ⟨hu.pos, hu.cx.lin hu.pos (.coordLaplacian ℝ) (by decide),
    fun t ht => by simpa [lapCost] using (hu.jet t ht).coordLaplacian zero_lt_one⟩

lemma drag (hu : Cost L I (k + 1) u R) (hv : Cost L I (k + 1) v S) :
    Cost L I k (drag u v) (9 * (k + 1 : ℝ) * R * S) :=
  ⟨hu.pos, hu.cx.bil hv.cx hu.pos .lieTwo (by decide) (by decide), fun t ht => by
    have h := (hu.jet t ht).lieTwo (hv.jet t ht) zero_lt_one
    norm_num at h
    exact h⟩

lemma selfField [KernelTheory] (hu : Cost L I k u R) :
    Cost L I k (selfField L u) (chamberBSC * L * R) :=
  ⟨hu.pos, hu.cx.biotSavart hu.pos, fun t ht => JetBoundOn.biotSavart (hu.jet t ht) hu.pos⟩

lemma smul (hu : Cost L I k u R) (ha : Rate I a S) :
    Cost L I k (a • u) (S * R) :=
  ⟨hu.pos, hu.cx.smul_time ha.reg hu.pos,
    fun t ht => ((hu.jet t ht).const_smul (a t)).weaken
      (mul_le_mul_of_nonneg_right (ha.le t ht) ((hu.jet t ht).nonneg univ_nonempty))⟩

lemma const_smul (hu : Cost L I k u R) (c : ℝ) :
    Cost L I k (c • u) (|c| * R) :=
  hu.smul ⟨.const c, fun _ _ => le_rfl⟩

lemma rhs (hu : Cost L I (k + 2) u R) (hv : Cost L I (k + 2) v S)
    {T} (ha : Tested L I (k + 2) A T) :
    Cost L I k (rhs A u v)
      (T * ((3 * (k + 1 : ℝ) * (k + 1 + 1)) * S) + 9 * (k + 1 : ℝ) * R * S) :=
  (hv.lap.smul ha.visc).sub
    ((hu.order (k + 1).le_succ).drag (hv.order (k + 1).le_succ))

end Cost

lemma Rate.mono (h : Rate I a R) (sub : J ⊆ I) : Rate J a R :=
  ⟨h.reg.mono sub, fun t ht => h.le t (sub ht)⟩

lemma Rate.weaken (h : Rate I a R) (le : R ≤ S) : Rate I a S :=
  ⟨h.reg, fun t ht => (h.le t ht).trans le⟩

lemma Rate.const_smul (h : Rate I a R) (c : ℝ) : Rate I (c • a) (|c| * R) :=
  ⟨h.reg.map (c • ContinuousLinearMap.id ℝ ℝ), fun t ht =>
    (abs_mul c (a t)).le.trans (mul_le_mul_of_nonneg_left (h.le t ht) (abs_nonneg c))⟩

namespace Tested

lemma order (h : Tested L I k A R) (le : j ≤ k) : Tested L I j A R :=
  ⟨h.ambient.order le, h.speed, h.visc⟩

lemma weaken (h : Tested L I k A R) (le : R ≤ S) : Tested L I k A S :=
  ⟨h.ambient.weaken le, h.speed.weaken le, h.visc.weaken le⟩

lemma mono (h : Tested L I k A R) (sub : J ⊆ I) : Tested L J k A R :=
  ⟨h.ambient.mono sub, h.speed.mono sub, h.visc.mono sub⟩

lemma reg (h : Tested L I k A R) : A.Reg L I :=
  ⟨h.visc.reg, h.speed.reg, h.ambient.cx⟩

lemma const_smul (h : Tested L I k A R) (c : ℝ) : Tested L I k (c • A) (|c| * R) :=
  ⟨h.ambient.const_smul _, h.speed.const_smul _, h.visc.const_smul _⟩

end Tested

/-! ## Error budget for RHS -/

/-- `u` evolves by `f` up to an error of cost `R`. -/
def Forced (L : ℝ) (I : Set ℝ) (k : ℕ) (u f : Wind) (R : ℝ) : Prop :=
  ∃ e : Wind, Cost L I k e R ∧ HasDtR u (f + e) I

namespace Forced

variable {f g : Wind}

lemma mono (h : Forced L I k u f R) (sub : J ⊆ I) : Forced L J k u f R := by
  obtain ⟨_, he, hd⟩ := h
  exact ⟨_, he.mono sub, hd.mono sub⟩

lemma loosen (h : Forced L I k u f R) (le : j ≤ k) (rs : R ≤ S) :
    Forced L I j u f S := by
  obtain ⟨_, he, hd⟩ := h
  exact ⟨_, (he.order le).weaken rs, hd⟩

lemma rebase (h : Forced L I k u f R) (he : Cost L I k (g - f) R) :
    Forced L I k u g (2 * R) := by
  obtain ⟨x, hx, hd⟩ := h
  rw [two_mul]
  exact ⟨_, hx.sub he, by rw [show g + (x - (g - f)) = f + x by abel]; exact hd⟩

lemma subtract (h : Forced L I k u f R) {q} (hv : HasDtR v g I) (e : EqOn (g - f) q I) :
    Forced L I k (v - u) q R := by
  obtain ⟨x, hx, hd⟩ := h
  exact ⟨_, hx.neg, (hv.sub hd).congr (eqOn_refl ..) (by
    intro t ht
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, ← e ht]
    abel)⟩

end Forced

end

/-! ## Regime -/

variable (p : CostBounds)

abbrev scenePrice := p.big 928.63
abbrev highPrice := p.big 928.65
abbrev lowPrice := p.S ^ (1.111 : ℝ)
abbrev energyPrice := p.S ^ (1.113 : ℝ)
abbrev fee := p.x 1.114

/-- Base load conditions for periodic validation. -/
structure Config (L a b : ℝ) (A : Load) : Prop where
  times : a ≤ b
  duration : b - a ≤ 4
  period : L = p.low 218
  reg : Tested L (Icc a b) 96 A (16 * p.S)
  speed : Rate (Icc a b) A.σ 2
  lower : ∀ t ∈ Icc a b, (p.V ^ 3)⁻¹ ≤ A.ν t

def Closed (I : Set ℝ) (w : Wind) : Prop := ∀ t ∈ I, coordDivergence (w t) = 0

def Sup (I : Set ℝ) (w : Wind) (B : ℝ) : Prop := ∀ t ∈ I, ∀ x, ‖w t x‖ ≤ B

/-- Adequate background field for energy estimates. -/
structure Steady (L : ℝ) (I : Set ℝ) (w : Wind) : Prop where
  cost : Cost L I 96 w (highPrice p)
  low : Sup I w (lowPrice p)
  closed : Closed I w

variable {p}

/-! ## Price conditions for fixed constants -/

class Fund (p : CostBounds) : Prop where
  bsc : chamberBSC ≤ p.L
  singular : |singularC 3 newtonC| ≤ p.L
  tame : TameTr (𝕜 := ℝ) lieTwo 96 (p.V ^ 3)
  cost [VarPairTheory] (k : ℕ) (hk : k ≤ 80) :
    (p.x 1.1135) ^ (VarPairTheory.linear k).choose ≤ fee p

open Filter in
lemma provided_fund [VarPairTheory] [TameTheory] : Provided Fund := by
  have hp (k : ℕ) :=
    Note.higher (m := .x 1.1135) (n := .x 1.114) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ((VarPairTheory.linear k).choose + 1)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have ht := TameTheory.tr (𝕜 := ℝ) (k := 96) .lieTwo (by decide)
  filter_upwards [provided_ready, Provided.finite (finite_Iic 80) (fun k _ => hp k)]
    with e hr hp scale
  have hL := Note.tendsto_cost (p := e) (m := .L) (by decide)
  filter_upwards [@hr scale, @hp scale, hL.eventually (eventually_ge_atTop chamberBSC),
    hL.eventually (eventually_ge_atTop |singularC 3 newtonC|),
    ((tendsto_pow_atTop (n := 3) (by decide)).comp
      (Note.tendsto_cost (m := .V) (by decide))).eventually ht]
    with i hr hp h₁ h₂ h₃
  refine ⟨h₁, h₂, h₃, fun k hk => ?_⟩
  rw [← Real.rpow_natCast]
  exact le_trans (Real.rpow_le_rpow_of_exponent_le (by spend [])
    (le_add_of_nonneg_right zero_le_one)) (hp k hk)

variable {L a b : ℝ} {A B : Load} {I J : Set ℝ} {w : Wind}

lemma Config.mono (h : Config p L a b A) {c d}
    (hc : a ≤ c) (hcd : c ≤ d) (hd : d ≤ b) :
    Config p L c d A :=
  ⟨hcd, (sub_le_sub hd hc).trans h.duration, h.period,
    h.reg.mono (Icc_subset_Icc hc hd), h.speed.mono (Icc_subset_Icc hc hd),
    fun t ht => h.lower t (Icc_subset_Icc hc hd ht)⟩

lemma Steady.mono (h : Steady p L I w) (sub : J ⊆ I) :
    Steady p L J w :=
  ⟨h.cost.mono sub, fun t ht => h.low t (sub ht), fun t ht => h.closed t (sub ht)⟩

variable [p.Ready]

omit [p.Ready] in
lemma Config.pos (h : Config p L a b A) : 0 < L :=
  h.reg.ambient.pos

lemma Config.visc (h : Config p L a b A) : Visc A.ν (Icc a b) := by
  refine ⟨h.reg.visc.reg.cont, h.reg.visc.reg.bdd, ⟨_, by spend [], h.lower⟩, fun t ht => ?_⟩
  change |A.ν t| ≤ 4 * A.ν t
  spend [h.lower t ht]

/-! ## From schedule hypotheses -/

variable {s : Schedule} {c : Camera p} {f : Staff} {W : ℝ}

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Model.sky_cost
    (m : Model s c f) :
    Cost s.L s.I 96 s.H (p.a 511) :=
  ⟨m.pos, m.ambient, fun t ht =>
    ((m.jet t ht 96).lower_unit 1 (by spend [])).weaken (by push_cast; spend [])⟩

/-- Bound the full wind at unit radius. The remainder contributes its global
bound, and the Gevrey background contributes the cost of changing radius. -/
lemma space {k R} (hk : k ≤ 96) (hL : 0 < s.L)
    (h : SpaceCost s c f k w R) (hw : CxRPer ∞ s.L w s.I) :
    Cost s.L s.I k w (p.a 701 * R + p.S) := by
  obtain ⟨g, _, h⟩ := h
  refine ⟨hL, hw, fun t ht => ?_⟩
  exact p.jetBoundOn_of_test_remainder hk (h.outer t ht) (h.gevrey t ht 96)

/-- On the workspace, use the local remainder bound to control the full
wind through order 96, independently of the global remainder bound. -/
lemma near {k R} (h : SpaceCost s c f k w R) (t) (ht : t ∈ s.I) :
    JetBoundOn 96 1 1 (w t) (workspace c f t) (p.a 701 * R) := by
  obtain ⟨g, _, h⟩ := h
  have sub : workspace c f t ⊆ perimeter c f 1 t := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [sub_self, norm_zero]; spend []⟩
  have hg := h.gevrey t ht 96
  have hrem := ((h.rough t ht).subset sub).order (show 96 ≤ 500 by decide)
  have h₀ := p.jetBoundOn_of_test_remainder (f := w t) (A := 0) le_rfl
    (by simpa using hrem) (hg.subset (subset_univ _))
  simpa using h₀

lemma rider (hL : 0 < s.L) (h : Rider s c f B) :
    Tested s.L s.I 96 B (p.big 928.3) := by
  refine ⟨(space le_rfl hL h.ambient h.reg.ambient).weaken (by spend []), ⟨h.reg.speed, ?_⟩,
    ⟨h.reg.nu, ?_⟩⟩
  · exact fun t ht => (h.speed t ht).trans (by spend [])
  · exact fun t ht => (h.visc t ht).trans (by spend [])

lemma config (m : Model s c f) (hv : Voucher p W) (h : Climate s c f W A) :
    Config p s.L s.a s.b A := by
  have hL := m.pos
  have hH : Cost s.L s.I 96 A.H (16 * p.S) := by
    rw [← sub_add_cancel A.H s.H]
    exact ((space le_rfl hL h.ambient (h.reg.ambient.sub m.ambient hL)).add m.sky_cost).weaken
      (by unfold small; spend [hv.low])
  have approx {x : ℝ} (hx : |x - 1| ≤ small W) : 1 / 2 ≤ x ∧ |x| ≤ 2 := by
    have : small W ≤ 1 / 2 := by unfold small; spend [hv.low]
    rw [abs_le] at hx ⊢
    constructor
    · linarith
    · constructor <;> linarith

  have hs : Rate s.I A.σ 2 :=
    ⟨h.reg.speed, fun t ht => (approx (h.speed t ht)).2⟩
  refine ⟨?_, ?_, m.period, ⟨hH, hs.weaken (by spend []), ⟨h.reg.nu, ?_⟩⟩, hs, ?_⟩
  · exact m.ab
  · rw [← m.a, ← m.b]; linarith only [m.woven.start, m.woven.stop]
  · intro t ht; spend [approx (h.visc t ht)]
  · intro t ht; spend [approx (h.visc t ht)]

/-! ## Low-log gradient control -/

variable [KernelTheory] [Fund p]

omit [KernelTheory] [Fund p] in
lemma exp_energyPrice : Real.exp (energyPrice p) = p.x 1.113 := by
  rw [CostBounds.Ready.x_eq]
  norm_num [energyPrice]

lemma low_log {u : R3 → R3} {M}
    (hL : L = p.low 218)
    (hh : JetBoundOn 1 1 1 u univ (p.big 980 * M))
    (hl : ∀ x, ‖u x‖ ≤ M) :
    JetBoundOn 1 1 1 (biotSavart L u) univ (p.S ^ (0.001 : ℝ) * M) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hl 0)
  have hp : 0 < L := by spend [hL]
  intro x _
  refine ⟨((JetBoundOn.biotSavart hh hp).everywhere x).smooth, ?_⟩
  have hv : ‖biotSavart L u x‖ ≤ chamberBSC * L * M := norm_biotSavart_local hp fun _ _ => hl _
  let r := (p.big 990)⁻¹
  have hr : 0 < r := by unfold r; spend []
  have hrL : r ≤ L := by unfold r; spend [hL]
  have hd := biotSavart_log (x := x) hh (.self hp) hr hrL hl
  rw [jetNorm_one]
  rw [max_eq_right zero_le_one, one_mul]
  refine (add_le_add hv hd).trans ?_
  have log : Real.log (L / r) ≤ p.S ^ (0.0001 : ℝ) := by
    rw [Real.log_le_iff_le_exp (div_pos hp hr)]
    have hx : p.x 0.0001 = Real.exp (p.S ^ (0.0001 : ℝ)) := by rw [CostBounds.Ready.x_eq]; norm_num
    unfold r; spend [hx, hL]
  spend [hL, show r = (p.big 990)⁻¹ from rfl, hM, log, Real.log_nonneg ((one_le_div hr).mpr hrL),
    chamberBSC_pos, Fund.bsc (p := p), Fund.singular (p := p)]

lemma Steady.velocity (h : Steady p L (Icc a b) w) (c : Config p L a b A) :
    Cost L (Icc a b) 96 (vel L A w) (p.big 950) :=
  (c.reg.ambient.add (h.cost.selfField.smul c.speed)).weaken
    (by spend [c.period, chamberBSC_pos, Fund.bsc (p := p)])

lemma Steady.gradient (h : Steady p L (Icc a b) w) (c : Config p L a b A)
    (t) (ht : t ∈ Icc a b) (x) :
    ‖fderiv ℝ (vel L A w t) x‖ ≤ energyPrice p := by
  have hb := low_log c.period
    (((h.cost.jet _ ht).order (by decide)).weaken (by spend [])) (h.low t ht)
  have hi := (((c.reg.ambient.order (by decide : 1 ≤ 96)).jet _ ht).add
    (hb.const_smul (A.σ t))).everywhere x
  exact (hi.fderiv_le zero_lt_one le_rfl).trans (by spend [c.speed.le t ht])

/-! ## Stability in the steady regime -/

/-- Stability in a form flexible enough to compare two nonlinear
solutions or approximations: the transporter and the vorticity
dual to the feedback need not come from the same field. This is
the chamber energy estimate (`VarPairTheory.linear`); the speed
factor moves onto `r`, and the low-log estimate keeps the exponential
loss affordable. -/
theorem stable [VarPairTheory] (c : Config p L a b A)
    {r u : Wind} {k R} (hk : k ≤ 80)
    (hw : Steady p L (Icc a b) w) (hr : Steady p L (Icc a b) r)
    (hu : CxPer ∞ L u (Icc a b))
    (hf : Forced L (Icc a b) (k + 12) u (linear L A w r u) R)
    (hi : JetBoundOn (k + 12) 1 1 (u a) univ R) :
    Cost L (Icc a b) k u (fee p * R) := by
  obtain ⟨e, he, hd⟩ := hf
  have hR := hi.nonneg univ_nonempty
  have hx := hu.cxRPer c.pos isCompact_Icc
  have hv := (hw.velocity c).order (show k + 12 ≤ _ by omega)
  have hw₀ := ((hr.cost.order (show k + 12 ≤ _ by omega)).smul c.speed).weaken
    (show _ ≤ p.big 950 by spend [])
  have hj := nat_le_infty (k + 12)
  refine ⟨c.pos, hx, fun t ht => ?_⟩
  refine (((hu.of_le (nat_le_infty k)).slice _ ht).jetOn c.pos).weaken (le_trans
    (b := (p.big 950 * Real.exp (energyPrice p)) ^ (VarPairTheory.linear k).choose * R) ?_ ?_)
  · refine (VarPairTheory.linear k).choose_spec c.pos c.times c.duration (.inl c.visc)
      (B := p.big 950) (G := energyPrice p) (v := selfField L u)
      (by spend []) (by spend []) (by spend [c.period]) (by spend [c.period]) hR
      (hv.cx.of_le hj) (hw₀.cx.of_le hj) ((hx.biotSavart c.pos).of_le hj) (he.cx.of_le hj)
      (hu.of_le hj) ?_ ?_ hv.bc hw₀.bc (hw.gradient c) ?_
      (hi.sup_le univ_nonempty) he.bc ?_ t ht

    · change HasDtR u (rhs A (vel L A w) u + (e - drag (selfField L u) (A.σ • r))) _
      refine hd.congr (eqOn_refl ..) ?_
      intro t _
      simp only [linear, Pi.add_apply, Pi.sub_apply, drag, Pi.smul_apply',
        lieTwo_op.const_smul_left_pi, lieTwo_op.const_smul_right_pi]
      abel
    · intro t ht
      rw [Pi.smul_apply', coordDivergence_op.const_smul_pi, hr.closed _ ht, smul_zero]
    · intro t ht x
      rw [Pi.smul_apply', Pi.smul_apply, norm_smul]
      spend [c.speed.le t ht, hr.low t ht x]
    · intro t _
      rw [selfField, sub_self]
      exact JetBoundOn.sup_le (fun _ _ => JetBoundAt.zero.weaken hR) univ_nonempty
  · rw [exp_energyPrice]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by spend []) (show _ ≤ p.x 1.1135 by spend []) _).trans
        (Fund.cost k hk)) hR

end PressureFeedback.ChamberPackets.RN.Audit

end

end OAI.MathematicalPhysics.NavierStokes
