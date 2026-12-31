module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.Growth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverAxis
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverFusion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverDepth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEnergy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box

/-!
# Axial transport estimates

Given the extra damping hypothesis, we bound the axial propagators.
Normalize solutions by multiplying by μ. TT has pure rotation generator
after normalization. For constraints, and gauge after identification
with ambient vector components, this yields the respective physical
drift ODE. These systems have bounded rate; in the past tail the stronger
decay estimate comes by differentiating the supplied norm. To undo the
gauge identification, note extraction costs depth, injection costs
inverse depth, so going forward incurs no loss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

noncomputable section
open scoped Dominance Est
open ER ER.Raw Filter Topology Set

/-! ## Normalized transport solution -/

variable {E P ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)}
  {μ : ℋ (ℝ × ℝ → ℝ)} {N : ℋ (X 4 → Norms)} {t₀ : ℝ}
  {u r t : ℋ ℝ}

/-- Work on one axial ray u through the tube, with initial time r. -/
structure Trail (T : Test ι) (p : ℋ P) (g : ℋ (P → Tube))
    (μ : ℋ (ℝ × ℝ → ℝ)) (N : ℋ (X 4 → Norms)) (t₀ : ℝ) (u r : ℋ ℝ) : Prop where
  geo : T.Geo p g
  valid : T.Valid
  damp : T.Damping (g p) μ N t₀
  start : T.In (axisPt (u, r))

namespace Trail

variable (S : Trail T p g μ N t₀ u r)
include S

lemma first : T.At r := S.start.time

lemma at_point (ht : T.At t) : T.In (axisPt (u, t)) :=
  S.valid.axisPt_in (u := u) S.start.label ht

lemma axis (ht : T.At t) : Ev (Tube.Axis T.s (g p) (u, t)) :=
  (Inner.axis S.geo (S.at_point ht)).mono fun h => h.self_of_nhds

lemma ray {f : ℋ (P → ℝ × ℝ → E)} (h : T.RayJet p f) (ht : T.At t) :
    Ev (CAt 0 (fun v => f p (u, v)) t) := by
  evt [(h.drift _ (S.at_point ht)).uc 0 le_top] with hh
  exact hh.chain (f := fun v => (p, (u, v))) (by unfold CAt; fun_prop)

variable {H : ℋ (P → Lead E)}

lemma coeff (h : T.Ready p H) (ht : T.At t) :
    Ev (Ode.Coeff (fun v => (H p).transGen (u, v)) r t) := by
  refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => ?_
  have hv := S.first.seg ht hv
  evt [S.ray h.D hv, S.ray h.L hv] with hd hl
  unfold Lead.transGen
  exact hd.neg.add ((hl.tr.div_const 2).smul contDiffAt_const)

lemma trans_deriv [CompleteSpace E] (h : T.Ready p H) (ht : T.At t) (a : ℋ E) :
    Ev (HasDerivAt (fun v => (H p).trans u r v a)
      ((H p).transGen (u, t) ((H p).trans u r t a)) t) := by
  evt [S.coeff h ht] with hc
  simpa [Lead.trans] using hc.hasDerivAt.clm_apply (hasDerivAt_const t a)

/-- Normalized homogeneous solution on the time interval. -/
def Sol (_S : Trail T p g μ N t₀ u r) (H : ℋ (P → Lead E)) (w : ℋ (ℝ → E)) : Prop :=
  ∀ t : ℋ ℝ, T.At t → Ev (HasDerivAt w
    (-((H p).D (u, t) (w t)) + (g p).focus T.s (u, t) • w t) t)

lemma solution [CompleteSpace E] (h : T.Ready p H)
    (he : ∀ [Cur], (H p).L = (Quad.mkOf ((g p).A T.s)).L) (a : ℋ E) :
    S.Sol H (fun t => μ (u, t) • (H p).trans u r t a) := by
  intro t ht
  evt [S.trans_deriv h ht a, S.damp.scalar _ (S.at_point ht)] with hv hm
  rw [← he] at hm
  apply (hm.2.smul hv).congr_deriv
  simp only [map_smul, Lead.transGen, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.id_apply]
  module

lemma growth (ht : T.At t) :
    Ev (0 < μ (u, t)) ∧ Ev (0 < T.s.dt t) ∧
    T.K.g.Dom (μ (u, t) * T.s.dt t) 1 ∧ T.K.g.Dom (1 : ℋ ℝ) (μ (u, t) * T.s.dt t) :=
  ⟨(S.damp.scalar _ (S.at_point ht)).mono fun h => h.1,
    Span.ev_dt_pos T.s _, S.damp.growth _ (S.at_point ht)⟩

/-- Reduce a propagator estimate to one for normalized solutions. -/
lemma trans_bound [CompleteSpace E] (h : T.Ready p H)
    (he : ∀ [Cur], (H p).L = (Quad.mkOf ((g p).A T.s)).L) (ht : T.At t) {b : ℋ ℝ}
    (hb : ∀ w : ℋ (ℝ → E), S.Sol H w → T.K.g.Dom (w t) (‖w r‖ * b)) :
    T.K.g.Dom ((H p).trans u r t) (T.s.dt t / T.s.dt r * b) := by
  refine Gauge.Dom.of_clm fun a ha => ?_
  have hw := hb _ (S.solution h he a)
  have e [Cur] : (H p).trans u r r a = a := by simp [Lead.trans]
  simp only [e] at hw
  dominance! only [S.growth S.first, S.growth ht, ha, hw]

/-! ## TT: isometry after normalization -/

omit S in
lemma tt_norm {w : ℝ → ℂ} {s c : ℝ}
    (h : HasDerivAt w (c • (Complex.I * w s)) s) :
    HasDerivAt (fun t => ‖w t‖ ^ 2) 0 s := by
  have orth : inner ℝ (w s) (Complex.I * w s) = 0 := real_inner_I_smul_self ℂ _
  simpa only [real_inner_smul_right, orth, mul_zero] using h.norm_sq

lemma tt [Fintype ι] (ht : T.At t) :
    T.K.g.Dom (((g p).ttLead T.s).trans u r t) (T.s.dt t / T.s.dt r) := by
  refine (S.trans_bound (readyTT S.geo S.valid) (by intro; rfl) ht (b := 1) ?_).mono ?_
  · intro w hw
    have h : Ev (∀ v ∈ uIcc r t, HasDerivAt (fun v => ‖w v‖ ^ 2) 0 v) := by
      refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => ?_
      have hv := S.first.seg ht hv
      evt [hw v hv, S.axis hv] with hw hx
      rw [hx.tt_transport] at hw
      rw [neg_sub, sub_add_cancel] at hw
      exact tt_norm hw
    have he : Ev (‖w t‖ ^ 2 = ‖w r‖ ^ 2) := by
      evt [h] with h
      exact sub_eq_zero.mp ((intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f' := fun _ => 0) h intervalIntegrable_const).symm.trans intervalIntegral.integral_zero)
    dominance only [he]
  · exact Ev.all (by simp)

end Trail

/-! ## Physical systems -/

inductive Channel | x | c

namespace Channel

def pr : Channel → (Norms →L[ℝ] Ten ℝ)
  | .x => ContinuousLinearMap.fst ..
  | .c => ContinuousLinearMap.snd ..

def rhs (k : Channel) (G U : Ten ℝ) (A : Aux ℝ) (W : X 4) :
    X 4 → X 4 → X 4 :=
  match k with
  | .x => xDrift U A W
  | .c => cDrift G U A W

lemma rhs_scale (k : Channel) (G U : Ten ℝ) (A : Aux ℝ) (W ξ v : X 4) (s : ℝ) :
    k.rhs G U A W (s • ξ) v = s • k.rhs G U A W ξ v := by
  have h : (fun i => (s • ξ) i • v) = s • (fun i => ξ i • v) :=
    funext fun i => mul_smul ..
  cases k
  · rw [rhs, xDrift, h, (xFirst_linear ..).map_smul, dotProduct_smul, xDrift]
    module
  · rw [rhs, cDrift, h, (cFirst_linear ..).map_smul, dotProduct_smul, cDrift]
    module

lemma strict (k : Channel) {G : Ten ℝ} {a : Aux ℝ} {w : X 4} {n : Norms} {dn : Four Norms}
    (h : Strict G a w n dn) :
    Mat.PosDef (unpack (k.pr n)) ∧ StrictOne (invTen G) (k.pr n)
      (fun i => k.pr (dn i)) (k.rhs G (invTen G) a w) := by
  cases k
  · exact ⟨h.posX, h.dampX⟩
  · exact ⟨h.posC, h.dampC⟩

end Channel

/-- Physical frequency scaled so the path has parameter t. -/
def freq (s : Span) (g : Tube) (z : ℝ × ℝ) :=
  g.sigma s (axisPt z) • g.mom (axisPt z)

/-- RHS in tube coordinates on axis. -/
def ambientDrift (k : Channel) (s : Span) (g : Tube) (z : ℝ × ℝ) :=
  k.rhs (g.host (axisPt z)) (g.inv (axisPt z)) (g.aux (axisPt z))
    (g.background (g.emb (axisPt z))) (freq s g z)

section
variable {s : Span} {g : Tube} {z : ℝ × ℝ}

lemma freq_eq :
    freq s g z = (g.A s (axisPt z) 3 0)⁻¹ • g.dj s (axisPt z) 0 := by
  rw [freq, Tube.sigma, div_eq_inv_mul, mul_smul]
  rfl

lemma freq_velocity (h : Tube.Axis s g z) :
    HasDerivAt (fun t => g.emb (axisPt (z.1, t)))
      (Mat.mv (unpack (g.inv (axisPt z))) (freq s g z)) z.2 := by
  rw [freq, Mat.mv_smul]
  exact h.velocity

lemma freq_null (h : Tube.Axis s g z) : quad (g.inv (axisPt z)) (freq s g z) = 0 := by
  let ξ := g.mom (axisPt z)
  let U := unpack (g.inv (axisPt z))
  have he : Mat.bil U ξ ξ = 0 := h.mom_null
  change Mat.bil U (_ • ξ) (_ • ξ) = 0
  rw [Mat.bil_smul_left, Mat.bil_smul_right, he, smul_zero, smul_zero]

end

/-! ### Zero-order estimates on the axis -/

-- Reuse rate table (Pair): lift to constant functions, then take value.

private lemma rhs_j (B : Box ℝ Unit) (k : Channel)
    {G U : ℋ (ℝ → Ten ℝ)} {a : ℋ (ℝ → Aux ℝ)} {w ξ v : ℋ (ℝ → X 4)} {b : ℋ ℝ}
    (hg : B.J G 1) (hu : B.J U 1) (ha : B.J a 1) (hw : B.J w 1)
    (hξ : B.J ξ 1) (hv : B.J v b) :
    B.J (fun z => k.rhs (G z) (U z) (a z) (w z) (ξ z) (v z)) b := by
  cases k
  · dsimp only [Channel.rhs, xDrift, xFirst, dotProduct, Box.J]
    est_core
    dominance only
  · dsimp only [Channel.rhs, cDrift, dotProduct, Box.J]
    est_core
    dominance only

abbrev dummy (g : Gauge) : Box ℝ Unit := ⟨g, 0, (fun _ => 1), ⊤⟩

lemma lift_const {g : Gauge} {u : ℋ E} {a : ℋ ℝ} (h : g.Dom u a) :
    (dummy g).J (fun _ => u) a := Gauge.Sym.const h

lemma quad_dom {g : Gauge} {N : ℋ (Ten ℝ)} (h : g.Dom N 1) (v : ℋ (X 4)) :
    g.Dom (quad N v) (‖v‖ ^ 2) := by
  have hv : g.Dom v ‖v‖ := Gauge.Dom.self_norm
  have hj : (dummy g).J (fun _ => quad N v) (1 * ‖v‖ * ‖v‖) :=
    Box.r_rbil (lift_const h) (lift_const hv) (lift_const hv)
  simpa only [one_mul, sq] using hj.val

lemma mv_dom {g : Gauge} {M : ℋ (Mat 4)} (h : g.Dom M 1) {v : ℋ (X 4)} {b : ℋ ℝ}
    (hv : g.Dom v b) :
    g.Dom (M.mv v) b := by
  simpa only [one_mul] using (Box.r_mvM (lift_const h) (lift_const hv)).val

namespace Trail
variable (S : Trail T p g μ N t₀ u r)
include S

local notation "X₀" => (axisPt (u, t))

lemma rhs_dom (ht : T.At t) (k : Channel) (v : ℋ (X 4)) :
    ordinary.Dom (ambientDrift k T.s (g p) (u, t) v) ‖v‖ := by
  obtain ⟨hg, hu, ha, hw, hj, hr, _⟩ := S.damp.bounded _ (S.at_point ht)
  have hξ : ordinary.Dom (freq T.s (g p) (u, t)) 1 := by
    simp only [freq_eq]
    dominance! only [hj, hr]
  exact (rhs_j (dummy ordinary) k (lift_const hg) (lift_const hu) (lift_const ha)
    (lift_const hw) (lift_const hξ) (lift_const (Gauge.Dom.self_norm (x := v)))).val

lemma frm (ht : T.At t) : T.K.g.Dom ((g p).frm X₀) 1 := by
  obtain ⟨_, _, _, _, _, _, _, hf⟩ := S.damp.bounded _ (S.at_point ht)
  exact hf

lemma frm_inv (ht : T.At t) : T.K.g.Dom ((g p).frm X₀).inv 1 := by
  obtain ⟨hg, _⟩ := S.damp.bounded _ (S.at_point ht)
  let N₀ : ℋ (Mat 4) := nullGram.mm (((g p).frm X₀).tp.mm ((g p).base.metric ((g p).emb X₀)))
  have hj : (dummy T.K.g).J (fun _ => N₀) (1*(1*1)) :=
    Box.r_mm (Box.R.unit nullGram) (Box.r_mm (Box.r_tp (lift_const (S.frm ht)))
      (Box.r_unpack (lift_const (Gauge.Dom.of_ordinary hg))))
  have hd : T.K.g.Dom N₀ 1 := by simpa using hj.val
  refine hd.congr ?_
  evt [S.axis ht] with hx
  symm
  apply Mat.inv_eq_left_inv
  dsimp only [N₀]
  rw [Mat.mm_assoc, Mat.mm_assoc, ← Mat.pull, hx.point.frame, nullGram_mm]

lemma momE (ht : T.At t) :
    T.K.g.Dom ((g p).momE X₀) (T.s.d t)⁻¹ ∧ T.K.g.Dom ((g p).momE X₀)⁻¹ (T.s.d t) := by
  obtain ⟨_, _, _, _, hj, _, hjfi, hf⟩ := S.damp.bounded _ (S.at_point ht)
  have hv : T.K.g.Dom (((g p).frm X₀).tp.mv ((g p).dj T.s X₀ 0)) 1 :=
    mv_dom (Box.r_tp (lift_const hf)).val (Gauge.Dom.of_ordinary hj)
  have hjf : T.K.g.Dom ((g p).djFrame T.s X₀ 0 0) 1 := by
    simp only [Tube.djFrame_eq]
    exact hv.clm (.proj 0)
  have he [Cur] : (g p).momE X₀ = (g p).djFrame T.s X₀ 0 0 / T.s.d t :=
    Tube.Axis.momE_eq _ _ _
  simp only [he]
  constructor
  · dominance! only [hjf]
  · simp only [div_eq_mul_inv, mul_inv, inv_inv]
    dominance! only [hjfi]

open Tube.Axis

lemma inject (ht : T.At t) (v : ℋ (X 4)) :
    T.K.g.Dom (injectGauge (g p) X₀ v) ((T.s.d t)⁻¹ * ‖v‖) := by
  have hv := (mv_dom (S.frm_inv ht) (Gauge.Dom.self_norm (x := v))).clm gaugeMix
  unfold injectGauge
  dominance! only [(S.momE ht).1, hv]

lemma extract (ht : T.At t) (v : ℋ (X 4)) :
    T.K.g.Dom (extractGauge (g p) X₀ v) (T.s.d t * ‖v‖) := by
  unfold extractGauge
  apply mv_dom (S.frm ht)
  apply Gauge.Dom.clm
  dominance only [(S.momE ht).2]

/-! ### Decay from energy in the tail and bounded rate on short end -/

/-- The physical ODE (normalized solution in the corresponding components). -/
def Phys (_S : Trail T p g μ N t₀ u r) (k : Channel) (v : ℋ (ℝ → X 4)) : Prop :=
  ∀ s : ℋ ℝ, T.At s →
    Ev (HasDerivAt v (ambientDrift k T.s (g p) (u, s) (v s)) s)

def Decays (e : ℝ → ℝ) (t : ℝ) : Prop :=
  0 ≤ e t ∧ ∃ d, HasDerivAt e d t ∧ d ≤ -2 * e t

def energy (k : Channel) (g : Tube) (N : X 4 → Norms) (u : ℝ) (v : ℝ → X 4)
    (t : ℝ) :=
  quad (k.pr (N (g.emb (axisPt (u, t))))) (v t)

variable {k : Channel} {v : ℋ (ℝ → X 4)}

lemma energy_compare (ht : T.At t) (ht₀ : Ev (t ≤ t₀)) (k : Channel) (v : ℋ (ℝ → X 4)) :
    T.K.g.Dom (energy k (g p) N u v t) (‖v t‖ ^ 2) ∧
    T.K.g.Dom (‖v t‖ ^ 2) (energy k (g p) N u v t) := by
  obtain ⟨hn, h₁, h₂⟩ := S.damp.coercive _ (S.at_point ht) ht₀ (v t)
  refine ⟨quad_dom (hn.clm k.pr) _, ?_⟩
  cases k
  · exact h₁
  · exact h₂

lemma energy_decay (hv : S.Phys k v) (ht : T.At t) (ht₀ : Ev (t ≤ t₀)) :
    Ev (Decays (energy k (g p) N u v) t) := by
  evt [S.damp.damp _ (S.at_point ht) ht₀, hv _ ht, S.axis ht] with hd hv hx
  obtain ⟨hr, hd, hp⟩ := hd
  have hx' := freq_velocity hx
  rw [(hasDerivAt_pi.mp hx' 0).deriv] at hp
  obtain ⟨pos, h⟩ := k.strict hd
  obtain ⟨d, hd, le⟩ := h.decay (x := fun t => (g p).emb (axisPt (u, t))) (w := v) (b := 1)
    (by rw [one_smul]; exact hx') (hr.diff le_rfl) (by rw [one_smul]; exact hv)
    (freq_null hx) (lt_of_lt_of_le (by norm_num) hp) zero_le_one
  refine ⟨pos.nonneg _, d, hd, le.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith! only [hp]) (pos.nonneg _)

lemma tail (hv : S.Phys k v) (ht : T.At t) (hrt : Ev (r ≤ t)) (ht₀ : Ev (t ≤ t₀)) :
    T.K.g.Dom (v t) (‖v r‖ * Real.exp (r - t)) := by
  have hseg : Ev (∀ s ∈ Icc r t, Decays (energy k (g p) N u v) s) := by
    refine Ev.forall_iff.mpr fun s => Ev.imp_iff.mpr fun hs =>
      S.energy_decay hv (S.first.seg ht (hs.mono fun h => Icc_subset_uIcc h)) ?_
    evt [hs, ht₀] with hs ht₀
    exact hs.2.trans ht₀
  have hle : Ev (|energy k (g p) N u v t| ≤ energy k (g p) N u v r * Real.exp (r - t) ^ 2) := by
    evt [hrt, hseg] with hrt hseg
    rw [abs_of_nonneg (hseg t (right_mem_Icc.mpr hrt)).1, mul_comm,
      ← Real.exp_nat_mul, show (2 : ℕ) * (r - t) = -2 * (t - r) by push_cast; ring]
    refine energy_integrate hrt fun s hs => ?_
    obtain ⟨-, d, hd, le⟩ := hseg s hs
    exact ⟨d, hd.hasDerivWithinAt, le⟩
  have hr₀ : Ev (r ≤ t₀) := by
    evt [hrt, ht₀] with hr ht
    exact hr.trans ht
  dominance only [hle, S.energy_compare ht ht₀ k v, S.energy_compare S.first hr₀ k v]

lemma short (hv : S.Phys k v) {s : ℋ ℝ} (hs : T.At s) (ht : T.At t)
    (hst : Ev (s ≤ t)) (hs₀ : Ev (t₀ ≤ s)) :
    T.K.g.Dom (v t) (‖v s‖ * Real.exp (s - t)) := by
  obtain ⟨c, hc⟩ := S.damp.future
  have hl : Ev (t-s ≤ c-t₀) := by
    evt [S.valid.le_hi ht, hc, hs₀] with ht hc hs
    exact sub_le_sub (ht.trans hc) hs
  have dt : ordinary.Dom (t-s) 1 := by
    apply Gauge.Dom.of_const (C := c-t₀)
    evt [hst, hl] with hst hl
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst), abs_one, mul_one] using hl
  have h := Ode.growth (f := v) (fun w => ambientDrift k T.s (g p) (u, w) (v w)) dt
    (fun w hw => ⟨hv _ (hs.seg ht hw), S.rhs_dom (hs.seg ht hw) k _⟩)
  have e : Ev (Real.exp (t₀-c) ≤ Real.exp (s-t)) :=
    hl.mono fun hl => Real.exp_le_exp.mpr (by linarith only [hl])
  dominance only [e, h, Real.exp_pos (t₀-c)]

/-- Stitch the energy-decay bound with bounded-rate control at late times. -/
lemma decay (hv : S.Phys k v) (ht : T.At t) (hrt : Ev (r ≤ t)) :
    T.K.g.Dom (v t) (‖v r‖ * Real.exp (r - t)) := by
  by_cases h : Ev (t ≤ t₀)
  · exact S.tail hv ht hrt h
  by_cases h' : Ev (t₀ ≤ r)
  · exact S.short hv S.first ht hrt h'
  have hb : Ev (t₀ ≤ t) := (Ev.not_iff.mpr h).mono fun h => le_of_not_ge h
  have ha : Ev (r ≤ t₀) := (Ev.not_iff.mpr h').mono fun h => le_of_not_ge h
  have hs : T.At t₀ := S.first.seg ht (by
    evt [ha, hb] with ha hb
    exact Icc_subset_uIcc ⟨ha, hb⟩)
  have h : Ev (Real.exp (r-t) = Real.exp (r-t₀) * Real.exp (t₀-t)) :=
    Ev.all (by intro; rw [← Real.exp_add, sub_add_sub_cancel])
  dominance only [S.short hv hs ht hb (Ev.all le_rfl), S.tail hv hs ha (Ev.all le_rfl), h]

/-! ### Constraint transport -/

lemma c_phys (hv : S.Sol (fun q => ((g q).linC T.s).lead) v) :
    S.Phys .c v := by
  intro t ht
  evt [hv t ht, S.axis ht] with hv hx
  rw [ambientDrift, freq, Channel.rhs_scale]
  rw [hx.constraint] at hv
  exact hv

lemma dt_decay (hrt : Ev (r ≤ t)) :
    Ev (T.s.dt t / T.s.dt r * Real.exp (r - t) ≤
      T.s.dt t ^ (0.8 : ℝ) / T.s.dt r ^ (0.8 : ℝ)) := by
  evt [S.damp.rate, hrt] with hm hrt
  unfold Span.dt Span.d
  simp only [← Real.exp_mul, ← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hrt), hrt]

lemma c [Fintype ι] (ht : T.At t) (hrt : Ev (r ≤ t)) :
    T.K.g.Dom (((g p).linC T.s).lead.trans u r t)
      (T.s.dt t ^ (0.8 : ℝ) / T.s.dt r ^ (0.8 : ℝ)) := by
  refine (S.trans_bound (readyC S.geo S.valid) (by intro; rfl) ht
    (fun _ hw => S.decay (S.c_phys hw) ht hrt)).mono ?_
  evt [S.dt_decay hrt, Span.ev_dt_pos T.s t, Span.ev_dt_pos T.s r] with h ht hr
  rwa [abs_of_pos (by positivity), abs_of_pos (by positivity)]

/-! ### Gauge transport -/

lemma gauge_phys (hv : S.Sol (fun q => (g q).gaugeLead T.s) v) :
    S.Phys .x (fun s => extractGauge (g p) (axisPt (u, s)) (v s)) := by
  intro s hs
  evt [hv s hs, S.axis hs] with hv hx
  rw [ambientDrift, freq, Channel.rhs_scale]
  exact hx.gauge hv

lemma gauge_norm (hv : S.Sol (fun q => (g q).gaugeLead T.s) v)
    (ht : T.At t) (hrt : Ev (r ≤ t)) :
    T.K.g.Dom (v t) (‖v r‖ * 1) := by
  have hd := S.decay (S.gauge_phys hv) ht hrt
  have hr := S.extract S.first (v r)
  have he := S.inject ht (extractGauge (g p) (axisPt (u, t)) (v t))
  have he' := he.congr ((S.axis ht).mono fun h => h.gauge_inv (v t))
  have hexp : Ev (Real.exp (r - t) ≤ 1) :=
    hrt.mono fun h => Real.exp_le_one_iff.mpr (sub_nonpos.mpr h)
  dominance only [hd, hr, he', hexp, S.valid.good.d_mono hrt, S.valid.d_size ht, S.valid.d_size S.first]

lemma gauge_bound [Fintype ι] (ht : T.At t) (hrt : Ev (r ≤ t)) :
    T.K.g.Dom (((g p).gaugeLead T.s).trans u r t) (T.s.dt t / T.s.dt r) := by
  have h := S.trans_bound (readyGauge S.geo S.valid) (by intro; rfl) ht
    (fun _ hv => S.gauge_norm hv ht hrt)
  simpa only [mul_one] using h

end Trail

end

public noncomputable section

open ER

lemma geometry {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Axes P ι] [Fintype ι] {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)}
    (hg : T.Geo p g) (ht : T.Valid)
    {μ : ℋ (ℝ × ℝ → ℝ)} {N : ℋ (X 4 → Norms)} {t₀ : ℝ}
    (hd : T.Damping (g p) μ N t₀) :
    T.Geometry p g := by
  have tr {u r : ℋ ℝ} (h : T.In (axisPt (u, r))) : Trail T p g μ N t₀ u r :=
    ⟨hg, ht, hd, h⟩
  refine ⟨hg, ?_, ?_, ?_⟩
  · intro u r t hr ht'
    exact (tr hr).tt (t := t) ht'.time
  · intro u r t hr ht'
    exact (tr hr).gauge_bound (t := t) ht'.time
  · intro u r t hr ht'
    exact (tr hr).c (t := t) ht'.time

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner
