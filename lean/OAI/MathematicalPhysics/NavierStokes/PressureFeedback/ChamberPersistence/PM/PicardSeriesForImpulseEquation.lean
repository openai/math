module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPersistence.ChamberPersistenceFilm
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Z.PhysicalSpaceOperators
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Zones
import OAI.Analysis.Calculus.JetBounds.HolderComposition
import OAI.Analysis.Calculus.JetBounds.Series
import OAI.Analysis.ODE.CompleteFlow.Basic
import OAI.Analysis.VectorCalculus.MatrixIdentities
import Mathlib.Analysis.Normed.Group.Tannery


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.ODE.CompleteFlow
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ChamberPersistence.PM

open ChamberPackets Function Set Filter _root_.MeasureTheory
open ChamberPackets.VX (Schedule)
open ChamberPackets.RN (Wind)
open scoped FastVector FastPacket Topology ContDiff

variable {p : CostBounds}

/-- A successful tariff (we'll only need its three bounds, not
any formal norm structure). -/
structure Works (c : Camera p) (f : Staff) (k : ℕ) (t : Wind → ℝ → Prop) (B : ℝ) : Prop where
  weak {m A} : Strip c m → Strong p k m A → t m (B * A)
  strong {m A} : Strip c m → t m A → Strong p k m (B * A)
  feedback {m A} : Strip c m → t m A → t (feedback f m) (A / 2)

/-! ## Free impulse transport -/

variable {c : Camera p} {f : Staff} {s : Schedule} {k : ℕ}

section
variable {t r : ℝ}

/-- Label to physical one-form placement, unbundled. -/
def put (f : Staff) (t : ℝ) (n : R3 → R3) :=
  placed (f.Y₀ t) n ∘ invFun (f.Y₀ t)

/-- Back to $r$ from $t$. -/
def rel (f : Staff) (t r : ℝ) :=
  f.Y₀ r ∘ invFun (f.Y₀ t)

abbrev speed (p : CostBounds) := p.S ^ (1.10 : ℝ)

variable (scene : RN.Model s c f)
include scene

theorem put_start (n) : put f f.a n = n := by
  simpa only [put, scene.woven.initial, pullOne_id] using scene.moves.placed_pullOne f.a n

theorem rel_smooth : ContDiff ℝ ∞ (rel f t r) :=
  (scene.moves.good.smooth r).comp (scene.moves.good_inv.smooth t)

theorem jac_rel (x) :
    fderiv ℝ (rel f t r) x =
    f.F₀ r (invFun (f.Y₀ t) x) * (f.F₀ t (invFun (f.Y₀ t) x)).inverse := by
  rw [rel, fderiv_comp x (scene.moves.good.diff r _) (scene.moves.good_inv.diff t _),
    scene.moves.fderiv_inv]
  rfl

theorem transition (r n) :
    put f t n =
      fun x => transp (fderiv ℝ (rel f t r) x) (put f r n (rel f t r x)) := by
  funext x
  rw [jac_rel scene]
  simp only [put, comp_apply, placed, rel, scene.moves.inv_apply]
  rw [← mul_apply_eq_comp, ← transp_mul, ← mul_assoc,
    mat_inverse_mul (scene.moves.det_pos _ _).ne', one_mul]

variable [p.Ready]

-- The pointwise fee for a transition is exponential only in time *gap*.
theorem rel_pointwise (ht : t ∈ f.period) (hr : r ∈ f.period)
    {x} (hx : invFun (f.Y₀ t) x ∈ c.work) :
    ‖fderiv ℝ (rel f t r) x‖ ≤ Real.exp (speed p * |t - r|) := by
  rw [jac_rel scene]
  generalize invFun (f.Y₀ t) x = y at *
  let V s := f.F₀ s y * (f.F₀ t y).inverse
  let V' s := f.Ft₀ s y * (f.F₀ t y).inverse
  have ha : V t = 1 := mat_mul_inverse (scene.moves.det_pos _ _).ne'
  have h s : ‖V' s‖ ≤ speed p * ‖V s‖ := by
    have he : V' s = f.Ft₀ s y * (f.F₀ s y).inverse * V s := by
      unfold V
      rw [mul_assoc, ← mul_assoc (f.F₀ s y).inverse,
        mat_inverse_mul (scene.moves.det_pos _ _).ne', one_mul]
    rw [he]
    exact (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right (scene.woven.speed s hx) (norm_nonneg _))
  have hi : uIcc t r ⊆ f.period := ordConnected_Icc.uIcc_subset ht hr
  have hd s (hs : s ∈ uIcc t r) : HasDerivWithinAt V (V' s) (uIcc t r) s :=
    ((scene.woven.panel.deriv_jac y 0 (hi hs)).mul_const _).mono hi
  have hi' : IntervalIntegrable V' volume t r :=
    ((scene.woven.panel.good_slope 0).fderiv.intervalIntegrable y t r).mul_const _
  have hg := gronwall_deriv_norm hd hi' (by spend []) (fun s _ => h s)
  rw [ha, norm_one, one_mul, abs_sub_comm, mul_comm _ (speed p)] at hg
  exact hg

-- Qualitative relative chart bounds. For order 16, paid by
-- one scale shrink for derivatives of positive order.
theorem rel_crude (k : ℕ) :
    ∃ C, 0 ≤ C ∧ (k = 16 → C ≤ p.V) ∧
      ∀ t r x, invFun (f.Y₀ t) x ∈ c.work →
        JetBoundAt (k + 1) 1 1 (fderiv ℝ (rel f t r)) x C := by
  obtain ⟨B, hb, hsmall, hf, hi⟩ :
      ∃ B, 1 ≤ B ∧ (k = 16 → B ≤ p.a 880) ∧
        (∀ t, JetBoundOn (k + 2) 1 1 (f.Y₀ t) c.work B) ∧
        (∀ t, JetBoundOn (k + 2) 1 1 (invFun (f.Y₀ t)) (workspace c f t) B) := by
    by_cases hk : k = 16
    · exact ⟨_, by spend [], fun _ => le_rfl,
        fun t => ((Y_jet scene t).order (by omega)).weaken (by spend []),
        fun t => (Y_inv_jet scene t).order (by omega)⟩
    obtain ⟨C, hf⟩ := scene.moves.good.jet (k + 2) 1 1 (K := c.work) (isCompact_closedBall ..)
    obtain ⟨D, hi⟩ := scene.moves.good_inv.jet (k + 2) 1 1 (isCompact_closedBall 0 (s.L / 1000))
    exact ⟨max 1 (max C D), le_max_left .., fun e => (hk e).elim,
      fun t => (hf t).weaken (le_max_of_le_right (le_max_left ..)),
      fun t => ((hi t).subset (work_room scene t)).weaken (by simp)⟩
  refine ⟨(((k + 1 : ℕ) : ℝ) + 1) * (B ^ (k + 2) * B), by positivity, ?_, fun t r x hx => ?_⟩
  · rintro rfl
    push_cast
    spend [hb, hsmall rfl]
  simpa only [max_self, Real.rpow_one, div_one, max_eq_right hb] using!
    ((hf r _ hx).comp_unit (hi _ _ ((mem_workspace scene _).mpr hx))).fderiv one_pos

omit scene in
/-- Pay the positive derivatives with a single scale shrink. -/
theorem tiny_holder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set R3} (hs : Convex ℝ S) {g : R3 → E} {A B : ℝ}
    (hj : JetBoundOn (k + 1) 1 1 g S A) (hv : ∀ x ∈ S, ‖g x‖ ≤ B) :
    EOn p k g S ((k + 2 : ℝ) * (B + p.V⁻¹ * A)) := by
  refine JetBoundOn.holder (fun x hx => ⟨(hj x hx).smooth, ?_⟩) hs
    (by constructor <;> norm_num) (by spend [])
  rw [jetNorm_eq]
  refine add_le_add (hv x hx) ?_
  simpa only [mul_one] using
    (jetSeminorm_shrink (by spend []) (by spend [])).trans
      (mul_le_mul_of_nonneg_left (hj x hx).hle (by spend [] : 0 ≤ p.V⁻¹))

variable {A : ℝ}

open Metric

/-- Glue ball estimates for a field supported within the placed wall. -/
theorem glue {m : R3 → R3} (hs : ∀ x, m x ≠ 0 →
      ‖invFun (f.Y₀ t) x‖ ≤ Wall.rim 0 * c.radius)
    (ha : 0 ≤ A)
    (h : ∀ U, Convex ℝ U → MapsTo (invFun (f.Y₀ t)) U c.work →
      EOn p k m U A) : Sharp p k m (2 * A) := by
  refine HolderJetOn.glue (by norm_num) (by spend []) (fun x _ => ?_)
  rw [univ_inter]
  by_cases hz : ∀ y ∈ Metric.ball x p.V⁻¹, m y = 0
  · refine (HolderJetOn.zero.weaken ha).congr (fun y hy => ?_)
    filter_upwards [isOpen_ball.mem_nhds hy] with _ hx using hz _ hx
  obtain ⟨y, hy, hn⟩ := not_forall₂.mp hz
  apply h _ (convex_ball ..)
  intro z hz
  have hyn := (hs y hn).trans
    (mul_le_mul_of_nonneg_right (by norm_num [Wall.rim] : Wall.rim 0 ≤ 1.79) scene.rad.le)
  refine (mem_workspace scene t).mp (workspace_margin scene t hyn ?_)
  rw [scene.moves.apply_inv, mem_closedBall]
  spend [dist_triangle z x y, mem_ball.mp hz, show dist x y < _ from dist_comm y x ▸ mem_ball.mp hy]

-- Global Hölder estimate through the pullback formula: only need
-- price the chart on convex subsets of workspace, by support.
theorem put_glue {n : R3 → R3} {D : ℝ} (hs : support n ⊆ closedBall 0 (Wall.rim 0 * c.radius))
    (hn : Sharp p k (put f r n) A) (hd : 4 ≤ D) (hk : (k : ℝ) ≤ D)
    (hj : ∀ U, Convex ℝ U → MapsTo (invFun (f.Y₀ t)) U c.work →
      EOn p k (fderiv ℝ (rel f t r)) U D) :
    Sharp p k (put f t n) (4 * D ^ (3 * k + 2) * A) := by
  have hD : 0 ≤ D := by linarith
  have hA := hn.nonneg univ_nonempty
  rw [pow_succ, show 4 * (D ^ (3 * k + 1) * D) * A = 2 * (2 * (D * (D ^ (3 * k + 1) * A))) by ring]
  refine glue (t := t) scene ?_ (by positivity) (fun U hU h => ?_)
  · intro x hx
    exact mem_closedBall_zero_iff.mp (hs (fun he => hx (by simp [put, placed, he])))
  · have hdU := hj U hU h
    have ht := (hdU.map (transpCLM ℝ)).weaken (mul_le_of_le_one_left hD norm_transpCLM_le)
    rw [transition scene r]
    exact ht.clm_apply (hn.comp_convex (hdU.order (by omega)) (rel_smooth scene)
      hU Subset.rfl (mapsTo_univ ..) (by spend []) (by constructor <;> norm_num) hd hk)

def drift (p : CostBounds) (k : ℕ) := ((3 * k + 2 : ℕ) : ℝ) * speed p

omit scene in
theorem drift_nonneg : 0 ≤ drift p k := mul_nonneg (by positivity) (by spend [])

def Transfer (c : Camera p) (f : Staff) (k : ℕ) (C : ℝ) :=
  ∀ ⦃n A t r⦄, t ∈ f.period → r ∈ f.period → support n ⊆ closedBall 0 (Wall.rim 0 * c.radius) →
    Sharp p k (put f r n) A →
    Sharp p k (put f t n) (C * Real.exp (drift p k * |t - r|) * A)

/-- Transport between physical frames, at cost exponential in the gap
with a fixed multiple of the relative deformation rate. -/
theorem free (k : ℕ) :
    ∃ C, 1 ≤ C ∧ (k = 16 → C ≤ 2 ^ 1000) ∧ Transfer c f k C := by
  obtain ⟨B, hb, hsmall, hj⟩ := rel_crude scene k
  let R := (16 * k + 128 : ℝ) * (1 + p.V⁻¹ * B)
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hR : 1 ≤ R := by spend [hk, hb]
  refine ⟨4 * R ^ (3 * k + 2), by spend [one_le_pow₀ (n := 3 * k + 2) hR], ?_, ?_⟩
  · rintro rfl
    spend [hb, hsmall rfl]
  intro n A t r ht hr hs hn
  let E := Real.exp (speed p * |t - r|)
  have he : 1 ≤ E := Real.one_le_exp (by spend [])
  rw [drift, mul_assoc ((3 * k + 2 : ℕ) : ℝ), Real.exp_nat_mul, mul_assoc 4, ← mul_pow]
  refine put_glue scene hs hn (D := R * E) (by spend [hb, hk, he]) (by spend [hb, hk, he]) ?_
  intro U hU h
  refine (tiny_holder hU (fun _ hx => hj _ _ _ (h hx))
    (fun _ hx => rel_pointwise scene ht hr (h hx))).weaken ?_
  spend [he, hb, hk]

/-! ## Integration of rates in the placed norm -/

omit [p.Ready] in
theorem placed_integral {m : ℝ → R3 → R3} {a b} (hm : Good m) (hab : a ≤ b)
    {W : ℝ → ℝ} (hw : IntervalIntegrable W volume a b)
    (h : ∀ r ∈ Ioc a b, Sharp p k (put f t (m r)) (W r)) :
    Sharp p k (put f t fun x => ∫ r in a..b, m r x) (∫ r in a..b, W r) := by
  have he : put f t (fun x => ∫ r in a..b, m r x) = fun x => ∫ r in a..b, put f t (m r) x := by
    funext x
    simp only [put, comp_apply, placed]
    exact (ContinuousLinearMap.intervalIntegral_comp_comm _ (hm.intervalIntegrable _ a b)).symm
  have hg := Good.of_contDiff (scene.moves.good_inverse_jac.smooth t)
  have hok : Good (fun r => put f t (m r)) :=
    (hg.transp.clm hm).comp (.of_contDiff (scene.moves.good_inv.smooth t))
  rw [he]
  exact eOn_integral hok hab hw h

/-! ## Placed kick -/

def KickCost (c : Camera p) (f : Staff) (k : ℕ) (U : ℝ) :=
  ∀ ⦃m A t⦄, Strip c m → Sharp p k (Cargo.place f m t) A →
    Sharp p k (Cargo.place f (kick f m) t) (U * A)

variable {m : Wind}

theorem castle_sharp (k : ℕ) :
    ∃ B, 0 ≤ B ∧ (k = 16 → B ≤ 512 * speed p) ∧ ∀ t, Sharp p k (castle f t) B := by
  by_cases hk : k = 16
  · subst k
    refine ⟨_, ?_, fun _ => le_rfl, fun t => ?_⟩
    · spend []
    · exact (tiny_holder convex_univ
        ((scene.castle_jet t).order (by decide)) (fun x _ => scene.castle t x)).weaken
          (by spend [])
  · obtain ⟨B, h⟩ := (castle_good scene).strong (isCompact_closedBall ..) (castle_room scene) p k
    exact ⟨B, h.nonneg, fun e => (hk e).elim, h.sharp⟩

variable [KernelTheory]

theorem kick_bound [Z.RatesCZ p] (k : ℕ) :
    ∃ U, 0 ≤ U ∧ (k = 16 → U ≤ p.S ^ (1.104 : ℝ)) ∧ KickCost c f k U := by
  obtain ⟨B, hb, hsmall, hj⟩ := castle_sharp scene k
  let D := 128 * ((k : ℝ) + 1)
  refine ⟨2 * (D ^ k * p.L ^ 2 * B), by positivity, ?_, ?_⟩
  · rintro rfl
    spend [hb, hsmall rfl]
  intro m A t hm ha
  have hs : support (Cargo.place f m t) ⊆ closedBall 0 (Z.reach p) :=
    (hm.place_room scene t).trans (closedBall_subset_closedBall (by rw [scene.period]; spend []))
  have ht := Z.Test.ball ((hm.place_good scene).smooth _) hs
  have hp := Z.cz_P_all Z.ValidRadius.self ht hs (D := D) le_rfl ha
  rw [funext (place_kick scene m t), zeta, ← Z.P_eq ht]
  exact (hp.bilin_one (crossCLM ℝ) norm_crossCLM_le (hj t)).weaken (le_of_eq (by ring))

/-! ## Bielecki tariff -/

open Real (exp)

/-- Measure placed momentum relative to the exponential weight.
Off interval use placement at clipped time. -/
def weighted (p : CostBounds) (f : Staff) (k : ℕ) (Q : ℝ) (m : Wind) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ t,
    Sharp p k (put f (clip f.a f.b t) (m t)) (exp (Q * clip f.a f.b t) * A)

variable {C U Q : ℝ}

omit [p.Ready] in
/-- Match the weight to get exactly an exponential primitive in the
majorant: weighted kick rate $C U \exp(-(Q-\text{drift}) (t-r))$. -/
theorem halving (hf : Transfer c f k C) (hk : KickCost c f k U)
    (hq : Q = drift p k + 2 * C * U)
    (hm : Strip c m) (ha : weighted p f k Q m A) :
    weighted p f k Q (feedback f m) (A / 2) := by
  refine ⟨div_nonneg ha.1 (by norm_num), fun t => ?_⟩
  set b := clip f.a f.b t
  have hb : b ∈ f.period := clip_mem scene.woven.duration.le _
  let E (r : ℝ) := exp (drift p k * b + (2 * C * U) * r)
  let W r := E r * (2 * C * U) * (A / 2)
  have hi : IntervalIntegrable W volume f.a b := (by fun_prop : Continuous W).intervalIntegrable _ _
  have hs := hm.kick scene
  refine (placed_integral scene hs.good hb.1 hi ?_).weaken ?_
  · intro r hr
    have hr' : r ∈ f.period := ⟨hr.1.le, hr.2.trans hb.2⟩
    have hplaced := ha.2 r
    rw [clip_eq hr'] at hplaced
    refine (hf hb hr' (hs.compact.support r) (hk hm hplaced)).weaken ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
    have he : E r = exp (drift p k * (b - r)) * exp (Q * r) := by
      rw [← Real.exp_add, hq]
      exact congrArg exp (by ring)
    unfold W
    rw [he]
    exact le_of_eq (by ring)
  · have hd r : HasDerivAt (fun s => E s * (A / 2)) (W r) r := by
      have h : HasDerivAt (fun s => (2 * C * U) * s) (2 * C * U) r := by
        simpa using (hasDerivAt_id' r).const_mul (2 * C * U)
      exact (h.const_add _).exp.mul_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi]
    have : E b = exp (Q * b) := by rw [hq, add_mul]
    rw [this]
    have := ha.1
    exact sub_le_self _ (by unfold E; positivity)

/-- Weight compares both ways to the unplaced fee. -/
theorem weighted_works (hc : 0 ≤ C) (hdq : drift p k ≤ Q)
    (hf : Transfer c f k C) (hk : KickCost c f k U)
    (hq : Q = drift p k + 2 * C * U) :
    Works c f k (weighted p f k Q) (C * exp (Q * 2) ^ 2) := by
  have hq₀ : 0 ≤ Q := drift_nonneg.trans hdq
  have ha : f.a ∈ f.period := left_mem_Icc.mpr scene.woven.duration.le
  have ht t : clip f.a f.b t ∈ f.period := clip_mem ha.2 t
  have hd' t : exp (drift p k * |clip f.a f.b t - f.a|) ≤ exp (Q * 2) := by
    gcongr
    rw [abs_of_nonneg (sub_nonneg.mpr (ht t).1)]
    exact (sub_le_self _ scene.woven.start).trans ((ht t).2.trans scene.woven.stop)
  refine ⟨?_, ?_, fun hm => halving scene hf hk hq hm⟩
  · intro m A hm h
    have hn := h.nonneg
    refine ⟨by positivity, fun t => ?_⟩
    have hstart : Sharp p k (put f f.a (m t)) A := put_start scene _ ▸ h.sharp t
    refine (hf (ht t) ha (hm.compact.support t) hstart).weaken ?_
    have hw := Real.one_le_exp (mul_nonneg hq₀ (scene.woven.start.trans (ht t).1))
    spend [hn, hc, hd' t, hw, Real.one_le_exp (by positivity : 0 ≤ Q * 2)]
  · intro m A hm h
    refine ⟨hm.good, fun t => ?_⟩
    rw [← put_start scene (m t)]
    refine (hf ha (ht t) (hm.compact.support t) (h.2 t)).weaken ?_
    rw [abs_sub_comm]
    spend [h.1, hc, hd' t, Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((ht t).2.trans scene.woven.stop) hq₀)]

/-- A tariff contracting by a half at each order; quantitative cost at order 16. -/
theorem pricing [Z.RatesCZ p] (k : ℕ) :
    ∃ B, 0 ≤ B ∧ (k = 16 → B ≤ p.x 1.114) ∧ ∃ t, Works c f k t B := by
  obtain ⟨C, hc, hc₁, hf⟩ := free scene k
  obtain ⟨U, hu, hu₁, hk⟩ := kick_bound scene k
  let Q := drift p k + 2 * C * U
  have hw : drift p k ≤ Q := le_add_of_nonneg_right (by positivity)
  refine ⟨_, ?_, ?_, _, weighted_works scene (zero_le_one.trans hc) hw hf hk rfl⟩
  · positivity
  rintro rfl
  have hb : exp (Q * 2) ≤ p.x 1.113 := by
    rw [CostBounds.Ready.x_eq, Real.exp_le_exp]
    unfold Q drift
    push_cast
    spend [hc, hc₁ rfl, hu, hu₁ rfl]
  spend [hc, hc₁ rfl, hb]

end

variable [p.Ready] {m : Wind} {A : ℝ}

/-! ## Summing Hölder bounds -/

theorem sharp_tsum {a : ℕ → ℝ} {v : ℕ → R3 → R3}
    (ha : HasSum a A) (h : ∀ n, Sharp p k (v n) (a n)) :
    Sharp p k (fun x => ∑' n, v n x) A := by
  rw [← ha.tsum_eq]
  have hs x : Summable (v · x) :=
    ha.summable.of_norm_bounded fun n => (h n).norm_le (mem_univ _)
  refine ⟨JetBoundOn.tsum isOpen_univ (by spend []) ha.summable (fun n => (h n).jetOn),
    fun hr x _ y _ => ?_⟩
  rw [← tsum_mul_right]
  refine (JetBoundOn.tsum isOpen_univ hr (ha.summable.mul_right _)
    (fun n z _ => (h n).shift_sub hr (x := x) (y := y) (mem_univ _) (mem_univ _))
    0 (mem_univ _)).congr ?_
  exact .of_forall fun z => ((hs _).tsum_sub (hs _)).symm

theorem strip_tsum {v : ℕ → Wind} (hv : ∀ n, Strip c (v n))
    (h : ∀ k, ∃ a : ℕ → ℝ, Summable a ∧ ∀ n, Strong p k (v n) (a n)) :
    Strip c (fun t x => ∑' n, v n t x) := by
  choose a ha bound using h
  have hs k t := sharp_tsum (ha k).hasSum fun n => (bound k n).sharp t
  refine ⟨⟨fun t => contDiff_infty.2 fun k => (hs k t).jetOn.contDiff, ?_, ?_⟩, ?_⟩
  · intro k K _
    exact ⟨_, fun t x _ => ((hs k t).jetOn x (mem_univ _)).iter_le (by spend []) le_rfl⟩
  · intro x t
    exact tendsto_tsum_of_dominated_convergence (ha 0)
      (f := fun u n => v n u x) (fun n => (hv n).good.rc x t)
      (.of_forall fun _ n => (bound 0 n).norm_le _ _)
  · intro t x hx
    simp [show ∀ n, v n t x = 0 from fun n => (hv n).compact t x hx]

theorem strong (h : Strip c m) (k : ℕ) : ∃ A, Strong p k m A :=
  h.good.strong (isCompact_closedBall ..) h.compact.support p k

/-! ## Picard series -/

def iterate (f : Staff) (m : Wind) : ℕ → Wind
  | 0 => m
  | n + 1 => feedback f (iterate f m n)

def tail (f : Staff) (m : Wind) (N : ℕ) : Wind :=
  fun t x => ∑' n, iterate f m (n + N) t x

variable (scene : RN.Model s c f)
include scene

omit [p.Ready] in
theorem causal (t : ℝ) (ht : t ∈ s.I) {u v : Wind}
    (he : EqOn u v (Icc s.a t)) :
    EqOn (feedback f u) (feedback f v) (Icc s.a t) := by
  intro r hr
  funext x
  rw [feedback, feedback, prim, prim, scene.a, scene.b, clip_eq ⟨hr.1, hr.2.trans ht.2⟩]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le hr.1] at hz
  rw [kick, kick, Cargo.drive, Cargo.drive, he ⟨hz.1, hz.2.trans hr.2⟩]

variable [KernelTheory]

omit [p.Ready] in
theorem iterate_strip (h : Strip c m) (n) : Strip c (iterate f m n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.feedback scene

variable [Z.RatesCZ p]

/-- Summable costs of the Picard terms, with order 16 bound relative to the
input price (quantitative expenses from `pricing` twice). -/
theorem budget (h : Strip c m) (hm : Strong p k m A) :
    ∃ a : ℕ → ℝ, Summable a ∧
      (∀ n, Strong p k (iterate f m n) (a n)) ∧
      (k = 16 → ∑' n, a n ≤ p.x 1.115 * A) := by
  obtain ⟨B, hB, hcost, t, ht⟩ := pricing scene k
  have hs := (hasSum_geometric_two.mul_left (B * A)).mul_left B
  refine ⟨_, hs.summable, fun n => ht.strong (iterate_strip scene h n) ?_, fun hk => ?_⟩
  · induction n with
    | zero =>
      rw [pow_zero, mul_one]
      exact ht.weak h hm
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, mul_one_div]
      exact ht.feedback (iterate_strip scene h n) ih
  · rw [hs.tsum_eq]
    spend [hB, hcost hk, hm.nonneg]

theorem summable (h : Strip c m) (k : ℕ) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ n, Strong p k (iterate f m n) (a n) := by
  obtain ⟨_, hi⟩ := strong h k
  obtain ⟨_, h₁, h₂, -⟩ := budget scene h hi
  exact ⟨_, h₁, h₂⟩

theorem conv (h : Strip c m) (t x) : Summable (iterate f m · t x) := by
  obtain ⟨a, ha, hs⟩ := summable scene h 0
  exact ha.of_norm_bounded fun n => (hs n).norm_le t x

theorem fee (h : Strip c m) (hm : Strong p 16 m A) :
    Strong p 16 (feedback f m) (p.x 1.115 * A) := by
  obtain ⟨a, ha, hs, he⟩ := budget scene h hm
  exact (hs 1).weaken ((ha.le_tsum _ fun i _ => (hs i).nonneg).trans (he rfl))

theorem tail_strip (h : Strip c m) (N) : Strip c (tail f m N) := by
  refine strip_tsum (fun _ => iterate_strip scene h _) fun k => ?_
  obtain ⟨a, ha, hs⟩ := summable scene h k
  exact ⟨_, (summable_nat_add_iff N).mpr ha, fun n => hs (n + N)⟩

theorem tail_bound (h : Strip c m) {a : ℕ → ℝ} (ha : Summable a)
    (hs : ∀ n, Strong p k (iterate f m n) (a n)) (N) :
    Strong p k (tail f m N) (∑' n, a (n + N)) :=
  ⟨(tail_strip scene h N).good, fun t => sharp_tsum ((summable_nat_add_iff N).mpr ha).hasSum
    fun n => (hs (n + N)).sharp t⟩

theorem tail_sub (h : Strip c m) (N) :
    tail f m N - tail f m (N + 1) = iterate f m N := by
  funext t x
  rw [Pi.sub_apply, Pi.sub_apply, sub_eq_iff_eq_add]
  simpa only [tail, Nat.zero_add, ← Nat.add_assoc, Nat.add_right_comm _ 1 N] using
    ((summable_nat_add_iff N).mpr (conv scene h t x)).tsum_eq_zero_add

/-- The Picard series solves the equation exactly. -/
theorem equation (h : Strip c m) :
    residual f (tail f m 0) = m := by
  suffices feedback f (tail f m 0) = tail f m 1 by
    rw [residual, this]
    exact tail_sub scene h 0
  -- Compare feedback of the series with series shifted by one.
  -- Their difference is unchanged on dropping terms in parallel.
  let e (n : ℕ) := feedback f (tail f m n) - tail f m (n + 1)
  have he n : e 0 = e n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ih]
      dsimp only [e]
      rw [sub_eq_sub_iff_sub_eq_sub,
        ← feedback_sub scene (tail_strip scene h _) (tail_strip scene h _),
        tail_sub scene h, tail_sub scene h]
      rfl
  -- By the feedback bound on the tail sum it must vanish.
  obtain ⟨a, ha, hs⟩ := summable scene h 16
  funext t x
  apply sub_eq_zero.mp
  change e 0 t x = 0
  apply norm_le_zero_iff.mp
  have hlim := ((tendsto_sum_nat_add a).const_mul (p.x 1.115)).add
    ((tendsto_add_atTop_iff_nat 1).2 (tendsto_sum_nat_add a))
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun n => ?_
  rw [he n]
  exact ((fee scene (tail_strip scene h _) (tail_bound scene h ha hs _)).sub
    (tail_bound scene h ha hs _)).norm_le t x

variable {n : Wind}

theorem rigid (hm : Strip c m) (hn : Strip c n) {I : Set ℝ}
    (hI : ∀ {u v}, EqOn u v I → EqOn (feedback f u) (feedback f v) I)
    (he : EqOn (residual f m) (residual f n) I) : EqOn m n I := by
  have hs := hm.sub hn
  -- The homogeneous solution equals each of its iterates here.
  have hi j : EqOn (iterate f (m - n) j) (m - n) I := by
    induction j with
    | zero => exact fun _ _ => rfl
    | succ j ih =>
      refine (hI ih).trans ?_
      rw [feedback_sub scene hm hn]
      exact fun _ ht => (sub_eq_sub_iff_sub_eq_sub.mp (he ht)).symm
  intro t ht
  apply sub_eq_zero.mp
  funext x
  exact tendsto_nhds_unique tendsto_const_nhds ((conv scene hs t x).tendsto_atTop_zero.congr
    fun j => congrFun (hi j ht) x)

/-- Solve the impulse feedback equation. -/
public theorem solve (h : Strip c m) : ∃ n, Strip c n ∧ residual f n = m :=
  ⟨_, tail_strip scene h 0, equation scene h⟩

public theorem unique (hm : Strip c m) (hn : Strip c n)
    (he : residual f m = residual f n) : m = n :=
  (eqOn_univ _ _).mp (rigid scene hm hn
    (fun huv => (eqOn_univ _ _).mpr (congrArg _ ((eqOn_univ _ _).mp huv)))
    ((eqOn_univ _ _).mpr he))

/-- Uniqueness through any prefix. -/
public theorem localize (hm : Strip c m) (hn : Strip c n) {t} (ht : t ∈ s.I)
    (he : EqOn (residual f m) (residual f n) (Icc s.a t)) :
    EqOn m n (Icc s.a t) :=
  rigid scene hm hn (causal scene t ht) he

/-- Cost of correction in terms of the defect. -/
public theorem controls (hm : Strip c m) (hn : Strip c n)
    (h : Strong p 16 (residual f m - residual f n) A) :
    Strong p 16 (m - n) (p.x 1.115 * A) := by
  have hs := hm.sub hn
  have hr := hs.residual scene
  rw [← residual_sub scene hm hn] at h
  obtain ⟨a, ha, fee, bound⟩ := budget scene hr h
  rw [unique scene hs (tail_strip scene hr 0) (equation scene hr).symm]
  exact (tail_bound scene hr ha fee 0).weaken (bound rfl)

end PressureFeedback.ChamberPersistence.PM

end

end OAI.MathematicalPhysics.NavierStokes
