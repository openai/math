module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Restart.Testing
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.DescendJet


open OAI.Analysis.AsymptoticField Hyperfinite
open SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ExchangeMoments.Restart

open Chamber Set Filter
open scoped ContDiff FastVector FastCol

section

open Analysis.AsymptoticField

section
variable {L : ℝ} {H G : Movie}

private theorem Clear.add (h : Clear L H) (g : Clear L G) : Clear L (H + G) := by
  refine ⟨h.smooth.add g.smooth, ?_, ?_⟩
  · exact fun t i y => congrArg₂ (· + ·) (h.per t i y) (g.per t i y)
  · intro t
    funext x
    have d (A : Movie) (a : Clear L A) : DifferentiableAt ℝ (A t) x :=
      (a.cx.slice t trivial).smooth.differentiable (by simp) _
    rw [Pi.add_apply, coordDivergence_op.add_pi (d _ h)
      (d _ g), h.sol, g.sol, Pi.zero_apply, add_zero]

private theorem Clear.weight {w : ℝ → ℝ} (h : Clear L H) (sm : ContDiff ℝ ∞ w) :
    Clear L (fun t => w t • H t) := by
  refine ⟨(sm.comp contDiff_fst).smul h.smooth, ?_, ?_⟩
  · exact fun t i y => congrArg (w t • ·) (h.per t i y)
  · intro t; rw [coordDivergence_op.const_smul_pi, h.sol, smul_zero]

/-- Smooth blend in time, preserving Clear. At t in I we are in the
convex hull from times at distance < ε; we encode just the implied
distance bound. Induct by blending in a new mesh point with bump
weight, maintaining control in the half-radius balls. -/
private theorem mesh {ε : ℝ} (pos : 0 < ε) {I : Set ℝ} (bdd : TotallyBounded I)
    (hi : ∀ t ∈ I, Clear L (fun _ => H t)) :
    ∃ G, Clear L G ∧ ∀ t ∈ I, ∀ x, ∃ u ∈ I, dist t u < ε ∧
      dist (G t x) (H t x) ≤ dist (H u x) (H t x) := by
  suffices key : ∀ S : Set ℝ, S.Finite → S ⊆ I →
      ∃ G, Clear L G ∧ ∀ t, (∃ v ∈ S, dist t v < ε / 2) → ∀ x, ∃ u ∈ I, dist t u < ε ∧
        dist (G t x) (H t x) ≤ dist (H u x) (H t x) by
    obtain ⟨S, sub, fin, cov⟩ := Metric.finite_approx_of_totallyBounded bdd _ (half_pos pos)
    obtain ⟨G, g, s⟩ := key S fin sub
    refine ⟨G, g, fun t ht => s t ?_⟩
    obtain ⟨v, hv, d⟩ := mem_iUnion₂.mp (cov ht)
    exact ⟨v, hv, d⟩
  intro S fin
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    exact fun _ => ⟨0, ⟨contDiff_const, fun _ _ _ => rfl, fun _ => coordDivergence_op.zero⟩,
      fun _ h => False.elim h.choose_spec.1⟩
  | @insert c S _ _ ih =>
    intro sub
    obtain ⟨ci, sub⟩ := insert_subset_iff.mp sub
    obtain ⟨G, g, m⟩ := ih sub
    let w : ContDiffBump c := ⟨ε / 2, ε, half_pos pos, half_lt_self pos⟩
    have sm : ContDiff ℝ ∞ w := w.contDiff
    refine ⟨_, ((hi c ci).weight sm).add (g.weight
      (w := fun t => 1 - w t) (contDiff_const.sub sm)), ?_⟩
    rintro t ⟨v, rfl | vs, d⟩ x
    · refine ⟨v, ci, d.trans (half_lt_self pos), ?_⟩
      simp [w.one_of_mem_closedBall d.le]
    obtain ⟨u, ui, du, le⟩ := m t ⟨v, vs, d⟩ x
    rcases le_or_gt ε (dist t c) with out | near
    · exact ⟨u, ui, du, by simpa [w.zero_of_le_dist out]⟩
    have conv {r} (hc : dist (H c x) (H t x) ≤ r) (hu : dist (H u x) (H t x) ≤ r) :
        dist (w t • H c x + (1 - w t) • G t x) (H t x) ≤ r :=
      convex_closedBall _ _ hc (le.trans hu) w.nonneg (sub_nonneg.mpr w.le_one)
        (add_sub_cancel ..)
    rcases le_total (dist (H c x) (H t x)) (dist (H u x) (H t x)) with l | l
    · exact ⟨u, ui, du, conv l le_rfl⟩
    · exact ⟨c, ci, near, conv le_rfl l⟩

/-- Blur commutes with constant-coefficient first-order operators. -/
private theorem blur_D {E F : Type} {ι : Type} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (v : ι → E) (A : ι → F →L[ℝ] ℝ) {f : E → F} (h : ContDiff ℝ ∞ f) (u x : E) :
    ∑ i, A i (fderiv ℝ (Blur.avg u f) x (v i)) =
      Blur.avg u (fun y => ∑ i, A i (fderiv ℝ f y (v i))) x := by
  have cont (i) : Continuous (fun s : ℝ => fderiv ℝ f (x + s • u) (v i)) :=
    ((h.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  simp_rw [Blur.avg_grad u h, Blur.avg]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ =>
      ((A i).intervalIntegral_comp_comm ((cont i).intervalIntegrable ..)).symm
  · exact fun i _ => ((A i).continuous.comp (cont i)).intervalIntegrable ..

private theorem divg_contract {f : Points → R3} (h : ContDiff ℝ ∞ f) (z : Points) :
    coordDivergence (Function.curry f z.1) z.2 =
      ∑ i, divgCoeff i (fderiv ℝ f z (0, unitVec i)) := by
  have d := (h.differentiable (by simp) z).hasFDerivAt
  have e : fderiv ℝ (Function.curry f z.1) z.2 =
      (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ R3) :=
    (d.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv
  simp only [coordDivergence, partialDeriv, e]
  rfl

private theorem Clear.blur (h : Clear L H) (u : Points) :
    Clear L (Function.curry (Blur.avg u (Function.uncurry H))) := by
  refine ⟨Blur.avg_smooth u h.smooth, ?_, ?_⟩
  · intro t i x
    apply intervalIntegral.integral_congr
    intro s _
    change H (t + (s • u).1) (x + L • unitVec i + (s • u).2) = _
    rw [add_right_comm, h.per]
    rfl
  · intro t
    funext x
    refine (divg_contract (Blur.avg_smooth u h.smooth) (t, x)).trans
      ((blur_D (fun i => (0, unitVec i)) _ h.smooth _ _).trans ?_)
    simp only [Blur.avg, ← divg_contract h.smooth, Function.curry_uncurry,
      h.sol, Pi.zero_apply, intervalIntegral.integral_zero]

end

variable [Scale]

namespace Goal

variable (z : Goal)

def aisle : Set Q := z.times ×ˢ univ

/-- Change of coordinates on ambient. -/
def glassQ (q : Q) : Col3 := visor.symm (z.glass (q.1, visor q.2))

/-- A smooth representative on the interior satisfying `Clear`. -/
structure ClearLift (g : RepresentativeSequence Movie) : Prop where
  rep : SMRepOn (fun i => Function.uncurry (g i)) z.glassQ z.aisle
  clear : Ev i, Clear (z.w.L i) (g i)

theorem aisle_open : OpenRep z.aisle :=
  (OpenRep.Ioo ..).prod .univ

theorem glassQ_reg : RegularOn z.glassQ z.aisle := by
  have id : RegularOn (fun x => x) z.aisle := .id
  exact (z.warp.reg.comp
    (id.fst.prod (id.snd.clm visor.toContinuousLinearEquiv.toContinuousLinearMap))
    (fun _ h => ⟨h.1, trivial⟩)).clm visor.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem glass_represents {s} (hs : s ∈ z.times) {t}
    (ht : Represents t s) {X : Col3} {x} (hx : Represents x X) :
    Represents (fun i => z.w.H i (t i) (x i)) (z.glassQ (s, X)) := by
  have live := z.at_of_represents ht hs
  have at_h : Hyper.mk t ∈ Ico z.a z.b := raw_Ico.mpr live
  have eq := z.warp.pay at_h (visor X)
  rw [(Hyper.projectsTo_mk.mpr ht).col] at eq
  unfold glassQ
  rw [show z.glass (s, visor X) = _ from eq]
  exact (z.sky at_h hx.vc).rep

/-- The clear lift. -/
theorem clear_lift : ∃ g, z.ClearLift g := by
  refine (RegOn.exists_sMRepOn_guard z.glassQ_reg z.aisle_open
    (fun f => Ev i, Clear (z.w.L i) (Function.curry (f i)))
    (.ev (fun i g => Clear (z.w.L i) (Function.curry g)))
    (fun _ _ clear _ _ => clear.mono fun _ h => h.blur _) ?_).elim
      (fun f h => ⟨fun i => Function.curry (f i), h.1, h.2.2⟩)
  -- Input to guarded lifting: smooth representative (of *values*) with Clear.
  obtain ⟨ε, ep, er⟩ := exists_pos_rapid
  have roll := z.log.rolls.mono fun i r =>
    mesh (ep i) (L := z.w.L i) (H := z.w.H i)
      (I := Ico (z.w.a i) (z.w.b i))
      (isCompact_Icc.totallyBounded.subset Ico_subset_Icc_self)
      (fun t ht =>
        let h := r.ambient.slice t ht
        ⟨h.smooth.comp contDiff_snd, fun _ => h.per, fun _ => r.hdiv t ht⟩)
  obtain ⟨g, h⟩ := Eventually.choice roll
  refine ⟨(fun i => Function.uncurry (g i)), ?_, h.mono (fun _ c => c.1.smooth),
    h.mono (fun _ c => c.1)⟩
  intro x q hq hx
  apply (z.glass_represents hq.1 hx.fst hx.snd).congr_rapid
  -- Mesh error bounded by slice discrepancy with nearby time t.
  obtain ⟨t, pay⟩ := Eventually.choice
    ((h.and (z.at_of_represents hx.fst hq.1)).mono fun i r => r.1.2 _ r.2 (x i).2)
  have ht : Represents t q.1 := by
    apply hx.fst.congr_rapid
    refine er.mono (pay.mono fun i r => ?_)
    rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact r.2.1.le.trans (le_abs_self _)
  apply (((z.glass_represents hq.1 ht hx.snd).eq_iff
    (z.glass_represents hq.1 hx.fst hx.snd)).mp rfl).mono
  refine pay.mono fun _ r => ?_
  rw [Pi.sub_apply, Pi.sub_apply, ← dist_eq_norm, ← dist_eq_norm]
  exact r.2.2

end Goal

end

/-!

## Raw ambient jets

On the chart at an interior time, smooth representation
forces raw jet bounds on the ambient lift. This applies in particular
on every required restart aperture.
-/

section

open Analysis.AsymptoticField Topology

variable [Scale]

namespace Goal

variable (z : Goal)

/-- Local chart CJet test at zero. -/
private theorem cjet_glass {s} (hs : s ∈ z.times)
    {A D : 𝓡} (ha : ‖A‖ ≤ tiny z.a z.b z.R s) (hd : ‖D‖ ≤ z.P⁻¹) (X : Col3) :
    JetBound probes (fun q => z.glassQ (s + A * q.1, X + D • q.2)) 0 z.P := by
  let φ := fun q : Q => (s + A * q.1, visor (X + D • q.2))
  have id : PositiveOrderJetBound probes (fun q => q) 0 probes := .id (by simp [probes]) Subset.rfl
  have m : PositiveOrderJetBound probes φ 0 (taps2 z.a z.b z.R z.P⁻¹ s) := by
    conv at id => rhs; rw [probes_prod]
    refine ((id.fst.const_smul A ?_).const_add _).prod
      (((id.snd.const_smul D (R := {v | ‖v‖ ≤ z.P⁻¹}) ?_).const_add _).clm
        visor.toContinuousLinearEquiv.toContinuousLinearMap ?_)
    · intro v hv
      change ‖A * v‖ ≤ _
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans ha
    · intro v hv
      rw [mem_ofPred, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans hd
    · exact fun v hv => (visor.norm_map v).trans_le hv
  have j : JetBound (taps2 z.a z.b z.R z.P⁻¹ s) z.glass (φ 0) z.P := by
    simpa [φ] using z.warp.jet hs (visor X)
  let K := visor.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ((j.comp (f := φ) m).clm K).mono (mul_le_of_le_one_left z.ppos.le ?_)
  refine K.opNorm_le_bound zero_le_one fun y => ?_
  rw [one_mul]
  exact (visor.symm.norm_map y).le

/-- Same test now lifted to a raw jet by smooth representation. -/
private theorem jet_represents {g} (h : z.ClearLift g)
    {s} (hs : s ∈ z.times) {t} (ht : Represents t s)
    {c} {A : 𝓡} (hc : Represents c A) (ha : ‖A‖ ≤ tiny z.a z.b z.R s)
    {X : Col3} {x} (hx : Represents x X) (k : ℕ) (σ : ℝ) :
    Ev i, JetBoundAt k σ 1 (fun q : Points =>
      g i (t i + c i * q.1) (x i + (z.budget i)⁻¹ • q.2)) 0 (z.budget i) := by
  let D := (Ample z.P)⁻¹
  have hd : ‖D‖ ≤ z.P⁻¹ := by
    rw [norm_inv, ample_norm z.n.pay]
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le z.ppos (lt_self_pow₀ z.n.pay (by decide)).le
  let φ := fun q : Q => (s + A * q.1, X + D • q.2)
  have id : SMRepOn (fun _ q => q) (fun q => q) (φ ⁻¹' z.aisle) := .id
  have r := h.rep.comp (u := φ)
    (((SMRepOn.const ht).add ((SMRepOn.const hc).mul id.fst)).prodMk
      ((SMRepOn.const hx).add ((SMRepOn.const ((ample_represents z.P).inv
        (cpowN_pos _).ne')).smul id.snd)))
    (mapsTo_preimage ..)
  have op : IsOpen (φ ⁻¹' z.aisle) := z.aisle_open.isOpen.preimage (by unfold φ; fun_prop)
  have here : φ 0 ∈ z.aisle := by simpa [φ, aisle]
  have fee := (SMRepOn.cjet_iff_jetAt r (a := Real.log z.P) (r := 0) op here Represents.zero σ).mp
    (by rw [Real.exp_zero, Real.exp_log z.ppos]; exact z.cjet_glass hs ha hd X) k _
      (Real.log_lt_log z.ppos (lt_self_pow₀ z.n.pay (m := 2) (by decide)))
  rw [scalePower_zero] at fee
  exact fee

private theorem framed (x : RepresentativeSequence R3) :
    ∃ k : RepresentativeSequence (Fin 3 → ℤ), ∃ X : Col3,
      Represents (fun i => x i + perShift (z.w.L i) (k i)) X := by
  obtain ⟨k, hk⟩ := Eventually.choice
    (z.pos.mono fun i hp => exists_shift_mem_perBox hp (x i))
  refine ⟨k, _, DCol.represents_lift (z.log.per.mono ?_)⟩
  filter_upwards [z.pos, hk] with i p h
  exact (norm_le_of_mem_perBox_three p.le h).trans
    ((mul_le_of_le_one_left p.le (by norm_num)).trans (le_abs_self _))

namespace ClearLift

variable {z} {g : RepresentativeSequence Movie} (h : z.ClearLift g)
  {s : 𝓡} (hs : s ∈ z.times) {t} (ht : Represents t s)
include h hs ht

private theorem agrees (x : RepresentativeSequence R3) :
    Rapid (fun i => z.w.H i (t i) (x i) - g i (t i) (x i)) := by
  obtain ⟨n, X, hx⟩ := z.framed x
  have true_rep := h.rep.repOn ⟨hs, trivial⟩ (ht.prod hx)
  refine (((z.glass_represents hs ht hx).eq_iff true_rep).mp rfl).congr ?_
  filter_upwards [h.clear, z.log.rolls, z.at_of_represents ht hs] with i c r a
  rw [Pi.sub_apply, Function.uncurry_apply_pair,
    (r.ambient.slice _ a).per.perShift, (c.per _).perShift]

/-- Test uniformly in all raw space by periodicity. -/
theorem jet {c} {A : 𝓡} (hc : Represents c A) (ha : ‖A‖ ≤ tiny z.a z.b z.R s)
    (k : ℕ) (σ : ℝ) :
    Ev i, ∀ x, JetBoundAt k σ 1 (fun q : Points =>
      g i (t i + c i * q.1) (x + (z.budget i)⁻¹ • q.2)) 0 (z.budget i) := by
  refine holds_all_dep.mpr fun x => ?_
  obtain ⟨n, X, hx⟩ := z.framed x
  filter_upwards [h.clear, z.jet_represents h hs ht hc ha hx k σ] with i c j
  refine j.congr (.of_forall fun q => ?_)
  dsimp only
  rw [add_right_comm (x i) (perShift ..), (c.per _).perShift]

private theorem space :
    Ev i, JetBoundOn 20 1 (z.budget i)⁻¹ (g i (t i)) univ (z.budget i) := by
  have st := h.jet hs ht (Represents.zero (X := 𝓡))
    (norm_zero.trans_le (tiny_nonneg z.n.rate.le)) 20 1
  filter_upwards [st, z.budget_top.eventually (eventually_gt_atTop 0)] with i j p
  exact ambient_space p j

theorem compares : Shadow 15 (slice z.w.H t) (slice g t) := by
  refine shadow (z.softH (z.at_of_represents ht hs)) ?_ (h.agrees hs ht)
  have b := z.budget_fee.poly
  refine ⟨_, ((ample_represents z.P).pow 20).poly.mul b, ?_⟩
  filter_upwards [h.space hs ht, z.budget_top.eventually (eventually_ge_atTop 1)] with i j p
  have J := j.scale p
  rw [mul_inv_cancel₀ (zero_lt_one.trans_le p).ne'] at J
  exact J

theorem grad (x : RepresentativeSequence R3) :
    Fee (fun i => ‖fderiv ℝ (g i (t i)) (x i)‖) (z.P ^ 4) := by
  have b := z.budget_fee.mul z.budget_fee
  rw [← pow_add] at b
  refine b.of_norm_le ?_
  filter_upwards [h.space hs ht, z.budget_top.eventually (eventually_gt_atTop 0)] with i j p
  exact ((j.everywhere _).fderiv_le (inv_pos.mpr p) (by decide)).trans_eq (div_inv_eq_mul ..)

end ClearLift

/-- Constructing an active restart. The only global choice across
all centers is the lift. -/
theorem focus {s} (hs : s ∈ z.times) : ∃ p, Focus z p s := by
  obtain ⟨g, liftG⟩ := z.clear_lift
  obtain ⟨x, hx⟩ := exists_represents s
  obtain ⟨δ, hd⟩ := exists_represents (z.d s)
  let p (i) : Pick := ⟨δ i, x i, z.w.ν i (x i), z.w.σ i (x i), g i⟩
  -- Throughout the slab the time stays interior, with unchanged β size.
  have later {u} (hu : Runtime u) :
      ∃ S ∈ z.times, tiny z.a z.b z.R S = ‖z.β s‖ ∧ Represents (Run.time p u) S := by
    have fee : Fee u 1 := (Fee.fixed 2).of_abs_le (hu.mono fun i g =>
      (abs_le.mpr g).trans (le_abs_self _))
    obtain ⟨U, r, v⟩ := fee
    obtain ⟨hs', e⟩ := z.shift hs v
    exact ⟨_, hs', e, hx.add (hd.mul r)⟩
  have timing : Ev i, ∀ u ∈ slab, (p i).time u ∈ Ico (z.w.a i) (z.w.b i) := by
    refine holds_all_dep.mpr fun u => holds_imp.mpr fun hu => ?_
    obtain ⟨S, v, -, r⟩ := later hu
    exact z.at_of_represents r v
  have live := z.at_of_represents hx hs
  have dpos := Represents.zero.lt hd (z.d_pos hs)
  have ranges := (z.log.rolls.and live).mono fun i h => h.1.bounds _ h.2
  refine ⟨p, ⟨?_, z.d_pos hs, z.short hs, hd, z.fees.nu _ live, z.fees.speed _ live,
    ranges.mono (fun _ r => ⟨r.1.2, r.2⟩), ?_, ?_⟩, hx, liftG.clear, ?_⟩
  · filter_upwards [timing, ranges, dpos, liftG.clear] with i t b d c
    exact ⟨d, b.1.1, fun _ => t _, c.cx⟩
  · intro u hu
    obtain ⟨S, v, -, r⟩ := later hu
    exact liftG.compares v r
  · intro u hu
    obtain ⟨S, v, -, r⟩ := later hu
    exact liftG.grad v r
  -- Ambient jet as required: crucially the input supports testing
  -- at width d·8α since ‖8‖=1; no shrinking β needed.
  intro k
  refine holds_all_dep.mpr fun u => holds_imp.mpr fun hu => ?_
  obtain ⟨S, v, e, r⟩ := later hu
  have le : ‖z.d s * (fixed (8 : ℝ) * z.α)‖ ≤ tiny z.a z.b z.R S := by
    rw [mul_left_comm, z.tick, norm_mul, e]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_fixed_le _)
  have j := liftG.jet v r (hd.mul ((represents_fixed _).mul z.α_represents)) le k 2
  filter_upwards [j, width_le_one hs hd, dpos] with i h d dp y
  refine (((h y).const_smul (δ i)).weaken ?_).congr (.of_forall fun q => ?_)
  · rw [Real.norm_of_nonneg dp.le]
    exact mul_le_of_le_one_left (scalePower_pos _ i).le d
  · simp only [Run.time, Pick.time, Pick.ambient, Pi.smul_apply, p]
    rw [mul_add, ← add_assoc, ← mul_assoc]

open LocalizedVorticity.Shield

theorem echo [Chamber.VarPairTheory] [Chamber.ViscousTheory] [KernelTheory] :
    Receipt z.a z.b (z.w.echo z.r) z.P z.R :=
  z.win fun _ hs => (z.focus hs).choose_spec.chart hs

end Goal

end

end StableCascade.ExchangeMoments.Restart

end

end OAI.MathematicalPhysics.NavierStokes
