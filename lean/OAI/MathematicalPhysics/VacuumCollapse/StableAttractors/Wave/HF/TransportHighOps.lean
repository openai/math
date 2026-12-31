module

import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsMult -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportCos -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDefect -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportFlow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHFDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportGainDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Operations and bounds for the high-frequency relation

The endpoint relation `HF L j s t x y` expresses transport of defect
functionals between two times for weakly null states. The variant
`Masked` allows an extra multiplier on amplitudes, so we can compose
propagation steps and spatial cutoffs in any order.

* `Masked.compose`, `Masked.congr` (`trans`, `upgrade` for HF).
* `translate` under time translation and background change.
* `Masked.cut` for a fixed spatial cutoff at a slice.
* `Masked.bound` gives a growth bound for the norm in terms of the
  supremum over rays of the masked, weighted transport norm (with
  two endpoint penalties).

Applications on
domains.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false
open scoped Accelerate FastAdditive FastMat

@[expose] public section
noncomputable section

open VacuumCollapse.Extensions CAt.Extensions

open Set Torus Ray
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι]
variable {L L' : LinearEq ι} {j s t r : ℝ}
variable {x x' y y' z : ℋ (State ι)}
variable {m m' : Phase 3 → ℝ}

/-! ### Local penalties and endpoint control -/

theorem penalty_nonneg (q : WP) (ξ : X 3) : 0 ≤ penalty ι q ξ := /-impl-/ by
  unfold penalty
  positivity

-- begin internal

private theorem penalty_cont {q : WP} (hg : q.Good) {ξ : X 3} (hξ : ξ ≠ 0) :
    ContinuousAt (fun y : WP × X 3 => penalty ι y.1 y.2) (q, ξ) := by
  have l := (continuous_len.comp continuous_snd).continuousAt (x := (q, ξ))
  have r (e) := (cAt_root (hg.2 _ hξ) e).continuousAt
  have h (e) := ((r e).div l (len_ne_zero.mpr hξ)).abs
  have d := (l.div ((r true).sub (r false)) (sub_ne_zero.mpr (hg.root_lt hξ).ne')).abs
  exact ((((continuousAt_const.add (h true)).add (h false)).add d).pow 10 : _)

private theorem penalty_smul (q : WP) (ξ : X 3) {c : ℝ} (hc : 0 < c) :
    penalty ι q (c • ξ) = penalty ι q ξ := by
  simp only [penalty, root_smul _ _ _ hc.le, len_smul, abs_of_pos hc, ← mul_sub,
    mul_div_mul_left _ _ hc.ne']

-- end internal

theorem penalty_bound (K : Set WP) (hK : IsCompact K) (hg : ∀ q ∈ K, WP.Good q) :
    ∃ C > 0, ∀ q ∈ K, ∀ ξ : X 3, ξ ≠ 0 → penalty ι q ξ ≤ C := /-impl-/ by
  have hf : ContinuousOn (fun y : WP × X 3 => penalty ι y.1 y.2) (K ×ˢ Metric.sphere 0 1) :=
    fun _ hz =>
      (penalty_cont (hg _ hz.1) (Metric.ne_of_mem_sphere hz.2 one_ne_zero)).continuousWithinAt
  obtain ⟨b, hb⟩ := (hK.prod (isCompact_sphere ..)).bddAbove_image hf
  refine ⟨max 1 b, by positivity, fun q hq ξ hξ => le_max_of_le_right ?_⟩
  rw [← penalty_smul q ξ (inv_pos.mpr (norm_pos_iff.mpr hξ))]
  exact hb ⟨(q, _), ⟨hq, by simp [norm_smul, hξ]⟩, rfl⟩

namespace Ready

variable {S : Set ℝ}

theorem backdrop (h : Ready L S) : L.Backdrop 25 S := /-impl-/ by
  obtain ⟨_, _, sub, g⟩ := h
  exact ⟨fun p hp => g.reg p (sub hp),
    fun r hr => g.per r (sub hr),
    fun p hp => g.good p (sub hp)⟩

-- begin internal

private theorem good (h : Ready L S) (ht : t ∈ S) (p : X 3) :
    (L.prin (X.cons t p)).Good :=
  h.backdrop.good _ ht

private theorem per (h : Ready L S) (ht : t ∈ S) :
    Per (fun p => L.prin (X.cons t p)) :=
  (h.backdrop.per _ ht).comp Prod.fst

private theorem reg (h : Ready L S) (ht : t ∈ S) (p : X 3) :
    CAt 25 (fun z : ℝ × X 3 => L.prin (X.cons z.1 z.2)) (t, p) :=
  (X.contDiff_cons.contDiffAt (x := (t, p))).thenPost
    (h.backdrop.reg (X.cons t p) ht).fst

private theorem track (h : Ready L (uIcc s t)) {p : Phase 3} (hp : p.2 ≠ 0) (e : Bool) :
    Track L e s t p :=
  h.backdrop.track (by decide) Subset.rfl hp e

-- end internal

/-- Uniform endpoint penalties on compact time sets. -/
theorem endpoint (h : Ready L S) {T : Set ℝ}
    (ht : IsCompact T) (hsub : T ⊆ S) :
    ∃ C > 0, ∀ t ∈ T, Endpoint L t C := /-impl-/ by
  let B := Metric.closedBall (0 : X 3) Real.pi
  let Q := fun z : ℝ × X 3 => L.prin (X.cons z.1 z.2)
  have hq : ContinuousOn Q (T ×ˢ B) :=
    fun z hz => (h.reg (hsub hz.1) z.2).continuousAt.continuousWithinAt
  have hg : ∀ q ∈ Q '' (T ×ˢ B), WP.Good q := by
    rintro _ ⟨z, hz, rfl⟩
    exact h.good (hsub hz.1) z.2
  obtain ⟨C, pos, hC⟩ := penalty_bound (ι := ι) _
    ((ht.prod (isCompact_closedBall ..)).image_of_continuousOn hq) hg
  refine ⟨C, pos, fun r hr p => hC _ ?_⟩
  obtain ⟨k, hk, -⟩ := existsUnique_cube p
  exact ⟨(r, p+step k), ⟨hr, cube_subset_ball _ hk⟩, h.per (hsub hr) p k⟩

end Ready

theorem Ready.of_backdrop {S I : Set ℝ} {k : ℕ∞}
    (h : L.Backdrop k I) (hi : IsOpen I) (hk : 25 ≤ k) (hs : S ⊆ I) : Ready L S := /-impl-/
  ⟨I, hi, hs, h.reg.lower hk, h.per, h.good⟩

theorem Ready.mono {S T : Set ℝ} (h : Ready L S) (hs : T ⊆ S) : Ready L T := /-impl-/ by
  obtain ⟨I, hi, sub, g⟩ := h
  exact ⟨I, hi, hs.trans sub, g⟩

-- begin internal

/-! ### State normalization: an isometry

Componentwise `up r` just realizes an HScale shift (definitionally
the same weight in the Fourier-coordinate formulas).
-/

section
open HScale

private theorem has_normalized {u : State ι} :
    (H 3 (ι ⊕ ι)).Has s (normalized j u) ↔ (Y ι).Has (s+j) u := by
  have he (v : V 3 ι) (i : ι) (r) :
      (tor 3).Has s (up r v i) ↔ (tor 3).Has (s+r) (v i) := by
    rw [← shift_has, has_iff, has_iff]; rfl
  simp only [H, pi_has_finite, normalized, Sum.forall, Sum.elim_inl, Sum.elim_inr, he,
    Y.has_iff, add_sub_assoc]

private theorem norm_normalized {u : State ι} (hu : (Y ι).Has (s+j) u) :
    (H 3 (ι ⊕ ι)).norm s (normalized j u) = (Y ι).norm (s+j) u := by
  rw [← sq_eq_sq₀ ((H ..).norm_nonneg ..) ((Y ..).norm_nonneg ..),
    (has_normalized.mpr hu).pi_norm_sq, Y.norm_sq hu, tsum_fintype, Fintype.sum_sum_type]
  have ne (v : V 3 ι) (i : ι) (r) :
      (tor 3).norm s (up r v i) = (tor 3).norm (s+r) (v i) :=
    shift_norm (S := tor 3)
  simp only [normalized, Sum.elim_inl, Sum.elim_inr, ne, add_sub_assoc]

private theorem bd_normalized {u : State ι} {C : ℝ} :
    (H 3 (ι ⊕ ι)).Bd s (normalized j u) C ↔ (Y ι).Bd (s+j) u C := by
  rw [bd_iff, bd_iff, has_normalized]
  exact and_congr_right fun h => by rw [norm_normalized h]

private theorem small_normalized :
    Small (H 3 (ι ⊕ ι)) s (normalized j x) ↔ Small (Y ι) (s+j) x := by
  simp only [Small.iff_bd, bd_normalized]

private theorem weak_normalized :
    Weak (H 3 (ι ⊕ ι)) 0 (normalized j x) ↔ Weak (Y ι) j x := by
  constructor
  · intro h
    have g := small_normalized.mp (h.small (show -1 < 0 by norm_num))
    exact Weak.of_small (by simpa only [bd_normalized, zero_add] using h.bd) g
  · intro h
    have g := small_normalized.mpr (h.small (show -1 + j < j by simp))
    exact Weak.of_small (by simpa only [bd_normalized, zero_add] using h.bd) g

end

-- end internal

theorem Weak.normalized (h : Weak (Y ι) j x) :
    Weak (H 3 (ι ⊕ ι)) 0 (normalized j x) := /-impl-/
  weak_normalized.mpr h

-- begin internal

/-! ### Observable regularity -/

private def graphSlope (L : LinearEq ι) (t : ℝ) (e : Bool) (z : Phase 3) : ℂ :=
  slope (L.prin (event t z)) e z.2

private theorem Ready.graphSlope {S : Set ℝ} (h : Ready L S) (ht : t ∈ S) (e : Bool) :
    Obs (graphSlope L t e) := by
  refine ⟨⟨?_, ?_⟩, fun p hp => ?_⟩
  · exact fun ξ _ => (h.per ht).comp (fun q => slope q e ξ)
  · intro c hc p _
    simp only [HF.graphSlope, dil, event, slope, root_smul _ _ _ hc.le, len_smul, abs_of_pos hc,
      mul_div_mul_left _ _ hc.ne', Real.rpow_zero, one_smul]
  · have h0 : CAt 24 (fun z => z) p := contDiffAt_id
    have hq := ((CAt.const t).prodMk h0.fst).thenPost ((h.reg ht p.1).lower (by decide))
    have hr := (hq.prodMk h0.snd).thenPost
      ((cAt_root ((h.good ht p.1).2 _ hp) e).lower le_top)
    have hl := h0.snd.thenPost (contDiffAt_len hp)
    have hd := (hr.div hl (len_ne_zero.mpr hp)).thenPost Complex.ofRealCLM.contDiff.contDiffAt
    exact ((CAt.const (-Complex.I)).mul hd : _)

private theorem slope_norm (q : WP) (e : Bool) (ξ : X 3) :
    ‖slope q e ξ‖ = |root q e ξ / len ξ| := by
  rw [slope, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private theorem slope_gap (q : WP) (e : Bool) (ξ : X 3) :
    ‖slope q e ξ - slope q (!e) ξ‖ = |(root q true ξ - root q false ξ) / len ξ| := by
  have hs : ‖slope q true ξ - slope q false ξ‖ = |(root q true ξ - root q false ξ) / len ξ| := by
    rw [slope, slope, ← mul_sub, ← Complex.ofReal_sub, ← sub_div, norm_mul, norm_neg,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  cases e
  · rw [norm_sub_rev]; exact hs
  · exact hs

private theorem gap_ne {q : WP} (hg : q.Good) (e : Bool) {ξ : X 3} (hξ : ξ ≠ 0) :
    slope q e ξ - slope q (!e) ξ ≠ 0 := by
  rw [← norm_ne_zero_iff, slope_gap, Ne, abs_eq_zero]
  exact div_ne_zero (sub_ne_zero.mpr (hg.root_lt hξ).ne') (len_ne_zero.mpr hξ)

-- end internal

variable [DecidableEq ι]

/-- Sign projection as a C²⁴ observable of degree zero. -/
theorem Ready.projection {S : Set ℝ} (h : Ready L S) (ht : t ∈ S) (e : Bool) :
    Obs (projection L e t) := /-impl-/ by
  let f (r : ℂ × ℂ) : Matrix ι (ι ⊕ ι) ℂ := Matrix.of fun i =>
    Sum.elim (fun k => if i = k then -r.2 else 0) (fun k => if i = k then 1 else 0)
  refine ((h.graphSlope ht e).pair (h.graphSlope ht (!e))).post
    (f := fun r => (r.1 - r.2)⁻¹ • f r) (fun p hp => ?_)
  refine ((contDiffAt_fst.sub contDiffAt_snd).fun_inv
    (gap_ne (h.good ht p.1) e hp)).smul (contDiffAt_matrix.mpr ?_)
  rintro i (k|k)
  · simp only [f, Matrix.of_apply, Sum.elim_inl]
    split
    · exact contDiffAt_snd.neg
    · exact contDiffAt_const
  · exact contDiffAt_const

-- begin internal

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem Ready.flow_reg (h : Ready L (uIcc s t)) (e : Bool) :
    (flow L e).Reg 24 (uIcc s t) := by
  obtain ⟨_, ho, sub, g⟩ := h
  exact (HF.flow_reg ho g e).mono sub

private theorem Ready.comp_ray (h : Ready L (uIcc s t)) {a : Phase 3 → E} (ha : Obs a)
    (e : Bool) : Obs (a ∘ traj L.prin e s t) :=
  (h.flow_reg e).comp_ray (by decide) Subset.rfl ha

private theorem obs_congr {a b : Phase 3 → E} (ha : Obs a)
    (he : ∀ p : Phase 3, p.2 ≠ 0 → b p = a p) : Obs b := by
  refine ⟨⟨?_, ?_⟩, fun p hp => (ha.cat p hp).congr_of_eventuallyEq ?_⟩
  · intro ξ hξ x n
    dsimp only
    rw [he (_, ξ) hξ, he (_, ξ) hξ]
    exact ha.per ξ hξ x n
  · intro c hc p hp
    rw [he _ (smul_ne_zero hc.ne' hp), he p hp]; exact ha.dil c hc p hp
  · filter_upwards [continuousAt_snd.eventually_ne hp] with q hq using he q hq

end

private def multiplier (L : LinearEq ι) (j s t : ℝ) (m : Phase 3 → ℝ) (e : Bool) (p : Phase 3) :=
  m (orient e p) • (weightedTransport L e j s t p).map Complex.ofReal

private theorem obs_orient (hm : Obs m) (e : Bool) : Obs (m ∘ orient e) := by
  cases e
  · refine ⟨⟨fun ξ hξ => hm.per _ (neg_ne_zero.mpr hξ), ?_⟩, fun p hp => ?_⟩
    · intro c hc p hp
      change m (p.1, -(c • p.2)) = _
      rw [← smul_neg]
      exact hm.dil c hc (p.1, -p.2) (neg_ne_zero.mpr hp)
    · exact (contDiffAt_fst.prodMk contDiffAt_snd.neg).thenPost
        (hm.cat (p.1, -p.2) (neg_ne_zero.mpr hp))
  · exact hm

private theorem Ready.multiplier (h : Ready L (uIcc s t)) (hm : Obs m) (j : ℝ) (e : Bool) :
    Obs (multiplier L j s t m e) := by
  have hw := (h.flow_reg e).cos_wt (by decide) Subset.rfl j
  exact (obs_orient hm e).smul0 (obs_congr hw fun p hp => (flow_wt (h.track hp e) j).symm)

-- end internal

open PDO in
/-- The masked observable pullback is again an observable. -/
theorem Ready.pull (h : Ready L (uIcc s t))
    {a : Symb 3 (EndMat ι)} (ha : Obs a) {m : Phase 3 → ℝ} (hm : Obs m) (j : ℝ) (e : Bool) :
    Obs (maskPull L j s t m e a) := /-impl-/ by
  have d := h.multiplier hm j e
  exact ((d.conjTranspose.mm0 (h.comp_ray ha e)).mm0 d : _)

/-- Estimate `gain` (true sign) from endpoint and transport estimates. -/
theorem Ready.gain_le (h : Ready L (uIcc s t)) {c d b : ℝ}
    (hs : Endpoint L s c) (ht : Endpoint L t d)
    {z : Phase 3} (hz : z.2 ≠ 0) (hb : ‖weightedTransport L true j s t z‖ ≤ b) :
    gain L j s t z ≤ c * d * b := /-impl-/ by
  have hz' := (h.track hz true).end_ne
  have a := hs z.1 _ hz
  have b := ht (traj L.prin true s t z).1 _ hz'
  have hc := (penalty_nonneg _ _).trans a
  have hd := (penalty_nonneg _ _).trans b
  exact mul_le_mul (mul_le_mul a b (penalty_nonneg _ _) hc) hb
    (norm_nonneg _) (mul_nonneg hc hd)

-- begin internal

/-! ### Operations on HF -/

open PDO

private theorem atSign_eq_off_zero {a b : Symb 3 (EndMat ι)} {e : Bool}
    (h : ∀ p : Phase 3, p.2 ≠ 0 → a p = b p) :
    atSign L j e t x a = atSign L j e t x b :=
  defect_congr_off_zero (fun p hp => by rw [h p hp])

private theorem pull_def (a : Symb 3 (EndMat ι)) (e : Bool) (p : Phase 3) :
    maskPull L j s t m e a p = star (multiplier L j s t m e p) *
      a (traj L.prin e s t p) * multiplier L j s t m e p := rfl

private theorem pull_self (a : Symb 3 (EndMat ι)) (e : Bool) {p : Phase 3} (hp : p.2 ≠ 0) :
    maskPull L j s s m e a p = (m (orient e p))^2 • a p := by
  have hc : (1 : Matrix ι ι ℝ).map Complex.ofReal = 1 := map_one Complex.ofRealHom.mapMatrix
  rw [pull_def, multiplier, weight_self _ _ _ _ hp, hc, traj_self, star_smul, star_trivial,
    star_one, Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, pow_two, mul_smul]

-- end internal

theorem refl (h : Ready L (uIcc s s)) (hx : Weak (Y ι) j x) : HF L j s s x x := /-impl-/ by
  refine ⟨h, Cos.const 1, hx, hx, fun e a _ => atSign_eq_off_zero fun p hp => ?_⟩
  rw [pull_self _ _ hp, Pi.one_apply, one_pow, one_smul]

-- begin internal

omit [DecidableEq ι] in
private theorem Ready.join (h : Ready L (uIcc s t)) (g : Ready L (uIcc t r)) :
    Ready L (uIcc s r) := by
  obtain ⟨I, hi, sub, b⟩ := h
  obtain ⟨J, hj, sub', c⟩ := g
  exact ⟨I ∪ J, hi.union hj, uIcc_subset_uIcc_union_uIcc.trans (union_subset_union sub sub'),
    fun p hp => Or.elim hp (b.reg p) (c.reg p),
    fun p hp => Or.elim hp (b.per p) (c.per p),
    fun p hp => Or.elim hp (b.good p) (c.good p)⟩

private theorem multiplier_trans {p : Phase 3} {e : Bool} (h : Track L e s t p)
    (g : Track L e t r (traj L.prin e s t p)) :
    multiplier L j s r (fun q => m q * m' (traj L.prin true s t q)) e p =
      multiplier L j t r m' e (traj L.prin e s t p) * multiplier L j s t m e p := by
  have ho : traj L.prin true s t (orient e p) = orient e (traj L.prin e s t p) := by
    cases e
    · exact h.traj_flip
    · rfl
  have hc (A B : Matrix ι ι ℝ) : (A * B).map Complex.ofReal =
      A.map Complex.ofReal * B.map Complex.ofReal := map_mul Complex.ofRealHom.mapMatrix A B
  simp only [multiplier]
  rw [ho, ← h.weight_trans g, hc, Matrix.mul_smul, Matrix.smul_mul, mul_smul]

-- end internal

/-- Compose two masked propagation steps. The new mask multiplies the old
ones along the ray. -/
theorem Masked.compose (h : Masked L j s t m x y) (h' : Masked L j t r m' y z) :
    Masked L j s r (fun p => m p * m' (traj L.prin true s t p)) x z := /-impl-/ by
  refine ⟨h.ready.join h'.ready, (h.mask.smul0 (h.ready.comp_ray h'.mask true) : _),
    h.left, h'.right, fun e a ha => ?_⟩
  rw [h'.pull e a ha, h.pull e _ (h'.ready.pull ha h'.mask j e)]
  refine atSign_eq_off_zero fun p hp => ?_
  have t₁ := h.ready.track hp e
  have t₂ := h'.ready.track t₁.end_ne e
  rw [pull_def, pull_def, pull_def, t₁.traj_trans t₂.toRayPath, multiplier_trans t₁ t₂, star_mul]
  simp only [mul_assoc]

theorem trans (h : HF L j s t x y) (h' : HF L j t r y z) : HF L j s r x z := /-impl-/ by
  simpa only [Pi.one_apply, mul_one] using! Masked.compose h h'

-- begin internal

private def signTest (L : LinearEq ι) (e : Bool) (t : ℝ) (a : Symb 3 (EndMat ι)) :=
  fun p =>
    let π := projection L e t p
    π.conjTranspose * a p * π

private theorem sign_test {S : Set ℝ} (h : Ready L S) (ht : t ∈ S) (e : Bool)
    {a : Symb 3 (EndMat ι)} (ha : Obs a) : Obs (signTest L e t a) :=
  let d := h.projection ht e
  (d.conjTranspose.mm0 ha).mm0 d

omit [Fintype ι] [DecidableEq ι] in
private theorem normalized_sub (u v : State ι) :
    normalized j (u-v) = normalized j u - normalized j v := by
  simp only [normalized, Prod.fst_sub, Prod.snd_sub, up_sub]
  funext k
  cases k <;> rfl

private theorem atSign_congr {S : Set ℝ} (h : Ready L S) (ht : t ∈ S) (e : Bool)
    (hx : Weak (Y ι) j x) (hd : Small (Y ι) j (x - x'))
    {a : Symb 3 (EndMat ι)} (ha : Obs a) :
    atSign L j e t x a = atSign L j e t x' a := by
  refine defect_congr hx.normalized ?_ (sign_test h ht e ha)
  simpa only [← normalized_sub, small_normalized, zero_add] using hd

-- end internal

/-- Change endpoints by strong errors. -/
theorem Masked.congr (h : Masked L j s t m x y)
    (hx : Small (Y ι) j (x' - x)) (hy : Small (Y ι) j (y' - y)) :
    Masked L j s t m x' y' := /-impl-/ by
  have gx : Small (Y ι) j (x - x') := by simpa only [neg_sub] using hx.neg
  have gy : Small (Y ι) j (y - y') := by simpa only [neg_sub] using hy.neg
  refine ⟨h.ready, h.mask, h.left.of_sub gx, h.right.of_sub gy, fun e a ha => ?_⟩
  rw [← atSign_congr h.ready right_mem_uIcc e h.right gy ha, h.pull e a ha]
  exact atSign_congr h.ready left_mem_uIcc e h.left gx (h.ready.pull ha h.mask j e)

theorem upgrade (h : HF L j s t x y)
    (hx : Small (Y ι) j (x' - x)) (hy : Small (Y ι) j (y' - y)) :
    HF L j s t x' y' := /-impl-/
  Masked.congr h hx hy

-- begin internal

private theorem translate_pull (h : Ready L (uIcc s t)) {c : ℝ}
    (hr : Ready L' (uIcc (s+c) (t+c)))
    (he : ∀ u ∈ uIcc s t, slice L' (u+c) = slice L u) (e : Bool)
    (a : Symb 3 (EndMat ι)) (p : Phase 3) (hp : p.2 ≠ 0) :
    maskPull L' j (s+c) (t+c) m e a p = maskPull L j s t m e a p := by
  have eqn (v : X 4) (hv : v 0 ∈ uIcc s t) : L' (v + X.cons c 0) = L v := by
    rw [← X.cons_tail v, ← X.cons_add, add_zero]
    exact congrFun (he _ hv) _
  obtain ⟨ht, _, hw⟩ := (h.track hp e).shift_slab c 0
    (fun v hv => (hr.backdrop.reg v hv).lower (by decide)) eqn
  simp only [add_zero, Prod.mk.eta] at ht hw
  rw [pull_def, pull_def, multiplier, multiplier, hw, ht]

private theorem translate_sign {c : ℝ} (he : slice L' c = slice L s) (e : Bool)
    (a : Symb 3 (EndMat ι)) : atSign L' j e c x a = atSign L j e s x a := by
  have hπ : projection L' e c = projection L e s := by
    funext p
    have h : L'.prin (event c p) = L.prin (event s p) :=
      congrArg Prod.fst (congrFun he p.1)
    simp only [projection, h]
  rw [atSign, atSign, hπ]

-- end internal

/-- Transfer under time translation and change of background.
The two backgrounds need only agree (up to translation) on this slab. -/
theorem translate (h : HF L j s t x y) (c : ℝ)
    (hr : Ready L' (uIcc (s+c) (t+c)))
    (he : ∀ u ∈ uIcc s t, slice L' (u+c) = slice L u) :
    HF L' j (s+c) (t+c) x y := /-impl-/ by
  refine ⟨hr, h.mask, h.left, h.right, fun e a ha => ?_⟩
  rw [translate_sign (he _ right_mem_uIcc), translate_sign (he _ left_mem_uIcc), h.pull e a ha]
  exact (atSign_eq_off_zero (translate_pull h.ready hr he e a)).symm

-- begin internal

/-! ### Cutoff on a slice

Moving a cutoff through normalization costs a one-order-gain error, hence is
invisible to defect functionals.
-/

private def frequencyLift (s : ℝ) : D 3 := fun k => ↑(wt k ^ s : ℝ)

private theorem comm_bound (s : ℝ) {χ : X 3 → ℂ} (hχ : Test χ) :
    ∃ C : ℝ, ∀ u b, (tor 3).Bd (s-1) u b → (tor 3).Bd 0
      (frequencyLift s * mulD (fc χ) u - mulD (fc χ) (frequencyLift s * u)) (C * b) := by
  have h₁ := le_abs_self s
  have h₂ := neg_le_abs s
  obtain ⟨C, -, hc⟩ := bd_comm_mulD 3 s (s-1) 0 (|s|+3) (by rw [zero_add])
    (by push_cast; linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨M, -, hm⟩ := multBd_wt 3 s
  obtain ⟨A, ha⟩ := hχ.has (|s|+3)
  exact ⟨C*M*A, fun _ _ => hc hm ha⟩

private def cutVector (χ : X 3 → ℂ) (u : V 3 ι) : V 3 ι := fun i => mulD (fc χ) (u i)

omit [DecidableEq ι] in
private theorem small_cut (hx : Weak (Y ι) j x) {χ : X 3 → ℂ} (hχ : Test χ) :
    Small (H 3 (ι ⊕ ι)) 0
      (normalized j (State.map (mulD (fc χ)) x) - cutVector χ (normalized j x)) := by
  obtain ⟨A, ha⟩ := comm_bound j hχ
  obtain ⟨B, hb⟩ := comm_bound (j-1) hχ
  let cost : ι ⊕ ι → ℝ := Sum.elim (fun _ => A) (fun _ => B)
  refine Small.of_bd (C := (∑ i, cost i) * (Y ι).norm (j-1) x) ?_ ?_
  · refine hx.has.mono fun h => ?_
    have g := (h.lower (sub_le_self j zero_le_one)).bd
    rw [Finset.sum_mul]
    refine HScale.bd_pi_sum ?_
    rintro (i|i)
    · exact ha _ _ (g.y1 i)
    · exact hb _ _ (g.y2 i)
  · simpa only [mul_zero] using hx.low.const_mul (∑ i, cost i)

private theorem test_real {χ : X 3 → ℝ} (hc : COn ⊤ χ univ) (hp : Per χ) :
    Test (fun p => (χ p : ℂ)) :=
  Test.ofReal hp (contDiff_iff_contDiffAt.mpr (fun p => hc p trivial))

private theorem cut_rule (hx : Weak (Y ι) j x) {χ : X 3 → ℂ} (hχ : Test χ) :
    Weak (Y ι) j (State.map (mulD (fc χ)) x) ∧
    ∀ a, Obs a → defect (normalized j (State.map (mulD (fc χ)) x)) a =
      defect (normalized j x) (fun p => ‖χ p.1‖^2 • a p) := by
  have hw : Weak (H 3 (ι ⊕ ι)) 0 (cutVector χ (normalized j x)) := by
    simpa only [sub_zero, opM_space_diag] using!
      hx.normalized.opM (principal_space_diag hχ).sym 0
  have hs := small_cut hx hχ
  have hw' := hw.of_sub (y := normalized j (State.map (mulD (fc χ)) x)) (by
    simpa only [neg_sub] using hs.neg)
  refine ⟨weak_normalized.mp hw', fun a ha => ?_⟩
  rw [defect_congr hw' hs ha]
  simpa only [up_zero] using! defect_cut hx.normalized hχ ha

-- end internal

/-- Fixed spatial cutoff at a slice. -/
theorem Masked.cut (h : Ready L (uIcc s s)) (hx : Weak (Y ι) j x)
    (χ : X 3 → ℝ) (hc : COn ⊤ χ univ) (hp : Per χ) :
    Masked L j s s (fun p => χ p.1) x (State.map (mulD (fcr χ)) x) := /-impl-/ by
  obtain ⟨hw, hd⟩ := cut_rule hx (test_real hc hp)
  refine ⟨h, (principal_space hp hc).cos, hx, hw, fun e a ha => ?_⟩
  refine (hd _ (sign_test h left_mem_uIcc e ha)).trans
    (defect_congr_off_zero fun p hp => ?_)
  have : (orient e p).1 = p.1 := by cases e <;> rfl
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, signTest, pull_self _ _ hp, this,
    Matrix.mul_smul, Matrix.smul_mul]

-- begin internal

/-! ### Estimating norms via sign-resolution

The two signed components of a phase vector recombine exactly. Hence
the full squared length is bounded by twice the sum of the squared
lengths of the components (including their velocity parts). Evaluate
this inequality against terminal defects; transfer the two sign tests;
bound each resulting form at the initial time by (gain × mask / 2)²
times identity.
-/

open scoped _root_.Matrix

private def length (v : ι → ℂ) : ℝ := ‖WithLp.toLp 2 v‖

omit [DecidableEq ι] in
private theorem length_nonneg (v : ι → ℂ) : 0 ≤ length v := norm_nonneg _

omit [DecidableEq ι] in
private theorem length_sq (v : ι → ℂ) : length v ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

omit [DecidableEq ι] in
private theorem length_le_sum (v : ι → ℂ) : length v ≤ ∑ i, ‖v i‖ :=
  le_of_sq_le_sq ((length_sq v).trans_le
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _))) (by positivity)

omit [DecidableEq ι] in
private theorem length_add_sq (u v : ι → ℂ) :
    length (u+v) ^ 2 ≤ 2 * (length u ^ 2 + length v ^ 2) := by
  unfold length
  rw [← parallelogram_law_with_norm ℝ]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem one_form (v : ι → ℂ) : rform 1 v = length v ^ 2 := by
  rw [rform_one, length_sq]

private def signEnergy (L : LinearEq ι) (e : Bool) (t : ℝ) : Symb 3 (EndMat ι) :=
  fun p => (1 + ‖graphSlope L t e p‖ ^ 2) • (1 : EndMat ι)

private theorem energy_obs {S : Set ℝ} (h : Ready L S) (ht : t ∈ S) (e : Bool) :
    Obs (signEnergy L e t) :=
  ((h.graphSlope ht e).post (f := fun z => 1 + ‖z‖ ^ 2)
    (fun _ _ => contDiffAt_const.add (contDiffAt_id.norm_sq ℝ))).smul0 (Cos.const 1)

private def reconstruct (L : LinearEq ι) (e : Bool) (t : ℝ) (p : Phase 3) (v : ι → ℂ) :
    ι ⊕ ι → ℂ :=
  Sum.elim v (fun i => graphSlope L t e p * v i)

private theorem energy_form (e : Bool) (p : Phase 3) (v : ι → ℂ) :
    rform (signEnergy L e t p) v = length (reconstruct L e t p v) ^ 2 := by
  rw [signEnergy, rform_smul, rform_one, length_sq, Fintype.sum_sum_type, add_mul,
    one_mul, Finset.mul_sum]
  simp only [reconstruct, Sum.elim_inl, Sum.elim_inr, norm_mul, mul_pow]

private theorem projected (e : Bool) (p : Phase 3) (v : ι ⊕ ι → ℂ) (i : ι) :
    (projection L e t p *ᵥ v) i =
      (graphSlope L t e p - graphSlope L t (!e) p)⁻¹ *
        (-graphSlope L t (!e) p * v (.inl i) + v (.inr i)) := by
  simp only [projection, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, graphSlope]

/-- Each vector is resolved by its two projected displacements. -/
private theorem resolution {p : Phase 3} (hg : (L.prin (event t p)).Good) (hp : p.2 ≠ 0)
    (v : ι ⊕ ι → ℂ) :
    v = reconstruct L true t p (projection L true t p *ᵥ v) +
        reconstruct L false t p (projection L false t p *ᵥ v) := by
  have h₁ : graphSlope L t true p - graphSlope L t false p ≠ 0 := gap_ne hg true hp
  have h₂ : graphSlope L t false p - graphSlope L t true p ≠ 0 := gap_ne hg false hp
  funext i
  cases i <;>
    simp only [reconstruct, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, projected,
      Bool.not_true, Bool.not_false] <;> field_simp <;> ring

private theorem terminal {S : Set ℝ} (h : Ready L S) (ht : t ∈ S) (hy : Weak (Y ι) j y) :
    defect (normalized j y) 1 ≤ 2 * (
      atSign L j true t y (signEnergy L true t) +
      atSign L j false t y (signEnergy L false t)) := by
  let a (e) := signTest L e t (signEnergy L e t)
  have ha (e) : Obs (a e) := sign_test h ht e (energy_obs h ht e)
  let u : ℋ (V 3 (ι ⊕ ι)) := normalized j y
  have hu : Weak _ 0 u := hy.normalized
  change _ ≤ 2 * (defect u (a true) + defect u (a false))
  have hd : Obs (a true + a false) := (ha true).add (ha false)
  rw [← defect_add hu (ha true) (ha false), ← defect_smul hu hd]
  refine defect_le hu (Cos.const 1) ((Cos.const 2).smul0 hd) (fun p hp v => ?_)
  simp only [Pi.one_apply, Pi.smul_apply, rform_smul, Pi.add_apply, rform_add, a, signTest,
    rform_pull, energy_form, one_form]
  conv_lhs => rw [resolution (h.good ht p.1) hp v]
  exact length_add_sq ..

/-! ### Pointwise operator estimates

Price a full pass on one sign: projection (ℓ² to ℓ¹), masked transport
(ℓ¹ to ℓ∞, hence the entrywise max norm), reconstruction (ℓ∞ to ℓ²).
Both norm-conversion costs are absorbed by the same `penalty` evaluated
at the respective endpoint, by summing component estimates via `cost_sum`.
-/

private theorem price_numbers (a : Bool → ℝ) (ha : ∀ e, 0 ≤ a e) {n c d : ℝ}
    (hn : 0 ≤ n) (hd : 0 ≤ d) (hc : c ≤ 2 + d) (e : Bool) :
    n * (c * (1 + a e)) ≤ (10 + n + a true + a false + d)^10 := by
  let D := 10 + n + a true + a false + d
  have h₁ : 1 + a e ≤ D := by cases e <;> unfold D <;> linarith only [hn, hd, ha true, ha false]
  have h₂ : c ≤ D := by unfold D; linarith only [hc, hn, ha true, ha false]
  have h₃ : n ≤ D := by unfold D; linarith only [hd, ha true, ha false]
  have h₄ : 1 ≤ D := (le_add_of_nonneg_right (ha e)).trans h₁
  refine le_trans ?_ (pow_le_pow_right₀ h₄ (by decide : 3 ≤ 10))
  rw [pow_succ', sq]
  exact mul_le_mul_of_nonneg h₃
    (mul_le_mul h₂ h₁ (add_nonneg zero_le_one (ha e)) (zero_le_one.trans h₄)) hn (mul_self_nonneg D)

private def cost (L : LinearEq ι) (t : ℝ) (p : Phase 3) :=
  penalty ι (L.prin (event t p)) p.2

omit [DecidableEq ι] in
private theorem cost_sum (p : Phase 3) (e : Bool) {f : ι → ℝ} {b : ℝ} (hb : 0 ≤ b) (c : ℝ)
    (hc : c ≤ 2 + ‖(graphSlope L t (!e) p - graphSlope L t e p)⁻¹‖)
    (hf : ∀ i, f i ≤ c * ((1 + ‖graphSlope L t e p‖) * b)) :
    ∑ i, f i ≤ cost L t p * b := by
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hf i)).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul, ← mul_assoc c, ← mul_assoc, graphSlope, slope_norm]
  rw [norm_inv, norm_sub_rev, graphSlope, graphSlope, slope_gap, ← abs_inv, inv_div] at hc
  exact mul_le_mul_of_nonneg_right (price_numbers
    (fun e => |root (L.prin (event t p)) e p.2 / len p.2|) (fun _ => abs_nonneg _)
    (Nat.cast_nonneg _) (abs_nonneg _) hc e) hb

omit [DecidableEq ι] in
private theorem reconstruct_bound (e : Bool) (p : Phase 3) (v : ι → ℂ)
    {b : ℝ} (hb : 0 ≤ b) (hv : ∀ i, ‖v i‖ ≤ b) :
    2 * length (reconstruct L e t p v) ≤ cost L t p * b := by
  refine (mul_le_mul_of_nonneg_left (length_le_sum _) zero_le_two).trans ?_
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine cost_sum p e hb 2 (le_add_of_nonneg_right (norm_nonneg _)) fun i => ?_
  simp only [reconstruct, Sum.elim_inl, Sum.elim_inr, norm_mul, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (hv i) (mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _))) zero_le_two

private theorem projection_bound (e : Bool) (p : Phase 3) (v : ι ⊕ ι → ℂ) :
    ∑ i, ‖(projection L e t p *ᵥ v) i‖ ≤ cost L t p * length v := by
  refine cost_sum p (!e) (length_nonneg _)
    ‖(graphSlope L t e p - graphSlope L t (!e) p)⁻¹‖ ?_ fun i => ?_
  · rw [Bool.not_not]; exact le_add_of_nonneg_left zero_le_two
  · rw [projected, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le ..).trans ?_) (norm_nonneg _)
    rw [norm_mul, norm_neg, add_comm 1, add_mul, one_mul]
    have he (k) := PiLp.norm_apply_le (WithLp.toLp 2 v) k
    exact add_le_add (mul_le_mul_of_nonneg_left (he _) (norm_nonneg _)) (he _)

private theorem multiplier_bound (e : Bool) (p : Phase 3) (v : ι → ℂ) (i : ι) :
    ‖(multiplier L j s t m e p *ᵥ v) i‖ ≤
      (|m (orient e p)| * ‖weightedTransport L e j s t p‖) * ∑ k, ‖v k‖ := by
  rw [multiplier, Matrix.smul_mulVec, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.mul_sum, Matrix.mulVec, dotProduct]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [norm_mul, Matrix.map_apply, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (Matrix.norm_entry_le_entrywise_sup_norm _) (norm_nonneg _)

omit [DecidableEq ι] in
private theorem penalty_neg (q : WP) (ξ : X 3) :
    penalty ι q (-ξ) = penalty ι q ξ := by
  have h : root q true (-ξ) = -root q false ξ := root_neg q false ξ
  have g : root q false (-ξ) = -root q true ξ := root_neg q true ξ
  rw [penalty, penalty, h, g, len_neg, neg_div, neg_div, abs_neg, abs_neg, neg_sub_neg]
  rw [add_right_comm _ (|root q false ξ / len ξ|)]

private theorem gain_orient {p : Phase 3} {e : Bool} (h : Track L e s t p) :
    gain L j s t (orient e p) =
    cost L s p * cost L t (traj L.prin e s t p) * ‖weightedTransport L e j s t p‖ := by
  cases e
  · have ht := h.traj_flip
    have hw := h.weight_flip j
    simp only [Bool.not_false] at ht hw
    simp only [orient, Bool.false_eq_true, ↓reduceIte, gain, ht, hw, penalty_neg]
    rfl
  · rfl

private theorem point_price {p : Phase 3} {e : Bool} (h : Track L e s t p)
    (v : ι ⊕ ι → ℂ) :
    2 * length (reconstruct L e t (traj L.prin e s t p)
      (multiplier L j s t m e p *ᵥ projection L e s p *ᵥ v)) ≤
    |m (orient e p)| * gain L j s t (orient e p) * length v := by
  let w := projection L e s p *ᵥ v
  let A := |m (orient e p)| * ‖weightedTransport L e j s t p‖
  let C := cost L t (traj L.prin e s t p)
  have ha : 0 ≤ A := by unfold A; positivity
  rw [gain_orient h]
  calc
    _ ≤ C * (A * (cost L s p * length v)) := by
      refine reconstruct_bound _ _ _ ?_ fun i => ?_
      · exact mul_nonneg ha (mul_nonneg (penalty_nonneg ..) (length_nonneg _))
      · exact (multiplier_bound _ _ w i).trans
          (mul_le_mul_of_nonneg_left (projection_bound ..) ha)
    _ = _ := by unfold C A; ring

private theorem one_sign (h : Masked L j s t m x y) {b : ℝ}
    (hg : ∀ z : Phase 3, z.2 ≠ 0 → |m z| * gain L j s t z ≤ b) (e : Bool) :
    atSign L j e t y (signEnergy L e t) ≤
    (b/2)^2 * defect (normalized j x) 1 := by
  have ht := energy_obs h.ready right_mem_uIcc e
  have hs := h.ready.pull ht h.mask j e
  rw [h.pull e _ ht, ← defect_smul (a := 1) h.left.normalized (Cos.const 1)]
  refine defect_le h.left.normalized (sign_test h.ready left_mem_uIcc e hs)
    ((Cos.const _).smul0 (Cos.const 1)) (fun p hp v => ?_)
  simp only [rform_pull, pull_def, Matrix.star_eq_conjTranspose,
    Pi.smul_apply, Pi.one_apply, rform_smul, one_form, energy_form]
  rw [← mul_pow]
  refine pow_le_pow_left₀ (length_nonneg _) ?_ _
  rw [div_mul_eq_mul_div, le_div_iff₀ zero_lt_two, mul_comm _ 2]
  have ho : (orient e p).2 ≠ 0 := by
    cases e
    · exact neg_ne_zero.mpr hp
    · exact hp
  exact (point_price (h.ready.track hp e) v).trans
    (mul_le_mul_of_nonneg_right (hg _ ho) (length_nonneg _))

private theorem defect_identity (h : Weak (Y ι) j x) :
    defect (normalized j x) 1 = std ((Y ι).norm j x) ^ 2 := by
  rw [defect_one h.normalized]
  refine congrArg (· ^ 2) (tendsto_nhds_unique h.normalized.cv_norm (h.cv_norm.congr' ?_))
  change Ev ((Y ι).norm j x = _)
  refine h.has.mono fun hx => ?_
  rw [norm_normalized (by simpa only [zero_add] using hx), zero_add]

-- end internal

/-- Gain controls norm growth. -/
theorem Masked.bound (h : Masked L j s t m x y) {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ z : Phase 3, z.2 ≠ 0 → |m z| * gain L j s t z ≤ b) :
    std ((Y ι).norm j y) ≤ b * std ((Y ι).norm j x) := /-impl-/ by
  have hx : 0 ≤ std ((Y ι).norm j x) :=
    ge_of_tendsto' h.left.cv_norm fun _ => (Y ι).norm_nonneg ..
  refine le_of_sq_le_sq ?_ (mul_nonneg hb hx)
  rw [← defect_identity h.right, mul_pow, ← defect_identity h.left]
  refine (terminal h.ready right_mem_uIcc h.right).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (one_sign h hg _) (one_sign h hg _))
    zero_le_two).trans ?_
  apply le_of_eq
  ring

theorem bound (h : HF L j s t x y) {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ z : Phase 3, z.2 ≠ 0 → gain L j s t z ≤ b) :
    std ((Y ι).norm j y) ≤ b * std ((Y ι).norm j x) := /-impl-/
  Masked.bound h hb (by simpa only [Pi.one_apply, abs_one, one_mul] using hg)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
