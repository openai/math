module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreePair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD

/-!
# Whirling near an axis

Reflecting proof, ADS imech. The small factor for near-vertical cores
behaves **quadratically** in the price for an axial column tested against
a corrected axial rotation, even for the infinitesimal action. We get this
without constructing charge projectors, by a maximum principle on the
whole rotation curve and arc estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

section
variable [Zoom] [ArcTheory] {E : Type}
variable [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]

/-- Cauchy bound for a tilted price. -/
theorem tilt_dif {f : K → E} {p s} {t : K} {y}
    (hf : Arc f) (hp : ∀ z ∈ delta, PriceTilt p s (f z))
    (ht : t ∈ delta) (hd : HasDifZ f t 1 y) :
    PriceTilt p s y := by
  by_cases hs : s = 0
  · subst s
    simp only [priceTilt_zero_iff] at hp ⊢
    refine hd.uniq ((HasDifZ.const 0).congr ?_)
    filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near ht)] with z hz using (hp z hz).symm
  apply (priceTilt_iff hs).2
  apply Gauze.price
  intro e
  rw [e.smul, ← ((e.hasDifZ hd).const_smul _).difZ]
  have h : Arc (fun z => s⁻¹ • e (f z)) :=
    (Arc.const _).smul (e.arc hf)
  simpa only [add_zero] using h.price_difZ (fun z hz => by
    simpa only [e.smul] using e.price ((priceTilt_iff hs).1 (hp z hz))) ht Price.one

end

section
variable [Zoom] [IntegrationTheory] [GenericTheory]

/-- Bounded liftable functions can't have increments uniformly positive. -/
private theorem backstep {f : K → K} (hf : Lifts f) {M} (hM : ∀ t, f t ≤ M)
    {a} (ha : 0 < a) : ∃ t, f (t+1) - f t ≤ a := by
  let b := (M - f 0) / a
  have hb : 0 ≤ b+1 := add_nonneg (div_nonneg (sub_nonneg.mpr (hM _)) ha.le) zero_le_one
  have hc : CompactZ (Set.Icc 0 (b+1)) := by
    rw [← Set.uIcc_of_le hb, ← boxZ_set_k]
    exact MeasureZ.compact_set _
  obtain ⟨t, ⟨ht, _⟩, h⟩ := hc.exists_isMaxOn (Set.nonempty_Icc.mpr hb)
    (f := fun t => f t - t * a) ((hf.mono (Set.subset_univ _)).sub (.mul .id (.const _)))
  have htb : t ≤ b := by
    apply (le_div_iff₀ ha).mpr
    have : f 0 - 0 * a ≤ f t - t * a := h ⟨le_rfl, hb⟩
    linarith [hM t]
  refine ⟨t, ?_⟩
  have : f (t+1) - (t+1) * a ≤ f t - t * a := h ⟨by positivity, by gcongr⟩
  linarith

omit [IntegrationTheory] [GenericTheory] in
theorem PriceTilt.of_abs_le {p s} {x y : K} (h : PriceTilt p s y)
    (hle : |x| ≤ |y|) : PriceTilt p s x := by
  by_cases hs : s = 0
  · subst s
    simp only [priceTilt_zero_iff] at h ⊢
    simpa [h] using hle
  apply (priceTilt_iff hs).2
  apply ((priceTilt_iff hs).1 h).of_abs_le
  simp only [smul_eq_mul, abs_mul]
  gcongr

/-- A constant shadow of an increment is only as big as its uniform error. -/
theorem PriceTilt.drift {f : K → K} {q p s d} (hf : Lifts f) (hq : ∀ t, Price q (f t))
    (he : ∀ t, PriceTilt p s (d - (f (t+1) - f t))) :
    PriceTilt p s d := by
  have hb (t) : |f t| ≤ mon (q-1) := ((hq t).high (by linarith)).abs_lt_mon.le
  rcases lt_trichotomy 0 d with h|h|h
  · obtain ⟨t, ht⟩ := backstep hf (fun t => (le_abs_self _).trans (hb t)) (half_pos h)
    exact ((he t).add (he t)).of_abs_le (le_trans (by rw [abs_of_pos h]; linarith) (le_abs_self _))
  · exact h ▸ PriceTilt.zero
  · obtain ⟨t, ht⟩ := backstep hf.neg (fun t => (neg_le_abs _).trans (hb t)) (half_pos (neg_pos.mpr h))
    apply ((he t).add (he t)).of_abs_le
    rw [abs_of_neg h]
    exact le_trans (by linarith) (neg_le_abs _)

end

section
variable [Zoom]

theorem azimuth_zero : KS3.az 0 = 1 := by
  rw [← KS3.exp_az, zero_div, zero_smul, KS3.exp_zero]

theorem azimuth_add (a b) : KS3.az (a+b) = KS3.az a * KS3.az b := by
  simp only [← KS3.exp_az, add_div, KS3.exp_add_smul]

private def rotv (a : K) : Fin 3 → K := (a/2) • arr3 0 0 1

private theorem step_rotv {p : ℝ} {a b : K} (h : Price p (a - b)) :
    Price p (rotv a - rotv b) := by
  rw [rotv, rotv, ← sub_smul, ← sub_div]
  have h' : Price p ((a-b)/2) := h.of_abs_le (by norm_num [abs_div])
  have hr : Price 0 (arr3 0 0 (1 : K)) := by
    intro i; fin_cases i
    exact .zero
    exact .zero
    exact .one
  simpa only [add_zero] using h'.smul hr

variable [KPolarAPI]

theorem azimuth_arc {f : K → K} (hf : Arc f)
    (hp : ∀ z ∈ delta, Price 0 (f z - f 0)) :
    Arc (fun z => KS3.az (f z)) := by
  simp only [← KS3.exp_az]
  have : Arc (fun z => f z / 2) := by
    simp only [div_eq_mul_inv]
    exact hf.mul (.const _)
  exact (this.smul (.const _)).ks3_exp (fun _ hz => step_rotv (hp _ hz))

theorem azimuth_high {p : ℝ} {a b : K} (hp : 0 ≤ p) (h : High p (a - b)) :
    High p ((KS3.az a).1 - (KS3.az b).1) := by
  rw [← KS3.exp_az, ← KS3.exp_az]
  apply (KS3.tightZ_exp (rotv b)).mapsTo_thick hp (rotv b) ?_
  · obtain ⟨q, hq, h⟩ := h
    exact ⟨q, hq, step_rotv h⟩
  apply subset_kThick; simp

end

variable [Request] [Design] [Block] [Loom] [FitTheory]

namespace Sheaf

def whirl (wind : Word) (x : Sheaf) : Sheaf :=
  rTurn (arr3 0 0 1) x + rPhase wind x

theorem orbit_zero (wind x) : turn wind 0 x = x := by
  rw [turn, azimuth_zero, zero_smul, act_id]

theorem orbit_add (wind a b x) : turn wind (a+b) x = turn wind a (turn wind b x) := by
  simp only [turn, act_act, azimuth_add, add_smul]

variable {p q b : ℝ} {sx sy : K} {wind : Word} {x y : Sheaf}

theorem Plain.orbit_arc [KPolarAPI] (hx : x.Plain)
    {f : K → K} (hf : Arc f) (hs : ∀ t ∈ delta, High b (f t - f 0))
    (hw : Price (-b) wind) (hb : 100 ≤ b) :
    Arc (fun t => turn wind (f t) x) := by
  apply (arc_actions (.const _) (fun _ _ => hx)).motion
  · exact azimuth_arc hf (fun _ ht => (hs _ ht).price.mono (by linarith))
  · exact hf.smul (.const _)
  · exact fun _ ht => azimuth_high (by norm_num) ((hs _ ht).mono hb)
  intro t ht
  rw [← sub_smul]
  obtain ⟨_,hb,h⟩ := hs _ ht
  exact (h.smul hw).high (by linarith)

private def kick (wind : Word) (b : ℝ) (x : Sheaf) (t : K) :=
  turn wind (t * mon b) x - x

private theorem kick_dif (hx : x.Plain) :
    HasDifZ (kick wind b x) 0 1 (mon b • whirl wind x) := by
  apply HasDifZ.congr_value _ (sub_zero _)
  refine HasDifZ.sub ?_ (.const _)
  apply ((hx.rotation.hasDifZ_az wind).dir_smul (mon b)).congr_line
  exact .of_forall (by simp [turn])

private theorem kick_arc [KPolarAPI] (hx : x.Plain)
    (hw : Price (-b) wind) (hb : 100 ≤ b) :
    Arc (kick wind b x) := by
  refine (hx.orbit_arc (.mul .id (.const _)) ?_ hw hb).gsub (.const _)
  intro t ht
  have : High 0 t := ht
  simpa only [zero_mul, sub_zero, zero_add] using this.mul_price (.mon b)

omit [FitTheory] [Loom] in
private theorem deflateTilt {E : Type} [AddCommGroup E] [Module K E] [Prices E] [PriceSMul K E]
    {s} {z : E} (h : PriceTilt p s (mon b • z)) : PriceTilt (p-b) s z := by
  have g := PriceTilt.smul (.mon (-b)) h
  rw [mon_neg, inv_smul_smul₀ (mon_pos b).ne'] at g
  exact g.mono (by linarith)

theorem Tilt.whirl [KPolarAPI] [ArcTheory] (hx : Tilt q sx wind x) (h : x.Plain)
    (hw : Price (-b) wind) (hb : 100 ≤ b) :
    PriceTilt (q-b) sx (Sheaf.whirl wind x) :=
  deflateTilt (tilt_dif (kick_arc h hw hb) (fun _ _ => hx _) zero_mem_delta (kick_dif h))

variable [Degree.PairTheory] {lam : K}

omit [Degree.PairTheory] in
private theorem factor (hx : PriceTilt q sx x) (h : x.Plain) :
    ∃ z, Plain z ∧ Price q z ∧ x = sx • z := by
  by_cases hs : sx = 0
  · subst sx
    exact ⟨0, .zero, .zero, by simpa using hx⟩
  exact ⟨_, h.smul sx⁻¹, (priceTilt_iff hs).1 hx, (smul_inv_smul₀ hs x).symm⟩

theorem tilt_pair (hy : PriceTilt p sy y) (hx : PriceTilt q sx x)
    (gy : y.Plain) (gx : x.Plain) (hl : Price 0 lam) :
    PriceTilt (p+q-40) (sy*sx) (budPair lam y x) := by
  obtain ⟨_, gy', py, rfl⟩ := factor hy gy
  obtain ⟨_, gx', px, rfl⟩ := factor hx gx
  refine ⟨_, Degree.PairTheory.price_budPair gy' gx' py px hl, ?_⟩
  rw [budPair_bilinear.smul_left, budPair_bilinear.smul_right, ← mul_assoc, smul_eq_mul]

variable [IntegrationTheory] [GenericTheory] {r : ℝ}

theorem Tilt.pair_turn (hy : Tilt p sy wind y) (hx : Tilt q sx wind x)
    (gy : y.Plain) (gx : x.Plain) (py : Price r y) (hl : Price 0 lam) (θ : K) :
    PriceTilt (p+q-40) (sy*sx) (budPair lam y (turn wind θ x - x)) := by
  have hδ (a) : Plain (turn wind a x - x) := (gx.act ..).sub gx
  obtain ⟨u,hu⟩ := exists_price sx
  apply PriceTilt.drift (f := fun t => budPair lam y (turn wind (t*θ) x - x))
    (q := r+(u+q)-40)
  · refine Degree.PairTheory.liftsOn_budPair (fun _ _ => gy) (fun _ _ => hδ _)
      gy.lifts.joint ?_ (.const _)
    have ha : ZoomCalc.Lifts (fun t => t*θ) := .mul .id (.const _)
    exact (gx.lifts.joint.act (KS3.lifts_az.comp ha (fun _ _ => trivial)) (ha.smul (.const _))).subJ
      gx.lifts.joint
  · intro t
    refine Degree.PairTheory.price_budPair gy (hδ _) py ?_ hl
    obtain ⟨_,p,e⟩ := hx (t*θ)
    exact e.symm ▸ hu.smul p
  intro t
  rw [← budPair_bilinear.sub_right, sub_sub_sub_cancel_right]
  have h (a) : budPair lam y (turn wind a x) =
      budPair lam (turn wind (-(t*θ)) y) (turn wind (-(t*θ) + a) x) := by
    rw [orbit_add]
    exact (Degree.PairTheory.budPair_act gy (gx.act ..) ..).symm
  conv => arg 3; rhs; rw [budPair_bilinear.sub_right, h _, h (t*θ)]
  rw [add_mul, one_mul, neg_add_cancel_left, neg_add_cancel, orbit_zero,
    ← budPair_bilinear.sub_right, ← budPair_bilinear.sub_left]
  exact tilt_pair (by rw [← neg_sub]; exact (hy _).neg) (hx _) (gy.sub (gy.act ..)) (hδ _) hl

theorem Tilt.pair_whirl [KPolarAPI] [ArcTheory] (hy : Tilt p sy wind y) (hx : Tilt q sx wind x)
    (gy : y.Plain) (gx : x.Plain) (py : Price r y) (hl : Price 0 lam)
    (hw : Price (-b) wind) (hb : 100 ≤ b) :
    PriceTilt (p+q-40-b) (sy*sx) (budPair lam y (Sheaf.whirl wind x)) := by
  have hx' : ∀ t ∈ delta, Plain (kick wind b x t) := fun _ _ => (gx.act ..).sub gx
  apply deflateTilt
  apply tilt_dif
    (Degree.PairTheory.arc_budPair (fun _ _ => gy) hx' (.const _) (kick_arc gx hw hb) (.const lam))
    (fun _ _ => hy.pair_turn hx gy gx py hl _) zero_mem_delta
  apply (Degree.PairTheory.hasDifZ_budPair (fun _ _ => gy) hx' (.const _)
    (kick_arc gx hw hb) lam zero_mem_delta).congr_value
  rw [(kick_dif gx).difZ, (HasDifZ.const y).difZ, budPair_bilinear.zero_left,
    zero_add, budPair_bilinear.smul_right]
  rfl

end Sheaf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
