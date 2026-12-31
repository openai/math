module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.HorizAPI
public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Grouped
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGood
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Discard
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! From sector agreement to germ agreement. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal

open _root_.MeasureTheory _root_.Filter EN ArithmeticIntersections TimeGroup
open scoped Topology

variable {B : Base} {K : LabelKit} {N : Sky K B.R} [N.Good]
  {A : Lab K} {E : GField}

@[expose] noncomputable def delta {G H : Geo K} (F : Solar G H) (t : ℝ) (x y : State G A) : ℝ :=
  dist (F (Langlands.dilate t x)) (F (Langlands.dilate t y)) / t

private lemma delta_change {G H : Geo K} [IsCone G] (F : Solar G H) {t : ℝ} (ht : 0 < t)
    (x y z : State G A) :
    delta F t x z ≤ delta F t x y + dist y z := by
  have h := F.dist_le (Langlands.dilate t y) (Langlands.dilate t z)
  rw [dist_dilate _ _ ht.le] at h
  unfold delta
  rw [div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne', mul_comm _ t]
  exact le_trans (dist_triangle _ _ _) (add_le_add le_rfl h)

private lemma grouped_markov {R : Arith} [R.GroupingEval]
    (M : Sky K R) [M.Good] [M.Grouped]
    {ι : Type} [Fintype ι] {u : R.Place} {w : ι → R.Place} (h : u.Groups w)
    (f : u.Eval → ι) (hf : ∀ e : u.Eval, e.Picks (w (f e))) (x : State M.gen A) (y : ι → State M.gen A)
    {t : ℝ} (ht : 0 < t) {b : ℝ} (hb : 0 < b) {ε : ℝ} (he : 0 < ε)
    (low : ∀ i, delta (M.sun (w i)) t x (y i) ≤ b * √ε) :
    u.law.real {e | ¬ delta (M.fiberSun e) t x (y (f e)) ≤ b} ≤ ε := by
  let X := M.sun u (Langlands.dilate t x)
  obtain ⟨Y,hY⟩ := Sky.Grouped.exists_state h (fun i => M.sun (w i) (Langlands.dilate t (y i)))
  have hx : M.reg X := Sky.Good.reg_sun ..
  have hy : M.reg Y := Sky.Grouped.reg_of_parts h Y fun i => by
    rw [hY]
    apply Sky.Good.reg_sun
  have d : dist X Y ^ 2 ≤ (b * t)^2 * ε := by
    rw [show (b * t)^2 * ε = (b * √ε * t)^2 by
      simp only [mul_pow, Real.sq_sqrt he.le]; ring]
    apply le_of_mul_le_mul_left _ u.weight_pos
    rw [Sky.Grouped.dist_sq h, ← h.sum_weight, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg ?_ _) (w i).weight_pos.le
    unfold X
    rw [(M.restricts (h.sector i)).sun, hY]
    exact (div_le_iff₀ ht).mp (low i)
  have m := mul_meas_ge_le_integral_of_nonneg
    (μ := u.law) (f := fun e => dist (M.eval e X) (M.eval e Y) ^ 2)
    (Eventually.of_forall fun _ => sq_nonneg _)
    (((M.evalGood u).dist_continuous hx hy).pow 2 |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((b * t)^2)
  rw [(M.evalGood u).integral_dist_sq hx hy] at m
  apply le_of_mul_le_mul_left _ (show 0 < (b*t)^2 by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)) (m.trans d)
  intro e he
  let i := f e
  change ¬delta _ _ _ (y i) ≤ b at he
  let z := M.sun u (Langlands.dilate t (y i))
  have rz : M.reg z := Sky.Good.reg_sun ..
  suffices h : M.eval e z = M.eval e Y by
    rw [Set.mem_ofPred]
    apply pow_le_pow_left₀ (by positivity)
    rw [← h]
    unfold X z
    rw [Sky.Good.eval_sun, Sky.Good.eval_sun]
    exact ((lt_div_iff₀ ht).mp (lt_of_not_ge he)).le
  have sec := h.sector i
  have q := M.restricts sec
  rw [sec.eval.over_iff.mp (sec.eval.over_iff_part.mpr ⟨hf e,rfl⟩), ← dist_eq_zero,
    ← q.eval _ rz hy, hY]
  rw [show M.res (w i) z = _ from q.sun _, dist_self]

variable {x : TimeGroup Gal(E/ℚ) → State N.gen A}

private lemma Wave.strip (h : Wave B N E x) :
    ∃ c > (0 : ℝ), ∀ z, ∀ η > (0 : ℝ), ∀ ε > (0 : ℝ),
      ∀ᶠ t in atTop, ∀ W : Finset Nat.Primes,
        (∀ p ∈ W, |logPrime p - t| ≤ 1 ∧
          ∃ v : AbovePrime E p, η < lagGap B N E x c z (logPrime p) v) →
        ∑ p ∈ W, deltaPrime p ≤ ε := by
  obtain ⟨c,hc,ha⟩ := h.agreement
  refine ⟨c,hc,fun z η hη ε he => ?_⟩
  obtain ⟨d,hd,hd'⟩ := ha z _ (half_pos hη)
  obtain ⟨e,he₀,he'⟩ := h.steady _ (half_pos hη)
  refine strip_cover _ (lt_min hd he₀) (fun r hr => ?_) he
  filter_upwards [hd' r hr] with t ht W hW
  refine ht W (fun p hp => ?_)
  obtain ⟨hl,v,hv⟩ := hW p hp
  refine ⟨(lt_min_iff.mp hl).1,v, ?_⟩
  have hT := mul_pos (mul_pos hc (scale_pos z)) (deltaPrime_pos p)
  have g := he' (lag E z v t) _ (lt_min_iff.mp hl).2
  have e : lag E z v t * tauBack (logPrime p - t) = lag E z v (logPrime p) := by
    rw [lag, lag, mul_assoc]
    congr 1
    apply Prod.ext
    · change Multiplicative.ofAdd (-t + -(logPrime p - t)) = _
      rw [show (-t + -(logPrime p - t)) = -logPrime p by ring]
    · exact mul_one _
  rw [e] at g
  by_contra! low
  exact hv.not_ge ((delta_change (N.sun (B.place E (.finite v.val))) hT
    (x z) (x (lag E z v t)) (x (lag E z v (logPrime p)))).trans
    ((add_le_add low g).trans_eq (add_halves _)))

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [N.Grouped]

private noncomputable def sector (E : GField) (p) (e : (B.prime p).Eval) : AbovePrime E p :=
  ⟨B.sector p e E, B.p_sector p e E⟩

private lemma Wave.actual (h : Wave B N E x) :
    ∃ c > (0 : ℝ), ∀ z, ∀ η > (0 : ℝ), ∀ γ : ReturnGerm B.P,
      ∀ᶠ i in γ.filter,
        delta (N.fiberSun i.2.2) (c * scale z * deltaPrime i.2.1) (x z)
          (x (lag E z (sector E i.2.1 i.2.2) (logPrime i.2.1))) ≤ η := by
  obtain ⟨c,hc,ha⟩ := h.strip
  refine ⟨c,hc,fun z η hη γ => ?_⟩
  refine γ.strip_discard (fun p e =>
    delta (N.fiberSun e) (c * scale z * deltaPrime p) (x z)
      (x (lag E z (sector E p e) (logPrime p))) ≤ η) (fun ε he => ?_)
  filter_upwards [ha z (η * √ε) (by positivity) ε he] with t ht W hW
  refine ht W (fun p hp => ⟨(hW p hp).1,?_⟩)
  by_contra! hlo
  exact (hW p hp).2.not_ge (grouped_markov N (B.groups_prime E p)
    (sector E p) (fun e => B.picks_sector p e E)
    (x z) (fun v => x (lag E z v (logPrime p)))
    (mul_pos (mul_pos hc (scale_pos z)) (deltaPrime_pos p))
    hη he hlo)

/-- Normalized fiber discrepancy tends to zero in every return germ,
at a fixed positive scale relative to the time. -/
lemma Wave.germ (h : Wave B N E x) :
    ∃ c > (0 : ℝ), ∀ z, ∀ η > (0 : ℝ), ∀ γ : ReturnGerm B.P,
      ∀ᶠ i in γ.filter,
        delta (N.fiberSun i.2.2) (c * scale z * deltaPrime i.2.1) (x z)
          (x (z * (γ.theta (B.artin E).sample)⁻¹ * tauBack i.1)) ≤ η := by
  obtain ⟨c,hc,ha⟩ := h.actual
  refine ⟨c,hc,fun z η hη γ => ?_⟩
  obtain ⟨d,hd,hd'⟩ := h.steady _ (half_pos hη)
  let θ := γ.theta (B.artin E).sample
  let f := fun i : PIndex B.P => (sector E i.2.1 i.2.2).val.arFrob ℚ
  have lim : Tendsto f γ.filter (𝓝 θ.2) := (γ.ultra.map f).le_nhds_lim
  filter_upwards [ha z _ (half_pos hη) γ,
    γ.tendsto_time.eventually (Metric.ball_mem_nhds γ.time hd),
    lim.eventually (show ∀ᶠ x in 𝓝 θ.2, x = θ.2 by simp [nhds_discrete])]
    with i hi ht hf
  change dist (logPrime i.2.1 - i.1) γ.time < d at ht
  change f i = θ.2 at hf
  rw [dist_comm, Real.dist_eq] at ht
  let q := lag E z (sector E i.2.1 i.2.2) (logPrime i.2.1)
  have low := hd' q _ ht
  have e : q * tauBack (γ.time - (logPrime i.2.1 - i.1)) =
      z * θ⁻¹ * tauBack i.1 := by
    unfold q
    rw [lag, mul_assoc, mul_assoc]
    congr 1
    apply Prod.ext
    · change Multiplicative.ofAdd (-logPrime i.2.1 + -(γ.time - (logPrime i.2.1 - i.1))) =
        Multiplicative.ofAdd (-γ.time + -i.1)
      congr 1
      ring
    · change (f i)⁻¹ * 1 = θ.2⁻¹ * 1
      rw [hf]
  rw [e] at low
  exact (delta_change _ (mul_pos (mul_pos hc (scale_pos z)) (deltaPrime_pos i.2.1)) (x z)
    (x q) _).trans ((add_le_add hi low).trans_eq (add_halves _))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal
