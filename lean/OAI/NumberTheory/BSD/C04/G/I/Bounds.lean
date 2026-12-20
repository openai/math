module
public import OAI.NumberTheory.BSD.C04.G.I.Estimates
public import OAI.NumberTheory.BSD.C04.G.B.Geometry
import OAI.NumberTheory.BSD.C04.G.P.BinFacts
import OAI.NumberTheory.BSD.C04.G.I.Regression
import OAI.NumberTheory.BSD.C04.G.S.Plane
import OAI.NumberTheory.HeckeWeil.AR.GapSum
import OAI.NumberTheory.HeckeWeil.AR.Angle
import OAI.NumberTheory.ShaFiniteness.Green.Height

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C04.G.Game

open HeckeWeil.AR ShaFiniteness Real Filter ProbabilityTheory
open scoped Round Topology

private lemma centers {p : ℝ → Prop} (hp : ∀ᶠ x in atBot, p x) (n : ℕ) :
    ∃ xs : Finset ℝ, xs.card = n ∧
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 ≤ |x-y|) ∧ ∀ x ∈ xs, p x := by
  obtain ⟨a,ha⟩ := eventually_atBot.1 hp
  let e : ℕ ↪ ℝ := ⟨fun i => a - i, fun i j h => by
    change a - i = a - j at h
    money⟩
  refine ⟨(Finset.range n).map e, by simp, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨i,-,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hy
    change a - i ≠ a - j → 1 ≤ |(a - i) - (a - j)|
    intro h
    have hij : i ≠ j := by rintro rfl; exact h rfl
    rcases hij.lt_or_gt with hij | hij <;> money
  · intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_map.mp hx
    exact ha _ (show a - i ≤ a by money)

private lemma ht_join {ι α : Type*} {w : ι → ℝ} (A : Arith w) (s : Finset α)
    (f : α → A.L) {c : ℝ} (h : ∀ i ∈ s, A.ht (f i) ≤ ↑c) :
    A.ht (s.sup f) ≤ ↑(s.card * c : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [A.ht_bot]
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm, WithTop.coe_add]
    exact (A.ht_sup_le _ _).trans (add_le_add (h i (by simp))
      (ih (fun k hk => h k (by simp [hk]))))

private lemma len_join {J α : Type*} [RankLat J] (s : Finset α)
    (f : α → J) {c : ℝ} (h : ∀ i ∈ s, len (f i) ≤ c) :
    len (s.sup f) ≤ s.card * c := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact (len_sum s f).trans (Finset.sum_le_sum h)

open HeckeWeil.M.Gauss

private lemma len_score {L J : Type*} [RankLat L] [RankLat J]
    {G : F L → F J} (h : IsoGauss G)
    {f : F L} {s : ℝ} (hs : 0 < s) (hf : size f = s) (x : ℝ) :
    len (cut (G f) (s * x)) = tail x := by
  have hp : 0 < s⁻¹ := inv_pos.mpr hs
  have e := h.tail (dil s⁻¹ f) x
  rw [size_dil hp.le, hf, inv_mul_cancel₀ hs.ne', h.map_dil, cut_dil hp, div_inv_eq_mul,
    mul_comm x] at e
  simpa [tail] using e

private lemma tail_pos (x : ℝ) : 0 < tail x := by
  refine lt_of_lt_of_le ?_ ((tail_lower (max x 1)).trans (tail_anti (le_max_left ..)))
  money [dens_pos (max x 1)]

private lemma dens_le_one (x : ℝ) : dens x ≤ 1 := by
  rw [dens_eq]; money [Real.two_le_pi]

/-- Paying the density instead of length. -/
private lemma dens_pay {b : GRW} (r : Round b) {z : ℝ}
    (hz : exp |z| ≤ r.k)
    (ht : tail (r.thresh z) ≤ 3 * r.k * r.q) :
    dens (r.thresh z) / r.T * (1 + (r.N:ℝ)^(-0.01:ℝ)) ≤
      tail (r.thresh z) + r.q * (r.N:ℝ)^(-0.005:ℝ) := by
  have hp := tail_pos (r.thresh z)
  have hd := r.mills_ratio hz
  refine (mul_le_mul_of_nonneg_right hd (by money)).trans ?_
  rw [add_mul, one_mul, add_mul, mul_add (tail _), mul_one, add_assoc]
  apply add_le_add le_rfl
  money only [ht,hp]

open RankCircuits RankCircuits.EC

variable {E : Geo} {b : GRW} {C : ℝ}
variable (g : Game E b C) (j : g.r.J)

/-! ## Costs of the small simplex -/

private noncomputable def surcharge : ℝ := C *
  (g.r.ell j * (Real.log (2 / g.r.ell j) + g.K.R)
   + ∑ i, g.r.ap j i * Real.log (exp 1 * b.R / g.r.ap j i))

private lemma surcharge_nonneg : 0 ≤ surcharge g j := by
  refine mul_nonneg g.C_nonneg (add_nonneg ?_ (Finset.sum_nonneg ?_))
  · money [g.K.R_nonneg]
  · intros; money

private lemma surcharge_small (hC : C ≤ g.r.k) :
    surcharge g j ≤ (g.r.N:ℝ)^(-0.4:ℝ) := by
  have hs : ∑ i, g.r.ap j i * Real.log (exp 1 * b.R / g.r.ap j i) ≤
      b.g * (g.r.N:ℝ)^(-0.6:ℝ) := by
    rw [← nsmul_eq_mul]
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => show g.r.ap j i * Real.log (exp 1 * b.R / g.r.ap j i)
        ≤ (g.r.N:ℝ)^(-0.6:ℝ) by money))
  unfold surcharge
  money [g.R_le, g.C_nonneg]

/-! ## Statistics and cost of the small simplex -/

section Geometry

variable [GeometryGap]

private lemma covariance {lo lo' : ℝ} {P} (hp : g.PointsOK P)
    (h : |lo - lo'| ≤ g.r.ell j) :
    pair (g.small j lo P) (g.small j lo' P) =
      (1 - |lo - lo'| / g.r.ell j) * g.r.sigma j ^ 2 := by
  rw [g.geom.small_pair j lo lo' hp, max_eq_left (by money), mul_comm]

private lemma small_paid (lo : ℝ) {P} (hp : g.PointsOK P) :
    g.A.h (g.small j lo P) ≤
      ↑(g.r.m j * exp (lo + g.r.ell j) *
        (b.W + b.R * (∑ i, height E (P i)) + surcharge g j) : ℝ) := by
  have hsum : 0 ≤ ∑ i, height E (P i) :=
    Finset.sum_nonneg fun i _ => height_nonneg (Defined.algebraic _ (hp i))
  refine (g.law.shape_height (g.r.smallBox_m_le j lo) g.sel_ok hp
    (fun i => (g.r.smallSlope_pos j i).le)).trans ?_
  rw [← small, g.geom.small_len j lo hp, ageBound, WithTop.coe_le_coe]
  simp only [Round.smallBox_h, Round.smallBox_ell, Round.apWidth_smallSlope, ← Finset.mul_sum]
  rw [mul_assoc (g.r.m j)]
  refine mul_le_mul_of_nonneg_left ?_ (g.r.m_pos j).le
  exact mul_le_mul_of_nonneg_right (g.r.smallBox j lo).band.avg_le_upper
    (add_nonneg (by positivity) (surcharge_nonneg g j))

/-! ## Height and length via the lift -/

private lemma len_high_eq {t : g.r.Trial} (hp : g.PointsOK t.P) (z : ℝ) :
    len (g.high j t z) = tail (g.r.thresh z) :=
  len_score g.lift.isoGauss (g.r.sigma_pos j) (g.geom.small_size j _ hp) _

private lemma ht_high_le {t : g.r.Trial} (hp : g.PointsOK t.P) (z : ℝ)
    {c : ℝ} (hc : g.A.h (g.old j t) ≤ ↑c) :
    g.B.ht (g.high j t z) ≤ ↑(dens (g.r.thresh z) / g.r.sigma j * c : ℝ) := by
  have e : size (g.old j t) = g.r.sigma j := g.geom.small_size j _ hp
  have h := g.lift.height_cut _ (e.trans_gt (g.r.sigma_pos j)) (g.r.thresh z)
  rw [e] at h
  rw [high, mul_comm, h, WithTop.coe_mul]
  exact WT.mul_le (div_nonneg (dens_pos _).le (g.r.sigma_pos _).le) hc

private lemma join_lower {i l} (hl : g.Good i l) (z : ℝ) :
    tail (g.r.thresh z) ≤ len (g.join j l z) := by
  obtain ⟨t, ht⟩ := hl.trials_nonempty
  rw [← len_high_eq g j (hl.valid.trial ht)]
  exact len_mono (g.high_le_join j ht z)

private lemma far_left {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atBot, ∀ t : g.r.Trial, t.x = x →
      (∀ i, t.P i ∈ g.r.torList) → g.B.ht (g.high j t 0) ≤ ↑c := by
  let D := dens (g.r.thresh 0) / g.r.sigma j
  let C' : ℝ := b.W + surcharge g j
  have h : Tendsto (fun lo => D * (g.r.m j * exp (lo + g.r.ell j) * C')) atBot (𝓝 0) := by
    have h₀ : Tendsto (fun lo => exp (lo + g.r.ell j)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _ tendsto_id)
    simpa using ((h₀.const_mul (g.r.m j)).mul_const C').const_mul D
  obtain ⟨x₀,hx₀⟩ := eventually_atBot.mp (h.eventually (gt_mem_nhds hc))
  filter_upwards [eventually_le_atBot x₀] with x hx t ht hp
  have ht' i := g.r.mem_torList.mp (hp i)
  have ok : g.PointsOK t.P := fun i => g.tor_ok (ht' i)
  refine (ht_high_le g j ok 0 (small_paid g j _ ok)).trans (WithTop.coe_le_coe.mpr ?_)
  rw [Finset.sum_eq_zero (fun i _ => height_grid E (ht' i)), mul_zero, add_zero]
  exact (hx₀ _ ((t.lo_bounds j).2.trans (ht.trans_le hx))).le

/-- No asymptotic assumptions on C: put centers as far left as needed after
fixing the game, using only finiteness of the scale set. -/
private lemma cheap {δ : ℝ} (hδ : 0 < δ) :
    ∃ xs : Finset ℝ, xs.card = g.r.count 0 ∧
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 ≤ |x-y|) ∧
      ∀ j : g.r.J, let c := g.join j (g.r.initialFamily xs) 0
        g.B.ht c ≤ ↑(len c * δ : ℝ) := by
  let n : ℕ := g.r.countTail 0 * (g.r.n * g.r.gridN)
  let c : ℝ := tail (g.r.thresh 0) * δ / n
  have hn : 0 < (n:ℝ) := by money
  have hc : 0 < c := div_pos (mul_pos (tail_pos _) hδ) hn
  obtain ⟨xs,hxs,hsep,h⟩ := centers
    (eventually_all.mpr (fun j => far_left g j hc)) (g.r.count 0)
  refine ⟨xs, hxs, hsep, ?_⟩
  intro j
  dsimp only
  refine (ht_join g.B.ar _ _ (c := c) ?_).trans ?_
  · intro t ht
    obtain ⟨hx,hp⟩ := Family.mem_trials.mp ht
    exact h _ hx j _ rfl hp
  · rw [(g.initial_good hxs).card_trials, WithTop.coe_le_coe]
    change (n:ℝ) * (_ / n) ≤ _
    rw [mul_div_cancel₀ _ hn.ne']
    exact mul_le_mul_of_nonneg_right (join_lower g j (g.initial_good hxs) 0) hδ.le

end Geometry

private lemma bounded_cost (g : Game E b C) (j : g.r.J)
    {f : F g.A.L} (hf : g.A.h f ≠ ⊤) :
    ∃ c : ℝ, ∀ t : ℝ, g.B.ht (cut (g.H j f) t) ≤ ↑c := by
  rcases (size_nonneg f).eq_or_lt with h|h
  · refine ⟨0, fun t => ?_⟩
    rw [cut_H, dist_eq_zero.mp h.symm, g.lift.isoGauss.zero, cut_zero]
    split
    · exact g.B.ar.ht_top.le
    · exact g.B.ar.ht_bot.le
  obtain ⟨c,hc⟩ := WithTop.ne_top_iff_exists.mp hf
  refine ⟨1 / size f * c, fun t => ?_⟩
  rw [cut_H, ← div_mul_cancel₀ (g.r.lam j * t) h.ne', g.lift.height_cut f h, WithTop.coe_mul, hc]
  exact WT.mul_le_right (g.A.arith.nonneg _) (div_nonneg (dens_pos _).le h.le)
    (div_le_div_of_nonneg_right (dens_le_one _) h.le)

private lemma isLift (g : Game E b C) (j : g.r.J) : IsLift (g.H j) :=
  ⟨by rw [H, g.lift.isoGauss.zero, dil_zero],
    (g.r.lam j)⁻¹, by money,
    fun x y _ _ => by rw [H,H,dist_dil (by money), g.lift.isoGauss.dist_eq]⟩

section Geometry

/-! ## The scan within one bin -/

private noncomputable def scan (g : Game E b C) (j : g.r.J)
    (x : ℝ) (P : Fin b.g → Pt) (bin : Fin g.r.n) (z : ℝ) : g.B.L :=
  Finset.univ.sup fun i => g.high j ⟨x, P, bin, i⟩ z

variable [GeometryGap]

/-- The join of all trials scanning one bin has the same Gaussian probability,
independent of position, point labels and scales. -/
private lemma scan_len (x : ℝ) {P} (hp : g.PointsOK P)
    (bin : Fin g.r.n) (z : ℝ) :
    len (scan g j x P bin z) = g.r.pz z := by
  let t (i : g.r.Grid) : g.r.Trial := ⟨x,P,bin,i⟩
  let f i := g.old j (t i)
  let X i := (g.r.sigma j)⁻¹ • coord (f i)
  obtain ⟨q,hq,h⟩ := g.geom.small_flat j (x-g.r.ell j) hp
  obtain ⟨S⟩ := g.lift.isoGauss.plane hq.flat
  have mem i : f i ∈ q := h _ (by rw [sub_add_cancel]; exact (t i).lo_bounds j)
  have cov i k : S.c (X i) (X k) = 1 - |g.r.offset bin i - g.r.offset bin k| := by
    have diff : |(t i).lo j - (t k).lo j| =
        g.r.ell j * |g.r.offset bin i - g.r.offset bin k| := by
      simp only [Round.Trial.lo, t, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
        abs_of_pos (g.r.ell_pos j)]
    have hp' := covariance g j hp (lo := (t i).lo j) (lo' := (t k).lo j)
      (by rw [diff]; money only [g.r.abs_offset_sub_le bin i k])
    rw [diff, mul_div_cancel_left₀ _ (g.r.ell_pos j).ne'] at hp'
    change pair (f i) (f k) = _ at hp'
    unfold X
    rw [Model.c_smul_left, Model.c_smul_right,
      S.cov_simple g.lift.isoGauss (mem i) (mem k), hp']
    have := g.r.sigma_pos j
    field_simp
  rw [g.r.pz_eq bin S.toModel X cov]
  apply S.mass
  rw [show HeckeWeil.M.scan X (g.r.thresh z) =
      ⋃ i ∈ (Finset.univ : Finset g.r.Grid), {ω | g.r.sigma j * g.r.thresh z ≤ ω (f i)} by
    ext; simp [HeckeWeil.M.scan, HeckeWeil.M.spike, X, le_inv_mul_iff₀ (g.r.sigma_pos j)]]
  exact Reads.fsup _ _ _ (fun i _ => .cut (mem i) _)

private lemma join_len {i l} (hl : g.Good i l) (z : ℝ) :
    len (g.join j l z) ≤ g.r.countTail i * (g.r.n * g.r.pz z) := by
  let F (k : ℝ × (Fin b.g → Pt)) : g.B.L :=
    Finset.univ.sup fun bin => scan g j k.1 k.2 bin z
  have h : g.join j l z ≤ l.groups.sup F := by
    apply Finset.sup_le
    intro t ht
    refine le_trans (b := F (t.x,t.P)) ?_
      (Finset.le_sup (f := F) ((l.mem_groups ..).mpr (Family.mem_trials.mp ht)))
    unfold F
    refine Finset.le_sup_of_le (Finset.mem_univ t.bin) ?_
    unfold scan
    exact Finset.le_sup_of_le (Finset.mem_univ t.idx) le_rfl
  rw [← hl.card]
  refine (len_mono h).trans (len_join _ _ ?_)
  rintro ⟨x,P⟩ hm
  have hp : g.PointsOK P := fun i => hl.valid i _ (((l.mem_groups ..).mp hm).2 i)
  simpa [F] using (len_join Finset.univ (fun bin => scan g j x P bin z)
    (fun bin _ => (scan_len g j x hp bin z).le))

end Geometry

/-! ## Approximation of lengths -/

private lemma tail_bound {b : GRW} (r : Round b)
    {z} (hz : exp |z| ≤ r.k) :
    tail (r.thresh z) ≤ 3 * (r.k:ℝ) * r.q := by
  money [(r.mills_bounds hz).2]

private lemma pz_le {z} (hz : exp |z| ≤ g.r.k) :
    g.r.n * g.r.pz z ≤ (exp (-z) + (g.r.k:ℝ)^(-0.001:ℝ)) * g.r.pstar := by
  rw [add_mul]
  money [g.r.pstar_error hz, g.r.pstar_lower]

private lemma trials_bound (j : g.r.J) {i l} (hl : g.Good i l) :
    g.r.q * (l.trials g.r).card ≤ g.r.a j i * (g.r.N:ℝ)^(1e-9:ℝ) := by
  rw [hl.card_trials, Round.a]
  money [g.r.pstar_lower]

variable [GeometryGap]

private lemma len_bound {i l} (hl : g.Good i l)
    {z} (hz : exp |z| ≤ g.r.k) :
    len (g.join j l z) ≤ g.r.a j i * (g.r.N:ℝ)^(1e-8:ℝ) := by
  unfold Round.a
  apply (join_len g j hl z).trans
  money [pz_le g hz, g.r.pstar_lower]

private theorem estimates : g.Estimates j where
  isLift := isLift g j
  bounded_cost := bounded_cost g j
  small_cost hC lo {P} hp := by
    refine (small_paid g j lo hp).trans (WithTop.coe_le_coe.mpr ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (surcharge_small g j hC))
      (by money)
  old_finite hp := ((small_paid g j _ hp).trans_lt (WithTop.coe_lt_top _)).ne
  len_high {t} hp {z} hz := (len_high_eq g j hp _).trans_le (tail_bound g.r hz)
  ht_high {t} hp {z} hz {M} hM hc := by
    refine (ht_high_le g j hp _ hc).trans (WithTop.coe_le_coe.mpr ?_)
    rw [len_high_eq g j hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (dens_pay g.r hz (tail_bound g.r hz)) (by money))
    apply le_of_eq
    unfold Round.lam
    have := g.r.T_pos
    field_simp
  lower {t} hp {z} hz {f} hf {s} hs := by
    have h := Regression.prediction_lower g.r j g.lift.isoGauss g.lift.rank_left hz
      (g.geom.small_size j _ hp) (hf.mono (by money) (by money)) _ _ hs le_rfl
    rwa [sub_self, exp_zero, mul_one] at h
  upper {t} hp {z} hz {f} hf {s} hs :=
    Regression.prediction_upper g.r j g.lift.isoGauss g.lift.rank_left hz
      (g.geom.small_size j _ hp) (hf.mono (by money) (by money)) hs
  offgrid {t} hp {z} hz {lo} hlo := by
    rw [cut_H, mul_div_cancel₀ _ (g.r.lam_pos j).ne']
    apply Regression.offgrid g.r j g.lift.isoGauss hz
      (g.geom.small_size j _ hp) (g.geom.small_size j _ hp)
    rw [covariance g j hp (by money)]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left ((div_le_iff₀' (g.r.ell_pos j)).2 hlo) 1) (sq_nonneg _)
  trials_le hl := trials_bound g j hl
  len_pos hl z := (tail_pos _).trans_le (join_lower g j hl z)
  len_le {i l} hl {z} hz := len_bound g j hl hz
  terminal {l} hl {z} hz := by
    refine (join_len g j hl _).trans ?_
    rw [Round.countTail_last, Nat.cast_one, one_mul, Round.a, Round.mult_last, mul_one]
    exact pz_le g hz
  negative {i l} hl {z} hz {f} hf {a} ha := by
    have hc (t) (ht : t ∈ l.trials g.r) : a ≤ pair (g.old j t) f / g.r.m j := by
      apply (le_div_iff₀ (g.r.m_pos j)).mpr
      have hp := hl.valid.trial ht
      have hn : 0 ≤ g.old j t := by simpa [old] using (g.geom.small_cap j (t.lo j) t.P).1
      have h := pair_mono_right hn ha
      rwa [pair_anchor, old, g.geom.small_len j _ hp] at h
    have h : gap (anchor a) (restr (g.join j l z) (g.H j f)) ≤
        len (g.join j l z) * ((g.r.N:ℝ)^2)⁻¹ + (l.trials g.r).card * (g.r.q / g.r.U^1000) :=
      Regression.gap_sup_low g.r j g.lift.isoGauss g.lift.rank_left hz
        (l.trials g.r) (g.old j)
        (fun _ ht => g.geom.small_size j _ (hl.valid.trial ht)) hf a hc
    money only [h, len_bound g j hl hz, trials_bound g j hl]

public theorem estimatesGap : EstimatesGap :=
  ⟨fun g j => estimates g j, fun g => cheap g⟩

end OAI.NumberTheory.BSD.C04.G.Game
