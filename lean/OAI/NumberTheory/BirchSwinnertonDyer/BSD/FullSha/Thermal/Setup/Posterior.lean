module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Setup.Shadow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Purity

/-!
# Posterior bound, optimal paths, and reduction to prediction

Use the odds test between join heat and root heat as a lattice cut.
Stability turns it into a bound for each endpoint mass. First apply
on the whole board to control the optimization objective. For eventual
posterior purification we also record a band version.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal

open BSD.P2 BSD.P2.SimpleScore
open Filter hiding map_inf map_sup map_top map_bot
open scoped Topology

namespace Setup

variable {s : Setup} {t : ℝ}

/-- Posterior boost, from the averaging factor in endpoint heat. -/
def amp (s : Setup) := s.N ^ s.θ

lemma amp_pos : 0 < s.amp := Real.rpow_pos_of_pos s.N_pos _

lemma amp_le : 4*s.K ≤ s.amp := s.K_le

private lemma bayes_num (i : s.I) (x y : ℝ) :
    s.amp * min (s.φ none y) (s.φ (some i) x) ≤ Real.exp (x-y) := by
  let a := s.a none * y
  let b := -(Real.log s.N) + s.a (some i) * x
  have ha : s.φ none y = Real.exp a := one_mul _
  have hb : s.φ (some i) x = Real.exp b := by
    unfold b
    rw [Real.exp_add, Real.exp_neg, Real.exp_log s.N_pos]
    rfl
  rw [amp, Real.rpow_def_of_pos s.N_pos, ha, hb, ←Real.exp_monotone.map_min,
    ←Real.exp_add, Real.exp_le_exp]
  have h : min a b ≤ s.r*a + s.θ*b := by
    calc
      _ = s.r*min a b + s.θ*min a b := by rw [←add_mul, s.rθ, one_mul]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left ..) s.r_pos.le)
        (mul_le_mul_of_nonneg_left (min_le_right ..) s.θ_pos.le)
  refine (add_le_add le_rfl h).trans ?_
  apply le_of_eq
  have := s.r_pos
  have := s.θ_pos
  simp only [a, b, Setup.a]
  field_simp
  ring

lemma φ_end_mono (i : s.I) : Monotone (s.φ (some i)) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (s.a_end i).le))
    (s.w_pos _).le

private lemma posterior {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    (i : s.I) {b : L → ℝ} (hb : IsVol b) (f r g : SimpleScore L) (hgf : g ≤ f)
    (z : ℝ)
    (h : ∀ x, g.localLaw b x (s.φ (some i)) + z ≤ r.localLaw b x (s.φ none)) :
    s.amp * (g.law b (s.φ (some i)) + z) ≤ f.mgf r b := by
  have ha : Antitone (s.φ none) := fun _ _ h => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_one) s.r_pos.le)))
    (s.w_pos none).le
  obtain ⟨x, hx⟩ := Event.exists_event (f := f) (g := r)
    (fun t => s.φ none t.2 ≤ s.φ (some i) t.1)
    (fun _ _ h k => (ha h.2).trans (k.trans (φ_end_mono i h.1)))
  calc
    _ ≤ s.amp * (f.law b (s.φ (some i)) - f.localLaw b x (s.φ (some i)) +
        r.localLaw b x (s.φ none)) := by
      apply mul_le_mul_of_nonneg_left _ amp_pos.le
      have hh := localLaw_incr_le hb hgf (φ_end_mono i) (le_top (a := x))
      rw [localLaw_top, localLaw_top] at hh
      linear_combination h x + hh
    _ ≤ _ := by
      rw [hx.localLaw_left hb.modular, hx.localLaw_right hb.modular, ←pair_fst_eval f r,
        ←FiniteLaw.eval_sub, ←FiniteLaw.eval_add, ←FiniteLaw.eval_const_mul]
      apply pair_mono _ _ hb
      intro u _ v _
      apply le_trans _ (bayes_num i u v)
      dsimp
      split
      · next h => rw [min_eq_left h, sub_self, zero_add]
      · next h => rw [min_eq_right (le_of_not_ge h), sub_zero, add_zero]

namespace Board

variable {B : s.Board}

lemma le_join (B : s.Board) (i : s.I) : B.X (some i) ≤ B.join :=
  Finset.le_sup' (fun i => B.X (some i)) (Finset.mem_univ i)

lemma Stable.posterior (h : B.Stable t) (i : s.I) :
    s.amp * B.μ (some i) ⊤ ≤ B.join.mgf (B.X none) B.amb.vol := by
  rw [μ_top, ← add_zero ((B.X (some i)).law _ _)]
  refine Setup.posterior i B.amb.full.vol _ _ _ (B.le_join i) _ ?_
  intro x
  rw [add_zero]
  exact le_trans
    (Finset.single_le_sum (f := fun j => B.μ (some j) x) (fun _ _ => B.μ_nonneg ..)
      (Finset.mem_univ i)) (h.sum_le x)

lemma Stable.posterior_band (h : B.Stable t) (i : s.I) (b : Band B.amb.L) :
    s.amp * (b.diff (B.μ (some i)) +
      ((∑ j, B.μ (some j) b.lo) - B.μ none b.lo)) ≤
      (b.gr B.join).mgf (b.gr (B.X none)) (b.grFn B.amb.vol) := by
  have he : b.diff (B.μ (some i)) =
      (b.gr (B.X (some i))).law (b.grFn B.amb.vol) (s.φ (some i)) :=
    (b.law_gr_eval _ B.amb.full.vol.modular _).symm
  rw [he]
  refine Setup.posterior i (B.amb.full.vol.grFn b) _ _ _ (b.gr_mono (B.le_join i)) _ ?_
  intro x
  rw [b.localLaw_gr _ B.amb.full.vol.modular,
    b.localLaw_gr _ B.amb.full.vol.modular,
    FiniteLaw.sub_apply, FiniteLaw.sub_apply]
  have h1 := Finset.single_le_sum
    (f := fun j => B.μ (some j) x - B.μ (some j) b.lo)
    (fun j _ => sub_nonneg.mpr (B.μ_mono _ x.lo_le)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib] at h1
  change B.μ (some i) x - B.μ (some i) b.lo + _ ≤ B.μ none x - B.μ none b.lo
  linear_combination h1 + h.sum_le x

private def rates (s : Setup) (t : ℝ) : Set ℝ :=
  {x | ∃ B : s.Board, B.Valid t ∧ B.Stable t ∧ B.cost/B.b = x}

private lemma rates_bdd : BddAbove (rates s t) := by
  let f := Real.exp (-(s.κ*t)/(s.r*s.θ))
  have hf : 0 < f := Real.exp_pos _
  use s.N / f
  rintro _ ⟨B, hv, hs, rfl⟩
  have hp := valid_game.pass B hv
  have ht (i) : B.μ (some i) ⊤ ≤ B.b := by
    apply le_of_mul_le_mul_left _ (amp_pos (s := s))
    exact (hs.posterior i).trans (hp.test.trans
      (mul_le_mul_of_nonneg_right
        (by linarith only [amp_le (s := s), s.K_pos]) hp.b_pos.le))
  refine le_trans (div_le_div_of_nonneg_right
    (hs.cost_le.trans (mul_le_of_le_one_left B.d_pos.le s.rθ_lt.le)) hp.b_pos.le) ?_
  rw [div_le_div_iff₀ hp.b_pos hf, mul_comm B.d]
  exact hs.sum_ge.trans ((Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => ht i)).trans
    (by simp [N]))

lemma exists_best {U : Arena} (ht : 0 < t) (h : (s.zero U).Valid t) :
    ∃ B : s.Board, B.Best t := by
  have hz : s.r*s.θ ∈ rates s t := by
    refine ⟨s.zero U, h, s.zero_stable U ht.le, ?_⟩
    rw [s.zero_cost]; exact div_one _
  let R := sSup (rates s t)
  have hR : s.r*s.θ ≤ R := le_csSup rates_bdd hz
  have hRp := s.rθ_pos.trans_le hR
  let f (c : ℝ) := 1 + (1/2+2*s.δ)*(t*c)^2
  have fp (c) : 0 < f c := by
    unfold f
    have := s.δ_pos
    positivity
  let P (c) := R*s.factor (t*c)/f c
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.range (s.J+1))
    (fun j => P (s.r^j)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hm : max (R/2) (P (s.r^j)) < R := by
    apply max_lt (half_lt_self hRp)
    apply (div_lt_iff₀ (fp _)).mpr
    apply mul_lt_mul_of_pos_left _ hRp
    have hq := mul_pos s.δ_pos (sq_pos_of_pos (mul_pos ht (pow_pos s.r_pos j)))
    unfold factor f
    linear_combination hq
  obtain ⟨_, ⟨B, hv, hs, rfl⟩, hB⟩ := exists_lt_of_lt_csSup ⟨_, hz⟩ hm
  have bp := (valid_game.pass B hv).b_pos
  obtain ⟨hb0, hb1⟩ := max_le_iff.mp hB.le
  refine ⟨B, hv, hs, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ s.rθ_pos
    linear_combination 2 * (le_div_iff₀ bp).mp hb0 + B.b * hR + 2 * hs.cost_le
  · intro c hc C cv cs cb
    have hb : P c ≤ B.cost / B.b := by
      obtain ⟨k, hk, rfl⟩ := hc
      exact (hj k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans hb1
    have hmul := (div_le_div_iff₀ (fp c) bp).mp hb
    have hub : C.cost/C.b ≤ R := le_csSup rates_bdd ⟨_, cv, cs, rfl⟩
    have hm' := (div_le_iff₀ (valid_game.pass C cv).b_pos).mp hub
    rw [cb] at hm'
    have := s.δ_pos
    unfold f at hmul
    linear_combination hm' + hmul + (1/2+2*s.δ)*(t*c)^2 * hs.cost_le

end Board

lemma path_exists (h : s.Ready) : Nonempty s.Path := by
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ ∃ B : s.Board, B.Best t := by
    filter_upwards [h, self_mem_nhdsWithin] with t ht hp
    obtain ⟨F, U, hg, hz⟩ := ht
    exact ⟨hp, Board.exists_best hp (U := U) ⟨F, hg, hz⟩⟩
  obtain ⟨t, ht, hB⟩ := exists_seq_forall_of_frequently he.frequently
  choose B hb using (fun n => (hB n).2)
  exact ⟨t, fun n => (hB n).1,
    (ht.mono_left (Ultrafilter.of_le _)).mono_right nhdsWithin_le_nhds, B, hb⟩

variable {ι : Type*} [Fintype ι]

private def belief (B : s.Board) (i : s.I) (b : Band B.amb.L) :=
  (b.diff (B.μ (some i)) +
    ((∑ j, B.μ (some j) b.lo) - B.μ none b.lo))/B.d

private lemma belief_le {B : s.Board} (h : B.Best t) (d : Series B.amb.L ι) (w : ι → s.I) :
    ∑ k, belief B (w k) (d.band k) ≤ 1/2 := by
  unfold belief
  rw [← Finset.sum_div]
  apply (div_le_iff₀ B.d_pos).mpr
  apply le_of_mul_le_mul_left _ (amp_pos (s := s))
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) =>
    h.stable.posterior_band (w k) (d.band k))).trans ?_
  apply le_trans (b := B.join.mgf (B.X none) B.amb.vol)
  · have h := d.mgf_grShift B.join (B.X none) (fun _ => 0) B.amb.full.vol
    simpa [Series.grShift_zero, mgf, Series.pair_grFn] using h
  · refine h.pass.test.trans ?_
    have := B.d_pos
    have := s.K_pos
    linear_combination s.K * h.bound + (1/2*B.d)*amp_le (s := s)

namespace Path

variable (p : s.Path)

private lemma belief_lim (b : Band p.Shadow) (i : s.I) :
    Tendsto (fun n => belief (p.B n) i (b.map (p.eval n))) cold
      (𝓝 (b.diff (p.ν (some i)))) := by
  have h := ((p.ν_lim (some i) b.hi).sub (p.ν_lim (some i) b.lo)).add
    ((tendsto_finsetSum Finset.univ (fun i _ => p.ν_lim (some i) b.lo)).sub
      (p.ν_lim none b.lo))
  simpa only [belief, Band.diff, Band.map_lo, Band.map_hi, p.ν_sum,
    ←Finset.sum_div, ←sub_div, ←add_div, sub_self, add_zero] using h

lemma belief_bound (d : Series p.Shadow ι) (w : ι → s.I) :
    ∑ k, (d.band k).diff (p.ν (some (w k))) ≤ 1/2 :=
  le_of_tendsto' (tendsto_finsetSum Finset.univ (fun k _ => p.belief_lim (d.band k) (w k)))
    (fun n => belief_le (p.best n) (d.map (p.eval n)) w)

private lemma mix : IsMix (p.ν none) (fun i => p.ν (some i)) :=
  ⟨p.ν_vol _, fun _ => p.ν_vol _, p.ν_sum, p.ν_unit⟩

private lemma purity_bound (d : Series p.Shadow ι) :
    d.purity (p.ν none) (fun i => p.ν (some i)) ≤ 1/2 :=
  p.mix.purity_le d (p.belief_bound d)

end Path

private def purities (s : Setup) : Set ℝ :=
  {y | ∃ (p : s.Path) (ι : Type) (_ : Fintype ι) (d : Series p.Shadow ι),
    d.purity (p.ν none) (fun i => p.ν (some i)) = y}

private lemma purities_ne (h : s.Ready) : (purities s).Nonempty := by
  obtain ⟨p⟩ := path_exists h
  let d : Series p.Shadow Unit :=
    ⟨fun _ => ⟨⊥, ⊤, bot_le⟩, fun _ => by simp [Band.diff]⟩
  exact ⟨_, p, Unit, inferInstance, d, rfl⟩

private lemma purities_bdd : BddAbove (purities s) :=
  ⟨1/2, by rintro _ ⟨p, ι, h, d, rfl⟩; exact p.purity_bound d⟩

lemma error_pos (s : Setup) : 0 < s.error := by
  have := s.θ_pos
  have := s.M_pos
  have := s.δ_pos
  have := s.r_pos
  have := s.N_pos
  unfold error
  positivity

/-- Reduction: given a bounded common predictor S (on a trial
shadow) paying low endpoint square error, get a collision by near
maximal purity. Only the latter uses extension of arbitrary series. -/
theorem via_prediction (h : s.Ready)
    (predict : ∀ p : s.Path, ∀ e : Trial p,
      ∃ S : SimpleScore e.q.Shadow, 0 ≤ S ∧ S ≤ const (2*s.M) ∧
        ∑ i, S.dsq (e.lift (s.G (some i))) (e.q.ν (some i)) ≤ 10000*s.error) :
    s.Collision := by
  have hm := s.M_pos
  have hn := s.N_pos
  have he := s.error_pos
  let ε := s.error / (32 * s.N * (2*s.M)^2)
  have hε : 0 < ε := div_pos he (by positivity)
  obtain ⟨_, ⟨p, J, hJ, d, rfl⟩, hd⟩ :=
    exists_lt_of_lt_csSup (purities_ne h) (sub_lt_self _ (sq_pos_of_pos hε))
  obtain ⟨e⟩ := trial_exists p
  obtain ⟨S, hS₀, hS₁, hSe⟩ := predict p e
  obtain ⟨i, j, hij, hc⟩ := (e.rect none).purify d (fun i => s.G (some i)) S e.q.mix
    s.probe.full.vol s.probe.unit hε.le (e.q.purity_bound _) (by
      intro x
      refine (le_csSup purities_bdd ⟨e.q, J ⊕ J, inferInstance, _, rfl⟩).trans ?_
      rw [d.purity_map (e.rect none).left (e.ν_old none) (fun i => e.ν_old (some i))]
      exact sub_le_iff_le_add.mp hd.le)
    (by positivity : 0 ≤ 2*s.M) (fun i => s.G_nonneg _) (fun i =>
      (s.G_hi _).trans (const_mono (by linarith only [hm]))) hS₀ hS₁ hSe
  refine ⟨i, j, hij, hc.trans ?_⟩
  change 8 * _ + 32 * s.N * _ * ε ≤ _
  unfold ε
  rw [mul_div_cancel₀ _ (by positivity)]
  linarith only [he]

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal
