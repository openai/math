module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Near.Cert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport

/-!
# The energy gap on the near graph; incompatibility

Apply the two certificate bounds at large scale, using the budget
hypothesis, and bring back the ideal bound using shear. The result
is an asymptotic gap, uniform in the near data. It excludes
compatibility with a far diagram by transport.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy

open SharedCat Filter Topology

universe u

section
open Test

variable (p : Plan)

def gap := p.σ * (1 / (p.N - p.margin / p.σ) - 1 / p.N)

theorem gap_pos : 0 < gap p := by
  have h := zero_lt_one.trans_le p.margin_bound
  exact mul_pos p.σ_pos (sub_pos.mpr (one_div_lt_one_div_of_lt h
    (sub_lt_self _ (div_pos p.margin_pos p.σ_pos))))

theorem separation {r} (hr : r < gap p) :
    ∀ᶠ n in atTop, r < bound p n - idealBound p n := by
  let w := p.N - p.margin / p.σ
  have hw : 0 < w := zero_lt_one.trans_le p.margin_bound
  have cont : ContinuousAt (fun e => p.σ * (1 / (w + e) - 1 / p.N)) 0 := by
    apply continuousAt_const.mul
    exact ((continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (by simpa using hw.ne')).sub continuousAt_const)
  obtain ⟨e, he, he'⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (cont.continuousWithinAt.tendsto.eventually
      (lt_mem_nhds (a := r) (by simpa [gap, w] using hr)))).exists
  let c := 1 / (w + e)
  have hz : r < 2 * (p.σ - p.σ) + p.σ * c - p.σ / p.N := by
    exact he'.trans_eq (by dsimp [c]; ring)
  have lim := ((((p.short_score.sub p.b_score).const_mul 2).add (p.b_score.mul_const c)).sub
    (p.short_score.div_const p.N)).eventually (lt_mem_nhds hz)
  filter_upwards [lim, p.free_bound e he, p.b_tendsto.eventually (eventually_gt_atTop 0)]
    with n hl hb hp
  have hc : c ≤ omega p n := by
    have : 0 < e := he
    rw [omega, div_le_div_iff₀ (by positivity)
      (by exact_mod_cast hp.trans_le (p.b_le_free n)), one_mul, mul_comm]
    exact hb
  calc
    r < _ := hl
    _ ≤ 2 * (p.short n / p.score n - p.b n / p.score n) +
        p.b n / p.score n * omega p n - p.short n / p.score n / p.N := by
          have := p.score_pos n
          gcongr
    _ = _ := by unfold bound idealBound; ring

lemma errors {V} (hv : 0 ≤ V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in atTop, ∀ᶠ n in atTop, initErr p n V h + preErr p n V h < ε := by
  let k := 1 + (p.r : ℝ)
  let f (a b : ℝ) := k ^ 2 * a + 2 * (k * b) + a
  have step {α : Type} {u v : α → ℝ} {a b} {l : Filter α}
      (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
      Tendsto (fun x => f (u x) (v x)) l (𝓝 (f a b)) :=
    ((hu.const_mul _).add ((hv.const_mul k).const_mul 2)).add hu
  have tail_lim : Tendsto (tail V) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have ht := (step tail_lim (tail_lim.const_mul 2)).eventually
    (gt_mem_nhds (show f 0 (2 * 0) < ε by simpa [f]))
  filter_upwards [ht, eventually_ge_atTop 0] with h hh hp
  have hl := p.nearErr_tendsto
  have pre : Tendsto (fun n => preErr p n V h) atTop (𝓝 (tail V h)) := by
    simpa [preErr, prefixError] using ((hl.const_mul 5).const_mul (10 * h ^ 2)).const_add (tail V h)
  have cap : Tendsto (fun n => charge p.q (p.score n) (p.cap n)) atTop (𝓝 0) := p.cap_small
  have agree : Tendsto (fun n => agreeErr p n V h) atTop (𝓝 (2 * tail V h)) := by
    have lossLim := cap.add (cap.sqrt.mul (cap.const_add V).sqrt)
    simpa [agreeErr, pairError, loss] using
      ((hl.const_mul (25 * h ^ 2)).add ((lossLim.add_const (tail V h)).const_mul 2)).add
        ((hl.const_mul 2).mul_const V)
  filter_upwards [(step pre agree).eventually (gt_mem_nhds hh)] with n hn
  apply lt_of_le_of_lt _ hn
  have hn₀ := p.nearErr_pos n
  have hl₀ := loss_nonneg V (charge_nonneg (q := p.q) (d := p.cap n) (p.score_pos n))
  have ht₀ := tail_nonneg V hp
  have hp₀ : 0 ≤ preErr p n V h := by unfold preErr prefixError; positivity
  have ha₀ : 0 ≤ agreeErr p n V h := by unfold agreeErr pairError; positivity
  have tk := total_pos p n
  have tk' : total p n ≤ k := total_le p n
  unfold f initErr
  gcongr

end

private lemma prices_compare
    {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    {I : Type*} [Fintype I] [Nonempty I]
    {h ε : ℝ} (hh : 0 < h) (E F : Ensemble L I h)
    (hp : ∀ t, |t| ≤ h → |E.price t - F.price t| ≤ ε / (8 * h)) :
    |E.energy - F.energy| ≤ ε := by
  have h₁ := E.compare F hp
  have h₂ := F.compare E (fun t ht => (abs_sub_comm _ _).trans_le (hp t ht))
  rw [mul_div_cancel₀ _ (by positivity)] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨h₁, h₂⟩

/-- Uniform asymptotic energy gap on the near graph. -/
theorem positive_gap (p : Plan) {V : ℝ} (hv : 0 ≤ V) {r} (hr : r < gap p) :
    ∀ᶠ h in atTop, ∀ᶠ n in atTop, ∀ (hh : 0 < h)
      {Y Z : Type} [Fintype Y] [Fintype Z]
      {s : Source p n Y} {g : Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)} (_ : Near s g)
      {X : Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
      (D : Diagram g X) (R : Stage X p n V),
      r < (R.source D hh s.initial).energy - (R.source D hh s.finish).energy := by
  let ε := (gap p - r) / 5
  have hε : 0 < ε := by unfold ε; linarith
  filter_upwards [errors p hv hε, eventually_gt_atTop 0] with h he hh
  filter_upwards [he, separation p (show r + 4 * ε < gap p by unfold ε; linarith),
    p.b_tendsto.eventually (eventually_gt_atTop 0), p.eventually_good,
    p.nearErr_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    (p.nearErr_tendsto.const_mul (8 * h ^ 2)).eventually (gt_mem_nhds (by simpa using hε)),
    shear_transport.{u} p h (ε / (8 * h)) hh (by positivity)]
    with n herr hsep hb hg hd copy shear
  intro _ Y Z _ _ s g G X _ _ _ D R
  have h₁ := prices_compare hh (R.source D hh s.finish) (R.source D hh s.reference) (ε := ε)
    fun t ht => by rw [R.source_price, R.source_price]; exact (shear G D R.arena t ht).1
  have h₂ := (R.refine_energy D 0 hh s.reference).trans copy.le
  have h₃ := prices_compare hh (R.refined D hh 0 s.reference) (R.refined D hh 0 G.ideal) (ε := ε)
    fun t ht => by rw [R.refined_price, R.refined_price]; exact (shear G D R.arena t ht).2
  have lo := R.initial D (G.initial_cert hg) hh hd hb
  have hi := R.ideal D G.ideal_cert hh
  linarith only [lo, hi, (abs_le.mp h₁).2, (abs_le.mp h₂).2, (abs_le.mp h₃).2, herr, hsep]

theorem far_conservation (p : Plan) {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    ∀ᶠ n in atTop,
      ∀ {Y Z : Type} [Fintype Y] [Fintype Z]
      {s : Source p n Y} {g : Bip (Fin p.N) (Fin 2) Y Z (p.farErr n)} (_ : Far s g)
      {X : Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
      (D : Diagram g X) {V} (R : Stage X p n V),
      |(R.source D hh s.initial).energy - (R.source D hh s.finish).energy| ≤ ε := by
  filter_upwards [transport.{u} p h (ε / (8 * h)) hh (by positivity)] with n tr
  intro Y Z _ _ s g G X _ _ _ D V R
  exact prices_compare hh _ _ fun t ht => by
    rw [R.source_price, R.source_price]; exact tr G D R.arena t ht

/-- Incompatibility via the readings. -/
theorem exclusion (p : Plan) {V} (hv : 0 ≤ V) :
    ∀ᶠ n in atTop,
      ∀ {Y Z Z' : Type} [Fintype Y] [Fintype Z] [Fintype Z']
      {s : Source p n Y}
      {g : Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
      {g' : Bip (Fin p.N) (Fin 2) Y Z' (p.farErr n)}
      (_ : Near s g) (_ : Far s g')
      {X : Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
      (D : Diagram g X) (D' : Diagram g' X) (_ : Stage X p n V),
      ¬ D.S ≤ D'.S := by
  let ε := gap p / 4
  have hε : 0 < ε := by unfold ε; linarith [gap_pos p]
  have hgap : 3 * ε < gap p := by unfold ε; linarith [gap_pos p]
  obtain ⟨h, low, hh⟩ :=
    ((positive_gap.{u} p hv hgap).and (eventually_gt_atTop 0)).exists
  filter_upwards [low, far_conservation.{u} p hε hh,
    (p.nearErr_tendsto.const_mul (4 * h ^ 2)).eventually
      (gt_mem_nhds (by simpa using hε))] with n near far err
  intro Y Z Z' _ _ _ s g g' G G' X _ _ _ D D' R le
  have h₀ := R.compatible D hh D' le s.initial
  have h₁ := R.compatible D hh D' le s.finish
  linarith only [near hh G D R, (abs_le.mp (far G' D' R)).2, (abs_le.mp h₀).2,
    (abs_le.mp h₁).1, err]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy
