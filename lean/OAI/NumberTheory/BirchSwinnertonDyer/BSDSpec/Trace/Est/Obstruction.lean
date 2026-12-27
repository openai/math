module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est.Probe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est.Power

/-!
# Turning big responses into pivots

Joining the analytic and arithmetic sides of the concentration estimate.
Here X goes to infinity along an ultrafilter; "orders" are growth exponents
to base X. Suppose we have controlled test functions with big responses
to differentiation, in a particular pattern. We assign wages to these
responses and show we cannot hit them all, using the budget from the
arithmetic side. This prepares for constructing the responses from band
concentration violations.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est

open scoped ContDiff
open Sums Real MeasureTheory Filter

open Finset Topology
variable {ι : Type}

/-- A row of response data. The frequency scale has order `a`. `ρ` is
the response order: the j-th derivative response has order at most `ρ`
plus `j * a`, with equality for `j = k`, and with a strict saving `gap`
for lower `j`. -/
structure Row (D : Data) (s : Scale ι) (a : ℝ) (k : ℕ) where
  ψ : ι → ℝ → ℂ
  ρ : ℝ
  gap : ℝ
  pos : 0 < gap
  ready (u : ℕ) {b : ℝ} : a < b → ∃ C > (0:ℝ), ∀ᶠ i in s.l,
    Ready D.real u C (s.X i ^ b) (ψ i)
  upper (j : ℕ) : s.Up (fun i => ‖tilt D.c (s.X i) (ψ i) j‖) (ρ + j * a)
  below : ∀ j < k, s.Up (fun i => ‖tilt D.c (s.X i) (ψ i) j‖) (ρ + j * a - gap)
  pivot : s.Down (fun i => ‖tilt D.c (s.X i) (ψ i) k‖) (ρ + k * a)

variable {D : Data} {s : Scale ι} {a : ℝ}

namespace Row
variable {k : ℕ} (R : Row D s a k) {A : ℝ}

def response (i : ι) (j : ℕ) : ℂ := tilt D.c (s.X i) (R.ψ i) j

def raw (i : ι) (j : ℕ) : ℂ :=
  ∑ m ∈ range (j+1), stirling j m * R.response i m

lemma range_up {u : ℕ} {b : ℝ}
    (h : ∀ m < u, s.Up (fun i => ‖R.response i m‖) b) (j : ℕ) :
    s.Up (fun i => ‖∑ m ∈ range u, stirling j m * R.response i m‖) b := by
  suffices s.Up (fun i => ∑ m ∈ range u, ‖stirling j m * R.response i m‖) b from
    this.mono (Eventually.of_forall fun _ => norm_sum_le _ _)
  simp only [norm_mul]
  exact Scale.up_sum fun m hm => (h m (mem_range.mp hm)).const_mul (norm_nonneg _)

lemma raw_pivot (ha : 0 ≤ a) : s.Down (fun i => ‖R.raw i k‖) (R.ρ + k * a) := by
  let main i := (stirling k k : ℂ) * R.response i k
  let err i := ∑ m ∈ range k, stirling k m * R.response i m
  have h1 : s.Down (fun i => ‖main i‖) (R.ρ + k * a) := by
    simp only [main, norm_mul]
    exact R.pivot.const_mul (norm_pos_iff.mpr (by exact_mod_cast stirling_ne k))
  have h2 : s.Up (fun i => ‖err i‖) (R.ρ + k * a - R.gap) :=
    R.range_up (fun m hm => (R.below m hm).weaken (by gcongr)) k
  refine (h1.sub h2 (sub_lt_self _ R.pos)).mono (Eventually.of_forall fun i => ?_)
  rw [raw, sum_range_succ]
  change ‖main i‖ - ‖err i‖ ≤ ‖err i + main i‖
  simpa [add_comm] using norm_sub_norm_le (main i) (-err i)

/-- Predicted order of the pivot jet. -/
def order (A : ℝ) : ℝ := R.ρ + k * a - k * A

def size (A : ℝ) (j : ℕ) (i : ι) : ℝ := ‖jet D.c (s.X i) A (R.ψ i) j‖

lemma size_eq (j : ℕ) (i : ι) :
    R.size A j i = |s.X i ^ (-A)| ^ j * ‖R.raw i j‖ := by
  rw [size, jet, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rfl

lemma scale_jet (s : Scale ι) (A : ℝ) (j : ℕ) :
    s.Level (fun i => |s.X i ^ (-A)| ^ j) (-A * j) :=
  ((s.level_pow (-A)).pow j).congr (by
    filter_upwards [s.xpos] with i hi using by rw [abs_of_pos (by positivity)])

lemma down (ha : 0 ≤ a) (A : ℝ) : s.Down (R.size A k) (R.order A) := by
  simp only [funext (R.size_eq (A := A) k)]
  exact ((scale_jet s A k).down.mul (R.raw_pivot ha)).weaken (by unfold order; linarith)

/-- Wiggle the shift exponent to A slightly above a. Then all non-pivot jets
have strictly lower order. Higher slots are suppressed by the shifts; lower
ones rely on the gap in the row. -/
lemma off (ha : 0 ≤ a) (hA : a < A) (hgap : R.ρ - R.gap < R.order A)
    {j : ℕ} (hne : j ≠ k) :
    ∃ b < R.order A, s.Up (R.size A j) b := by
  rw [funext (R.size_eq (A := A) j)]
  rcases lt_or_gt_of_ne hne with hj|hj
  · have h : s.Up (fun i => ‖R.raw i j‖) (R.ρ + j * a - R.gap) := by
      refine R.range_up (fun m hm => ?_) j
      have hmj : m ≤ j := by omega
      exact (R.below m (hmj.trans_lt hj)).weaken (by gcongr)
    refine ⟨_, ?_, (scale_jet s A j).mul_up h⟩
    linarith [mul_le_mul_of_nonneg_left hA.le (Nat.cast_nonneg (α := ℝ) j)]
  · have h : s.Up (fun i => ‖R.raw i j‖) (R.ρ + j * a) := by
      refine R.range_up (fun m hm => ?_) j
      have hmj : m ≤ j := by omega
      exact (R.upper m).weaken (by gcongr)
    refine ⟨_, ?_, (scale_jet s A j).mul_up h⟩
    have : (k : ℝ) < j := by exact_mod_cast hj
    unfold order
    linarith [mul_pos (sub_pos.mpr this) (sub_pos.mpr hA)]

lemma hit (ha : 0 ≤ a) {b : ℝ} (hb : a < b) (hA : b < A)
    (hgap : R.ρ - R.gap < R.order A) {t : ℝ} (ht : t < R.order A) (u : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ i in s.l,
      Ready D.real u C (s.X i ^ b) (R.ψ i) ∧
      s.X i ^ t ≤ R.size A k i ∧
      (∀ j : Fin u, R.size A j.val i ≤ R.size A k i) ∧
      (∀ j : Fin u, j.val ≠ k → R.size A j.val i ≤ tolerance u * R.size A k i) := by
  obtain ⟨C,hC,hready⟩ := R.ready u hb
  have lo := R.down ha A
  refine ⟨C,hC,hready.and ((lo ht).and (Eventually.and ?_ ?_))⟩
  · refine eventually_all.mpr fun j => ?_
    by_cases hj : j.val = k
    · exact Eventually.of_forall fun i => by rw [hj]
    obtain ⟨_,hm,hi⟩ := R.off ha (hb.trans hA) hgap hj
    exact hi.le_eventually lo hm
  · refine eventually_all.mpr fun j => eventually_all.mpr fun hj => ?_
    obtain ⟨_,hm,hi⟩ := R.off ha (hb.trans hA) hgap hj
    exact hi.le_eventually (lo.const_mul (tolerance_pos u)) hm

end Row

/-- A row strong enough to be assigned wage w (in the limit). -/
def Loud (D : Data) (s : Scale ι) (a : ℝ) (k : ℕ) (w : ℝ) : Prop :=
  ∃ R : Row D s a k, D.α - 1/2 + a/2 + w < R.ρ

/-- Cannot use loud rows on a (limiting) budget totaling Z a; loudness has
strict slack so we can move into the forbidden range. -/
theorem obstruction (D : Data) (s : Scale ι) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hz : D.Z * a < 1)
    {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ)
    (hpos : ∀ i, 0 ≤ p i) (total : ∑ i, D.d * p i = D.Z * a)
    (hloud : ∀ k, Loud D s a k.val (p k)) : False := by
  -- Pay slightly more than the limiting wages.
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  choose R hR using hloud
  have slack (k : Fin n) : ∃ w t, p k < w ∧ D.d * w < 1 ∧
      D.α - 1/2 + a/2 + w < t ∧ t < (R k).ρ := by
    have hcap : D.d * p k < 1 := by
      rw [← total] at hz
      exact lt_of_le_of_lt (single_le_sum (fun i _ => mul_nonneg D.d_pos.le (hpos i)) (mem_univ k)) hz
    obtain ⟨t,ht,ht'⟩ := exists_between (hR k)
    have h : p k < min (1 / D.d) (t - (D.α - 1/2 + a/2)) :=
      lt_min ((lt_div_iff₀' D.d_pos).mpr hcap) (by linarith)
    obtain ⟨w,hw,hw'⟩ := exists_between h
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hw'
    exact ⟨w,t,hw,(lt_div_iff₀' D.d_pos).mp h1, by linarith, ht'⟩
  choose w t hw cap ht ht' using slack
  have total' : D.Z * a < ∑ k, D.d * w k := by
    rw [← total]
    exact sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
      mul_lt_mul_of_pos_left (hw i) D.d_pos
  -- Now choose A very slightly above a.
  have wiggle : ∀ᶠ A in 𝓝 a, A < 1 ∧ D.Z * A < 1 ∧ D.Z * A < ∑ k, D.d * w k ∧
      ∀ k, D.α - 1/2 + A/2 + w k < t k ∧
        (R k).ρ - (R k).gap < (R k).order A ∧ t k < (R k).order A := by
    have hzcont : ContinuousAt (D.Z * ·) a := by fun_prop
    refine (gt_mem_nhds ha').and ((hzcont.eventually (gt_mem_nhds hz)).and
      ((hzcont.eventually (gt_mem_nhds total')).and (eventually_all.mpr fun k => ?_)))
    have hc : ContinuousAt (fun A => D.α - 1/2 + A/2 + w k) a := by fun_prop
    have ho : Tendsto (R k).order (𝓝 a) (𝓝 (R k).ρ) := by
      rw [show (R k).ρ = (R k).order a by simp [Row.order]]
      exact show ContinuousAt _ _ by unfold Row.order; fun_prop
    exact (hc.eventually (gt_mem_nhds (ht k))).and
      ((ho.eventually (lt_mem_nhds (sub_lt_self _ (R k).pos))).and (ho.eventually (lt_mem_nhds (ht' k))))
  have above : ∀ᶠ A in 𝓝[>] a, a < A := self_mem_nhdsWithin
  obtain ⟨A,haA,hA,hzA,htot,hslot⟩ := (above.and (wiggle.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨b,hb,hb'⟩ := exists_between haA
  obtain ⟨u,hun,hdep⟩ := exists_depth (sub_pos.mpr hb') n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hun.le
  let W : Fin (n+m) → ℝ := Fin.addCases w (fun _ => 0)
  let T : Fin (n+m) → ℝ := Fin.addCases t (fun _ => 0)
  have bad : Budget D.α D.Z D.d A b W T := by
    refine ⟨by omega, ha.trans hb, hb', hA, hdep, hzA, ?_, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.addCases with
      | left k => simpa [W] using (hpos k).trans (hw k).le
      | right => simp [W]
    · intro i
      induction i using Fin.addCases with
      | left k => simpa [W] using cap k
      | right => simp [W]
    · simpa [Fin.sum_univ_add, W] using htot
    · intro i
      induction i using Fin.addCases with
      | left k =>
        intro _
        simpa [W,T] using (hslot k).1
      | right => simp [W]
  -- We realize all the hits, contradiction.
  choose C hC hhit using fun k =>
    (R k).hit ha.le hb hb' (hslot k).2.1 (hslot k).2.2 (n+m)
  obtain ⟨k₀, _, hmax⟩ := exists_max_image univ C univ_nonempty
  obtain ⟨i,hno,hx,yes⟩ := ((s.tendsto.eventually (D.noHits bad (hC k₀))).and
    (s.xpos.and (eventually_all.mpr hhit))).exists
  apply hno
  intro j
  induction j using Fin.addCases with
  | left k =>
    intro _
    obtain ⟨hr, hbig, hle, hsmall⟩ := yes k
    refine ⟨(R k).ψ i, hr.mono (hC _).le (hmax k (mem_univ _)) (by positivity) le_rfl,
      ?_, hle, fun j _ hj => hsmall j (fun he => hj (Fin.ext he.symm))⟩
    simp only [T, Fin.addCases_left]; exact hbig
  | right => simp [W]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est
