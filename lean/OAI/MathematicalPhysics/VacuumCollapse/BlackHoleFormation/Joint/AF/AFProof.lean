module

public import OAI.MathematicalPhysics.VacuumCollapse.VIJointAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchPositive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Strong
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideEmbed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology

/-!
# Smooth AF comparison results

To compare with Strong (zero boost), write the exact remainder
as the linear remainder minus a correction. Far out this correction
is a combination of `1/r^2, 1/r^3, 1/r^4` with coefficients polynomial
in mass; these modes individually have finite norms by pointwise
derivative bounds. This gives continuity of the correction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

section
namespace Joint
open SmoothBranching

namespace AF.Build
open SmoothBranching.Extensions

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open MeasureTheory SmoothBranching.WideNorm

variable {ι : Type} {l : Filter ι} {p : AF} {q : ι → AF}
variable {d e : Data} {j : ℕ} {m R : ℝ}

lemma fin : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/-! ## Strong algebra -/

lemma wt_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V 3 → F}
    (hf : ContDiff ℝ j f) (w : ℕ) (a : ℝ) :
    wtSq j w (a • f) = ‖a‖ₑ ^ 2 * wtSq j w f := by
  unfold wtSq
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  have he (x) :
      energy j (fun y => (a • f) (scale n • y)) x =
        ‖a‖ₑ ^ 2 * energy j (fun y => f (scale n • y)) x := by
    rw [energy, energy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hc := (scaled_cd hf n).of_le (show (i : ℕ∞ω) ≤ j by exact_mod_cast hij)
    change ‖iteratedFDeriv ℝ i (a • fun y => f (scale n • y)) x‖ₑ ^ 2 = _
    rw [iteratedFDeriv_const_smul_apply hc.contDiffAt, enorm_smul, mul_pow]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (by finiteness), mul_left_comm]

lemma sq_smul (h : ContDiff ℝ ∞ d) (a : ℝ) :
    strongSq j (a • d) = ‖a‖ₑ ^ 2 * strongSq j d := by
  rw [strongSq, strongSq, mul_add, ← wt_smul (show ContDiff ℝ j d.h from h.fst.of_le fin),
    ← wt_smul (show ContDiff ℝ (↑(j - 1 : ℕ)) d.k from h.snd.of_le fin)]
  rfl

lemma sq_neg (h : ContDiff ℝ ∞ d) : strongSq j (-d) = strongSq j d := by
  simpa using sq_smul (j := j) h (-1)

structure FiniteSq (d : Data) : Prop where
  cd : ContDiff ℝ ∞ d
  sq (j : ℕ) : strongSq j d < ⊤

lemma FiniteSq.add (h : FiniteSq d) (g : FiniteSq e) : FiniteSq (d + e) :=
  ⟨h.cd.add g.cd, fun j =>
    (Strong.sq_add (h.cd.of_le fin) (g.cd.of_le fin)).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨h.sq j, g.sq j⟩))⟩

lemma FiniteSq.neg (h : FiniteSq d) : FiniteSq (-d) :=
  ⟨h.cd.neg, fun j => by rw [sq_neg h.cd]; exact h.sq j⟩

lemma FiniteSq.sub (h : FiniteSq d) (g : FiniteSq e) : FiniteSq (d - e) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma finite_compact (hc : ContDiff ℝ ∞ d) (h : ∀ x, R ≤ rad x → d x = 0) :
    FiniteSq d :=
  ⟨hc, fun _ => Strong.compact_finite (hc.of_le fin) h⟩

section
variable {f g : ι → Data}

lemma tends_add {j : ℕ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hf' : Tendsto (fun i => strongSq j (f i)) l (𝓝 0))
    (hg' : Tendsto (fun i => strongSq j (g i)) l (𝓝 0)) :
    Tendsto (fun i => strongSq j (f i + g i)) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => bot_le) (fun i => Strong.sq_add ((hf i).of_le fin) ((hg i).of_le fin))
  simpa only [two_mul, add_zero] using (hf'.add hg').add (hf'.add hg')

structure Moves (l : Filter ι) (f : ι → Data) (d : Data) : Prop where
  center : FiniteSq d
  cd (i : ι) : ContDiff ℝ ∞ (f i)
  tends (j : ℕ) : Tendsto (fun i => strongSq j (f i - d)) l (𝓝 0)

lemma Moves.add (hf : Moves l f d) (hg : Moves l g e) :
    Moves l (fun i => f i + g i) (d + e) where
  center := hf.center.add hg.center
  cd i := (hf.cd i).add (hg.cd i)
  tends j := by
    simp_rw [add_sub_add_comm (f _) _ d e]
    exact tends_add (fun i => (hf.cd i).sub hf.center.cd)
      (fun i => (hg.cd i).sub hg.center.cd) (hf.tends j) (hg.tends j)

lemma Moves.neg (hf : Moves l f d) : Moves l (fun i => -f i) (-d) where
  center := hf.center.neg
  cd i := (hf.cd i).neg
  tends j := by
    refine (hf.tends j).congr (fun i => ?_)
    rw [← neg_sub', sq_neg (d := f i - d) ((hf.cd i).sub hf.center.cd)]

lemma Moves.sub (hf : Moves l f d) (hg : Moves l g e) :
    Moves l (fun i => f i - g i) (d - e) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma moves_smul (hd : FiniteSq d) {a : ι → ℝ} {b : ℝ} (h : Tendsto a l (𝓝 b)) :
    Moves l (fun i => a i • d) (b • d) where
  center := ⟨contDiff_const.smul hd.cd, fun j => by
    rw [sq_smul hd.cd]; exact ENNReal.mul_lt_top (by finiteness) (hd.sq j)⟩
  cd i := contDiff_const.smul hd.cd
  tends j := by
    simp_rw [← sub_smul, sq_smul hd.cd]
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.pow (h.sub_const b).enorm (n := 2))
      (Or.inr (hd.sq j).ne)

lemma moves_compact (hc : ∀ x, TendsCAt ∞ l f d x)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hd : ∀ x, R ≤ rad x → d x = 0)
    (he : ∀ᶠ i in l, ∀ x, R ≤ rad x → f i x = 0) :
    Moves l f d := by
  have hc' := contDiff_iff_contDiffAt.mpr fun x => (hc x).contDiffAt
  refine ⟨finite_compact hc' hd, hf, fun j => Strong.tends_compact (R := R) ?_
    (.of_forall fun i => ((hf i).sub hc').of_le fin) ?_⟩
  · intro x
    rw [← sub_self d]
    exact ((hc x).sub hc'.contDiffAt.tendsCAt).of_le fin
  · exact he.mono fun i hi x hx => sub_eq_zero.mpr ((hi x hx).trans (hd x hx).symm)

end

lemma tends_local [WideAPI] {f : ι → Data}
    (hc : ContDiff ℝ ∞ d) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (ht : ∀ j, Tendsto (fun i => wideSq j (f i - d)) l (𝓝 0))
    (x : V 3) : TendsCAt ∞ l f d x :=
  .infty fun _ => WideAPI.tends (fun _ => (hc.of_le fin).contDiffAt.tendsCAt)
    (.of_forall fun i => ((hf i).sub hc).of_le fin) (ht _) x

lemma Moves.local' [WideAPI] {f : ι → Data} (h : Moves l f d) (x : V 3) :
    TendsCAt ∞ l f d x :=
  tends_local h.center.cd h.cd
    (fun j => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.tends j)
      (fun _ => bot_le) (fun _ => Strong.wide_le _)) x

/-! ## Cutoff -/

def w (x : V 3) : ℝ := (rad x)⁻¹ * Real.smoothTransition (rad x - 1)

lemma cd_w : ContDiff ℝ ∞ w := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · have h : rad x < 1 := by simp [hx]
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    refine ((continuous_rad.tendsto x).eventually (ge_mem_nhds h)).mono fun y hy => ?_
    rw [w, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy), mul_zero]
  · have h := contDiffAt_rad (k := ∞) hx
    exact (h.inv (by simpa)).mul (Real.smoothTransition.contDiff.contDiffAt.comp x
      (h.sub contDiffAt_const))

lemma w_eq {x} (hx : 2 ≤ rad x) : w x = (rad x)⁻¹ := by
  rw [w, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma linear_eq (m) (x) :
    linear m x = ((1 + 2 * m * w x) • 1, 0) := by
  rw [linear, w, div_eq_mul_inv, mul_assoc (2 * m)]

lemma cd_linear : ContDiff ℝ ∞ (Function.uncurry linear) := by
  change ContDiff ℝ ∞ (fun z : ℝ × V 3 => linear z.1 z.2)
  simp only [linear_eq]
  exact ((contDiff_const.add ((contDiff_const.mul contDiff_fst).mul
    (cd_w.comp contDiff_snd))).smul contDiff_const).prodMk contDiff_const

lemma linear_cd (m) : ContDiff ℝ ∞ (linear m) :=
  cd_linear.comp (contDiff_const.prodMk contDiff_id)

lemma cd_rem (p : AF) : ContDiff ℝ ∞ p.rem :=
  p.vac.cd.sub (linear_cd _)

lemma rem_finite (p : AF) : FiniteSq p.rem := ⟨cd_rem p, p.finite⟩

lemma finite_of_eq (p : AF) (hd : d.SmoothVac) (he : ∀ x, R ≤ rad x → d x = p.d x) :
    ∀ j, strongSq j (d - linear p.m) < ⊤ := by
  have h : FiniteSq (d - p.d) := finite_compact (hd.cd.sub p.vac.cd)
    (fun x hx => sub_eq_zero.mpr (he x hx))
  rw [← sub_add_sub_cancel d p.d]
  exact (h.add (rem_finite p)).sq

/-! ## Neighborhoods -/

lemma trans (x : AF) : ∀ s ∈ around x, ∀ᶠ y in around x, s ∈ around y := by
  -- View "eventually y, eventually z" as one filter to reuse norm convergence of sums.
  let L : Filter (AF × AF) := (around x).bind fun y => map (y, ·) (around y)
  suffices H : Tendsto Prod.snd L (around x) from fun _ hs => mem_bind'.mp (show _ ∈ L from H hs)
  have mem {s} : s ∈ L ↔ ∀ᶠ y in around x, ∀ᶠ z in around y, (y, z) ∈ s := mem_bind'
  have fst : Tendsto Prod.fst L (around x) := by
    intro s hs
    apply mem.mpr
    exact (eventually_mem_set.mpr hs).mono fun y hy => .of_forall fun _ => hy
  have at' (y) := around_iff.mp (tendsto_id (x := around y))
  rw [around_iff]
  constructor
  · intro s hs
    apply mem.mpr
    exact ((at' x).1.eventually (eventually_eventually_nhds.mpr hs)).mono fun y hy => (at' y).1 hy
  · intro j
    have g : Tendsto (fun z => strongSq j (z.2.rem - z.1.rem)) L (𝓝 0) := by
      intro s hs
      apply mem.mpr
      exact .of_forall fun y => (at' y).2 j hs
    have h := tends_add (f := fun z : AF × AF => z.2.rem - z.1.rem)
      (g := fun z => z.1.rem - x.rem)
      (fun _ => (cd_rem _).sub (cd_rem _)) (fun _ => (cd_rem _).sub (cd_rem _)) g
      ((around_iff.mp fst).2 j)
    simpa only [sub_add_sub_cancel] using h

lemma nhds_eq (p : AF) : 𝓝 p = around p := by
  refine TopologicalSpace.nhds_mkOfNhds around p (fun x => ?_) trans
  change pure x ≤ around x
  rw [← tendsto_id', around_iff]
  simp [Tendsto, Strong.sq_zero]

lemma ball {p : AF} {s : Set AF} : s ∈ 𝓝 p → ∃ j, ∃ δ : ℝ, 0 < δ ∧ ∃ ε > 0,
    ∀ d : Data, d.SmoothVac → ∀ m, (∀ k, strongSq k (d - linear m) < ⊤) →
      |m - p.m| < δ → strongSq j ((d - linear m) - p.rem) < ε →
      ∃ q ∈ s, q.d = d ∧ q.m = m := by
  rw [nhds_eq, around, mem_inf_iff]
  rintro ⟨t, ⟨u, hu, ht⟩, v, hv, rfl⟩
  have hu' : u ∩ Ioi 0 ∈ 𝓝 p.m := inter_mem hu (Ioi_mem_nhds p.pos)
  obtain ⟨δ, hδ, hu⟩ := Metric.mem_nhds_iff.mp hu'
  let f j (q : AF) := strongSq j (q.rem - p.rem)
  have hm : Antitone (fun j => comap (f j) (𝓝 0)) := by
    intro j k hj s hs
    obtain ⟨ε, hε, h⟩ := (ENNReal.nhds_zero_basis.comap (f j)).mem_iff.mp hs
    exact ⟨Iio ε, Iio_mem_nhds hε, fun q hq => h (show f j q < ε from
      lt_of_le_of_lt (Strong.sq_mono hj _) hq)⟩
  obtain ⟨j, hv⟩ := (mem_iInf_of_directed hm.directed_ge _).mp hv
  obtain ⟨ε, hε, h⟩ := (ENNReal.nhds_zero_basis.comap (f j)).mem_iff.mp hv
  refine ⟨j, δ, hδ, ε, hε, fun d hd m hf hm he => ?_⟩
  obtain ⟨hm, hp⟩ := hu (Metric.mem_ball.mpr (show dist m p.m < δ from hm))
  exact ⟨⟨m, d, hd, hp, hf⟩, ⟨ht hm, h he⟩, rfl, rfl⟩

/-! ## Fine inclusion -/

lemma symbol_le {δ : ℝ} (hc : ContDiff ℝ ∞ d) (h : Symbol j d δ) :
    strongSq j d ≤ decayBound j 3 δ + decayBound (j - 1) 5 δ := by
  have hδ : 0 ≤ δ := by
    refine le_trans ?_ (h j le_rfl 0).1
    rw [rad_zero]
    positivity
  exact add_le_add (wtSq_decay_real hδ (hc.fst.of_le fin) (fun i hi x => (h i hi x).1)
      (by norm_num [decayRate]))
    (wtSq_decay_real hδ (hc.snd.of_le fin)
      (fun i hi x => (h i (hi.trans (Nat.sub_le ..)) x).2) (by norm_num [decayRate]))

lemma finite_symbol (hc : ContDiff ℝ ∞ d) (h : ∀ j, ∃ C, Symbol j d C) :
    FiniteSq d :=
  ⟨hc, fun j => (symbol_le hc (h j).choose_spec).trans_lt
    (ENNReal.add_lt_top.mpr ⟨bound_finite .., bound_finite ..⟩)⟩

lemma small_symbol (j : ℕ) {ε : ENNReal} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d, ContDiff ℝ ∞ d → Symbol j d δ → strongSq j d < ε := by
  have t := (tendsto_bound j 3).add (tendsto_bound (j - 1) 5)
  rw [add_zero] at t
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδ'⟩ := (hp.and (t.eventually (gt_mem_nhds hε))).exists
  exact ⟨δ, hδ, fun _ hc h => (symbol_le hc h).trans_lt hδ'⟩

lemma tendsto_of_symbol (hm : Tendsto (fun i => (q i).m) l (𝓝 p.m))
    (h : ∀ j ε, 0 < ε → ∀ᶠ i in l, Symbol j ((q i).rem - p.rem) ε) :
    Tendsto q l (𝓝 p) := by
  rw [nhds_eq, around_iff]
  refine ⟨hm, fun j => tendsto_order.2 ⟨fun _ hx => False.elim ((not_lt_of_ge bot_le) hx),
    fun ε hε => ?_⟩⟩
  obtain ⟨δ, hδ, ht⟩ := small_symbol j hε
  exact (h j δ hδ).mono fun i hi => ht _ ((cd_rem _).sub (cd_rem _)) hi

lemma upgrade {a C : ℝ} (ha : 0 ≤ a) {f : V 3 → ℝ}
    (hc : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (h : ∀ x, R ≤ rad x → rad x ^ a * f x ≤ C) :
    ∃ B, ∀ x, (1 + rad x) ^ a * f x ≤ B := by
  have ht : Continuous (fun x => (1 + rad x) ^ a * f x) :=
    ((continuous_const.add continuous_rad).rpow_const fun _ => Or.inr ha).mul hc
  obtain ⟨b, hb⟩ := (isCompact_rad_le (max R 1)).bddAbove_image ht.continuousOn
  refine ⟨max b (2 ^ a * C), fun x => ?_⟩
  rcases le_total (rad x) (max R 1) with hx|hx
  · exact (hb (mem_image_of_mem _ hx)).trans (le_max_left ..)
  · refine le_trans ?_ (le_max_right ..)
    obtain ⟨hr, hx⟩ := max_le_iff.mp hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x hr) (Real.rpow_nonneg (by norm_num) _))
    rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (rad_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by linarith) (by linarith) ha) (hp x)

lemma downgrade {x : V 3} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (1 + rad x) ^ a * b ≤ c) : rad x ^ a * b ≤ c :=
  le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (rad_nonneg _) (by linarith) ha) hb) h

lemma of_each (h : ∀ i : ℕ, ∃ A B : ℝ,
    (∀ x, (1 + rad x) ^ (1.6 + (i : ℝ)) * ‖iteratedFDeriv ℝ i d.h x‖ ≤ A) ∧
    (∀ x, (1 + rad x) ^ (2.6 + (i : ℝ)) * ‖iteratedFDeriv ℝ i d.k x‖ ≤ B)) :
    ∀ j, ∃ C, Symbol j d C := by
  choose A B hA hB using h
  intro j
  obtain ⟨C, hC⟩ := ((finite_Iic j).image (fun i => max (A i) (B i))).bddAbove
  refine ⟨C, fun i hi x => ?_⟩
  have h' : max (A i) (B i) ≤ C := hC (mem_image_of_mem _ hi)
  exact ⟨(hA i x).trans ((le_max_left ..).trans h'), (hB i x).trans ((le_max_right ..).trans h')⟩

lemma h_far (d : Data) (m) (j) {x} (hx : 2 < rad x) :
    iteratedFDeriv ℝ j (fun y => d.h y - (1 + 2 * m / rad y) • 1) x =
      iteratedFDeriv ℝ j (d - linear m).h x := by
  refine (EventuallyEq.iteratedFDeriv ℝ ?_ j).eq_of_nhds
  exact ((continuous_rad.tendsto x).eventually (le_mem_nhds hx)).mono fun y hy => by
    simp [Data.h, linear_eq, w_eq hy, div_eq_mul_inv]

lemma k_far (d : Data) (m) : d.k = (d - linear m).k := by
  funext x; simp [Data.k, linear]

lemma fine_symbol (hc : ContDiff ℝ ∞ d) :
    d.Fine m ↔ ∀ j, ∃ C, Symbol j (d - linear m) C := by
  constructor
  · intro h
    apply of_each
    intro i
    obtain ⟨C, R, h⟩ := h i
    have hh : ContDiff ℝ ∞ (d - linear m).h := (hc.sub (linear_cd _)).fst
    have hk : ContDiff ℝ ∞ (d - linear m).k := (hc.sub (linear_cd _)).snd
    rw [k_far d m] at h
    obtain ⟨B, hB⟩ := upgrade (a := 2.6 + i) (by positivity)
      (hk.continuous_iteratedFDeriv (fin (j := i))).norm (fun _ => norm_nonneg _)
      (fun x hx => (h x hx).2)
    have h' := upgrade (a := 1.6 + i) (by positivity)
      (hh.continuous_iteratedFDeriv (fin (j := i))).norm (fun _ => norm_nonneg _)
      (C := C) (R := max R 3)
    refine (h' ?_).imp fun A hA => ⟨B, hA, hB⟩
    intro x hx
    obtain ⟨hr, hx⟩ := max_le_iff.mp hx
    rw [← h_far _ _ _ (lt_of_lt_of_le (by norm_num) hx)]
    exact (h x hr).1
  · intro h i
    obtain ⟨C, h⟩ := h i
    refine ⟨C, 3, fun x hx => ?_⟩
    rw [h_far _ _ _ (lt_of_lt_of_le (by norm_num) hx), k_far d m]
    exact ⟨downgrade (by positivity) (norm_nonneg _) (h i le_rfl x).1,
      downgrade (by positivity) (norm_nonneg _) (h i le_rfl x).2⟩

lemma fine_finite (hd : d.SmoothVac) (hf : d.Fine m) :
    ∀ j, strongSq j (d - linear m) < ⊤ :=
  (finite_symbol (d := _ - _) (hd.cd.sub (linear_cd _)) ((fine_symbol hd.cd).mp hf)).sq

lemma fine_ball {p : AF} {s : Set AF} : s ∈ 𝓝 p → ∃ j, ∃ δ : ℝ, 0 < δ ∧ ∃ ε > 0,
    ∀ d : Data, d.SmoothVac → ∀ m, d.Fine m →
      |m - p.m| < δ → Symbol j ((d - linear m) - p.rem) ε →
      ∃ q ∈ s, q.d = d ∧ q.m = m := by
  intro hs
  obtain ⟨j, δ, hδ, ε, hε, h⟩ := ball hs
  obtain ⟨b, hb, hb'⟩ := small_symbol j hε
  exact ⟨j, δ, hδ, b, hb, fun d hd m hf hm he =>
    h _ hd _ (fine_finite hd hf) hm (hb' _
      ((hd.cd.sub (linear_cd _)).sub (cd_rem p)) he)⟩

/-! ## The polynomial correction -/

def mode (a b c : ℝ) : Data := fun x =>
  (((w x)^2 * (a + b * w x + c * (w x)^2)) • 1, 0)

lemma mode_cd (a b c) : ContDiff ℝ ∞ (mode a b c) :=
  (((cd_w.pow _).mul ((contDiff_const.add (contDiff_const.mul cd_w)).add
    (contDiff_const.mul (cd_w.pow _)))).smul contDiff_const).prodMk contDiff_const

lemma mode_symbol (a b c) : ∀ j, ∃ C, Symbol j (mode a b c) C := by
  intro j
  let p (t : ℝ) (y : V 3) : Mat 3 3 :=
    ((rad y)⁻¹^2 * (a + b * (t * (rad y)⁻¹) + c * (t * (rad y)⁻¹)^2)) • 1
  have hp (z : ℝ × V 3) (hz : z.2 ≠ 0) :
      ContDiffAt ℝ j (Function.uncurry p) z := by
    have f : ContDiffAt ℝ j (fun z : ℝ × V 3 => (rad z.2)⁻¹) z :=
      ((contDiffAt_rad hz).comp z contDiffAt_snd).inv (by simpa)
    have g := contDiffAt_fst.mul f
    exact ((f.pow _).mul ((contDiffAt_const.add (contDiffAt_const.mul g)).add
      (contDiffAt_const.mul (g.pow _)))).smul contDiffAt_const
  have ht (s : ℝ) (y : V 3) (hs : 0 < s) (hy : 2 < rad (s • y)) :
      s ^ 2 • (mode a b c).h (s • y) = p s⁻¹ y := by
    simp only [mode, Data.h, w_eq hy.le, p, smul_smul]
    rw [rad_smul, abs_of_pos hs, mul_inv]
    congr 1
    rw [mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_mul]
  obtain ⟨B, h⟩ := decay_all (f := (mode a b c).h) 2
    ((mode_cd ..).fst.of_le fin) hp ht
  refine ⟨max B 0, fun i hi x => ⟨le_trans ?_ ((h i hi x).trans (le_max_left ..)), ?_⟩⟩
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (rad_nonneg _))
    push_cast
    linarith
  · rw [show (mode a b c).k = 0 from rfl]
    simp

lemma mode_split (a b c : ℝ) :
    mode a b c = a • mode 1 0 0 + b • mode 0 1 0 + c • mode 0 0 1 := by
  funext x
  apply Prod.ext
  · simp [mode, smul_smul, ← add_smul]
    ring
  · simp [mode]

def poly (m : ℝ) := mode (6 * (m / 2)^2) (4 * (m / 2)^3) ((m / 2)^4)

lemma poly_eq (m) : (linear m + poly m).StaticEnd m 2 := by
  intro x hx
  apply Prod.ext
  · simp [linear_eq, poly, mode, w_eq hx, ← add_smul, Data.schwarzschild]
    ring
  · simp [linear_eq, poly, mode, Data.schwarzschild]

lemma static_fine (h : d.StaticEnd m R) : d.Fine m := by
  have hc : ContDiff ℝ ∞ (linear m + poly m) := (linear_cd m).add (mode_cd ..)
  have hf : (linear m + poly m).Fine m := by
    rw [fine_symbol hc, add_sub_cancel_left]
    exact mode_symbol _ _ _
  exact hf.congr (R := max R 2) fun x hx =>
    (h x (le_of_max_le_left hx)).trans (poly_eq m x (le_of_max_le_right hx)).symm

lemma poly_split (m) : poly m =
    (6 * (m / 2)^2) • mode 1 0 0 + (4 * (m / 2)^3) • mode 0 1 0 +
      ((m / 2)^4) • mode 0 0 1 := mode_split ..

lemma poly_moves {a : ι → ℝ} (h : Tendsto a l (𝓝 m)) :
    Moves l (fun i => poly (a i)) (poly m) := by
  have hm (a b c) := finite_symbol (mode_cd a b c) (mode_symbol _ _ _)
  simp only [poly_split]
  have t := h.div_const 2
  exact ((moves_smul (hm ..) ((t.pow 2).const_mul _)).add
    (moves_smul (hm ..) ((t.pow 3).const_mul _))).add (moves_smul (hm ..) (t.pow 4))

/-! ## Transition to Strong -/

def corr (m : ℝ) := Strong.model m 0 - linear m

variable [Static.API] [SecondAPI]

lemma model_cd (hm : 0 < m) : ContDiff ℝ ∞ (Strong.model m 0) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    Strong.cd_model contDiffAt_const contDiffAt_const contDiffAt_id hm

lemma corr_tends {a : ι → ℝ} (h : Tendsto a l (𝓝 m)) (hm : 0 < m) (x : V 3) :
    TendsCAt ∞ l (fun i => corr (a i)) (corr m) x := by
  have hc : ContDiffAt ℝ ∞ (Function.uncurry corr) (m, x) :=
    (Strong.cd_model contDiffAt_fst contDiffAt_const contDiffAt_snd hm).sub cd_linear.contDiffAt
  exact ((tendsCAt_const h).prodMk tendsCAt_id).andThen hc.tendsCAt

variable [WideAPI]

lemma corr_moves {a : ι → ℝ} (h : Tendsto a l (𝓝 m)) (hm : 0 < m) (ha : ∀ i, 0 < a i) :
    Moves l (fun i => corr (a i)) (corr m) := by
  have hp := poly_moves h
  suffices H : Moves l (fun i => corr (a i) - poly (a i)) (corr m - poly m) by
    simpa only [sub_add_cancel] using H.add hp
  let R := max 2 (3 * (m + 1))
  have he (b) (hb : 0 < b) (hm : b ≤ m + 1) (x) (hx : R ≤ rad x) :
      (corr b - poly b) x = 0 := by
    rw [corr, sub_sub, Pi.sub_apply, poly_eq b x (le_of_max_le_left hx)]
    exact sub_eq_zero.mpr (Strong.rest hb
      ((mul_le_mul_of_nonneg_left hm (by norm_num)).trans (le_of_max_le_right hx)))
  exact moves_compact (fun x => (corr_tends h hm x).sub (hp.local' x))
    (fun i => ((model_cd (ha i)).sub (linear_cd _)).sub (hp.cd i))
    (he m hm (lt_add_one m).le)
    ((h.eventually (ge_mem_nhds (lt_add_one m))).mono fun i hi => he _ (ha i) hi)

lemma corr_finite (hm : 0 < m) : FiniteSq (corr m) :=
  (corr_moves (l := pure ()) tendsto_const_nhds hm (fun _ => hm)).center

def rest (p : AF) := p.d - Strong.model p.m 0

omit [Static.API] [SecondAPI] [WideAPI] in
lemma shift (p : AF) : p.rem - corr p.m = rest p := sub_sub_sub_cancel_right ..

lemma rest_finite (p : AF) : FiniteSq (rest p) := by
  rw [← shift]
  exact (rem_finite p).sub (corr_finite p.pos)

lemma strong (p : AF) (j) : Strong j p.m 0 p.d :=
  ⟨p.vac, p.pos, (rest_finite p).sq j⟩

lemma finite_of_strong (hd : ∀ j, Strong j m 0 d) : ∀ j, strongSq j (d - linear m) < ⊤ := by
  have h : FiniteSq (d - Strong.model m 0) :=
    ⟨(hd 0).cd.sub (model_cd (hd 0).pos), fun j => (hd j).finite⟩
  rw [← sub_add_sub_cancel d (Strong.model m 0)]
  exact (h.add (corr_finite (hd 0).pos)).sq

lemma tendsto_strong :
    Tendsto q l (𝓝 p) ↔ Tendsto (fun i => (q i).m) l (𝓝 p.m) ∧
      ∀ j, Tendsto (fun i => strongSq j (rest (q i) - rest p)) l (𝓝 0) := by
  rw [nhds_eq, around_iff]
  refine and_congr_right fun hm => ?_
  have hc := corr_moves hm p.pos (fun _ => (q _).pos)
  constructor
  · intro ht
    have h : Moves l (fun i => (q i).rem) p.rem := ⟨rem_finite p, fun _ => cd_rem _, ht⟩
    have h := h.sub hc
    simp only [shift] at h
    exact h.tends
  · intro ht
    have h : Moves l (fun i => rest (q i)) (rest p) :=
      ⟨rest_finite p, fun _ => (rest_finite _).cd, ht⟩
    have h := h.add hc
    simp only [← shift, sub_add_cancel] at h
    exact h.tends

theorem isOpen_strong {j : ℕ} {s} (hs : StrongOpen j s) :
    IsOpen {p : AF | (p.m, 0, p.d) ∈ s} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨ε, hε, hs⟩ := hs.isOpen p.m 0 p.d hp
  obtain ⟨hm, h⟩ := tendsto_strong.mp (show Tendsto id (𝓝 p) (𝓝 p) from tendsto_id)
  have hm' : Tendsto (fun q => (q.m, 0)) (𝓝 p) (𝓝 (p.m, (0 : V 3))) :=
    hm.prodMk_nhds tendsto_const_nhds
  exact ((hm'.eventually (Metric.eball_mem_nhds _ hε)).and
      ((h j).eventually (gt_mem_nhds hε))).mono fun q hq =>
    hs q.m 0 q.d (strong q _) hq.1 hq.2

/-! ## Transition to Wide -/

lemma wide (p : AF) (j) : Wide j p.d :=
  Strong.wide (strong p j)

lemma tendsto_wide (h : Tendsto q l (𝓝 p)) (j) :
    Tendsto (fun i => wideSq j ((q i).d - p.d)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ hx => False.elim ((not_lt_of_ge bot_le) hx), fun ε hε => ?_⟩
  obtain ⟨v, hv, hp, hv'⟩ := Strong.wide_small (x := (p.m, 0, p.d)) (strong p j) hε
  have hs : ∀ᶠ y in 𝓝 p, (y.m, 0, y.d) ∈ v := (isOpen_strong hv).mem_nhds hp
  exact (h.eventually hs).mono fun i hi => (hv' _ hi).2

lemma tendsC (h : Tendsto q l (𝓝 p)) :
    ∀ x, TendsCAt ∞ l (fun i => (q i).d) p.d x :=
  tends_local p.vac.cd (fun _ => (q _).vac.cd) (tendsto_wide h)

lemma metric_lower (p : AF) {c : ℝ} (hc : c < 1) :
    ∀ᶠ q in 𝓝 p, ∀ x v, c * bil (p.d.h x) v v ≤ bil (q.d.h x) v v := by
  obtain ⟨δ, hδ, hp⟩ := WideAPI.complete le_rfl (wide p 4)
  have hc' := sub_pos.mpr hc
  have hε := div_pos (mul_pos hc' hδ) (by norm_num : (0 : ℝ) < 9)
  obtain ⟨r, hr, h⟩ := WideAPI.close 0 hε
  refine ((tendsto_wide (tendsto_id (x := 𝓝 p)) 4).eventually
    (gt_mem_nhds hr)).mono fun q hq x v => ?_
  have hx := h (q.d - p.d) ((q.vac.cd.sub p.vac.cd).of_le fin) hq 0 le_rfl x
  rw [norm_iteratedFDeriv_zero] at hx
  have hx' : ‖q.d.h x - p.d.h x‖ < (1 - c) * δ / 9 :=
    lt_of_le_of_lt (le_max_left ..) hx
  have hle : -(bil (q.d.h x) v v - bil (p.d.h x) v v) ≤ (1 - c) * bil (p.d.h x) v v := by
    rw [← sub_bil]
    refine (neg_le_abs _).trans ((abs_bil_le ..).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp x v) hc'.le)
    rw [← rad_sq, sq (rad v), ← mul_assoc (1 - c), ← mul_assoc _ (rad v)]
    have := rad_nonneg v
    gcongr ?_ * ?_ * ?_
    · push_cast
      linarith only [hx']
    · exact norm_le_rad _
    · exact norm_le_rad _
  linarith only [hle]

/-! ## ADM and compact modifications -/

variable [PositiveAPI]

lemma adm (p : AF) : p.d.HasADM (tx p.m 0) :=
  PositiveAPI.rest le_rfl (strong p 100)

lemma m_eq {p q : AF} (he : ∀ x, R ≤ rad x → p.d x = q.d x) : p.m = q.m :=
  congrFun (tendsto_nhds_unique (adm p)
    (adm ⟨q.m, p.d, p.vac, q.pos, finite_of_eq q p.vac he⟩)) 0

lemma tendsto_of_eq {q' : ι → AF} {p' : AF} (h : Tendsto q l (𝓝 p))
    (hc : ∀ x, TendsCAt ∞ l (fun i => (q' i).d) p'.d x)
    (he : ∀ᶠ i in l, ∀ x, R ≤ rad x → (q' i).d x = (q i).d x) :
    Tendsto q' l (𝓝 p') := by
  rcases l.eq_or_neBot with rfl|hl
  · exact tendsto_bot
  have hp (x) (hx : R ≤ rad x) : p'.d x = p.d x :=
    tendsto_nhds_unique_of_eventuallyEq ((hc x).tendsto_apply tendsto_const_nhds)
      ((tendsC h x).tendsto_apply tendsto_const_nhds) (he.mono fun _ hi => hi x hx)
  have diff : Moves l (fun i => (q' i).d - (q i).d) (p'.d - p.d) :=
    moves_compact (fun x => (hc x).sub (tendsC h x))
      (fun i => (q' i).vac.cd.sub (q i).vac.cd) (fun x hx => sub_eq_zero.mpr (hp x hx))
      (he.mono fun i hi x hx => sub_eq_zero.mpr (hi x hx))
  rw [nhds_eq, around_iff] at h ⊢
  have base : Moves l (fun i => (q i).rem) p.rem :=
    ⟨rem_finite p, fun _ => cd_rem _, h.2⟩
  rw [m_eq hp]
  refine ⟨h.1.congr' (he.mono fun i hi => (m_eq hi).symm), fun j =>
    ((diff.add base).tends j).congr' (he.mono fun i hi => ?_)⟩
  simp only [rem, sub_add_sub_cancel, m_eq hi, m_eq hp]

lemma unique_m (p : AF) {m : ℝ} :
    (∀ j, strongSq j (p.d - linear m) < ⊤) → m = p.m := by
  intro h
  -- Positive candidates are unique by the ADM integral. A nonpositive
  -- candidate reflects about p.m to another positive candidate.
  have un (b : ℝ) (hb : 0 < b) (hf : ∀ j, strongSq j (p.d - linear b) < ⊤) : b = p.m :=
    congrFun (tendsto_nhds_unique (adm ⟨b, p.d, p.vac, hb, hf⟩) (adm p)) 0
  rcases lt_or_ge 0 m with hp|hp
  · exact un m hp h
  have hf : FiniteSq (p.d - linear m) := ⟨p.vac.cd.sub (linear_cd _), h⟩
  have he : linear (p.m + p.m - m) = linear p.m + linear p.m - linear m := by
    funext x
    apply Prod.ext
    · simp [linear_eq, ← add_smul, ← sub_smul]
      ring
    · simp [linear_eq]
  have hr : p.m + p.m - m = p.m := by
    apply un _ (by linarith [p.pos])
    rw [he, show p.d - (linear p.m + linear p.m - linear m) =
      p.rem + p.rem - (p.d - linear m) by unfold rem; abel]
    exact (((rem_finite p).add (rem_finite p)).sub hf).sq
  linarith only [hr]

public theorem api : API where
  nhds_eq := nhds_eq
  adm := adm
  metric_lower := metric_lower
  tendsC := tendsC
  finite_of_eq p := finite_of_eq p
  tendsto_of_eq := tendsto_of_eq
  static_fine := static_fine
  fine_symbol hd := fine_symbol hd.cd
  fine_finite := fine_finite
  ball := ball
  fine_ball := fine_ball
  unique_m := unique_m
  tendsto_of_symbol := tendsto_of_symbol
  strong := strong
  finite_of_strong := finite_of_strong
  tendsto_strong := tendsto_strong
  wide := wide
  tendsto_wide := tendsto_wide
  m_eq := m_eq
  isOpen_strong := isOpen_strong

end AF.Build

/-!
# Change of scale on Smooth AF

Each dyadic piece in the rescaled absolute coordinates can be paid
for by pieces in a fixed-width window in the old coordinates. Here
we use pointwise estimates on dyadic pieces (allowing a fixed loss of
derivatives). The exact model scales without any error.
-/

namespace AF

open MeasureTheory SmoothBranching.WideNorm
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

variable {a : ℝ} {n m : ℕ}

/-! ## Bounded dyadic overlap -/

def window (N n : ℕ) := Finset.Icc (n - N) (n + N)

lemma window_symm (N n m) : m ∈ window N n ↔ n ∈ window N m := by
  simp only [window, Finset.mem_Icc]
  omega

lemma window_card (N n) : (window N n).card ≤ 2 * N + 1 := by
  rw [window, Nat.card_Icc]; omega

def chunk (N : ℕ) (f : ℕ → ENNReal) (n : ℕ) : ENNReal :=
  ∑' m, if m ∈ window N n then f m else 0

lemma part_le_chunk (N : ℕ) (f : ℕ → ENNReal) (h : m ∈ window N n) :
    f m ≤ chunk N f n :=
  le_trans (le_of_eq (ite_eq_left h).symm)
    (ENNReal.le_tsum (f := fun i => if i ∈ window N n then f i else 0) m)

lemma chunk_le (N : ℕ) (f : ℕ → ENNReal) :
    ∑' n, chunk N f n ≤ ↑(2 * N + 1 : ℕ) * ∑' m, f m := by
  unfold chunk
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [tsum_eq_sum (s := window N m) (fun n hn => ite_eq_right (mt (window_symm ..).mp hn))]
  refine le_trans (Finset.sum_le_sum (g := fun _ => f m)
    (fun n hn => le_of_eq (ite_eq_left ((window_symm ..).mp hn)))) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr (window_card ..)) _

lemma index_le {N} (h : scale m ≤ 2 ^ N * scale n) : m ≤ n + (N + 1) := by
  have hs (k) : scale k = 2 ^ (k - 1) := by cases k <;> simp [scale]
  rw [hs, hs, ← pow_add, pow_le_pow_iff_right₀ (by norm_num)] at h
  omega

lemma overlap (ha : 0 < a) :
    ∃ N : ℕ, ∃ B : ℝ, 1 ≤ B ∧
      ∀ (n : ℕ) (x : V 3), x ∈ zone n →
        let r := rad ((a * scale n) • x)
        let t := max 1 (r/2)
        scale n ≤ B * t ∧ a * scale n ≤ B * t ∧
        ∀ m, r/2 ≤ scale m → scale m ≤ 2 * (1 + r) → m ∈ window N n := by
  let K := max a 4
  let B := max (K / a) (max K (2 + 4 * a))
  have hk : K ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hb : 1 ≤ B := le_trans (le_trans (by norm_num) (le_max_right a 4)) hk
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  refine ⟨N + 1, B, hb, ?_⟩
  intro n x hx r t
  have ht : 1 ≤ t := le_max_left ..
  have hp := mul_pos ha (scale_pos n)
  have he : r = (a * scale n) * rad x := by
    rw [show r = _ from rad_smul _ _, abs_of_pos hp]
  have h : a * scale n ≤ K * t := by
    by_cases hn : n = 0
    · rw [hn, scale]
      exact mul_le_mul (le_max_left ..) ht zero_le_one (ha.le.trans (le_max_left ..))
    · have hy : 1/2 ≤ rad x := by cases n; contradiction; exact hx.1.le
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right a 4)
        (zero_le_one.trans ht))
      linarith only [he, mul_le_mul_of_nonneg_left hy hp.le,
        show r/2 ≤ t from le_max_right ..]
  have hn : scale n ≤ B * t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left (K/a) _)
      (zero_le_one.trans ht))
    rw [div_mul_eq_mul_div, le_div_iff₀' ha]
    exact h
  refine ⟨hn, h.trans (mul_le_mul_of_nonneg_right hk (zero_le_one.trans ht)), ?_⟩
  intro m hl hu
  rw [window, Finset.mem_Icc, Nat.sub_le_iff_le_add]
  refine ⟨index_le (hn.trans (mul_le_mul hN.le (max_le (scale_one_le _) hl)
    (zero_le_one.trans ht) (by positivity))), index_le (hu.trans ?_)⟩
  have hB : 2 + 4 * a ≤ B := (le_max_right ..).trans (le_max_right ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hB.trans hN.le) (scale_pos n).le)
  linarith only [he, scale_one_le n, mul_le_mul_of_nonneg_left (rad_lt hx).le hp.le]

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma wt_le {s u B t : ℝ} (hs : s ≤ B * t) (hu : u ≤ B * t) (hb : 1 ≤ B)
    {i j : ℕ} (hi : i ≤ j) (w : ℕ) :
    ENNReal.ofReal s ^ w * ENNReal.ofReal u ^ (i * 2) ≤
      ENNReal.ofReal B ^ (w + j * 2) * ENNReal.ofReal t ^ (w + i * 2) := by
  refine le_trans (mul_le_mul'
    (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hs) _)
    (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hu) _)) ?_
  rw [← pow_add, ENNReal.ofReal_mul (zero_le_one.trans hb), mul_pow]
  exact mul_le_mul_left (pow_le_pow_right₀ (by simpa) (by omega)) _

lemma rescale_D {f : V 3 → F} (hf : ContDiff ℝ ∞ f) (ha : 0 < a) (n i) (x) :
    ‖iteratedFDeriv ℝ i (scaled n (fun y => f (a • y))) x‖ₑ ^ 2 =
      ENNReal.ofReal (a * scale n) ^ (i * 2) *
        ‖iteratedFDeriv ℝ i f ((a * scale n) • x)‖ₑ ^ 2 := by
  unfold scaled
  simp only [smul_smul]
  rw [iteratedFDeriv_comp_const_smul _ (hf.of_le Build.fin), enorm_smul, enorm_pow,
    Real.enorm_of_nonneg (mul_pos ha (scale_pos n)).le, mul_pow, pow_mul]

lemma energy_bound (ha : 0 < a) (j w : ℕ) :
    ∃ N : ℕ, ∃ K : ENNReal, K < ⊤ ∧
      ∀ f : V 3 → F, ContDiff ℝ ∞ f → ∀ n x, x ∈ zone n →
        ENNReal.ofReal (scale n) ^ w * energy j (scaled n (fun y => f (a • y))) x ≤
          K * chunk N (part (j + 3) w f) n := by
  obtain ⟨N, B, hb, h⟩ := overlap ha
  let C := ENNReal.ofReal B ^ (w + j * 2)
  have := embed_finite
  refine ⟨N, ↑(j + 1 : ℕ) * (C * embedConst), by unfold C; finiteness, ?_⟩
  intro f hf n x hx
  obtain ⟨hs, hu, hwin⟩ := h n x hx
  rw [mul_assoc, ← nsmul_eq_mul,
    ← Finset.card_range (j + 1), ← Finset.sum_const, energy, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hij : i ≤ j := by simpa using hi
  obtain ⟨m, hl, hr, hm⟩ := local_eval (hf.of_le Build.fin)
    (Nat.add_le_add_right hij 3) w ((a * scale n) • x)
  rw [rescale_D hf ha, ← mul_assoc]
  refine le_trans (mul_le_mul_left (wt_le hs hu hb hij w) _) ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_right (le_trans hm (mul_le_mul_right
    (part_le_chunk _ _ (hwin m hl hr)) _)) _

lemma wt_rescale (ha : 0 < a) (j w : ℕ) :
    ∃ K : ENNReal, K < ⊤ ∧ ∀ f : V 3 → F, ContDiff ℝ ∞ f →
      wtSq j w (fun x => f (a • x)) ≤ K * wtSq (j + 3) w f := by
  obtain ⟨N, K, hk, h⟩ := energy_bound (F := F) ha j w
  let V₀ := volume {x : V 3 | rad x ≤ 2}
  have : V₀ < ⊤ := (isCompact_rad_le _).measure_lt_top
  refine ⟨V₀ * K * ↑(2 * N + 1 : ℕ), by finiteness, fun f hf => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (chunk_le _ (part (j + 3) w f)) _)
  rw [wtSq, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine le_trans (setLIntegral_mono' (zone_open n).measurableSet (h f hf n)) ?_
  rw [setLIntegral_const, mul_comm, mul_assoc]
  exact mul_le_mul_left (measure_mono (fun _ hx => (rad_lt hx).le)) _

end

lemma zoom_le (ha : 0 < a) (j : ℕ) :
    ∃ K : ENNReal, K < ⊤ ∧ ∀ d : Data, ContDiff ℝ ∞ d →
      strongSq j (d.zoom a) ≤ K * strongSq (j + 4) d := by
  obtain ⟨C, hc, h⟩ := wt_rescale (F := Mat 3 3) ha j 3
  obtain ⟨D, hd, k⟩ := wt_rescale (F := Mat 3 3) ha (j - 1) 5
  refine ⟨max C (‖a‖ₑ ^ 2 * D), max_lt hc (by finiteness), fun d hd => ?_⟩
  unfold strongSq
  rw [mul_add]
  refine add_le_add ((h d.h hd.fst).trans (mul_le_mul' (le_max_left ..)
    (wtSq_mono (by omega) _ _))) ?_
  have hk : ContDiff ℝ ∞ (fun x => d.k (a • x)) :=
    hd.snd.comp (contDiff_id.const_smul a)
  rw [show (d.zoom a).k = a • fun x => d.k (a • x) from rfl, Build.wt_smul (hk.of_le Build.fin)]
  refine (mul_le_mul_right (k d.k hd.snd) _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul' (le_max_right ..) (wtSq_mono (by omega) _ _)

/-! ## Transport -/

lemma zoom_sub (a) (d e : Data) : (d - e).zoom a = d.zoom a - e.zoom a := by
  funext x
  simp [Data.zoom, Data.h, Data.k, smul_sub]

variable [Static.API] [SecondAPI] {c : ℝ}

lemma model_zoom (hc : 0 < c) (m : ℝ) :
    Strong.model (c * m) 0 = (Strong.model m 0).zoom c⁻¹ := by
  funext x
  rw [Strong.model_scale_apply _ _ (inv_pos.mpr hc), inv_mul_cancel_left₀ hc.ne']
  rfl

lemma rest_cd (p : AF) : ContDiff ℝ ∞ (p.d - Strong.model p.m 0) :=
  p.vac.cd.sub (Build.model_cd p.pos)

variable [API]

def scale (hc : 0 < c) (p : AF) : AF where
  d := p.d.zoom c⁻¹
  m := c * p.m
  pos := mul_pos hc p.pos
  vac := p.vac.zoom _
  finite := finite_of_strong (fun j => by
    refine ⟨p.vac.zoom _, mul_pos hc p.pos, ?_⟩
    rw [model_zoom hc, ← zoom_sub]
    obtain ⟨_, hK, h⟩ := zoom_le (inv_pos.mpr hc) j
    exact (h _ (rest_cd p)).trans_lt (ENNReal.mul_lt_top hK (p.strong _).finite))

lemma continuous_scale (hc : 0 < c) : Continuous (scale hc) := by
  refine continuous_iff_continuousAt.mpr fun p => tendsto_strong.mpr ?_
  obtain ⟨hm, h⟩ := tendsto_strong.mp (tendsto_id (x := 𝓝 p))
  refine ⟨hm.const_mul c, fun j => ?_⟩
  simp only [scale, model_zoom hc, ← zoom_sub]
  obtain ⟨K, hK, h'⟩ := zoom_le (inv_pos.mpr hc) j
  have ht := ENNReal.Tendsto.const_mul (h (j + 4)) (Or.inr hK.ne)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    (fun q => h' _ ((rest_cd q).sub (rest_cd p)))

lemma inverse_scale (hc : 0 < c) (p : AF) :
    scale (inv_pos.mpr hc) (scale hc p) = p := by
  apply d_injective
  funext x
  simp [scale, Data.zoom, Data.h, Data.k, inv_smul_smul₀ hc.ne', smul_inv_smul₀ hc.ne']

/-- Change of scale: physical lengths multiplied by `c`. -/
public def dilate (hc : 0 < c) : AF ≃ₜ AF where
  toFun := scale hc
  invFun := scale (inv_pos.mpr hc)
  left_inv := inverse_scale hc
  right_inv p := by simpa only [inv_inv] using inverse_scale (inv_pos.mpr hc) p
  continuous_toFun := continuous_scale _
  continuous_invFun := continuous_scale _

public theorem dilate_m (hc : 0 < c) (p : AF) : (dilate hc p).m = c * p.m := by rfl

public theorem dilate_d (hc : 0 < c) (p : AF) : (dilate hc p).d = p.d.zoom c⁻¹ := by rfl

public theorem dilate_static (hc : 0 < c) {p : AF} {R : ℝ}
    (h : p.d.StaticEnd p.m R) :
    (dilate hc p).d.StaticEnd (dilate hc p).m (c * R) := by
  rw [dilate_m, dilate_d]
  intro x hx
  have hx' : R ≤ rad (c⁻¹ • x) := by
    rwa [rad_smul, abs_of_pos (inv_pos.mpr hc), le_inv_mul_iff₀ hc]
  simp only [Data.zoom, Data.h, Data.k, h _ hx', Data.schwarzschild, smul_zero, rad_smul,
    abs_of_pos (inv_pos.mpr hc)]
  rw [mul_left_comm (2 : ℝ) c⁻¹, div_eq_mul_inv, mul_inv, inv_inv, ← mul_assoc p.m,
    mul_comm p.m, ← div_eq_mul_inv]

end AF

end Joint
end

namespace Assembly.Joint
attribute [scoped instance] BlackHoleFormation.Joint.AF.Build.api
end Assembly.Joint

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
