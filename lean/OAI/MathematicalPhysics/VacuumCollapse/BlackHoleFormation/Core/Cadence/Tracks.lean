module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence.Ingress
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreCadenceDrift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Decay.CoreDecayInterp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Profiles of both chambers, their validity and tracking by actual
fields. The providers here are independent of the solver details, using
the score interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix
sb_fix_matrix

open SmoothBranching
open Set Filter SmoothBranching.Merger Refrain Reprise
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.Assembly.Target

/-! The periodic images of our three fields. -/

@[expose] public section

variable [BaseStation] [Stride] [Refrain] [Guide]

/-- Periodic drift derivative. -/
def pace (n : ℕ) := driftLane.image (T n) (Guide.d n)

@[instance_reducible] def profile : Reprise where
  i n := inLane.image (T n) (Guide.i n)
  e n := outLane.image (T n) (Guide.e n)
  c n := potential (pace n)
  ρ n := 1 - potential (pace n) (T n) / T n

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cadence.profile
attribute [local instance] profile

lemma period_i (n) : Function.Periodic (i n) (tx (T n) 0) :=
  Lane.periodic in_valid _ _

lemma period_e_neg (n) : Function.Periodic (e n) (tx (-T n) 0) :=
  Lane.periodic out_valid _ _

lemma period_d (n) : Function.Periodic (pace n) (T n) :=
  Lane.periodic drift_valid _ _

variable [BaseOK] [Run] [UniformBase] [IField] [EField] [Score]

lemma harvest_i :
    Close (order Run.r + 1) zone i BaseStation.i ∧
    ∀ᶠ n in atTop, inLane.Track (T n) (IField.i n) (i n) (order Run.r + 1) :=
  Lane.extract in_valid T_pos
    (fun _ => period_n (period_n BaseOK.period_i _) _)
    (UniformBase.bounded_i.of_le (high_le Run.r)) Score.near_i Score.lock_i

lemma harvest_e :
    Close (order Run.r + 1) univ e BaseStation.e ∧
    ∀ᶠ n in atTop, outLane.Track (T n) (EField.e n) (e n) (order Run.r + 1) :=
  Lane.extract out_valid T_pos
    (fun _ => period_neg (period_n (period_n BaseOK.period_e _) _))
    (UniformBase.bounded_e.of_le (high_le Run.r))
    (Score.near_e.restrict (subset_univ _)) Score.lock_e

omit [BaseStation] [Stride] [Refrain] [Guide] [BaseOK] [Run] [UniformBase]
  [IField] [EField] [Score] in
lemma zeroBound (k : ℕ) : Bounded k univ (0 : ℝ → ℝ) :=
  ⟨0, fun _ _ => ⟨contDiffAt_const, jnorm_le_iff.mpr fun _ _ => by
    rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]⟩⟩

omit [UniformBase] in
lemma harvest_d :
    Close (order Run.r + 1) univ pace 0 ∧
    ∀ᶠ n in atTop, driftLane.Track (T n) (deriv (IField.c n)) (pace n) (order Run.r + 1) :=
  Lane.extract drift_valid T_pos (fun _ _ => rfl) (zeroBound _)
    (Score.near_d.restrict (subset_univ _)) Score.lock_d

end

/-! Reprise fields satisfy their pre-launch requirements.

Although profile data are fixed before launching, we prove these requirements
using any actual launch sequence satisfying the score.
-/

section

private lemma reaches {L : Lane (V 4)} (hL : L.Valid) {T : ℝ} (hT : 0 < T)
    {x : V 4} (hx : x ∈ L.domain) :
    ∀ᶠ n : ℕ in atTop, L.step (n*T) + x ∈ L.forward := by
  have ht := (tendsto_natCast_atTop_atTop.atTop_mul_const hT).atTop_add
    (tendsto_const_nhds (x := L.clock x))
  exact (ht.eventually (eventually_gt_atTop 0)).mono fun n hn =>
    ⟨hL.mem _ hx, by change 0 < L.clock _; rw [hL.shift]; exact hn⟩

private lemma profile_sliced {L : Lane (V 4)} (hL : L.Valid)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    {k : ℕ} {f a : ℕ → V 4 → Mat 4 4} {g : V 4 → Mat 4 4}
    (hg : StableSlice L.domain g)
    (ha : Close k L.domain a g ∧ ∀ᶠ n in atTop, L.Track (t n) (f n) (a n) k)
    (hf : ∀ᶠ n in atTop, ∀ x ∈ L.forward, ∃ c, Sliced (Real.exp c • f n x)) :
    ∀ᶠ n in atTop, ∀ x ∈ L.domain, Sliced (a n x) := by

  obtain ⟨ε, hε, h⟩ := hg
  filter_upwards [ha.1 ε hε, ha.2, hf] with n hc hn hf x hx
  apply h x hx _ _ ((norm_le_jnorm k (a n - g) x).trans (hc x hx).2)
  apply isClosed_isSymm.mem_of_tendsto ((hn.tends x hx).tendsto_apply tendsto_const_nhds)
  filter_upwards [reaches hL (ht n) hx] with m hm
  obtain ⟨c, hc⟩ := hf _ hm
  have hh := hc.isSymm.smul (Real.exp c)⁻¹
  rw [inv_smul_smul₀ (Real.exp_pos c).ne'] at hh
  exact hh

variable [BaseStation] [Stride] [Refrain] [Guide]
attribute [local instance] profile
variable [BaseOK] [Run] [IField] [EField] [Score]

public lemma pace_cd :
    ∀ᶠ n in atTop, ContDiff ℝ (order Run.r) (pace n) :=
  ((harvest_d.1.of_le (Nat.le_succ _)).cd).mono fun _ h =>
    contDiff_iff_contDiffAt.mpr (fun x => h x trivial)

private lemma slope : Tendsto ρ atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [harvest_d.1 _ (half_pos he)] with n hn
  rw [dist_comm, Real.dist_eq]
  change |1 - (1 - potential (pace n) _ / _)| < ε
  rw [sub_sub_cancel]
  apply lt_of_le_of_lt (potential_bound (ε := ε/2) _ (T_pos n)) (half_lt_self he)
  intro x
  simpa only [sub_zero] using (norm_le_jnorm _ _ _).trans (hn x trivial).2

variable [UniformBase] [IShallow] [EShallow]

private lemma valid_profiles : ∀ᶠ n in atTop, Reprise.Valid n := by
  have hi := profile_sliced in_valid T_pos UniformBase.slice_i harvest_i
    (IShallow.smooth.mono fun _ h x hx =>
      ⟨_, (h x ((neg_lt_zero.mpr IField.margin_pos).trans hx.2) hx.1).2⟩)
  have he := profile_sliced out_valid T_pos UniformBase.slice_e harvest_e
    (EShallow.reg.mono fun _ h x _ => ⟨_, h.2 x⟩)
  filter_upwards [(harvest_i.1.of_le (Nat.le_succ _)).cd,
    (harvest_e.1.of_le (Nat.le_succ _)).cd, pace_cd, hi, he] with n hi he hd si se
  refine ⟨hi, contDiff_iff_contDiffAt.mpr (fun x => he x trivial), potential_cd hd, si,
    fun x => se x trivial, period_i n, ?_, ?_, potential_zero⟩
  · simpa only [neg_neg] using period_neg (period_e_neg n)
  · intro t
    change -(t + T n) + potential (pace n) _ =
      -t + potential (pace n) _ - (1 - potential (pace n) _ / _) * T n
    rw [potential_step hd.continuous (period_d n), sub_mul, one_mul,
      div_mul_cancel₀ _ (T_pos n).ne']
    abel

public theorem valid : RepriseOK where
  valid := valid_profiles
  tends_ρ := slope
  tends_i x hx :=
    (harvest_i.1.of_le (Nat.le_succ _)).slide tendsto_shallower_fst
      (fun _ => period_z BaseOK.period_i _)
      ((UniformBase.bounded_i.of_le (le_trans (Nat.le_add_right _ 2) (high_le _))).cd x hx)
      ((tendsto_snd.eventually (open_zone.mem_nhds hx)).mono fun _ hy => in_valid.mem _ hy)

  tends_e x :=
    (harvest_e.1.of_le (Nat.le_succ _)).slide tendsto_shallower_fst
      (fun _ => period_z BaseOK.period_e _)
      ((UniformBase.bounded_e.of_le (le_trans (Nat.le_add_right _ 2) (high_le _))).cd x trivial)
      (.of_forall fun _ => trivial)
  tends_c t :=
    increments
      ((tendsto_shallower_fst.eventually pace_cd).mono fun _ hn =>
        ⟨hn.continuous, potential_deriv hn.continuous⟩)
      (fun _ => (harvest_d.1.of_le (Nat.le_succ _)).slide tendsto_shallower_fst
        (fun _ _ => rfl) contDiffAt_const (.of_forall fun _ => trivial)) t

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cadence.valid

end

/-! Exponential errors, including the log-length offset. -/

section

private lemma minus_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f a : ℕ → E → F} {g : E → F}
    (hf : Close k univ f g) (ha : Close k univ a g) (hg : Bounded k univ g) :
    ∀ᶠ n in atTop, Bounded k univ (f n - a n) := by
  obtain ⟨C, hf⟩ := hf.bounded hg
  obtain ⟨D, ha⟩ := ha.bounded hg
  exact (hf.and ha).mono fun _ h => ⟨C+D, fun x hx =>
    let F := h.1 x hx
    let A := h.2 x hx
    ⟨F.1.sub A.1, (jnorm_sub F.1 A.1).trans (add_le_add F.2 A.2)⟩⟩

variable [BaseStation] [Stride] [Refrain] [Guide]
attribute [local instance] profile
variable [BaseOK] [Run] [IField] [EField] [Score]

public lemma decay_e [UniformBase] :
    ∀ᶠ n in atTop, Decay outLane.tail outLane.clock
      (jnorm (order Run.r) (EField.e n - e n)) := by
  have hg := UniformBase.bounded_e.of_le
    ((Nat.le_succ (order Run.r+1)).trans (high_le Run.r))
  filter_upwards [harvest_e.2, minus_bound
    (Score.near_e.of_le (Nat.le_succ _)) harvest_e.1 hg] with n hn hb
  obtain ⟨C, hC⟩ := hb
  rw [out_decay]

  exact Decay.jnorm_bot (t := ContinuousLinearMap.proj 0)
    ((out_decay _).mp hn.error) C (.of_forall fun x => hC x trivial)

private lemma decay_pace :
    ∀ᶠ n in atTop, Decay atTop id
      (jnorm (order Run.r) (deriv (IField.c n) - pace n)) := by
  filter_upwards [harvest_d.2, minus_bound
    (Score.near_d.of_le (Nat.le_succ _)) harvest_d.1 (zeroBound _)] with n hn hb
  obtain ⟨C, hC⟩ := hb
  have he := hn.error
  rw [drift_tail] at he
  have heq : (atTop : Filter ℝ) = comap id atTop := comap_id.symm
  rw [heq] at he ⊢
  exact Decay.jnorm_top (t := ContinuousLinearMap.id ℝ ℝ) he C
    (.of_forall fun x => hC x trivial)

public lemma decay_c [IShallow] :
    ∀ᶠ n in atTop, ∃ b, Decay atTop id
      (jnorm (order Run.r) (fun t => IField.c n t - c n t - b)) := by
  filter_upwards [decay_pace, IShallow.drift, pace_cd] with n hn hd hc
  exact hn.drift fun t => ((hd.2.differentiable (by simp) t).hasDerivAt.sub
    (potential_deriv hc.continuous t))

end

/-! Tracking in physical units. -/

section
open SmoothBranching.Extensions

/-- Preserve a weighted convergence estimate through the restoration
of physical units. -/
private lemma restore {k : ℕ}
    {a : ℕ → V 4 → ℝ} {a' : V 4 → ℝ}
    {f : ℕ → V 4 → Mat 4 4} {g : V 4 → Mat 4 4}
    {x : V 4} {w : ℕ → ℝ} {u : ℕ → V 4 → Mat 4 4}
    (hu : ∀ m x, u m x = Real.exp (2 * a m x) • f m x)
    (ha : TendsCAt k atTop a a' x)
    (hf : TendsCAt k atTop f g x)
    (hwa : TendsCAt k atTop (fun n => w n • (a n - a')) 0 x)
    (hwf : TendsCAt k atTop (fun n => w n • (f n - g)) 0 x) :
    let G y := Real.exp (2 * a' y) • g y
    TendsCAt k atTop u G x ∧ TendsCAt k atTop (fun n => w n • (u n - G)) 0 x := by
  rw [show u = _ from funext fun m => funext (hu m)]
  let P (u : ℝ × Mat 4 4) := Real.exp (2 * u.1) • u.2
  have hp : ContDiff ℝ (k+1:ℕ∞ω) P := by unfold P; fun_prop
  have h := ha.prodMk hf
  refine ⟨h.post ((hp.of_le (le_self_add ..)).contDiffAt), ?_⟩
  have hd : TendsCAt k atTop
      (fun n y => w n • ((a n y, f n y) - (a' y, g y))) 0 x :=
    hwa.prodMk hwf

  have out := h.contDiffAt.tendsCAt.smul_sub_post h (c := w) hd
    hp.contDiffAt.tendsCAt le_rfl (by simp)
  exact out.congr (.of_forall fun _ => rfl) (.of_forall fun _ => map_zero _)

variable [BaseStation] [Stride] [Refrain] [IField]

section

variable [Reprise] {n : ℕ}

private def offset (n : ℕ) (b t : ℝ) := IField.c n t - c n t - b

private def reading (n : ℕ) (b : ℝ) (m : ℕ) (t : ℝ) :=
  stamp (c n) t + offset n b (m*T n + t)

variable [Run] {b : ℝ}

private lemma factor (h : Valid n) (m : ℕ) (t : ℝ) :
    Real.exp (stamp (IField.c n) (m*T n + t)) =
      scale n b (m*T n) * Real.exp (reading n b m t) := by
  have hs : stamp (c n) (m*T n + t) = stamp (c n) t - ρ n * (m*T n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_right_comm _ _ t, h.step, ih,
        mul_add, sub_sub]
  rw [scale, reading, offset, neg_mul, ← Real.exp_add, ← Real.exp_add,
    show stamp (c n) t = stamp (c n) (m*T n+t) + ρ n * (m*T n) from
      (eq_sub_iff_add_eq.mp hs).symm]
  unfold stamp
  congr 1
  abel

private lemma normalizes (h : Valid n) (m : ℕ) (t : ℝ) :
    (scale n b (m*T n) ^ 2)⁻¹ * Real.exp (2 * stamp (IField.c n) (m*T n+t)) =
      Real.exp (2 * reading n b m t) := by
  have sq (x) : Real.exp (2*x) = Real.exp x ^ 2 := by
    rw [two_mul, Real.exp_add, pow_two]
  rw [sq, sq, factor (b := b) h, mul_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ (scale_pos ..).ne')]

private lemma wi (h : Valid n) (m : ℕ) (x : V 4) :
    Coord.window (IField.phys n) (m*T n) (scale n b (m*T n)) x =
      Real.exp (2 * reading n b m (x 0)) • IField.i n (tx (m*T n) 0 + x) := by
  rw [Coord.window, IField.phys, contracting, smul_smul, Pi.add_apply, tx_zero, normalizes h]

variable [EField]

private lemma we (h : Valid n) (m : ℕ) (x : V 4) :
    Coord.window (EField.phys n) (-(m*T n)) (scale n b (m*T n)) x =
      Real.exp (2 * reading n b m (-x 0)) • EField.e n (tx (-(m*T n)) 0 + x) := by
  rw [Coord.window, EField.phys, expanding, smul_smul, Pi.add_apply, tx_zero, neg_add, neg_neg,
    normalizes h]

local notation "k" => order Run.r

private lemma tracksAux (h : Valid n) (hp : 0 < T n)
    (hi : inLane.Track (T n) (IField.i n) (i n) (k+1))
    (he : outLane.Track (T n) (EField.e n) (e n) (k+1))
    (cdc : ContDiff ℝ k (IField.c n))
    (hc : Decay atTop id (jnorm k (offset n b)))
    (de : Decay outLane.tail outLane.clock (jnorm k (EField.e n - e n))) :
    Reprise.Track n b := by
  obtain ⟨r, rpos, wr⟩ := Lane.weight drift_valid hp (drift_tail.symm ▸ hc)
    ((cdc.sub h.cd_c).sub contDiff_const)
  have ds : ContDiff ℝ k (stamp (c n)) := contDiff_id.neg.add h.cd_c
  have td (t) : TendsCAt k atTop (reading n b) (stamp (c n)) t := by
    have ht := wr _ rpos.le t trivial
    simp only [zero_mul, Real.exp_zero, one_smul] at ht
    exact (ds.contDiffAt.tendsCAt.add ht).congr (.of_forall fun _ => rfl)
      (.of_forall fun _ => add_zero _)
  have pt : ContDiff ℝ k (fun p : V 4 => p 0) := by fun_prop
  have hk : (k:ℕ∞ω) ≤ ((k+1:ℕ):ℕ∞ω) := Nat.cast_le.mpr (Nat.le_succ k)
  have physical {L : Lane (V 4)} (hL : L.Valid) (cd : ContDiff ℝ k L.clock)
      {f g : V 4 → Mat 4 4} {u : ℕ → V 4 → Mat 4 4}
      (ht : L.Track (T n) f g (k+1)) (hg : Function.Periodic g (L.step (T n)))
      (hu : ∀ m x, u m x = Real.exp (2 * reading n b m (L.clock x)) •
        f (L.step (m*T n) + x)) :
      let G x := Real.exp (2 * stamp (c n) (L.clock x)) • g x
      ∃ d > (0:ℝ), ∀ x ∈ L.domain, TendsCAt k atTop u G x ∧
        TendsCAt k atTop (fun m : ℕ => Real.exp (d * m) • (u m - G)) 0 x := by
    obtain ⟨s, spos, ws⟩ := ht.rate hL hp hg
    refine ⟨_, lt_min rpos spos, fun x hx => ?_⟩
    refine restore hu (cd.contDiffAt.tendsCAt.andThen (td _)) ((ht.tends x hx).of_le hk)
      ?_ (ws _ (min_le_right r s) x hx)
    apply (cd.contDiffAt.tendsCAt.andThen
      (wr _ (min_le_left r s) (L.clock x) trivial)).congr _ (.refl ..)
    filter_upwards with ⟨m, y⟩
    simp only [Pi.smul_apply, Pi.sub_apply, reading, add_sub_cancel_left]
    rfl

  obtain ⟨_, di, ti⟩ := physical in_valid pt hi h.period_i (wi h)
  obtain ⟨_, de', te⟩ := physical out_valid pt.neg he (period_neg h.period_e) (we h)
  refine ⟨hc, (out_decay _).mp de, ?_, fun x hx => (ti x hx).1, fun x => (te x trivial).1,
    ⟨_, de', fun x => (te x trivial).2⟩, ⟨_, di, fun x hx => (ti x hx).2⟩⟩
  have z := ((td 0).tendsto_apply tendsto_const_nhds).rexp
  simp only [stamp, h.zero, neg_zero, add_zero, Real.exp_zero] at z
  refine z.congr' (.of_forall fun m => ?_)
  have hh := factor (b := b) h m 0
  rw [add_zero] at hh
  dsimp only
  rw [IField.unit, hh, mul_div_cancel_left₀ _ (scale_pos ..).ne']

end

variable [Guide] [BaseOK] [Run] [EField]
attribute [local instance] profile

public theorem tracks [UniformBase] [Score] [IShallow] [RepriseOK] : TracksReprise where
  often := by
    filter_upwards [RepriseOK.valid, harvest_i.2, harvest_e.2, IShallow.drift,
      decay_c, decay_e] with n h hi he hc hdc hde
    obtain ⟨b, hb⟩ := hdc
    exact ⟨b, tracksAux h (T_pos n) hi he
      (hc.2.of_le (WithTop.coe_le_coe.mpr le_top)) hb hde⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cadence.tracks

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence
