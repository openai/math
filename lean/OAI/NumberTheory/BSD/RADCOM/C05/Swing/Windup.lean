module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Emit
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Ultra

/-!
# Pulse at the low threshold

As the step shrinks, the normalized reading excess at full release gives
the Euler form on the two directions plus the charge.

We also set up our filter of runs and basic convergence lemmas for later.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard.Trial

open Energy Filter
open scoped Topology
variable {B : Blocks} {v : Dims B} {O : Orchard v}
  {P : O.Path} {H : P.Hull} (A : Trial H)

/-- Small steps, late starting stages. -/
def fine : Filter A.Run :=
  comap (fun R => (R.s, R.n)) (𝓝[>] 0 ×ˢ atTop)

instance : A.fine.NeBot := by
  have he : ∀ᶠ p in (𝓝[>] (0:ℝ) ×ˢ (atTop : Filter ℕ)),
      p ∈ Set.range (fun R : A.Run => (R.s, R.n)) := by
    filter_upwards [prod_mem_prod (A.fits.small A.pd.nonneg)
      (eventually_ge_atTop A.start)] with p hp
    obtain ⟨R, hs, hn⟩ := A.exists_run hp.1 hp.2
    exact ⟨R, Prod.ext hs hn⟩
  exact comap_neBot_iff_frequently.mpr he.frequently

lemma step_gt : Tendsto Run.s A.fine (𝓝[>] 0) :=
  tendsto_fst.comp tendsto_comap

lemma step : Tendsto Run.s A.fine (𝓝 0) :=
  A.step_gt.mono_right nhdsWithin_le_nhds

lemma start_late : Tendsto Run.n A.fine atTop :=
  tendsto_snd.comp tendsto_comap

lemma fresh_late {U} (hu : P.Named U) :
    ∀ᶠ R in A.fine, O.Fresh R.stage U ∧ O.r R.stage U = P.r U := by
  filter_upwards [A.start_late.eventually (P.fresh hu)] with R hr
  exact ⟨A.fits.fresh_mono R.above hr, A.basic.path_r_ext hu hr R.above⟩

lemma tendsto_gain {U} (hu : P.Named U)
    {l : Filter A.Run} (hl : l ≤ A.fine)
    {x : A.Run → Form v} {X : Form v} (hx : 0 ≤ X) (tx : Tendsto x l (𝓝 X))
    (hm : ∀ᶠ R in l, 0 ≤ x R ∧ x R ≤ A.D+A.D) :
    Tendsto (fun R => A.gain R.s (x R) R.stage U) l (𝓝 (X.dot (P.d U))) := by
  obtain ⟨n, hn⟩ := (P.fresh hu).exists
  have tx' : Tendsto x l (𝓝[Set.Ici 0] X) :=
    tendsto_nhdsWithin_iff.mpr ⟨tx, hm.mono fun _ h => h.1⟩
  have h := (A.fits.expansion hn hx).comp ((A.step_gt.mono_left hl).prodMk tx')
  rw [A.basic.path_d hu hn] at h
  apply h.congr'
  filter_upwards [hm, (A.start_late.mono_left hl).eventually (eventually_ge_atTop n)]
    with R hm hR
  exact (A.gain_stable (R.small.mem hm.1 hm.2) ((P.mono hR).trans R.above) hn).symm

lemma tendsto_endpoint {U} (hu : P.Named U) :
    Tendsto (fun R => A.gain R.s A.D R.stage U) A.fine (𝓝 (A.D.dot (P.d U))) :=
  A.tendsto_gain hu le_rfl A.pd.nonneg tendsto_const_nhds
    (Eventually.of_forall fun R => ⟨A.pd.nonneg, R.small.le_add⟩)

lemma tendsto_w (a) :
    Tendsto (fun R => (A.S.w (R.s • A.D) a - O.w a)/R.s)
      A.fine (𝓝 (O.w a * A.D.dot (O.g a))) := by
  have h := A.tendsto_endpoint (P.named_piece {a})
  rw [A.basic.path_d_piece P a, map_smul, smul_eq_mul] at h
  apply h.congr
  intro R
  rw [gain, (A.fits.ranks R.small.endpoint).r_piece, A.basic.r_piece]

lemma tendsto_g (a) :
    Tendsto (fun R => A.S.g (R.s • A.D) a) A.fine (𝓝 (O.g a)) := by
  rw [← A.fits.g_zero]
  apply (A.fits.cont_g a 0 A.fits.zero_mem).tendsto.comp
    (f := fun R : A.Run => R.s • A.D)
  exact tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using A.step.smul_const A.D, Eventually.of_forall fun R => R.small.endpoint⟩

def onset (X Y : Form v) (a : O.Lane) : ℝ :=
  A.S.w X a * Y.dot (A.S.g X a)

namespace Run

variable {A} (R : A.Run)

lemma diff_g (Y : Form v) (a) :
    Y.dot (A.S.g (R.s • A.D) a) - Y.dot (O.g a) =
      - R.s * (A.S.g (R.s • A.D) a).bonus (O.g a) Y A.D := by
  rw [← A.fits.g_zero, Form.dot_eq, Form.dot_eq, ← Finset.sum_sub_distrib,
    Form.bonus_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [SymMat.dot_eq, SymMat.dot_eq, ← Matrix.trace_sub, ← Matrix.mul_sub,
    A.fits.resolvent A.fits.zero_mem R.small.endpoint, A.fits.kappa]
  simp [Matrix.mul_assoc]

lemma diff_onset (Y : Form v) (a) :
    (A.onset (R.s • A.D) Y a - A.onset 0 Y a)/R.s =
      (A.S.w (R.s • A.D) a - O.w a)/R.s * Y.dot (A.S.g (R.s • A.D) a)
      - O.w a * (A.S.g (R.s • A.D) a).bonus (O.g a) Y A.D := by
  rw [onset, onset, A.fits.g_zero, A.fits.w_zero]
  field_simp [R.pos.ne']
  linear_combination O.w a * (R.diff_g Y a)

variable {k : Params v A.b}

lemma excess_onset (hk : Valid A.D k) {X} (hx : 0 ≤ X) (hx' : X ≤ A.D) :
    R.excess X k ⊤ = ∑ a, A.onset (R.s • X) (quad k) a := by
  have hm := R.small.mem hx (hx'.trans R.small.le_add)
  have hn := R.small.mem (add_nonneg hx hk.bend_nonneg) (add_le_add hx' hk.bend_le)
  have e : R.s • (X + bend k) =
      R.s • X + (R.s * k.2⁻¹) • (Probe.mk A.b k.1).sq := by
    rw [smul_add, bend, smul_smul]
    rfl
  apply mul_left_cancel₀ R.pos.ne'
  rw [R.excess_top hk hx hx', (A.fits.ranks hm).r_top_sum A.fits.toSetup,
    (A.fits.ranks hn).r_top_sum A.fits.toSetup, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [e] at hn ⊢
  rw [A.fits.update_smul _ (mul_nonneg R.pos.le (inv_nonneg.mpr hk.pos.le)) hm hn,
    onset, show (Probe.mk A.b k.1).sq = quad k from rfl]
  field_simp [hk.pos.ne']
  ring

def reach (k : Params v A.b) (U : O.Term) : ℝ :=
  k.2 * (A.gain R.s (A.D+bend k) R.stage U - A.gain R.s A.D R.stage U)

lemma reach_eq (k : Params v A.b) (U) :
    R.s * R.reach k U = k.2 * (A.S.r (R.s • (A.D+bend k)) R.stage U -
      A.S.r (R.s • A.D) R.stage U) := by
  rw [reach, mul_left_comm, mul_sub R.s, A.gain_eq R.pos, A.gain_eq R.pos]
  ring

def wind (k : Params v A.b) : ℝ :=
  (∑ a, (A.onset (R.s • A.D) (quad k) a - A.onset 0 (quad k) a)/R.s) +
    A.Q.net A.l (R.reach k) ⊤

lemma wind_le (hk : Valid A.D k) : R.wind k ≤ R.pulse.q k A.l := by
  simp only [pulse, wind, R.low]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [R.excess_onset hk A.pd.nonneg le_rfl,
      R.excess_onset hk le_rfl A.pd.nonneg, smul_zero,
      ← Finset.sum_sub_distrib, Finset.sum_div]
  · have top : R.excess A.D k ⊤ = R.reach k ⊤ := by
      apply mul_left_cancel₀ R.pos.ne'
      rw [R.excess_top hk A.pd.nonneg le_rfl, R.reach_eq]
    simp only [Charge.net, top_inf_eq, top]
    apply add_le_add _ le_rfl
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (A.Q.nonneg a)
    apply le_of_mul_le_mul_left _ R.pos
    rw [R.reach_eq]
    exact R.excess_lower hk A.pd.nonneg le_rfl (R.ready a)

end Run

lemma base_eq (k : Params v A.b) :
    Pulse.base A.prize A.D A.l k = O.euler A.D (quad k) +
      A.Q.net A.l (fun U => (quad k).dot (P.d U)) ⊤ := by
  simp only [Pulse.base, prize, Path.Hull.Prize.degree, Path.Hull.lift,
    map_add, map_sum, map_smul, smul_eq_mul, Charge.net, top_inf_eq]
  rw [sub_mul, ← add_sub_assoc, ← add_sub_assoc]

lemma tendsto_wind {l : Filter A.Run} (hl : l ≤ A.fine)
    {p : A.Run → Params v A.b} (hp : ∀ᶠ R in l, Valid A.D (p R))
    {k} (hk : Valid A.D k) (tp : Tendsto p l (𝓝 k)) :
    Tendsto (fun R => R.wind (p R)) l (𝓝 (Pulse.base A.prize A.D A.l k)) := by
  have tq : Tendsto (fun R => quad (p R)) l (𝓝 (quad k)) :=
    ((continuous_quad.tendsto k).comp tp : _)
  have tb : Tendsto (fun R => bend (p R)) l (𝓝 (bend k)) :=
    ((continuousAt_bend hk.pos.ne').tendsto.comp tp : _)
  have reach {U} (hu : P.Named U) :
      Tendsto (fun R => R.reach (p R) U) l (𝓝 ((quad k).dot (P.d U))) := by
    have h := A.tendsto_gain hu hl (add_nonneg A.pd.nonneg hk.bend_nonneg)
      (tb.const_add A.D) (hp.mono fun _ h =>
        ⟨add_nonneg A.pd.nonneg h.bend_nonneg, add_le_add le_rfl h.bend_le⟩)
    have h' := tp.snd_nhds.mul (h.sub ((A.tendsto_endpoint hu).mono_left hl))
    rw [map_add, LinearMap.add_apply, add_sub_cancel_left, hk.scale_dot] at h'
    exact h'
  rw [A.base_eq]
  unfold Run.wind
  apply Tendsto.add
  · rw [O.euler_apply]
    simp_rw [Run.diff_onset]
    apply tendsto_finsetSum
    intro a _
    rw [Form.Q_self, Form.bonus_symm _ _ A.D, mul_sub, ← mul_assoc]
    have tg := (A.tendsto_g a).mono_left hl
    apply Tendsto.sub (((A.tendsto_w a).mono_left hl).mul (Form.tendsto_dot tq tg))
    have c : Continuous (fun z : Form v × Form v =>
      z.1.bonus (O.g a) z.2 A.D) := by fun_prop
    exact (((c.tendsto _).comp (tg.prodMk_nhds tq)).const_mul _ : _)
  · simp only [Charge.net, top_inf_eq]
    exact (tendsto_finsetSum _ fun a _ => (reach (A.named a)).const_mul _).add
      ((reach P.named_top).const_mul _)

lemma continuous_base :
    Continuous (Pulse.base A.prize A.D A.l : Params v A.b → ℝ) := by
  unfold Pulse.base
  exact (((O.euler A.D).continuous.comp continuous_quad).add
    (Form.continuous_dot continuous_quad continuous_const)).sub
      (continuous_const.mul (Form.continuous_dot continuous_quad continuous_const))

lemma low {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R in A.fine, ∀ k : Params v A.b, Valid A.D k →
      Pulse.base A.prize A.D A.l k ≤ R.pulse.q k A.l + ε := by
  by_contra! hf
  obtain ⟨u, hu, h⟩ := ultra hf
  obtain ⟨p, bad⟩ := pick h
  have hp := bad.mono fun _ h => h.1
  obtain ⟨k, hk, tp⟩ := extract (Valid.compact A.D A.b) hp
  have le := le_of_tendsto_of_tendsto ((A.tendsto_wind hu hp hk tp).add_const ε)
    ((A.continuous_base.tendsto k).comp tp)
    (bad.mono fun R h => (add_le_add (R.wind_le h.1) le_rfl).trans h.2.le)
  exact (lt_add_of_pos_right _ he).not_ge le

lemma low_bounded :
    ∃ C ≥ (0 : ℝ), ∀ᶠ R in A.fine, ∀ k : Params v A.b, Valid A.D k →
      -C ≤ R.pulse.q k A.l := by
  obtain ⟨c, hc⟩ := ((Valid.compact A.D A.b).image A.continuous_base).bddBelow
  refine ⟨max 0 (1-c), le_max_left _ _, ?_⟩
  filter_upwards [A.low zero_lt_one] with R hr k hk
  linarith only [le_max_right 0 (1-c), (hc ⟨k,hk,rfl⟩).trans (hr k hk)]

end OAI.NumberTheory.BSD.RADCOM.Orchard.Trial
