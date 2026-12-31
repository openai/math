module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Basin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabWorkshopStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Damping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.ThermalLaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CameraFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Regular profiles and initial stock

1. `panProvider`: through the extension, regularity and periodicity,
   both slicing conditions open, continuous dependence on the
   echoing inputs. Recall `Pan` accounts two extra derivatives on
   metric / damping data. `Curl` packages periodicity and regular
   convergence over the spacetime torus, before taking uniform norms.
2. `bayProvider`: along a regular path, choose sufficient damping and
   then a low-mode toll.
   * `Tank.load`: if good decay rates on half-transport for
     all three equations (`Full`), get all `BayL` data, with a
     common toll (compactness, low-mode stability).
   * `Burner`: satisfy `Full` by amplified damping. First obtain a
     pointwise damping certificate uniformly at large amplification,
     then an estimate on transport along rays confined to .12.
     Finally cover the larger .138 disk (bounded traversal time
     through collar).
3. `snowProvider`: finish machine estimates through concentration.
   Apply `Charge` from Basin to all regimes in the desk.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Cyl EAlg WJ _root_.Set _root_.Filter House Ultra Storm
open EAlg.Reduced hiding shift
open Render (VField)
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X4" => V 4

/-! ## Compactness for regular profiles -/

section

open Function (Periodic)

def row (p : ℕ) (s : Set (V 3)) : Set X4 :=
  (txCLE 3) '' (Icc 0 (shift p) ×ˢ s)

variable {p : ℕ} {s : Set (V 3)}

lemma row_compact (hs : IsCompact s) : IsCompact (row p s) :=
  (isCompact_Icc.prod hs).image (txCLE 3).continuous

lemma row_snd {y : X4} (hy : y ∈ row p s) : sp y ∈ s := by
  obtain ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩ := hy
  change sp (tx t x) ∈ s
  rwa [sp_tx]

lemma lift_row {F : X4 → Prop} (hp : 2 ≤ p)
    (ht : Periodic F (tx (shift p) 0))
    (hf : ∀ y ∈ row p s, F y) :
    ∀ y, sp y ∈ s → F y := by
  intro y hy
  have h : Periodic (fun t => F (tx t (sp y))) (shift p) :=
    fun t => by simpa [← tx_add] using ht (tx t (sp y))
  obtain ⟨t, ht, he⟩ := stamp (zero_lt_one.trans_le (period_ge hp)) h (y 0)
  rw [tx_sp] at he
  exact he ▸ hf _ ⟨(t, sp y), ⟨ht, hy⟩, rfl⟩

def carton (p : ℕ) := row p (Metric.closedBall 0 (1 / 2))

lemma compact_carton (p : ℕ) : IsCompact (carton p) :=
  row_compact (isCompact_closedBall ..)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {f : X4 → E}

lemma lift_carton (hp : 2 ≤ p) (hc : Clear k p f) {Q : E → ℝ → Prop}
    (h : ∀ y ∈ carton p, Q (f y) (jnorm k f y)) :
    ∀ y, Q (f y) (jnorm k f y) := by
  let F := fun y => Q (f y) (jnorm k f y)
  have pe {v} (hv : Periodic f v) : Periodic F v := by
    intro y
    unfold F
    rw [hv y, ← jnorm_comp_add_right,
      show (fun x => f (x+v)) = f from funext hv]
  intro y
  obtain ⟨n, hn⟩ := PDE.exists_reduce4 y
  change F y
  rw [← pe (hc.lattice n) y, ← hn]
  exact lift_row hp (pe hc.clock) h _
    (by rw [PDE.sp_reduce4, Metric.mem_closedBall, dist_zero_right]; exact PDE.norm_reduce_le _)

lemma near_carton (hp : 2 ≤ p) (hc : Clear k p f) {f' : Hy (X4 → E)}
    (hc' : Ev (Clear k p f')) (ht : ∀ y, TendsCAt k uf @f' f y) :
    NearJet k f f' := by
  intro y
  apply near_zero_iff.mp
  intro U hU
  have h : Ev (∀ z ∈ carton p, jnorm k (f' - f) z ∈ U) :=
    (compact_carton p).eventually_all fun z _ => (ht z).tendsto_jnorm_sub le_rfl hU
  change Ev (jnorm k (f' - f) y ∈ U)
  exact filter_all _ => lift_carton hp ((¡hc').sub hc) (Q := fun _ r => r ∈ U) ¡h y

lemma bound_carton (hp : 2 ≤ p) {f' : Hy (X4 → E)}
    (hc' : Ev (Clear k p f')) (ht : ∀ y, TendsCAt k uf @f' f y)
    {d : E → ℝ} (hd : Continuous d) (hp₀ : ∀ y, 0 < d (f y)) :
    ∃ M ≥ (1 : ℝ), Ev (∀ y, jnorm k f' y ≤ M ∧ M⁻¹ ≤ d (f' y)) := by
  have h : ∃ M : ℝ, ∀ᶠ z in uf ×ˢ 𝓝ˢ (carton p),
      1 ≤ M ∧ jnorm k (@f' z.1) z.2 ≤ M ∧ M⁻¹ ≤ d (@f' z.1 z.2) := by
    refine (compact_carton p).exists_uniform_bound ?_ fun y _ => ?_
    · exact fun _ _ h _ h' => ⟨h'.1.trans h, h'.2.1.trans h,
        (inv_anti₀ (zero_lt_one.trans_le h'.1) h).trans h'.2.2⟩
    · obtain ⟨M, hM⟩ := exists_gt (max 1 (max (jnorm k f y) (d (f y))⁻¹))
      rw [max_lt_iff, max_lt_iff] at hM
      have hp : 0 < M := zero_lt_one.trans hM.1
      exact ⟨M, ((ht y).tendsto_jnorm le_rfl |>.eventually (ge_mem_nhds hM.2.1)).and
        ((hd.continuousAt.tendsto.comp (ht y).tendsto).eventually (le_mem_nhds
          ((inv_lt_comm₀ hp (hp₀ y)).mpr hM.2.2))) |>.mono fun _ h => ⟨hM.1.le, h⟩⟩
  obtain ⟨M, hM⟩ := h
  have hh : Ev (∀ y, 1 ≤ M ∧ jnorm k f' y ≤ M ∧ M⁻¹ ≤ d (f' y)) := by
    filter_upwards [hc', hM.all_of_nhdsSet] with _ hc hm
    exact lift_carton hp hc (Q := fun u r => 1 ≤ M ∧ r ≤ M ∧ M⁻¹ ≤ d u) hm
  exact ⟨M, ev_const.mp (hh.mono fun h => (h 0).1), hh.mono fun h y => (h y).2⟩

lemma eventually_cd (hc : IsCd k f) {f' : Hy (X4 → E)}
    (ht : (cdGauge k).Tendsto @f' uf f) :
    Ev (IsCd k f') :=
  (ht 1 one_pos).mono fun _ h => by simpa using (CdBall.isCd h).add hc

lemma Surface.stable {g : Fabric} (h : Surface p g) {g' : Hy Fabric}
    (he : Ev (Echo p g')) (ht : TendsCOn 0 uf @g' g {0}ᶜ) :
    Ev (Surface p g') := by
  have hb : Ev (∀ b y, rad (sp y) ≤ 0.139 →
      Sliced (gout b g' y) ∧ Sliced (Cyl.met g' (putAt b y))) := by
    refine eventually_all.mpr fun b => ?_
    let s := {x : V 3 | rad x ≤ 0.139}
    have hc : Ev (∀ y ∈ row p s, Sliced (gout b g' y) ∧ Sliced (Cyl.met g' (putAt b y))) := by
      refine (row_compact (isCompact_rad_le _)).eventually_all fun y hy => ?_
      have hz := putAt_ne b y
      have hg := ht _ hz
      refine ((tendsCAt_gout (by decide) hg).tendsto.eventually_sliced
        (h.slice b y (row_snd hy)) (.of_forall fun _ => gout_symm ..)).and ?_
      have hi := (((contDiff_putAt b).of_le (by decide)).contDiffAt.tendsCAt.andThen hg).tendsto
      exact (mat.continuous.continuousAt.tendsto.comp hi).eventually_sliced
        (h.good _ hz) (.of_forall fun _ => isSymm_mat _)
    filter_upwards [he, hc] with _ he hc
    refine lift_row h.ticks ?_ hc
    intro y
    dsimp only
    rw [gout_echo b he, putAt_dy, Cyl.met, he]
    rfl
  filter_upwards [he, hb] with _ he hb
  refine ⟨h.ticks, he, fun x hx => ?_, fun b y hy => (hb b y hy).1⟩
  obtain ⟨b, y, hy, rfl⟩ := zone_cover hx
  exact (hb b y (le_trans hy (by norm_num))).2

end

/-! ## Aproned coefficients of regular profiles -/

structure Curl {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ∞ω) (p : ℕ) (f : X4 → E) (f' : Hy (X4 → E)) : Prop where
  latt (n) : Function.Periodic f (PDE.latt4 n)
  time : Function.Periodic f (tx (shift p) 0)
  tends (x) : TendsCAt k uf @f' f x

namespace Curl

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℕ} {k : ℕ∞ω} {f : X4 → E} {g : X4 → F} {f' : Hy (X4 → E)} {g' : Hy (X4 → F)}

lemma clear (h : Curl k p f f') : Clear k p f :=
  .make (contDiff_iff_contDiffAt.mpr fun x => (h.tends x).contDiffAt) h.latt h.time

lemma prod (h : Curl k p f f') (hg : Curl k p g g') :
    Curl k p (fun x => (f x, g x)) (fun x => (f' x, g' x)) :=
  ⟨fun n x => Prod.ext (h.latt n x) (hg.latt n x),
    fun x => Prod.ext (h.time x) (hg.time x), fun x => (h.tends x).prodMk (hg.tends x)⟩

lemma post (h : Curl k p f f') {w : E → F} (hw : ∀ x, ContDiffAt ℝ k w (f x)) :
    Curl k p (w ∘ f) (w ∘ f') :=
  ⟨fun n x => congrArg w (h.latt n x), fun x => congrArg w (h.time x),
    fun x => (h.tends x).post (hw x)⟩

lemma jOne (h : Curl (k+2) p f f') : Curl k p (j1 f) (j1 f') :=
  ⟨fun n => j1_translate (h.latt n), j1_translate h.time,
    fun x => tendsCAt_j1 ((h.tends x).of_le (add_le_add_right (by decide) _))⟩

lemma jTwo (h : Curl (k+2) p f f') : Curl k p (j2 f) (j2 f') :=
  ⟨fun n => j2_translate (h.latt n), j2_translate h.time,
    fun x => tendsCAt_j2 (h.tends x)⟩

lemma screened {f : X4 → ℝ → E} {S : UIdx → X4 → ℝ → E} {c : E}
    (hz : ∀ x, f x 0 = c) (hs : ∀ i x, S i x 0 = c)
    (hp : Function.Periodic f (tx (shift p) 0))
    (ht : ∀ x, rad (sp x) < 0.139 →
      TendsCAt k uf (fun i => screen.raw (S i)) (screen.raw f) x) :
    Curl k p (screen.extend f) (fun [i : UIdx] => screen.extend (S i)) := by
  refine ⟨fun _ _ => (screen.per f).add_latt4 trivial _,
    screen.periodic hz (fun x _ => hp x), fun x => ?_⟩
  have ht' (y) : TendsCAt k uf (fun i => screen.raw (S i)) (screen.raw f) y := by
    rcases lt_or_ge (rad (sp y)) 0.139 with h|h
    · exact ht y h
    · refine tendsCAt_fixed.congr ?_
        ((screen.raw_outer f h).trans (Eventually.of_forall hz)).symm
      filter_upwards [tendsto_snd.eventually
        (continuous_sp.continuousAt.eventually (screen.outer h))] with z hz
      rw [Apron.raw, hz, hs]
  obtain ⟨n, hn⟩ := PDE.exists_reduce4 x
  refine (((contDiffAt_id.add contDiffAt_const).tendsCAt).andThen (ht' _)).congr ?_
    (screen.shifted hz hn).symm
  have he := (screen.shifted (f := fun y t i => S i y t)
    (fun _ => funext fun i => hs i _) hn).symm
  filter_upwards [tendsto_snd.eventually he] with z hz using congrFun hz z.1

end Curl

structure Wash (k : ℕ∞ω) (p : ℕ) (g : Fabric) (d : VField)
    (g' : Hy Fabric) (d' : Hy VField) : Prop extends Sample (k+2) p g d where
  le : k ≤ ∞
  metric : TendsCOn (k+2) uf @g' g {0}ᶜ
  damp : TendsCOn (k+2) uf @d' d {0}ᶜ

namespace Wash

variable {k : ℕ∞ω} {p : ℕ} {g : Fabric} {d : VField}
  {g' : Hy Fabric} {d' : Hy VField} (h : Wash k p g d g' d') (b : Bool)

lemma still (hk : k ≤ ∞) (hs : Sample (k+2) p g d) :
    Wash k p g d g d :=
  ⟨hs, hk, fun _ hx => (hs.cd.contDiffAt hx).tendsCAt,
    fun _ hx => (hs.cdD.contDiffAt hx).tendsCAt⟩

lemma echo_grav (hg : Echo p g) : Echo p (Render.grav g) := by
  rw [echo_iff_recenter] at *
  have e : Render.grav (recenter p g) = recenter p (Render.grav g) :=
    Render.grav_dilate (zpow_pos (by norm_num) _) _
  rw [← e, hg]

include h

lemma goodU (y : X4) : Reduced.Good (torU b g y) := by
  generalize hz : PDE.reduce4 y = z
  rw [torU, Apron.extend, PDE.periodize4, Apron.raw, hz]
  rcases le_total (rad (sp z)) 0.139 with hy|hy
  · exact Tone.shrink_good _ (good_outU (h.slice b z hy))
  · rw [(screen.outer hy).self_of_nhds, Tone.shrink_zero]
    exact good_encode (sliced_eta 4)

lemma u : Curl (k+2) p (torU b g) (torU b g') := by
  unfold torU
  apply Curl.screened (c := encode (eta 4))
  · exact fun _ => Tone.shrink_zero _
  · exact fun _ _ => Tone.shrink_zero _
  · intro y; dsimp; rw [outU_echo b h.echo]
  · intro y hy
    have hk : k+2 ≤ ∞ := add_le_add_left h.le 2
    have hu := tendsCAt_outU hk (h.slice b y hy.le) (h.metric _ (putAt_ne b y))
    exact (((screen.smooth_mask.of_le hk).contDiffAt.tendsCAt).prodMk hu).post
      (Tone.shrink_contDiff.of_le hk).contDiffAt

lemma param : Curl k p (torParam b g d) (torParam b g' d') := by
  unfold torParam
  apply Curl.screened (c := 0)
  · exact fun _ => zero_smul ..
  · exact fun _ _ => zero_smul ..
  · have hg : Echo p (-gau d g) :=
      fun x => congrArg Neg.neg (gau_echo h.echoD h.echo x)
    intro y; dsimp
    rw [calParam, outParam_echo b h.echoD hg (echo_grav h.echo)]
  · intro y _
    have hx := putAt_ne b y
    have hs := (h.good _ hx).det_ne
    have hd := (h.damp _ hx).of_le (show k+1 ≤ k+2 from add_le_add_right (by decide) _)
    have hg := h.metric _ hx
    have he : k+1+1 = k+2 := add_assoc k 1 1
    exact (screen.smooth_mask.of_le h.le).contDiffAt.tendsCAt.smul
      (tendsCAt_outParam h.le hd (tendsCAt_gau hx hs hd (he.symm ▸ hg)).neg
        (tendsCAt_grav hx hs hg))

lemma pde : Curl k p (Pof b g d) (Pof b g' d') := by
  refine ((h.param b).prod (h.u b).jTwo).post (w := form.lin) (fun y => ?_)
  apply ContDiffAt.of_le _ h.le
  apply Form.smoothAt.lin
  apply form_smoothAt
  exact h.goodU b y

lemma c : Curl k p (Cof b g d) (Cof b g' d') := by
  refine ((h.param b).prod (h.u b).jOne).post (w := cw) (fun y => ?_)
  exact cw_cd contDiffAt_id (h.goodU b y)

lemma x : Curl k p (Xof b g d) (Xof b g' d') := by
  refine ((h.param b).prod (h.u b).jOne).post (w := xw) (fun y => ?_)
  exact xw_cd contDiffAt_id (h.goodU b y)

lemma pan : Pan k p b g d :=
  ⟨(h.u b).clear, h.goodU b, (h.pde b).clear, (h.c b).clear, (h.x b).clear,
    fun y => (h.goodU b y).goodA,
    ((h.u b).post (fun y => psym_cd contDiffAt_id (h.goodU b y))).clear⟩

end Wash

theorem panProvider : PanAPI where
  pan b hk hs := (Wash.still hk hs).pan b
  surface hg hc _ he ht := hg.stable he (of_cdGauge_tendsto hc ht)
  tends {p k g d} hg {g' d'} he he' ht ht' b := by
    have hc : IsCd (k+2 : ℕ) g := by simpa using hg.cd
    have hd : IsCd (k+2 : ℕ) d := by simpa using hg.cdD
    have hu := of_cdGauge_tendsto hc ht
    have w : Wash k p g d g' d' :=
      ⟨hg, WithTop.coe_le_coe.mpr le_top, by simpa using hu,
        by simpa using of_cdGauge_tendsto hd ht'⟩
    have e : Ev (Pan k p b g' d') := by
      have hs := hg.toSurface.stable he (hu.of_le (by simp))
      filter_upwards [hs, he', eventually_cd hc ht, eventually_cd hd ht'] with _ hs he hc hd
      push_cast at hc hd
      exact (Wash.still w.le ⟨hs, he, hc, hd⟩).pan b
    have s := w.pan b
    have ep := e.mono Pan.pde
    refine ⟨e, ?_,
      near_carton hg.ticks s.pde ep (w.pde b).tends,
      near_carton hg.ticks s.c (e.mono Pan.c) (w.c b).tends,
      near_carton hg.ticks s.x (e.mono Pan.x) (w.x b).tends,
      bound_carton hg.ticks ep (w.pde b).tends (d := fun u => |u.a.det|)
        continuous_fst.matrix_det.abs (fun y => abs_pos.mpr (s.good y).1.det_ne)⟩
    refine near_carton hg.ticks ?_ ?_ ?_ <;> push_cast
    · exact s.u
    · exact e.mono Pan.u
    · exact (w.u b).tends

/-! ## A finite toll by the one-period estimate -/

section

open Ha Ha.Machine Green

lemma past_zero {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} {A : Module.End ℝ E} {r C : ℝ}
    (hp : p.Valid) (hs : p.Separated) (hr : C ≤ Real.exp r / 2)
    (ha : ∀ x a, p x a → p (A x) (C * a)) :
    Past p A r = ⊥ := by
  refine le_bot_iff.mp (fun v hv => ?_)
  obtain ⟨x, hx, h, rfl⟩ := (mem_past hp).mp hv
  let M := (past p r).norm x
  have hu : past p r x M := (past_valid hp r).self hx
  have hm : M ≤ M / 2 := by
    refine (past_valid hp r).norm_le ⟨by linarith [hu.1], fun n hn => ?_⟩
    have he := congrFun h n
    rw [defect_apply, Pi.zero_apply, sub_eq_zero] at he
    rw [he]
    have hle : n - 1 ∈ Iic (0 : ℤ) := by rw [mem_Iic] at *; omega
    have hu := hu.2 _ hle
    refine hp.mono (ha _ _ hu) ((mul_le_mul_of_nonneg_right hr (hp.nonneg hu)).trans ?_)
    rw [show Real.exp r = weight r 1 by simp [weight]]
    rw [← show weight r (n-1) * weight r 1 = weight r n by rw [← w_add, sub_add_cancel]]
    exact le_of_eq (by ring)
  have hzero : M = 0 := by linarith [hu.1]
  change x 0 = 0
  exact hs (by simpa [hzero] using hu.2 0 (mem_Iic.mpr le_rfl))

variable [Ha.RunAPI] [StateAPI] [Storm.GeometryAPI]

lemma finite_toll {I : Type} [Fintype I] {P : ℝ} {L : Frost.Medium I}
    (hs : Coast false 0.12 P L) : ∃ β ≥ 1, LowG P L β := by
  have h := hs.post.stationary
  obtain ⟨C, he⟩ := ((h.basic.mono (subset_univ _)).can
    (s := 32) (.inl (by norm_num [threshold]))).estimate h.pos aligned_zero (by norm_num)
  let β := max 1 (2 * C)
  have hr : C ≤ Real.exp (β * P) / 2 := by
    have hb : 1 ≤ β := le_max_left ..
    have : β ≤ β * P := le_mul_of_one_le_right (zero_le_one.trans hb) hs.period
    linarith [show 2 * C ≤ β from le_max_right .., Real.add_one_le_exp (β * P)]
  refine ⟨β, le_max_left .., past_zero Shop.state_valid Shop.state_sep hr fun x a hx => ?_⟩
  have hm := Shop.state_mem_of_le ⟨a, hx⟩ (by norm_num : (20 : ℝ) ≤ 32)
  exact ⟨(Shop.state_mem.mp (h.map_mem hm)).1, h.map_bound he hm hx.2⟩

end

lemma lower_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X4 → E} {k l : ℕ∞ω} (hf : IsCd k f) (h : l ≤ k) : IsCd l f :=
  ⟨hf.at_zero, fun hx => (hf.contDiffAt hx).of_le h⟩

lemma lower_path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : unitInterval → X4 → E} {t₀ : unitInterval} {k l : ℕ}
    (h : (cdGauge k).Tendsto g (𝓝 t₀) (g t₀)) {t : Hy unitInterval} (ht : Near (𝓝 t₀) t)
    (hl : l ≤ k) :
    (cdGauge l).Tendsto (fun i => g (@t i)) uf (g t₀) :=
  fun ε he => (ht.mem (h ε he)).mono fun hb => CdBall.lower hb hl

section
variable {I : Type} [Fintype I] {P : ℝ} {L₀ L : Frost.Medium I}

private lemma j1_bound (h : Sea P L) (h₀ : Sea P L₀) (t : ℝ) (x : V 3) :
    ‖L.j1 t x - L₀.j1 t x‖ ≤ jnorm coat (L.uncurry - L₀.uncurry) (tx t x) := by
  simpa [j1, Ground.j1] using!
    j1_est (k := coat) (by decide) ((cd_two h (tx t x)).differentiableAt (by decide))
      ((cd_two h₀ _).differentiableAt (by decide))

variable [Ha.RunAPI] [Ha.StateAPI] [Storm.GeometryAPI] [ShelterAPI]
  [BoltAPI] [Gear.TurnAPI] [DecidableEq I]

lemma low_huge {L : Hy (Frost.Medium I)} {k : ℕ} (hk : 100 ≤ k)
    (h₀ : Rink false P L₀) (hh : Frost.Hot L₀ (step k))
    (h : Ev (Rink false P L)) (hn : NearJet coat L₀.uncurry L.uncurry)
    {β : Hy ℝ} (hb : Near atTop β) :
    Ev (LowG P L β) := by
  have hs := h₀.coast rim12
  obtain ⟨a, ha, hl⟩ := finite_toll hs
  have ice (j) (hj : j ∈ Icc (1 : ℝ) 40) :=
    h₀.ice40 hk hh rim12 hj (zero_le_one.trans ha)
  obtain ⟨ε, he, hsafe⟩ := low_safe hs (ice _ (by norm_num)) (ice _ (by norm_num)) hl
  have tiny : Ev (∀ y, jnorm coat (L.uncurry - L₀.uncurry) y ≤ ε) :=
    ev_forall.mpr fun y => by ugrow [hn y, he]
  filter_upwards [tiny, h, hb.mem (eventually_ge_atTop a)] with _ tiny h hge
  refine low_above h.period (hsafe (h.coast rim12) fun t x => ?_) _ hge
  exact (j1_bound h.toSea hs.toSea t x).trans (tiny _)

end

/-! ## A path -/

local notation "Arc" => unitInterval

structure Keel (k p : ℕ) (g : Arc → Fabric) : Prop where
  high : 400000 ≤ k
  base (t) : BaseHyp k p (g t)
  cont (t) : (cdGauge k).Tendsto g (𝓝 t) (g t)

structure Tank (k p : ℕ) (g : Arc → Fabric) (d : Arc → VField) : Prop
    extends Keel k p g where
  echo (t) : Echo p (d t)
  cd (t) : IsCd k (d t)
  contD (t) : (cdGauge k).Tendsto d (𝓝 t) (d t)

structure Full (g : Arc → Fabric) (d : Arc → VField) : Prop where
  p (b : Bool) (t) : ∃ C, Heat (Pof b (g t) (d t)) (-1) C
  c (b : Bool) (t) : ∃ C, Heat (Cof b (g t) (d t)) (-1) C
  x (b : Bool) (t) : ∃ C, Heat (Xof b (g t) (d t)) (-1) C

namespace Tank

variable {k p : ℕ} {g : Arc → Fabric} {d : Arc → VField}
  (h : Tank k p g d)
include h

lemma high₂ : 100 ≤ k := le_trans (by decide) h.high

lemma enough : coat + 2 ≤ k := le_trans (by decide) h.high

lemma sample (t) : Sample (coat+2) p (g t) (d t) :=
  have hk : (coat : ℕ∞ω) + 2 ≤ k := by exact_mod_cast h.enough
  ⟨(h.base t).toSurface, h.echo t, lower_cd (h.base t).cd hk, lower_cd (h.cd t) hk⟩

variable [PanAPI]

lemma pan (b : Bool) (t) : Pan coat p b (g t) (d t) :=
  PanAPI.pan b (by decide) (h.sample t)

lemma tends {t₀ : Arc} {t : Hy Arc} (ht : Near (𝓝 t₀) t) (b : Bool) :
    NearJet (coat+2) (torU b (g t₀)) (torU b (g t)) ∧
    NearJet coat (Cof b (g t₀) (d t₀)) (Cof b (g t) (d t)) ∧
    NearJet coat (Xof b (g t₀) (d t₀)) (Xof b (g t) (d t)) := by
  obtain ⟨-, hu, -, hc, hx, -⟩ := PanAPI.tends (h.sample t₀)
    (.of_forall (h.base t).echo) (.of_forall (h.echo t))
    (lower_path (h.cont t₀) ht h.enough) (lower_path (h.contD t₀) ht h.enough) b
  exact ⟨hu, hc, hx⟩

lemma u (b : Bool) (t : Arc) : Clear (coat+2) p (torU b (g t)) := (h.pan b t).u

lemma uj (b : Bool) (t : Arc) : Clear 1 p (j1 (torU b (g t))) :=
  ((h.u b t).lower (by decide)).prod ((h.u b t).grad (by decide))

lemma joint (b : Bool) :
    Continuous (fun z : Arc × X4 => j1 (torU b (g z.1)) z.2) := by
  refine continuous_iff_continuousAt.mpr fun z₀ => tendsto_iff_near.mpr fun z hz => ?_
  have h₀ := hz.snd.map_nhds (h.uj b z₀.1).cd.continuous.continuousAt
  apply Frost.next h₀
  have hd (t y) := (h.u b t).cd.differentiable (by decide) y
  have le : Ev (‖j1 (torU b (g z.1)) z.2 - j1 (torU b (g z₀.1)) z.2‖ ≤
      jnorm (coat+2) (torU b (g z.1) - torU b (g z₀.1)) z.2) :=
    .of_forall (j1_est (by decide) (hd _ _) (hd _ _))
  ugrow [le, (h.tends hz.fst b).1 z.2]

variable [Gear.TurnAPI] [BoltAPI] [Ha.RunAPI] [Ha.StateAPI] [Storm.GeometryAPI] [ShelterAPI]

lemma load (hf : Full g d) : ∃ β ≥ 1, ∀ t, BayL k p (g t) (d t) β := by
  obtain ⟨β, hb⟩ := exists_near (atTop : Filter ℝ)
  have hb1 : Ev (1 ≤ β) := hb.mem (eventually_ge_atTop 1)
  refine ev_const.mp (ev_exists.mpr ⟨β, ev_and.mpr ⟨hb1, ev_forall.mpr fun t => ?_⟩⟩)
  obtain ⟨t₀, ht⟩ := exists_near_of_compactSpace t
  have jc b t := (h.pan b t).jacket_c (h.base t).toSurface
  have jx b t := (h.pan b t).jacket_x (h.base t).toSurface
  have hot b t := (jc b t).hot (h.base t) (by simpa using hf.c b t)
  have lc : Ev (∀ b, Low (shift p) (Cof b (g t) (d t)) β) := by
    refine eventually_all.mpr fun b => ?_
    exact low_huge h.high₂ ((jc b t₀).rink (h.base t₀)) (hot b t₀)
      (.of_forall ((jc b t).rink (h.base t)))
      (by simpa using (h.tends ht b).2.1) hb
  have lx : Ev (∀ b, Low (shift p) (Xof b (g t) (d t)) β) := by
    refine eventually_all.mpr fun b => ?_
    exact low_huge h.high₂ ((jx b t₀).rink (h.base t₀))
      ((jx b t₀).hot (h.base t₀) (by simpa using hf.x b t₀))
      (.of_forall ((jx b t).rink (h.base t)))
      (by simpa using (h.tends ht b).2.2) hb
  exact filter_all _ =>
    ⟨h.base t, h.echo t, h.cd t, ¡hb1,
      fun b => hf.p b t, fun b => hf.c b t, fun b => hf.x b t, ¡lc, ¡lx,
      fun b => ((jc b t).rink (h.base t)).prepared h.high₂ (hot b t)⟩

end Tank

/-! ## Damping by amplification -/

namespace Burner

local notation "U" => Ten ℝ

/-- Direction to amplify, future pointing in outward convention. -/
def seat (u : U) : X4 := - (decode u)⁻¹.col 0

def energy (u : U) := flipped (body u) (seat u)

lemma future {u} (hu : Reduced.Good u) :
    (Cone.ofSlice (mat (body u))).time (seat u) := by
  have h : (Cone.ofSlice (decode u)).time (seat u) :=
    ((sliced_decode u).mpr hu).inv_col_time
  rw [decode, Cone.ofSlice_smul (Real.exp_pos _)] at h
  exact h

lemma seat_cd {u} (hu : Reduced.Good u) : ContDiffAt ℝ 1 seat u :=
  (((decode_cd contDiffAt_id).matrix_inv ((sliced_decode u).mpr hu).det_ne).matrix_col 0).neg

lemma energy_cd {u} (hu : Reduced.Good u) : ContDiffAt ℝ 1 energy u :=
  flipped_cd (body_cd contDiffAt_id) (seat_cd hu) hu.det_ne (future hu).1.ne

local notation "Gamma" => (Ix → Mat 4 4)

def blank : Param := (0, (tx 2 0, 0), 0, 0)

def pack (z : Jet1 U × Gamma) :
    PDE.Ein.Settings × U × X4 × (Ix → Energies) :=
  ((0, seat z.1.1, z.2), body z.1.1, H (blank, z.1),
    fun i => fderiv ℝ energy z.1.1 (z.1.2 i))

lemma pack_cont {z : Jet1 U × Gamma} (hu : Reduced.Good z.1.1) :
    ContinuousAt pack z := by
  have hs := (seat_cd hu).continuousAt.comp (x := z) (f := fun z => z.1.1) continuousAt_fst.fst
  have hg := ((energy_cd hu).continuousAt_fderiv one_ne_zero).comp (x := z)
    (f := fun z => z.1.1) continuousAt_fst.fst
  refine (continuousAt_const.prodMk (hs.prodMk continuousAt_snd)).prodMk ?_
  refine (body_cd (n := 0) contDiffAt_fst.fst).continuousAt.prodMk ?_
  refine (H_cd (n := 0) (contDiffAt_const.prodMk contDiffAt_fst) hu).continuousAt.prodMk ?_
  exact continuousAt_pi.mpr fun i =>
    hg.clm_apply ((continuous_apply i).continuousAt.comp
      continuousAt_fst.snd)

/-- In the amplified part of the chamber, the log-scale derivative
is constant and the setting contains the amplified seat. -/
def High (a : ℝ) (γ : Gamma) (u : U) (p : Param) : Prop :=
  p.2.1.1 = tx 2 0 ∧ p.1.1.2 = (a • seat u, γ)

lemma unpaid {j : Jet1 U} {p : Param} {γ : Gamma} {a : ℝ}
    (h : High a γ j.1 p) :
    C (p, j) - PDE.Ein.gaugeBase p.1.1 (mat (body j.1)) = H (blank, j) := by
  have he : m1 (p, j) = m1 (blank, j) := by
    funext i; simp only [m1, state, rho, h.1]; rfl
  rw [C, PDE.Ein.gauge, he]
  exact add_sub_cancel_right ..

lemma energy_jet {f : X4 → U} {y : X4} (hu : Reduced.Good (f y))
    (hf : DifferentiableAt ℝ f y) :
    j1 (energy ∘ f) y =
    (energy (f y), fun i => fderiv ℝ energy (f y) ((j1 f y).2 i)) :=
  Prod.ext rfl (funext fun _ => pd_comp ((energy_cd hu).differentiableAt one_ne_zero) hf)

variable [PanAPI] {k p : ℕ} {g : Arc → Fabric} {d : Arc → VField}
  (h : Tank k p g d)
include h

/-- The threshold only depends on the path of metrics and chamber background. -/
def Lighting (b : Bool) (g : Arc → Fabric) (γ : X4 → Gamma) (a : ℝ) : Prop :=
  ∀ t y, sp y ∈ disk 0.12 →
    ∀ q : Param, High a (γ y) (torU b (g t) y) q →
      Damped q.1.1 (body (torU b (g t) y)) (C (q, j1 (torU b (g t)) y))
        (j1 (energy ∘ torU b (g t)) y)

lemma lighting (b : Bool) {γ : X4 → Gamma}
    (hc : Continuous γ) (ht : Function.Periodic (Ground.curry γ) (shift p)) :
    ∀ᶠ a in atTop, Lighting b g γ a := by
  let K := (univ : Set Arc) ×ˢ Icc 0 (shift p) ×ˢ disk 0.12
  have hK : IsCompact K := isCompact_univ.prod (isCompact_Icc.prod
    (Damping.isCompact_coreI.of_isClosed_subset (isClosed_le continuous_rad continuous_const)
      (disk_sub (by norm_num))))
  let data := fun t y => (j1 (torU b (g t)) y, γ y)
  let f := fun z : Arc × ℝ × V 3 => pack (data z.1 (tx z.2.1 z.2.2))
  have good t y := (h.pan b t).goodU y
  have cf : Continuous f := by
    have cy : Continuous (fun z : Arc × ℝ × V 3 => tx z.2.1 z.2.2) :=
      (txCLE _).continuous.comp continuous_snd
    have cg : Continuous (fun z : Arc × ℝ × V 3 => data z.1 (tx z.2.1 z.2.2)) :=
      ((h.joint b).comp (continuous_fst.prodMk cy)).prodMk (hc.comp cy)
    exact continuous_iff_continuousAt.mpr fun _ =>
      (pack_cont (good _ _)).comp cg.continuousAt
  refine (eventually_damped (hK.image cf) ?_).mono ?_
  · rintro _ ⟨z, -, rfl⟩
    exact ⟨(good _ _).sliced, future (good _ _)⟩
  intro a ham t y hy q hq
  have mem : pack (data t y) ∈ f '' K := by
    have hp : Function.Periodic (fun s => data t (tx s (sp y))) (shift p) :=
      fun s => Prod.ext (congrFun ((h.uj b t).time s) _) (congrFun (ht s) _)
    obtain ⟨s, hs, he⟩ := stamp
      (zero_lt_one.trans_le (period_ge (h.base t).ticks)) hp (y 0)
    rw [tx_sp] at he
    exact ⟨(t, s, sp y), ⟨trivial, hs, hy⟩, congrArg pack he⟩
  rw [energy_jet (good t y) ((h.u b t).cd.differentiable (by decide) y)]
  exact ham mem hq.2 (unpaid hq)

variable {b : Bool} {t : Arc}

lemma zephyr :
    Gear.Zephyr (shift p) (step k) (decode ∘ torU b (g t)) (disk 0.12) := by
  have j := (h.pan b t).jacket_p (h.base t).toSurface
  have hf := (j.freq_iff _).mpr ((h.base t).freq b)
  have conf (z) (hz : z ∈ coreOpen) :
      ∃ r : ℝ, 0 < r ∧
        met (Ground.curry (Pof b (g t) (d t))) z = r • decode (torU b (g t) z) := by
    rw [j.decoded z hz]
    exact j.conformal z hz
  refine zephyr_disk j.period
    (freq_change hf open_core core_sub (fun z _ => regular j.toSea z) conf)
    (by norm_num) (fun z => congrArg decode ((h.u b t).clock z)) ?_ ?_
  · exact fun z => ⟨decode_cd j.cd.contDiffAt, Eventually.of_forall fun _ =>
      (sliced_decode _).mpr ((h.pan b t).goodU _)⟩
  · right
    intro z hz
    have hz' : rad (sp z) ∈ rims := hz.symm ▸ rim12
    obtain ⟨r, hr, he⟩ := conf z (core_sub hz'.2)
    have hh := (j.rink (h.base t)).flux.temporal z hz'
    rw [he, Cone.ofSlice_smul hr, Cone.scale_temporal _ hr] at hh
    simpa using hh

lemma prime {γ : X4 → Gamma} {a : ℝ} (hl : Lighting b g γ a)
    (hc : Clear 0 p (torParam b (g t) (d t)))
    (ha : ∀ y, sp y ∈ disk 0.12 →
      High a (γ y) (torU b (g t) y) (torParam b (g t) (d t) y)) :
    Gear.Primed (shift p) (disk 0.12) (Ground.curry (torU b (g t)))
      (Ground.curry (torParam b (g t) (d t))) (-1) where
  period := (h.u b t).time
  periodParam := hc.time
  smooth y _ := by
    rw [Ground.uncurry_curry]
    exact (h.u b t).cd.contDiffAt.of_le (by decide)
  cont y _ := by
    rw [Ground.uncurry_curry]
    exact hc.cd.continuous.continuousAt
  dell y hy := by rw [Ground.uncurry_curry, (ha y hy).1]; norm_num
  damped := by
    refine ⟨Ground.curry (energy ∘ torU b (g t)), fun s => ?_, fun y hy => ?_⟩
    · exact funext fun x => congrArg energy (congrFun ((h.u b t).time s) x)
    · simp only [Ground.uncurry_curry]
      exact ⟨(energy_cd ((h.pan b t).goodU y)).comp y
        ((h.u b t).cd.contDiffAt.of_le (by decide)), hl t y hy _ (ha y hy)⟩

omit [PanAPI] in
lemma fire {I : Type} [Fintype I] [DecidableEq I]
    {l : X4 → LC I ℝ} (hj : Jacket b (g t) (shift p) (Ground.curry l))
    {v : ℝ} (hv : v ≤ -1) (ht : Gear.Thermal (disk 0.12) (Ground.curry l) v) :
    ∃ C, Heat l (-1) C := by
  obtain ⟨C, hc⟩ := heat_of_thermal hj.toSea (by norm_num) (by norm_num)
    (hj.rink (h.base t)).flux ht
  rw [Ground.uncurry_curry] at hc
  refine ⟨max C 0, fun s t e hst ht => (hc s t e hst ht).trans ?_⟩
  exact mul_le_mul (le_max_left ..)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hv (by linarith)))
    (Real.exp_pos _).le (le_max_right ..)

lemma burn [Gear.ThermalLaw]
    (hp : ∀ b t, Gear.Primed (shift p) (disk 0.12) (Ground.curry (torU b (g t)))
      (Ground.curry (torParam b (g t) (d t))) (-1)) :
    Full g d := by
  have hs : step k ≤ 1 := by
    rw [step, div_le_iff₀ (by positivity)]
    have : (100 : ℝ) ≤ k := by exact_mod_cast h.high₂
    linarith
  have q b t := Gear.ThermalLaw.rated (hp b t)
      (by rw [Ground.uncurry_curry]; exact zephyr h) hs le_rfl (by norm_num)
  simp only [Ground.uncurry_curry] at q
  refine ⟨fun b t => fire h ((h.pan b t).jacket_p (h.base t).toSurface) le_rfl
    (q b t).1.thermal, ?_, ?_⟩
  · exact fun b t => fire h ((h.pan b t).jacket_c (h.base t).toSurface) (by norm_num)
      (q b t).2.1.thermal
  · exact fun b t => fire h ((h.pan b t).jacket_x (h.base t).toSurface) (by norm_num)
      (q b t).2.2.thermal

end Burner

/-! ## Applying the damping test -/

namespace Burner

def gamma (b : Bool) (y : X4) := (outS b 0 0 y).2.2

lemma gamma_cont (b) : Continuous (gamma b) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (contDiffAt_outS le_rfl contDiffAt_const contDiffAt_const).continuousAt.snd.snd

lemma gamma_time (b) (p : ℕ) : Function.Periodic (Ground.curry (gamma b)) (shift p) := by
  intro t
  funext x
  unfold Ground.curry gamma
  have hz : Echo p (0 : VField) := fun _ => rfl
  rw [← outS_echo b hz hz (tx t x), ← tx_add, add_zero]

lemma amp_high {g : Fabric} (h : outSlice g) (a : ℝ) (b) (y : X4) (hy : sp y ∈ disk 0.12) :
    High a (gamma b y) (torU b g y) (torParam b g (amp g a) y) := by
  have hr : rad (sp y) ≤ 0.1385 := le_trans hy (by norm_num)
  rw [torParam_apply _ _ _ hr, calParam, outParam_eq, (torU_near b g hr).self_of_nhds]
  refine ⟨rfl, Prod.ext ?_ rfl⟩
  have hs := h b y (hr.trans (by norm_num))
  simp only [seat, j1, decode_outU hs]
  exact outS_amp _ _ _ _ (le_trans hy (by norm_num))

end Burner

open Burner in
theorem bayProvider [PanAPI] [Gear.TurnAPI] [BoltAPI] [Ha.RunAPI]
    [Ha.StateAPI] [Storm.GeometryAPI] [ShelterAPI] [Gear.ThermalLaw] : BayAPI where
  prepare {k p} hk g hg hc ha := by
    have tank (α : Arc → ℝ) (hα : Continuous α) : Tank k p g (fun t => amp (g t) (α t)) :=
      ⟨⟨hk, hg, hc⟩, fun t => (ha α hα t).1, fun t => (ha α hα t).2.1, fun t => (ha α hα t).2.2⟩
    have he : ∀ᶠ a in atTop, ∀ b, Lighting b g (gamma b) a :=
      eventually_all.mpr fun b =>
        lighting (tank (fun _ => 0) continuous_const) b (gamma_cont b) (gamma_time b p)
    obtain ⟨A, hA⟩ := eventually_atTop.1 he
    refine ⟨A, fun α hα hp => ?_⟩
    have h := tank α hα
    refine h.load (burn h fun b t => prime h (hA _ (hp t) b) ?_
      (amp_high (hg t).slice (α t) b))
    exact ((Wash.still (by decide) (h.sample t)).param b).clear.lower (by decide)

/-! ## From regular stock to the rough station -/

lemma Sample.eye {p} {g : Fabric} {d : VField}
    (h : Sample (coat+2) p g d) (b) (y) (hy : rad (sp y) ≤ 0.139) :
    DifferentiableAt ℝ (outU b g) y ∧
    DifferentiableAt ℝ (outS b d (-gau d g)) y := by
  have hx := putAt_ne b y
  have hd := (h.cdD.contDiffAt hx).of_le (show (1 : ℕ∞ω) ≤ coat+2 by decide)
  have hg := contDiffAt_gau hx (h.good _ hx).det_ne hd
    ((h.cd.contDiffAt hx).of_le (by decide))
  exact ⟨(contDiffAt_outU (by decide) (h.slice b y hy)
    (h.cd.contDiffAt hx)).differentiableAt (by decide),
    (contDiffAt_outS (by decide) hd hg.neg).differentiableAt one_ne_zero⟩

lemma weight_one (D : Desk) : D.WeightOK (fun _ => 1) where
  weight _ := .of_forall
    ⟨continuous_const, fun _ => one_pos, fun _ _ _ _ => rfl, fun _ => rfl⟩
  reach _ :=
    ⟨1, 0, .const _, by ugrow [], .of_forall
      ⟨le_rfl, fun _ => one_pos, fun _ => le_rfl, fun _ => .inl fun _ _ => by simp⟩⟩
  floor _ _ _ := by simp; ugrow []

namespace Forge

variable {D : Desk} (h : Forge D)
include h

lemma base_gust : D.Gust D.base (fun _ => 1) where
  echo := h.rawOK.echo_base
  cd := h.rawOK.cd_base.mono fun h => lower_cd h (by decide)
  close := by simp only [sub_self]; exact (Tiny.cdn _).zero
  weight _ _ _ := by simp; ugrow []
  poly := h.report.fade_negl.left.cost

omit h in
lemma base_dew : D.Dew D.base := by
  simp only [Desk.Dew, sub_self]
  exact (Tiny.cdn _).zero

lemma exact_gust : D.Gust D.exact (fun _ => 1) :=
  h.report.gust_transfer (weight_one D).cover h.base_gust h.rawOK.echo_exact
    h.rawOK.base_negl.symm

lemma exact_dew : D.Dew D.exact :=
  h.report.dew_transfer h.report.fade_negl.left base_dew h.rawOK.base_negl.symm

lemma low_charge [PanAPI] {R} {G : Hy Fabric}
    (hr : D.WeightOK R) (hg : D.GustLow G R) (hc : Ev (IsCd 500000 G)) :
    Charge D R G := by
  have hs := surfaceOf h.rawOK (h.report.warm_gust hg) hg.echo
  have ha : Ev (Sample (coat+2) D.p G D.d) :=
    filter_all _ => ⟨¡hs, ¡(h.rawOK.echo_d), lower_cd ¡hc (by decide),
      lower_cd ¡(h.rawOK.cd_d) (by decide)⟩
  exact { h with
    weight := hr
    low := hg
    eye := fun b => ha.mono fun h => h.eye b
    pan := fun b => ha.mono (PanAPI.pan b (by decide)) }

lemma winter [PanAPI] [Gear.TurnAPI] [BoltAPI] [Storm.GeometryAPI] [ShelterAPI]
    [ReducedAPI] : Winter D where
  raw := h.raw
  exact := (h.charge (weight_one D) h.exact_gust).freeze h.exact_dew
  base := (h.charge (weight_one D) h.base_gust).freeze base_dew
  one := weight_one D
  exact_sealed := (h.charge (weight_one D) h.exact_gust).sealed
  gust hr hg := (h.charge hr hg).freeze
  low hr hg hc := (h.low_charge hr hg hc).sealed

end Forge

theorem snowProvider [PanAPI] [Gear.TurnAPI] [BoltAPI] [Storm.GeometryAPI] [ShelterAPI]
    [ReducedAPI] [WeatherAPI] [PlateAPI] : SnowAPI where
  winter h hs := (Forge.make h hs).winter

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Boiler.panProvider
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Boiler.bayProvider
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Boiler.snowProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler
