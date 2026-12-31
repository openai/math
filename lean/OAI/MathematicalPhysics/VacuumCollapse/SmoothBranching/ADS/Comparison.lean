module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryInitial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryChargeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.GlossAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCurveAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Comparison and stability on early slabs

Sufficient conditions for reference sizes and open agreement relative
to the reference. We have gauges with metrics very close to a common
profile through early times. This profile supplies the sizes (including
lower bounds with a first-jet witness on the initial slice).

Cf. ADb3–4. Uses wall stress estimates, and early stability from Gloss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Comparison

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Ultra
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise

@[expose] public section

/-- Gauge across the early slab. -/
def Raw (T : ℝ) (a : Rep) : Prop :=
  ∃ D, earlySlab T ⊆ D ∧ a.wall.Pane ∞ D

/-- Size scales. -/
structure Levels where
  /-- Gauge-vs-profile tolerance. -/
  e : ℝ
  /-- Large upper bound for perturbation size. -/
  u : ℝ
  /-- Level for 0-jet witness. -/
  l : ℝ
  /-- Higher level for first jet. -/
  b : ℝ

structure Profile (k : ℕ) (T : ℝ) (s : Levels) (b : Rep) : Prop where
  cd : ∀ p ∈ earlySlab T, ContDiffAt ℝ ((k + 10 : ℕ) : ℕ∞ω) b p
  upper : ∀ p ∈ earlySlab T, jnorm (k + 10) (b - bg) p ≤ s.u
  lower : ∃ p ∈ sheet, rad (sp p) < 2/3 ∧
    s.l ≤ jnorm 0 (b - bg) p ∧ s.b ≤ jnorm 1 (b - bg) p

/-- Numerical conditions (δ and C depend on k only). -/
structure Ready (R : Scale) (k : ℕ) (δ C : ℝ) (s : Levels) : Prop where
  positive : 0 < R.E
  smallEnergy : R.E ≤ Scale.tol k
  room : 20 ≤ R.T₀
  later : R.T₀ + 4 ≤ R.T
  clock₀ : R.KeepsTime k R.T₀
  clock : R.KeepsTime k R.T
  m_pos : 0 < R.m
  tiny : R.m ≤ R.E ^ k
  reverse : R.E * (-Real.log R.m) ≤ 1
  err_pos : 0 < s.e
  e_l : 4 * s.e ≤ s.l
  e_b : 4 * s.e ≤ s.b
  e_u : 4 * s.e ≤ s.u
  crude : 2 * s.u ≤ δ
  error : C * (4 * s.e) ≤ R.E ^ k
  low : R.E ^ (1/2 + Scale.tol k) ≤ s.l / 2
  high : 2 * s.u ≤ R.E ^ (1/2 - Scale.tol k)
  gap : (k : ℝ) ≤ R.T₀ * (s.b / 2)^2

structure Frame (k : ℕ) (T : ℝ) (b : Rep) (e : ℝ) (a : Rep) : Prop where
  raw : Raw T a
  close : ∀ p ∈ earlySlab T, jnorm (k + 10) (a - b) p ≤ e

end

variable {k : ℕ} {T : ℝ} {R : Scale} {s : Levels} {a b : Rep} {X : Universe} {p : V 4}

/-! ## Timely arrival from the early slab -/

private theorem bg_speed (x : V 3) (hx : rad x ≤ 2) (p : V 4) :
    bil (bg p) (tx 8 x) (tx 8 x) ≤ -48 := by
  have hf : sph.factor (sp p) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ (sph.factor_pos _).le
    apply div_le_self (by norm_num)
    rw [← rad_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [bil_bg, tx_zero, sp_tx, ← rad_sq]
  linarith only [mul_le_mul hf (pow_le_pow_left₀ (rad_nonneg x) hx 2) (sq_nonneg _) (sq_nonneg _)]

private theorem perturb_speed (A : Mat 4 4) (hA : ‖A‖ ≤ 1/1000)
    (x : V 3) (hx : rad x ≤ 2) :
    bil A (tx 8 x) (tx 8 x) ≤ 2 := by
  let v := tx 8 x
  have hv (i : Fin 4) : |v i| ≤ 8 := by
    induction i using Fin.cases with
    | zero =>
      change |(8 : ℝ)| ≤ 8
      norm_num
    | succ j =>
      change ‖x j‖ ≤ 8
      exact (norm_le_pi_norm x j).trans ((norm_le_rad x).trans (hx.trans (by norm_num)))
  change bil A v v ≤ _
  calc
    _ = ∑ i, ∑ j, v i * (A i j * v j) := by
      simp only [bil, Matrix.mulVec, dotProduct, Finset.mul_sum]
    _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, 8 * (1/1000 * 8 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_trans (le_abs_self _) ?_
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hv i) (mul_le_mul (A.norm_entry_le_entrywise_sup_norm.trans hA) (hv j)
        (abs_nonneg _) (by norm_num)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
    _ ≤ 2 := by norm_num

private theorem cross [Lor.PathCalc] {t : ℝ} (ht : 0 ≤ t) (hT : t + 8 ≤ T)
    (h : ∀ p ∈ earlySlab T, ‖a p - bg p‖ ≤ 1/1000)
    {x y : V 3} (hx : x ∈ disk) (hy : y ∈ disk) :
    a.wall.h.Chron (earlySlab T) (tx t x) (tx (t + 8) y) := by
  let v := tx 8 (y - x)
  let p := fun s : ℝ => tx t x + s • v
  have pe (s : ℝ) : p s = tx (t + s * 8) (x + s • (y - x)) := by
    unfold p v
    rw [← tx_smul, ← tx_add]
  have hp : MapsTo p (Icc 0 1) (earlySlab T) := by
    intro s hs
    rw [pe]
    refine ⟨convex_disk.add_smul_sub_mem hx hy hs,
      add_nonneg ht (mul_nonneg hs.1 (by norm_num)), ?_⟩
    change t + s * 8 ≤ T
    linarith only [hs.2, hT]
  refine ⟨p, Lor.PathCalc.timelikeOn_of_deriv (fun s _ => ?_) ?_, hp, ?_, ?_⟩
  · exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  · intro s hs
    have vel_eq : deriv p s = v := by
      have hd := ((hasDerivAt_id' s).smul_const v).const_add (tx t x)
      exact hd.deriv.trans (one_smul ℝ v)
    rw [vel_eq]
    change bil (a (p s)) v v < 0 ∧ (0 : ℝ) < 8
    refine ⟨?_, by norm_num⟩
    have d : rad (y - x) ≤ 2 := by
      linarith only [rad_sub_le y x, mem_disk.mp hx, mem_disk.mp hy]
    have b : bil (bg (p s)) v v ≤ -48 := bg_speed _ d _
    have k : bil (a (p s) - bg (p s)) v v ≤ 2 := perturb_speed _ (h _ (hp hs)) _ d
    rw [sub_bil] at k
    linarith only [b, k]
  · exact by rw [pe, zero_smul, add_zero, zero_mul, add_zero]
  · exact by rw [pe, one_mul, one_smul, add_sub_cancel]

private theorem arrive [Lor.PathCalc] (h₁ : 20 ≤ R.T₀) (h₂ : R.T₀ + 4 ≤ R.T)
    (hc : ∀ p ∈ earlySlab R.T₀, ‖a p - bg p‖ ≤ 1/1000)
    (hx : X.MG) {D} (hs : earlySlab R.T₀ ⊆ D) (hg : a.wall.Good ∞ D)
    {f} (hf : a.wall.Emb X.W ∞ D X.U f)
    (hp : p ∈ earlySlab (R.T₀/2)) :
    ∃ y ∈ X.face, (X.mark y).1 ≤ R.T - 1 ∧ X.h.Chron X.U (f p) y := by
  let q : cyl := (p 0 + 8, Classical.ofNonempty)
  have ht : p 0 + 8 ≤ R.T₀ := by linarith only [h₁, hp.2.2]
  have h := cross hp.2.1 ht hc (show sp p ∈ disk from hp.1) (sphere_mem_disk q.2)
  rw [tx_sp] at h
  have hq : cylMap q ∈ a.wall.face D :=
    ⟨hs h.right_mem, defZ_cylMap _⟩
  refine ⟨_, hf.face hq, ?_, hf.map_chron hg.toBasic hx.toBasic (h.mono hs)⟩
  rw [show X.mark _ = q from (hf.mark hq).trans (a.mark_cylMap q)]
  exact ht.trans (by linarith only [h₂])

/-! ## Gauges across the slab -/

private theorem sheet_subset (hT : 0 ≤ T) : sheet ⊆ earlySlab T := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨tx_mem_tube.mpr hx, le_rfl, hT⟩

private theorem wide_interval (hT : 0 ≤ T) {D : Set (V 4)}
    (hs : earlySlab T ⊆ D) (hd : RelOpen D tube) :
    ∃ I, IsOpen I ∧ I.OrdConnected ∧ Icc 0 T ⊆ I ∧ tube ∩ {p | p 0 ∈ I} ⊆ D := by
  obtain ⟨O, ho, rfl⟩ := hd.exists_open
  obtain ⟨U, V, hu, -, hi, hv, hs⟩ := generalized_tube_lemma
    (isCompact_Icc (a := 0) (b := T)) isCompact_disk
    (ho.preimage (continuous_fst.tx continuous_snd))
    (fun _ hx => (hs ⟨tx_mem_tube.mpr hx.2, hx.1⟩).2)
  refine ⟨connectedComponentIn U 0, hu.connectedComponentIn,
    isPreconnected_connectedComponentIn.ordConnected,
    isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr hT) hi,
    fun p hp => ⟨hp.1, ?_⟩⟩
  rw [← tx_sp p]
  exact hs (a := (p 0, sp p)) ⟨connectedComponentIn_subset _ _ hp.2, hv hp.1⟩

public theorem Raw.chart [Lor.PathTheory] [Lor.LimitAPI] [Sweep.PaneAPI]
    (ha : Raw T a) (hT : 0 ≤ T) (hx : X.MG) (he : X.data = a.data) :
    X.Match T a := by
  obtain ⟨D, hs, hd⟩ := ha
  obtain ⟨I, ho, hc, hi, hD⟩ := wide_interval hT hs hd.tube
  have h := hd.restrict hD ((RelOpen.refl tube).inter_open
    (ho.preimage (continuous_apply 0)))
  have hsub : earlySlab T ⊆ tube ∩ {p | p 0 ∈ I} := fun _ hp => ⟨hp.1, hi hp.2⟩
  have hsh := (sheet_subset hT).trans hsub
  refine ⟨_, hsub, h.thread, h.toGood, hx.terminal ⟨h.toGood, ?_, ?_⟩ he.symm⟩
  · exact (h.germ hsh).slice hsh
  · exact cauchy_slab hc (hi (left_mem_Icc.mpr hT)) h.goodOn h.temporal

public theorem Raw.cd (ha : Raw T a) (hp : p ∈ earlySlab T) {n : ℕ} :
    ContDiffAt ℝ n a p := by
  obtain ⟨D, hs, hd⟩ := ha
  obtain ⟨O, hD, ho⟩ := hd.regularNear
  exact (ho.contDiffAt (hD (hs hp))).of_le (WithTop.coe_le_coe.mpr le_top)

private theorem compact : IsCompact (earlySlab T) := by
  convert ((isCompact_Icc (a := 0) (b := T)).prod isCompact_disk).image
    (continuous_fst.tx continuous_snd) using 1
  ext p
  refine ⟨fun hp => ⟨(p 0, sp p), ⟨hp.2, hp.1⟩, tx_sp p⟩, ?_⟩
  rintro ⟨⟨_, _⟩, hx, rfl⟩
  exact ⟨tx_mem_tube.mpr hx.2, hx.1⟩

private theorem drained [Sweep.PaneAPI] (ha : Raw T a) :
    Sweep.Drained .unit a.wall.h (earlySlab T) where
  compact := compact
  sub _ hp := mem_disk.mp hp.1
  pos p hp h := by
    obtain ⟨D, hs, hd⟩ := ha
    rw [Sweep.Down, show Sweep.Drum.unit.tube = tube from Set.ext fun _ => mem_disk.symm]
    refine ⟨D ∩ {x | 0 < x 0}, inter_mem (hd.tube.mem p (hs hp))
      (mem_nhdsWithin_of_mem_nhds ((continuous_apply 0).continuousAt (lt_mem_nhds h))),
      fun y hy => ⟨hd.tube.subset hy.left_mem.1, (show 0 < y 0 from hy.left_mem.2).le,
        ((hy.mono inter_subset_left).temporal_le hd.temporal).trans hp.2.2⟩⟩
  neg _ hp h := False.elim (h.not_ge hp.2.1)

public theorem Raw.neighbors [InitialAPI] [Sweep.PaneAPI] [Sweep.Gloss]
    (ha : Raw T a) (hT : 0 ≤ T) (n : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ O, IData.Open O ∧ a.data ∈ O ∧
      ∀ d ∈ O, ∃ a' : Rep, a'.data = d ∧ Raw T a' ∧
        ∀ p ∈ earlySlab T, jnorm n (a' - a) p ≤ e := by
  obtain ⟨D, hs, hd⟩ := ha
  have hsh := sheet_subset hT
  have hg := hd.germ (hsh.trans hs)
  let P (d : IData) := ∃ a' : Rep, a'.data = d ∧ Raw T a' ∧
    ∀ p ∈ earlySlab T, jnorm n (a' - a) p ≤ e
  let m := Sweep.glossPrice n
  suffices ∃ r, 0 < r ∧ ∀ b : Rep, b.Germ → Rep.size (b - a) m < r → P b.data by
    obtain ⟨r, hr, h⟩ := this
    refine ⟨_, IData.open_ball hg m r, ⟨a, hg, rfl, ?_⟩, ?_⟩
    · simpa [Rep.size, jnorm_zero_fun] using hr
    · rintro _ ⟨_, h₁, rfl, h₂⟩
      exact h _ h₁ h₂
  by_contra! h
  let r : Hy ℝ := 1 / (UIdx.index + 1 : ℝ)
  have hr : Near (𝓝 0) r :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (near_atTop.mpr ev_index)
  choose b hb hs' hp using fun (i : UIdx) => h (@r i) (by unfold r; positivity)
  have hc : Near (𝓝 0) (fun [i : UIdx] => Rep.size (b i - a) m) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun i => ?_) (fun i => (hs' i).le)
    exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => jnorm_nonneg ..
  obtain ⟨U, c, hu, -, hc, hlim⟩ :=
    Sweep.Gloss.perturb_rep (k := n) (b := fun [i : UIdx] => b i)
      hd hs (drained ⟨D, hs, hd⟩) hsh hg rfl (Eventually.of_forall hb) hc
  have ht : TendsCOn n uf @c a (earlySlab T) := hlim
  have hsmall := (ht.tendsto_jnorm_sub compact le_rfl).eventually (ge_mem_nhds he)
  obtain ⟨i, ⟨h₁, h₂⟩, he⟩ := (hc.and hsmall.curry).exists
  exact hp i ⟨@c i, h₂, ⟨U, hu, h₁⟩, fun _ hx => subset_of_mem_nhdsSet he hx⟩

/-! ## Uniform stress comparison -/

private def Bound (k : ℕ) (T : ℝ) (a : Rep) (e : ℝ) : Prop :=
  ∀ p ∈ earlySlab T, jnorm (k + 10) a p ≤ e

private structure Gauge (k : ℕ) (δ T : ℝ) (a : Rep) (X : Universe) : Prop where
  mg : X.MG
  chart : X.Match T a
  bound : Bound k T (a - bg) δ

private structure Control (k : ℕ) (δ C : ℝ) : Prop where
  small : δ ≤ Scale.tol k
  one : 1 ≤ C
  solo {T : ℝ} {a : Rep} {X : Universe} : Gauge k δ T a X →
    ∀ q : cyl, q.1 ∈ Icc 0 T → stressSize k X.stress q ≤ Scale.tol k
  pair {T e : ℝ} {a b : Rep} {X Y : Universe} : Gauge k δ T a X → Gauge k δ T b Y →
    0 ≤ T → 0 ≤ e → Bound k T (a - b) e →
    (∀ q : cyl, q.1 ∈ Icc 0 T → stressSize k (X.stress - Y.stress) q ≤ C * e) ∧
    ‖X.data.charges - Y.data.charges‖ ≤ C * e

variable {δ C : ℝ} {q : cyl}

private theorem cyl_mem (hq : q.1 ∈ Icc 0 T) : cylMap q ∈ earlySlab T :=
  ⟨defZ_nonneg.mp (defZ_cylMap q).ge, hq⟩

private theorem Gauge.dom (h : Gauge k δ T a X) (hq : q.1 ∈ Icc 0 T) : q ∈ X.dom := by
  obtain ⟨_, hs, -, -, _, hf, -⟩ := h.chart.slab
  exact ⟨_, hf.face ⟨hs (cyl_mem hq), defZ_cylMap q⟩,
    (hf.mark ⟨hs (cyl_mem hq), defZ_cylMap q⟩).trans (a.mark_cylMap q)⟩

private theorem size_congr {f g : cyl → Mat 3 3} (he : f =ᶠ[𝓝 q] g) :
    stressSize k f q = stressSize k g q :=
  jnorm_congr (cyl.inChart_congr he (cyl.mem q))

private theorem norm_le_size (f : cyl → Mat 3 3) (k : ℕ) (q : cyl) :
    ‖f q‖ ≤ stressSize k f q := by
  rw [← cyl.inChart_center f q]
  exact norm_le_jnorm ..

section
variable [Wall.FGAPI]

private theorem Gauge.at (h : Gauge k δ T a X) (hq : q.1 ∈ Icc 0 T) :
    ∃ D, a.wall.Good ∞ D ∧ cylMap q ∈ D ∧ X.stress =ᶠ[𝓝 q] a.stress := by
  obtain ⟨D, hs, -, hg, f, hf, -⟩ := h.chart.slab
  have hp := a.isParam hg.toDirichlet
  refine ⟨D, hg, hs (cyl_mem hq), ?_⟩
  filter_upwards [hp.isOpen.eventually_mem (show q ∈ _ from hs (cyl_mem hq))] with r hr
  have hd : r ∈ a.wall.dom D := by rw [a.dom_eq]; exact hr
  exact ((hg.stressIn_eq hp hr).trans (hf.stress_eq hg h.mg.toGood (by decide) hd)).symm

private theorem Gauge.onCut (h : Gauge k δ T a X) (hT : 0 ≤ T) : Charge.OnCut X.stress 0 := by
  have hh := h.mg.toGood.isStress (r := 0) (by decide) (by decide)
  exact fun n => hh.tensorAt (0, n) (h.dom (left_mem_Icc.mpr hT))

private theorem control [InitialAPI] [GeoCurveTheory] [Charge.API] (k : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ Control k δ C := by
  obtain ⟨r, hr, S, hS, hs⟩ := Rep.stress_lip k
  obtain ⟨L, hL, hl⟩ := Charge.API.lip
  have ht : 0 < Scale.tol k := by unfold Scale.tol; positivity
  let δ := min (min r (Scale.tol k)) (Scale.tol k / S)
  have hδ : δ ≤ r := (min_le_left ..).trans (min_le_left ..)
  refine ⟨δ, max (max S (L*S)) 1, by unfold δ; positivity,
    ⟨(min_le_left ..).trans (min_le_right ..), le_max_right .., ?_, ?_⟩⟩
  · intro T a X h q hq
    obtain ⟨_, ha, hqa, hx⟩ := h.at hq
    have hc := h.bound _ (cyl_mem hq)
    have hi := hs ha good_bg q hqa (cyl_mem hq).1 (hc.trans hδ)
      (by simpa [jnorm_zero_fun] using hr.le)
    rw [stress_bg, sub_zero] at hi
    rw [size_congr hx]
    exact hi.trans ((le_div_iff₀' hS).mp (hc.trans (min_le_right ..)))
  · intro T e a b X Y hx hy hT he hc
    have hp (q : cyl) (hq : q.1 ∈ Icc 0 T) :
        stressSize k (X.stress - Y.stress) q ≤ S * e := by
      obtain ⟨_, ha, hqa, hxa⟩ := hx.at hq
      obtain ⟨_, hb, hqb, hyb⟩ := hy.at hq
      have hm := cyl_mem hq
      rw [size_congr (hxa.sub hyb)]
      exact (hs ha hb q hqa hqb ((hx.bound _ hm).trans hδ)
        ((hy.bound _ hm).trans hδ)).trans (mul_le_mul_of_nonneg_left (hc _ hm) hS.le)
    refine ⟨fun q hq => (hp q hq).trans (mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (le_max_left ..)) he), ?_⟩
    have hz := hl (hx.onCut hT) (hy.onCut hT) (S * e) fun n =>
      (norm_le_size (X.stress - Y.stress) k (0, n)).trans (hp _ (left_mem_Icc.mpr hT))
    rw [← mul_assoc] at hz
    rw [show X.data.charges = _ from hx.mg.slice.charges hx.mg.toGood,
      show Y.data.charges = _ from hy.mg.slice.charges hy.mg.toGood]
    exact hz.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..)) he)

end

/-! ## Comparison to a common profile -/

private theorem tri {c : Rep} (ha : ContDiffAt ℝ k a p) (hb : ContDiffAt ℝ k b p)
    (hc : ContDiffAt ℝ k c p) :
    jnorm k (a - c) p ≤ jnorm k (a - b) p + jnorm k (b - c) p := by
  rw [← sub_add_sub_cancel a b c]
  exact jnorm_add (ha.sub hb) (hb.sub hc)

private theorem flip : jnorm k (a - b) p = jnorm k (b - a) p := by
  rw [← jnorm_neg, neg_sub]

private theorem Ready.time (hr : Ready R k δ C s) : 0 ≤ R.T₀ :=
  le_trans (by norm_num : (0 : ℝ) ≤ 20) hr.room

private structure Shot (R : Scale) (k : ℕ) (δ C : ℝ) (s : Levels) (b a : Rep)
    (X : Universe) : Prop extends Frame k R.T₀ b (2*s.e) a where
  ready : Ready R k δ C s
  profile : Profile k R.T₀ s b
  mg : X.MG
  data : X.data = a.data

namespace Shot

variable (h : Shot R k δ C s b a X)
include h

private theorem bound : Bound k R.T₀ (a - bg) (2*s.u) := by
  intro p hp
  apply (tri (h.raw.cd hp) (h.profile.cd _ hp) (contDiff_bg _).contDiffAt).trans
  exact (add_le_add (h.close _ hp) (h.profile.upper _ hp)).trans
    (by linarith only [h.ready.e_u, h.ready.err_pos])

private theorem witness :
    ∃ p ∈ sheet, rad (sp p) < 2/3 ∧
      s.l / 2 ≤ jnorm 0 (a - bg) p ∧ s.b / 2 ≤ jnorm 1 (a - bg) p := by
  obtain ⟨p, hp, hr, hl, hb⟩ := h.profile.lower
  have hs := sheet_subset h.ready.time hp
  have ht (j) (hj : j ≤ k + 10) : jnorm j (b - bg) p ≤ 2*s.e + jnorm j (a - bg) p := by
    apply (tri ((h.profile.cd _ hs).of_le (by exact_mod_cast hj)) (h.raw.cd hs)
      (contDiff_bg _).contDiffAt).trans
    rw [flip]
    exact add_le_add ((jnorm_mono hj).trans (h.close _ hs)) le_rfl
  exact ⟨p, hp, hr,
    by linarith only [hl.trans (ht 0 (by omega)), h.ready.e_l],
    by linarith only [hb.trans (ht 1 (by omega)), h.ready.e_b]⟩

private theorem reached {y : ℝ} (hy : s.b / 2 ≤ y) : (k : ℝ) ≤ R.T₀ * y^2 :=
  h.ready.gap.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith only [h.ready.e_b, h.ready.err_pos]) hy 2)
    h.ready.time)

private theorem size (j : ℕ) (hj : j ≤ k) :
    s.l / 2 ≤ a.eps j ∧ a.eps j ≤ 2*s.u ∧ (1 ≤ j → s.b / 2 ≤ a.eps j) := by
  have hj' : j ≤ k + 10 := by omega
  have hup (p) : (⨆ _ : p ∈ sheet, jnorm j (a - bg) p) ≤ 2*s.u :=
    Real.iSup_le (fun hp => (jnorm_mono hj').trans
      (h.bound _ (sheet_subset h.ready.time hp)))
      (by linarith only [h.ready.e_u, h.ready.err_pos])
  obtain ⟨p, hp, _, hl, hb⟩ := h.witness
  have hle : jnorm j (a - bg) p ≤ a.eps j := by
    refine le_ciSup_of_le ⟨2*s.u, ?_⟩ p (by rw [ciSup_pos hp])
    rintro _ ⟨_, rfl⟩
    exact hup _
  exact ⟨(hl.trans (jnorm_mono (Nat.zero_le j))).trans hle, ciSup_le hup,
    fun hj => (hb.trans (jnorm_mono hj)).trans hle⟩

variable [Lor.PathTheory] [Lor.LimitAPI] [Sweep.PaneAPI]

private theorem gauge : Gauge k δ R.T₀ a X :=
  ⟨h.mg, h.raw.chart h.ready.time h.mg h.data, fun _ hp => (h.bound _ hp).trans h.ready.crude⟩

variable [InitialAPI]

private theorem fits (hc : Control k δ C) : R.Fits k X a := by
  have g := h.gauge
  have hs (p) (hp : p ∈ earlySlab R.T₀) : ‖a p - bg p‖ ≤ 1/1000 :=
    (norm_le_jnorm _ (a - bg) p).trans ((g.bound _ hp).trans (hc.small.trans (by
      rw [Scale.tol, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_add_of_nonneg_left (Nat.cast_nonneg _)))))
  refine {
    mg := h.mg
    admissible := h.mg.slice.admissible h.mg.toLocal
    chart := g.chart
    wall := g.dom
    small := fun _ hp => (jnorm_mono (Nat.le_add_right k 10)).trans
      ((g.bound _ hp).trans hc.small)
    small_stress := hc.solo g
    eps_lower := fun j hj => h.ready.low.trans (h.size j hj).1
    eps_upper := fun j hj => (h.size j hj).2.1.trans h.ready.high
    gap := fun j hj hj' => h.reached ((h.size j hj).2.2 hj')
    lit := let ⟨p, hp, hr, hl, hb⟩ := h.witness; ⟨p, hp, hr, h.ready.low.trans hl, h.reached hb⟩
    early := fun _ hd hg _ hf _ => arrive h.ready.room h.ready.later hs h.mg hd hg hf
    reach := ?_
  }
  obtain ⟨D, hd, -, hg, f, hf, he⟩ := g.chart.slab
  rintro _ ⟨x, hx, rfl⟩
  rw [← he hx]
  exact arrive h.ready.room h.ready.later hs h.mg hd hg hf
    (sheet_subset (div_nonneg h.ready.time zero_le_two) ⟨x, hx, rfl⟩)

private theorem agrees (hc : Control k δ C) (hr : Shot R k δ C s b R.a R.ref) :
    R.Agrees k X a := by
  have hm : Bound k R.T₀ (a - R.a) (4*s.e) := by
    intro p hp
    apply (tri (h.raw.cd hp) (h.profile.cd _ hp) (hr.raw.cd hp)).trans
    rw [flip (a := b)]
    linarith only [h.close _ hp, hr.close _ hp]
  have he := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h.ready.err_pos.le
  obtain ⟨hst, hch⟩ := hc.pair h.gauge hr.gauge h.ready.time he hm
  refine ⟨h.fits hc, fun p hp => ?_, fun q hq => (hst q hq).trans h.ready.error,
    hch.trans h.ready.error⟩
  apply (jnorm_mono (Nat.le_add_right k 10)).trans ((hm _ hp).trans ?_)
  exact (le_mul_of_one_le_left he hc.one).trans h.ready.error

end Shot

/-- Constants for comparison and open agreement. -/
public theorem sync [Lor.PathTheory] [Lor.LimitAPI] [InitialAPI] [Wall.FGAPI] [Charge.API]
    [Sweep.PaneAPI] [Sweep.Gloss] [GeoCurveTheory] (k : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {R : Scale} {s : Levels} {b : Rep}, Ready R k δ C s → Profile k R.T₀ s b →
        R.ref.MG → R.ref.data = R.a.data → Frame k R.T₀ b s.e R.a →
        R.Good k ∧ ∀ a, Frame k R.T₀ b s.e a → R.Zone k a.data := by
  obtain ⟨δ, C, hδ, hc⟩ := control k
  refine ⟨δ, C, hδ, zero_lt_one.trans_le hc.one, ?_⟩
  intro R s b hr hp hx he hf
  have hs : Shot R k δ C s b R.a R.ref :=
    ⟨⟨hf.raw, fun _ h => (hf.close _ h).trans (by linarith only [hr.err_pos])⟩, hr, hp, hx, he⟩
  refine ⟨⟨hs.fits hc, hr.positive, hr.smallEnergy, hr.room, hr.later,
    hr.clock₀, hr.clock, hr.m_pos, hr.tiny, hr.reverse⟩, fun a ha => ?_⟩
  obtain ⟨O, ho, hao, hn⟩ := ha.raw.neighbors hr.time (k + 10) hr.err_pos
  refine ⟨O, ho, hao, fun X hx hxo => ?_⟩
  obtain ⟨a', he, ha', hn⟩ := hn _ hxo
  refine ⟨a', Shot.agrees ⟨⟨ha', fun p h => ?_⟩, hr, hp, hx, he.symm⟩ hc hs⟩
  rw [two_mul]
  exact (tri (ha'.cd h) (ha.raw.cd h) (hp.cd _ h)).trans
    (add_le_add (hn p h) (ha.close p h))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Comparison
