module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Heat.Pane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.HarmonicBasic

/-! # Sweep with forcing

A radius-r fixed point for the Lipschitz approximation to one prox step.
Consider the iteration
`u ↦ [disk u, f]_δ`
where disk takes W center on each pseudohyperbolic disk.
It is a strict contraction in sup-distance. Lipschitz and movement bounds
from hyperbolic disk couplings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

namespace Modular.Heat
open scoped UpperHalfPlane MatrixGroups

variable {r : ℝ} {L : ℝ≥0}
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
  {f g : ℍ → X}

namespace Tiny
variable (hr : Tiny r)
include hr

lemma rho_pos : 0 < rho r := div_pos (pow_pos hr.pos _) time_pos

lemma rho_le : rho r ≤ r := by
  rw [rho, div_le_iff₀ time_pos, time]
  nlinarith [hr.pos,hr.2]

lemma delta_pos : 0 < delta r := div_pos hr.rho_pos (add_pos one_pos hr.rho_pos)

lemma delta_le : delta r ≤ rho r :=
  div_le_self hr.rho_pos.le (le_add_of_nonneg_right hr.rho_pos.le)

lemma delta_mem : delta r ∈ Icc (0:ℝ) 1 :=
  ⟨hr.delta_pos.le,hr.delta_le.trans (hr.rho_le.trans hr.one.le)⟩

lemma delta_sub : 0 ≤ 1 - delta r := sub_nonneg.mpr hr.delta_mem.2

lemma delta_eq : 1 - delta r = 1/(1+rho r) := by
  have := hr.rho_pos
  rw [delta]; field_simp; ring

lemma stretch_combo {x : ℝ} (hx : 0 ≤ x) :
    (1 - delta r) * (2 * stretch r * x) + delta r * x ≤ 2*x := by
  have hc : (1 - delta r) * (2 * stretch r) + delta r ≤ 2 := by
    rw [hr.delta_eq, delta]
    have := hr.rho_pos
    field_simp
    rw [rho,time]
    nlinarith [hr.stretch_bounds.2]
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right hc hx

end Tiny

lemma center_reparam {b : ℂ → X} (hb : ContinuousOn b W.edge)
    {p : ℂ → ℂ} (hp : HolOn p W.disk) (hn : ∀ z ∈ W.disk, ‖p z‖ = ‖z‖) :
    W.center (b ∘ p) = W.center b := by
  have h₁ : MapsTo p W.edge W.edge := fun z hz ↦ mem_sphere_zero_iff_norm.mpr
    ((hn z (sphere_subset_closedBall hz)).trans (mem_sphere_zero_iff_norm.mp hz))
  have h₂ : MapsTo p W.inner W.inner := fun z hz ↦ mem_ball_zero_iff.mpr
    ((hn z (ball_subset_closedBall hz)).trans_lt (mem_ball_zero_iff.mp hz))
  have h₃ : MapsTo p W.disk W.disk := fun z hz ↦ mem_closedBall_zero_iff.mpr
    ((hn z hz).trans_le (mem_closedBall_zero_iff.mp hz))
  have h := (W.extend_isDisk hb).comp hp.continuousOn (hp.mono ball_subset_closedBall) h₂ h₃
  rw [← W.center_congr h.boundary (g:=b ∘ p) (fun z hz ↦ W.extend_edge hb (h₁ hz)),
    h.center, Function.comp_apply, show p 0 = 0 by simpa using hn 0 W.zero_disk]
  rfl

lemma center_antipode {b : ℂ → X} (hb : ContinuousOn b W.edge) {x : X} {d : ℝ}
    (h : ∀ z ∈ W.edge, dist x (b z) + dist x (b (-z)) ≤ 2*d) :
    dist x (W.center b) ≤ d := by
  let a z := dist x (W.extend b z)
  have hs : SubOn a W.inner := fun z hz ↦ (W.at_const x z).dist ((W.extend_isDisk hb).on z hz)
  have hc : ContinuousOn a W.disk := (continuous_const.dist continuous_id).comp_continuousOn (W.extend_isDisk hb).continuousOn
  have hs₂ : SubOn (fun z ↦ a (-z)) W.inner := fun z hz ↦
    (hs _ (by simpa [W.inner] using hz)).comp holAt_id.neg
  have hc₂ : ContinuousOn (fun z ↦ a (-z)) W.disk :=
    hc.comp continuousOn_id.neg fun z hz ↦ by simpa [W.disk] using hz
  have hm := (hs.add hs₂).disk_max (hc.add hc₂) (M:=2*d) (fun z hz ↦ by
    change dist x (W.extend b z) + dist x (W.extend b (-z)) ≤ _
    rw [W.extend_edge hb hz, W.extend_edge hb (show -z ∈ W.edge by simpa [W.edge] using hz)]
    exact h z hz) 0 W.zero_disk
  change a 0 + a (-0) ≤ _ at hm
  rw [neg_zero] at hm
  change a 0 ≤ d; linarith

variable (hr : Tiny r)
include hr

omit [CAT0 X] [CompleteSpace X] [WSpace X] in
lemma boundary_cont (hf : Continuous f) (p) : ContinuousOn (f ∘ pane r p) W.edge :=
  hf.comp_continuousOn (hr.cont p)

lemma disk_dist (hf : Continuous f) (hg : Continuous g) {D : ℝ} (h : ∀ z, dist (f z) (g z) ≤ D)
    (p) : dist (disk r f p) (disk r g p) ≤ D :=
  W.center_dist_le (boundary_cont hr hf p) (boundary_cont hr hg p) fun _ _ ↦ h _

lemma disk_lip (hf : LipschitzWith L f) (p q) :
    dist (disk r f p) (disk r f q) ≤ L * (stretch r * dist p q) := by
  obtain ⟨u,hu,h⟩ := pane_couple hr p q
  have hol : HolOn (fun z ↦ z * u) W.disk := fun _ _ ↦ holAt_id.mul holAt_const
  have hmap : MapsTo (· * u) W.edge W.edge := fun z hz ↦ by simpa [W.edge, hu] using hz
  have hp := boundary_cont hr hf.continuous p
  have hq := boundary_cont hr hf.continuous q
  rw [disk,disk, ← center_reparam hq hol (by simp [hu])]
  refine W.center_dist_le hp (hq.comp (hol.continuousOn.mono sphere_subset_closedBall) hmap) (fun z hz ↦ ?_)
  exact (hf.dist_le_mul ..).trans (mul_le_mul_of_nonneg_left (h z hz) L.coe_nonneg)

lemma update_lip (hf : LipschitzWith L f) (hg : LipschitzWith (2*L) g) :
    LipschitzWith (2*L) (update r f g) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ (dist_mix_mix_le hr.delta_mem ..).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (disk_lip hr hg p q) hr.delta_sub)
      (mul_le_mul_of_nonneg_left (hf.dist_le_mul p q) hr.delta_pos.le)).trans ?_)
  push_cast
  convert! hr.stretch_combo (x:=L * dist p q) (by positivity) using 1 <;> ring

lemma update_dist {f' g' : ℍ → X} (hg : Continuous g) (hg' : Continuous g')
    {D : ℝ} (h : ∀ z, dist (g z) (g' z) ≤ D) (p) :
    dist (update r f g p) (update r f' g' p) ≤
      (1-delta r)*D + delta r * dist (f p) (f' p) :=
  (dist_mix_mix_le hr.delta_mem ..).trans
    (add_le_add (mul_le_mul_of_nonneg_left (disk_dist hr hg hg' h p) hr.delta_sub) le_rfl)

def run (r : ℝ) (f : ℍ → X) (n : ℕ) : ℍ → X := (update r f)^[n] f

omit hr in
lemma run_succ (n) : run r f (n+1) = update r f (run r f n) := Function.iterate_succ_apply' ..

lemma run_lip (hf : LipschitzWith L f) (n) : LipschitzWith (2*L) (run r f n) := by
  induction n with
  | zero => exact hf.weaken (by rw [two_mul]; exact le_self_add)
  | succ n ih => rw [run_succ]; exact update_lip hr hf ih

lemma run_cosh (hf : LipschitzWith L f) (q : ℍ) (n : ℕ) (p : ℍ) :
    dist (f q) (run r f n p) ≤ 2*(L * Real.cosh (dist p q)) := by
  have h0 z : dist (f q) (f z) ≤ L * Real.cosh (dist z q) := by
    apply (hf.dist_le_mul ..).trans
    rw [dist_comm]
    exact mul_le_mul_of_nonneg_left ((Real.self_le_sinh_iff.mpr dist_nonneg).trans (Real.sinh_lt_cosh _).le)
      L.coe_nonneg
  induction n generalizing p with
  | zero => exact (h0 p).trans (by rw [two_mul]; simp [Real.cosh_pos])
  | succ n ih =>
    rw [run_succ]
    refine (dist_mix_le hr.delta_mem ..).trans (le_trans
      (add_le_add (mul_le_mul_of_nonneg_left ?_ hr.delta_sub)
        (mul_le_mul_of_nonneg_left (h0 p) hr.delta_pos.le))
      (hr.stretch_combo (by positivity)))
    refine center_antipode (boundary_cont hr (run_lip hr hf n).continuous p) fun z hz ↦
      (add_le_add (ih _) (ih _)).trans ?_
    rw [← mul_add, ← mul_add, pane_cosh hr p q hz]
    exact le_of_eq (by ring)

lemma run_move (hf : LipschitzWith L f) (n : ℕ) (p) : dist (f p) (run r f n p) ≤ 2*L := by
  simpa using run_cosh hr hf p n p

def err (r : ℝ) (L : ℝ≥0) (n : ℕ) : ℝ := (1-delta r)^n * (2*L)

lemma tendsto_err : Tendsto (err r L) atTop (𝓝 0) := by
  unfold err
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.delta_sub (by linarith [hr.delta_pos])).mul_const
    (2*(L:ℝ))

lemma run_err (hf : LipschitzWith L f) {n m : ℕ} (h : n ≤ m) (p) :
    dist (run r f n p) (run r f m p) ≤ err r L n := by
  induction n generalizing m p with
  | zero => simpa [err,run] using run_move hr hf m p
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [run_succ, run_succ]
      apply (update_dist hr (run_lip hr hf _).continuous (run_lip hr hf _).continuous
        (ih (m:=m) (by omega)) p).trans
      simp [err,pow_succ',mul_assoc]

lemma tendsto_sweep (hf : LipschitzWith L f) (p) :
    Tendsto (fun n ↦ run r f n p) atTop (𝓝 (sweep r f p)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff'.mpr (fun ε hε ↦ ?_))
  obtain ⟨n,hn⟩ := ((tendsto_err hr (L:=L)).eventually (gt_mem_nhds hε)).exists
  exact ⟨n,fun m hm ↦ by rw [dist_comm]; exact (run_err hr hf hm p).trans_lt hn⟩

lemma sweep_err (hf : LipschitzWith L f) (n : ℕ) (p) :
    dist (run r f n p) (sweep r f p) ≤ err r L n :=
  le_of_tendsto (tendsto_const_nhds.dist (tendsto_sweep hr hf p))
    ((eventually_ge_atTop n).mono (fun _ hm ↦ run_err hr hf hm p))

lemma sweep_move (hf : LipschitzWith L f) (p) : dist (sweep r f p) (f p) ≤ 2*L := by
  rw [dist_comm]
  exact le_of_tendsto (tendsto_const_nhds.dist (tendsto_sweep hr hf p))
    (.of_forall fun _ ↦ run_move hr hf _ _)

omit hr [CAT0 X] [CompleteSpace X] [WSpace X] in
lemma lip_limit {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℍ → X}
    (hl : ∀ᶠ i in l, LipschitzWith L (F i)) (ht : ∀ z, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) :
    LipschitzWith L f :=
  LipschitzWith.of_dist_le_mul fun x y ↦
    le_of_tendsto ((ht x).dist (ht y)) (hl.mono fun _ hi ↦ hi.dist_le_mul x y)

lemma sweep_lip (hf : LipschitzWith L f) : LipschitzWith (2*L) (sweep r f) :=
  lip_limit (.of_forall (run_lip hr hf)) (tendsto_sweep hr hf)

section
variable {ι : Type*} {l : Filter ι} [l.NeBot] {F G : ι → ℍ → X}

omit hr [CAT0 X] [CompleteSpace X] [WSpace X] in
lemma uniform_limit (hl : ∀ᶠ i in l, LipschitzWith L (F i))
    (ht : ∀ z, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) :
    TendstoLocallyUniformly F f l := by
  refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε x ↦
    ⟨{y | L*dist y x < ε/3}, (isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by simpa using (show 0 < ε/3 by positivity)), ?_⟩
  filter_upwards [hl,Metric.tendsto_nhds.mp (ht x) (ε/3) (by positivity)]
    with i hi h y (hy : L*dist y x < ε/3)
  linarith [(lip_limit hl ht).dist_le_mul y x, hi.dist_le_mul y x,
    dist_triangle (f y) (f x) (F i y), dist_triangle_right (f x) (F i y) (F i x),
    dist_comm (f x) (F i x)]

lemma disk_limit (hl : ∀ᶠ i in l, LipschitzWith L (F i))
    (ht : ∀ z, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) (p) :
    Tendsto (fun i ↦ disk r (F i) p) l (𝓝 (disk r f p)) := by
  refine W.center_tendsto (boundary_cont hr (lip_limit hl ht).continuous p)
    (hl.mono fun _ hi ↦ boundary_cont hr hi.continuous p) ?_
  have hk := (isCompact_sphere ..).image_of_continuousOn (hr.cont p)
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
    (uniform_limit hl ht).tendstoLocallyUniformlyOn
  exact (hu.comp (pane r p)).mono (subset_preimage_image ..)

lemma update_limit (hf : ∀ z, Tendsto (fun i ↦ F i z) l (𝓝 (f z)))
    (hl : ∀ᶠ i in l, LipschitzWith L (G i))
    (hg : ∀ z, Tendsto (fun i ↦ G i z) l (𝓝 (g z))) (p) :
    Tendsto (fun i ↦ update r (F i) (G i) p) l (𝓝 (update r f g p)) :=
  OAI.NumberTheory.BirchSwinnertonDyer.Filter.Tendsto.catMix
    tendsto_const_nhds (disk_limit hr hl hg p) (hf p)

lemma run_limit (hl : ∀ᶠ i in l, LipschitzWith L (F i))
    (ht : ∀ z, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) (n : ℕ) (p) :
    Tendsto (fun i ↦ run r (F i) n p) l (𝓝 (run r f n p)) := by
  induction n generalizing p with
  | zero => exact ht p
  | succ n ih =>
    simp_rw [run_succ]
    exact update_limit hr ht (hl.mono fun _ hi ↦ run_lip hr hi n) ih p

lemma sweep_limit (hl : ∀ᶠ i in l, LipschitzWith L (F i))
    (ht : ∀ z, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) (p) :
    Tendsto (fun i ↦ sweep r (F i) p) l (𝓝 (sweep r f p)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨n,hn⟩ := ((tendsto_err hr (L:=L)).eventually (gt_mem_nhds hε')).exists
  change err r L n < ε/3 at hn
  filter_upwards [hl,Metric.tendsto_nhds.mp (run_limit hr hl ht n p) _ hε'] with i hi h
  apply (dist_triangle4 _ (run r (F i) n p) (run r f n p) _).trans_lt
  rw [dist_comm]
  linarith [sweep_err hr hi n p,sweep_err hr (lip_limit hl ht) n p]

end

lemma sweep_fixed (hf : LipschitzWith L f) :
    update r f (sweep r f) = sweep r f := by
  funext p
  refine tendsto_nhds_unique (update_limit hr (F:=fun _ ↦ f) (fun _ ↦ tendsto_const_nhds)
    (.of_forall (run_lip hr hf)) (tendsto_sweep hr hf) p) ?_
  have ht := (tendsto_sweep hr hf p).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, run_succ] using ht

/-- The W extension used as a comparison field. -/
def patchwork (r : ℝ) (f : ℍ → X) (p : ℍ) : ℂ → X :=
  W.extend (sweep r f ∘ pane r p)

lemma sweep_formula (hf : LipschitzWith L f) (p) :
    sweep r f p = mix (delta r) (patchwork r f p 0) (f p) :=
  congrFun (sweep_fixed hr hf).symm p

lemma patchwork_isDisk (hf : LipschitzWith L f) (p) : W.IsDisk (patchwork r f p) :=
  W.extend_isDisk (boundary_cont hr (sweep_lip hr hf).continuous p)

lemma patchwork_edge (hf : LipschitzWith L f) (p) :
    EqOn (patchwork r f p) (sweep r f ∘ pane r p) W.edge :=
  W.extend_edge (boundary_cont hr (sweep_lip hr hf).continuous p)

lemma patchwork_nice (hf : LipschitzWith L f) (p) : ∀ z ∈ W.inner, NiceAt (patchwork r f p) z := by
  obtain ⟨_,hc⟩ := hr.lip p
  exact W.extend_nice (((sweep_lip hr hf).comp_lipschitzOnWith hc).mono sphere_subset_closedBall)

lemma patchwork_dist (hf : LipschitzWith L f) (p) :
    ∀ z ∈ W.disk, dist (patchwork r f p z) (sweep r f p) ≤ 8*r*L := by
  refine (patchwork_isDisk hr hf p).dist_le (W.isDisk_const _) (fun z hz ↦ ?_)
  rw [patchwork_edge hr hf p hz]
  apply ((sweep_lip hr hf).dist_le_mul ..).trans
  push_cast
  nlinarith [pane_move hr p (sphere_subset_closedBall hz), L.coe_nonneg]

lemma sweep_mem (hf : LipschitzWith L f) {s : Set X} (hs : W.Stable s) (h : ∀ p, f p ∈ s) (p) :
    sweep r f p ∈ s := by
  refine hs.closed.mem_of_tendsto (tendsto_sweep hr hf p) (.of_forall fun n ↦ ?_)
  induction n generalizing p with
  | zero => exact h p
  | succ n ih =>
    rw [run_succ]
    exact hs.mix.mix_mem hr.delta_mem (hs.center_mem (boundary_cont hr (run_lip hr hf n).continuous p)
      (fun z _ ↦ ih _)) (h p)

lemma patchwork_mem (hf : LipschitzWith L f) {s : Set X} (hs : W.Stable s)
    (h : ∀ p, f p ∈ s) (p) : MapsTo (patchwork r f p) W.disk s :=
  hs.extend_mem (boundary_cont hr (sweep_lip hr hf).continuous p)
    (fun _ _ ↦ sweep_mem hr hf hs h _)

lemma sweep_dist (hf : LipschitzWith L f) {L' : ℝ≥0} (hg : LipschitzWith L' g)
    {D : ℝ} (h : ∀ z, dist (f z) (g z) ≤ D) (p) :
    dist (sweep r f p) (sweep r g p) ≤ D := by
  refine le_of_tendsto ((tendsto_sweep hr hf p).dist (tendsto_sweep hr hg p))
    (.of_forall fun n ↦ ?_)
  induction n generalizing p with
  | zero => exact h p
  | succ n ih =>
    rw [run_succ, run_succ]
    apply (update_dist hr (run_lip hr hf n).continuous (run_lip hr hg n).continuous ih p).trans
    nlinarith [h p, hr.delta_pos]

end Modular.Heat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
