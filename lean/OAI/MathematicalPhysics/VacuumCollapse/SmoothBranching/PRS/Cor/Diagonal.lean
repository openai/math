module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cor.Statement
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Stability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Diagonal over regular tangent experiments

Proof for "Independent limits of the two radiation fields".
We take placements of resolved spacetimes,
then diagonalize weighted jet tests including at the singular scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cor

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

section
open SmoothBranching.Extensions
open _root_.Set _root_.Filter Topology
open scoped Matrix.Norms.Elementwise _root_.ContDiff
open ADS ADS.Tangent

/-! ## Smooth convergence and jet tests -/

section

variable {ι A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {l : Filter ι} {ε : ℝ}

lemma jets_near {f : ι → A → B} {g : A → B} {x : A}
    (h : TendsCAt ∞ l f g x) (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ z in l ×ˢ 𝓝 x, JetClose k ε (f z.1) g z.2 := by
  refine (eventually_all_finite (finite_Iic k)).mpr fun j _ => ?_
  have hj : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top)
  have ht := ((h.tendsto_jet j hj).sub
    (h.contDiffAt.tendsCAt.tendsto_jet j hj)).norm
  rw [sub_self, norm_zero] at ht
  exact ht.eventually (gt_mem_nhds hε)

lemma jets {K : Set A} (hK : IsCompact K) {f : ι → A → B} {g : A → B}
    (h : ∀ x ∈ K, TendsCAt ∞ l f g x) (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K, JetClose k ε (f i) g x :=
  hK.eventually_all fun x hx => jets_near (h x hx) k hε

/-- Compact tests in preferred hemisphere charts. -/
lemma traces {f : ι → Signal} {g : Signal}
    (h : ∀ x, cyl.TendsTensorAt ∞ l f g x)
    {K : Set cyl} (hK : IsCompact K) (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K, TraceClose k ε (f i) g x := by
  suffices ∀ᶠ i in l, ∀ b, ∀ x ∈ K, sph.side x.2 = b → TraceClose k ε (f i) g x from
    this.mono fun _ hi x hx => hi _ x hx rfl
  refine eventually_all.mpr fun b => ?_
  let a : cyl := (0, sph.pole b)
  let s := K ∩ {x : cyl | 1 ≤ sph.denom b x.2.1}
  have hs : IsCompact s := hK.inter_right (isClosed_le continuous_const
    ((sph.contDiff_denom b 1).continuous.comp (continuous_subtype_val.comp continuous_snd)))
  have hm (x : cyl) (hx : x ∈ s) : x ∈ (cyl.chart a).source := by
    have ht : x.2 ∈ ((sph 2).chart (sph.pole b)).source := by
      rw [sph.chart, sph.side_pole]
      exact (zero_lt_one.trans_le hx.2).ne'
    exact ⟨⟨trivial, ht⟩, trivial⟩
  have hc := hs.image_of_continuousOn
    ((cyl.chart a).continuousOn.mono (fun x hx => hm x hx))
  have he := jets hc (by rintro _ ⟨x, hx, rfl⟩; exact h x a (hm x hx)) k hε
  filter_upwards [he] with i hi x hx hb
  have eq : cyl.chart x = cyl.chart a := congrArg (prodChart line (sph 2) (line.chart a.1))
    (congrArg (sph.stereo (n := 2)) (hb.trans (sph.side_pole b).symm))
  rw [TraceClose, eq]
  exact hi _ (mem_image_of_mem _ ⟨hx, hb ▸ sph.denom_side x.2⟩)

lemma field_tends {f : ι → Lor (flat 4)} {g : Lor (flat 4)} {x : V 4}
    (hg : (g.cone x).Good)
    (h : TendsCAt ∞ l (fun i => (f i).mat) g.mat x) (d : Bool) :
    TendsCAt ∞ l (fun i => field d (f i)) (field d g) x := by
  cases d
  · exact h
  · exact h.post (contDiffAt_id.matrix_inv hg.det_ne)

lemma higher (k : ℕ) (hε : 0 < ε) : ∃ j ≥ k, tol j ≤ ε := by
  obtain ⟨j, hj⟩ := exists_tol_lt hε
  exact ⟨_, le_max_left k j, (tol_strictAnti.antitone (le_max_right ..)).trans hj.le⟩

lemma tends_of_tests {f : ι → A → B} {g : A → B} {x : A}
    (hg : ContDiffAt ℝ ∞ g x)
    (ht : ∀ k : ℕ, ∀ᶠ z in l ×ˢ 𝓝 x,
      ContDiffAt ℝ k (f z.1) z.2 ∧ JetClose k (tol k) (f z.1) g z.2) :
    TendsCAt ∞ l f g x := by
  apply TendsCAt.infty
  intro n
  have hn : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)
  refine ⟨hg.of_le hn, fun hk _ => (ht n).mono fun _ h => h.1.of_le hk, ?_⟩
  intro j hj
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k, hjk, hk⟩ := higher j (half_pos hε)
  have he := Metric.tendsto_nhds.mp
    (hg.continuousAt_iteratedFDeriv (hj.trans hn)).tendsto _ (half_pos hε)
  filter_upwards [ht k, tendsto_snd.eventually he] with z h h'
  rw [← add_halves ε]
  exact (dist_triangle _ _ _).trans_lt (add_lt_add
    (by rw [dist_eq_norm]; exact (h.2 j hjk).trans_le hk) h')

end

lemma Canvas.Input.embeds {C : Canvas} (h : C.Input) (p : Bool) : Embeds (C.F p) where
  tensor a q := (h.signal p a q).tensorAt
  smooth_limit a _ hK k _ hε := traces (h.signal p a) hK k hε
  pointwise := by
    have hc : Continuous (C.F p) := continuous_iff_continuousAt.mpr fun a =>
      tendsto_pi_nhds.mpr fun q => Metric.tendsto_nhds.mpr fun _ hε =>
        (traces (h.signal p a) (isCompact_singleton (x := q)) 0 hε).mono fun _ ht =>
          (ht q rfl).dist_lt
    exact (hc.isClosedEmbedding (h.injective p)).isEmbedding

/-! ## Resolving at one regular diamond -/

section

variable {g : Lor (flat 4)} {σ : V 3 → V 4}

section
variable {X : Universe} {a : Placement (flat 4) X} {r : Scale}

lemma induced_regular (ha : a.Valid r g σ) (hm : 0 < r.m) (hX : X.MG) :
    (a.induced r.m).Regular ∞ a.source :=
  (hX.einstein.toRegular.scale (inv_pos.mpr (pow_pos hm 2))).pullback reg_flat ha.isOpen
    (fun _ hx => (ha.mapsTo hx).2) (by simpa using ha.cd) ha.det

lemma restrict_valid (ha : a.Valid r g σ) {B : Set (V 4)}
    (ho : IsOpen B) (hc : IsCompact (closure B)) (h : B ⊆ a.source) :
    Placement.Valid { a with source := B } r g σ where
  center := ha.center
  centerLate := ha.centerLate
  isOpen := ho
  precompact := hc
  mapsTo := fun _ hx => ha.mapsTo (h hx)
  embedded := ha.embedded.mono h
  cd := ha.cd.mono h
  det x hx := ha.det x (h hx)
  centerMap x hx := ha.centerMap x (h hx)
  orientation x hx := ha.orientation x (h hx)

lemma mg_of_comp {n} (h : r.Comp n X) : X.MG := h.choose_spec.mg

/-- Transfer the temporal orientation using the timelike overlap in the
realization and that both metrics are sliced (in the application by openness). -/
lemma Frame.valid_of_resolved {f : Frame} {n : ℕ}
    (hm : 0 < r.m) (h₁ : r.Exact f.X.data) (h₂ : r.Comp (n+1) f.X)
    (hd : f.X.data.grade ≠ r.ref.data.grade)
    (h : g.Regular ∞ univ) (ht : ∀ x, Temporal g x) (ha : f.a.Valid r g σ)
    (hs : ∀ x ∈ f.a.source, ((f.g r).mat x).IsSymm → Sliced ((f.g r).mat x)) :
    f.Valid σ n r := by
  have hr := induced_regular ha hm (mg_of_comp h₂)
  refine ⟨h₁, h₂, hd, hr, ?_, { ha with orientation := ?_ }⟩
  · intro x hx
    obtain ⟨v, hv, hv'⟩ := ha.orientation x hx
    have hg := hr.good x hx
    exact (hg.temporal_iff_bil hv').mpr ⟨(hs x hx hg.isSymm).bil_neg_single,
      (h.good x trivial).temporal_dot_pos (ht x) hv⟩
  · intro x hx
    obtain ⟨v, _, hv⟩ := ha.orientation x hx
    exact ⟨v, hv, hv⟩

end

lemma induced_tends {X : ℕ → Universe} {a : ∀ n, Placement (flat 4) (X n)} {R : ℕ → Scale}
    (h : Realization R X g univ σ a) (hg : g.Regular ∞ univ) (x : V 4) :
    TendsCAt ∞ atTop (fun n => ((a n).induced (R n).m).mat) g.mat x := by
  apply tends_of_tests (hg.contDiffAt trivial)
  intro k
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  have hl := h.limit x K hK (subset_univ _) (subset_univ _) k
  refine eventually_prod_iff.mpr ⟨_, hl, _, hx, ?_⟩
  intro n hn y hy
  have hj := hn y hy
  rw [Lor.inChart_flat, Lor.inChart_flat] at hj
  exact hj

end

/-- One fixed regular resolution: use a fixed desired source, but the
convergence estimates even work on each larger compact. -/
structure Resolving (σ : V 3 → V 4) (R : ℕ → Scale) (O : ℕ → Offset)
    (B : Set (V 4)) (r : Resolution) (f : ℕ → Frame) : Prop where
  source : ∀ n, (f n).a.source = B
  valid : ∀ᶠ n in atTop, (f n).Valid σ n (R n)
  sync : ∀ k, ∀ᶠ n in atTop, Fits (R n) (O n) (f n).o k
  center : ∀ k, ∀ᶠ n in atTop, (f n).a.center.Valid k (R n).T
  tends : ∀ x : V 4, TendsCAt ∞ atTop (fun n => ((f n).g (R n)).mat) r.g.mat x
  readings : ∀ p K, IsCompact K → ∀ k, ∀ ε, 0 < ε →
    ∀ᶠ n in atTop, ∀ q ∈ K,
      (f n).sample (R n) p q ∈ wallTimes (f n).X ∧
        TraceClose k ε ((f n).reading (R n) p) (r.F p) q

variable {R : ℕ → Scale} {O : ℕ → Offset} {σ : V 3 → V 4}

theorem resolving (ref : Reference R O) {r : Resolution} (h : r.Valid σ)
    {B : Set (V 4)} (ho : IsOpen B) (hc : IsCompact (closure B)) :
    ∃ f, Resolving σ R O B r f := by
  obtain ⟨X, o, hcmp, hE⟩ := ref.experiments r.E h.eligible
  obtain ⟨a, hreal⟩ := hE.realization.2 h.dev h.data
  let f (n) : Frame := ⟨X n, o n, { a n with source := B }⟩
  have ht (x : V 4) : TendsCAt ∞ atTop (fun n => ((f n).g (R n)).mat) r.g.mat x :=
    induced_tends hreal h.dev.toRegular x
  refine ⟨f, fun _ => rfl, ?_, hE.sync, hreal.center, ht, ?_⟩
  · have hslice : ∀ᶠ n in atTop, ∀ x ∈ closure B,
        (((f n).g (R n)).mat x).IsSymm → Sliced (((f n).g (R n)).mat x) :=
      hc.eventually_all fun x _ => (ht x).tendsto.eventually
        ((h.dev.good x trivial).sliced (h.temporal x)).eventually_symm
    filter_upwards [hcmp, hreal.valid, hslice, hreal.exhaustion _ hc (subset_univ _)]
      with n hcmp' hv hsl hcvr
    have hr := restrict_valid hv ho hc (subset_closure.trans hcvr)
    exact Frame.valid_of_resolved (ref.good n).m_pos hcmp'.1 hcmp'.2.1 hcmp'.2.2
      h.dev.toRegular h.temporal hr (fun x hx => hsl x (subset_closure hx))
  · intro p K hK k ε hε
    obtain ⟨w, hw, hp, hsig, heq⟩ := h.waves p K hK
    obtain ⟨j, hj, hj'⟩ := higher k hε
    filter_upwards [hE.radiation ⟨w, hw, K, hK, hsig⟩ j] with n hn q hq
    have hpulse : Pulse _ _ _ w.pol (o n w.pol) _ _ _ _ := hn q hq
    rw [hp] at hpulse
    exact ⟨hpulse.1, (hpulse.2.mono hj hj').congr .rfl (heq q hq).symm⟩

/-! ## Tests for diagonalization

For the Sobolev topologies we test slightly subpower-weighted jets, with
addition to the power running through a sequence tending to zero. We can
test even at O by taking weight 0 there.
-/

def weight (x : V 4) (j : ℕ) (δ : ℝ) : ℝ :=
  (min 1 ‖x‖) ^ ((j : ℝ) + δ)

lemma weight_nonneg {x : V 4} {j : ℕ} {δ : ℝ} : 0 ≤ weight x j δ := by
  unfold weight
  positivity

lemma weight_le {x : V 4} {j : ℕ} {δ : ℝ} (h : 0 < δ) : weight x j δ ≤ 1 :=
  Real.rpow_le_one (by positivity) (min_le_left _ _) (by positivity)

lemma weight_mono {x : V 4} {j : ℕ} {δ δ' : ℝ} (hx : x ≠ 0) (h : δ ≤ δ') :
    weight x j δ' ≤ weight x j δ :=
  Real.rpow_le_rpow_of_exponent_ge
    (lt_min zero_lt_one (norm_pos_iff.mpr hx)) (min_le_left _ _) (by gcongr)

def jet (g : Lor (flat 4)) (d : Bool) (j : ℕ) :=
  iteratedFDeriv ℝ j (field d g)

section
variable {ι : Type} {g : ι → Lor (flat 4)}

lemma Subpower.small (hp : Subpower g) (d : Bool) (j : ℕ) (hj : j ≤ 2)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : V 4), ∀ i, weight x j δ * ‖jet (g i) d j x‖ ≤ ε := by
  obtain ⟨C, hC⟩ := hp d j hj _ (half_pos hδ)
  have ht : Tendsto (fun x : V 4 => ‖x‖ ^ (δ/2) * C) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : V 4 => ‖x‖ ^ (δ/2) * C) 0 :=
      (continuous_norm.continuousAt.rpow_const (.inr (half_pos hδ).le)).mul continuousAt_const
    simpa only [ContinuousAt, norm_zero, Real.zero_rpow (half_pos hδ).ne', zero_mul] using hc
  have hn := continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖(0 : V 4)‖ < 1 by simp))
  filter_upwards [eventually_nhdsWithin_iff.mp hC, hn, ht.eventually (gt_mem_nhds hε)]
    with x hx hn ht i
  rw [weight, min_eq_right hn.le]
  rcases eq_or_ne x 0 with rfl | hne
  · rw [norm_zero, Real.zero_rpow (by positivity), zero_mul]
    exact hε.le
  rw [show (j : ℝ) + δ = δ/2 + (j + δ/2) by ring,
    Real.rpow_add (norm_pos_iff.mpr hne), mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hx hne i) (by positivity)).trans ht.le

lemma Subpower.bounded (hp : Subpower g) (i : ι) (d : Bool)
    (hg : ∀ x : V 4, x ≠ 0 → ContDiffAt ℝ ∞ (field d (g i)) x)
    (j : ℕ) (hj : j ≤ 2) (δ : ℝ) (hδ : 0 < δ) {K : Set (V 4)} (hK : IsCompact K) :
    ∃ C, ∀ x ∈ K, weight x j δ * ‖jet (g i) d j x‖ ≤ C := by
  obtain ⟨U, hU, ho, h0⟩ := mem_nhds_iff.mp (hp.small d j hj hδ zero_lt_one)
  have hj' : (j : ℕ∞ω) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top)
  have hc : ContinuousOn (jet (g i) d j) (K \ U) := fun x hx =>
    ((hg x (ne_of_mem_of_not_mem h0 hx.2).symm).continuousAt_iteratedFDeriv hj').continuousWithinAt
  obtain ⟨C, hC⟩ := (hK.diff ho).exists_bound_of_continuousOn hc
  refine ⟨max 1 C, fun x hx => ?_⟩
  by_cases hu : x ∈ U
  · exact (hU hu i).trans (le_max_left _ _)
  exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le hδ)).trans
    ((hC x ⟨hx, hu⟩).trans (le_max_right _ _))

lemma Subpower.comp (hp : Subpower g) {ι' : Type} (s : ι' → ι) :
    Subpower (g ∘ s) :=
  fun d j hj δ hδ => (hp d j hj δ hδ).imp fun _ hb => hb.mono fun _ hx i => hx (s i)

end

def sky := CompactExhaustion.choice cyl
def region := CompactExhaustion.choice (V 4)
def shell (k : ℕ) := region k \ Metric.ball 0 (tol k)

lemma shell_compact (k : ℕ) : IsCompact (shell k) :=
  (region.isCompact k).diff Metric.isOpen_ball

lemma shell_ne {k : ℕ} {x : V 4} (hx : x ∈ shell k) : x ≠ 0 :=
  (ne_of_mem_of_not_mem (Metric.mem_ball_self (tol_pos k)) hx.2).symm

lemma cover {X : Type} [TopologicalSpace X] (E : CompactExhaustion X)
    {K : Set X} (hK : IsCompact K) : ∀ᶠ k in atTop, K ⊆ E k := by
  obtain ⟨k, hk⟩ := E.exists_superset_of_isCompact hK
  exact (eventually_ge_atTop k).mono fun _ h => hk.trans (E.subset h)

lemma shell_cover {K : Set (V 4)} (hK : IsCompact K) (h0 : 0 ∉ K) :
    ∀ᶠ k in atTop, K ⊆ shell k := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl 0 h0
  filter_upwards [cover region hK, tendsto_tol.eventually (gt_mem_nhds hr)]
    with k hk ht x hx
  exact ⟨hk hx, fun hb => h (Metric.ball_subset_ball ht.le hb) hx⟩

/-!
The same snapshot format is used for the placements in reflecting developments,
for regular resolutions, and for singular diamonds. Vanishing discrepancy
(`Approaches`) compares sequences; it's transitive by the triangle inequality.
-/

structure Snapshot where
  g : Lor (flat 4)
  F : Bool → Signal

def Frame.snap (f : Frame) (r : Scale) : Snapshot := ⟨f.g r, f.reading r⟩
def Canvas.snap (C : Canvas) (a : Pair) : Snapshot := ⟨C.g a, C.pair a⟩
def Resolution.snap (r : Resolution) : Snapshot := ⟨r.g, r.F⟩

/-- Three compact finite-order tests between two snapshots. -/
structure Close (k : ℕ) (ε : ℝ) (a b : Snapshot) : Prop where
  trace : ∀ p, ∀ q ∈ sky k, TraceClose k ε (a.F p) (b.F p) q
  space : ∀ d, ∀ x ∈ shell k, JetClose k ε (field d a.g) (field d b.g) x
  weighted : ∀ d, ∀ j ≤ 2, ∀ x ∈ region k,
    weight x j (tol k) * ‖jet a.g d j x - jet b.g d j x‖ ≤ ε

lemma Close.add {a b c : Snapshot} {k : ℕ} {ε : ℝ}
    (h : Close k (ε/2) a b) (h' : Close k (ε/2) b c) : Close k ε a c := by
  rw [← add_halves ε]
  refine ⟨fun p q hq => (h.trace p q hq).trans (h'.trace p q hq),
    fun d x hx => (h.space d x hx).trans (h'.space d x hx),
    fun d j hj x hx => ?_⟩
  refine le_trans ?_ (add_le_add (h.weighted d j hj x hx) (h'.weighted d j hj x hx))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub ..) weight_nonneg

lemma Close.mono {k : ℕ} {ε ε' : ℝ} {a b : Snapshot}
    (h : Close k ε a b) (he : ε ≤ ε') : Close k ε' a b :=
  ⟨fun p q hq => (h.trace p q hq).mono le_rfl he,
   fun d x hx => (h.space d x hx).mono le_rfl he,
   fun d j hj x hx => (h.weighted d j hj x hx).trans he⟩

def Approaches (a b : ℕ → Snapshot) : Prop :=
  ∀ k ε, 0 < ε → ∀ᶠ n in atTop, Close k ε (a n) (b n)

namespace Approaches
variable {a b c : ℕ → Snapshot}

protected lemma trans (h : Approaches a b) (h' : Approaches b c) : Approaches a c :=
  fun k _ hε => ((h k _ (half_pos hε)).and (h' k _ (half_pos hε))).mono
    fun _ hn => hn.1.add hn.2

lemma reindex (h : Approaches a b) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Approaches (a ∘ φ) (b ∘ φ) :=
  fun k ε hε => hφ.tendsto_atTop.eventually (h k ε hε)

lemma of_tests {s : Snapshot} (good : ∀ x : V 4, x ≠ 0 → (s.g.cone x).Good)
    (conv : ∀ x : V 4, x ≠ 0 → TendsCAt ∞ atTop (fun n => (a n).g.mat) s.g.mat x)
    (trace : ∀ p k ε, 0 < ε → ∀ᶠ n in atTop, ∀ q ∈ sky k,
      TraceClose k ε ((a n).F p) (s.F p) q)
    (tip : ∀ d k ε, 0 < ε → ∀ j ≤ 2, ∀ᶠ z in atTop ×ˢ 𝓝 (0 : V 4),
      weight z.2 j (tol k) * ‖jet (a z.1).g d j z.2 - jet s.g d j z.2‖ ≤ ε) :
    Approaches a (fun _ => s) := by
  intro k ε hε
  have hs (d) (x : V 4) (hx : x ≠ 0) := field_tends (good x hx) (conv x hx) d
  have ht := eventually_all.mpr fun p => trace p k ε hε
  have hj := eventually_all.mpr fun d => jets (shell_compact k)
    (fun x hx => hs d x (shell_ne hx)) k hε
  have hw : ∀ᶠ n in atTop, ∀ d, ∀ j ≤ 2, ∀ x ∈ region k,
      weight x j (tol k) * ‖jet (a n).g d j x - jet s.g d j x‖ ≤ ε := by
    refine eventually_all.mpr fun d => (eventually_all_finite (finite_Iic _)).mpr fun j hj' =>
      (region.isCompact k).eventually_all fun x _ => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · exact tip d k ε hε j hj'
    filter_upwards [jets_near (hs d x hx) j hε] with z hz
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le (tol_pos k))).trans (hz j le_rfl).le
  filter_upwards [ht, hj, hw] with n h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

end Approaches

lemma Resolving.approaches {B : Set (V 4)} {r : Resolution}
    {f : ℕ → Frame} (h : Resolving σ R O B r f) (hr : r.Valid σ) :
    Approaches (fun n => (f n).snap (R n)) (fun _ => r.snap) := by
  refine .of_tests (fun x _ => hr.dev.good x trivial) (fun x _ => h.tends x) ?_ ?_
  · exact fun p k ε hε => (h.readings p _ (sky.isCompact k) k ε hε).mono
      fun _ hq q hmem => (hq q hmem).2
  · intro d k ε hε j _
    have ht := field_tends (hr.dev.good _ trivial) (h.tends 0) d
    filter_upwards [jets_near ht j hε] with z hz
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le (tol_pos k))).trans (hz j le_rfl).le

variable {C : Canvas}

namespace Canvas.Input

lemma approaching (h : C.Input) (a : Pair) (s : ℕ → Snapshot)
    (hg : ∀ x : V 4, x ≠ 0 → TendsCAt ∞ atTop (fun n => (s n).g.mat) (C.g a).mat x)
    (hp : Subpower (fun n => (s n).g))
    (ht : ∀ p q, cyl.TendsTensorAt ∞ atTop (fun n => (s n).F p) (C.pair a p) q) :
    Approaches s (fun _ => C.snap a) := by
  refine .of_tests (fun x hx => (h.vacuum a).good x hx) hg
    (fun p k _ hε => traces (ht p) (sky.isCompact k) k hε) ?_
  intro d k ε hε j hj
  filter_upwards [tendsto_snd.eventually (hp.small d j hj (tol_pos k) (half_pos hε)),
    tendsto_snd.eventually (h.subpower.small d j hj (tol_pos k) (half_pos hε))] with z h₁ h₂
  rw [← add_halves ε]
  refine le_trans ?_ (add_le_add (h₁ z.1) (h₂ a))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le ..) weight_nonneg

lemma seq (h : C.Input) {a : ℕ → Pair} {b : Pair} (ht : Tendsto a atTop (𝓝 b)) :
    Approaches (C.snap ∘ a) (fun _ => C.snap b) :=
  h.approaching b _ (fun x hx => (h.metric b x hx).reindex ht) (h.subpower.comp a)
    (fun p q => (h.signal p (b p) q).reindex (tendsto_pi_nhds.mp ht p))

end Canvas.Input

/-! ## Scheduling -/

/-- Thresholds, then constant blocks of growing precision. -/
lemma schedule {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ u v : ℕ → ℕ, Monotone u ∧ Tendsto u atTop atTop ∧ StrictMono v ∧
      (∀ k, u (v k) = k) ∧ ∀ᶠ n in atTop, P (u n) n := by
  choose d hd using fun k => eventually_atTop.1 (h k)
  let v k := k + partialSups d k
  have hv : StrictMono v :=
    fun _ _ h => add_lt_add_of_lt_of_le h ((partialSups d).monotone h.le)
  let u n := Nat.findGreatest (fun k => v k ≤ n) n
  have hu : Monotone u := fun _ _ h => Nat.findGreatest_mono (fun _ h' => h'.trans h) h
  have h₁ k n (h : v k ≤ n) : k ≤ u n := Nat.le_findGreatest ((hv.id_le k).trans h) h
  have h₂ k n (h : v k ≤ n) : v (u n) ≤ n :=
    Nat.findGreatest_spec (P := fun i => v i ≤ n) ((hv.id_le k).trans h) h
  refine ⟨u, v, hu, tendsto_atTop.2 (fun k => eventually_atTop.2 ⟨_, h₁ k⟩), hv,
    fun k => le_antisymm (hv.le_iff_le.mp (h₂ k _ le_rfl)) (h₁ k _ le_rfl), ?_⟩
  filter_upwards [eventually_ge_atTop (v 0)] with n hn
  exact hd _ _ ((le_partialSups d _).trans ((Nat.le_add_left _ _).trans (h₂ _ _ hn)))

lemma recurrent : ∃ a : ℕ → Pair, ∀ b : Pair, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (a ∘ φ) atTop (𝓝 b) := by
  let z : Set.Icc (-1 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  have : Nonempty Pair := ⟨fun _ _ => z⟩
  refine ⟨fun n => TopologicalSpace.denseSeq Pair (Nat.unpair n).1,
    fun b => MapClusterPt.tendsto_subseq (mapClusterPt_iff_frequently.mpr ?_)⟩
  intro s hs
  obtain ⟨_, hb, k, rfl⟩ :=
    mem_closure_iff_nhds.mp (TopologicalSpace.denseRange_denseSeq Pair b) s hs
  refine frequently_atTop.mpr fun n => ⟨Nat.pair k n, Nat.right_le_pair _ _, ?_⟩
  simpa only [Nat.unpair_pair] using hb

/-- Stage k at the nth reference index, targeting a. -/
structure Hit (C : Canvas) (R : ℕ → Scale) (O : ℕ → Offset)
    (k n : ℕ) (a : Pair) (f : Frame) : Prop where
  valid : f.Valid C.σ n (R n)
  sync : ∀ j ≤ k, Fits (R n) (O n) f.o j ∧ f.a.center.Valid j (R n).T
  sampled : ∀ p, MapsTo (f.sample (R n) p) (sky k) (wallTimes f.X)
  tests : ∀ j ≤ k, Close j (tol k) (f.snap (R n)) (C.snap a)

lemma Approaches.through {a b : ℕ → Snapshot} (h : Approaches a b) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ j ≤ k, Close j (tol k / 2) (a n) (b n) :=
  (eventually_all_finite (finite_Iic k)).mpr fun j _ => h j _ (half_pos (tol_pos k))

lemma stage (ref : Reference R O) (h : C.Input) (k : ℕ) (a : Pair) :
    ∃ f : ℕ → Frame,
      (∀ n, (f n).a.source = interior (region k)) ∧
      ∀ᶠ n in atTop, Hit C R O k n a (f n) := by
  obtain ⟨r, hr⟩ := h.resolves a
  have hlim := h.approaching a (fun i => (r i).snap) hr.metric hr.subpower hr.signal
  obtain ⟨i, hi⟩ := (hlim.through k).exists
  have hc : IsCompact (closure (interior (region k))) :=
    (region.isCompact k).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (region.isCompact k).isClosed)
  obtain ⟨f, hf⟩ := resolving ref (hr.valid i) isOpen_interior hc
  refine ⟨f, hf.source, ?_⟩
  have hs := (eventually_all_finite (finite_Iic k)).mpr fun j _ => (hf.sync j).and (hf.center j)
  have hm := eventually_all.mpr fun p => hf.readings p _ (sky.isCompact k) k _ (tol_pos k)
  filter_upwards [hf.valid, hs, hm, (hf.approaches (hr.valid i)).through k] with n hv hs hm hl
  exact ⟨hv, hs, fun p q hq => (hm p q hq).1, fun j hj => (hl j hj).add (hi j hj)⟩

/-- Follow any sequence of label pairs sufficiently slowly.
The label at reference index n is a(u(n)); v gives the subsequence hitting them in order. -/
theorem schedule_labels (ref : Reference R O) (h : C.Input) (a : ℕ → Pair) :
    ∃ (u v : ℕ → ℕ) (f : ℕ → Frame), StrictMono v ∧ (∀ k, u (v k) = k) ∧
      Trial C.σ R O f ∧
      Approaches (fun n => (f n).snap (R n)) (C.snap ∘ (a ∘ u)) := by
  choose g hs hg using fun k => stage ref h k (a k)
  obtain ⟨u, v, hu, ht, hv, huv, hit⟩ := schedule hg
  let f n := g (u n) n
  have hsrc (n) : (f n).a.source = interior (region (u n)) := hs _ _
  have hge (k) := ht.eventually (eventually_ge_atTop k)
  refine ⟨u, v, f, hv, huv, ?_, ?_⟩
  · exact {
      valid := hit.mono fun _ hh => hh.valid
      monotone := by
        intro n m hnm
        simp only [hsrc]
        exact interior_mono (region.subset (hu hnm))
      exhaustion := by
        intro K hK
        obtain ⟨k, hk⟩ := region.exists_superset_of_isCompact hK
        filter_upwards [hge (k+1)] with n hn
        rw [hsrc]
        exact (hk.trans (region.subset_interior_succ k)).trans (interior_mono (region.subset hn))
      center := fun k => (hit.and (hge k)).mono fun _ hn => (hn.1.sync k hn.2).2
      sync := fun k => (hit.and (hge k)).mono fun _ hn => (hn.1.sync k hn.2).1
      sampled := fun p _ hK => (hit.and (ht.eventually (cover sky hK))).mono fun _ hn _ hx =>
        hn.1.sampled p (hn.2 hx)
    }
  · intro k ε hε
    filter_upwards [hit, hge k, ht.eventually (tendsto_tol.eventually (gt_mem_nhds hε))]
      with n hh hn he
    exact (hh.tests k hn).mono he.le

/-! ## Extraction -/

namespace Approaches
variable {s t : ℕ → Snapshot} {f : ℕ → Frame}

lemma trace (h : Approaches s t) (p : Bool) (K : Set cyl) (hK : IsCompact K)
    (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ q ∈ K, TraceClose j ε ((s n).F p) ((t n).F p) q := by
  obtain ⟨k, hk, hjk⟩ := ((cover sky hK).and (eventually_ge_atTop j)).exists
  exact (h k ε hε).mono fun _ hn q hq => (hn.trace p q (hk hq)).mono hjk le_rfl

lemma dist_tends (h : Approaches s t) (p : Bool) (q : cyl) :
    Tendsto (fun n => dist ((s n).F p q) ((t n).F p q)) atTop (𝓝 0) :=
  Metric.tendsto_nhds.mpr fun ε hε =>
    (h.trace p {q} isCompact_singleton 0 ε hε).mono fun _ hn => by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact (hn q rfl).dist_lt

lemma profiles {z : Snapshot} (h : Approaches (fun n => (f n).snap (R n)) (fun _ => z)) :
    Profiles R f z.F :=
  ⟨tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun q =>
    tendsto_iff_dist_tendsto_zero.mpr (h.dist_tends p q), h.trace⟩

/-- Approaching the moving target together with pointwise profile convergence
already forces label convergence by the pointwise embedding. -/
lemma recover {a : ℕ → Pair} (h : Approaches (fun n => (f n).snap (R n)) (C.snap ∘ a))
    (hC : C.Input) {Φ} (hΦ : Pointwise R f Φ) :
    ∃ b : Pair, Φ = C.pair b ∧ Tendsto a atTop (𝓝 b) := by
  have ht : Tendsto (C.pair ∘ a) atTop (𝓝 Φ) :=
    tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun q =>
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hΦ p) q).congr_dist (h.dist_tends p q)
  have he : IsEmbedding C.pair := IsEmbedding.piMap fun p => (hC.embeds p).pointwise
  obtain ⟨b, rfl⟩ := (isCompact_range he.continuous).isClosed.mem_of_tendsto ht
    (.of_forall fun _ => mem_range_self _)
  exact ⟨b, rfl, he.tendsto_nhds_iff.mpr ht⟩

lemma space (h : Approaches s t) (d : Bool) (K : Set (V 4))
    (hK : IsCompact K) (h0 : 0 ∉ K) (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, JetClose j ε (field d (s n).g) (field d (t n).g) x := by
  obtain ⟨k, hk, hjk⟩ := ((shell_cover hK h0).and (eventually_ge_atTop j)).exists
  exact (h k ε hε).mono fun _ hn x hx => (hn.space d x (hk hx)).mono hjk le_rfl

lemma weighted (h : Approaches s t) (d : Bool) (j : ℕ) (hj : j ≤ 2)
    (δ : ℝ) (hδ : 0 < δ) (K : Set (V 4)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, x ≠ 0 →
      weight x j δ * ‖jet (s n).g d j x - jet (t n).g d j x‖ ≤ ε := by
  obtain ⟨k, hk, hk'⟩ := ((cover region hK).and (tendsto_tol.eventually
    (gt_mem_nhds hδ))).exists
  exact (h k ε hε).mono fun _ hn x hx hx0 =>
    (mul_le_mul_of_nonneg_right (weight_mono hx0 hk'.le) (norm_nonneg _)).trans
      (hn.weighted d j hj x (hk hx))

end Approaches

lemma field_smooth {g : Lor (flat 4)} {U} (h : g.Regular ∞ U) (d : Bool)
    (x : V 4) (hx : x ∈ U) : ContDiffAt ℝ ∞ (field d g) x := by
  cases d
  · exact h.contDiffAt hx
  · exact (h.contDiffAt hx).matrix_inv (h.good x hx).det_ne

def SmoothCompacts (R : ℕ → Scale) (f : ℕ → Frame) : Prop :=
  ∀ d K, IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K,
    ContDiffAt ℝ ∞ (field d ((f n).g (R n))) x

variable {f : ℕ → Frame}

lemma Trial.smooth (h : Trial σ R O f) : SmoothCompacts R f :=
  fun d K hK => (h.valid.and (h.exhaustion K hK)).mono fun _ hn x hx =>
    field_smooth hn.1.regular d x (hn.2 hx)

lemma SmoothCompacts.reindex (h : SmoothCompacts R f) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    SmoothCompacts (R ∘ φ) (f ∘ φ) :=
  fun d K hK => hφ.tendsto_atTop.eventually (h d K hK)

namespace Canvas.Input

lemma smooth (h : C.Input) (a : Pair) (d : Bool) : Bulk.Smooth (field d (C.g a)) :=
  field_smooth (h.vacuum a).toRegular d

lemma bound (h : C.Input) (a : Pair) (d : Bool) : Bulk.Bound (field d (C.g a)) :=
  fun j hj δ hδ _ hK =>
    (h.subpower.bounded a d (h.smooth a d) j hj δ hδ hK).imp
      fun _ hB x hx _ => hB x hx

lemma weak (h : C.Input) (a : Pair) : Bulk.WeakVacuum (field false (C.g a)) := by
  refine Bulk.weak (h.smooth a _) (h.bound a _) (h.smooth a true) (h.bound a true) ?_
  intro x hx
  have hr := (h.vacuum a).ricci x hx
  rw [Mfd.ricci, Mfd.inChart_flat] at hr
  exact hr

end Canvas.Input

lemma Approaches.fieldLimit {s : ℕ → Snapshot} {a : Pair}
    (h : Approaches s (fun _ => C.snap a)) (hC : C.Input) (d : Bool)
    (hs : ∀ K, IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K,
      ContDiffAt ℝ ∞ (field d (s n).g) x) :
    FieldLimit (fun n => field d (s n).g) (field d (C.g a)) :=
  ⟨hs, h.space d, Bulk.strong (hC.smooth a d)
    (fun K hK => (hs K hK).mono fun _ hz x hx _ => hz x hx) (h.weighted d)⟩

/-- Bulk convergence also of the resolutions themselves. -/
public lemma Canvas.Resolves.fieldLimit {a : Pair} {r : ℕ → Resolution}
    (hr : C.Resolves a r) (hc : C.Input) (d : Bool) :
    FieldLimit (fun n => field d (r n).g) (field d (C.g a)) :=
  (hc.approaching a (fun n => (r n).snap) hr.metric hr.subpower hr.signal).fieldLimit hc d
    (fun _ _ => .of_forall fun n x _ => field_smooth (hr.valid n).dev.toRegular d x trivial)

/-- Strong continuity of the singular bulk in the labels (smooth convergence
off zero is already in the input). -/
public lemma Canvas.Input.strong_seq (h : C.Input) {a : ℕ → Pair} {b : Pair}
    (ht : Tendsto a atTop (𝓝 b)) (d : Bool) :
    Bulk.StrongLimit (fun n => field d (C.g (a n))) (field d (C.g b)) :=
  Bulk.strong (h.smooth b d) (fun _ _ => .of_forall fun n x _ => h.smooth (a n) d x)
    ((h.seq ht).weighted d)

lemma Approaches.limit {a : Pair} (h : Approaches (fun n => (f n).snap (R n)) (fun _ => C.snap a))
    (hC : C.Input) (hs : SmoothCompacts R f) : C.Limit R f a :=
  ⟨h.profiles, fun d => h.fieldLimit hC d (hs d)⟩

/-! ## Both assertions -/

theorem diagonal_result : DiagonalResult := by
  intro R O ref C hC
  refine ⟨hC.vacuum, hC.temporal,
    fun a d => Bulk.regular (hC.smooth a d) (hC.bound a d), hC.weak, hC.embeds, ?_, ?_⟩
  · intro a
    obtain ⟨_, _, f, _, _, hf, hap⟩ := schedule_labels ref hC (fun _ => a)
    exact ⟨f, hf, Approaches.limit hap hC hf.smooth⟩
  · obtain ⟨z, hz⟩ := recurrent
    obtain ⟨u, v, f, hv, huv, hf, hap⟩ := schedule_labels ref hC z
    have hl {a : Pair} {φ} (hφ : StrictMono φ)
        (ht : Tendsto ((z ∘ u) ∘ φ) atTop (𝓝 a)) : C.Limit (R ∘ φ) (f ∘ φ) a :=
      Approaches.limit ((hap.reindex hφ).trans (hC.seq ht)) hC (hf.smooth.reindex hφ)
    refine ⟨f, hf, ?_, ?_⟩
    · intro a
      obtain ⟨φ, hφ, ht⟩ := hz a
      refine ⟨_, hv.comp hφ, hl (hv.comp hφ) ?_⟩
      simpa only [Function.comp_def, huv] using ht
    · intro φ hφ Φ hΦ
      obtain ⟨a, rfl, ht⟩ := Approaches.recover (hap.reindex hφ) hC hΦ
      exact ⟨a, rfl, hl hφ ht⟩

public theorem diagonal : DiagonalAPI := ⟨diagonal_result⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Cor.diagonal

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cor
