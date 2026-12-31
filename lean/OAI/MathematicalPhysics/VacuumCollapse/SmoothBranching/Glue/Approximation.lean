module
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSmoothGlue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Smoothing in a partial atlas

For the relative smooth atlas changes (Am2, Za) we need to improve a chart's
regularity in a smoothable region, without adjusting its values or jets
on a supplied closed set. Here we prove the common smoothing lemmas.

Our `Atlas` need not cover the manifold. We smooth where covered, perturbing
very little even *through the boundary* of the covered region. In fact
`Atlas.Good.approx` allows a finite family of test charts; there the
correction must even extend to a globally small C^k map of ambient space.
We also preserve any requested smooth germs along a closed set inside.
The proof is a partition of unity and summably small corrections.

As a consequence we can add a single chart (on its original domain) to a
smooth atlas, after modifying it, with relative clauses as above; and can
always enlarge a smooth partial atlas to cover.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Set Filter
open scoped Topology ContDiff

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

@[expose] public section

abbrev Coord (M : Mfd 4) := OpenPartialHomeomorph M (V 4)
abbrev Atlas (M : Mfd 4) := Set (Coord M)

end

namespace Atlas
open Extensions

variable {M : Mfd 4} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] public section

/-- Regularity seen in an atlas. Only substantive at covered points. -/
def Reads (A : Atlas M) (k : ℕ∞ω) (f : M → F) (x : M) : Prop :=
  ∀ e ∈ A, x ∈ e.source → ContDiffAt ℝ k (f ∘ e.symm) (e x)

structure Good (A : Atlas M) (k : ℕ∞ω) : Prop where
  chart : ∀ e ∈ A, IsChart M k e
  compat : ∀ e ∈ A, ∀ x ∈ e.source, A.Reads ∞ e x

def cover (A : Atlas M) : Set M := {x | ∃ e ∈ A, x ∈ e.source}

/-- Chart in which the correction should extend with uniform smallness.
`U` will be where we want improvement. -/
structure Test (M : Mfd 4) (k : ℕ∞ω) (U : Set M) where
  e : Coord M
  R : Set M
  ε : ℝ
  pos : 0 < ε
  chart : IsChart M k e
  isOpen : IsOpen R
  sub : R ⊆ e.source
  collar : closure R ∩ U ⊆ e.source

variable {A : Atlas M} {k : ℕ∞ω} {f g : M → F} {x : M} {e : Coord M} {U : Set M}

/-- Smallness demanded by a test chart. -/
def Test.Small (t : Test M k U) (B : Set M) (c : M → F) : Prop :=
  ∃ d : V 4 → F, ContDiff ℝ k d ∧ (∀ z, ‖fderiv ℝ d z‖ ≤ t.ε) ∧
    EqOn (d ∘ t.e) c t.R ∧
    ∀ x ∈ B ∩ t.R, d (t.e x) = 0 ∧ fderiv ℝ d (t.e x) = 0

lemma open_cover : IsOpen A.cover := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨e, he, hx⟩
  exact mem_of_superset (e.open_source.mem_nhds hx) fun _ hy => ⟨e, he, hy⟩

lemma Reads.congr (hf : A.Reads k f x) (heq : g =ᶠ[𝓝 x] f) : A.Reads k g x :=
  fun e he hx => (hf e he hx).congr_of_eventuallyEq (heq.comp_tendsto (e.tendsto_symm hx))

lemma coord_change {d : Coord M} (he : x ∈ e.source) (hd : x ∈ d.source)
    (h : ContDiffAt ℝ k (f ∘ e.symm) (e x))
    (hc : ContDiffAt ℝ k (e ∘ d.symm) (d x)) :
    ContDiffAt ℝ k (f ∘ d.symm) (d x) := by
  have atx : ContDiffAt ℝ k (f ∘ e.symm) ((e ∘ d.symm) (d x)) := by
    rwa [Function.comp_apply, d.left_inv hd]
  refine (atx.comp _ hc).congr_of_eventuallyEq ?_
  filter_upwards [d.tendsto_symm hd (e.open_source.mem_nhds he)] with _ hz
  exact congrArg f (e.left_inv hz).symm

lemma coord_transition (he : IsChart M k e) {d} (hd : IsChart M k d)
    (hx : x ∈ e.source) (hx' : x ∈ d.source) :
    ContDiffAt ℝ k (e ∘ d.symm) (d x) :=
  cdAt_flat_iff.mp ((cdAt_iff_source hd hx').mp (he.cdAt hx))

end

variable {A : Atlas M} {k : ℕ∞ω} {f : M → F} {x : M} {U B : Set M}
  {ι : Type} [Finite ι]

private lemma cutoff {S W : Set (V 4)} (hc : IsClosed S) (ho : IsOpen W) (hs : S ⊆ W) :
    ∃ b : V 4 → ℝ, ContDiff ℝ ∞ b ∧ (∀ z ∈ S, b =ᶠ[𝓝 z] 1) ∧ (∀ z ∉ W, b =ᶠ[𝓝 z] 0) := by
  obtain ⟨b, -, h, one, zero⟩ := exists_smooth_cutoff S Wᶜ
  rw [hc.closure_eq, ho.isClosed_compl.closure_eq] at h one zero
  exact ⟨b, contDiff_iff_contDiffAt.mpr (fun z => h z fun hz => hz.2 (hs hz.1)),
    fun z hz => one z hz (not_not.mpr (hs hz)), fun z hz => zero z hz fun h' => hz (hs h')⟩

private lemma reads_const {v : F} : A.Reads k (fun _ => v) x :=
  fun _ _ _ => contDiffAt_const

/-! ### Partition of unity -/

private structure Piece (A : Atlas M) (f : M → F) (B : Set M) (t : ι → Test M k U) where
  e : Coord M
  mem : e ∈ A
  K : Set M
  compact : IsCompact K
  sub : K ⊆ e.source ∩ U
  φ : M → ℝ
  smooth : ∀ x, A.Reads ∞ φ x
  zero : ∀ x ∉ K, φ x = 0
  alt : (∀ x ∈ K, A.Reads ∞ f x) ∨ Disjoint K B
  tests : ∀ i, K ⊆ (t i).e.source ∨ Disjoint K (t i).R

private lemma piece_at (ha : A.Good k) (ho : IsOpen U) (hv : U ⊆ A.cover) (hb : IsClosed B)
    (hf : ∀ x ∈ U ∩ B, ∀ᶠ y in 𝓝 x, A.Reads ∞ f y)
    (t : ι → Test M k U) (hx : x ∈ U) :
    ∃ p : Piece A f B t, p.φ =ᶠ[𝓝 x] 1 := by
  classical
  obtain ⟨e, he, hs⟩ := hv hx
  obtain ⟨S, hn, hS⟩ : ∃ S ∈ 𝓝 x, (∀ y ∈ S, A.Reads ∞ f y) ∨ Disjoint S B := by
    by_cases h : x ∈ B
    · exact ⟨_, hf x ⟨hx, h⟩, .inl (fun _ hy => hy)⟩
    · exact ⟨_, hb.isOpen_compl.mem_nhds h, .inr disjoint_compl_left⟩
  have ti (i) : ∃ R ∈ 𝓝 x, R ⊆ (t i).e.source ∨ Disjoint R (t i).R := by
    by_cases hr : x ∈ closure (t i).R
    · exact ⟨_, (t i).e.open_source.mem_nhds ((t i).collar ⟨hr, hx⟩), .inl Subset.rfl⟩
    · exact ⟨_, isClosed_closure.isOpen_compl.mem_nhds hr,
        .inr (disjoint_compl_left.mono_right subset_closure)⟩
  choose R hR ht using ti
  obtain ⟨K, ck, hxK, hk⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem (inter_mem (e.open_source.mem_nhds hs) (ho.mem_nhds hx))
      (inter_mem hn (iInter_mem.mpr hR))))
  have hK := hk.trans interior_subset
  have sub := hK.trans inter_subset_left
  let W := e.target ∩ e.symm ⁻¹' interior K
  obtain ⟨b, cb, one, zero⟩ := cutoff (S := {e x}) (W := W) isClosed_singleton
    (e.symm.continuousOn.isOpen_inter_preimage e.open_target isOpen_interior)
    (singleton_subset_iff.mpr ⟨e.map_source hs, by rwa [mem_preimage, e.left_inv hs]⟩)
  let φ := e.source.indicator (b ∘ e)
  have eq {y} (hy : y ∈ e.source) : φ =ᶠ[𝓝 y] b ∘ e :=
    (eventually_mem_set.mpr (e.open_source.mem_nhds hy)).mono fun _ hz => indicator_of_mem hz _
  have h0 (y) (hy : y ∉ K) : φ y = 0 := by
    by_cases hs : y ∈ e.source
    · have : e y ∉ W := by
        rintro ⟨-, h⟩
        rw [mem_preimage, e.left_inv hs] at h
        exact hy (interior_subset h)
      exact (eq hs).self_of_nhds.trans (zero _ this).self_of_nhds
    · exact indicator_of_notMem hs _
  have plateau : φ =ᶠ[𝓝 x] 1 :=
    (eq hs).trans ((one _ rfl).comp_tendsto (e.continuousAt hs))
  refine ⟨⟨e, he, K, ck, sub, φ, ?_, h0, ?_, ?_⟩, plateau⟩
  · intro y
    by_cases hy : y ∈ K
    · refine Reads.congr ?_ (eq (sub hy).1)
      exact fun _ hd hz => cb.contDiffAt.comp _ (ha.compat e he y (sub hy).1 _ hd hz)
    · refine (reads_const (v := 0)).congr ?_
      exact (eventually_mem_set.mpr (ck.isClosed.isOpen_compl.mem_nhds hy)).mono h0
  · have h : K ⊆ S := fun _ hy => (hK hy).2.1
    exact hS.imp (fun H y hy => H y (h hy)) (·.mono_left h)
  · intro i
    have h : K ⊆ R i := fun _ hy => mem_iInter.mp (hK hy).2.2 i
    exact (ht i).imp h.trans (·.mono_left h)

private lemma partition (ha : A.Good k) (ho : IsOpen U) (hu : U.Nonempty) (hv : U ⊆ A.cover)
    (hb : IsClosed B) (hf : ∀ x ∈ U ∩ B, ∀ᶠ y in 𝓝 x, A.Reads ∞ f y)
    (t : ι → Test M k U) :
    ∃ q : ℕ → Piece A f B t, ∀ x ∈ U, ∃ N : ℕ, ∀ᶠ y in 𝓝 x,
      (∑ n ∈ Finset.range N, (q n).φ y) = 1 ∧ ∀ n ≥ N, (q n).φ y = 0 := by
  let D (p : Piece A f B t) := interior {x | p.φ x = 1}
  obtain ⟨T, hc, eq⟩ := TopologicalSpace.isOpen_iUnion_countable D (fun _ => isOpen_interior)
  have H (x) (hx : x ∈ U) : ∃ p ∈ T, x ∈ D p := by
    obtain ⟨p, hp⟩ := piece_at ha ho hv hb hf t hx
    suffices x ∈ ⋃ i ∈ T, D i by simpa using this
    rw [eq]
    exact mem_iUnion.mpr ⟨p, mem_interior_iff_mem_nhds.mpr hp⟩
  obtain ⟨p, rfl⟩ := hc.exists_eq_range (hu.elim fun x hx =>
    (H x hx).imp fun _ h => h.1)
  let r n x := ∏ m ∈ Finset.range n, (1 - (p m).φ x)
  have smooth (n x) : A.Reads ∞ (r n) x := fun e he hx =>
    contDiffAt_prod (fun m _ => contDiffAt_const.sub ((p m).smooth x e he hx))
  let q n := { p n with
    φ := fun x => r n x * (p n).φ x
    zero := fun x hx => by rw [(p n).zero x hx, mul_zero]
    smooth := fun x e he hx => (smooth n x e he hx).mul ((p n).smooth x e he hx) }
  refine ⟨q, fun x hx => ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := H x hx
  refine ⟨i+1, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
  have tail (n) (hn : i+1 ≤ n) : r n y = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (show i < n from hn))
      (sub_eq_zero.mpr (Eq.symm hy))
  have telescoping n : (∑ m ∈ Finset.range n, (q m).φ y) = 1 - r n y := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [q, r, Finset.prod_range_succ]
      ring
  rw [telescoping, tail _ le_rfl, sub_zero]
  exact ⟨rfl, fun n hn => by simp [q, tail n hn]⟩

/-! ### Smallness, series -/

private lemma finite_order (hk : k < ∞) : ∃ n : ℕ, k = n := by
  cases k with
  | top => exact (not_lt_of_ge le_top hk).elim
  | coe i =>
    cases i with
    | top => exact (lt_irrefl _ hk).elim
    | coe n => exact ⟨n, by simp⟩

private def Tiny (k : ℕ∞ω) (ε : ℝ) (d : V 4 → F) : Prop :=
  ∀ x, ContDiffAt ℝ k d x ∧ ∀ n : ℕ, (n : ℕ∞ω) ≤ k → ‖iteratedFDeriv ℝ n d x‖ ≤ ε

private lemma eventually_tiny (hk : k < ∞) {ε : ℝ} (hp : 0 < ε)
    {K : Set (V 4)} (hc : IsCompact K) {d : ℕ → V 4 → F}
    (hz : ∀ i x, x ∉ K → d i x = 0)
    (ht : ∀ x ∈ K, TendsCAt k atTop d 0 x) :
    ∀ᶠ i in atTop, Tiny k ε (d i) := by
  have fin : {n : ℕ | (n : ℕ∞ω) ≤ k}.Finite := by
    obtain ⟨n, rfl⟩ := finite_order hk
    apply (finite_Iic n).subset
    intro i hi
    exact_mod_cast hi
  have ev : ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffAt ℝ k (d i) x ∧
      ∀ n : ℕ, (n : ℕ∞ω) ≤ k → ‖iteratedFDeriv ℝ n (d i) x‖ ≤ ε := by
    apply hc.eventually_all
    intro x hx
    refine ((ht x hx).eventually_contDiffAt le_rfl hk.ne).and ?_
    apply (eventually_all_finite fin).mpr
    intro n hn
    exact (ht x hx).tendsto_jet n hn |>.norm |>.eventually
      (ge_mem_nhds (by simpa using hp))
  filter_upwards [ev] with i hi
  intro x
  by_cases hx : x ∈ K
  · exact hi x hx
  · have h : d i =ᶠ[𝓝 x] 0 := by
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] using hz i
    exact ⟨contDiffAt_const.congr_of_eventuallyEq h, fun n _ =>
      by rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]; simpa using hp.le⟩

private def Test.Term (t : Test M k U) (ε : ℝ) (c : M → F) : Prop :=
  ∃ d : V 4 → F, Tiny k ε d ∧ EqOn (d ∘ t.e) c t.R

private lemma Test.term_zero (t : Test M k U) {ε} (hp : 0 < ε) {c : M → F}
    (hz : ∀ x ∈ t.R, c x = 0) : t.Term ε c :=
  ⟨0, fun _ => ⟨contDiffAt_const, fun _ _ => by simpa using hp.le⟩, fun _ hx => (hz _ hx).symm⟩

variable [CompleteSpace F]

private lemma sum_small (hk : k < ∞) (hk₁ : 1 ≤ k) (t : Test M k U) {c : ℕ → M → F}
    (hc : ∀ n, t.Term (t.ε / 2 / 2^n) (c n))
    (hz : ∀ n, ∀ x ∈ B, c n =ᶠ[𝓝 x] 0) :
    t.Small B (fun x => ∑' n, c n x) := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ∞, k = ↑N := by
    obtain ⟨n, rfl⟩ := finite_order hk; exact ⟨n, by simp⟩
  choose d tiny eq using hc
  have hs := hasSum_geometric_two' t.ε
  have cd n := contDiff_iff_contDiffAt.mpr (fun x => (tiny n x).1)
  have bd n x := (tiny n x).2 1 (by simpa using hk₁)
  simp only [norm_iteratedFDeriv_one] at bd
  have h0 : Summable (fun n => d n 0) :=
    hs.summable.of_norm_bounded (fun n => by simpa using (tiny n 0).2 0 (by simp))
  have deriv := fderiv_tsum_apply hs.summable
    (fun n => (cd n).differentiable (ne_zero_of_lt (zero_lt_one.trans_le hk₁))) bd h0
  refine ⟨_, contDiff_tsum cd (fun _ _ => hs.summable)
    (fun m n x hm => (tiny n x).2 m (by exact_mod_cast hm)), ?_,
    fun x hx => tsum_congr fun n => eq n hx, ?_⟩
  · intro x
    rw [deriv]
    exact tsum_of_norm_bounded hs fun n => bd n x
  · rintro x ⟨hb, hx⟩
    have zero n : d n =ᶠ[𝓝 (t.e x)] 0 := by
      have hm := t.e.tendsto_symm (t.sub hx)
      filter_upwards [t.e.open_target.mem_nhds (t.e.map_source (t.sub hx)),
        hm (t.isOpen.mem_nhds hx), hm.eventually (hz n x hb)] with y hy hr hz
      exact (congrArg (d n) (t.e.right_inv hy).symm).trans ((eq n hr).trans hz)
    rw [deriv]
    simp [(zero _).eq_of_nhds, (zero _).fderiv_eq]

/-! ### Local correction -/

private lemma local_approx (hk : k < ∞)
    {S W : Set (V 4)} (hc : IsClosed S) (ho : IsOpen W) (hs : S ⊆ W)
    {f : V 4 → F} (hf : ∀ x ∈ W, ContDiffAt ℝ k f x) :
    ∃ g : ℕ → V 4 → F, (∀ n, ContDiff ℝ ∞ (g n)) ∧ TendsCOn k atTop g f S := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ∞, k = ↑N := by
    obtain ⟨n, rfl⟩ := finite_order hk; exact ⟨n, by simp⟩
  obtain ⟨b, cb, one, zero⟩ := cutoff hc ho hs
  have cd : ContDiff ℝ (↑N) (fun y => b y • f y) := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ W
    · exact (cb.of_le hk.le).contDiffAt.smul (hf y hy)
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [zero y hy] with _ h using (by rw [h, Pi.zero_apply, zero_smul])
  obtain ⟨g, cg, tg, -⟩ := PDE.smoothApprox cd
  refine ⟨g, cg, fun y hy => (tg y trivial).congr (.of_forall (fun _ => rfl)) ?_⟩
  filter_upwards [one y hy] with _ h using (by rw [h, Pi.one_apply, one_smul])

omit [CompleteSpace F] in
private lemma test_transfer (hk : k < ∞) {e} (he : IsChart M k e)
    {K : Set M} (hc : IsCompact K) (hs : K ⊆ e.source)
    {c : ℕ → M → F} (hz : ∀ n x, x ∉ K → c n x = 0)
    (ht : ∀ x ∈ K, TendsCAt k atTop (fun n => c n ∘ e.symm) 0 (e x))
    (t : Test M k U) (ht' : K ⊆ t.e.source ∨ Disjoint K t.R)
    {ε} (hp : 0 < ε) : ∀ᶠ n in atTop, t.Term ε (c n) := by
  classical
  rcases ht' with h | h
  case inr =>
    exact .of_forall fun n => t.term_zero hp (fun x hx => hz n x (disjoint_right.mp h hx))
  let d n := t.e.target.indicator (c n ∘ t.e.symm)
  have ev : ∀ᶠ n in atTop, Tiny k ε (d n) := by
    apply eventually_tiny hk hp (hc.image_of_continuousOn (t.e.continuousOn.mono h))
    · intro n y hy
      by_cases hm : y ∈ t.e.target
      · rw [show d n y = _ from indicator_of_mem hm (c n ∘ t.e.symm)]
        exact hz n _ fun h' => hy ⟨_, h', t.e.right_inv hm⟩
      · exact indicator_of_notMem hm _
    · rintro _ ⟨x, hx, rfl⟩
      have tr := coord_transition he t.chart (hs hx) (h hx)
      have tt : TendsCAt k atTop (fun n => c n ∘ e.symm) 0 ((e ∘ t.e.symm) (t.e x)) := by
        rw [Function.comp_apply, t.e.left_inv (h hx)]; exact ht x hx
      refine (tr.tendsCAt.andThen tt).congr ?_ (.refl _ _)
      filter_upwards [tendsto_snd (t.e.tendsto_symm (h hx) (e.open_source.mem_nhds (hs hx))),
        tendsto_snd (t.e.open_target.mem_nhds (t.e.map_source (h hx)))] with z hz hm
      change z.2 ∈ t.e.target at hm
      exact (congrArg (c z.1) (e.left_inv hz)).trans
        (indicator_of_mem hm (c z.1 ∘ t.e.symm)).symm
  filter_upwards [ev] with n hn
  refine ⟨_, hn, fun x hx => ?_⟩
  exact (indicator_of_mem (t.e.map_source (t.sub hx)) _).trans
    (congrArg (c n) (t.e.left_inv (t.sub hx)))

private lemma Piece.correct (ha : A.Good k) (hk : k < ∞) (ho : IsOpen U)
    (hf : ∀ x ∈ U, A.Reads k f x)
    {t : ι → Test M k U} (p : Piece A f B t)
    {ε : ι → ℝ} (hp : ∀ i, 0 < ε i) :
    ∃ c : M → F, (∀ x, p.φ x = 0 → c x = 0) ∧
      (∀ x, A.Reads ∞ (fun y => p.φ y • f y + c y) x) ∧
      (∀ x ∈ B, c =ᶠ[𝓝 x] 0) ∧
      (∀ i, (t i).Term (ε i) c) := by
  have out {x} (hx : x ∉ p.K) : p.φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [p.compact.isClosed.isOpen_compl.mem_nhds hx] using p.zero
  rcases p.alt with hs | hb
  · refine ⟨0, fun _ _ => rfl, fun x => ?_, fun _ _ => .refl _ _,
      fun i => (t i).term_zero (hp i) fun _ _ => rfl⟩
    simp only [Pi.zero_apply, add_zero]
    by_cases hx : x ∈ p.K
    · exact fun e he h => (p.smooth x e he h).smul (hs x hx e he h)
    · refine (reads_const (v := 0)).congr ?_
      filter_upwards [out hx] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
  -- Otherwise we work away from B, smoothing in the piece's chart.
  have sub := p.sub.trans inter_subset_left
  have ho' := p.e.symm.continuousOn.isOpen_inter_preimage p.e.open_target ho
  have hc := (p.compact.image_of_continuousOn (p.e.continuousOn.mono sub)).isClosed
  have sub' : p.e '' p.K ⊆ p.e.target ∩ p.e.symm ⁻¹' U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨p.e.map_source (sub hx), by rw [mem_preimage, p.e.left_inv (sub hx)]; exact (p.sub hx).2⟩
  obtain ⟨g, cg, tg⟩ := local_approx hk hc ho' sub' (f := f ∘ p.e.symm) (by
    rintro y ⟨hy, hy'⟩
    exact p.e.right_inv hy ▸ hf _ hy' p.e p.mem (p.e.map_target hy))
  let c n x := p.φ x • (g n (p.e x) - f x)
  have hz n x (hx : x ∉ p.K) : c n x = 0 := by simp [c, p.zero x hx]
  have ht x (hx : x ∈ p.K) : TendsCAt k atTop (fun n => c n ∘ p.e.symm) 0 (p.e x) := by
    have tg' := tg _ (mem_image_of_mem _ hx)
    have φ := (p.smooth x p.e p.mem (sub hx)).of_le hk.le
    refine (φ.tendsCAt.smul (tg'.sub tg'.contDiffAt.tendsCAt)).congr ?_
      (.of_forall fun y => by simp)
    filter_upwards [tendsto_snd (p.e.open_target.mem_nhds (p.e.map_source (sub hx)))]
      with z hz
    simp only [Function.comp_apply, c, p.e.right_inv hz]
  obtain ⟨n, hn⟩ := (eventually_all.mpr fun i =>
    test_transfer hk (ha.chart p.e p.mem) p.compact sub hz ht (t i) (p.tests i) (hp i)).exists
  refine ⟨c n, fun x hx => by simp [c, hx], fun x => ?_, ?_, hn⟩
  · simp only [c, smul_sub, add_sub_cancel]
    by_cases hx : x ∈ p.K
    · exact fun d hd hx' => (p.smooth x d hd hx').smul
        ((cg n).contDiffAt.comp _ (ha.compat _ p.mem x (sub hx) d hd hx'))
    · refine (reads_const (v := 0)).congr ?_
      filter_upwards [out hx] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
  · intro x hx
    filter_upwards [p.compact.isClosed.isOpen_compl.mem_nhds (disjoint_right.mp hb hx)]
      using hz n

/-- Smooth on a covered open set of a partial atlas, controlling
the correction in finitely many test charts and along B. -/
public theorem Good.approx (ha : A.Good k) (hk₁ : 1 ≤ k) (hk : k ≤ ∞)
    (ho : IsOpen U) (hv : U ⊆ A.cover)
    (hf : ∀ x ∈ U, A.Reads k f x)
    (hb : IsClosed B) (hg : ∀ x ∈ U ∩ B, ∀ᶠ y in 𝓝 x, A.Reads ∞ f y)
    (t : ι → Test M k U) :
    ∃ c : M → F, (∀ x ∈ U, A.Reads ∞ (f + c) x) ∧
      (∀ x ∈ U ∩ B, c =ᶠ[𝓝 x] 0) ∧
      ∀ i, (t i).Small B c := by
  by_cases h : ∀ x ∈ U, A.Reads ∞ f x
  · exact ⟨0, by simpa using h, fun _ _ => .refl _ _,
      fun i => ⟨0, contDiff_const, fun _ => by simpa using (t i).pos.le,
        fun _ _ => rfl, by simp⟩⟩
  have lt : k < ∞ := lt_of_le_of_ne hk (by rintro rfl; exact h hf)
  have hu : U.Nonempty := by by_contra he; exact h (fun x hx => (he ⟨x, hx⟩).elim)
  obtain ⟨p, hp⟩ := partition ha ho hu hv hb hg t
  choose c zero smooth germ term using fun n => (p n).correct ha lt ho hf
    (ε := fun i => (t i).ε / 2 / 2^n) (fun i => by have := (t i).pos; positivity)
  let a x := ∑' n, c n x
  have finite {x N} (hx : ∀ n ≥ N, (p n).φ x = 0) :
      a x = ∑ n ∈ Finset.range N, c n x :=
    tsum_eq_sum fun n hn => zero n x (hx n (by simpa using hn))
  refine ⟨a, ?_, ?_, fun i => sum_small lt hk₁ _ (fun n => term n i) germ⟩
  · intro x hx
    obtain ⟨N, hN⟩ := hp x hx
    have sum : A.Reads ∞ (fun y => ∑ n ∈ Finset.range N, ((p n).φ y • f y + c n y)) x :=
      fun e he hx => ContDiffAt.sum (fun n _ => smooth n x e he hx)
    refine sum.congr ?_
    filter_upwards [hN] with y hy
    rw [Pi.add_apply, finite hy.2, Finset.sum_add_distrib, ← Finset.sum_smul, hy.1, one_smul]
  · intro x hx
    obtain ⟨N, hN⟩ := hp x hx.1
    have g : ∀ᶠ y in 𝓝 x, ∀ n ∈ Finset.range N, c n y = 0 :=
      (eventually_all_finite (Finset.finite_toSet _)).mpr fun n _ => germ n x hx.2
    filter_upwards [hN, g] with y hy gy
    exact (finite hy.2).trans (Finset.sum_eq_zero gy)

/-! ### Adding a chart -/

private lemma perturb (hk₁ : 1 ≤ k) {d : V 4 → V 4} (hd : ContDiff ℝ k d)
    (bd : ∀ z, ‖fderiv ℝ d z‖ ≤ 1 / 2) :
    ∃ p : Coord (flat 4), p.source = univ ∧ (p : V 4 → V 4) = id + d ∧
      IsChart (flat 4) k p ∧
      ∀ x, fderiv ℝ d x = 0 → jac (flat 4) (flat 4) p x = 1 := by
  have diff := hd.differentiable (ne_zero_of_lt (zero_lt_one.trans_le hk₁))
  have al : ApproximatesLinearOn (id + d)
      (ContinuousLinearEquiv.refl ℝ (V 4) : V 4 →L[ℝ] V 4) univ (1/2) := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
    change LipschitzOnWith _ (id + d - id) _
    rw [add_sub_cancel_left]
    exact (lipschitzWith_of_nnnorm_fderiv_le diff (by intro x; exact_mod_cast bd x)).lipschitzOnWith
  let p := al.toOpenPartialHomeomorph _ _ (.inr (by norm_num)) isOpen_univ
  have cp : ContDiff ℝ k (p : V 4 → V 4) := contDiff_id.add hd
  have fp (z) : HasFDerivAt (p : V 4 → V 4) (1 + fderiv ℝ d z) z :=
    (hasFDerivAt_id z).add (diff z).hasFDerivAt
  refine ⟨p, rfl, rfl, ⟨cdOn_flat_iff.mpr cp.contDiffOn, cdOn_flat_iff.mpr ?_⟩, ?_⟩
  · intro z hz
    let F := ContinuousLinearEquiv.ofUnit
      (Units.add 1 (fderiv ℝ d (p.symm z)) (lt_of_le_of_lt (bd _) (by norm_num)))
    exact (p.contDiffAt_symm (f₀' := F) hz (fp _) cp.contDiffAt).contDiffWithinAt
  · intro x hx
    refine HasJacAt.jac (hasJacAt_flat_iff.mpr ?_)
    simpa only [hx, add_zero, matCL_one] using! fp x

public lemma transition_symm {e d : Coord M} (he : IsChart M 1 e) (hd : IsChart M 1 d)
    (hx : x ∈ e.source) (hx' : x ∈ d.source) (hk : 1 ≤ k)
    (h : ContDiffAt ℝ k (e ∘ d.symm) (d x)) :
    ContDiffAt ℝ k (d ∘ e.symm) (e x) := by
  let p := d.symm.trans e
  have hy := d.map_source hx'
  have ha : d.symm (d x) ∈ e.source := by rwa [d.left_inv hx']
  have heq : p (d x) = e x := congrArg e (d.left_inv hx')
  have det : (jac (flat 4) (flat 4) (e ∘ d.symm) (d x)).det ≠ 0 := by
    rw [jac_comp _ (he.cdAt ha) (hd.symm_cdAt hy), Matrix.det_mul]
    exact mul_ne_zero (Matrix.det_ne_zero_of_left_inverse (he.jac_left_inv ha))
      (Matrix.det_ne_zero_of_left_inverse (hd.jac_right_inv hx'))
  rw [← heq]
  have hp : CdAt (flat 4) (flat 4) k p (d x) := cdAt_flat_iff.mpr h
  have hh := hp.symm hk ⟨hy, ha⟩ det
  exact cdAt_flat_iff.mp hh

public lemma Good.enlarge (ha : A.Good k) (hk₁ : 1 ≤ k)
    {e} (he : IsChart M k e) (h : ∀ x ∈ e.source, A.Reads ∞ e x) :
    Good (insert e A : Atlas M) k where
  chart := by
    rintro d (rfl | hd)
    · exact he
    · exact ha.chart d hd
  compat := by
    rintro d (rfl | hd) x hx p (rfl | hp) hx'
    · exact contDiffAt_id.congr_of_eventuallyEq
        ((eventually_mem_set.mpr (p.open_target.mem_nhds (p.map_source hx))).mono
          fun _ hy => p.right_inv hy)
    · exact h x hx p hp hx'
    · exact transition_symm (he.of_le hk₁) ((ha.chart d hd).of_le hk₁)
        hx' hx (by decide) (h x hx' d hd hx)
    · exact ha.compat d hd x hx p hp hx'

/-- Modify a chart in the original atlas to fit a partial smooth atlas.
Keep its 1-jet on B; where B meets the partial atlas, keep its germ. -/
public theorem Good.modify (ha : A.Good k) (hk₁ : 1 ≤ k) (hk : k ≤ ∞)
    {e} (he : IsChart M k e)
    (hb : IsClosed B) (hsub : B ⊆ e.source)
    (hg : ∀ x ∈ B ∩ A.cover, ∀ᶠ y in 𝓝 x, A.Reads ∞ e y) :
    ∃ q : Coord M,
      q.source = e.source ∧
      Good (insert q A : Atlas M) k ∧
      EqOn q e B ∧ EqOn (jac M (flat 4) q) (jac M (flat 4) e) B ∧
      (∀ x ∈ B ∩ A.cover, (q : M → V 4) =ᶠ[𝓝 x] e) := by
  let t : Test M k (e.source ∩ A.cover) :=
    ⟨e, e.source, 1/2, by norm_num, he, e.open_source, Subset.rfl, fun _ hx => hx.2.1⟩
  obtain ⟨c, smooth, germ, test⟩ :=
    ha.approx hk₁ hk (e.open_source.inter open_cover) inter_subset_right
      (f := (e : M → V 4)) (fun _ hx d hd => coord_transition he (ha.chart d hd) hx.1)
      hb (fun _ hx => hg _ ⟨hx.2, hx.1.2⟩) (fun _ : Unit => t)
  obtain ⟨d, cd, bd, eq, zero⟩ := test ()
  obtain ⟨p, src, val, chart, hj⟩ := perturb hk₁ cd bd
  let q := e.trans p
  have sub x : x ∈ p.source := src.symm ▸ trivial
  have dom : q.source = e.source :=
    Subset.antisymm inter_subset_left fun _ hx => ⟨hx, sub _⟩
  have hq : IsChart M k q :=
    ⟨fun _ hx => ((chart.cdAt hx.2).comp _ (he.cdAt hx.1)).cdWithinAt,
     fun _ hx => ((he.symm_cdAt hx.2).comp _ (chart.symm_cdAt hx.1)).cdWithinAt⟩
  have hval {x} (hx : x ∈ e.source) : q =ᶠ[𝓝 x] (e : M → V 4) + c := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    change p (e y) = e y + c y
    rw [val, ← eq hy]
    rfl
  refine ⟨q, dom, ha.enlarge hk₁ hq ?_, ?_, ?_, ?_⟩
  · intro x hx e' he' hx'
    exact (smooth x ⟨hx.1, e', he', hx'⟩).congr (hval hx.1) e' he' hx'
  · intro x hx
    change p (e x) = e x
    rw [val, Pi.add_apply, (zero x ⟨hx, hsub hx⟩).1, add_zero]
    rfl
  · intro x hx
    change jac M (flat 4) (p ∘ e) x = _
    rw [jac_comp x ((chart.of_le hk₁).cdAt (sub (e x))) ((he.of_le hk₁).cdAt (hsub hx)),
      hj _ (zero x ⟨hx, hsub hx⟩).2, one_mul]
  · intro x hx
    refine (hval (hsub hx.1)).trans ?_
    filter_upwards [germ x ⟨⟨hsub hx.1, hx.2⟩, hx.1⟩] with y hy
    rw [Pi.add_apply, hy, Pi.zero_apply, add_zero]

public theorem Good.extend (ha : A.Good k) (hk₁ : 1 ≤ k) (hk : k ≤ ∞) (hr : Reg M k) :
    ∃ A' : Atlas M, A ⊆ A' ∧ A'.Good k ∧ ∀ x : M, x ∈ A'.cover := by
  obtain ⟨A', hsub, hg, hm⟩ := zorn_subset_nonempty {A : Atlas M | A.Good k} (by
    intro c hc ch _
    have hc' : ∀ D ∈ c, Good D k := fun _ h => hc h
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ h => subset_sUnion_of_mem h⟩
    · rintro e ⟨D, hD, he⟩
      exact (hc' D hD).chart e he
    · rintro e ⟨D, hD, he⟩ x hx d ⟨E, hE, hd⟩
      rcases ch.total hD hE with h | h
      · exact (hc' E hE).compat e (h he) x hx d hd
      · exact (hc' D hD).compat e he x hx d (h hd)) A ha
  change Good A' k at hg
  refine ⟨A', hsub, hg, fun x => ?_⟩
  obtain ⟨q, src, good, -⟩ := hg.modify hk₁ hk (hr.isChart x) isClosed_empty
    (empty_subset _) fun _ hx => hx.1.elim
  exact ⟨q, hm good (subset_insert ..) (mem_insert ..), src.symm ▸ M.mem x⟩

end Atlas

/-! ### Realizing an atlas -/

@[expose] public section

/-- A covering compatible atlas on a topological space. -/
structure Maker (X : Type) [TopologicalSpace X] (k : ℕ∞ω) where
  charts : Set (OpenPartialHomeomorph X (V 4))
  cover : ∀ x, ∃ e ∈ charts, x ∈ e.source
  one : 1 ≤ k
  compat : ∀ e ∈ charts, ∀ d ∈ charts, ∀ x ∈ e.source, x ∈ d.source →
    ContDiffAt ℝ k (e ∘ d.symm) (d x)

namespace Maker

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  {k : ℕ∞ω} (a : Maker X k)

/-- Same carrier and topology, new charts. -/
def model : Mfd 4 where
  carrier := X
  chart x := (a.cover x).choose
  mem x := (a.cover x).choose_spec.2
  compat p q := by
    rintro z ⟨hp, hq⟩
    have c := a.compat _ (a.cover q).choose_spec.1 _ (a.cover p).choose_spec.1
      _ hq ((a.cover p).choose.map_target hp)
    rw [(a.cover p).choose.right_inv hp] at c
    exact (c.of_le a.one).contDiffWithinAt

lemma mem (x) : a.model.chart x ∈ a.charts := (a.cover x).choose_spec.1

lemma reg : Reg a.model k := by
  intro x
  unfold CdAt CdWithinAt
  refine ⟨continuousWithinAt_id, fun p q hp hq => ?_⟩
  exact (a.compat _ (a.mem q) _ (a.mem p) x hq hp).contDiffWithinAt

lemma chart {e} (he : e ∈ a.charts) : IsChart a.model k e := by
  constructor
  · intro x hx
    unfold CdWithinAt
    exact ⟨e.continuousOn _ hx, fun p _ hp _ =>
      (a.compat e he _ (a.mem p) x hx hp).contDiffWithinAt⟩
  · intro y hy
    unfold CdWithinAt
    refine ⟨e.symm.continuousOn _ hy, fun _ q _ hq => ?_⟩
    have c := a.compat _ (a.mem q) e he _ hq (e.map_target hy)
    erw [e.right_inv hy] at c
    exact c.contDiffWithinAt

end Maker

namespace Atlas

variable {M : Mfd 4} {A : Atlas M} {k : ℕ∞ω}

def Good.maker (ha : A.Good k) (hc : ∀ x, x ∈ A.cover) : Maker M ∞ where
  charts := A
  cover := hc
  one := by decide
  compat e he d hd x hx := ha.compat e he x hx d hd

lemma Good.swap (ha : A.Good k) (hc : ∀ x, x ∈ A.cover) (hk : k ≤ ∞) :
    Cd M (ha.maker hc).model k id ∧ Cd (ha.maker hc).model M k id := by
  have both (x : M) : CdAt M (ha.maker hc).model k id x ∧
      CdAt (ha.maker hc).model M k id x := by
    obtain ⟨e, he, hx⟩ := hc x
    have h₁ := ha.chart e he
    have h₂ := ((ha.maker hc).chart he).of_le hk
    exact ⟨(cdAt_iff_target (M := M) (N := (ha.maker hc).model) (f := id) h₂ hx).mpr ⟨continuousAt_id, h₁.cdAt hx⟩,
      (cdAt_iff_target (M := (ha.maker hc).model) (N := M) (f := id) h₁ hx).mpr
        ⟨continuousAt_id, h₂.cdAt hx⟩⟩
  exact ⟨fun x => (both x).1, fun x => (both x).2⟩

end Atlas
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue
