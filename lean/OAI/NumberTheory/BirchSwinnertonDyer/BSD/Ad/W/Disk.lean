module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.DiskBase

/-!
# Disk toolkit

See `DiskBase` for primary results.
Here convenience lemmas, stability criteria, morphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
variable {Z : Type*} [MetricSpace Z] [CAT0 Z] [CompleteSpace Z] [WSpace Z]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]
variable {R : Type} [TopologicalSpace R] [Surface R]

/-! Conveniences -/

lemma solve_continuous (H : Config S ι) (x : ι → X) :
    Continuous (solve H x) := (solve_lip H x).choose_spec.continuous

lemma solve_tendsto {α : Type*} {l : Filter α} (H : Config S ι)
    {x : α → ι → X} {x₀} (h : ∀ i, Tendsto (fun a => x a i) l (𝓝 (x₀ i))) (z : S) :
    Tendsto (fun a => solve H (x a) z) l (𝓝 (solve H x₀ z)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_all.mpr (fun i => Metric.tendsto_nhds.mp (h i) _ (half_pos hε))]
    with a ha using (solve_close H (fun i => (ha i).le) z).trans_lt (half_lt_self hε)

lemma zero_inner : 0 ∈ inner := by simp [inner]
lemma zero_disk : 0 ∈ disk := by simp [disk]

lemma isDisk_const (x : X) : IsDisk (fun _ => x) :=
  ⟨continuousOn_const, fun _ _ => at_const x _⟩

section
variable {f g : ℂ → X}

lemma IsDisk.boundary (hf : IsDisk f) :
    ContinuousOn f edge := hf.continuousOn.mono sphere_subset_closedBall

lemma IsDisk.congr (hf : IsDisk f) (he : EqOn g f disk) : IsDisk g :=
  ⟨hf.continuousOn.congr he, hf.on.congr isOpen_ball (he.mono ball_subset_closedBall)⟩

lemma IsDisk.ext (hf : IsDisk f) (hg : IsDisk g) (he : EqOn f g edge) :
    EqOn f g disk := by
  intro z hz
  exact dist_le_zero.mp (hf.dist_le hg (fun _ hx => (dist_eq_zero.mpr (he hx)).le) z hz)

lemma IsDisk.extend (hf : IsDisk f) :
    EqOn (extend f) f disk :=
  (extend_isDisk hf.boundary).ext hf (extend_edge hf.boundary)

lemma IsDisk.center (hf : IsDisk f) :
    center f = f 0 := hf.extend zero_disk

lemma extend_congr (hf : ContinuousOn f edge) (he : EqOn f g edge) :
    EqOn (extend f) (extend g) disk := by
  have hg := hf.congr he.symm
  exact (extend_isDisk hf).ext (extend_isDisk hg)
    ((extend_edge hf).trans (he.trans (extend_edge hg).symm))

lemma center_congr (hf : ContinuousOn f edge) (he : EqOn f g edge) :
    center f = center g := extend_congr hf he zero_disk

@[simp] lemma center_const (x : X) : center (fun _ => x) = x :=
  (isDisk_const x).center

lemma extend_dist_le (hf : ContinuousOn f edge) (hg : ContinuousOn g edge)
    {d : ℝ} (h : ∀ z ∈ edge, dist (f z) (g z) ≤ d) :
    ∀ z ∈ disk, dist (extend f z) (extend g z) ≤ d := by
  apply (extend_isDisk hf).dist_le (extend_isDisk hg)
  intro z hz
  rw [extend_edge hf hz, extend_edge hg hz]
  exact h z hz

lemma center_dist_le (hf : ContinuousOn f edge) (hg : ContinuousOn g edge)
    {d : ℝ} (h : ∀ z ∈ edge, dist (f z) (g z) ≤ d) :
    dist (center f) (center g) ≤ d :=
  extend_dist_le hf hg h _ zero_disk

lemma center_tendsto {α : Type*} {l : Filter α} {b : α → ℂ → X}
    (hf : ContinuousOn f edge) (hc : ∀ᶠ a in l, ContinuousOn (b a) edge)
    (h : TendstoUniformlyOn b f l edge) :
    Tendsto (fun a => center (b a)) l (𝓝 (center f)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hc, Metric.tendstoUniformlyOn_iff.mp h _ (half_pos hε)] with a ha he
  rw [dist_comm]
  exact (center_dist_le hf ha (fun z hz => (he z hz).le)).trans_lt (half_lt_self hε)

lemma stencil_center (hf : ContinuousOn f edge) :
    Tendsto (fun n => (stencil n).apply f 0) atTop (𝓝 (center f)) :=
  (stencil_tendsto hf).tendsto_at zero_disk

end

lemma On.isDisk {f : R → X} {U} (h : On f U) {p} (hp : HolOn p disk)
    (hm : MapsTo p disk U) : IsDisk (f ∘ p) := by
  have h' := h.comp hp hm
  exact ⟨h'.continuousOn, h'.mono ball_subset_closedBall⟩

/-! Stable -/

lemma Stable.univ : Stable (univ : Set X) :=
  ⟨isClosed_univ, MixClosed.univ, fun _ _ => trivial⟩

lemma Stable.inter {s t : Set X} (hs : Stable s) (ht : Stable t) :
    Stable (s ∩ t) :=
  ⟨hs.closed.inter ht.closed, hs.mix.inter ht.mix, fun hb hm =>
    ⟨hs.center_mem hb (fun _ hz => (hm hz).1), ht.center_mem hb (fun _ hz => (hm hz).2)⟩⟩

lemma Stable.iInter {α : Sort*} {s : α → Set X} (hs : ∀ a, Stable (s a)) :
    Stable (⋂ a, s a) :=
  ⟨isClosed_iInter (fun a => (hs a).closed), MixClosed.iInter (fun a => (hs a).mix),
    fun hb hm => mem_iInter.mpr fun a =>
      (hs a).center_mem hb (fun _ hz => mem_iInter.mp (hm hz) a)⟩

lemma Stable.closedBall (x : X) (r : ℝ) :
    Stable (Metric.closedBall x r) := by
  refine ⟨isClosed_closedBall, MixClosed.closedBall .., ?_⟩
  intro b hb hm
  rw [mem_closedBall]
  calc
    _ = dist (center b) (center (fun _ => x)) := by rw [center_const]
    _ ≤ r := center_dist_le hb continuousOn_const (fun _ hz => hm hz)

lemma Stable.extend_mem {s : Set X} (hs : Stable s)
    {b : ℂ → X} (hb : ContinuousOn b edge) (hm : MapsTo b edge s) :
    MapsTo (extend b) disk s :=
  fun _ hz => hs.closed.mem_of_tendsto ((stencil_tendsto hb).tendsto_at hz) (.of_forall fun n =>
    hs.solve_mem _ (fun i => hm ((stencil n).picks i)) _)

lemma Stable.of_solve {s : Set X} (hc : IsClosed s) (hm : MixClosed s)
    (hs : ∀ {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      {ι : Type} [Finite ι] [Nonempty ι] (H : Config S ι),
      ∀ x : ι → X, (∀ i, x i ∈ s) → ∀ z, solve H x z ∈ s) :
    Stable s := by
  refine ⟨hc, hm, ?_⟩
  intro b hb hb'
  exact hc.mem_of_tendsto (stencil_center hb) (.of_forall fun n =>
    hs _ _ (fun i => hb' ((stencil n).picks i)) _)

lemma Stable.closure_of_solve {s : Set X} (hm : MixClosed s)
    (hs : ∀ {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      {ι : Type} [Finite ι] [Nonempty ι] (H : Config S ι),
      ∀ x : ι → X, (∀ i, x i ∈ s) → ∀ z, solve H x z ∈ closure s) :
    Stable (closure s) := by
  refine .of_solve isClosed_closure hm.closure ?_
  intro _ _ _ _ _ _ ι _ _ H x hx z
  choose y hy hys using fun i => mem_closure_iff_seq_limit.mp (hx i)
  exact isClosed_closure.mem_of_tendsto (solve_tendsto (x:=fun n i => y i n) H hys z)
    (.of_forall fun n => hs _ _ (fun i => hy i n) z)

/-! Morphisms -/

lemma Preserves.id : Preserves (id : X → X) := ⟨continuous_id, fun h => h⟩

lemma Preserves.comp {p : X → Y} {q : Y → Z} (hq : Preserves q) (hp : Preserves p) :
    Preserves (q ∘ p) :=
  ⟨hq.continuous.comp hp.continuous, fun h => hq.disk (hp.disk h)⟩

namespace Preserves₂
variable {p : X → Y → Z}

lemma map_center (h : Preserves₂ p) {a b}
    (ha : ContinuousOn a edge) (hb : ContinuousOn b edge) :
    p (center a) (center b) = center (fun z => p (a z) (b z)) := by
  have he := h.disk (extend_isDisk ha) (extend_isDisk hb)
  exact he.center.symm.trans (center_congr he.boundary (fun z hz => by
    rw [extend_edge ha hz, extend_edge hb hz]))

lemma map_at (h : Preserves₂ p) {f g} {r : R}
    (hf : At f r) (hg : At g r) :
    At (fun z => p (f z) (g z)) r := by
  have h₁ : On f {z | At f z ∧ At g z} := fun _ hz => hz.1
  have h₂ : On g {z | At f z ∧ At g z} := fun _ hz => hz.2
  exact at_of_center (hf.eventually.and hg.eventually)
    (h.continuous.comp_continuousOn (h₁.continuousOn.prodMk h₂.continuousOn)) (fun _ hp hm =>
      (h.disk (h₁.isDisk hp hm) (h₂.isDisk hp hm)).center)

lemma map_solve (h : Preserves₂ p) (H : Config S ι) (x y) (z : S) :
    p (solve H x z) (solve H y z) = solve H (fun i => p (x i) (y i)) z := by
  refine congrFun (eq_solve H _ (f:=fun z => p (solve H x z) (solve H y z))
    (h.continuous.comp ((solve_continuous ..).prodMk (solve_continuous ..)))
    (fun z hz => h.map_at (on_solve _ _ z hz) (on_solve _ _ z hz)) ?_) z
  intro i z hz
  rw [solve_disk _ _ _ hz, solve_disk _ _ _ hz]

lemma of_center (hc : Continuous (Function.uncurry p))
    (h : ∀ a b, ContinuousOn a edge → ContinuousOn b edge →
      p (center a) (center b) = center (fun z => p (a z) (b z))) :
    Preserves₂ p := by
  refine ⟨hc, ?_⟩
  intro a b ha hb
  have hc' : ContinuousOn (fun z => p (a z) (b z)) W.disk :=
    hc.comp_continuousOn (ha.continuousOn.prodMk hb.continuousOn)
  refine ⟨hc', fun _ hz => at_of_center (isOpen_ball.mem_nhds hz)
    (hc'.mono ball_subset_closedBall) ?_⟩
  intro f hf hm
  have ha' := ha.on.isDisk hf hm
  have hb' := hb.on.isDisk hf hm
  exact (h _ _ ha'.boundary hb'.boundary).symm.trans
    (congrArg₂ p ha'.center hb'.center)

lemma of_solve (hc : Continuous (Function.uncurry p))
    (h : ∀ {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      {ι : Type} [Finite ι] [Nonempty ι] (H : Config S ι) (x y) (z : S),
      p (solve H x z) (solve H y z) = solve H (fun i => p (x i) (y i)) z) :
    Preserves₂ p := by
  refine of_center hc (fun a b ha hb => tendsto_nhds_unique ?_ (stencil_center ?_))
  · exact ((hc.tendsto _).comp ((stencil_center ha).prodMk_nhds (stencil_center hb))).congr
      (fun _ => h ..)
  · exact hc.comp_continuousOn (ha.prodMk hb)

end Preserves₂

namespace Preserves
variable {p : X → Y}

lemma dup (h : Preserves p) : Preserves₂ (fun x (_ : X) => p x) :=
  ⟨h.continuous.comp continuous_fst, fun hf _ => h.disk hf⟩

lemma map_center (h : Preserves p) {a} (ha : ContinuousOn a edge) :
    p (center a) = center (p ∘ a) :=
  h.dup.map_center ha ha

lemma map_at (h : Preserves p) {f} {r : R} (hf : At f r) :
    At (p ∘ f) r := h.dup.map_at hf hf

lemma map_solve (h : Preserves p) (H : Config S ι) (x : ι → X) (z : S) :
    p (solve H x z) = solve H (p ∘ x) z := h.dup.map_solve _ x x z

lemma of_center (hc : Continuous p)
    (h : ∀ b, ContinuousOn b edge → p (center b) = center (p ∘ b)) :
    Preserves p := by
  have hd : Preserves₂ (fun x (_ : X) => p x) :=
    .of_center (hc.comp continuous_fst) (fun _ _ hb _ => h _ hb)
  exact ⟨hc, fun hf => hd.disk hf hf⟩

lemma of_solve (hc : Continuous p)
    (h : ∀ {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      {ι : Type} [Finite ι] [Nonempty ι] (H : Config S ι) (x) (z : S),
      p (solve H x z) = solve H (p ∘ x) z) :
    Preserves p := by
  have hd : Preserves₂ (fun x (_ : X) => p x) :=
    .of_solve (hc.comp continuous_fst) (fun _ _ _ _ => h ..)
  exact ⟨hc, fun hf => hd.disk hf hf⟩

end Preserves

lemma Preserves.const (y : Y) : Preserves (fun _ : X => y) :=
  ⟨continuous_const, fun _ => isDisk_const y⟩

/-! Subspaces -/

section
variable {s : Set X} [hs : Stable s]

def subtypeSolver (H : Config S ι) : Solver s H where
  solve x z := ⟨solve H (Subtype.val ∘ x) z, hs.solve_mem _ (fun i => (x i).property) z⟩
  j x := j H (Subtype.val ∘ x)
  eq_disk _ i _ hz := Subtype.ext (solve_disk H _ i hz)
  solve_const a := funext (fun z => Subtype.ext (congrFun (solve_const H a.val) z))
  j_const a := j_const H a.val

lemma subtypeRegular {H : Config S ι} {C δ} (hr : Regular X H C δ) :
    (subtypeSolver (s:=s) H).Regular C δ :=
  ⟨hr.c_pos, hr.pos, hr.room,
    fun x o => hr.lip (Subtype.val ∘ x) o.val,
    fun x y o => hr.cost (Subtype.val ∘ x) (Subtype.val ∘ y) o.val⟩

variable [CAT0 s] [CompleteSpace s]

instance : WSpace s where
  solver := subtypeSolver
  regular H := (regular X H).imp fun _ => Exists.imp (fun _ => subtypeRegular)
  insertion H _ _ _ i x := WSpace.insertion H i (Subtype.val ∘ x)
  comparison H _ _ _ _ _ _ _ _ _ G x y := WSpace.comparison H G (Subtype.val ∘ x) (Subtype.val ∘ y)
  jensen H _ _ _ _ _ _ _ _ _ G x := WSpace.jensen H G (fun i => Subtype.val ∘ x i)

lemma Regular.subtype {H : Config S ι} {C δ} (hr : Regular X H C δ) :
    Regular s H C δ := subtypeRegular hr

@[simp] lemma solve_subtype (H : Config S ι) (x : ι → s) (z : S) :
    (solve H x z).val = solve H (fun i => (x i).val) z := rfl

lemma j_subtype (H : Config S ι) (x : ι → s) :
    j H x = j H (fun i => (x i).val) := rfl

lemma preserves_subtype : Preserves (Subtype.val : s → X) :=
  .of_solve continuous_subtype_val (fun _ _ _ => rfl)

lemma center_subtype {b : ℂ → s} (hb : ContinuousOn b edge) :
    (center b).val = center (fun z => (b z).val) :=
  preserves_subtype.map_center hb

end
end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
