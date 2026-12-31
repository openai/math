module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Obstruct.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Base
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Instances.ENat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Archiving a rectangle

This is the diagonal compactness step for the rectangle construction.
The input criterion is expressed entirely in terms of tests
to be met at individual finite stages and the ability to move between
stages. See `Rectangle.Stage` for the construction of such stages and
application of the criterion.

* `archive`, a general diagonal lemma with two kinds of conditions:
  open requirements preserved by guards, and successively enrolled
  constraints.
* `reserve` and `Holds`: jet observables for closed estimates to
  pass to the compactification, and their strict versions for use
  at finite stages.
* `Depth`, compactness along moving windows.
* `Persistent`: constraints on a cap (minus its center) kept under small changes
  in the sense of fixed and moving windows. We use two kinds:
  strict shell proximity to a reference metric, and reserve bounds.
* `View`: in the limit we have a family with dense regular approximations.
  Passing to limits with the constraints, we still have sliced vacuum metrics
  (and get all-order scale control).
* `Black`: the obstruction test at a stage. A nondegenerate witness
  in a deep limit implies this test robustly, so archiving will give
  the point singularity.
* `Bow`: compactified chords of the rectangle label set.
* `Exhibition`: our criterion of increasing-quality stages for
  producing the rectangle. Besides the obstruction witness, we ask each
  stage to pass stable chamber tests on tangent chord slopes. We don't
  need to know here what these tests are; in the application they're
  from the geometric probes.
* `Exhibition.panorama`: production of the rectangle (including
  the compact family of resolutions) by diagonal archive.
  See also `Panorama.secant`.

Compare PRS VI.F.1. We work with an inner lens, ahead of extending to
the radiating ends. Resolution families need no label dependence at
finite stages.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set TopologicalSpace Cyl
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-!
# Diagonal archive on an open domain

Toward the rectangle construction (PRS VI.F). We have finite stages consisting of fields,
continuously parametrized on compact label space and of finite regularity. Another step of
the construction can be carried out with arbitrary accuracy on compacta. The limit family
should be smooth in the domain variable, satisfy countably many open requirements and admit
dense resolution by individual smooth fields.

We prove an abstract diagonal lemma `archive`. Around stage `n` we protect a requirement by
a closed tube (**guard**) on a compact set, involving only the finite order `k n` available
for the comparison at this stage. Arrange these guards nested, shrinking, with orders tending
to infinity. Thus adherence to every guard uniquely determines the limit on the open domain.
Rather than prove completeness of an ambient metric we apply local smooth compactness with
guard bounds; we also use the guards for continuity of the resulting compact family.

We take, as parameter space, the labels with countably many isolated points adjoined for the
resolutions, accumulating everywhere on the label set.

In the application the labels are pairs of points of a Hilbert cube. We also
approximate *auxiliary* fields: slopes on a compact space of chords. Thus
we take a larger index space `A` and do the diagonal guarding on all indices;
but resolutions, the final parameter space, and infinity constraints concern
only the indices `α q` of actual labels.
-/

section

variable {A E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] public section

/-- An accuracy test. -/
def Near (k : ℕ) (K : Set E) (ε : ℝ) (f g : E → F) : Prop :=
  ∀ x ∈ K, ∀ i ≤ k,
    dist (iteratedFDeriv ℝ i f x) (iteratedFDeriv ℝ i g x) ≤ ε

/-- Joint smooth convergence allowing label drift. -/
def Approaches [TopologicalSpace A] (k : ℕ∞ω) (U : Set E)
    (g : ℕ → A → E → F) (f : A → E → F) : Prop :=
  ∀ j, Tendsto j atTop atTop → ∀ a, ∀ v : ℕ → A, Tendsto v atTop (𝓝 a) →
    TendsCOn k atTop (fun i => g (j i) (v i)) (f a) U

namespace Near

variable {k k' : ℕ} {K K' : Set E} {ε η r : ℝ} {f g h : E → F}

lemma refl (hε : 0 ≤ ε) : Near k K ε f f :=
  fun _ _ _ _ => (dist_self _).trans_le hε

lemma symm (p : Near k K ε f g) : Near k K ε g f :=
  fun _ hx _ hi => (dist_comm ..).trans_le (p _ hx _ hi)

lemma mono (p : Near k K ε f g) (hk : k' ≤ k) (hK : K' ⊆ K) (hr : ε ≤ r) :
    Near k' K' r f g :=
  fun _ hx _ hi => (p _ (hK hx) _ (hi.trans hk)).trans hr

lemma triangle (p : Near k K ε f g) (q : Near k K η g h) (hr : ε + η ≤ r) :
    Near k K r f h :=
  fun _ hx _ hi => (dist_triangle ..).trans
    ((add_le_add (p _ hx _ hi) (q _ hx _ hi)).trans hr)

lemma half (p : Near k K (ε / 2) f g) (q : Near k K (ε / 2) g h) :
    Near k K ε f h :=
  p.triangle q (add_halves _).le

end Near

lemma eventually_near {ι : Type} {l : Filter ι} {f : E → F} {g g' : ι → E → F}
    {k : ℕ} {K U : Set E} {ε : ℝ}
    (h : TendsCOn k l g f U) (h' : TendsCOn k l g' f U)
    (hK : IsCompact K) (hU : K ⊆ U) (hε : 0 < ε) :
    ∀ᶠ i in l, Near k K ε (g i) (g' i) := by
  unfold Near
  refine hK.eventually_all fun x hx => (eventually_all_finite (finite_Iic k)).mpr fun j hj => ?_
  exact (((h x (hU hx)).tendsto_jet j (Nat.cast_le.mpr hj)).dist
    ((h' x (hU hx)).tendsto_jet j (Nat.cast_le.mpr hj))).eventually_le_const
      ((dist_self _).trans_lt hε)

/-- Sequential way to check a uniform assertion. -/
lemma uniformly_on {Y : Type*} [TopologicalSpace Y]
    {K : Set Y} (hk : IsSeqCompact K) {P : ℕ → Y → Prop}
    (h : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ a ∈ K, ∀ y : ℕ → Y,
      Tendsto y atTop (𝓝 a) → ∃ i, P (j i) (y i)) :
    ∀ᶠ i in atTop, ∀ y ∈ K, P i y := by
  by_contra! hn
  obtain ⟨j, hj, hj'⟩ := extraction_of_frequently_atTop hn
  choose y hy hn using hj'
  obtain ⟨a, ha, k, hk, ht⟩ := hk hy
  obtain ⟨i, hi⟩ := h _ (hj.comp hk).tendsto_atTop a ha _ ht
  exact hn _ hi

lemma uniformly {Y : Type*} [TopologicalSpace Y] [SeqCompactSpace Y]
    {P : ℕ → Y → Prop}
    (h : ∀ (s : ℕ → ℕ), Tendsto s atTop atTop → ∀ a, ∀ v : ℕ → Y,
      Tendsto v atTop (𝓝 a) → ∀ᶠ i in atTop, P (s i) (v i)) :
    ∀ᶠ i in atTop, ∀ a, P i a := by
  simpa using uniformly_on (P := P) isSeqCompact_univ fun s hs a _ v hv => (h s hs a v hv).exists

lemma Approaches.eventually_near [TopologicalSpace A] [SeqCompactSpace A]
    {f : A → E → F} {g : ℕ → A → E → F} {k : ℕ} {K U : Set E} {ε : ℝ}
    (h : Approaches k U g f) (hc : ∀ a, TendsCOn k (𝓝 a) f (f a) U)
    (hK : IsCompact K) (hU : K ⊆ U) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a, Near k K ε (g n a) (f a) :=
  uniformly fun s hs a v hv => Rect.eventually_near (h s hs a v hv) ((hc a).reindex hv) hK hU hε

end

/-- Hypotheses for `archive`.

* A sequence of stage predicates on families of fields. A finite-regularity order at each
  stage, through which each family varies continuously in the labels.
* The possibility to move to the next stage arbitrarily accurately in that regularity;
  likewise to approximate any one labeled field by resolutions satisfying `Regular`.
* The stages ensure countably many open requirements: stage `n` robustly meets the `n`th one.
* We can also enroll *constraints* (`constraint`) consecutively, one per stage with
  a suitable choice of parameter; these stay valid when moving or resolving.
  These are not the open requirements: e.g. the constraints can control behavior
  at infinity not detected by the compact-open topology.
-/
structure Book [TopologicalSpace A] {Q : Type} (α : Q → A) (U : Set E)
    (stage : ℕ → (A → E → F) → Prop) (Regular : (E → F) → Prop)
    (goal : ℕ → (A → E → F) → Prop) (k : ℕ → ℕ)
    {B : Type} (constraint : ℕ → B → (E → F) → Prop) : Prop where
  isOpen : IsOpen U
  mono : Monotone k
  large : Tendsto k atTop atTop
  cont {n f} : stage n f → ∀ a, TendsCOn (k n) (𝓝 a) f (f a) U
  init : ∃ f, stage 0 f
  enroll {n f} : stage n f → ∃ c, ∀ a, constraint n c (f (α a))
  step {n f} : stage n f →
    ∀ c : ℕ → B, (∀ j ≤ n, ∀ a, constraint j (c j) (f (α a))) →
    ∀ K, IsCompact K → K ⊆ U → ∀ ε > 0,
      ∃ g, stage (n + 1) g ∧ (∀ a, Near (k n) K ε (g a) (f a)) ∧
        (∀ j ≤ n, ∀ a, constraint j (c j) (g (α a)))
  resolve {n f} : stage n f →
    ∀ (a : Q) (c : ℕ → B), (∀ j ≤ n, constraint j (c j) (f (α a))) →
    ∀ K, IsCompact K → K ⊆ U → ∀ ε > 0,
      ∃ g, Regular g ∧ (∀ x ∈ U, ContDiffAt ℝ ∞ g x) ∧ Near (k n) K ε g (f (α a)) ∧
        (∀ j ≤ n, constraint j (c j) g)
  robust {n f} : stage n f → ∀ g, Approaches (k n) U g f → ∀ᶠ i in atTop, goal n (g i)

/-! ## Exhaustions -/

namespace Archive

structure Scales {X : Type} [TopologicalSpace X] (U : Set X) where
  K : ℕ → Set X
  ε : ℕ → ℝ
  nested : Monotone K
  compact : ∀ n, IsCompact (K n)
  sub : ∀ n, K n ⊆ U
  cover : ∀ x ∈ U, ∃ n, K n ∈ 𝓝 x
  pos : ∀ n, 0 < ε n
  small : Tendsto ε atTop (𝓝 0)

lemma scales [FiniteDimensional ℝ E] {U : Set E} (h : IsOpen U) : Nonempty (Scales U) := by
  have := h.locallyCompactSpace
  let K := CompactExhaustion.choice U
  refine ⟨⟨fun n => Subtype.val '' K n, fun n => 1 / ((n : ℝ) + 1),
    fun _ _ le => image_mono (K.subset le), fun n => (K.isCompact n).image continuous_subtype_val,
    ?_, ?_, fun _ => one_div_pos.mpr (by positivity), tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩
  · rintro n x ⟨y, -, rfl⟩
    exact y.2
  · intro x hx
    obtain ⟨n, hn⟩ := K.exists_mem_nhds ⟨x, hx⟩
    exact ⟨n, h.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hn⟩

variable [TopologicalSpace A] {U : Set E}

def Smooth (U : Set E) (f : E → F) : Prop :=
  ∀ x ∈ U, ContDiffAt ℝ ∞ f x

/-- To check smooth convergence it suffices, for each point and
tolerance, to be that close (locally uniformly through the relevant
order) to some smoothly converging family. -/
lemma pursuit {ι : Type} {l : Filter ι} {g : ι → E → F} {f : E → F} {k : ℕ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ k f x) (hg : ∀ i, Smooth U (g i)) (ho : IsOpen U)
    (h : ∀ x ∈ U, ∀ ε > 0, ∃ (K : Set E), K ∈ 𝓝 x ∧
      ∃ p q, TendsCAt k l p q x ∧ Near k K ε q f ∧
        ∀ᶠ i in l, Near k K ε (g i) (p i)) : TendsCOn k l g f U := by
  intro x hx
  refine ⟨hf x hx, fun hm _ => ?_, fun j hj => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  · exact (tendsto_snd.eventually (ho.eventually_mem hx)).mono
      fun _ hz => (hg _ _ hz).of_le (hm.trans (WithTop.coe_le_coe.mpr le_top))
  · obtain ⟨K, hK, p, q, t, lq, lp⟩ := h x hx (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp (t.tendsto_jet _ hj) (ε / 3) (by positivity),
      tendsto_fst.eventually lp, tendsto_snd.eventually (eventually_mem_set.mpr hK)]
      with z ht zp zK
    have le := Nat.cast_le.mp hj
    exact (dist_triangle4 ..).trans_lt ((add_lt_add_of_lt_of_le
      (add_lt_add_of_le_of_lt (zp z.2 zK _ le) ht)
      (lq x (mem_of_mem_nhds hK) _ le)).trans_eq (by ring))

variable {stage : ℕ → (A → E → F) → Prop} {Regular : (E → F) → Prop}
    {goal : ℕ → (A → E → F) → Prop} {k : ℕ → ℕ}
    {B : Type} {constraint : ℕ → B → (E → F) → Prop}
    {Q : Type} {α : Q → A}
variable (b : Book α U stage Regular goal k constraint)

/-- Guarding an open requirement at a stage. -/
def Guards (s : Scales U) (p : (A → E → F) → Prop)
    (m t : ℕ) (f : A → E → F) : Prop :=
  ∀ g : A → E → F, (∀ a, Smooth U (g a)) →
    (∀ a, Near m (s.K t) (s.ε t) (g a) (f a)) → p g

include b in
lemma guardable (s : Scales U) {n : ℕ} {f : A → E → F} (h : stage n f) :
    ∀ᶠ t in atTop, Guards s (goal n) (k n) t f := by
  unfold Guards
  by_contra! H
  obtain ⟨t, ht, H⟩ := frequently_iff_seq_forall.mp H
  choose g smooth near bad using H
  have app : Approaches (k n) U g f := by
    intro j hj a v hv
    refine pursuit (fun x hx => (b.cont h a x hx).contDiffAt)
      (fun _ => smooth _ _) b.isOpen fun x hx ε hε => ?_
    obtain ⟨l, hl⟩ := s.cover x hx
    refine ⟨_, hl, _, _, (b.cont h a x hx).reindex hv, .refl hε.le, ?_⟩
    filter_upwards [(ht.comp hj).eventually (eventually_ge_atTop l),
      (s.small.comp (ht.comp hj)).eventually_le_const hε] with i ge small
    exact (near (j i) (v i)).mono le_rfl (s.nested ge) small
  obtain ⟨i, hi⟩ := (b.robust h g app).exists
  exact bad i hi

/-! ## Choosing the nested sequence -/

structure Trail (b : Book α U stage Regular goal k constraint) where
  s : Scales U
  f : ℕ → A → E → F
  t : ℕ → ℕ
  large : Tendsto t atTop atTop
  stageAt : ∀ n, stage n (f n)
  guards : ∀ n, Guards s (goal n) (k n) (t n) (f n)
  key : ℕ → B
  constraintAt : ∀ n, ∀ j ≤ n, ∀ a, constraint j (key j) (f n (α a))
  refines {n n' : ℕ} : n ≤ n' → ∀ a g,
    Near (k n') (s.K (t n')) (s.ε (t n')) g (f n' a) →
    Near (k n) (s.K (t n)) (s.ε (t n)) g (f n a)

private lemma chain {X : Type} (P : ℕ → X → Prop) (r : ℕ → X → X → Prop)
    (h₀ : ∃ x, P 0 x) (hs : ∀ n x, P n x → ∃ y, P (n + 1) y ∧ r n x y) :
    ∃ f : ℕ → X, ∀ n, P n (f n) ∧ r n (f n) (f (n + 1)) := by
  obtain ⟨x, hx⟩ := h₀
  choose g hg hr using hs
  let v (n : ℕ) : {x // P n x} := Nat.rec ⟨x, hx⟩ (fun n y => ⟨_, hg n y.1 y.2⟩) n
  exact ⟨_, fun n => ⟨(v n).2, hr _ _ (v n).2⟩⟩

private structure Page (A E F B : Type) where
  t : ℕ
  f : A → E → F
  c : ℕ → B

lemma trail [FiniteDimensional ℝ E] : Nonempty (Trail b) := by
  obtain ⟨s⟩ := scales b.isOpen
  let P (n : ℕ) (x : Page A E F B) :=
    stage n x.f ∧ Guards s (goal n) (k n) x.t x.f ∧
      ∀ j ≤ n, ∀ a, constraint j (x.c j) (x.f (α a))
  let region (n : ℕ) (x : Page A E F B) a : Set (E → F) :=
    {g | Near (k n) (s.K x.t) (s.ε x.t) g (x.f a)}
  let r (n : ℕ) (x y : Page A E F B) :=
    x.t < y.t ∧ (∀ j ≤ n, x.c j = y.c j) ∧
      ∀ a, region (n + 1) y a ⊆ region n x a
  have h₀ : ∃ x, P 0 x := by
    obtain ⟨f, hf⟩ := b.init
    obtain ⟨t, ht⟩ := (guardable b s hf).exists
    obtain ⟨c, hc⟩ := b.enroll hf
    refine ⟨⟨t, f, fun _ => c⟩, hf, ht, fun j hj => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj]
    exact hc
  have hs : ∀ n x, P n x → ∃ y, P (n + 1) y ∧ r n x y := by
    intro n x hx
    have hε := half_pos (s.pos x.t)
    obtain ⟨g, hg, h, hp⟩ := b.step hx.1 x.c hx.2.2 _ (s.compact x.t) (s.sub x.t) _ hε
    obtain ⟨t, ht, htx, small⟩ := ((guardable b s hg).and
      ((eventually_gt_atTop x.t).and (s.small.eventually_le_const hε))).exists
    obtain ⟨c, hc⟩ := b.enroll hg
    let d (j) := if j ≤ n then x.c j else c
    refine ⟨⟨t, g, d⟩, ⟨hg, ht, ?_⟩, htx, (fun j hj => (ite_eq_left hj).symm), fun a _ hy =>
      (Near.mono hy (b.mono n.le_succ) (s.nested htx.le) small).half (h a)⟩
    intro j hj
    change ∀ a, constraint j (if j ≤ n then x.c j else c) (g (α a))
    split
    · exact hp j ‹_›
    · rw [show j = n + 1 by omega]
      exact hc
  obtain ⟨v, hv⟩ := chain P r h₀ hs
  have ht : StrictMono (fun n => (v n).t) :=
    strictMono_nat_of_lt_succ (fun n => (hv n).2.1)
  refine ⟨⟨s, fun n => (v n).f, _, ht.tendsto_atTop, fun n => (hv n).1.1,
    fun n => (hv n).1.2.1, fun j => (v j).c j, ?_, ?_⟩⟩
  · intro n j hj
    have he : (v j).c j = (v n).c j := by
      induction hj with
      | refl => rfl
      | @step i hi ih => exact ih.trans ((hv i).2.2.1 j hi)
    rw [he]
    exact (hv n).1.2.2 j hj
  · exact fun h a _ hg => (antitone_nat_of_succ_le (f := fun i => region i (v i) a)
      (fun i => (hv i).2.2.2 a) h) hg

/-!
## The parameter space

Compactify using a sequence of labels: take its graph together
with the whole label set at infinity. With appropriate `w`, the graph
is dense. We will put the resolutions at the finite-index points.
-/

def graph (w : ℕ → A) : Set (ℕ∞ × A) := {z | ∀ n : ℕ, z.1 = n → z.2 = w n}

lemma closed_graph [T2Space A] (w : ℕ → A) : IsClosed (graph w) := by
  have : graph w = ⋂ n : ℕ, (({(n : ℕ∞)})ᶜ ×ˢ univ) ∪ (univ ×ˢ {w n}) := by
    ext
    simp [graph, imp_iff_not_or]
  rw [this]
  exact isClosed_iInter fun n =>
    ((ENat.isOpen_singleton (ENat.natCast_ne_top n)).isClosed_compl.prod isClosed_univ).union
      (isClosed_univ.prod isClosed_singleton)

def label (w : ℕ → A) (a : A) : graph w :=
  ⟨(⊤, a), fun n h => (ENat.natCast_ne_top n h.symm).elim⟩

def dot (w : ℕ → A) (n : ℕ) : graph w :=
  ⟨(n, w n), fun _ h => congrArg w (Nat.cast_injective h)⟩

omit [TopologicalSpace A] in
lemma cases_graph (w : ℕ → A) (x : graph w) :
    x ∈ range (dot w) ∨ x ∈ range (label w) := by
  rcases x with ⟨⟨_ | n, a⟩, h⟩
  · exact Or.inr ⟨a, rfl⟩
  · exact Or.inl ⟨n, Subtype.ext (Prod.ext rfl (h _ rfl).symm)⟩

lemma continuous_label (w : ℕ → A) : Continuous (label w) :=
  (continuous_const.prodMk continuous_id).subtype_mk _

lemma dense_dot [SeparableSpace A] [Nonempty A] : ∃ w : ℕ → A, DenseRange (dot w) := by
  let w (n : ℕ) := denseSeq A n.unpair.1
  refine ⟨w, fun x => ?_⟩
  rcases cases_graph w x with hx | ⟨a, rfl⟩
  · exact subset_closure hx
  · refine (denseRange_denseSeq A).induction_on a (isClosed_closure.preimage
      (continuous_label w)) fun j => ?_
    have t : Tendsto (fun n => dot w (j.pair n)) atTop
        (𝓝 (label w (denseSeq A j))) := by
      refine tendsto_subtype_rng.mpr (Tendsto.prodMk_nhds ?_ ?_)
      · exact ENat.tendsto_natCast_nhds_top.comp
          (tendsto_atTop_mono (Nat.right_le_pair j) tendsto_id)
      · simp [w, tendsto_const_nhds]
    exact isClosed_closure.mem_of_tendsto t
      (Eventually.of_forall fun _ => subset_closure (mem_range_self _))

lemma isolated_dot (w : ℕ → A) (n : ℕ) : ∀ᶠ x in 𝓝 (dot w n), x = dot w n := by
  filter_upwards [(continuous_subtype_val.fst.tendsto (dot w n)).eventually
    ((ENat.isOpen_singleton (ENat.natCast_ne_top n)).eventually_mem (mem_singleton _))]
    with x hx
  exact Subtype.ext (Prod.ext hx (x.property _ hx))

/-! ## Adherence to the guards gives continuity -/

namespace Trail
variable {b} (r : Trail b)

/-- Guard of stage `n`. -/
def inside (n : ℕ) (a : A) (g : E → F) : Prop :=
  Near (k n) (r.s.K (r.t n)) (r.s.ε (r.t n)) g (r.f n a)

lemma near {Y : Type} [TopologicalSpace Y] {g : Y → E → F} {u : Y → A}
    (hg : ∀ y, Smooth U (g y)) (hu : Continuous u) (y : Y)
    (hin : ∀ n, ∀ᶠ z in 𝓝 y, r.inside n (u z) (g z)) :
    TendsCOn ∞ (𝓝 y) g (g y) U := by
  suffices ∀ m : ℕ, TendsCOn m (𝓝 y) g (g y) U from
    fun x hx => .infty fun m => this m x hx
  intro m
  refine pursuit (fun x hx => (hg _ x hx).of_le (WithTop.coe_le_coe.mpr le_top))
    hg b.isOpen fun x hx ε hε => ?_
  obtain ⟨j, hj⟩ := r.s.cover x hx
  obtain ⟨n, hn, hm, hne⟩ := ((r.large.eventually (eventually_ge_atTop j)).and
    ((b.large.eventually (eventually_ge_atTop m)).and
      ((r.s.small.comp r.large).eventually_le_const hε))).exists
  exact ⟨_, hj, _, _,
    ((b.cont (r.stageAt n) _ x hx).reindex (hu.tendsto y)).of_le (Nat.cast_le.mpr hm),
    (Near.symm (hin n).self_of_nhds).mono hm (r.s.nested hn) hne,
    (hin n).mono fun _ h => Near.mono h hm (r.s.nested hn) hne⟩

lemma continuity [TopologicalSpace Q] (hα : Continuous α) {w : ℕ → Q} {g : graph w → E → F}
    (hg : ∀ x, Smooth U (g x)) (hin : ∀ (x : graph w) (n : ℕ),
      n ≤ x.1.1 → r.inside n (α x.1.2) (g x))
    (x : graph w) : TendsCOn ∞ (𝓝 x) g (g x) U := by
  intro y hy
  rcases cases_graph w x with ⟨i, rfl⟩ | ⟨a, rfl⟩
  · refine (hg (dot w i) y hy).tendsCAt.congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually (isolated_dot w i)] with z hz
    rw [hz]
  · refine r.near hg (hα.comp continuous_subtype_val.snd) (label w a) ?_ y hy
    exact fun n => ((continuous_subtype_val.fst.tendsto (label w a)).eventually_const_le
      (ENat.natCast_lt_top n)).mono fun z => hin z n

/-!
## Obtaining the smooth fields

* `limit`, for each index: we take a common ultrafilter and get smooth
  convergence along it, hence capturing all the guards.
* `each` organizes these limits together with one resolution at each
  finite-index point, capturing every guard up to that index.
-/

lemma earlier {i n : ℕ} (hle : n ≤ i) (a : A) : r.inside n a (r.f i a) :=
  r.refines hle _ _ (.refl (r.s.pos _).le)

/-- Regular points for the diagonal family. -/
lemma resolve (n : ℕ) (a : Q) : ∃ g, Regular g ∧ Smooth U g ∧
    (∀ m ≤ n, r.inside m (α a) g) ∧ (∀ j ≤ n, constraint j (r.key j) g) := by
  obtain ⟨g, reg, smooth, h, ht⟩ := b.resolve (r.stageAt n) a r.key
    (fun j hj => r.constraintAt n j hj a)
    _ (r.s.compact (r.t n)) (r.s.sub _) _ (r.s.pos (r.t n))
  exact ⟨g, reg, smooth, fun _ le => r.refines le _ _ h, ht⟩

lemma inside_of_tends {l : Filter ℕ} [NeBot l] (hl : l ≤ atTop)
    {a : A} {g : E → F} (h : TendsCOn ∞ l (fun i => r.f i a) g U) (n : ℕ) :
    r.inside n a g := by
  intro x hx j hj
  have hjet := (h _ (r.s.sub _ hx)).tendsto_jet j (WithTop.coe_le_coe.mpr le_top)
  exact le_of_tendsto ((hjet.comp (tendsto_id.prodMk tendsto_const_nhds)).dist
    (tendsto_const_nhds (x := iteratedFDeriv ℝ j (r.f n a) x)))
    ((eventually_ge_atTop n).filter_mono hl |>.mono fun _ hi => r.earlier hi _ _ hx _ hj)

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma limit (a : A) :
    ∃ g, TendsCOn ∞ (Ultrafilter.of (atTop : Filter ℕ)) (fun i => r.f i a) g U := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  refine ⟨fun x => limUnder (l : Filter ℕ) (fun i => r.f i a x), fun x hx => .infty fun m => ?_⟩
  obtain ⟨j, hj⟩ := r.s.cover x hx
  obtain ⟨n, hm, ht⟩ := ((b.large.eventually (eventually_ge_atTop (m + 1))).and
    (r.large.eventually (eventually_ge_atTop j))).exists
  have hK := mem_of_superset hj (r.s.nested ht)
  let C := jnorm (k n) (r.f n a) x + 1
  have tend : TendsCAt (k n) (l : Filter ℕ) (fun _ => r.f n a) (r.f n a) x :=
    (b.cont (r.stageAt n) a x hx).contDiffAt.tendsCAt
  refine .ascoli (B := C + r.s.ε (r.t n)) ?_
  filter_upwards [(tend.tendsto_jnorm le_rfl).eventually_le_const (lt_add_one _),
    tendsto_snd.eventually (eventually_mem_set.mpr hK),
    tendsto_fst.eventually ((eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _))]
    with z low hz ge
  have hcd : (m : ℕ∞ω) + 1 ≤ k z.1 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_le.mpr (hm.trans (b.mono ge))
  refine ⟨(b.cont (r.stageAt _) a _ (r.s.sub _ hz)).contDiffAt.of_le hcd,
    jnorm_le_iff.mpr fun d hd => ?_⟩
  exact (norm_le_insert' ..).trans (add_le_add ((iteratedFDeriv_le_jnorm (hd.trans hm)).trans low)
    (by simpa only [← dist_eq_norm] using r.earlier ge a _ hz d (hd.trans hm)))

end

lemma each {v : A → E → F} (hv : ∀ a, Smooth U (v a))
    (hi : ∀ n a, r.inside n a (v a))
    {w : ℕ → Q} (x : graph w) :
    ∃ g, Smooth U g ∧
      (∀ n : ℕ, n ≤ x.1.1 → r.inside n (α x.1.2) g) ∧
      (x.1.1 ≠ ⊤ → Regular g ∧ ∀ j : ℕ, j ≤ x.1.1 → constraint j (r.key j) g) ∧
      (x.1.1 = ⊤ → g = v (α x.1.2)) := by
  rcases cases_graph w x with ⟨i, rfl⟩ | ⟨a, rfl⟩
  · obtain ⟨g, reg, smooth, h, ht⟩ := r.resolve i (w i)
    exact ⟨g, smooth, fun n hn => h n (Nat.cast_le.mp hn),
      fun _ => ⟨reg, fun j hj => ht j (Nat.cast_le.mp hj)⟩,
      fun e => (ENat.natCast_ne_top i e).elim⟩
  · exact ⟨v (α a), hv _, fun n _ => hi n _, fun h => (h rfl).elim, fun _ => rfl⟩

end Trail
end Archive

open Archive in
/-- Diagonal archive. From `Book` data produce a compact continuous family, smooth on the open
domain, with a dense set of regular members. On labels (and adding auxiliary
fields) it meets all the requirements. We also return smooth convergence from a sequence
of stages (along a common filter on the stage index); thus closed relations between fields
can be passed to the limit. Each constraint is met (with some choice of its parameter)
on all but finitely many resolutions. -/
theorem archive [TopologicalSpace A] {Q : Type} [Nonempty Q]
    [TopologicalSpace Q] [CompactSpace Q] [MetrizableSpace Q]
    {α : Q → A} (hα : Continuous α)
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {U : Set E} {stage : ℕ → (A → E → F) → Prop} {Regular : (E → F) → Prop}
    {goal : ℕ → (A → E → F) → Prop} {k : ℕ → ℕ}
    {B : Type} {constraint : ℕ → B → (E → F) → Prop}
    (b : Book α U stage Regular goal k constraint) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (g : X → E → F) (label : Q → X) (R : Set X) (v : A → E → F),
      Continuous label ∧
      Dense R ∧ (∀ x ∈ R, Regular (g x)) ∧
      (∀ x, TendsCOn ∞ (𝓝 x) g (g x) U) ∧
      (∀ q, g (label q) = v (α q)) ∧
      (∀ a, TendsCOn ∞ (𝓝 a) v (v a) U) ∧
      (∀ n, goal n v) ∧
      (∀ j, ∃ c, {x | x ∈ R ∧ ¬ constraint j c (g x)}.Finite) ∧
      ∃ (l : Filter ℕ) (_ : NeBot l) (f : ℕ → A → E → F),
        (∀ n, stage n (f n)) ∧
        (∀ a, TendsCOn ∞ l (fun n => f n a) (v a) U) := by
  obtain ⟨r⟩ := trail b
  obtain ⟨w, hw⟩ := dense_dot (A := Q)
  have : CompactSpace (graph w) := isCompact_iff_compactSpace.mp (closed_graph w).isCompact
  choose v tends using r.limit
  have hv : ∀ a, Smooth U (v a) := fun a x hx => (tends a x hx).contDiffAt
  have hi : ∀ n a, r.inside n a (v a) := fun n a =>
    r.inside_of_tends (Ultrafilter.of_le _) (tends a) n
  choose g smooth inside regular eq using r.each hv hi (w := w)
  refine ⟨graph w, inferInstance, inferInstance, inferInstance, g, label w,
    range (dot w), v, continuous_label w, hw, ?_, r.continuity hα smooth inside,
    fun q => eq (label w q) rfl, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (regular _ (ENat.natCast_ne_top n)).1
  · exact fun a => r.near hv continuous_id a fun n => .of_forall (hi n)
  · exact fun n => r.guards n v hv (hi n)
  · refine fun j => ⟨r.key j, ((finite_Iio j).image (dot w)).subset ?_⟩
    rintro _ ⟨⟨n, rfl⟩, ht⟩
    exact ⟨n, lt_of_not_ge fun hn =>
      ht ((regular _ (ENat.natCast_ne_top n)).2 j (Nat.cast_le.mpr hn)), rfl⟩
  · exact ⟨Ultrafilter.of (atTop : Filter ℕ), inferInstance, r.f, r.stageAt, tends⟩

end

/-!
# Reserves

An envelope retained through stage updates and resolutions,
for the all-order scaled bound on the core.
Compare the envelope in PRS VI.F.1.
At each stage we have convergence locally and precompactness of deep
rescalings, through some comparison order. We use a continuous reciprocal
observable, `reserve`, on jets of this order, truncated by the slicing margin.
Preserve a *strict* lower bound that decays to zero toward the
puncture. In the final diagonal limit we retain the non-strict bound,
ensuring slicing along with the estimate.
-/

public section

section

variable {ι : Type*} {L : Filter ι}

/-! ## Translation facts -/

lemma tendsto_pow_down {k : ι → ℤ} (hk : Tendsto k L atBot) :
    Tendsto (fun i => (2 : ℝ) ^ k i) L (𝓝 0) := by
  have h : Tendsto (fun i => Cyl.shift (k i)) L atBot :=
    (tendsto_intCast_atBot_iff.2 hk).atBot_mul_const (Real.log_pos (by norm_num))
  simpa only [Function.comp_def, exp_shift] using Real.tendsto_exp_atBot.comp h

lemma tendsto_down_mul {p : ℕ} (hp : 0 < p) {k : ι → ℤ} (hk : Tendsto k L atBot) :
    Tendsto (fun i => k i * p) L atBot := by
  apply (tendsto_intCast_atBot_iff (R := ℝ)).1
  simp only [Int.cast_mul, Int.cast_natCast]
  exact (tendsto_intCast_atBot_iff.2 hk).atBot_mul_const (by positivity)

end

section

open EAlg

private def margin (m : Ten ℝ) : ℝ :=
  Metric.infDist m {n | Sliced (mat n)}ᶜ

private def cost (n : ℕ) (g : Fabric) (x : V 4) : ℝ :=
  max (cnorm n (met g) x)
    (max (cnorm n (fun y => (met g y)⁻¹) x)
      (cnorm n (fun y => ((met g y)⁻¹ 0 0)⁻¹) x))

/-- Continuous reciprocal observable, invariant under recentering
and positive exactly at sliced points. -/
def reserve (n : ℕ) (g : Fabric) (x : V 4) : ℝ :=
  min (margin (g x)) ((1 + cost n g x)⁻¹)

@[expose] def resFloor (c : ℝ) (x : V 4) : ℝ :=
  c / (1 + |Real.log ‖x‖|)

/-- The strict reserve test on a region of punctured spacetime. -/
@[expose] def Holds (n : ℕ) (c : ℝ) (g : Fabric) (U : Set (V 4)) : Prop :=
  ∀ x ∈ U, resFloor c x < reserve n g x

variable {c : ℝ} {g : Fabric} {x : V 4} {ι : Type*} {L : Filter ι}
  {n : ℕ}

private lemma margin_nonneg (m : Ten ℝ) : 0 ≤ margin m := Metric.infDist_nonneg

private lemma margin_pos {m : Ten ℝ} : 0 < margin m ↔ Sliced (mat m) := by
  have h : IsOpen {n | Sliced (mat n)} := by
    convert isOpen_sliced.preimage mat.continuous using 1
    ext n
    exact ⟨fun hn _ => hn, fun hn => hn (isSymm_mat n)⟩
  have h0 : ¬ Sliced (mat 0) := by
    rw [map_zero]
    exact fun hz => hz.det_ne Matrix.det_zero
  rw [margin, ← h.isClosed_compl.notMem_iff_infDist_pos ⟨0, h0⟩,
    notMem_compl_iff, mem_ofPred]

private lemma cost_nonneg (n : ℕ) (g : Fabric) (x) : 0 ≤ cost n g x :=
  le_max_of_le_left (cnorm_nonneg ..)

private lemma den_pos (n : ℕ) (g : Fabric) (x) : 0 < 1 + cost n g x :=
  add_pos_of_pos_of_nonneg zero_lt_one (cost_nonneg ..)

lemma reserve_nonneg (n : ℕ) (g : Fabric) (x) : 0 ≤ reserve n g x :=
  le_min (margin_nonneg _) (inv_pos.mpr (den_pos n g x)).le

lemma reserve_pos : 0 < reserve n g x ↔ Sliced (met g x) := by
  rw [reserve, lt_min_iff, and_iff_left (inv_pos.mpr (den_pos n g x)), margin_pos]
  rfl

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma cnorm_centered (n : ℕ) (G : V 4 → E) (x : V 4) :
    cnorm n G x = jnorm n (fun z => G (rad x • z + x)) 0 := by
  have e : (fun z => G (rad x • z + x)) = fun z => G (rad x • (z + dir x)) := by
    funext z
    rw [smul_add, rad_smul_dir]
  let F (z : V 4) := G (rad x • z)
  rw [e]
  change jnorm n F (dir x) = jnorm n (fun z => F (z + dir x)) 0
  rw [jnorm_comp_add_right n F, zero_add]

-- Like `Cyl.tendsto_cnorm`, including at zero (used on resolutions).

private lemma cnorm_tendsto {f : ι → V 4 → E} {G : V 4 → E} {y : ι → V 4}
    (hy : Tendsto y L (𝓝 x)) (h : TendsCAt n L f G x) :
    Tendsto (fun i => cnorm n (f i) (y i)) L (𝓝 (cnorm n G x)) := by
  have t : TendsCAt n L (fun i z => f i (rad (y i) • z + y i)) (fun z => G (rad x • z + x)) 0 := by
    apply (((tendsCAt_const ((continuous_rad.tendsto x).comp hy)).smul
      contDiffAt_id.tendsCAt).add (tendsCAt_const hy)).andThen
    simpa only [id_eq, smul_zero, zero_add]
  simp only [cnorm_centered]
  have r := (t.tendsto_jnorm le_rfl).comp (tendsto_id.prodMk tendsto_const_nhds)
  simpa only [Function.comp_def, id_eq] using r

end

lemma tendsto_reserve {f : ι → Fabric} {y : ι → V 4}
    (h : TendsCAt n L f g x) (hy : Tendsto y L (𝓝 x)) :
    Tendsto (fun i => reserve n (f i) (y i)) L (𝓝 (reserve n g x)) := by
  have hm : Tendsto (fun i => margin (f i (y i))) L (𝓝 (margin (g x))) :=
    ((Metric.continuous_infDist_pt _).tendsto _).comp (h.tendsto_apply hy)
  rcases (margin_nonneg (g x)).eq_or_lt with hm0 | hpos
  · have he : reserve n g x = margin (g x) := min_eq_left
      (hm0.ge.trans (inv_pos.mpr (den_pos ..)).le)
    rw [he, ← hm0]
    rw [← hm0] at hm
    exact squeeze_zero (fun _ => reserve_nonneg ..) (fun _ => min_le_left ..) hm
  · have hg : TendsCAt n L (fun i => met (f i)) (met g) x :=
      h.post mat.contDiff.contDiffAt
    have hi := hg.post (contDiffAt_matrix_inv (margin_pos.mp hpos).det_ne)
    have ht := (hi.post (Matrix.entryLinearMap ℝ ℝ 0 0).toContinuousLinearMap.contDiff.contDiffAt).inv
      (margin_pos.mp hpos).inv_neg.ne
    have hc : Tendsto (fun i => cost n (f i) (y i)) L (𝓝 (cost n g x)) :=
      (cnorm_tendsto hy hg).max ((cnorm_tendsto hy hi).max (cnorm_tendsto hy ht))
    exact hm.min ((tendsto_const_nhds.add hc).inv₀ (den_pos ..).ne')

lemma reserve_dy (n : ℕ) (g : Fabric) (x) (k : ℤ) :
    reserve n g (dy k x) = reserve n (g ∘ dy k) x := by
  unfold reserve cost
  rw [← cnorm_recenter, ← cnorm_recenter, ← cnorm_recenter]
  rfl

/-! ## The bound on a (possibly limiting) metric -/

lemma resFloor_pos (hc : 0 < c) (x) : 0 < resFloor c x :=
  div_pos hc (by positivity)

lemma slice_of_reserve (hc : 0 < c) (h : resFloor c x ≤ reserve n g x) :
    Sliced (met g x) :=
  reserve_pos.mp ((resFloor_pos hc x).trans_le h)

private lemma jet_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : V 4 → E} (hx : x ≠ 0) {j : ℕ} (hj : j ≤ n) :
    ‖x‖ ^ j * ‖iteratedFDeriv ℝ j M x‖ ≤ cnorm n M x := by
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg x) (norm_le_rad x) _) (norm_nonneg _))
  have h := (Cyc.cnorm_le_iff (g := M) hx).mp le_rfl j hj
  rwa [Cyc.sj, norm_smul, Real.norm_of_nonneg (pow_nonneg (rad_nonneg x) _)] at h

lemma jets_of_reserve (hc : 0 < c) (hx : x ≠ 0) (h : resFloor c x ≤ reserve n g x)
    {j : ℕ} (hj : j ≤ n) :
    ‖x‖ ^ j * ‖iteratedFDeriv ℝ j (met g) x‖ ≤ c⁻¹ * (1 + |Real.log ‖x‖|) ∧
    ‖x‖ ^ j * ‖iteratedFDeriv ℝ j (fun y => (met g y)⁻¹) x‖ ≤ c⁻¹ * (1 + |Real.log ‖x‖|) ∧
    ‖x‖ ^ j * ‖iteratedFDeriv ℝ j (fun y => ((met g y)⁻¹ 0 0)⁻¹) x‖ ≤ c⁻¹ * (1 + |Real.log ‖x‖|) := by
  have hi := one_div_le_one_div_of_le (resFloor_pos hc x) (h.trans (min_le_right ..))
  rw [resFloor, one_div, one_div, inv_inv, inv_div, div_eq_inv_mul] at hi
  have h' := (le_add_of_nonneg_left zero_le_one).trans hi
  rw [cost, max_le_iff, max_le_iff] at h'
  exact ⟨(jet_le hx hj).trans h'.1,
    (jet_le hx hj).trans h'.2.1, (jet_le hx hj).trans h'.2.2⟩

/-! ## Persistence under a local and deep compactness criterion -/

/-- Deep compactness with extracted limits satisfying `P`.
Like `Deep`, but sampling only every `p` ticks and with possibly more
properties of the limits (e.g., chamber temporal). -/
@[expose] def Depth (p n : ℕ) (P : Fabric → Prop) (f : ℕ → Fabric) : Prop :=
  ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
    ∀ k : ℕ → ℤ, Tendsto k atTop atBot →
      ∃ (φ : ℕ → ℕ) (g' : Fabric), StrictMono φ ∧
        TendsCOn n atTop (fun i => f (j (φ i)) ∘ dy (k (φ i) * p)) g' X ∧ P g'

variable {p : ℕ} {f : ℕ → Fabric} {P : Fabric → Prop}

lemma Deep.depth (h : Deep n f) : Depth 1 n Good f := by
  intro j hj k hk
  simpa only [Nat.cast_one, mul_one] using h j hj k hk

/-- Normalize a sequence tending to zero. -/
private lemma exists_recenter (hp : 0 < p) {y : ℕ → V 4}
    (hy : ∀ i, y i ∈ X) (ht : Tendsto y atTop (𝓝 0)) :
    ∃ (k : ℕ → ℤ) (z : ℕ → V 4), Tendsto k atTop atBot ∧
      (∀ i, z i ∈ band 0 (0 + Cyl.shift p)) ∧
      (∀ i, dy (k i * p) (z i) = y i) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  choose j hj using (fun i => exists_dy_mem_band (hy i) 0 hp')
  let z (i) := dy (j i * p) (y i)
  have he (i) : dy (-j i * p) (z i) = y i := by rw [neg_mul]; exact dy_neg_dy ..
  refine ⟨fun i => -j i, z, tendsto_atBot.mpr fun k => ?_, hj, he⟩
  have hr : Tendsto (fun i => rad (y i)) atTop (𝓝 0) := by
    simpa only [rad_zero, Function.comp_def] using (continuous_rad.tendsto _).comp ht
  filter_upwards [hr.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 2 ^ (k * p)))]
    with i hi
  have h1 : 1 ≤ rad (z i) := Real.exp_zero ▸ (mem_band_iff.mp (hj i)).1
  have h2 : (2 : ℝ) ^ (-j i * p) ≤ rad (y i) := by
    rw [← he i, rad_dy]
    exact le_mul_of_one_le_right (by positivity) h1
  exact ((mul_lt_mul_iff_left₀ hp').mp
    ((zpow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2)).reflect_lt (h2.trans_lt hi))).le

/-- Persistence criterion. For any compact set, check that a test passes:
* away from zero, along convergent sequences of points there; and
* on deep windows approaching some limit satisfying `P`.

The test need not be scale-invariant. -/
lemma Depth.persist (hd : Depth p n P f) (hp : 0 < p)
    {K : Set (V 4)} (hk : IsCompact K) {Q : ℕ → V 4 → Prop}
    (far : ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
      ∀ (x) (_ : x ∈ K ∩ X) (y : ℕ → V 4), Tendsto y atTop (𝓝 x) →
        ∀ᶠ i in atTop, Q (j i) (y i))
    (near : ∀ (j : ℕ → ℕ) (_ : Tendsto j atTop atTop) (k : ℕ → ℤ) (g : Fabric), P g →
      ∀ x ∈ X, TendsCAt n atTop (fun i => f (j i) ∘ dy (k i * p)) g x →
        ∀ z : ℕ → V 4, Tendsto z atTop (𝓝 x) →
          Tendsto (fun i => dy (k i * p) (z i)) atTop (𝓝[≠] 0) →
          ∀ᶠ i in atTop, Q (j i) (dy (k i * p) (z i))) :
    ∀ᶠ i in atTop, ∀ y ∈ K ∩ X, Q i y := by
  refine (uniformly_on (P := fun i x => x ∈ X → Q i x) hk.isSeqCompact ?_).mono
    fun i hi x hx => hi x hx.1 hx.2
  intro j hj a ha y ht
  rcases eq_or_ne a 0 with rfl | ha'
  · by_cases hy : ∀ i, y i ∈ X
    · obtain ⟨k, z, ht', hz, he⟩ := exists_recenter hp hy ht
      obtain ⟨φ, g, hφ, htg, hg⟩ := hd j hj k ht'
      obtain ⟨x, hx, ψ, hψ, htz⟩ :=
        (isCompact_band ..).tendsto_subseq (x := z ∘ φ) (fun i => hz (φ i))
      let σ := φ ∘ ψ
      have hz' : Tendsto (fun i => dy (k (σ i) * p) (z (σ i))) atTop (𝓝[≠] 0) := by
        simp only [he]
        exact tendsto_nhdsWithin_iff.mpr
          ⟨ht.comp (hφ.comp hψ).tendsto_atTop, .of_forall (fun i => hy _)⟩
      obtain ⟨i, hi⟩ := (near (j ∘ σ) (hj.comp (hφ.comp hψ).tendsto_atTop)
        (k ∘ σ) g hg x hx.1
        ((htg x hx.1).reindex hψ.tendsto_atTop) (z ∘ σ) htz hz').exists
      exact ⟨σ i, fun _ => by rw [← he]; exact hi⟩
    · obtain ⟨i, hi⟩ := not_forall.mp hy
      exact ⟨i, fun h => False.elim (hi h)⟩
  · obtain ⟨i, hi⟩ := (far j hj a ⟨ha, ha'⟩ y ht).exists
    exact ⟨i, fun _ => hi⟩

lemma tendsto_resFloor {y : ι → V 4} {d : ι → ℝ} (hd : Tendsto d L (𝓝 c))
    (hx : x ≠ 0) (hy : Tendsto y L (𝓝 x)) :
    Tendsto (fun i => resFloor (d i) (y i)) L (𝓝 (resFloor c x)) :=
  hd.div (tendsto_const_nhds.add ((hy.norm.log (norm_ne_zero_iff.mpr hx)).abs)) (by positivity)

lemma tendsto_resFloor_ne_zero {y : ι → V 4} {d : ι → ℝ} (hd : Tendsto d L (𝓝 c))
    (hy : Tendsto y L (𝓝[≠] 0)) :
    Tendsto (fun i => resFloor (d i) (y i)) L (𝓝 0) :=
  hd.div_atTop (tendsto_atTop_add_const_left _ _ (tendsto_abs_atBot_atTop.comp
    (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero.comp hy))))

lemma Depth.mono (hd : Depth p n P f) {Q : Fabric → Prop} (h : ∀ g, P g → Q g) :
    Depth p n Q f := by
  intro j hj k hk
  obtain ⟨φ, g, hφ, ht, hg⟩ := hd j hj k hk
  exact ⟨φ, g, hφ, ht, h g hg⟩

lemma Depth.holds (hd : Depth p n Good f) (hp : 0 < p)
    {K : Set (V 4)} (hk : IsCompact K)
    (ht : TendsCOn n atTop f g (K ∩ X))
    (hh : Holds n c g (K ∩ X)) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 c)) :
    ∀ᶠ i in atTop, Holds n (e i) (f i) (K ∩ X) := by
  refine hd.persist hp hk ?_ ?_
  · intro j hj x hx y hy
    exact (tendsto_resFloor (he.comp hj) hx.2 hy).eventually_lt
      (tendsto_reserve ((ht x hx).reindex hj) hy) (hh x hx)
  · intro j hj k g hg x hx ht z hz htz
    simp only [reserve_dy]
    exact (tendsto_resFloor_ne_zero (he.comp hj) htz).eventually_lt
      (tendsto_reserve ht hz) (reserve_pos.mpr (hg x hx))

lemma Tracks.depth {W : unitInterval → Fabric} {s : ℕ → ℤ → unitInterval}
    (h : Tracks p n W f s) (hw : ∀ a, P (W a)) :
    Depth p n P f := by
  intro j hj k hk
  obtain ⟨a, _, φ, hφ, ht⟩ :=
    isCompact_univ.tendsto_subseq (fun i => mem_univ (s (j i) (k i)))
  exact ⟨φ, W a, hφ,
    h (j ∘ φ) (hj.comp hφ.tendsto_atTop) (k ∘ φ) (hk.comp hφ.tendsto_atTop) a ht, hw a⟩

lemma Depth.of_le (hd : Depth p n P f) {m : ℕ} (hm : m ≤ n) :
    Depth p m P f := by
  intro j hj k hk
  obtain ⟨φ, g, hφ, ht, hg⟩ := hd j hj k hk
  exact ⟨φ, g, hφ, fun x hx => (ht x hx).of_le (Nat.cast_le.mpr hm), hg⟩

/-! ## Finding a common reserve -/

lemma holds_family {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [CompactSpace Y] {K : Set (V 4)} {G : Y → Fabric}
    (hp : 0 < p) (hk : IsCompact K)
    (ht : ∀ a, TendsCOn n (𝓝 a) G (G a) (K ∩ X))
    (hs : ∀ a x, x ∈ K ∩ X → Sliced (met (G a) x))
    (hd : ∀ y : ℕ → Y, Depth p n Good (G ∘ y)) :
    ∃ c > 0, ∀ a, Holds n c (G a) (K ∩ X) := by
  let e (i : ℕ) : ℝ := 1 / (i + 1)
  have h : ∀ᶠ i in atTop, ∀ a, Holds n (e i) (G a) (K ∩ X) := by
    refine uniformly fun j hj a y hy => (hd y).holds hp hk
      (fun x hx => (ht a x hx).reindex hy) ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp hj)
    intro x hx
    rw [resFloor, zero_div, reserve_pos]
    exact hs a x hx
  obtain ⟨i, hi⟩ := h.exists
  exact ⟨e i, by unfold e; positivity, hi⟩

lemma holds_compact {K : Set (V 4)} (hk : IsCompact K)
    (ht : ∀ x ∈ K, ContDiffAt ℝ n g x) (hs : ∀ x ∈ K, Sliced (met g x)) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), Holds n c g K := by
  have hc : ContinuousOn (reserve n g) K := fun x hx =>
    (show ContinuousAt (reserve n g) x from
      tendsto_reserve (ht x hx).tendsCAt tendsto_id).continuousWithinAt
  obtain ⟨a, ha, hr⟩ := hk.exists_forall_le' hc (fun x hx => reserve_pos.mpr (hs x hx))
  filter_upwards [Ioo_mem_nhdsGT ha] with c hc x hx
  have hi : resFloor c x ≤ c :=
    div_le_self hc.1.le (le_add_of_nonneg_right (abs_nonneg _))
  exact hi.trans_lt (hc.2.trans_le (hr x hx))

lemma resFloor_mono {d : ℝ} (h : c ≤ d) (x : V 4) :
    resFloor c x ≤ resFloor d x :=
  div_le_div_of_nonneg_right h (by positivity)

/-! ## Persistence of temporal inequalities -/

@[expose] def Warm (g : Fabric) (U : Set (V 4)) : Prop :=
  ∀ x ∈ U, Sliced (met g x) ∧ Tempered g x

lemma Sound.warm {r : ℕ∞ω} {U : Set (V 4)} (h : Sound r g U) :
    Warm g U :=
  fun x hx => ⟨h.sliced x hx, h.tempered x hx⟩

lemma Warm.mono {U V : Set (V 4)} (h : Warm g V) (hs : U ⊆ V) :
    Warm g U := fun _ hx => h _ (hs hx)

lemma Warm.good (h : Warm g X) : Good g :=
  fun x hx => (h x hx).1

private lemma ev_warm {y : ℕ → V 4}
    (h : Sliced (met g x) ∧ Tempered g x) (hx : x ≠ 0)
    (ht : TendsCAt n atTop f g x) (hy : Tendsto y atTop (𝓝 x)) :
    ∀ᶠ i in atTop, Sliced (met (f i) (y i)) ∧ Tempered (f i) (y i) :=
  (((tendsto_reserve ht hy).eventually (lt_mem_nhds (reserve_pos.mpr h.1))).mono
    (fun _ hi => reserve_pos.mp hi)).and (h.2.eventually hx h.1 hy (ht.tendsto_apply hy))

lemma Depth.warm (hd : Depth p n (fun a => Warm a X) f) (hp : 0 < p)
    {K : Set (V 4)} (hk : IsCompact K)
    (ht : TendsCOn n atTop f g (K ∩ X)) (hw : Warm g (K ∩ X)) :
    ∀ᶠ i in atTop, Warm (f i) (K ∩ X) := by
  refine hd.persist hp hk ?_ ?_
  · exact fun _ hj x hx _ hy => ev_warm (hw x hx) hx.2 ((ht x hx).reindex hj) hy
  · exact fun _ _ _ _ hg x hx ht _ hz _ =>
      (ev_warm (hg x hx) hx ht hz).mono fun _ hi => ⟨hi.1, tempered_dy_iff.mp hi.2⟩

end
end

/-!
# Archiving constraints and requirements for the rectangle

Here we apply the diagonal lemma. The criterion for existence
of the desired panorama has three pieces:

* The ability to move through stages, and resolve, keeping persistent
  constraints.
* Obstruction witnesses at stages, securing an open requirement
  against removability.
* Tangent tests at stages, also securing open requirements.

We get a `View` on a compact space with dense regular subset, and
a limiting family which satisfies all the requirements.
-/

/-! ## Persistent constraints -/

@[expose] public section

/-- A constraint that persists under improvement with moving-window control. -/
def Persistent (n : ℕ) (R : ℝ) (P : Fabric → Prop) : Prop :=
  ∀ ⦃g : Fabric⦄ ⦃f : ℕ → Fabric⦄ ⦃p : ℕ⦄, 0 < p → Depth p n Good f →
    TendsCOn n atTop f g (cap R ∩ X) → P g → ∀ᶠ i in atTop, P (f i)

namespace Persistent

variable {n : ℕ} {R : ℝ} {P Q : Fabric → Prop}

lemma raise (h : Persistent n R P) {m : ℕ} (hm : n ≤ m) :
    Persistent m R P :=
  fun _ _ _ hp hd ht hg => h hp (hd.of_le hm) (ht.of_le (Nat.cast_le.mpr hm)) hg

lemma and (h : Persistent n R P) (h' : Persistent n R Q) :
    Persistent n R (fun g => P g ∧ Q g) :=
  fun _ _ _ hp hd ht hg => (h hp hd ht hg.1).and (h' hp hd ht hg.2)

lemma all_le {m : ℕ} {P : ℕ → Fabric → Prop} (h : ∀ j ≤ m, Persistent n R (P j)) :
    Persistent n R (fun g => ∀ j ≤ m, P j g) :=
  fun _ _ _ hp hd ht hg => (eventually_all_finite (finite_Iic m)).mpr
    fun j hj => h j hj hp hd ht (hg j hj)

lemma holds (n : ℕ) (R c : ℝ) :
    Persistent n R (fun g => Holds n c g (cap R ∩ X)) :=
  fun _ _ _ hp hd ht hg => hd.holds hp isCompact_cap ht hg tendsto_const_nhds

end Persistent

lemma cap_sub_lens {R S : ℝ} (h : R < S) : cap R ∩ X ⊆ lens S :=
  fun _ hx => ⟨hx.2, (hx.1 hx.2).trans_lt h⟩

lemma lens_sub_cap {R : ℝ} : lens R ⊆ cap R ∩ X :=
  subset_inter lens_subset_cap lens_subset_X

/-! ## The screen: a shell to compare to the deck -/

def shell (s t : ℝ) : Set (V 4) := {x | rad x ∈ Icc s t}

-- `deck` ties the screen to its reference metric (for `Close`).

structure Screen (deck : Fabric) where
  /-- Radius requested. -/
  T : ℝ
  s : ℝ
  t : ℝ
  ε : ℝ
  /-- Outer cap. -/
  R : ℝ
  pos : 0 < T
  small : 0 < ε
  space : {x | rad x < T} ⊆ filled R
  aperture : shell s t ⊆ lens R

lemma screen (deck : Fabric) {T s t ε : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t < T) (hε : 0 < ε) :
    ∃ r : Screen deck, r.T = T ∧ r.s = s ∧ r.t = t ∧ r.ε = ε := by
  obtain ⟨C, hC⟩ := exists_bound_logSize
  let R := Real.log T + C
  have step {x : V 4} (hx : x ≠ 0) (hr : rad x < T) : logSize x < R :=
    (sub_le_iff_le_add'.mp (abs_le.mp (hC x hx)).2).trans_lt
      (add_lt_add_left (Real.log_lt_log (rad_pos_iff.mpr hx) hr) C)
  refine ⟨⟨T, s, t, ε, R, (hs.trans hst).trans ht, hε,
    fun _ hx => mem_filled.mpr fun h => step h hx, ?_⟩, rfl, rfl, rfl, rfl⟩
  intro x hx
  have hx' := rad_pos_iff.mp (hs.trans_le hx.1)
  exact ⟨hx', step hx' (hx.2.trans_lt ht)⟩

variable {deck : Fabric}

lemma isCompact_shell {s t : ℝ} : IsCompact (shell s t) :=
  (isCompact_rad_le t).of_isClosed_subset (isClosed_Icc.preimage continuous_rad) fun _ hx => hx.2

lemma tends_met {n : ℕ∞ω} {ι : Type*} {l : Filter ι}
    {f : ι → Fabric} {g : Fabric} {U : Set (V 4)}
    (h : TendsCOn n l f g U) :
    TendsCOn n l (fun i => met (f i)) (met g) U :=
  fun x hx => (h x hx).post EAlg.mat.contDiff.contDiffAt

namespace Screen

variable (r : Screen deck)

def Close (g : Fabric) : Prop :=
  ∃ η < r.ε / 2, Near G.order (shell r.s r.t) η (met g) (met deck)

lemma close : r.Close deck :=
  ⟨0, half_pos r.small, .refl le_rfl⟩

lemma persistent : Persistent G.order r.R r.Close := by
  rintro g f _ _ _ ht ⟨η, hη, hg⟩
  obtain ⟨η', hη', hl⟩ := exists_between hη
  have tm := tends_met ht
  exact (eventually_near tm (fun x hx => (tm x hx).contDiffAt.tendsCAt)
    isCompact_shell (r.aperture.trans lens_sub_cap) (sub_pos.mpr hη')).mono
    fun _ hi => ⟨η', hl, hi.triangle hg (sub_add_cancel ..).le⟩

lemma rad_mem {z : V 4} (hz : rad z < r.T) (hne : z ≠ 0) :
    z ∈ lens r.R :=
  ⟨hne, mem_filled.mp (r.space hz) hne⟩

end Screen

/-! ## What resolutions pass to the compactification -/

variable {Y : Type} [TopologicalSpace Y]

/-- The package obtained from dense resolutions, with reserves known
except for finitely many resolutions at each order. We absorb those
exceptions and pass to the whole space; see `View.floor`. -/
structure View (r : Screen deck) (f : Y → Fabric) (S : Set Y) : Prop where
  dense : Dense S
  regular : ∀ y ∈ S, Clear ∞ (f y) (cap r.R)
  close : ∀ y ∈ S, r.Close (f y)
  cont : ∀ y, TendsCOn ∞ (𝓝 y) f (f y) (lens r.R)
  some_floor : ∀ j, ∃ n ≥ j, ∃ c > 0, {y | y ∈ S ∧ ¬ Holds n c (f y) (cap r.R ∩ X)}.Finite

namespace View

variable {r : Screen deck} {f : Y → Fabric} {S : Set Y} (h : View r f S)
include h

lemma floor (j : ℕ) : ∃ n ≥ j, ∃ c > 0,
    ∀ y, ∀ x ∈ lens r.R, resFloor c x ≤ reserve n (f y) x := by
  obtain ⟨n, hn, c, hc, hf⟩ := h.some_floor j
  let U := cap r.R ∩ X
  let exceptions := {y | y ∈ S ∧ ¬ Holds n c (f y) U}
  have he : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ y ∈ exceptions, Holds n d (f y) (cap r.R) := by
    refine (eventually_all_finite hf).mpr fun y hy => ?_
    have hreg := (h.regular y hy.1).of_le (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))
    exact holds_compact isCompact_cap hreg.cd hreg.sliced
  obtain ⟨d, he', hd⟩ := (he.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hc))).exists
  refine ⟨n, hn, d, hd.1, fun y x hx => ?_⟩
  have t : Continuous (fun y => reserve n (f y) x) := continuous_iff_continuousAt.mpr
    fun y => tendsto_reserve ((h.cont y x hx).of_le (WithTop.coe_le_coe.mpr le_top))
      tendsto_const_nhds
  refine closure_minimal ?_ (isClosed_le continuous_const t) (h.dense y)
  intro z hz
  by_cases h' : Holds n c (f z) U
  · exact (resFloor_mono hd.2 x).trans (h' x (lens_sub_cap hx)).le
  · exact (he' z ⟨hz, h'⟩ x (lens_subset_cap hx)).le

lemma sliced (y : Y) (x : V 4) (hx : x ∈ lens r.R) :
    Sliced (met (f y) x) := by
  obtain ⟨_, _, _, hc, hd⟩ := h.floor 0
  exact slice_of_reserve hc (hd y x hx)

lemma vac (y : Y) (x : V 4) (hx : x ∈ lens r.R) :
    Coord.ricci (met (f y)) x = 0 := by
  ext j k
  have t : Continuous (fun y => Coord.ricci (met (f y)) x j k) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have ht := (tends_met (h.cont z) x hx).riemannUp (k := 0)
      (WithTop.coe_le_coe.mpr le_top) (h.sliced z x hx).det_ne
    exact tendsto_finsetSum Finset.univ fun i _ =>
      ((((ht.apply i).apply j).apply i).apply k).tendsto_apply tendsto_const_nhds
  apply closure_minimal _ (isClosed_eq t continuous_const) (h.dense y)
  exact fun z hz => congrArg (fun m : Mat 4 4 => m j k)
    ((h.regular z hz).vac x (lens_subset_cap hx))

lemma on_ball (y : Y) (x : V 4) (hx : rad x < r.T) (he : x ≠ 0 ∨ y ∈ S) :
    Sliced (met (f y) x) ∧ ContDiffAt ℝ ∞ (met (f y)) x ∧ Coord.ricci (met (f y)) x = 0 := by
  rcases he with hn | hy
  · have hl := r.rad_mem hx hn
    exact ⟨h.sliced _ _ hl, (tends_met (h.cont y) x hl).contDiffAt, h.vac y x hl⟩
  · have hc := filled_subset_cap (r.space hx)
    have hm := h.regular y hy
    exact ⟨hm.sliced x hc, EAlg.mat.contDiff.comp_contDiffAt x (hm.cd x hc), hm.vac x hc⟩

lemma near (label : G.Pair → Y) :
    (G.Raw.mk (fun y => met (f y)) S label).Near (met deck) r.s r.t r.ε := by
  intro y x hx j hj
  have : NeBot (𝓝[S] y) := mem_closure_iff_nhdsWithin_neBot.mp (h.dense y)
  apply lt_of_le_of_lt _ (half_lt_self r.small)
  have t := (tends_met (h.cont y) x (r.aperture hx)).tendsto_jet j
    (WithTop.coe_le_coe.mpr le_top)
  refine le_of_tendsto ((t.comp ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := S))).prodMk
    tendsto_const_nhds)).dist tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  obtain ⟨η, hη, hn⟩ := h.close z hz
  exact (hn x hx j hj).trans hη.le

end View
end

/-!
## Singular obstruction

Suppose a stage field approaches a witness on deep windows.
The obstruction-archiving principle then gives a robust quantitative
non-removability test: approximating the stage and then receding
gives a two-level limit that the principle can be applied to.
-/

private lemma tends_curry {E F ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [LocallyCompactSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : ι × κ → E → F} {g : ι → E → F} {g₀ : E → F}
    {n : ℕ∞ω} {l : Filter ι} {m : Filter κ}
    (ho : IsOpen U)
    (ht : TendsCOn n l g g₀ U)
    (hh : ∀ᶠ i in l, TendsCOn n m (fun j => f (i, j)) (g i) U) :
    TendsCOn n (l.curry m) f g₀ U := by
  intro x hx
  obtain ⟨K, hK, hi, hU⟩ := exists_compact_subset ho hx
  have htech {P : (ι × κ) × E → Prop}
      (h : ∀ᶠ z in l.curry m, ∀ y ∈ K, P (z, y)) :
      ∀ᶠ u in l.curry m ×ˢ 𝓝 x, P u := by
    filter_upwards [tendsto_fst.eventually h,
      tendsto_snd.eventually (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hi))]
      with u h₁ h₂ using h₁ u.2 h₂
  have t := (ht x hx).reindex (tendsto_fst.mono_left (curry_le_prod (m := m)))
  refine ⟨t.contDiffAt, fun hk hk' => ?_, fun k hk => ?_⟩
  · apply htech
    exact eventually_curry_iff.mpr (hh.mono fun i h =>
      hK.eventually_all fun y hy => (h y (hU hy)).eventually_contDiffAt hk hk')
  · apply (t.tendsto_jet k hk).congr_dist
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    apply htech
    exact eventually_curry_iff.mpr (hh.mono fun i h =>
      hK.eventually_all fun y hy => by
        have r := h y (hU hy)
        have c := r.contDiffAt.tendsCAt (l := m)
        have d := (c.tendsto_jet k hk).dist (r.tendsto_jet k hk)
        rw [dist_self] at d
        exact Metric.tendsto_nhds.mp d _ hε)

section
open Obstruct

/-- Test quantitatively against regular charts, in a lens
(the lens tunings are irrelevant except for tending to the puncture). -/
@[expose] public def Black (n : ℕ) (g : Fabric) : Prop :=
  Blind n (met g) (lens (-(n : ℝ)))

public lemma not_removable [Obstruct.API] {g : Fabric}
    (h : ∀ n, Black n g) : ¬ Removable (met g) := by
  refine Obstruct.API.no_removable (fun n U hU => ?_)
  obtain ⟨V, hv, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  obtain ⟨R, _, hr⟩ := exists_cap_subset hv 0
  obtain ⟨m, hm, hm'⟩ := ((eventually_ge_atTop n).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-R)))).exists
  apply Blind.mono hm _ (h m)
  exact fun x hx => hsub ⟨hr (lens_subset_cap (lens_mono (neg_le.mpr hm') hx)), hx.1⟩

/-- A stage has a witness if, in receding windows, we can see NoKilling on some ball. -/
@[expose] public def Shadow (g : Fabric) : Prop :=
  ∃ (p : ℕ) (A : Fabric), 0 < p ∧ Sound 2 A X ∧
    TendsCOn 1 atBot (fun k => g ∘ dy (k * p)) A X ∧
    ∃ (x : V 4) (r : ℝ), 0 < r ∧ Metric.ball x r ⊆ X ∧ Coord.NoKilling (met A) (Metric.ball x r)

lemma Shadow.robust [Obstruct.API] {g : Fabric} (hs : Shadow g) (n : ℕ)
    {ι : Type} {l : Filter ι} {f : ι → Fabric} {R : ℝ}
    (ht : TendsCOn 1 l f g (lens R)) :
    ∀ᶠ i in l, Black n (f i) := by
  obtain ⟨p, A, hp, ha, hwin, x, r, hr, hX, hnok⟩ := hs
  let D (k : ℤ) : V 4 → V 4 := dy (k * p)
  have hc : Tendsto (fun k : ℤ => (2 : ℝ) ^ (k * p)) atBot (𝓝 0) :=
    tendsto_pow_down (tendsto_down_mul hp tendsto_id)
  have little (T : ℝ) : ∀ᶠ k in atBot, MapsTo (D k) (Metric.ball x r) (lens T) := by
    have h : ∀ᶠ k in atBot, ∀ y ∈ Metric.closedBall x r, D k y ∈ filled T := by
      refine (isCompact_closedBall ..).eventually_all fun y _ => ?_
      have t : Tendsto (fun z : ℤ × V 4 => D z.1 z.2) (atBot ×ˢ 𝓝 y) (𝓝 0) := by
        rw [← zero_smul ℝ y]
        exact (hc.comp tendsto_fst).smul tendsto_snd
      exact t filled_mem_nhds_zero
    filter_upwards [h] with k hk y hy
    have hne : D k y ≠ 0 := (dy_eq_zero _).not.mpr (hX hy)
    exact ⟨hne, mem_filled.mp (hk y (Metric.ball_subset_closedBall hy)) hne⟩
  have both : TendsCOn 1 (atBot.curry l) (fun z => f z.2 ∘ D z.1) A (Metric.ball x r) := by
    apply tends_curry Metric.isOpen_ball (hwin.mono hX)
    filter_upwards [little R] with k hk y hy
    exact (contDiff_dy _).contDiffAt.tendsCAt.andThen (ht _ (hk hy))
  have hpunc : Tendsto (fun z : ℤ × ι => (2 : ℝ) ^ (z.1 * p)) (atBot.curry l) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hc.comp (tendsto_fst.mono_left curry_le_prod), .of_forall fun _ => ne_of_gt (by positivity)⟩
  have he : ∀ᶠ z in atBot.curry l, Blind n (met (f z.2)) (D z.1 '' Metric.ball x r) :=
    Obstruct.API.archive n hr (fun y hy =>
      ⟨EAlg.mat.contDiff.comp_contDiffAt y (ha.cd y (hX hy)), (ha.sliced y (hX hy)).toLorentz⟩)
      hnok hpunc (tends_met both)
  obtain ⟨k, hk, hk'⟩ := ((eventually_curry_iff.mp he).and (little (-(n : ℝ)))).exists
  exact hk.mono fun _ => Blind.mono le_rfl hk'.image_subset

end

/-!
## Compactified chords

In the rectangle construction we carry slopes on a compact space of
oriented chords of the label cube. We need a C¹-type property in order
to retain immersion in the final radiation measurements; continuous
dependence on this compact space suffices for the limit arguments.

Ordinary chords have parameter `0 < t ≤ 1`. In their closure we get
also degenerate chords (tangent information).
-/

@[expose] public section
open G (Label Pair)

namespace Bow

abbrev Ambient := Pair × Pair × Pair × ℝ

def Leads (p q v : Pair) (t : ℝ) : Prop :=
  ∀ b n, (q b n : ℝ) = p b n + t * (v b n : ℝ)

def ordinary : Set Ambient :=
  {c | c.2.2.2 ∈ Ioc (0 : ℝ) 1 ∧ Leads c.1 c.2.1 c.2.2.1 c.2.2.2}

end Bow

abbrev Bow := ↥(closure Bow.ordinary)

namespace Bow

def p (c : Bow) : Pair := c.1.1
def q (c : Bow) : Pair := c.1.2.1
def v (c : Bow) : Pair := c.1.2.2.1
def t (c : Bow) : ℝ := c.1.2.2.2

theorem continuous_p : Continuous p := continuous_subtype_val.fst
theorem continuous_q : Continuous q := continuous_subtype_val.snd.fst
theorem continuous_v : Continuous v := continuous_subtype_val.snd.snd.fst
theorem continuous_t : Continuous t := continuous_subtype_val.snd.snd.snd

theorem time (c : Bow) : c.t ∈ Icc (0 : ℝ) 1 :=
  (show closure ordinary ⊆ (fun c => c.2.2.2) ⁻¹' Icc (0 : ℝ) 1 from
    closure_minimal (fun _ h => Ioc_subset_Icc_self h.1)
      (isClosed_Icc.preimage continuous_snd.snd.snd)) c.2

scoped instance : CompactSpace Bow := by
  rw [isCompact_iff_compactSpace.symm]
  exact (isCompact_univ.prod (isCompact_univ.prod (isCompact_univ.prod isCompact_Icc))).of_isClosed_subset
    isClosed_closure (fun c hc => ⟨trivial, trivial, trivial, time ⟨c, hc⟩⟩)

theorem dense : Dense {c : Bow | 0 < c.t} := by
  intro c
  refine closure_subtype.mpr (closure_mono ?_ c.2)
  exact fun x hx => ⟨⟨x, subset_closure hx⟩, hx.1.1, rfl⟩

theorem coord (b : Bool) (i : ℕ) : Continuous (fun a : Pair => (a b i : ℝ)) :=
  continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply b))

theorem leads (c : Bow) : Leads c.p c.q c.v c.t := by
  intro b n
  have hp := coord b n
  have h : closure ordinary ⊆ {x | (x.2.1 b n : ℝ) =
      (x.1 b n : ℝ) + x.2.2.2 * (x.2.2.1 b n : ℝ)} :=
    closure_minimal (fun _ hx => hx.2 b n) (isClosed_eq (hp.comp continuous_snd.fst)
      ((hp.comp continuous_fst).add (continuous_snd.snd.snd.mul (hp.comp continuous_snd.snd.fst))))
  exact h c.2

theorem end_eq {c : Bow} (hc : c.t = 0) : c.q = c.p := by
  funext b i
  apply Subtype.ext
  rw [c.leads b i, hc, zero_mul, add_zero]

/-- Tangent test set, imposing a lower bound on a velocity component. -/
def stress (b : Bool) (n : ℕ) : Set Bow :=
  {c | c.t = 0 ∧ ∃ i < n, 1 / ((n : ℝ) + 1) ≤ |(c.v b i : ℝ)|}

theorem compact (b : Bool) (n : ℕ) : IsCompact (stress b n) := by
  have e : stress b n = {c | c.t = 0} ∩
      ⋃ i ∈ Iio n, {c : Bow | 1 / ((n : ℝ) + 1) ≤ |(c.v b i : ℝ)|} := by
    ext; simp [stress]
  rw [e]
  exact ((isClosed_eq continuous_t continuous_const).inter
    ((finite_Iio n).isClosed_biUnion fun i _ =>
      isClosed_le continuous_const ((coord b i).comp continuous_v).abs)).isCompact

theorem testable {c : Bow} {b : Bool} {i : ℕ} (hc : c.t = 0) (hi : (c.v b i : ℝ) ≠ 0) :
    ∀ᶠ n in atTop, c ∈ stress b n := by
  filter_upwards [eventually_gt_atTop i,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (abs_pos.mpr hi)]
    with n hn hi using ⟨hc, i, hn, hi⟩

theorem tested {c : Bow} {b : Bool} {n : ℕ} (hc : c ∈ stress b n) :
    c.t = 0 ∧ ∃ i < n, (c.v b i : ℝ) ≠ 0 := by
  obtain ⟨h, i, hi, hj⟩ := hc
  exact ⟨h, i, hi, abs_pos.mp (lt_of_lt_of_le (by positivity) hj)⟩

theorem tangent {ι : Type*} {l : Filter ι} [NeBot l] {P Q V : ι → Pair} {T : ι → ℝ}
    {a w : Pair} (hp : Tendsto P l (𝓝 a)) (hq : Tendsto Q l (𝓝 a)) (hv : Tendsto V l (𝓝 w))
    (ht : Tendsto T l (𝓝 0))
    (he : ∀ᶠ i in l, 0 < T i ∧ Leads (P i) (Q i) (V i) (T i)) :
    ∃ (c : Bow) (f : ι → Bow), c.p = a ∧ c.v = w ∧ c.t = 0 ∧ Tendsto f l (𝓝 c) ∧
      ∀ᶠ i in l, (f i).p = P i ∧ (f i).q = Q i ∧ (f i).t = T i := by
  let F i := (P i, Q i, V i, T i)
  have hF : Tendsto F l (𝓝 (a, a, w, 0)) :=
    hp.prodMk_nhds (hq.prodMk_nhds (hv.prodMk_nhds ht))
  have H : ∀ᶠ i in l, F i ∈ closure ordinary := by
    filter_upwards [he, ht.eventually_le_const zero_lt_one] with i hi ht
    exact subset_closure ⟨⟨hi.1, ht⟩, hi.2⟩
  let c : Bow := ⟨_, isClosed_closure.mem_of_tendsto hF H⟩
  classical
  refine ⟨c, fun i => if h : F i ∈ closure ordinary then ⟨_, h⟩ else c,
    rfl, rfl, rfl, tendsto_subtype_rng.mpr (hF.congr' ?_), ?_⟩
  · filter_upwards [H] with i hi; rw [dite_eq_left hi]
  · filter_upwards [H] with i hi; rw [dite_eq_left hi]; exact ⟨rfl, rfl, rfl⟩

end Bow

/-! ## The stage criterion -/

/-- Index set: primary labels plus auxiliary chords. -/
abbrev Ticket := Pair ⊕ Bow

abbrev Display := Ticket → Fabric

namespace Display

def scene (f : Display) (a : Pair) : Fabric := f (.inl a)

def slope (f : Display) (c : Bow) : Fabric := f (.inr c)

def Meets (f : Display) (P : Fabric → Prop) : Prop := ∀ a, P (f.scene a)

/-- Wing relations and slope identity. -/
structure FrameRules (f : Display) (R : ℝ) : Prop where
  wing : ∀ x ∈ lens R, ∀ (p q : Pair) (b : Bool), side b x → p b = q b → f.scene p x = f.scene q x
  rim : ∀ x ∈ lens R, ∀ b, side b x → 0.12 < rad (sp (outof b x)) →
    ∀ p q, f.scene p x = f.scene q x
  chord : ∀ x ∈ lens R, ∀ c : Bow, f.scene c.q x - f.scene c.p x = c.t • f.slope c x

def Cont (f : Display) (k : ℕ∞ω) (R : ℝ) : Prop :=
  ∀ a, TendsCOn k (𝓝 a) f (f a) (lens R)

/-- Stage `n` test of tangents. -/
def Passes (f : Display) (test : ℕ → Bool → Fabric → Fabric → Prop) (n : ℕ) : Prop :=
  ∀ b, ∀ c ∈ Bow.stress b n, test n b (f.scene c.p) (f.slope c)

end Display

/-- One can move between two stages with arbitrary accuracy, retaining
constraints on primary fields. -/
def Move (R : ℝ) (m : ℕ) (old next : Display → Prop) : Prop :=
  ∀ f, old f → ∀ P, Persistent m R P → f.Meets P →
    ∀ K, IsCompact K → K ⊆ lens R → ∀ ε > 0,
      ∃ g, next g ∧ g.Meets P ∧ ∀ a, Near m K ε (g a) (f a)

/-- One can replace a primary field by a resolution (through the center). -/
def CanResolve (R : ℝ) (m : ℕ) (g : Fabric) : Prop :=
  ∀ P, Persistent m R P → P g →
    ∀ K, IsCompact K → K ⊆ lens R → ∀ ε > 0,
      ∃ f, Clear ∞ f (cap R) ∧ P f ∧ Near m K ε f g

def Stable (test : ℕ → Bool → Fabric → Fabric → Prop) (R : ℝ) : Prop :=
  ∀ n b f g F H, test n b f g →
    TendsCOn 3 atTop F f (lens R) → TendsCOn 3 atTop H g (lens R) →
    ∀ᶠ i : ℕ in atTop, test n b (F i) (H i)

/-- What we require of a display at stage `n` and comparison order
`m`. We test only a compact set of tangent directions at this stage. -/
structure Achievement (R : ℝ) (test : ℕ → Bool → Fabric → Fabric → Prop)
    (n m : ℕ) (f : Display) : Prop where
  rules : f.FrameRules R
  cont : f.Cont m R
  passes : f.Passes test n
  shadow : f.Meets Shadow
  floor : ∃ c > 0, f.Meets (fun g => Holds m c g (cap R ∩ X))
  resolve : f.Meets (CanResolve R m)

/-- Criterion for archiving on the desired inner lens with a given
sequence of chamber tests on tangent fields. Comparison orders may
grow as slowly as necessary. -/
structure Exhibition (deck : Fabric) (R : ℝ) (test : ℕ → Bool → Fabric → Fabric → Prop) where
  k : ℕ → ℕ
  stage : ℕ → Display → Prop
  mono : Monotone k
  large : Tendsto k atTop atTop
  min : ∀ n, max G.order 3 ≤ k n
  seed : ∀ P, Persistent (k 0) R P → P deck → ∃ f, stage 0 f ∧ f.Meets P
  move : ∀ n, Move R (k n) (stage n) (stage (n + 1))
  achieved : ∀ n f, stage n f → Achievement R test n (k n) f

variable {deck : Fabric} {test : ℕ → Bool → Fabric → Fabric → Prop}
  {R : ℝ} {n m : ℕ} {f : Display}

/-- The final package: rectangle together with resolutions. -/
structure Panorama {Y : Type} [TopologicalSpace Y] (r : Screen deck)
    (test : ℕ → Bool → Fabric → Fabric → Prop)
    (g : Y → Fabric) (label : Pair → Y) (regular : Set Y) (f : Display) : Prop where
  view : View r g regular
  label_cont : Continuous label
  eq : ∀ a, g (label a) = f.scene a
  rules : f.FrameRules r.R
  cont : f.Cont ∞ r.R
  black : ∀ n, f.Meets (Black n)
  passes : ∀ n, f.Passes test n

lemma Achievement.robust [Obstruct.API] (h : Achievement R test n m f)
    (ht : Stable test R) (hm : 3 ≤ m) {g : ℕ → Display}
    (hg : Approaches m (lens R) g f) :
    ∀ᶠ i in atTop, (g i).Meets (Black n) ∧ (g i).Passes test n := by
  have le : (3 : ℕ∞ω) ≤ m := by exact_mod_cast hm
  rw [eventually_and]
  refine ⟨uniformly (fun s hs a v hv => ?_), eventually_all.mpr fun b =>
    uniformly_on (Bow.compact b n).isSeqCompact fun s hs c hc v hv => Eventually.exists (f := atTop) ?_⟩
  · exact (h.shadow a).robust n
      ((hg s hs _ _ ((continuous_inl.tendsto a).comp hv)).of_le (le_trans (by decide) le))
  · exact ht n b _ _ _ _ (h.passes b c hc)
      ((hg s hs _ _ (((continuous_inl.comp Bow.continuous_p).tendsto c).comp hv)).of_le le)
      ((hg s hs _ _ ((continuous_inr.tendsto c).comp hv)).of_le le)

lemma Display.FrameRules.limit {l : Filter ℕ} [NeBot l] {g : ℕ → Display}
    (hg : ∀ i, (g i).FrameRules R)
    (ht : ∀ a, TendsCOn ∞ l (fun i => g i a) (f a) (lens R)) :
    f.FrameRules R := by
  have t (a) (x) (hx : x ∈ lens R) :=
    (ht a x hx).tendsto_apply (tendsto_const_nhds (x := x))
  constructor
  · exact fun x hx p q b hb he => tendsto_nhds_unique_of_eventuallyEq
      (t _ x hx) (t _ x hx) (.of_forall fun i => (hg i).wing x hx p q b hb he)
  · exact fun x hx b hb h p q => tendsto_nhds_unique_of_eventuallyEq (t _ x hx) (t _ x hx)
      (.of_forall fun i => (hg i).rim x hx b hb h p q)
  · exact fun x hx c => tendsto_nhds_unique_of_eventuallyEq
      ((t _ x hx).sub (t _ x hx)) (tendsto_const_nhds.smul (t _ x hx))
      (.of_forall fun i => (hg i).chord x hx c)

/-- From moving through stages to a compact rectangle. -/
theorem Exhibition.panorama [Obstruct.API] (r : Screen deck) (e : Exhibition deck r.R test)
    (ht : Stable test r.R) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (g : Y → Fabric), ∃ label regular f, Panorama r test g label regular f := by
  let H n (c : {s : ℝ // 0 < s}) g := Holds (e.k n) c g (cap r.R ∩ X)
  have b : Book (Sum.inl : Pair → Ticket) (lens r.R)
      (fun n (f : Display) => e.stage n f ∧ f.Meets r.Close)
      (fun g => Clear ∞ g (cap r.R) ∧ r.Close g)
      (fun n (f : Display) => f.Meets (Black n) ∧ f.Passes test n) e.k H := by
    let P n (c : ℕ → _) g := r.Close g ∧ ∀ j ≤ n, H j (c j) g
    have cl (n) : Persistent (e.k n) r.R r.Close :=
      r.persistent.raise ((le_max_left ..).trans (e.min n))
    have ps n c : Persistent (e.k n) r.R (P n c) :=
      (cl n).and (.all_le fun j hj => (Persistent.holds ..).raise (e.mono hj))
    refine ⟨isOpen_lens, e.mono, e.large, (fun h => (e.achieved _ _ h.1).cont),
      e.seed _ (cl 0) r.close, ?_, ?_, ?_, ?_⟩
    · intro n f h
      obtain ⟨c, hc, hh⟩ := (e.achieved n f h.1).floor
      exact ⟨⟨c, hc⟩, hh⟩
    · intro n f h c hc K hK hs ε hε
      obtain ⟨g, hg, hP, hn⟩ := e.move n f h.1 _ (ps n c)
        (fun a => ⟨h.2 a, fun j hj => hc j hj a⟩) K hK hs ε hε
      exact ⟨g, ⟨hg, fun a => (hP a).1⟩, hn, fun j hj a => (hP a).2 j hj⟩
    · intro n f h a c hc K hK hs ε hε
      obtain ⟨g, hg, hP, hn⟩ := (e.achieved n f h.1).resolve a _
        (ps n c) ⟨h.2 a, hc⟩ K hK hs ε hε
      exact ⟨g, ⟨hg, hP.1⟩, (hg.mono lens_subset_cap).cd, hn, hP.2⟩
    · exact fun {n f} h _ => (e.achieved n f h.1).robust ht ((le_max_right ..).trans (e.min n))
  let : Nonempty Pair := ⟨fun _ _ => ⟨0, by norm_num⟩⟩
  obtain ⟨Y, t, cmp, mtr, g, α, S, f, ca, hd, reg, cg, eq, cf, goal, floor, l, ne, F, hs, hF⟩ :=
    archive continuous_inl b
  refine ⟨Y, t, cmp, mtr, g, α, S, f,
    ⟨hd, fun y hy => (reg y hy).1, fun y hy => (reg y hy).2, cg, ?_⟩, ca, eq,
    Display.FrameRules.limit (fun i => (e.achieved i _ (hs i).1).rules) hF,
    cf, fun n => (goal n).1, fun n => (goal n).2⟩
  intro j
  obtain ⟨n, hn⟩ := (e.large.eventually (eventually_ge_atTop j)).exists
  obtain ⟨c, hc⟩ := floor n
  exact ⟨_, hn, c.1, c.2, hc⟩

namespace Panorama

variable {Y : Type} [TopologicalSpace Y] {r : Screen deck}
  {g : Y → Fabric} {α : Pair → Y} {S : Set Y} (h : Panorama r test g α S f)
include h

theorem ready : (G.Raw.mk (fun y => met (g y)) S α).Ready r.T := by
  have e (p q : Pair) (x : V 4) (hx : f.scene p x = f.scene q x) :
      met (g (α p)) x = met (g (α q)) x := by
    rw [h.eq p, h.eq q, met, met, hx]
  refine ⟨r.pos, h.view.dense, h.label_cont,
    fun y x hx he => (h.view.on_ball y x hx he).1,
    fun y x hx he => (h.view.on_ball y x hx he).2.1,
    fun y x hx he => (h.view.on_ball y x hx he).2.2,
    fun y x hx he => tends_met (h.view.cont y) x (r.rad_mem hx he), ?_, ?_⟩
  · intro p q b hp x hx hsign
    have hn : x ≠ 0 := by rintro rfl; simp at hsign
    have hs : side b x := by
      cases b
      · exact le_of_lt (by simpa [G.sign] using hsign)
      · exact le_of_lt (by simpa [G.sign] using hsign)
    exact e p q x (h.rules.wing x (r.rad_mem hx hn) p q b hs hp)
  · intro p q x hx hr
    have hn : x ≠ 0 := by rintro rfl; simp at hr
    obtain ⟨b, hb⟩ := exists_side x
    have hi := (near_rim hn hr.le b).2.1
    exact e p q x (h.rules.rim x (r.rad_mem hx hn) b hb (lt_of_lt_of_le (by norm_num) hi) p q)

/-- Even with both labels moving, strict tangent slopes converge smoothly.
If the tangent is nonzero on a given side, we pass that side's tests
cofinally at the limiting slope. -/
theorem secant {ι : Type*} {l : Filter ι} [NeBot l] {p q v : ι → Pair} {t : ι → ℝ}
    {a w : Pair} (hp : Tendsto p l (𝓝 a)) (hq : Tendsto q l (𝓝 a)) (hv : Tendsto v l (𝓝 w))
    (ht : Tendsto t l (𝓝 0))
    (he : ∀ᶠ i in l, 0 < t i ∧ Bow.Leads (p i) (q i) (v i) (t i)) :
    ∃ d : Fabric,
      TendsCOn ∞ l
        (fun i x => (t i)⁻¹ • (met (g (α (q i))) x - met (g (α (p i))) x))
        (met d) (lens r.R) ∧
      ∀ b j, (w b j : ℝ) ≠ 0 → ∀ᶠ n in atTop, test n b (g (α a)) d := by
  obtain ⟨c, v', cp, cv, ct, hc, e⟩ := Bow.tangent hp hq hv ht he
  subst a w
  refine ⟨f.slope c, fun x hx => ?_, fun b j hw => ?_⟩
  · have T : TendsCOn ∞ l (fun i => f.slope (v' i)) (f.slope c) (lens r.R) :=
      fun y hy => (h.cont (.inr c) y hy).reindex ((continuous_inr.tendsto c).comp hc)
    refine (tends_met T x hx).congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually e, tendsto_fst.eventually he,
      tendsto_snd.eventually (isOpen_lens.eventually_mem hx)] with z hz hne hy
    unfold met
    rw [← hz.1, ← hz.2.1, h.eq, h.eq, ← map_sub, h.rules.chord z.2 hy,
      hz.2.2, map_smul, inv_smul_smul₀ hne.1.ne']
  · rw [h.eq]
    exact (Bow.testable ct hw).mono fun n => h.passes n b c

end Panorama
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect
