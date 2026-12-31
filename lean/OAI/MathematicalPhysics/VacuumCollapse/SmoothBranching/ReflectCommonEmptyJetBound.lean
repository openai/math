module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm

/-!
# Locally bounded families of jets

`JetBound M k n f s`: for each index `i`, `f i` is C^k through `s` (on
some neighborhood); `n ≤ k`; in charts, jets through order `n` are
locally uniformly bounded on `s`.

`Nice` (`k = ∞`) is the main case. Use e.g. for estimating a linear
operator built by many steps of differentiation, composition with
fixed smooth maps, integration, gluing, etc. To show a sup estimate,
argue that input families with bounded high norm have outputs with
bounded lower norm. Then scale. This avoids carrying constants and
lets the proof localize freely.

Here: algebra, composition, characterization with frames.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology

sb_fix_matrix

namespace ADS
open SmoothBranching.Extensions

/-! ### Bounds on filters -/

lemma nat_le_infty {n : ℕ} : (n : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

variable {ι κ σ : Type*}

/-- Uniform upper bound. -/
def LocBound {X : Type*} (l : Filter X) (f : ι → X → ℝ) : Prop :=
  ∃ C, ∀ᶠ y in l, ∀ i, f i y ≤ C

namespace LocBound

variable {X Y : Type*} {l l' : Filter X} {l₂ : Filter Y} {f g : ι → X → ℝ}

lemma mono (hf : LocBound l f) (h : l' ≤ l) : LocBound l' f :=
  hf.imp fun _ hC => hC.filter_mono h

lemma of_le (hf : LocBound l f) (h : ∀ᶠ y in l, ∀ i, g i y ≤ f i y) :
    LocBound l g := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, (h.and hC).mono fun _ hy i => (hy.1 i).trans (hy.2 i)⟩

lemma reindex (hf : LocBound l f) (r : κ → ι) :
    LocBound l (fun j => f (r j)) :=
  hf.imp fun _ hC => hC.mono fun _ hy j => hy (r j)

lemma comp (hf : LocBound l f) {u : Y → X} (hu : Tendsto u l₂ l) :
    LocBound l₂ (fun i y => f i (u y)) :=
  hf.imp fun _ hC => hu.eventually hC

lemma pos (hf : LocBound l f) : ∃ C, 0 < C ∧ ∀ᶠ y in l, ∀ i, f i y ≤ C := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..),
    hC.mono fun _ hy i => (hy i).trans (le_max_left ..)⟩

lemma add (hf : LocBound l f) (hg : LocBound l g) :
    LocBound l (fun i y => f i y + g i y) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C+D, (hC.and hD).mono fun _ hy i => add_le_add (hy.1 i) (hy.2 i)⟩

lemma max (hf : LocBound l f) (hg : LocBound l g) :
    LocBound l (fun i y => max (f i y) (g i y)) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨_, (hC.and hD).mono fun _ hy i => max_le_max (hy.1 i) (hy.2 i)⟩

lemma mul (hf : LocBound l f) (hg : LocBound l g) (h : ∀ i y, 0 ≤ g i y) :
    LocBound l (fun i y => f i y * g i y) := by
  obtain ⟨C, hpos, hC⟩ := hf.pos
  obtain ⟨D, hD⟩ := hg
  exact ⟨C*D, (hC.and hD).mono fun _ hy i => mul_le_mul (hy.1 i) (hy.2 i) (h ..) hpos.le⟩

lemma const_mul (hf : LocBound l f) {c : ℝ} (hc : 0 ≤ c) :
    LocBound l (fun i y => c * f i y) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨_, hC.mono fun _ hy i => mul_le_mul_of_nonneg_left (hy i) hc⟩

lemma pow (hf : LocBound l f) (h : ∀ i y, 0 ≤ f i y) (n : ℕ) :
    LocBound l (fun i y => f i y ^ n) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨_, hC.mono fun _ hy i => pow_le_pow_left₀ (h ..) (hy i) _⟩

lemma const (c : ℝ) : LocBound l (fun (_ : ι) _ => c) :=
  ⟨_, Eventually.of_forall fun _ _ => le_rfl⟩

lemma of_tendsto {f : X → ℝ} {b : ℝ} (h : Tendsto f l (𝓝 b)) :
    LocBound l (fun (_ : ι) => f) := by
  obtain ⟨c, hc⟩ := exists_gt b
  exact ⟨c, (h.eventually (ge_mem_nhds hc)).mono fun _ hy _ => hy⟩

lemma uniform [Finite κ] {f : κ → ι → X → ℝ} (h : ∀ j, LocBound l (f j)) :
    ∃ C, 0 < C ∧ ∀ᶠ y in l, ∀ i j, f j i y ≤ C := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (finite_range c).bddAbove
  exact ⟨C ⊔ 1, lt_of_lt_of_le zero_lt_one (le_max_right ..),
    (eventually_all.mpr hc).mono fun _ hy i j =>
      (hy j i).trans ((hC (mem_range_self j)).trans (le_max_left ..))⟩

lemma compact [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    (h : ∀ x ∈ s, LocBound (𝓝[s] x) f) :
    ∃ C, ∀ x ∈ s, ∀ i, f i x ≤ C := by
  apply hs.induction_on (p := fun t => ∃ C, ∀ x ∈ t, ∀ i, f i x ≤ C)
  · exact ⟨0, fun _ hx => hx.elim⟩
  · rintro _ _ ha ⟨C, hC⟩
    exact ⟨C, fun x hx => hC x (ha hx)⟩
  · rintro _ _ ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C ⊔ D, fun x hx i => hx.elim
      (fun hy => (hC x hy i).trans (le_max_left ..))
      (fun hy => (hD x hy i).trans (le_max_right ..))⟩
  · intro x hx
    obtain ⟨C, hC⟩ := h x hx
    exact ⟨_, hC, C, fun _ hy => hy⟩

end LocBound

/-! ### JetBound -/

variable {d e p : ℕ} {M : Mfd d} {N : Mfd e}
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k r : ℕ∞ω} {n m : ℕ}
  {f f' : ι → M → E} {g : ι → M → F}
  {s s' : Set M} {x a : M}

/-- The jet norm in a chart. -/
def chartJet (M : Mfd d) (n : ℕ) (a : M) (f : M → E) (x : M) : ℝ :=
  jnorm n (f ∘ (M.chart a).symm) (M.chart a x)

lemma chartJet_nonneg {f : M → E} : 0 ≤ chartJet M n a f x :=
  jnorm_nonneg ..

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.continuousAt_chartJet {f : M → E}
    (hf : CmAt M n f x) (ha : x ∈ (M.chart a).source) :
    ContinuousAt (chartJet M n a f) x :=
  (hf.chart_at ha).continuousAt_jnorm.comp ((M.chart a).continuousAt ha)

/-- A locally jet-bounded family, each member smooth near the set. -/
structure JetBound (M : Mfd d) (k : ℕ∞ω) (n : ℕ) (f : ι → M → E) (s : Set M) : Prop where
  le : n ≤ k
  near : ∀ i x, x ∈ s → ∀ᶠ y in 𝓝 x, CmAt M k (f i) y
  bdd : ∀ a x, x ∈ s → x ∈ (M.chart a).source →
    LocBound (𝓝[s] x) (fun i => chartJet M n a (f i))

abbrev Nice (M : Mfd d) (n : ℕ) (f : ι → M → E) (s : Set M) :=
  JetBound M ∞ n f s

abbrev NiceN (M : Mfd d) (n : ℕ) (f : ι → M → E) (s : Set M) :=
  JetBound M n n f s

namespace JetBound

lemma cmAt (hf : JetBound M k n f s) (i x) (hx : x ∈ s) : CmAt M k (f i) x :=
  (hf.near i x hx).self_of_nhds

lemma cmAt_n (hf : JetBound M k n f s) (i x) (hx : x ∈ s) : CmAt M n (f i) x :=
  (hf.cmAt i x hx).of_le hf.le

private lemma chart_ev (s : Set M) (ha : x ∈ (M.chart a).source) :
    ∀ᶠ y in 𝓝[s] x, y ∈ (M.chart a).source :=
  mem_nhdsWithin_of_mem_nhds ((M.chart a).open_source.mem_nhds ha)

lemma chart_near (hf : JetBound M k n f s) (ha : x ∈ (M.chart a).source) :
    ∀ᶠ y in 𝓝[s] x, ∀ i,
      ContDiffAt ℝ n (f i ∘ (M.chart a).symm) (M.chart a y) := by
  filter_upwards [self_mem_nhdsWithin, chart_ev s ha] with y hy hy' i
  exact (hf.cmAt_n i y hy).chart_at hy'

lemma mono (hf : JetBound M k n f s) (h : s' ⊆ s) :
    JetBound M k n f s' :=
  ⟨hf.le, fun i x hx => hf.near i x (h hx),
    fun a x hx ha => (hf.bdd a x (h hx) ha).mono (nhdsWithin_mono x h)⟩

lemma of_le (hf : JetBound M k n f s) (h : m ≤ n) :
    JetBound M k m f s :=
  ⟨(Nat.cast_le.mpr h).trans hf.le, hf.near, fun a x hx ha =>
    (hf.bdd a x hx ha).of_le (Eventually.of_forall fun _ _ => jnorm_mono h)⟩

lemma lower (hf : JetBound M k n f s) (hr : r ≤ k) (h : n ≤ r) :
    JetBound M r n f s :=
  ⟨h, fun i x hx => (hf.near i x hx).mono fun _ hy => hy.of_le hr, hf.bdd⟩

lemma niceN (hf : JetBound M k n f s) : NiceN M n f s :=
  hf.lower hf.le le_rfl

lemma reindex (hf : JetBound M k n f s) (r : κ → ι) :
    JetBound M k n (fun j => f (r j)) s :=
  ⟨hf.le, fun j => hf.near (r j), fun a x hx ha => (hf.bdd a x hx ha).reindex r⟩

lemma congr (hf : JetBound M k n f s) (he : ∀ i x, x ∈ s → f' i =ᶠ[𝓝 x] f i) :
    JetBound M k n f' s := by
  refine ⟨hf.le, ?_, ?_⟩
  · intro i x hx
    filter_upwards [hf.near i x hx, (he i x hx).eventually_nhds] with y hy he'
    exact hy.congr_of_eventuallyEq he'
  · intro a x hx ha
    apply (hf.bdd a x hx ha).of_le
    filter_upwards [self_mem_nhdsWithin, chart_ev s ha] with y hy hy' i
    exact (jnorm_congr ((he i y hy).comp_tendsto ((M.chart a).tendsto_symm hy'))).le

lemma of_local (hle : n ≤ k)
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, JetBound M k n f t) :
    JetBound M k n f s := by
  refine ⟨hle, ?_, ?_⟩
  · intro i x hx
    obtain ⟨t, ht, hh⟩ := h x hx
    exact hh.near i x (mem_of_mem_nhdsWithin hx ht)
  · intro a x hx ha
    obtain ⟨t, ht, hh⟩ := h x hx
    exact (hh.bdd a x (mem_of_mem_nhdsWithin hx ht) ha).mono (nhdsWithin_le_of_mem ht)

lemma bdd_norm (hf : JetBound M k n f s) (hx : x ∈ s) :
    LocBound (𝓝[s] x) (fun i y => ‖f i y‖) := by
  apply (hf.bdd x x hx (M.mem x)).of_le
  filter_upwards [chart_ev s (M.mem x)] with y hy i
  have h := norm_le_jnorm n (f i ∘ (M.chart x).symm) (M.chart x y)
  rw [Function.comp_apply, (M.chart x).left_inv hy] at h
  exact h

lemma compact_norm (hf : JetBound M k n f s) (hs : IsCompact s) :
    ∃ C, ∀ x ∈ s, ∀ i, ‖f i x‖ ≤ C :=
  LocBound.compact hs fun _ hx => hf.bdd_norm hx

lemma fixed (hle : n ≤ k) {g : M → E}
    (hg : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, CmAt M k g y) :
    JetBound M k n (fun (_ : ι) => g) s :=
  ⟨hle, fun _ => hg, fun _ x hx ha => LocBound.of_tendsto
    ((((hg x hx).self_of_nhds.of_le hle).continuousAt_chartJet ha).continuousWithinAt)⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.jetBound {g : M → E} (hg : Cm M k g) (hle : n ≤ k) :
    JetBound M k n (fun (_ : ι) => g) s :=
  fixed hle (fun _ _ => Eventually.of_forall hg)

lemma const (hle : n ≤ k) (c : E) :
    JetBound M k n (fun (_ : ι) _ => c) s :=
  cm_const.jetBound hle

lemma const_family (hle : n ≤ k) {c : ι → E} {C : ℝ} (hc : ∀ i, ‖c i‖ ≤ C) :
    JetBound M k n (fun i _ => c i) s :=
  ⟨hle, fun _ _ _ => Eventually.of_forall fun _ => cmAt_const,
    fun _ _ _ _ => ⟨C, Eventually.of_forall fun _ i =>
      (jnorm_const n (c i) _).le.trans (hc i)⟩⟩

/-! ### Algebra -/

lemma add (hf : JetBound M k n f s) (hf' : JetBound M k n f' s) :
    JetBound M k n (fun i x => f i x + f' i x) s := by
  refine ⟨hf.le, ?_, ?_⟩
  · intro i x hx
    filter_upwards [hf.near i x hx, hf'.near i x hx] with y hy hy'
    exact hy.add hy'
  · intro a x hx ha
    apply ((hf.bdd a x hx ha).add (hf'.bdd a x hx ha)).of_le
    filter_upwards [hf.chart_near ha, hf'.chart_near ha] with y hy hy' i
    exact jnorm_add (hy i) (hy' i)

lemma neg (hf : JetBound M k n f s) : JetBound M k n (fun i x => -f i x) s :=
  ⟨hf.le, fun i x hx => (hf.near i x hx).mono fun _ hy => hy.neg,
    fun a x hx ha => (hf.bdd a x hx ha).of_le
      (Eventually.of_forall fun _ _ => jnorm_neg.le)⟩

lemma sub (hf : JetBound M k n f s) (hf' : JetBound M k n f' s) :
    JetBound M k n (fun i x => f i x - f' i x) s := by
  simp only [sub_eq_add_neg]
  exact hf.add hf'.neg

lemma sum {f : κ → ι → M → E} {I : Finset κ} (hle : n ≤ k)
    (hf : ∀ j ∈ I, JetBound M k n (f j) s) :
    JetBound M k n (fun i x => ∑ j ∈ I, f j i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const hle _
  | @insert j I h ih =>
    simp only [Finset.sum_insert h]
    exact (hf j (Finset.mem_insert_self ..)).add
      (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))

lemma clm (hf : JetBound M k n f s) (A : E →L[ℝ] F) :
    JetBound M k n (fun i x => A (f i x)) s :=
  ⟨hf.le, fun i x hx => (hf.near i x hx).mono fun _ hy =>
    hy.postcomp A.contDiff.contDiffAt,
    fun a x hx ha => ((hf.bdd a x hx ha).const_mul (norm_nonneg A)).of_le
      ((hf.chart_near ha).mono fun _ hy i => jnorm_clm_comp A (hy i))⟩

lemma prodMk (hf : JetBound M k n f s) (hg : JetBound M k n g s) :
    JetBound M k n (fun i x => (f i x, g i x)) s := by
  refine ⟨hf.le, ?_, ?_⟩
  · intro i x hx
    filter_upwards [hf.near i x hx, hg.near i x hx] with y hy hy'
    exact hy.prodMk hy'
  · intro a x hx ha
    apply ((hf.bdd a x hx ha).max (hg.bdd a x hx ha)).of_le
    filter_upwards [hf.chart_near ha, hg.chart_near ha] with y hy hy' i
    exact (jnorm_prodMk (hy i) (hy' i)).le

lemma fst {f : ι → M → E × F} (hf : JetBound M k n f s) :
    JetBound M k n (fun i x => (f i x).1) s :=
  hf.clm (.fst ℝ E F)

lemma snd {f : ι → M → E × F} (hf : JetBound M k n f s) :
    JetBound M k n (fun i x => (f i x).2) s :=
  hf.clm (.snd ℝ E F)

lemma bilin (hf : JetBound M k n f s) (hg : JetBound M k n g s)
    (B : E →L[ℝ] F →L[ℝ] G) :
    JetBound M k n (fun i x => B (f i x) (g i x)) s := by
  refine ⟨hf.le, ?_, ?_⟩
  · intro i x hx
    filter_upwards [hf.near i x hx, hg.near i x hx] with y hy hy'
    exact hy.bilin hy' B
  · intro a x hx ha
    have h := (hf.bdd a x hx ha).const_mul (show (0 : ℝ) ≤ 2 ^ n by positivity)
    apply ((h.mul (hg.bdd a x hx ha) (fun _ _ => chartJet_nonneg)).const_mul
      (norm_nonneg B)).of_le
    filter_upwards [hf.chart_near ha, hg.chart_near ha] with y hy hy' i
    exact jnorm_bilinear B (hy i) (hy' i)

lemma clm_apply {A : ι → M → E →L[ℝ] F} (hA : JetBound M k n A s)
    (hf : JetBound M k n f s) :
    JetBound M k n (fun i x => A i x (f i x)) s :=
  hA.bilin hf (.id ℝ _)

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {a b : ι → M → R}

lemma mul (ha : JetBound M k n a s) (hb : JetBound M k n b s) :
    JetBound M k n (fun i x => a i x * b i x) s :=
  ha.bilin hb (.mul ℝ R)

lemma pow (ha : JetBound M k n a s) (l : ℕ) :
    JetBound M k n (fun i x => a i x ^ l) s := by
  induction l with
  | zero =>
    simp only [pow_zero]
    exact const ha.le _
  | succ l ih =>
    simp only [pow_succ]
    exact ih.mul ha

lemma smul [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]
    (ha : JetBound M k n a s) (hf : JetBound M k n f s) :
    JetBound M k n (fun i x => a i x • f i x) s :=
  ha.bilin hf (.lsmul ℝ R)

end

section
variable [Fintype κ] {E : κ → Type*}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)] {f : ι → M → ∀ j, E j}

lemma apply (hf : JetBound M k n f s) (j : κ) :
    JetBound M k n (fun i x => f i x j) s :=
  hf.clm (.proj j)

lemma pi (hle : n ≤ k) (hf : ∀ j, JetBound M k n (fun i x => f i x j) s) :
    JetBound M k n f s := by
  classical
  have he : f = fun i x => ∑ j, ContinuousLinearMap.single ℝ E j (f i x j) := by
    funext i x j
    rw [Finset.sum_apply]
    simp only [ContinuousLinearMap.single_apply, Finset.sum_pi_single, Finset.mem_univ, ite_true]
  rw [he]
  exact sum hle fun j _ => (hf j).clm _

end

section
variable [Fintype κ] [Fintype σ]
  {A : ι → M → Matrix κ σ E}

lemma matrix_elem (hA : JetBound M k n A s) (j : κ) (l : σ) :
    JetBound M k n (fun i x => A i x j l) s :=
  ((show JetBound M k n (fun i x j l => A i x j l) s from hA).apply j).apply l

lemma matrix (hle : n ≤ k) (hA : ∀ j l, JetBound M k n (fun i x => A i x j l) s) :
    JetBound M k n A s :=
  pi (f := fun i x j l => A i x j l) hle fun j => pi hle (hA j)

end

end JetBound

/-! ### Composition -/

private lemma LocBound.chain {X : Type*} {l : Filter X} {u v w : ι → X → ℝ}
    (hu : LocBound l u) (hv : LocBound l v) (n : ℕ)
    (h : ∀ᶠ y in l, ∀ i, w i y ≤ n.factorial * u i y * Max.max 1 (v i y) ^ n) :
    LocBound l w :=
  ((hu.const_mul (Nat.cast_nonneg _)).mul
    (((LocBound.const 1).max hv).pow (fun _ _ => zero_le_one.trans (le_max_left ..)) n)
    (fun _ _ => pow_nonneg (zero_le_one.trans (le_max_left ..)) _)).of_le h

namespace JetBound

lemma postcomp' (hf : JetBound M k n f s) {A : ι → E → F}
    (ha : ∀ i x, x ∈ s → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k (A i) (f i y))
    (hb : ∀ x ∈ s, LocBound (𝓝[s] x) (fun i y => jnorm n (A i) (f i y))) :
    JetBound M k n (fun i x => A i (f i x)) s := by
  refine ⟨hf.le, ?_, ?_⟩
  · intro i x hx
    filter_upwards [hf.near i x hx, ha i x hx] with y hy hd
    exact hy.postcomp hd
  · intro a x hx hc
    apply (hb x hx).chain (hf.bdd a x hx hc) n
    filter_upwards [self_mem_nhdsWithin, chart_ev s hc, hf.chart_near hc] with y hy hy' hd i
    have he : (f i ∘ (M.chart a).symm) (M.chart a y) = f i y :=
      congrArg _ ((M.chart a).left_inv hy')
    have hh := (ha i y hy).self_of_nhds.of_le hf.le
    rw [← he] at hh ⊢
    exact jnorm_comp (f := f i ∘ (M.chart a).symm) (g := A i) hh (hd i)

/-- Postcompose with a fixed smooth map on an open set; assume the input
ranges are locally uniformly contained in compacts. -/
lemma postcomp_on (hf : JetBound M k n f s) {A : E → F} {t : Set E}
    (ht : IsOpen t) (ha : ∀ x ∈ t, ContDiffAt ℝ k A x)
    (hb : ∀ x ∈ s, ∃ K, IsCompact K ∧ K ⊆ t ∧ ∀ᶠ y in 𝓝[s] x, ∀ i, f i y ∈ K) :
    JetBound M k n (fun i x => A (f i x)) s := by
  apply hf.postcomp'
  · intro i x hx
    obtain ⟨K, _, hk, hv⟩ := hb x hx
    have hm := hk (hv.self_of_nhdsWithin hx i)
    filter_upwards [(hf.cmAt i x hx).continuousAt (ht.mem_nhds hm)] with y hy
    exact ha _ hy
  · intro x hx
    obtain ⟨K, hc, hk, hv⟩ := hb x hx
    have hg : ContinuousOn (jnorm n A) K :=
      fun v h => ((ha v (hk h)).of_le hf.le).continuousAt_jnorm.continuousWithinAt
    obtain ⟨C, hC⟩ := (hc.image_of_continuousOn hg).bddAbove
    exact ⟨C, hv.mono fun _ hy i => hC ⟨_, hy i, rfl⟩⟩

lemma postcomp [FiniteDimensional ℝ E] (hf : JetBound M k n f s)
    {A : E → F} (ha : ContDiff ℝ k A) :
    JetBound M k n (fun i x => A (f i x)) s := by
  apply hf.postcomp_on isOpen_univ (fun _ _ => ha.contDiffAt)
  intro x hx
  obtain ⟨C, hC⟩ := hf.bdd_norm hx
  refine ⟨_, isCompact_closedBall (0 : E) C, subset_univ _, hC.mono fun _ hy i => ?_⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hy i

section
variable {t : Set N} {f : ι → N → E} {P : M → N}

private lemma chartJet_comp {f : N → E} {b : N} (hp : CdAt M N n P x)
    (hf : CmAt N n f (P x)) (ha : x ∈ (M.chart a).source)
    (hb : P x ∈ (N.chart b).source) :
    chartJet M n a (f ∘ P) x ≤ n.factorial * chartJet N n b f (P x) *
      max 1 (chartJet M n a (N.chart b ∘ P) x) ^ n := by
  let U := N.chart b ∘ P ∘ (M.chart a).symm
  have he : U (M.chart a x) = N.chart b (P x) := by
    simp only [U, Function.comp_apply, (M.chart a).left_inv ha]
  have heq : (f ∘ P) ∘ (M.chart a).symm =ᶠ[𝓝 (M.chart a x)]
      (f ∘ (N.chart b).symm) ∘ U := by
    have ht := hp.continuousAt.tendsto.comp ((M.chart a).tendsto_symm ha)
    filter_upwards [ht ((N.chart b).open_source.mem_nhds hb)] with y hy
    exact congrArg f ((N.chart b).left_inv hy).symm
  have hf' := hf.chart_at hb
  unfold chartJet
  rw [jnorm_congr heq, ← he]
  rw [← he] at hf'
  exact jnorm_comp hf' (hp.contDiffAt ha hb)

/-- Composition with a fixed smooth map. -/
lemma comp (hf : JetBound N k n f t)
    (hp : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, CdAt M N k P y) (hm : MapsTo P s t) :
    JetBound M k n (fun i x => f i (P x)) s := by
  have hpa (x) (hx : x ∈ s) := (hp x hx).self_of_nhds
  refine ⟨hf.le, ?_, ?_⟩
  · intro i x hx
    filter_upwards [hp x hx,
      (hpa x hx).continuousAt.eventually (hf.near i _ (hm hx))] with y hy hd
    exact hd.comp y hy
  · intro a x hx ha
    let b := P x
    have hb : P x ∈ (N.chart b).source := N.mem b
    have hpc : ContinuousAt (chartJet M n a (N.chart b ∘ P)) x :=
      (((hpa x hx).of_le hf.le).contDiffAt ha hb).continuousAt_jnorm.comp
        ((M.chart a).continuousAt ha)
    have ht : Tendsto P (𝓝[s] x) (𝓝[t] (P x)) :=
      (hpa x hx).continuousAt.continuousWithinAt.tendsto_nhdsWithin hm
    apply ((hf.bdd b _ (hm hx) hb).comp ht).chain
      (LocBound.of_tendsto hpc.continuousWithinAt) n
    filter_upwards [self_mem_nhdsWithin, chart_ev s ha, ht.eventually (chart_ev t hb)]
      with y hy ha' hb' i
    exact chartJet_comp ((hpa y hy).of_le hf.le) (hf.cmAt_n i _ (hm hy)) ha' hb'

lemma comp_cd (hf : JetBound N k n f t) (hp : Cd M N k P) (hm : MapsTo P s t) :
    JetBound M k n (fun i x => f i (P x)) s :=
  hf.comp (fun _ _ => Eventually.of_forall hp) hm

end

/-! ### In coordinates -/

section
variable {f : ι → V d → E} {s : Set (V d)} {x : V d}

lemma flat_iff : JetBound (flat d) k n f s ↔
    n ≤ k ∧
    (∀ i x, x ∈ s → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k (f i) y) ∧
    ∀ x ∈ s, LocBound (𝓝[s] x) (fun i => jnorm n (f i)) :=
  ⟨fun h => ⟨h.le, fun i x hx => (h.near i x hx).mono fun _ => cmAt_flat_iff.mp,
    fun x hx => h.bdd x x hx ((flat d).mem x)⟩,
    fun h => ⟨h.1, fun i x hx => (h.2.1 i x hx).mono fun _ => cmAt_flat_iff.mpr,
      fun _ x hx _ => h.2.2 x hx⟩⟩

lemma contDiffAt (hf : JetBound (flat d) k n f s) (i) (hx : x ∈ s) :
    ContDiffAt ℝ k (f i) x :=
  cmAt_flat_iff.mp (hf.cmAt i x hx)

lemma bdd_jnorm (hf : JetBound (flat d) k n f s) (hx : x ∈ s) :
    LocBound (𝓝[s] x) (fun i => jnorm n (f i)) :=
  (flat_iff.mp hf).2.2 x hx

lemma compact_jnorm (hf : JetBound (flat d) k n f s) (hs : IsCompact s) :
    ∃ C, ∀ x ∈ s, ∀ i, jnorm n (f i) x ≤ C :=
  LocBound.compact hs fun _ hx => hf.bdd_jnorm hx

end

section
variable {e : OpenPartialHomeomorph M (V d)}

lemma chart (hf : JetBound M k n f s) (he : IsChart M k e) :
    JetBound (flat d) k n (fun i => f i ∘ e.symm) (e '' (e.source ∩ s)) := by
  apply hf.comp
  · rintro _ ⟨x, hx, rfl⟩
    filter_upwards [e.open_target.mem_nhds (e.map_source hx.1)] with y hy
    exact he.symm_cdAt hy
  · rintro _ ⟨x, hx, rfl⟩
    rw [e.left_inv hx.1]
    exact hx.2

lemma of_chart (he : IsChart M k e) (hs : s ⊆ e.source)
    (hf : JetBound (flat d) k n (fun i => f i ∘ e.symm) (e '' s)) :
    JetBound M k n f s := by
  apply (hf.comp (P := e) (s := s) ?_ (mapsTo_image ..)).congr
  · intro i x hx
    filter_upwards [e.open_source.mem_nhds (hs hx)] with y hy
    exact (congrArg _ (e.left_inv hy)).symm
  · intro x hx
    filter_upwards [e.open_source.mem_nhds (hs hx)] with y hy
    exact he.cdAt hy

lemma of_local_chart (hle : n ≤ k)
    (h : ∀ x ∈ s, ∃ e : OpenPartialHomeomorph M (V d),
      IsChart M k e ∧ x ∈ e.source ∧
      JetBound (flat d) k n (fun i => f i ∘ e.symm) (e '' (e.source ∩ s))) :
    JetBound M k n f s := by
  apply of_local hle
  intro x hx
  obtain ⟨e, he, ha, hf⟩ := h x hx
  exact ⟨e.source ∩ s, inter_mem
    (mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds ha)) self_mem_nhdsWithin,
    of_chart he inter_subset_left hf⟩

end

/-! ### Frames -/

variable {fr : M → Mat d p} {co : M → Mat p d}

lemma bdd_frNorm (hf : JetBound M k n f s) (H : IsDFrame M fr co) (hx : x ∈ s) :
    LocBound (𝓝[s] x) (fun i => frNorm M fr n (f i)) := by
  have he : IsChart M n (M.chart x) := H.reg.isChart x
  have hc := H.continuousAt_frChartCost he (M.mem x)
  apply ((LocBound.of_tendsto hc.continuousWithinAt).mul (hf.bdd x x hx (M.mem x))
    (fun _ _ => chartJet_nonneg)).of_le
  filter_upwards [self_mem_nhdsWithin, chart_ev s (M.mem x)] with y hy ha i
  exact H.frNorm_le_jnorm (hf.cmAt_n i y hy) he ha

lemma compact_frNorm (hf : JetBound M k n f s) (H : IsDFrame M fr co)
    (hs : IsCompact s) :
    ∃ C, ∀ x ∈ s, ∀ i, frNorm M fr n (f i) x ≤ C :=
  LocBound.compact hs fun _ hx => hf.bdd_frNorm H hx

lemma of_frNorm (hle : n ≤ k) (H : IsDFrame M fr co)
    (hf : ∀ i x, x ∈ s → ∀ᶠ y in 𝓝 x, CmAt M k (f i) y)
    (hb : ∀ x ∈ s, LocBound (𝓝[s] x) (fun i => frNorm M fr n (f i))) :
    JetBound M k n f s := by
  refine ⟨hle, hf, fun a x hx ha => ?_⟩
  have he : IsChart M n (M.chart a) := H.reg.isChart a
  have hc := H.continuousAt_frChartCost he ha
  apply ((LocBound.of_tendsto hc.continuousWithinAt).mul (hb x hx)
    (fun _ _ => frNorm_nonneg)).of_le
  filter_upwards [self_mem_nhdsWithin, chart_ev s ha] with y hy ha' i
  exact H.jnorm_le_frNorm ((hf i y hy).self_of_nhds.of_le hle) he ha'

lemma frDs' (hf : JetBound M k n f s) (H : IsDFrame M fr co)
    (is : List (Fin p)) (hm : m + is.length ≤ n)
    (hr : r + is.length ≤ k) (hle : m ≤ r) :
    JetBound M r m (fun i => frDs M fr is (f i)) s :=
  of_frNorm hle H
    (fun i x hx => (hf.near i x hx).mono fun _ hy => hy.frDs H is hr)
    (fun _ hx => (hf.bdd_frNorm H hx).of_le
      (Eventually.of_forall fun _ _ => frNorm_frDs hm))

lemma frDs (hf : Nice M n f s) (H : IsDFrame M fr co)
    (is : List (Fin p)) (hm : m + is.length ≤ n) :
    Nice M m (fun i => frDs M fr is (f i)) s :=
  hf.frDs' H is hm (by
    rw [← WithTop.coe_natCast, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr le_top) nat_le_infty

lemma frD (hf : Nice M (n+1) f s) (H : IsDFrame M fr co)
    (j : Fin p) : Nice M n (fun i => frD M fr j (f i)) s :=
  hf.frDs H [j] le_rfl

section
variable {f : ι → V d → E} {s : Set (V d)}

lemma pds (hf : Nice (flat d) n f s)
    (is : List (Fin d)) (hm : m + is.length ≤ n) :
    Nice (flat d) m (fun i => pds is (f i)) s := by
  simp only [← frDs_flat]
  exact hf.frDs (isDFrame_flat d) is hm

lemma pd (hf : Nice (flat d) (n+1) f s) (j : Fin d) :
    Nice (flat d) n (fun i => pd j (f i)) s :=
  hf.pds [j] le_rfl

lemma fderiv (hf : Nice (flat d) (n+1) f s) :
    Nice (flat d) n (fun i => fderiv ℝ (f i)) s :=
  flat_iff.mpr ⟨nat_le_infty,
    fun i x hx => ((flat_iff.mp hf).2.1 i x hx).mono fun _ hy =>
      hy.fderiv_right (by simp),
    fun _ hx => (hf.bdd_jnorm hx).of_le (Eventually.of_forall fun _ _ => jnorm_fderiv_le)⟩

end

section
variable {f : ι → S3 → E} {s : Set S3}

lemma Qderivs (hf : Nice S3 n f s)
    (is : List (Fin 3)) (hm : m + is.length ≤ n) :
    Nice S3 m (fun i => Qderivs is (f i)) s :=
  hf.frDs S3.isDFrame is hm

lemma Qderiv (hf : Nice S3 (n+1) f s) (j : Fin 3) :
    Nice S3 n (fun i => Qderiv j (f i)) s :=
  hf.frD S3.isDFrame j

end

section
variable {f : ι → S2 → E} {s : Set S2}

lemma Rderivs (hf : Nice S2 n f s)
    (is : List (Fin 3)) (hm : m + is.length ≤ n) :
    Nice S2 m (fun i => Rderivs is (f i)) s :=
  hf.frDs S2.isDFrame is hm

lemma Rderiv (hf : Nice S2 (n+1) f s) (j : Fin 3) :
    Nice S2 n (fun i => Rderiv j (f i)) s :=
  hf.frD S2.isDFrame j

end

section
variable {f : ι → ESU → E} {s : Set ESU}

lemma Ederivs (hf : Nice ESU n f s)
    (is : List (Fin 4)) (hm : m + is.length ≤ n) :
    Nice ESU m (fun i => Ederivs is (f i)) s :=
  hf.frDs ESU.isDFrame is hm

lemma Ederiv (hf : Nice ESU (n+1) f s) (j : Fin 4) :
    Nice ESU n (fun i => Ederiv j (f i)) s :=
  hf.frD ESU.isDFrame j

end

section
variable {f : ι → BCyl → E} {s : Set BCyl}

lemma Bderivs (hf : Nice BCyl n f s)
    (is : List (Fin 4)) (hm : m + is.length ≤ n) :
    Nice BCyl m (fun i => Bderivs is (f i)) s :=
  hf.frDs BCyl.isDFrame is hm

lemma Bderiv (hf : Nice BCyl (n+1) f s) (j : Fin 4) :
    Nice BCyl n (fun i => Bderiv j (f i)) s :=
  hf.frD BCyl.isDFrame j

end

end JetBound
end ADS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
