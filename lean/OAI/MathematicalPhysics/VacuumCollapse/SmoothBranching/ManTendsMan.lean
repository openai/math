module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Local convergence in charts

`TendsMCAt` is `TendsCAt` in coordinates, including the necessary topological convergence.
As for `CdAt`, using all pairs of preferred charts lets us compose without global atlas
regularity assumptions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Set Filter
open scoped Topology ContDiff

open Extensions

variable {m n p : ℕ} {ι : Type*}

/-- Local convergence in all pairs of preferred charts. Each pair of charts containing
`x` and `f₀ x` is tested separately. In particular, a fixed map converges iff it is `CdAt`.

With `Reg`, can use any single pair of charts. Without it, we needn't have common
neighborhoods on which *all* charts simultaneously are good. -/
structure TendsMCAt (M : Mfd m) (N : Mfd n) (k : ℕ∞ω) (l : Filter ι)
    (f : ι → M → N) (f₀ : M → N) (x : M) : Prop where
  continuousAt : ContinuousAt f₀ x
  tendsto : Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f₀ x))
  tendsCAt {a : M} {b : N} : x ∈ (M.chart a).source → f₀ x ∈ (N.chart b).source →
    TendsCAt k l (fun i => N.chart b ∘ f i ∘ (M.chart a).symm)
      (N.chart b ∘ f₀ ∘ (M.chart a).symm) (M.chart a x)

/-- `TendsMCAt` at each point (full germs). -/
def TendsMCOn (M : Mfd m) (N : Mfd n) (k : ℕ∞ω) (l : Filter ι)
    (f : ι → M → N) (f₀ : M → N) (s : Set M) : Prop :=
  ∀ x ∈ s, TendsMCAt M N k l f f₀ x

variable {M : Mfd m} {N : Mfd n} {P : Mfd p} {k r : ℕ∞ω} {l : Filter ι}
  {f : ι → M → N} {f₀ : M → N} {x : M}

lemma CdAt.tendsMCAt (h : CdAt M N k f₀ x) :
    TendsMCAt M N k l (fun _ => f₀) f₀ x :=
  ⟨h.continuousAt, h.continuousAt.tendsto.comp tendsto_snd,
    fun ha hb => (h.contDiffAt ha hb).tendsCAt⟩

lemma tendsMCAt_const {b : ι → N} {b₀ : N} (h : Tendsto b l (𝓝 b₀)) :
    TendsMCAt M N k l (fun i _ => b i) (fun _ => b₀) x :=
  ⟨continuousAt_const, h.comp tendsto_fst, fun {_ c} _ hc =>
    tendsCAt_const (((N.chart c).continuousAt hc).tendsto.comp h)⟩

lemma tendsMCAt_fixed {b : N} :
    TendsMCAt M N k l (fun _ _ => b) (fun _ => b) x :=
  cdAt_const.tendsMCAt

lemma tendsMCAt_id (h : Reg M k) :
    TendsMCAt M M k l (fun _ y => y) (fun y => y) x :=
  (h x).tendsMCAt

namespace TendsMCAt

lemma cdAt (h : TendsMCAt M N k l f f₀ x) :
    CdAt M N k f₀ x :=
  ⟨h.continuousAt.continuousWithinAt,
    fun _ _ ha hb => (h.tendsCAt ha hb).contDiffAt.contDiffWithinAt⟩

lemma tendsto_apply (h : TendsMCAt M N k l f f₀ x) {y : ι → M}
    (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => f i (y i)) l (𝓝 (f₀ x)) :=
  h.tendsto.comp (tendsto_id.prodMk hy)

lemma of_le (h : TendsMCAt M N k l f f₀ x) (hr : r ≤ k) :
    TendsMCAt M N r l f f₀ x :=
  ⟨h.continuousAt, h.tendsto, fun ha hb => (h.tendsCAt ha hb).of_le hr⟩

lemma reindex {ι' : Type*} {l' : Filter ι'} {u : ι' → ι}
    (h : TendsMCAt M N k l f f₀ x) (hu : Tendsto u l' l) :
    TendsMCAt M N k l' (fun i => f (u i)) f₀ x :=
  ⟨h.continuousAt, h.tendsto.comp (hu.prodMap tendsto_id),
    fun ha hb => (h.tendsCAt ha hb).reindex hu⟩

lemma infty (h : ∀ j : ℕ, TendsMCAt M N j l f f₀ x) :
    TendsMCAt M N ∞ l f f₀ x :=
  ⟨(h 0).continuousAt, (h 0).tendsto,
    fun ha hb => .infty fun j => (h j).tendsCAt ha hb⟩

lemma congr {g : ι → M → N} {g₀ : M → N}
    (h : TendsMCAt M N k l f f₀ x)
    (he : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 = g z.1 z.2)
    (he₀ : f₀ =ᶠ[𝓝 x] g₀) :
    TendsMCAt M N k l g g₀ x := by
  refine ⟨h.continuousAt.congr he₀, ?_, ?_⟩
  · rw [← he₀.eq_of_nhds]
    exact h.tendsto.congr' he
  · intro a b ha hb
    rw [← he₀.eq_of_nhds] at hb
    have ht := (M.chart a).tendsto_symm ha
    refine (h.tendsCAt ha hb).congr ?_ ?_
    · filter_upwards [(tendsto_id.prodMap ht).eventually he] with z hz
      exact congrArg (N.chart b) hz
    · filter_upwards [ht.eventually he₀] with y hy
      exact congrArg (N.chart b) hy

@[elab_without_expected_type]
lemma andThen {g : ι → N → P} {g₀ : N → P}
    (hf : TendsMCAt M N k l f f₀ x) (hg : TendsMCAt N P k l g g₀ (f₀ x)) :
    TendsMCAt M P k l (fun i y => g i (f i y)) (fun y => g₀ (f₀ y)) x := by
  refine ⟨hg.continuousAt.comp hf.continuousAt,
    hg.tendsto.comp (tendsto_fst.prodMk hf.tendsto), ?_⟩
  intro a c ha hc
  let e := M.chart a
  let d := N.chart (f₀ x)
  have hb : f₀ x ∈ d.source := N.mem _
  have h₁ := hf.tendsCAt ha hb
  have h₂ := hg.tendsCAt hb hc
  have hx : (d ∘ f₀ ∘ e.symm) (e x) = d (f₀ x) := by
    simp only [Function.comp_apply, e.left_inv ha]
  change TendsCAt _ _ _ _ (d (f₀ x)) at h₂
  rw [← hx] at h₂
  have ht := e.tendsto_symm ha
  have hd := d.open_source.mem_nhds hb
  refine (h₁.andThen h₂).congr ?_ ?_
  · filter_upwards [(hf.tendsto.comp (tendsto_id.prodMap ht)).eventually hd] with z hz
    exact congrArg (P.chart c ∘ g z.1) (d.left_inv hz)
  · filter_upwards [(hf.continuousAt.tendsto.comp ht).eventually hd] with y hy
    exact congrArg (P.chart c ∘ g₀) (d.left_inv hy)

@[elab_without_expected_type]
lemma post {g : N → P}
    (hf : TendsMCAt M N k l f f₀ x) (hg : CdAt N P k g (f₀ x)) :
    TendsMCAt M P k l (fun i y => g (f i y)) (fun y => g (f₀ y)) x :=
  hf.andThen hg.tendsMCAt

end TendsMCAt

lemma tendsMCAt_flat_iff {f : ι → V m → V n} {f₀ : V m → V n} {x : V m} :
    TendsMCAt (flat m) (flat n) k l f f₀ x ↔ TendsCAt k l f f₀ x :=
  ⟨fun h => h.tendsCAt ((flat m).mem x) ((flat n).mem (f₀ x)),
    fun h => ⟨h.contDiffAt.continuousAt, h.tendsto, fun _ _ => h⟩⟩

lemma TendsMCAt.of_source {e : OpenPartialHomeomorph M P}
    (hx : x ∈ e.source) (he : CdAt M P k e x)
    (h : TendsMCAt P N k l (fun i => f i ∘ e.symm) (f₀ ∘ e.symm) (e x)) :
    TendsMCAt M N k l f f₀ x := by
  have hv := e.open_source.mem_nhds hx
  refine (he.tendsMCAt.andThen h).congr ?_ ?_
  · filter_upwards [tendsto_snd.eventually hv] with z hz
    exact congrArg _ (e.left_inv hz)
  · filter_upwards [hv] with y hy
    exact congrArg _ (e.left_inv hy)

lemma TendsMCAt.of_target {d : OpenPartialHomeomorph N P}
    (hd : CdAt P N k d.symm (d (f₀ x)))
    (hs : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 ∈ d.source)
    (hs₀ : ∀ᶠ y in 𝓝 x, f₀ y ∈ d.source)
    (h : TendsMCAt M P k l (fun i => d ∘ f i) (d ∘ f₀) x) :
    TendsMCAt M N k l f f₀ x :=
  (h.post hd).congr (hs.mono fun _ hz => d.left_inv hz)
    (hs₀.mono fun _ hy => d.left_inv hy)

variable {e : OpenPartialHomeomorph M (V m)} {d : OpenPartialHomeomorph N (V n)}

lemma tendsMCAt_iff_source (he : IsChart M k e) (hx : x ∈ e.source) :
    TendsMCAt M N k l f f₀ x ↔
      TendsMCAt (flat m) N k l (fun i => f i ∘ e.symm) (f₀ ∘ e.symm) (e x) := by
  refine ⟨fun h => ?_, TendsMCAt.of_source hx (he.cdAt hx)⟩
  have h' : TendsMCAt M N k l f f₀ (e.symm (e x)) := by rwa [e.left_inv hx]
  exact (he.symm_cdAt (e.map_source hx)).tendsMCAt.andThen h'

lemma tendsMCAt_iff_target (hd : IsChart N k d) (hy : f₀ x ∈ d.source) :
    TendsMCAt M N k l f f₀ x ↔
      (∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 ∈ d.source) ∧
      (∀ᶠ y in 𝓝 x, f₀ y ∈ d.source) ∧
      TendsMCAt M (flat n) k l (fun i => d ∘ f i) (d ∘ f₀) x := by
  have hs := d.open_source.mem_nhds hy
  exact ⟨fun h => ⟨h.tendsto hs, h.continuousAt hs, h.post (hd.cdAt hy)⟩,
    fun ⟨hs, hs₀, h⟩ => .of_target (hd.symm_cdAt (d.map_source hy)) hs hs₀ h⟩

lemma tendsMCAt_iff (he : IsChart M k e) (hd : IsChart N k d)
    (hx : x ∈ e.source) (hy : f₀ x ∈ d.source) :
    TendsMCAt M N k l f f₀ x ↔
      (∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 ∈ d.source) ∧
      (∀ᶠ y in 𝓝 x, f₀ y ∈ d.source) ∧
      TendsCAt k l (fun i => d ∘ f i ∘ e.symm) (d ∘ f₀ ∘ e.symm) (e x) := by
  rw [tendsMCAt_iff_target hd hy, tendsMCAt_iff_source he hx, tendsMCAt_flat_iff]
  rfl

lemma TendsMCAt.of_coords
    (hx : x ∈ e.source) (he : CdAt M (flat m) k e x)
    (hd : CdAt (flat n) N k d.symm (d (f₀ x)))
    (hs : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 ∈ d.source)
    (hs₀ : ∀ᶠ y in 𝓝 x, f₀ y ∈ d.source)
    (h : TendsCAt k l (fun i => d ∘ f i ∘ e.symm) (d ∘ f₀ ∘ e.symm) (e x)) :
    TendsMCAt M N k l f f₀ x :=
  .of_target hd hs hs₀ (.of_source hx he (tendsMCAt_flat_iff.mpr h))

lemma TendsMCAt.eventually_cdAt_chart (h : TendsMCAt M N k l f f₀ x)
    (he : IsChart M k e) (hd : IsChart N k d)
    (hx : x ∈ e.source) (hy : f₀ x ∈ d.source) (hk : k ≠ ∞) :
    ∀ᶠ z in l ×ˢ 𝓝 x, CdAt M N k (f z.1) z.2 := by
  obtain ⟨hs, -, hc⟩ := (tendsMCAt_iff he hd hx hy).mp h
  have ht := (tendsto_id (x := l)).prodMap (e.continuousAt hx)
  filter_upwards [ht.eventually (hc.eventually_contDiffAt le_rfl hk),
    tendsto_snd.eventually (e.open_source.mem_nhds hx), hs.eventually_snd] with z hcz hxz hsz
  exact cdWithinAt_of_target hd hsz.self_of_nhds
    (mem_nhdsWithin_of_mem_nhds hsz)
    ((cdAt_iff_source he hxz).mpr (cdAt_flat_iff.mpr hcz))

lemma TendsMCAt.eventually_cdAt (h : TendsMCAt M N k l f f₀ x)
    (hM : Reg M k) (hN : Reg N k) (hk : k ≠ ∞) :
    ∀ᶠ z in l ×ˢ 𝓝 x, CdAt M N k (f z.1) z.2 :=
  h.eventually_cdAt_chart (hM.isChart _) (hN.isChart _) (M.mem _) (N.mem _) hk

lemma TendsMCAt.eventually_continuousAt (h : TendsMCAt M N k l f f₀ x) :
    ∀ᶠ z in l ×ˢ 𝓝 x, ContinuousAt (f z.1) z.2 :=
  ((h.of_le (r := 0) (by simp)).eventually_cdAt
    (M.reg_one.of_le (by simp)) (N.reg_one.of_le (by simp)) (by simp)).mono
      fun _ h => h.continuousAt

/-! ### Products -/

lemma TendsMCAt.prodMk {g : ι → M → P} {g₀ : M → P}
    (hf : TendsMCAt M N k l f f₀ x) (hg : TendsMCAt M P k l g g₀ x) :
    TendsMCAt M (N ×ᵐ P) k l (fun i y => (f i y, g i y)) (fun y => (f₀ y, g₀ y)) x := by
  refine ⟨hf.continuousAt.prodMk_nhds hg.continuousAt, hf.tendsto.prodMk_nhds hg.tendsto,
    fun {a b} ha hb => ?_⟩
  exact ((hf.tendsCAt ha hb.1.1).prodMk (hg.tendsCAt ha hb.1.2)).post
    (vprod n p).contDiff.contDiffAt

section

variable {g : ι → M → N × P} {g₀ : M → N × P}

private lemma TendsMCAt.prod_coord (h : TendsMCAt M (N ×ᵐ P) k l g g₀ x)
    {a : M} {b : N} {c : P}
    (ha : x ∈ (M.chart a).source)
    (hb : (g₀ x).1 ∈ (N.chart b).source)
    (hc : (g₀ x).2 ∈ (P.chart c).source) :
    TendsCAt k l
      (fun i y => Prod.map (N.chart b) (P.chart c) (g i ((M.chart a).symm y)))
      (fun y => Prod.map (N.chart b) (P.chart c) (g₀ ((M.chart a).symm y)))
      (M.chart a x) := by
  have t := (h.tendsCAt (b := (b, c)) ha ⟨⟨hb, hc⟩, trivial⟩).post
    (vprod n p).symm.contDiff.contDiffAt
  exact t.congr (.of_forall fun _ => (vprod n p).symm_apply_apply _)
    (.of_forall fun _ => (vprod n p).symm_apply_apply _)

lemma TendsMCAt.fst (h : TendsMCAt M (N ×ᵐ P) k l g g₀ x) :
    TendsMCAt M N k l (fun i y => (g i y).1) (fun y => (g₀ y).1) x :=
  ⟨h.continuousAt.fst, continuous_fst.continuousAt.tendsto.comp h.tendsto,
    fun ha hb => (h.prod_coord ha hb (P.mem _)).fst⟩

lemma TendsMCAt.snd (h : TendsMCAt M (N ×ᵐ P) k l g g₀ x) :
    TendsMCAt M P k l (fun i y => (g i y).2) (fun y => (g₀ y).2) x :=
  ⟨h.continuousAt.snd, continuous_snd.continuousAt.tendsto.comp h.tendsto,
    fun ha hc => (h.prod_coord ha (N.mem _) hc).snd⟩

end

lemma TendsMCAt.fst' {y : P} (h : TendsMCAt M N k l f f₀ x) :
    TendsMCAt (M ×ᵐ P) N k l (fun i z => f i z.1) (fun z => f₀ z.1) (x, y) := by
  have ht := (continuous_fst.tendsto (x, y))
  refine ⟨h.continuousAt.tendsto.comp ht, h.tendsto.comp (tendsto_id.prodMap ht),
    fun {a b} ha hb => ?_⟩
  let z := (M ×ᵐ P).chart a (x, y)
  have hz : ((vprod m p).symm z).1 = M.chart a.1 x :=
    congrArg Prod.fst ((vprod m p).symm_apply_apply _)
  have h₁ := h.tendsCAt ha.1.1 hb
  rw [← hz] at h₁
  exact ((vprod m p).symm.contDiff.contDiffAt.tendsCAt (x := z)).fst.andThen h₁

lemma TendsMCAt.snd' {y : P} (h : TendsMCAt M N k l f f₀ x) :
    TendsMCAt (P ×ᵐ M) N k l (fun i z => f i z.2) (fun z => f₀ z.2) (y, x) := by
  have ht := (continuous_snd.tendsto (y, x))
  refine ⟨h.continuousAt.tendsto.comp ht, h.tendsto.comp (tendsto_id.prodMap ht),
    fun {a b} ha hb => ?_⟩
  let z := (P ×ᵐ M).chart a (y, x)
  have hz : ((vprod p m).symm z).2 = M.chart a.2 x :=
    congrArg Prod.snd ((vprod p m).symm_apply_apply _)
  have h₁ := h.tendsCAt ha.1.2 hb
  rw [← hz] at h₁
  exact ((vprod p m).symm.contDiff.contDiffAt.tendsCAt (x := z)).snd.andThen h₁

/-! ### Order zero -/

lemma TendsMCAt.zero
    (ht : Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f₀ x)))
    (hc : ∀ᶠ z in l ×ˢ 𝓝 x, ContinuousAt (f z.1) z.2)
    (hc₀ : ∀ᶠ y in 𝓝 x, ContinuousAt f₀ y) :
    TendsMCAt M N 0 l f f₀ x := by
  have hf₀ := hc₀.self_of_nhds
  refine ⟨hf₀, ht, fun {a b} ha hb => ?_⟩
  let e := M.chart a
  let d := N.chart b
  have he := e.tendsto_symm ha
  have he' := (tendsto_id (x := l)).prodMap he
  have heT := e.open_target.mem_nhds (e.map_source ha)
  have hd := d.open_source.mem_nhds hb
  refine .zero ?_ ?_ ?_
  · have hx : (d ∘ f₀ ∘ e.symm) (e x) = d (f₀ x) := by
      simp only [Function.comp_apply, e.left_inv ha]
    rw [hx]
    exact (d.continuousAt hb).tendsto.comp (ht.comp he')
  · filter_upwards [he'.eventually hc, (ht.comp he').eventually hd,
      tendsto_snd.eventually heT] with z hc hd he
    change ContinuousAt (f z.1) (e.symm z.2) at hc
    change (f z.1 ∘ e.symm) z.2 ∈ d.source at hd
    exact (d.continuousAt hd).comp (hc.comp (e.symm.continuousAt he))
  · filter_upwards [he.eventually hc₀, (hf₀.tendsto.comp he).eventually hd, heT] with w hc hd he
    exact (d.continuousAt hd).comp (hc.comp (e.symm.continuousAt he))

namespace TendsMCOn

variable {s t : Set M}

lemma mono (h : TendsMCOn M N k l f f₀ s) (ht : t ⊆ s) :
    TendsMCOn M N k l f f₀ t :=
  fun x hx => h x (ht hx)

lemma of_le (h : TendsMCOn M N k l f f₀ s) (hr : r ≤ k) :
    TendsMCOn M N r l f f₀ s :=
  fun x hx => (h x hx).of_le hr

lemma reindex {ι' : Type*} {l' : Filter ι'} {u : ι' → ι}
    (h : TendsMCOn M N k l f f₀ s) (hu : Tendsto u l' l) :
    TendsMCOn M N k l' (fun i => f (u i)) f₀ s :=
  fun x hx => (h x hx).reindex hu

lemma cdOn (h : TendsMCOn M N k l f f₀ s) :
    CdOn M N k f₀ s :=
  fun x hx => (h x hx).cdAt.cdWithinAt

lemma eventually_cdAt (h : TendsMCOn M N k l f f₀ s)
    (hM : Reg M k) (hN : Reg N k) (hk : k ≠ ∞) (hs : IsCompact s) :
    ∀ᶠ z in l ×ˢ 𝓝ˢ s, CdAt M N k (f z.1) z.2 :=
  hs.mem_prod_nhdsSet_of_forall fun x hx => (h x hx).eventually_cdAt hM hN hk

end TendsMCOn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
