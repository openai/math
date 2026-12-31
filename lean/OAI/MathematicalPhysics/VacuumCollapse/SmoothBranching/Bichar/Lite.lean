module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Weak comparison of rays: zeroth order and basic correction API

Base convergence and `Lite` convergence.
Includes local criteria, trapping over compact sets, and sufficient
conditions on a corrected generator. Also stronger comparison in
the special case of regular (C²) metric convergence.

For time shifts and some other basic lemmas, see also `Shift`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {ι : Type*} {l : Filter ι} {g : Met} {gi : ι → Met} {U : Set (V 4)}
  {s t : ℝ} {e : Phase}

/-! ## Base convergence -/

lemma baseLimit_of_sliced (ho : IsOpen U) (ht : TendsCOn 2 l gi g U)
    (hs : ∀ z ∈ U, Sliced (g z))
    (hi : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, Sliced (gi y.1 y.2)) :
    BaseLimit l gi g U where
  op := ho
  regular z hz := ⟨(ht z hz).contDiffAt, (ho.eventually_mem hz).mono hs⟩
  eventually_regular z hz := by
    obtain ⟨A, hA, B, hB, hb⟩ := mem_prod_iff.mp (hi z hz)
    filter_upwards [(ht z hz).eventually_contDiffAt le_rfl (by decide),
      tendsto_fst.eventually hA, tendsto_snd.eventually (eventually_eventually_nhds.mpr hB)]
      with y hc ha he
    exact ⟨hc, he.mono fun v hm => hb (show (y.1, v) ∈ A ×ˢ B from ⟨ha, hm⟩)⟩
  metric := ht.of_le (by decide)

lemma baseLimit_of_symm (ho : IsOpen U) (ht : TendsCOn 2 l gi g U)
    (hs : ∀ z ∈ U, Sliced (g z))
    (hi : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, (gi y.1 y.2).IsSymm) :
    BaseLimit l gi g U :=
  baseLimit_of_sliced ho ht hs fun z hz =>
    (ht z hz).tendsto.eventually_sliced (hs z hz) (hi z hz)

lemma BaseLimit.of_local (ho : IsOpen U)
    (hl : ∀ z ∈ U, ∃ W, z ∈ W ∧ BaseLimit l gi g W) :
    BaseLimit l gi g U where
  op := ho
  regular z hz := by obtain ⟨_, hw, h⟩ := hl z hz; exact h.regular z hw
  eventually_regular z hz := by obtain ⟨_, hw, h⟩ := hl z hz; exact h.eventually_regular z hw
  metric z hz := by obtain ⟨_, hw, h⟩ := hl z hz; exact h.metric z hw

lemma baseLimit_self (ho : IsOpen U) (hr : ∀ z ∈ U, Regular g z) :
    BaseLimit l (fun _ => g) g U where
  op := ho
  regular := hr
  eventually_regular z hz := tendsto_snd.eventually (hr z hz).eventually
  metric z hz := ((hr z hz).cd.of_le (by decide)).tendsCAt

/-! ## Local comparison -/

/-- Lite comparison of the ray flow at one segment, including existence.
We use this property at living limit segments. -/
structure LiteAt (l : Filter ι) (gi : ι → Met) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : Prop where
  lives : ∀ᶠ y in l ×ˢ 𝓝 (s, e, t), Lives (gi y.1) y.2.1 y.2.2.1 y.2.2.2
  ray_tendsto :
    Tendsto (fun y => ray (gi y.1) y.2.1 y.2.2.1 y.2.2.2)
      (l ×ˢ 𝓝 (s, e, t)) (𝓝 (ray g s e t))

lemma Lite.at_segment (h : Lite l gi g U) (ht : Through g U s e t) :
    LiteAt l gi g s e t :=
  ⟨h.lives _ ht, (h.flow _ ht).tendsto⟩

lemma lite_of_at (hb : BaseLimit l gi g U)
    (h : ∀ s e t, Through g U s e t → LiteAt l gi g s e t) :
    Lite l gi g U where
  toBaseLimit := hb
  lives _ ht := (h _ _ _ ht).lives
  flow a ht := by
    have hm : Through g U a.1 a.2.1 a.2.2 := ht
    have ha := h _ _ _ hm
    exact TendsCAt.zero ha.ray_tendsto (ha.lives.mono fun _ hu => hu.cd1.continuousAt)
      (hm.lives.eventually.mono fun _ hu => hu.cd1.continuousAt)

lemma LiteAt.trans {u : ℝ} (hl : Lives g s e t) (hl' : Lives g t (ray g s e t) u)
    (h : LiteAt l gi g s e t) (h' : LiteAt l gi g t (ray g s e t) u) :
    LiteAt l gi g s e u := by
  let L := l ×ˢ 𝓝 (s, e, u)
  have hz := tendsto_snd (f := l) (g := 𝓝 (s, e, u))
  have h₁ : Tendsto (fun y => (y.1, y.2.1, y.2.2.1, t)) L (l ×ˢ 𝓝 (s, e, t)) :=
    tendsto_fst.prodMk (hz.fst_nhds.prodMk_nhds
      (hz.snd_nhds.fst_nhds.prodMk_nhds tendsto_const_nhds))
  have h₂ : Tendsto (fun y => (y.1, t, ray (gi y.1) y.2.1 y.2.2.1 t, y.2.2.2))
      L (l ×ˢ 𝓝 (t, ray g s e t, u)) :=
    tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds
      ((h.ray_tendsto.comp h₁).prodMk_nhds hz.snd_nhds.snd_nhds))
  have he := (h₁.eventually h.lives).and (h₂.eventually h'.lives)
  refine ⟨he.mono fun _ h => h.1.trans h.2, ?_⟩
  rw [← hl.comp (hl.trans hl')]
  exact (h'.ray_tendsto.comp h₂).congr' (he.mono fun _ h => h.1.comp (h.1.trans h.2))

/-- Extend a property locally known in ray inputs by composition. -/
lemma Through.induction (P : ℝ → Phase → ℝ → Prop)
    (hnear : ∀ r d, Through g U r d r → ∀ᶠ a in 𝓝 (r, d, r), P a.1 a.2.1 a.2.2)
    (hstep : ∀ r d v w, Through g U r d v → Through g U v (ray g r d v) w →
      P r d v → P v (ray g r d v) w → P r d w)
    (ht : Through g U s e t) : P s e t := by
  let x := ray g s e
  have h {r v} (hr : r ∈ uIcc s t) (hv : v ∈ uIcc s t) : Through g U r (x r) v := by
    have ht₁ := ht.sub hr
    apply ht₁.rev.trans
    rw [ht₁.lives.back]; exact ht.sub hv
  suffices P s (x s) t by simpa [x]
  refine isPreconnected_uIcc.induction₂' (fun r v => P r (x r) v) ?_ ?_
    left_mem_uIcc right_mem_uIcc
  · intro r hr
    have h₁ : Tendsto (fun v => (r, x r, v)) (𝓝 r) (𝓝 (r, x r, r)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
    have h₂ : Tendsto (fun v => (v, x v, r)) (𝓝 r) (𝓝 (r, x r, r)) :=
      tendsto_id.prodMk_nhds ((ht.lives.sub hr).deriv.continuousAt.prodMk_nhds tendsto_const_nhds)
    have he := hnear _ _ (h hr hr)
    exact ((h₁.eventually he).and (h₂.eventually he)).filter_mono nhdsWithin_le_nhds
  · intro r v w hr hv hw
    have hi := hstep _ _ _ w (h hr hv)
    unfold x at hi
    rw [(ht.lives.sub hr).comp (ht.lives.sub hv)] at hi
    exact hi (h hv hw)

/-- Local-to-global principle at short rays. -/
lemma lite_of_short (hb : BaseLimit l gi g U)
    (hs : ∀ s e, Through g U s e s →
      ∀ᶠ a in 𝓝 (s, e, s), LiteAt l gi g a.1 a.2.1 a.2.2) :
    Lite l gi g U :=
  lite_of_at hb fun _ _ _ => Through.induction _ hs
    (fun _ _ _ _ h h' => LiteAt.trans h.lives h'.lives)

lemma Lite.of_local (ho : IsOpen U)
    (hl : ∀ z ∈ U, ∃ W, z ∈ W ∧ Lite l gi g W) :
    Lite l gi g U := by
  refine lite_of_short (BaseLimit.of_local ho ?_) ?_
  · intro z hz
    obtain ⟨W, hw, h⟩ := hl z hz
    exact ⟨W, hw, h.toBaseLimit⟩
  · intro s e ht
    obtain ⟨_, hw, h⟩ := hl _ ht.start
    exact ((through_refl ht.lives.start hw).eventually h.op).mono
      fun _ ha => h.at_segment ha

lemma LiteAt.tendsto_ray {α : Type*} {k : Filter α}
    {a : α → ι} {si ti : α → ℝ} {ei : α → Phase}
    (h : LiteAt l gi g s e t)
    (ha : Tendsto a k l) (hs : Tendsto si k (𝓝 s))
    (he : Tendsto ei k (𝓝 e)) (ht : Tendsto ti k (𝓝 t)) :
    Tendsto (fun i => ray (gi (a i)) (si i) (ei i) (ti i)) k (𝓝 (ray g s e t)) := by
  have hj := ha.prodMk (hs.prodMk_nhds (he.prodMk_nhds ht))
  -- Composition for a general function to reduce defeq costs
  have run (f : ι → ℝ → Phase → ℝ → Phase) (b : Phase)
      (hf : Tendsto (fun y : ι × ℝ × Phase × ℝ => f y.1 y.2.1 y.2.2.1 y.2.2.2)
        (l ×ˢ 𝓝 (s, e, t)) (𝓝 b)) :
      Tendsto (fun i => f (a i) (si i) (ei i) (ti i)) k (𝓝 b) :=
    hf.comp hj
  exact run (fun i => ray (gi i)) _ h.ray_tendsto

lemma Lite.eventually_through_sets (h : Lite l gi g U)
    (ht : Through g U s e t) {W : ι → Set (V 4)}
    (hw : Along g s e t fun z => ∀ᶠ y in l ×ˢ 𝓝 z, y.2 ∈ W y.1) :
    ∀ᶠ y in l ×ˢ 𝓝 (s, e, t), y.2 ∈ throughSet (gi y.1) (W y.1) := by
  have hz := tendsto_snd (f := l) (g := 𝓝 (s, e, t))
  refine Bichar.eventually_through (g := g) (e := e) hz.fst_nhds hz.snd_nhds.snd_nhds
    (h.at_segment ht).lives ?_ ?_
  · intro u hu
    exact (h.at_segment (ht.sub hu)).tendsto_ray
      (k := (l ×ˢ 𝓝 (s, e, t)) ×ˢ 𝓝 u)
      (a := fun y => y.1.1) (si := fun y => y.1.2.1) (ei := fun y => y.1.2.2.1)
      (tendsto_fst.comp tendsto_fst) (hz.fst_nhds.comp tendsto_fst)
      (hz.snd_nhds.fst_nhds.comp tendsto_fst) tendsto_snd
  · intro u hu
    exact ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd).eventually (hw u hu)

lemma Lite.eventually_through (h : Lite l gi g U) (ht : Through g U s e t) :
    ∀ᶠ y in l ×ˢ 𝓝 (s, e, t), y.2 ∈ throughSet (gi y.1) U :=
  h.eventually_through_sets ht (W := fun _ => U) fun _ hu =>
    tendsto_snd.eventually (h.op.eventually_mem (ht.sub hu).finish)

/-! ## Trapping -/

variable {si ti : ι → ℝ} {ei : ι → Phase}

lemma tendsto_tx₄ {x : V 3} {xi : ι → V 3}
    (hs : Tendsto si l (𝓝 s)) (hx : Tendsto xi l (𝓝 x)) :
    Tendsto (fun i => tx (si i) (xi i)) l (𝓝 (tx s x)) :=
  (txCLE 3).continuous.continuousAt.tendsto.comp (hs.prodMk_nhds hx)

lemma Lite.tendsto_ray (h : Lite l gi g U) (hl : Through g U s e t)
    (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) (ht : Tendsto ti l (𝓝 t)) :
    Tendsto (fun i => ray (gi i) (si i) (ei i) (ti i)) l (𝓝 (ray g s e t)) := by
  exact (h.at_segment hl).tendsto_ray (a := fun i => i) tendsto_id hs he ht

/-- Upper limit property for survival segments over a compact base.
It suffices that the limiting base be compact. -/
lemma Lite.through_upper (h : Lite l gi g U) {K : Set (V 4)} {Ki : ι → Set (V 4)}
    (hK : IsCompact K) (hu : K ⊆ U)
    (hKi : ∀ z ∉ K, ∀ᶠ y in l ×ˢ 𝓝 z, y.2 ∉ Ki y.1)
    (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) (ht : Tendsto ti l (𝓝 t))
    (hne : e.2 ≠ 0)
    (hf : ∃ᶠ i in l, Through (gi i) (Ki i) (si i) (ei i) (ti i)) :
    Through g K s e t := by
  have mem {z} {zi : ι → V 4} (hz : Tendsto zi l (𝓝 z))
      (hm : ∃ᶠ i in l, zi i ∈ Ki i) : z ∈ K :=
    by_contradiction fun hz' => hm ((tendsto_id.prodMk hz).eventually (hKi z hz'))
  have hm := mem (tendsto_tx₄ hs he.fst_nhds) (hf.mono fun _ hx => hx.start)
  have stable (v : ℝ) (hv : v ∈ uIcc s t) (ht' : Through g U s e v) :
      tx v (ray g s e v).1 ∈ K := by
    let vi i := min (max v (min (si i) (ti i))) (max (si i) (ti i))
    have hvi : Tendsto vi l (𝓝 v) := by
      have heq : min (max v (min s t)) (max s t) = v :=
        by rw [max_eq_left hv.1, min_eq_left hv.2]
      exact heq ▸ ((tendsto_const_nhds.max (hs.min ht)).min (hs.max ht))
    apply mem (tendsto_tx₄ hvi (h.tendsto_ray ht' hs he hvi).fst_nhds)
    exact hf.mono fun i hi => (hi.sub
      ⟨le_min (le_max_right ..) (min_le_max), min_le_right ..⟩).finish
  have hl := trap_compact hK (fun z hz => h.regular z (hu hz)) h.op hu
    isPreconnected_uIcc left_mem_uIcc right_mem_uIcc
    ⟨h.regular _ (hu hm), hne⟩ (hu hm) stable
  exact ⟨hl.lives, fun v hv => stable v hv (hl.sub hv)⟩

lemma Lite.through_compact (h : Lite l gi g U) {K : Set (V 4)}
    (hK : IsCompact K) (hu : K ⊆ U)
    (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) (ht : Tendsto ti l (𝓝 t))
    (hne : e.2 ≠ 0)
    (hf : ∃ᶠ i in l, Through (gi i) K (si i) (ei i) (ti i)) :
    Through g K s e t :=
  h.through_upper (Ki := fun _ => K) hK hu
    (fun _ hz => tendsto_snd.eventually (hK.isClosed.isOpen_compl.eventually_mem hz))
    hs he ht hne hf

/-! ## Reindexing -/

section

variable {ι' : Type*} {l' : Filter ι'} {a : ι' → ι} {ci : ι → Corr} {c : Corr}

lemma BaseLimit.reindex (h : BaseLimit l gi g U) (ha : Tendsto a l' l) :
    BaseLimit l' (gi ∘ a) g U where
  op := h.op
  regular := h.regular
  eventually_regular z hz := (ha.prodMap tendsto_id).eventually (h.eventually_regular z hz)
  metric := h.metric.reindex ha

lemma Lite.reindex (h : Lite l gi g U) (ha : Tendsto a l' l) :
    Lite l' (gi ∘ a) g U where
  toBaseLimit := h.toBaseLimit.reindex ha
  lives z hz := (ha.prodMap tendsto_id).eventually (h.lives z hz)
  flow := h.flow.reindex ha

lemma TendsCorr.reindex (h : TendsCorr l ci c U) (ha : Tendsto a l' l) :
    TendsCorr l' (ci ∘ a) c U where
  regular := h.regular
  eventually_regular z hz := (ha.prodMap tendsto_id).eventually (h.eventually_regular z hz)
  value z hz p hp := (h.value z hz p hp).comp (ha.prodMap tendsto_id)
  vert z hz p hp := (h.vert z hz p hp).comp (ha.prodMap tendsto_id)

lemma Weak.reindex (h : Weak l gi ci g U) (ha : Tendsto a l' l) :
    Weak l' (gi ∘ a) (ci ∘ a) g U where
  toLite := h.toLite.reindex ha
  corr := h.corr.reindex ha
  proj := h.proj.reindex ha

lemma Plus.reindex (h : Plus l gi ci g U) (ha : Tendsto a l' l) :
    Plus l' (gi ∘ a) (ci ∘ a) g U where
  toWeak := h.toWeak.reindex ha
  full := h.full.reindex ha

end

lemma Lite.eventually_not_through (h : Lite l gi g U) {K : Set (V 4)}
    (hK : IsCompact K) (hu : K ⊆ U) (hne : e.2 ≠ 0)
    (ht : ¬ Through g K s e t) :
    ∀ᶠ y in l ×ˢ 𝓝 (s, e, t), y.2 ∉ throughSet (gi y.1) K := by
  have hz := tendsto_snd (f := l) (g := 𝓝 (s, e, t))
  exact not_frequently.mp fun hf => ht ((h.reindex tendsto_fst).through_compact hK hu
    hz.fst_nhds hz.snd_nhds.fst_nhds hz.snd_nhds.snd_nhds hne hf)

/-! ## Unit correction and smooth comparison -/

lemma Corr.fiber_unit (z : V 4) : Corr.unit.Fiber z where
  left _ := rfl
  right _ := rfl
  smul _ _ := rfl

lemma Corr.regular_unit (k : ℕ∞ω) (z : V 4) : Corr.unit.Regular k z :=
  Eventually.of_forall fun _ => ⟨Corr.fiber_unit _, fun _ _ => ⟨contDiffAt_snd, contDiffAt_snd⟩⟩

lemma clives_unit : CLives g Corr.unit s e t ↔ Lives g s e t :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ => Corr.regular_unit ..⟩⟩

lemma cRay_unit (g : Met) : cRay g Corr.unit = ray g := rfl

lemma pcRay_unit (g : Met) : pcRay g Corr.unit = pRay g := rfl

lemma cField_unit (g : Met) : cField g Corr.unit = field g := by
  funext q
  change fderiv ℝ Prod.snd q (1, field g q) = field g q
  rw [fderiv_snd]; rfl

lemma tendsCorr_unit : TendsCorr l (fun _ => Corr.unit) Corr.unit U where
  regular _ _ := Corr.regular_unit ..
  eventually_regular _ _ := Eventually.of_forall fun _ => Corr.regular_unit ..
  value _ _ _ _ := tendsto_snd.snd_nhds
  vert _ _ _ _ := by
    simp only [Corr.unit, fderiv_fun_id]
    exact tendsto_const_nhds

lemma plus_of_full {ci : ι → Corr} (hl : Lite l gi g U)
    (hc : TendsCorr l ci Corr.unit U)
    (hf : TendsCOn 1 l (fun i => inputs (cRay (gi i) (ci i))) (inputs (ray g))
      (throughSet g U)) :
    Plus l gi ci g U where
  toLite := hl
  corr := hc
  proj a ht := by
    have hm : Through g U a.1 a.2.1 a.2.2 := ht
    exact (hf a ht).post (cd_normed hm.lives.finish.2)
  full := hf

lemma plus_of_tends (hb : BaseLimit l gi g U) (ht : TendsCOn 2 l gi g U) :
    Plus l gi (fun _ => Corr.unit) g U := by
  have ha s e t (hl : Through g U s e t) :=
    hl.lives.tends le_rfl (by decide) (fun _ hu => ht _ (hl.mem _ hu))
      (fun _ hu => hb.eventually_regular _ (hl.mem _ hu))
  exact plus_of_full
    (lite_of_at hb fun s e t h => ⟨(ha s e t h).2, (ha s e t h).1.tendsto⟩)
    tendsCorr_unit (fun _ h => (ha _ _ _ h).1)

lemma plus_self (ho : IsOpen U) (hr : ∀ z ∈ U, Regular g z) :
    Plus l (fun _ => g) (fun _ => Corr.unit) g U :=
  plus_of_tends (baseLimit_self ho hr) fun _ hz => (hr _ hz).cd.tendsCAt

lemma weak_self (ho : IsOpen U) (hr : ∀ z ∈ U, Regular g z) :
    Weak l (fun _ => g) (fun _ => Corr.unit) g U :=
  (plus_self ho hr).toWeak

lemma lite_self (ho : IsOpen U) (hr : ∀ z ∈ U, Regular g z) :
    Lite l (fun _ => g) g U :=
  (weak_self ho hr).toLite

/-! ## A bootstrap in phase space -/

def graphRay (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : Set (ℝ × Phase) :=
  (fun u => (u, ray g s e u)) '' uIcc s t

lemma Lives.isCompact_graph (h : Lives g s e t) : IsCompact (graphRay g s e t) :=
  isCompact_uIcc.image_of_continuousOn (continuousOn_id.prodMk
    (fun _ hu => (h.sub hu).deriv.continuousAt.continuousWithinAt))

variable {K : Set (ℝ × Phase)}

lemma graphRay_sub {u : ℝ} (hu : u ∈ uIcc s t) :
    graphRay g s e u ⊆ graphRay g s e t :=
  image_mono (uIcc_subset_uIcc_left hu)

lemma graphRay_subset_iff :
    graphRay g s e t ⊆ K ↔ ∀ u ∈ uIcc s t, (u, ray g s e u) ∈ K := by
  rw [graphRay, image_subset_iff]; rfl

lemma bootstrap (hK : IsCompact K) (hd : K ⊆ domain g) (hs : (s, e) ∈ K)
    (hb : ∀ u ∈ uIcc s t, Lives g s e u → graphRay g s e u ⊆ K →
      (u, ray g s e u) ∈ interior K) :
    Lives g s e t ∧ graphRay g s e t ⊆ K := by
  let I := uIcc s t ∩ (rays g).life s e
  have hI : Convex ℝ I := (convex_Icc _ _).inter ((good g).isPreconnected_life s e).convex
  have hs' : s ∈ I := ⟨left_mem_uIcc, lives_refl (hd hs)⟩
  have hc (u) (hu : u ∈ I) : ContinuousWithinAt (fun v => (v, ray g s e v)) I u :=
    continuousWithinAt_id.prodMk
      (Lives.deriv hu.2).continuousAt.continuousWithinAt
  have hm (u) (hu : u ∈ I) : (u, ray g s e u) ∈ K :=
    Evolution.bootstrap hI.isPreconnected hs' (fun v => (v, ray g s e v) ∈ K)
      (by rwa [ray_self])
      (fun v hv h => hc v hv (mem_interior_iff_mem_nhds.mp
        (hb _ hv.1 hv.2 (graphRay_subset_iff.mpr h))))
      (fun v hv hf => hK.isClosed.mem_of_frequently_of_tendsto
        (hf.mono fun _ h => h _ right_mem_uIcc) (hc v hv)) u hu
  have hl := (good g).subset_life_of_isCompact_graph isPreconnected_uIcc left_mem_uIcc
    (hd hs) hK hd (fun u hu h => hm u ⟨hu, h⟩)
  exact ⟨hl right_mem_uIcc, graphRay_subset_iff.mpr fun u hu => hm u ⟨hu, hl hu⟩⟩

def Reaches (g : Met) (s : ℝ) (e : Phase) (K : Set (ℝ × Phase)) (q : ℝ × Phase) : Prop :=
  Lives g s e q.1 ∧ graphRay g s e q.1 ⊆ K ∧ ray g s e q.1 = q.2

/-- If over a compact neighborhood the limiting endpoint is unique
(at intermediate times too), then we have convergence with existence. -/
lemma tendsto_of_unique (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e))
    (ht : Tendsto ti l (𝓝 t)) (hK : IsCompact K) (hk : graphRay g s e t ⊆ interior K)
    (hd : ∀ᶠ i in l, K ⊆ domain (gi i))
    (hu : ∀ q ∈ K, q.1 ∈ uIcc s t →
      (∃ᶠ y in l ×ˢ 𝓝 q, Reaches (gi y.1) (si y.1) (ei y.1) K y.2) →
      ray g s e q.1 = q.2) :
    (∀ᶠ i in l, Lives (gi i) (si i) (ei i) (ti i)) ∧
    Tendsto (fun i => ray (gi i) (si i) (ei i) (ti i)) l (𝓝 (ray g s e t)) := by
  have hb : ∀ᶠ i in l, ∀ q ∈ K, Reaches (gi i) (si i) (ei i) K q →
      q.1 ∈ uIcc (si i) (ti i) → q ∈ interior K := by
    refine hK.eventually_all fun q hq => ?_
    have hz := tendsto_snd (f := l) (g := 𝓝 q)
    by_contra! hf
    have htime : q.1 ∈ uIcc s t :=
      ⟨le_of_tendsto_of_tendsto_of_frequently ((hs.min ht).comp tendsto_fst) hz.fst_nhds
          (hf.mono fun _ h => h.2.1.1),
        le_of_tendsto_of_tendsto_of_frequently hz.fst_nhds ((hs.max ht).comp tendsto_fst)
          (hf.mono fun _ h => h.2.1.2)⟩
    have hm := graphRay_subset_iff.mp hk _ htime
    rw [hu q hq htime (hf.mono fun _ h => h.1)] at hm
    exact hf ((hz.eventually (isOpen_interior.eventually_mem hm)).mono fun _ h b => b.2.2 h)
  have hm := graphRay_subset_iff.mp hk _ left_mem_uIcc
  rw [ray_self] at hm
  have hreach : ∀ᶠ i in l, Reaches (gi i) (si i) (ei i) K
      (ti i, ray (gi i) (si i) (ei i) (ti i)) := by
    filter_upwards [hb, hd, (hs.prodMk_nhds he).eventually (mem_interior_iff_mem_nhds.mp hm)]
      with i hb hd hm
    obtain ⟨hl, hg⟩ := bootstrap (t := ti i) hK hd hm (fun u hu hl hg =>
      hb _ (graphRay_subset_iff.mp hg _ right_mem_uIcc) ⟨hl, hg, rfl⟩ hu)
    exact ⟨hl, hg, rfl⟩
  refine ⟨hreach.mono fun _ h => h.1, tendsto_def.mpr fun V hV => ?_⟩
  have hv : ∀ᶠ i in l, ∀ q ∈ K, Reaches (gi i) (si i) (ei i) K q →
      q.1 = ti i → q.2 ∈ V := by
    refine hK.eventually_all fun q hq => ?_
    have hz := tendsto_snd (f := l) (g := 𝓝 q)
    by_contra! hf
    obtain rfl : q.1 = t :=
      tendsto_nhds_unique_of_frequently_eq hz.fst_nhds (ht.comp tendsto_fst)
        (hf.mono fun _ h => h.2.1)
    rw [hu q hq right_mem_uIcc (hf.mono fun _ h => h.1)] at hV
    exact hf ((hz.snd_nhds.eventually hV).mono fun _ h b => b.2.2 h)
  exact (hreach.and hv).mono fun _ h =>
    h.2 _ (graphRay_subset_iff.mp h.1.2.1 _ right_mem_uIcc) h.1 rfl

/-! ## Low generator criterion -/

/-- Value and directional derivative of a phase observation converge
locally, in a sequence (or family along a filter) of metrics. -/
structure Observation (l : Filter ι) (gi : ι → Met)
    (F D : ι → ℝ × Phase → Phase) (q : ℝ × Phase) (v d : Phase) : Prop where
  value : Tendsto (fun y => F y.1 y.2) (l ×ˢ 𝓝 q) (𝓝 v)
  rate : Tendsto (fun y => D y.1 y.2) (l ×ˢ 𝓝 q) (𝓝 d)
  deriv : ∀ᶠ y in l ×ˢ 𝓝 q, ∀ c : ℝ → Phase, c y.2.1 = y.2.2 →
    HasDerivAt c (field (gi y.1) y.2) y.2.1 →
    HasDerivAt (fun t => F y.1 (t, c t)) (D y.1 y.2) y.2.1

namespace Observation

variable {F D : ι → ℝ × Phase → Phase} {q : ℝ × Phase} {v d : Phase}

lemma reindex {κ : Type*} {k : Filter κ} {a : κ → ι}
    (h : Observation l gi F D q v d) (ha : Tendsto a k l) :
    Observation k (gi ∘ a) (F ∘ a) (D ∘ a) q v d where
  value := h.value.comp (ha.prodMap tendsto_id)
  rate := h.rate.comp (ha.prodMap tendsto_id)
  deriv := (ha.prodMap tendsto_id).eventually h.deriv

lemma post (h : Observation l gi F D q v d) {G : ℝ × Phase → Phase}
    (hg : ContDiffAt ℝ 1 G (q.1, v)) :
    Observation l gi (fun i r => G (r.1, F i r))
      (fun i r => fderiv ℝ G (r.1, F i r) (1, D i r)) q
      (G (q.1, v)) (fderiv ℝ G (q.1, v) (1, d)) := by
  have hv := tendsto_snd.fst_nhds.prodMk_nhds h.value
  refine ⟨hg.continuousAt.tendsto.comp hv, ?_, ?_⟩
  · exact (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      (((hg.continuousAt_fderiv one_ne_zero).tendsto.comp hv).prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds h.rate))
  · filter_upwards [h.deriv, hv.eventually (hg.eventually (by decide))] with y hy hc c he hd
    have hin : HasDerivAt (fun t => (t, F y.1 (t, c t))) (1, D y.1 y.2) y.2.1 :=
      (hasDerivAt_id' _).prodMk (hy c he hd)
    have hx : HasFDerivAt G (fderiv ℝ G (y.2.1, F y.1 y.2)) (y.2.1, F y.1 (y.2.1, c y.2.1)) := by
      rw [he]
      exact (hc.differentiableAt one_ne_zero).hasFDerivAt
    exact hx.comp_hasDerivAt _ hin

/-- The rate tends to zero; thus each limiting segment preserves the value. -/
lemma invariant (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e))
    (hK : IsCompact K) (hk : (s, e) ∈ K) (hq : q ∈ K)
    {V : ℝ × Phase → Phase} (hv : ∀ q ∈ K, Observation l gi F D q (V q) 0)
    (hf : ∃ᶠ y in l ×ˢ 𝓝 q, Reaches (gi y.1) (si y.1) (ei y.1) K y.2) :
    V q = V (s, e) := by
  have bound (ε : ℝ) (hε : 0 < ε) : ‖V q - V (s, e)‖ ≤ ε * ‖q.1 - s‖ := by
    have hb : ∀ᶠ i in l, ∀ x ∈ K,
        ‖D i x‖ ≤ ε ∧ ∀ c : ℝ → Phase, c x.1 = x.2 → HasDerivAt c (field (gi i) x) x.1 →
        HasDerivAt (fun t => F i (t, c t)) (D i x) x.1 := by
      refine hK.eventually_all fun x hx => Eventually.and ?_ (hv x hx).deriv
      exact (hv x hx).rate.norm.eventually (ge_mem_nhds (by simpa using hε))
    have hv₀ := (hv _ hk).value.comp (tendsto_id.prodMk (hs.prodMk_nhds he))
    refine le_of_tendsto_of_tendsto_of_frequently
      ((hv _ hq).value.sub (hv₀.comp tendsto_fst)).norm
      (tendsto_const_nhds.mul (tendsto_snd.fst_nhds.sub (hs.comp tendsto_fst)).norm) ?_
    refine (hf.and_eventually (tendsto_fst.eventually hb)).mono ?_
    rintro ⟨i, u, d⟩ ⟨⟨hl, hg, heq⟩, hi⟩
    let c := ray (gi i) (si i) (ei i)
    change c u = d at heq
    have hgood (t) (ht : t ∈ uIcc (si i) u) :=
      hi (t, c t) (graphRay_subset_iff.mp hg t ht)
    have hd (t) (ht : t ∈ uIcc (si i) u) :
        HasDerivWithinAt (fun v => F i (v, c v)) (D i (t, c t)) (uIcc (si i) u) t :=
      ((hgood t ht).2 c rfl (hl.sub ht).deriv).hasDerivWithinAt
    have hineq := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun t => D i (t, c t)) hd (fun t ht => (hgood t ht).1)
      left_mem_uIcc right_mem_uIcc
    rw [heq, show c (si i) = ei i from ray_self ..] at hineq
    exact hineq
  have ht : Tendsto (fun ε : ℝ => ε * ‖q.1 - s‖) (𝓝[>] 0) (𝓝 (0 * ‖q.1 - s‖)) :=
    continuousWithinAt_id.tendsto.mul_const _
  have hz := ge_of_tendsto ht (eventually_nhdsWithin_of_forall bound)
  simpa [sub_eq_zero] using hz

end Observation

variable {F D : ι → ℝ × Phase → Phase}

lemma LiteAt.of_invariant (hK : IsCompact K) (hk : graphRay g s e t ⊆ interior K)
    (hd : ∀ᶠ i in l, K ⊆ domain (gi i))
    {V : ℝ × Phase → Phase} (hv : ∀ q ∈ K, Observation l gi F D q (V q) 0)
    (hr : ∀ q ∈ K, q.1 ∈ uIcc s t → V q = V (s, e) → ray g s e q.1 = q.2) :
    LiteAt l gi g s e t := by
  have hz := tendsto_snd (f := l) (g := 𝓝 (s, e, t))
  have ha := tendsto_fst (f := l) (g := 𝓝 (s, e, t))
  have hs : (s, e) ∈ K := by
    have hm := interior_subset (graphRay_subset_iff.mp hk _ left_mem_uIcc)
    rwa [ray_self] at hm
  have ht := tendsto_of_unique (gi := gi ∘ Prod.fst) hz.fst_nhds hz.snd_nhds.fst_nhds
    hz.snd_nhds.snd_nhds hK hk (ha.eventually hd) fun q hq htime hf =>
      hr q hq htime (Observation.invariant hz.fst_nhds hz.snd_nhds.fst_nhds hK hs hq
        (fun q hq => (hv q hq).reindex ha) hf)
  exact ⟨ht.1, ht.2⟩

/-- The ray to a fixed final time is locally constant on current arcs. -/
lemma Lives.rate_zero (h : Lives g s e t) :
    ContDiffAt ℝ 1 (fun q => ray g q.1 q.2 t) (s, e) ∧
    fderiv ℝ (fun q => ray g q.1 q.2 t) (s, e) (1, field g (s, e)) = 0 := by
  have hc : ContDiffAt ℝ 1 (fun q => ray g q.1 q.2 t) (s, e) :=
    h.cd1.comp (s, e) (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  have hs := lives_refl h.start
  have hd := (hasDerivAt_id' s).prodMk hs.deriv
  rw [ray_self] at hd
  have he := (hc.differentiableAt one_ne_zero).hasFDerivAt
  conv_rhs at he => rw [← ray_self g s e]
  refine ⟨hc, (he.comp_hasDerivAt s hd).unique ?_⟩
  exact (hasDerivAt_const s (ray g s e t)).congr_of_eventuallyEq
    (hs.eventually_end.mono fun _ hu => hu.comp h)

lemma LiteAt.of_generator (hl : Lives g s e t)
    {W : Set (ℝ × Phase)} (ho : IsOpen W) (hw : graphRay g s e t ⊆ W)
    (hd : ∀ q ∈ W, ∀ᶠ y in l ×ˢ 𝓝 q, y.2 ∈ domain (gi y.1))
    (hg : ∀ q ∈ W, Observation l gi F D q q.2 (field g q)) :
    LiteAt l gi g s e t := by
  let S := {q : ℝ × Phase | Lives g q.1 q.2 s}
  have hS : IsOpen S := (good g).isOpen_flowSet.preimage
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hm : graphRay g s e t ⊆ S :=
    graphRay_subset_iff.mpr fun _ hu => (hl.sub hu).rev
  obtain ⟨K, hK, hk, hsub⟩ :=
    exists_compact_between hl.isCompact_graph (ho.inter hS) (subset_inter hw hm)
  let V (q : ℝ × Phase) := ray g q.1 q.2 s
  let B i (q : ℝ × Phase) := (q.1, F i q)
  refine .of_invariant (F := fun i q => V (B i q))
    (D := fun i q => fderiv ℝ V (B i q) (1, D i q)) (V := V)
    hK hk (hK.eventually_all fun q hq => hd q (hsub hq).1) ?_ ?_
  · rintro ⟨r,d⟩ hq
    have hr : Lives g r d s := (hsub hq).2
    rw [← hr.rate_zero.2]
    exact (hg _ (hsub hq).1).post hr.rate_zero.1
  · rintro ⟨r,d⟩ hq - (he : ray g r d s = ray g s e s)
    have hr : Lives g r d s := (hsub hq).2
    rw [ray_self] at he
    exact he ▸ hr.back

/-- Ray inputs over a base set, excluding zero momenta. -/
def phaseOver (U : Set (V 4)) : Set (ℝ × Phase) :=
  {q | tx q.1 q.2.1 ∈ U ∧ q.2.2 ≠ 0}

lemma isOpen_phaseOver (ho : IsOpen U) : IsOpen (phaseOver U) :=
  (ho.preimage (continuous_fst.tx continuous_snd.fst)).inter
    (isOpen_ne_fun continuous_snd.snd continuous_const)

lemma BaseLimit.subset_domain (hb : BaseLimit l gi g U) :
    phaseOver U ⊆ domain g :=
  fun _ hq => ⟨hb.regular _ hq.1, hq.2⟩

lemma BaseLimit.eventually_domain (hb : BaseLimit l gi g U) (q : ℝ × Phase)
    (hq : q ∈ phaseOver U) :
    ∀ᶠ y in l ×ˢ 𝓝 q, y.2 ∈ domain (gi y.1) := by
  have hz := tendsto_snd (f := l) (g := 𝓝 q)
  have he := (tendsto_fst.prodMk (tendsto_tx₄ hz.fst_nhds hz.snd_nhds.fst_nhds)).eventually
    (hb.eventually_regular _ hq.1)
  filter_upwards [he, hz.eventually ((isOpen_phaseOver hb.op).eventually_mem hq)]
    with _ hr hm
  exact ⟨hr, hm.2⟩

lemma Through.graph_over (ht : Through g U s e t) :
    graphRay g s e t ⊆ phaseOver U :=
  graphRay_subset_iff.mpr fun _ hu => ⟨ht.mem _ hu, (ht.lives.sub hu).finish.2⟩

lemma lite_of_generator (hb : BaseLimit l gi g U)
    (hg : ∀ q ∈ phaseOver U, Observation l gi F D q q.2 (field g q)) :
    Lite l gi g U :=
  lite_of_at hb fun _ _ _ ht => LiteAt.of_generator ht.lives
    (isOpen_phaseOver hb.op) ht.graph_over hb.eventually_domain hg

lemma lite_of_field (hb : BaseLimit l gi g U)
    (hf : ∀ q ∈ phaseOver U,
      Tendsto (fun y => field (gi y.1) y.2) (l ×ˢ 𝓝 q) (𝓝 (field g q))) :
    Lite l gi g U :=
  lite_of_generator (F := fun _ q => q.2) (D := fun i => field (gi i)) hb fun q hq =>
    ⟨tendsto_snd.snd_nhds, hf q hq, Eventually.of_forall fun _ _ _ h => h⟩

/-- Regular C¹ convergence on an open set (plus, as always, individual
metric regularity locally eventually) gives Lite comparison.

Taking a neighborhood is important here; C¹ convergence at ray points
only would not control the generator nearby in the needed way. -/
lemma lite_of_tends (hb : BaseLimit l gi g U) (ht : TendsCOn 1 l gi g U) :
    Lite l gi g U :=
  lite_of_field hb fun _ hq =>
    (tends_field (n := 0) (ht _ hq.1) (hb.subset_domain hq).1.sliced hq.2).tendsto

/-! ## Corrections -/

variable {c d : Corr} {z : V 4} {p : V 3} {r : ℝ} {k : ℕ∞ω}

lemma invertible_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (h : Function.Injective A) :
    A.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo A h).toContinuousLinearEquiv, rfl⟩

lemma fderiv_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {f : E → E}
    (hs : ∀ r : ℝ, 0 ≤ r → f (r • p) = r • f p)
    (hd : DifferentiableAt ℝ f p) :
    fderiv ℝ f p p = f p := by
  have hd₁ (v : E) : HasDerivAt (fun r : ℝ => r • v) v 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const v
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 (hd₁ p) (one_smul ..).symm).unique
    ((hd₁ _).congr_of_eventuallyEq ((eventually_ge_nhds zero_lt_one).mono hs))

namespace Corr

lemma symm_symm (c : Corr) : c.symm.symm = c := rfl

lemma dress_fst (c : Corr) (s : ℝ) (e : Phase) : (c.dress s e).1 = e.1 := rfl

lemma dress_snd (c : Corr) (s : ℝ) (e : Phase) :
    (c.dress s e).2 = c.fwd (tx s e.1) e.2 := rfl

lemma undress_fst (c : Corr) (s : ℝ) (e : Phase) : (c.undress s e).1 = e.1 := rfl

lemma undress_snd (c : Corr) (s : ℝ) (e : Phase) :
    (c.undress s e).2 = c.bwd (tx s e.1) e.2 := rfl

lemma dress_trans (c d : Corr) (s : ℝ) (e : Phase) :
    (c.trans d).dress s e = d.dress s (c.dress s e) := rfl

namespace Fiber

lemma symm (h : c.Fiber z) : c.symm.Fiber z where
  left := h.right
  right := h.left
  smul {r} hr p := by
    change c.bwd z (r • p) = r • c.bwd z p
    apply h.left.injective
    rw [h.right, h.smul hr, h.right]

lemma trans (h : c.Fiber z) (h' : d.Fiber z) : (c.trans d).Fiber z where
  left _ := by simp only [Corr.trans, h'.left _, h.left _]
  right _ := by simp only [Corr.trans, h.right _, h'.right _]
  smul hr _ := by simp only [Corr.trans, h.smul hr, h'.smul hr]

lemma bwd_smul (h : c.Fiber z) (hr : 0 ≤ r) (p : V 3) :
    c.bwd z (r • p) = r • c.bwd z p :=
  h.symm.smul hr p

lemma zero (h : c.Fiber z) : c.fwd z 0 = 0 := by
  simpa using h.smul (r := 0) le_rfl 0

lemma ne (h : c.Fiber z) (hp : p ≠ 0) : c.fwd z p ≠ 0 :=
  h.zero ▸ h.left.injective.ne hp

lemma bwd_zero (h : c.Fiber z) : c.bwd z 0 = 0 := h.symm.zero

lemma bwd_ne (h : c.Fiber z) (hp : p ≠ 0) : c.bwd z p ≠ 0 := h.symm.ne hp

lemma undress_dress (h : c.Fiber (tx s e.1)) :
    c.undress s (c.dress s e) = e :=
  Prod.ext rfl (h.left _)

lemma dress_undress (h : c.Fiber (tx s e.1)) :
    c.dress s (c.undress s e) = e :=
  h.symm.undress_dress

lemma dress_rescale (h : c.Fiber (tx s e.1)) (hr : 0 ≤ r) :
    c.dress s (rescale r e) = rescale r (c.dress s e) :=
  Prod.ext rfl (h.smul hr _)

lemma undress_rescale (h : c.Fiber (tx s e.1)) (hr : 0 ≤ r) :
    c.undress s (rescale r e) = rescale r (c.undress s e) :=
  h.symm.dress_rescale hr

lemma dress_ne (h : c.Fiber (tx s e.1)) (he : e.2 ≠ 0) :
    (c.dress s e).2 ≠ 0 := h.ne he

lemma undress_ne (h : c.Fiber (tx s e.1)) (he : e.2 ≠ 0) :
    (c.undress s e).2 ≠ 0 := h.bwd_ne he

lemma dress_normed (h : c.Fiber (tx s e.1)) :
    normed (c.dress s (normed e)) = normed (c.dress s e) := by
  obtain ⟨r, hr, hr'⟩ := exists_rescale e
  rw [hr', h.dress_rescale hr.le, normed_rescale hr]

end Fiber

namespace Regular

lemma of_le {m : ℕ∞ω} (h : c.Regular k z) (hm : m ≤ k) : c.Regular m z := by
  filter_upwards [h] with y hy
  exact ⟨hy.1, fun p hp => ⟨(hy.2 p hp).1.of_le hm, (hy.2 p hp).2.of_le hm⟩⟩

lemma eventually (h : c.Regular k z) : ∀ᶠ y in 𝓝 z, c.Regular k y :=
  eventually_eventually_nhds.mpr h

lemma symm (h : c.Regular k z) : c.symm.Regular k z := by
  filter_upwards [h] with y hy
  exact ⟨hy.1.symm, fun p hp => (hy.2 p hp).symm⟩

lemma fiber (h : c.Regular k z) : c.Fiber z :=
  (Eventually.self_of_nhds h).1

lemma cd (h : c.Regular k z) (hp : p ≠ 0) :
    ContDiffAt ℝ k (fun y => c.fwd y.1 y.2) (z, p) :=
  ((Eventually.self_of_nhds h).2 p hp).1

lemma cd_bwd (h : c.Regular k z) (hp : p ≠ 0) :
    ContDiffAt ℝ k (fun y => c.bwd y.1 y.2) (z, p) :=
  h.symm.cd hp

lemma cd_dress (h : c.Regular k (tx s e.1)) (he : e.2 ≠ 0) :
    ContDiffAt ℝ k (fun q => c.dress q.1 q.2) (s, e) :=
  contDiffAt_snd.fst.prodMk ((h.cd he).comp (s, e) ((contDiffAt_fst.tx contDiffAt_snd.fst).prodMk
    contDiffAt_snd.snd))

lemma cd_undress (h : c.Regular k (tx s e.1)) (he : e.2 ≠ 0) :
    ContDiffAt ℝ k (fun q => c.undress q.1 q.2) (s, e) :=
  h.symm.cd_dress he

lemma trans (h : c.Regular k z) (h' : d.Regular k z) : (c.trans d).Regular k z := by
  filter_upwards [h.eventually, h'.eventually] with y h h'
  refine ⟨h.fiber.trans h'.fiber, fun p hp => ⟨?_, ?_⟩⟩
  · exact (h'.cd (h.fiber.ne hp)).comp (y, p) (contDiffAt_fst.prodMk (h.cd hp))
  · exact (h.cd_bwd (h'.fiber.bwd_ne hp)).comp (y, p) (contDiffAt_fst.prodMk (h'.cd_bwd hp))

lemma cd_vert (h : c.Regular k z) (hp : p ≠ 0) :
    ContDiffAt ℝ k (c.fwd z) p :=
  (h.cd hp).comp _ (contDiffAt_const.prodMk contDiffAt_id)

lemma d_vert (h : c.Regular 1 z) (hp : p ≠ 0) : DifferentiableAt ℝ (c.fwd z) p :=
  (h.cd_vert hp).differentiableAt one_ne_zero

lemma invertible (h : c.Regular 1 z) (hp : p ≠ 0) :
    (fderiv ℝ (c.fwd z) p).IsInvertible := by
  have hi := h.fiber.left
  have he := (h.symm.d_vert (h.fiber.ne hp)).hasFDerivAt.comp p (h.d_vert hp).hasFDerivAt
  rw [show (c.symm.fwd z ∘ c.fwd z) = id from funext hi] at he
  have heq := he.unique (hasFDerivAt_id p)
  have hleft : Function.LeftInverse (fderiv ℝ (c.bwd z) (c.fwd z p)) (fderiv ℝ (c.fwd z) p) :=
    fun _ => DFunLike.congr_fun heq _
  exact invertible_of_injective hleft.injective

lemma vert_radial (h : c.Regular 1 z) (hp : p ≠ 0) :
    fderiv ℝ (c.fwd z) p p = c.fwd z p :=
  fderiv_scale (fun _ hr => h.fiber.smul hr p) (h.d_vert hp)

end Regular

lemma isOpen_regular (c : Corr) (k : ℕ∞ω) : IsOpen {z | c.Regular k z} :=
  isOpen_iff_mem_nhds.mpr fun _ => Regular.eventually

end Corr

/-- First-order convergence from convergence of values and derivative. -/
lemma tends_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {fi : ι → E → F} {x : E}
    (h : ContDiffAt ℝ 1 f x)
    (hi : ∀ᶠ y in l ×ˢ 𝓝 x, ContDiffAt ℝ 1 (fi y.1) y.2)
    (ht : Tendsto (fun y => fi y.1 y.2) (l ×ˢ 𝓝 x) (𝓝 (f x)))
    (hd : Tendsto (fun y => fderiv ℝ (fi y.1) y.2) (l ×ˢ 𝓝 x) (𝓝 (fderiv ℝ f x))) :
    TendsCAt 1 l fi f x := by
  have he := h.eventually (by decide)
  exact TendsCAt.succ (N := 0) ht
    (hi.mono fun _ hc => hc.differentiableAt one_ne_zero)
    (he.mono fun _ hc => hc.differentiableAt one_ne_zero)
    (TendsCAt.zero hd (hi.mono fun _ hc => hc.continuousAt_fderiv one_ne_zero)
      (he.mono fun _ hc => hc.continuousAt_fderiv one_ne_zero))

variable {ci di : ι → Corr} {zi : ι → V 4}

lemma clm_ap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →L[ℝ] F} {Ai : ι → E →L[ℝ] F} {x : E} {xi : ι → E}
    (ha : Tendsto Ai l (𝓝 A)) (hx : Tendsto xi l (𝓝 x)) :
    Tendsto (fun i => Ai i (xi i)) l (𝓝 (A x)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (A, x)).comp (ha.prodMk_nhds hx)

lemma tendsCorr_of_vert
    (hr : ∀ z ∈ U, c.Regular 1 z)
    (hi : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, (ci y.1).Regular 1 y.2)
    (hv : ∀ z ∈ U, ∀ p : V 3, p ≠ 0 →
      Tendsto (fun y => fderiv ℝ ((ci y.1).fwd y.2.1) y.2.2)
        (l ×ˢ 𝓝 (z, p)) (𝓝 (fderiv ℝ (c.fwd z) p))) :
    TendsCorr l ci c U where
  regular := hr
  eventually_regular := hi
  value z hz p hp := by
    rw [← (hr z hz).vert_radial hp]
    have hy := tendsto_snd (f := l) (g := 𝓝 (z, p))
    refine (clm_ap (hv z hz p hp) hy.snd_nhds).congr' ?_
    filter_upwards [(tendsto_fst.prodMk hy.fst_nhds).eventually (hi z hz),
      hy.snd_nhds.eventually_ne hp] with y hc hp
    exact hc.vert_radial hp
  vert := hv

lemma tendsCorr_of_vertical
    (hr : ∀ z ∈ U, c.Regular 1 z)
    (hi : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, (ci y.1).Regular 1 y.2)
    (hv : ∀ z ∈ U, ∀ p : V 3, p ≠ 0 →
      TendsCAt 1 (l ×ˢ 𝓝 z) (fun y => (ci y.1).fwd y.2) (c.fwd z) p) :
    TendsCorr l ci c U :=
  tendsCorr_of_vert hr hi fun z hz p hp => by
    have ht : Tendsto (fun y => ((y.1, y.2.1), y.2.2))
        (l ×ˢ 𝓝 (z, p)) ((l ×ˢ 𝓝 z) ×ˢ 𝓝 p) :=
      (tendsto_fst.prodMk tendsto_snd.fst_nhds).prodMk tendsto_snd.snd_nhds
    exact ((hv z hz p hp).tendsto_fderiv le_rfl).comp ht

namespace TendsCorr

lemma vertical (h : TendsCorr l ci c U) (hz : z ∈ U) (hp : p ≠ 0) :
    TendsCAt 1 (l ×ˢ 𝓝 z) (fun y => (ci y.1).fwd y.2) (c.fwd z) p := by
  have ht : Tendsto (fun y => (y.1.1, y.1.2, y.2))
      ((l ×ˢ 𝓝 z) ×ˢ 𝓝 p) (l ×ˢ 𝓝 (z, p)) :=
    (tendsto_fst.comp tendsto_fst).prodMk
      ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)
  refine tends_one ((h.regular z hz).cd_vert hp) ?_
    ((h.value z hz p hp).comp ht) ((h.vert z hz p hp).comp ht)
  filter_upwards [tendsto_fst.eventually (h.eventually_regular z hz),
    tendsto_snd.eventually_ne hp] with y hc hn
  exact hc.cd_vert hn

lemma vertical' (h : TendsCorr l ci c U) (hz : z ∈ U)
    (ht : Tendsto zi l (𝓝 z)) (hp : p ≠ 0) :
    TendsCAt 1 l (fun i => (ci i).fwd (zi i)) (c.fwd z) p :=
  (h.vertical hz hp).reindex (tendsto_id.prodMk ht)

lemma symm (h : TendsCorr l ci c U) : TendsCorr l (fun i => (ci i).symm) c.symm U := by
  refine tendsCorr_of_vertical (fun z hz => (h.regular z hz).symm)
    (fun z hz => (h.eventually_regular z hz).mono fun _ hr => hr.symm) ?_
  intro z hz p hp
  have hr := h.regular z hz
  have hn := hr.fiber.bwd_ne hp
  rw [← hr.fiber.right p]
  refine (h.vertical hz hn).inverse le_rfl (hr.invertible hn) ?_
    (Eventually.of_forall hr.fiber.left)
  exact (tendsto_fst.eventually (h.eventually_regular z hz)).mono
    fun _ hr => hr.fiber.left _

lemma trans (h : TendsCorr l ci c U) (h' : TendsCorr l di d U) :
    TendsCorr l (fun i => (ci i).trans (di i)) (c.trans d) U := by
  refine tendsCorr_of_vertical (fun z hz => (h.regular z hz).trans (h'.regular z hz))
    ?_ fun z hz p hp =>
      (h.vertical hz hp).andThen (h'.vertical hz ((h.regular z hz).fiber.ne hp))
  intro z hz
  filter_upwards [h.eventually_regular z hz, h'.eventually_regular z hz]
    with _ hr hr'
  exact hr.trans hr'

lemma tendsto_fwd {pi : ι → V 3}
    (h : TendsCorr l ci c U) (hz : z ∈ U) (hp : p ≠ 0)
    (hz' : Tendsto zi l (𝓝 z)) (hp' : Tendsto pi l (𝓝 p)) :
    Tendsto (fun i => (ci i).fwd (zi i) (pi i)) l (𝓝 (c.fwd z p)) :=
  (h.value z hz p hp).comp (tendsto_id.prodMk (hz'.prodMk_nhds hp'))

lemma tendsto_bwd {pi : ι → V 3}
    (h : TendsCorr l ci c U) (hz : z ∈ U) (hp : p ≠ 0)
    (hz' : Tendsto zi l (𝓝 z)) (hp' : Tendsto pi l (𝓝 p)) :
    Tendsto (fun i => (ci i).bwd (zi i) (pi i)) l (𝓝 (c.bwd z p)) :=
  h.symm.tendsto_fwd hz hp hz' hp'

lemma tendsto_dress
    (h : TendsCorr l ci c U) (hz : tx s e.1 ∈ U) (hn : e.2 ≠ 0)
    (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) :
    Tendsto (fun i => (ci i).dress (si i) (ei i)) l (𝓝 (c.dress s e)) :=
  he.fst_nhds.prodMk_nhds (h.tendsto_fwd hz hn (tendsto_tx₄ hs he.fst_nhds) he.snd_nhds)

lemma tendsto_undress
    (h : TendsCorr l ci c U) (hz : tx s e.1 ∈ U) (hn : e.2 ≠ 0)
    (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) :
    Tendsto (fun i => (ci i).undress (si i) (ei i)) l (𝓝 (c.undress s e)) :=
  h.symm.tendsto_dress hz hn hs he

lemma of_local (hl : ∀ z ∈ U, ∃ W, z ∈ W ∧ TendsCorr l ci c W) :
    TendsCorr l ci c U where
  regular z hz := by obtain ⟨_, hw, h⟩ := hl z hz; exact h.regular z hw
  eventually_regular z hz := by obtain ⟨_, hw, h⟩ := hl z hz; exact h.eventually_regular z hw
  value z hz := by obtain ⟨_, hw, h⟩ := hl z hz; exact h.value z hw
  vert z hz := by obtain ⟨_, hw, h⟩ := hl z hz; exact h.vert z hw

end TendsCorr

/-! ## Constructing corrections -/

namespace Corr

open scoped NNReal

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma close_lip {f : E → E} {a : ℝ}
    (hs : ∀ r : ℝ, 0 ≤ r → ∀ p, f (r • p) = r • f p)
    (hd : ∀ p : E, p ≠ 0 → DifferentiableAt ℝ f p)
    (hb : ∀ p : E, p ≠ 0 → ‖fderiv ℝ f p - .id ℝ _‖ ≤ a)
    (p q : E) :
    ‖f p - f q - (p - q)‖ ≤ a * ‖p - q‖ := by
  by_cases h : 0 ∈ segment ℝ p q
  · have he := dist_add_dist_of_mem_segment h
    rw [dist_zero_right, dist_zero_left, dist_eq_norm] at he
    rw [sub_sub_sub_comm, ← he, mul_add]
    have lone (v : E) : ‖f v - v‖ ≤ a * ‖v‖ := by
      by_cases hv : v = 0
      · have hz : f 0 = 0 := by simpa using hs 0 le_rfl 0
        simp [hv, hz]
      rw [← fderiv_scale (fun r hr => hs r hr v) (hd v hv)]
      exact ContinuousLinearMap.le_of_opNorm_le _ (hb v hv) v
    exact (norm_sub_le ..).trans (add_le_add (lone _) (lone _))
  · have ne {v} (hv : v ∈ segment ℝ p q) : v ≠ 0 := by rintro rfl; exact h hv
    exact (convex_segment p q).norm_image_sub_le_of_norm_fderiv_le'
      (φ := .id ℝ E) (fun v hv => hd v (ne hv)) (fun v hv => hb v (ne hv))
      (right_mem_segment ..) (left_mem_segment ..)

lemma bijective_of_close [CompleteSpace E] [Nontrivial E] {f : E → E}
    (hs : ∀ r : ℝ, 0 ≤ r → ∀ p, f (r • p) = r • f p)
    (hd : ∀ p : E, p ≠ 0 → DifferentiableAt ℝ f p)
    (hb : ∀ p : E, p ≠ 0 → ‖fderiv ℝ f p - .id ℝ _‖ ≤ 1/2) :
    Function.Bijective f := by
  let a : ℝ≥0 := ⟨1/2, by norm_num⟩
  have ha : a < 1 := show (1/2 : ℝ) < 1 from by norm_num
  have h : ApproximatesLinearOn (𝕜 := ℝ) f (ContinuousLinearEquiv.refl ℝ E) univ a :=
    fun p _ q _ => close_lip hs hd hb p q
  exact (h.toHomeomorph f (Or.inr (by simpa using ha))).bijective

lemma invertible_of_close [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (h : ‖A - .id ℝ _‖ ≤ 1/2) : A.IsInvertible := by
  refine invertible_of_injective ?_
  intro x y he
  have hb := ContinuousLinearMap.le_of_opNorm_le _ h (x - y)
  rw [sub_apply, map_sub, he, sub_self, zero_sub, norm_neg,
    ContinuousLinearMap.id_apply] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

end Banach

lemma inverse_param {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P × E → F} {fi : ι → P × E → F} {v : P × F → E} {vi : ι → P × F → E}
    {x : P × E} (h : TendsCAt k l fi f x) (hk : 1 ≤ k)
    (hd : (fderiv ℝ (fun y => f (x.1, y)) x.2).IsInvertible)
    (hv : ∀ᶠ w in 𝓝 x, v (w.1, f w) = w.2)
    (hi : ∀ᶠ y in l ×ˢ 𝓝 x, vi y.1 (y.2.1, fi y.1 y.2) = y.2.2) :
    TendsCAt k l vi v (x.1, f x) := by
  have hinv : (fderiv ℝ (fun a => (a.1, f a)) x).IsInvertible := by
    have hc := (h.contDiffAt.of_le hk).differentiableAt_one
    rw [differentiableAt_fst.fderiv_prodMk hc, fderiv_fst]
    apply invertible_triangular
    rwa [← fderiv_slice2 hc]
  have ht : TendsCAt k l (fun i b => (b.1, vi i b)) (fun b => (b.1, v b)) (x.1, f x) :=
    (tendsCAt_fst.prodMk h).inverse hk hinv
      (hi.mono fun _ he => Prod.ext rfl he)
      (hv.mono fun _ he => Prod.ext rfl he)
  exact ht.snd

lemma regular_of_fwd (hk : 1 ≤ k)
    (hf : ∀ᶠ y in 𝓝 z, c.Fiber y)
    (hc : ∀ᶠ y in 𝓝 z, ∀ p : V 3, p ≠ 0 →
      ContDiffAt ℝ k (fun a => c.fwd a.1 a.2) (y, p) ∧
      (fderiv ℝ (c.fwd y) p).IsInvertible) :
    c.Regular k z := by
  filter_upwards [eventually_eventually_nhds.mpr hf, hc] with y hf hc
  have hy := hf.self_of_nhds
  refine ⟨hy, fun q hq => ⟨(hc q hq).1, ?_⟩⟩
  rw [← hy.right q]
  let p := c.bwd y q
  have hd := hc p (hy.bwd_ne hq)
  have hv : ∀ᶠ w in 𝓝 (y, p), c.bwd w.1 (c.fwd w.1 w.2) = w.2 :=
    (continuous_fst.continuousAt.eventually hf).mono fun _ h => h.left _
  let v (w : V 4 × V 3) := c.bwd w.1 w.2
  exact (inverse_param (l := pure ()) (vi := fun _ => v) (v := v)
    hd.1.tendsCAt hk hd.2 hv (tendsto_snd.eventually hv)).contDiffAt

variable {m : V 4 → V 3 → V 3}

lemma fiber_ofMap
    (hs : ∀ r : ℝ, 0 ≤ r → ∀ p, m z (r • p) = r • m z p)
    (h : Function.Bijective (m z)) :
    (ofMap m).Fiber z := by
  have hr (q) : m z ((ofMap m).bwd z q) = q := Classical.epsilon_spec (h.2 q)
  exact ⟨fun _ => h.1 (hr _), hr, hs _⟩

def Homog (f : V 3 → V 3) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∀ p, f (r • p) = r • f p

lemma Homog.vert {f : V 3 → V 3} (h : Homog f) (hr : 0 < r)
    (hd : DifferentiableAt ℝ f p) (hdr : DifferentiableAt ℝ f (r • p)) :
    fderiv ℝ f (r • p) = fderiv ℝ f p := by
  have hr₁ := hdr.hasFDerivAt.comp p ((hasFDerivAt_id p).const_smul r)
  rw [show f ∘ (fun x => r • x) = fun x => r • f x from funext (h _ hr.le)] at hr₁
  have he := hr₁.unique (hd.hasFDerivAt.const_smul r)
  refine ContinuousLinearMap.ext fun v => ?_
  have he' : fderiv ℝ f (r • p) (r • v) = r • fderiv ℝ f p v :=
    DFunLike.congr_fun he v
  rw [map_smul] at he'
  exact smul_right_injective _ hr.ne' he'

def Small (m : V 4 → V 3 → V 3) (k : ℕ∞ω) (z : V 4) (p : V 3) : Prop :=
  ContDiffAt ℝ k (fun a => m a.1 a.2) (z, p) ∧
  ‖fderiv ℝ (m z) p - .id ℝ _‖ ≤ 1/2

lemma diff_of_cd (hk : 1 ≤ k) (hc : ContDiffAt ℝ k (fun a => m a.1 a.2) (z, p)) :
    DifferentiableAt ℝ (m z) p :=
  ((hc.of_le hk).comp p (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt_one

lemma small_of_scale (hk : 1 ≤ k)
    (hs : ∀ᶠ y in 𝓝 z, Homog (m y)) (hr : 0 < r)
    (h : Small m k z (r • p)) :
    Small m k z p := by
  have hc : ContDiffAt ℝ k (fun a => m a.1 a.2) (z, p) := by
    have hd : ContDiffAt ℝ k (fun a => m a.1 (r • a.2)) (z, p) :=
      h.1.comp (f := fun a => (a.1, r • a.2)) (z, p)
        (contDiffAt_fst.prodMk ((contDiffAt_const (c := r)).smul contDiffAt_snd))
    refine (contDiffAt_const (c := r⁻¹) |>.smul hd).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually hs] with a ha
    change m _ _ = r⁻¹ • m a.1 (r • a.2)
    rw [ha _ hr.le, inv_smul_smul₀ hr.ne']
  exact ⟨hc, hs.self_of_nhds.vert hr (diff_of_cd hk hc) (diff_of_cd hk h.1) ▸ h.2⟩

lemma regular_ofMap (hk : 1 ≤ k)
    (hs : ∀ᶠ y in 𝓝 z, Homog (m y))
    (hb : ∀ᶠ y in 𝓝 z, ∀ p : V 3, p ≠ 0 → Small m k y p) :
    (ofMap m).Regular k z := by
  refine regular_of_fwd hk ?_ (hb.mono fun y hy p hp =>
    ⟨(hy p hp).1, invertible_of_close (hy p hp).2⟩)
  filter_upwards [hs, hb] with y hs hb
  exact fiber_ofMap hs (bijective_of_close hs (fun p hp => diff_of_cd hk (hb p hp).1)
    (fun p hp => (hb p hp).2))

lemma regular_ofMap_sphere (hk : 1 ≤ k)
    (hs : ∀ᶠ y in 𝓝 z, Homog (m y))
    (hb : ∀ᶠ y in 𝓝 z, ∀ p ∈ Metric.sphere 0 1, Small m k y p) :
    (ofMap m).Regular k z := by
  refine regular_ofMap hk hs ?_
  filter_upwards [eventually_eventually_nhds.mpr hs, hb] with y hs hb p hp
  have hn := norm_pos_iff.mpr hp
  exact small_of_scale hk hs (inv_pos.mpr hn) (hb _ (by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']))

/-- Local conditions for constructing corrections close to identity. -/
structure Near (l : Filter ι) (mi : ι → V 4 → V 3 → V 3) (k : ℕ∞ω) (z : V 4) : Prop where
  homog : ∀ᶠ y in l ×ˢ 𝓝 z, Homog (mi y.1 y.2)
  cd : ∀ p : V 3, p ≠ 0 → ∀ᶠ y in l ×ˢ 𝓝 (z, p),
    ContDiffAt ℝ k (fun a => mi y.1 a.1 a.2) y.2
  vert : ∀ p : V 3, p ≠ 0 →
    Tendsto (fun y => fderiv ℝ (mi y.1 y.2.1) y.2.2) (l ×ˢ 𝓝 (z, p)) (𝓝 (.id ℝ _))

variable {mi : ι → V 4 → V 3 → V 3}

lemma Near.eventually_regular (h : Near l mi k z) (hk : 1 ≤ k) :
    ∀ᶠ y in l ×ˢ 𝓝 z, (ofMap (mi y.1)).Regular k y.2 := by
  have hsmall : ∀ᶠ y in l ×ˢ 𝓝 z, ∀ p ∈ Metric.sphere 0 1, Small (mi y.1) k y.2 p := by
    refine (isCompact_sphere _ _).eventually_all fun p hp => ?_
    have hn : p ≠ 0 := by rintro rfl; simp at hp
    have ht : ∀ᶠ y in l ×ˢ 𝓝 (z, p), Small (mi y.1) k y.2.1 y.2.2 :=
      (h.cd p hn).and (((h.vert p hn).eventually (Metric.closedBall_mem_nhds _
        (by norm_num : (0:ℝ) < 1/2))).mono fun _ ha => by rwa [← dist_eq_norm])
    exact ((tendsto_fst.comp tendsto_fst).prodMk
      ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)).eventually ht
  filter_upwards [h.homog.eventually_snd, hsmall.eventually_snd] with y hs hb
  exact regular_ofMap_sphere hk hs hb

end Corr

lemma tendsCorr_of_near {mi : ι → V 4 → V 3 → V 3}
    (hk : 1 ≤ k) (h : ∀ z ∈ U, Corr.Near l mi k z) :
    TendsCorr l (fun i => Corr.ofMap (mi i)) Corr.unit U := by
  refine tendsCorr_of_vert (fun _ _ => Corr.regular_unit ..)
    (fun z hz => ((h z hz).eventually_regular hk).mono fun _ hr => hr.of_le hk) ?_
  intro z hz p hp
  rw [show Corr.unit.fwd z = id from rfl, fderiv_id]
  exact (h z hz).vert p hp

/-! ## Congruence and composition over the base -/

def Corr.Agree (c d : Corr) (z : V 4) : Prop :=
  c.fwd z = d.fwd z ∧ c.bwd z = d.bwd z

lemma Corr.Agree.dress (he : c.Agree d (tx s e.1)) : c.dress s e = d.dress s e :=
  Prod.ext rfl (congrFun he.1 _)

lemma Corr.Agree.undress (he : c.Agree d (tx s e.1)) : c.undress s e = d.undress s e :=
  Prod.ext rfl (congrFun he.2 _)

lemma Corr.Fiber.congr (h : c.Fiber z) (he : c.Agree d z) : d.Fiber z where
  left := by rw [← he.1, ← he.2]; exact h.left
  right := by rw [← he.1, ← he.2]; exact h.right
  smul hr := by rw [← he.1]; exact h.smul hr

lemma Corr.Regular.congr (h : c.Regular k z)
    (he : ∀ᶠ y in 𝓝 z, c.Agree d y) : d.Regular k z := by
  filter_upwards [h, eventually_eventually_nhds.mpr he] with y hy he
  refine ⟨hy.1.congr he.self_of_nhds, fun p hp => ?_⟩
  have he' : ∀ᶠ w in 𝓝 (y, p), c.Agree d w.1 := continuous_fst.continuousAt.eventually he
  exact ⟨(hy.2 p hp).1.congr_of_eventuallyEq (he'.mono fun _ he => congrFun he.1.symm _),
    (hy.2 p hp).2.congr_of_eventuallyEq (he'.mono fun _ he => congrFun he.2.symm _)⟩

lemma TendsCorr.congr_local (h : TendsCorr l ci c U)
    (he : ∀ z ∈ U, ∀ᶠ y in 𝓝 z, c.Agree d y)
    (hi : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, (ci y.1).Agree (di y.1) y.2) :
    TendsCorr l di d U := by
  refine tendsCorr_of_vert (fun z hz => (h.regular z hz).congr (he z hz)) ?_ ?_
  · intro z hz
    filter_upwards [h.eventually_regular z hz, (hi z hz).eventually_snd] with _ hr he
    exact hr.congr he
  · intro z hz p hp
    rw [← (he z hz).self_of_nhds.1]
    refine (h.vert z hz p hp).congr' ?_
    filter_upwards [(tendsto_fst.prodMk tendsto_snd.fst_nhds).eventually (hi z hz)] with _ he
    rw [he.1]

variable {f : V 4 → V 4}

/-- A correction composed with a base map. -/
def Corr.over (c : Corr) (f : V 4 → V 4) : Corr :=
  ⟨c.fwd ∘ f, c.bwd ∘ f⟩

lemma Corr.Regular.over (h : c.Regular k (f z))
    (hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ k f y) :
    (c.over f).Regular k z := by
  filter_upwards [hf.self_of_nhds.continuousAt.eventually h.eventually, hf] with y hr hc
  refine ⟨⟨hr.fiber.left, hr.fiber.right, hr.fiber.smul⟩, fun p hp => ?_⟩
  have hd := (hc.comp (y, p) contDiffAt_fst).prodMk contDiffAt_snd
  exact ⟨(hr.cd hp).comp (f := fun a => (f a.1, a.2)) (y, p) hd,
    (hr.cd_bwd hp).comp (f := fun a => (f a.1, a.2)) (y, p) hd⟩

lemma TendsCorr.over (h : TendsCorr l ci c U) {W : Set (V 4)}
    {fi : ι → V 4 → V 4} (hf : TendsCOn 1 l fi f W) (hm : MapsTo f W U) :
    TendsCorr l (fun i => (ci i).over (fi i)) (c.over f) W := by
  refine tendsCorr_of_vertical (fun z hz =>
    (h.regular _ (hm hz)).over ((hf z hz).contDiffAt.eventually (by decide))) ?_ ?_
  · intro z hz
    filter_upwards [(tendsto_fst.prodMk (hf z hz).tendsto).eventually
      (h.eventually_regular _ (hm hz)),
      (hf z hz).eventually_contDiffAt le_rfl (by decide)] with _ hr hc
    exact hr.over (hc.eventually (by decide))
  · intro z hz p hp
    exact (h.vertical (hm hz) hp).reindex (tendsto_fst.prodMk (hf z hz).tendsto)

/-! ## Stronger (C¹) convergence -/

/-- Strong convergence of corrections (including horizontal derivatives). -/
structure TendsCorrOne (l : Filter ι) (ci : ι → Corr) (c : Corr) (U : Set (V 4)) : Prop where
  regular : ∀ z ∈ U, c.Regular 1 z
  eventually_regular : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, (ci y.1).Regular 1 y.2
  full : ∀ z ∈ U, ∀ p : V 3, p ≠ 0 →
    TendsCAt 1 l (fun i a => (ci i).fwd a.1 a.2) (fun a => c.fwd a.1 a.2) (z, p)

lemma tendsCorrOne_self (hr : ∀ z ∈ U, c.Regular 1 z) :
    TendsCorrOne l (fun _ => c) c U where
  regular := hr
  eventually_regular z hz := tendsto_snd.eventually (hr z hz).eventually
  full z hz _ hp := ((hr z hz).cd hp).tendsCAt

namespace TendsCorrOne

lemma corr (h : TendsCorrOne l ci c U) : TendsCorr l ci c U :=
  tendsCorr_of_vert h.regular h.eventually_regular fun z hz p hp =>
    ((h.full z hz p hp).fderiv2 (m := 0) le_rfl).tendsto

lemma symm (h : TendsCorrOne l ci c U) :
    TendsCorrOne l (fun i => (ci i).symm) c.symm U where
  regular z hz := (h.regular z hz).symm
  eventually_regular z hz := (h.eventually_regular z hz).mono fun _ hr => hr.symm
  full z hz p hp := by
    have hr := h.regular z hz
    have hn := hr.fiber.bwd_ne hp
    rw [← hr.fiber.right p]
    refine Corr.inverse_param (h.full z hz _ hn) le_rfl (hr.invertible hn) ?_ ?_
    · exact (continuous_fst.continuousAt.eventually hr.eventually).mono fun _ hr => hr.fiber.left _
    · exact ((tendsto_fst.prodMk tendsto_snd.fst_nhds).eventually
        (h.eventually_regular z hz)).mono fun _ hr => hr.fiber.left _

lemma trans (h : TendsCorrOne l ci c U) (h' : TendsCorrOne l di d U) :
    TendsCorrOne l (fun i => (ci i).trans (di i)) (c.trans d) U where
  regular := (h.corr.trans h'.corr).regular
  eventually_regular := (h.corr.trans h'.corr).eventually_regular
  full z hz p hp :=
    (tendsCAt_fst.prodMk (h.full z hz p hp)).andThen
      (h'.full z hz _ ((h.regular z hz).fiber.ne hp))

lemma dress (h : TendsCorrOne l ci c U) (hz : tx s e.1 ∈ U) (he : e.2 ≠ 0) :
    TendsCAt 1 l (fun i q => (ci i).dress q.1 q.2) (fun q => c.dress q.1 q.2) (s, e) := by
  have hc : ContDiffAt ℝ 1 (fun q => (tx q.1 q.2.1, q.2.2)) (s, e) :=
    (contDiffAt_fst.tx contDiffAt_snd.fst).prodMk contDiffAt_snd.snd
  exact tendsCAt_snd.fst.prodMk (hc.tendsCAt.andThen (h.full _ hz _ he))

lemma undress (h : TendsCorrOne l ci c U) (hz : tx s e.1 ∈ U) (he : e.2 ≠ 0) :
    TendsCAt 1 l (fun i q => (ci i).undress q.1 q.2) (fun q => c.undress q.1 q.2) (s, e) :=
  h.symm.dress hz he

end TendsCorrOne

lemma tendsCorr_self (hr : ∀ z ∈ U, c.Regular 1 z) :
    TendsCorr l (fun _ => c) c U :=
  (tendsCorrOne_self hr).corr

lemma tendsCorrOne_ofMap {mi : ι → V 4 → V 3 → V 3}
    (hs : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, Corr.Homog (mi y.1 y.2))
    (ht : ∀ z ∈ U, ∀ p : V 3, p ≠ 0 →
      TendsCAt 1 l (fun i a => mi i a.1 a.2) Prod.snd (z, p)) :
    TendsCorrOne l (fun i => Corr.ofMap (mi i)) Corr.unit U where
  regular _ _ := Corr.regular_unit ..
  eventually_regular z hz := by
    refine Corr.Near.eventually_regular ⟨hs z hz, fun p hp =>
      (ht z hz p hp).eventually_contDiffAt le_rfl (by decide), ?_⟩ le_rfl
    intro p hp
    rw [← fderiv_id (𝕜 := ℝ) (x := p)]
    exact ((ht z hz p hp).fderiv2 (m := 0) le_rfl).tendsto
  full := ht

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
