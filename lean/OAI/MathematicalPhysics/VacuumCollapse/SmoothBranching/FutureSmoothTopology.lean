module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Convergence by compact tests

On open sets in (locally compact) normed spaces, `TendsCOn` at smooth limits
is just convergence in a topology on raw functions. Since regularity is
itself local in this notion of convergence, we generate the topology not
only by jet observables but also by regularity tests on compact sets.

This gives:
* `Future.cSmooth`: a target filter for smooth convergence (also handy
  to vary a smooth function universally);
* `TendsCOn.bind`, `TendsCOn.curry`: iterated-limit rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Filter Set
open scoped Topology ContDiff

namespace Future

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Subbasic opens for the local `C^n` topology on raw functions. -/
inductive SmoothTest (n : ℕ∞ω) (Ω : Set E) : Set (E → F) → Prop
  | reg {k : ℕ∞ω} {K : Set E} :
      k ≤ n → k ≠ ∞ → IsCompact K → K ⊆ Ω →
      SmoothTest n Ω {f | ∀ x ∈ K, ContDiffAt ℝ k f x}
  | jet {k : ℕ} {K : Set E} {U : Set (E [×k]→L[ℝ] F)} :
      k ≤ n → IsCompact K → K ⊆ Ω → IsOpen U →
      SmoothTest n Ω {f | ∀ x ∈ K, iteratedFDeriv ℝ k f x ∈ U}

/-- A filter testing smooth convergence to a smooth limit on `Ω`. -/
def cSmooth (n : ℕ∞ω) (Ω : Set E) (f : E → F) : Filter (E → F) :=
  @nhds _ (.generateFrom (SmoothTest n Ω)) f

variable {n : ℕ∞ω} {Ω : Set E} {g : E → F} {ι κ : Type*} {l : Filter ι}
  {f : ι → E → F}

instance : (cSmooth n Ω g).NeBot :=
  @nhds_neBot _ (.generateFrom (SmoothTest n Ω)) _

lemma pure_le_cSmooth : pure g ≤ cSmooth n Ω g :=
  @pure_le_nhds _ (.generateFrom (SmoothTest n Ω)) _

private lemma compact_aux {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {p : ι → X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, p z.1 z.2) :
    ∀ᶠ i in l, ∀ x ∈ K, p i x := by
  have he : ∀ᶠ z in l ×ˢ 𝓝ˢ K, p z.1 z.2 := hK.mem_prod_nhdsSet_of_forall h
  exact he.curry.mono fun _ h => h.self_of_nhdsSet

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCOn.tendsto_cSmooth (h : TendsCOn n l f g Ω) :
    Tendsto f l (cSmooth n Ω g) := by
  refine TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr ?_
  intro s hs hg
  cases hs with
  | reg hk hfin hK hKΩ =>
    exact compact_aux hK fun x hx =>
      (h x (hKΩ hx)).eventually_contDiffAt hk hfin
  | jet hk hK hKΩ hU =>
    exact compact_aux hK fun x hx =>
      (h x (hKΩ hx)).tendsto_jet _ hk (hU.mem_nhds (hg x hx))

variable [LocallyCompactSpace E]

lemma tendsto_cSmooth (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ n g Ω) :
    Tendsto f l (cSmooth n Ω g) ↔ TendsCOn n l f g Ω := by
  refine ⟨fun h => ?_, TendsCOn.tendsto_cSmooth⟩
  replace h := TopologicalSpace.tendsto_nhds_generateFrom_iff.mp h
  intro x hx
  have hc := hg.contDiffAt (hΩ.mem_nhds hx)
  refine ⟨hc, ?_, ?_⟩
  · intro k hk hfin
    obtain ⟨K, hKx, hKΩ, hK⟩ := local_compact_nhds (hΩ.mem_nhds hx)
    have he : ∀ᶠ i in l, ∀ y ∈ K, ContDiffAt ℝ k (f i) y :=
      h _ (SmoothTest.reg hk hfin hK hKΩ) fun _ hy =>
        (hg.contDiffAt (hΩ.mem_nhds (hKΩ hy))).of_le hk
    filter_upwards [tendsto_fst.eventually he,
      tendsto_snd.eventually (eventually_mem_set.mpr hKx)] with z hz hzy
    exact hz _ hzy
  · intro k hk
    refine tendsto_nhds.mpr ?_
    intro U hU hUg
    have hj := hc.continuousAt_iteratedFDeriv hk
    obtain ⟨K, hKx, hsub, hK⟩ := local_compact_nhds
      (inter_mem (hΩ.mem_nhds hx) (hj (hU.mem_nhds hUg)))
    have he : ∀ᶠ i in l, ∀ y ∈ K, iteratedFDeriv ℝ k (f i) y ∈ U :=
      h _ (SmoothTest.jet hk hK (hsub.trans inter_subset_left) hU) fun _ hy =>
        (hsub hy).2
    filter_upwards [tendsto_fst.eventually he,
      tendsto_snd.eventually (eventually_mem_set.mpr hKx)] with z hz hzy
    exact hz _ hzy

lemma Extensions.Filter.Tendsto.bind_nhds {X : Type*} [TopologicalSpace X] {x : X}
    {m : ι → Filter κ} {a : κ → X} {b : ι → X}
    (hb : Tendsto b l (𝓝 x))
    (ha : ∀ᶠ i in l, Tendsto a (m i) (𝓝 (b i))) :
    Tendsto a (l.bind m) (𝓝 x) := by
  intro s hs
  have h : ∀ᶠ i in l, s ∈ 𝓝 (b i) := hb.eventually (eventually_eventually_nhds.mpr hs)
  exact eventually_bind.mpr ((ha.and h).mono fun _ hi => hi.1 hi.2)

open Future.Extensions

lemma Extensions.Filter.Tendsto.curry_nhds {X : Type*} [TopologicalSpace X] {x : X}
    {m : Filter κ} {a : ι × κ → X} {b : ι → X}
    (hb : Tendsto b l (𝓝 x))
    (ha : ∀ᶠ i in l, Tendsto (fun j => a (i, j)) m (𝓝 (b i))) :
    Tendsto a (l.curry m) (𝓝 x) :=
  hb.bind_nhds (ha.mono fun _ hi => tendsto_map'_iff.mpr hi)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCOn.bind (hΩ : IsOpen Ω) {m : ι → Filter κ} {a : κ → E → F}
    (hf : TendsCOn n l f g Ω)
    (ha : ∀ᶠ i in l, TendsCOn n (m i) a (f i) Ω) :
    TendsCOn n (l.bind m) a g Ω := by
  refine (tendsto_cSmooth hΩ fun x hx => (hf x hx).contDiffAt.contDiffWithinAt).mp ?_
  let : TopologicalSpace (E → F) := .generateFrom (SmoothTest n Ω)
  exact hf.tendsto_cSmooth.bind_nhds (ha.mono fun _ hi => hi.tendsto_cSmooth)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCOn.curry (hΩ : IsOpen Ω) {m : Filter κ}
    {a : ι × κ → E → F}
    (hf : TendsCOn n l f g Ω)
    (ha : ∀ᶠ i in l, TendsCOn n m (fun j => a (i, j)) (f i) Ω) :
    TendsCOn n (l.curry m) a g Ω := by
  refine (tendsto_cSmooth hΩ fun x hx => (hf x hx).contDiffAt.contDiffWithinAt).mp ?_
  let : TopologicalSpace (E → F) := .generateFrom (SmoothTest n Ω)
  exact hf.tendsto_cSmooth.curry_nhds (ha.mono fun _ hi => hi.tendsto_cSmooth)

end Future

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
