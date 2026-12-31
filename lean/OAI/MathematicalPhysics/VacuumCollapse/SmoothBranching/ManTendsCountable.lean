module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Coarsening to countably generated filters

For using continuity lemmas stated for countably generated filters
(e.g., lemmas proved using saturation) on other filters such as the
ultrafilter. For instance if `ht` is `TendsCOn`, `hv` is `Tendsto`,
`he` is `Eventually`, one can write

    obtain ⟨L, _, hle, ht', hv', he'⟩ :=
      (ht.coarsen.and (hv.coarsen.and he.coarsen)).exists

and work over `L`. Then use `filter_mono hle` on the result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section

open Filter Set Topology
open scoped ContDiff

variable {ι : Type*}

/-- The property is satisfied on a coarser countably generated filter,
and then also on any finer filter. -/
def Coarsens (l : Filter ι) (P : Filter ι → Prop) : Prop :=
  ∃ L : Filter ι, L.IsCountablyGenerated ∧ l ≤ L ∧ ∀ L' ≤ L, P L'

variable {l : Filter ι}

namespace Coarsens

variable {P Q : Filter ι → Prop}

lemma «exists» (h : Coarsens l P) :
    ∃ L : Filter ι, L.IsCountablyGenerated ∧ l ≤ L ∧ P L :=
  let ⟨L, hc, hle, hp⟩ := h
  ⟨L, hc, hle, hp _ le_rfl⟩

lemma mono (h : Coarsens l P) (hq : ∀ L, P L → Q L) : Coarsens l Q :=
  let ⟨L, hc, hle, hp⟩ := h
  ⟨L, hc, hle, fun _ hi => hq _ (hp _ hi)⟩

lemma trivial (h : ∀ L, P L) : Coarsens l P :=
  ⟨⊤, inferInstance, le_top, fun _ _ => h _⟩

lemma and (hp : Coarsens l P) (hq : Coarsens l Q) :
    Coarsens l (fun L => P L ∧ Q L) := by
  obtain ⟨L, _, hl, hp⟩ := hp
  obtain ⟨M, _, hm, hq⟩ := hq
  exact ⟨L ⊓ M, inferInstance, le_inf hl hm, fun _ hi =>
    ⟨hp _ (hi.trans inf_le_left), hq _ (hi.trans inf_le_right)⟩⟩

lemma all {α : Sort*} [Countable α] {p : Filter ι → α → Prop}
    (h : ∀ a, Coarsens l (fun L => p L a)) :
    Coarsens l (fun L => ∀ a, p L a) := by
  choose L hc hl hp using h
  exact ⟨⨅ a, L a, inferInstance, le_iInf hl, fun _ hi a =>
    hp a _ (hi.trans (iInf_le _ a))⟩

end Coarsens

lemma Extensions.Filter.Eventually.coarsen {p : ι → Prop} (h : ∀ᶠ i in l, p i) :
    Coarsens l (fun L => ∀ᶠ i in L, p i) :=
  ⟨𝓟 _, inferInstance, le_principal_iff.mpr h, fun _ => le_principal_iff.mp⟩

lemma Extensions.Filter.Tendsto.coarsen {α : Type*} {f : ι → α} {k : Filter α}
    [k.IsCountablyGenerated] (h : Tendsto f l k) :
    Coarsens l (fun L => Tendsto f L k) :=
  ⟨comap f k, inferInstance, map_le_iff_le_comap.mp h, fun _ => map_le_iff_le_comap.mpr⟩

open Extensions

lemma Extensions.Filter.Eventually.coarsen_left {α : Type*} {k : Filter α} {p : ι × α → Prop}
    (h : ∀ᶠ i in l ×ˢ k, p i) :
    Coarsens l (fun L => ∀ᶠ i in L ×ˢ k, p i) := by
  obtain ⟨a, ha, hp⟩ := eventually_prod_iff.mp h
  exact ha.coarsen.mono fun _ ha => eventually_prod_iff.mpr ⟨a, ha, hp⟩

lemma Coarsens.left {α : Type*} {k : Filter α} {P : Filter (ι × α) → Prop}
    (h : Coarsens (l ×ˢ k) P) :
    Coarsens l (fun L => P (L ×ˢ k)) := by
  obtain ⟨f, _, hle, hp⟩ := h
  obtain ⟨v, hv⟩ := f.exists_antitone_basis
  have hf : Coarsens l (fun L => L ×ˢ k ≤ f) := by
    simp only [hv.ge_iff, true_implies] at hle ⊢
    exact Coarsens.all fun n => Filter.Eventually.coarsen_left (hle n)
  exact hf.mono fun _ => hp _

section

variable {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsLindelof s)
include hs

lemma coarsens_jointly_eventually {p : ι × X → Prop}
    (h : ∀ x ∈ s, ∀ᶠ z in l ×ˢ 𝓝 x, p z) :
    Coarsens l (fun L => ∀ x ∈ s, ∀ᶠ z in L ×ˢ 𝓝 x, p z) := by
  simp only [eventually_prod_iff] at h
  choose a ha b hb hp using h
  obtain ⟨t, ht, hsub⟩ := hs.elim_nhds_subcover'
    (fun x hx => interior {y | b x hx y}) (fun x hx => interior_mem_nhds.mpr (hb x hx))
  have := ht.to_subtype
  have ha' : Coarsens l (fun L => ∀ y : t, ∀ᶠ i in L, a y.val y.val.prop i) :=
    Coarsens.all fun y => (ha _ _).coarsen
  refine ha'.mono fun L hL x hx => eventually_prod_iff.mpr ?_
  obtain ⟨y, hy, hz⟩ := mem_iUnion₂.mp (hsub hx)
  exact ⟨_, hL ⟨y, hy⟩, _, mem_interior_iff_mem_nhds.mp hz, hp y y.prop⟩

lemma coarsens_jointly_tendsto {Y : Type*} {f : ι × X → Y} {k : Filter Y}
    [k.IsCountablyGenerated] (h : ∀ x ∈ s, Tendsto f (l ×ˢ 𝓝 x) k) :
    Coarsens l (fun L => ∀ x ∈ s, Tendsto f (L ×ˢ 𝓝 x) k) := by
  obtain ⟨v, hv⟩ := k.exists_antitone_basis
  simp only [hv.tendsto_right_iff, true_implies] at h ⊢
  have h' : Coarsens l (fun L => ∀ n, ∀ x ∈ s, ∀ᶠ z in L ×ˢ 𝓝 x, f z ∈ v n) :=
    Coarsens.all fun n => coarsens_jointly_eventually hs fun x hx => h x hx n
  exact h'.mono fun _ hL x hx n => hL n x hx

lemma coarsens_jointly_varying {Y : Type*} [NormedAddCommGroup Y] {f : ι × X → Y} {g : X → Y}
    (hc : ∀ x ∈ s, ContinuousAt g x) (h : ∀ x ∈ s, Tendsto f (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    Coarsens l (fun L => ∀ x ∈ s, Tendsto f (L ×ˢ 𝓝 x) (𝓝 (g x))) := by
  have hg x (hx : x ∈ s) L : Tendsto (fun z : ι × X => g z.2) (L ×ˢ 𝓝 x) (𝓝 (g x)) :=
    (hc x hx).tendsto.comp tendsto_snd
  have ht x (hx : x ∈ s) := sub_self (g x) ▸ (h x hx).sub (hg x hx l)
  refine (coarsens_jointly_tendsto hs ht).mono fun L hL x hx => ?_
  simpa using (hL x hx).add (hg x hx L)

end

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  {n : ℕ∞ω} {s : Set E} {f : ι → E → F} {g : E → F}

lemma TendsCOn.coarsen_of_lindelof (h : TendsCOn n l f g s) (hs : IsLindelof s) :
    Coarsens l (fun L => TendsCOn n L f g s) := by
  have hc : Coarsens l (fun L => ∀ k : ℕ∞ω, k ≤ n → k ≠ ∞ → ∀ x ∈ s,
      ∀ᶠ z in L ×ˢ 𝓝 x, ContDiffAt ℝ k (f z.1) z.2) := by
    refine Coarsens.all fun k => Coarsens.all fun hk => Coarsens.all fun hne => ?_
    exact coarsens_jointly_eventually hs fun x hx => (h x hx).eventually_contDiffAt hk hne
  have hj : Coarsens l (fun L => ∀ k : ℕ, k ≤ n → ∀ x ∈ s,
      Tendsto (fun z => iteratedFDeriv ℝ k (f z.1) z.2) (L ×ˢ 𝓝 x)
        (𝓝 (iteratedFDeriv ℝ k g x))) := by
    refine Coarsens.all fun k => Coarsens.all fun hk => ?_
    exact coarsens_jointly_varying hs
      (fun x hx => (h x hx).contDiffAt.continuousAt_iteratedFDeriv hk)
      (fun x hx => (h x hx).tendsto_jet k hk)
  exact (hc.and hj).mono fun _ H x hx =>
    ⟨(h x hx).contDiffAt, fun hk hne => H.1 _ hk hne x hx, fun k hk => H.2 k hk x hx⟩

lemma TendsCOn.coarsen [SecondCountableTopology E] (h : TendsCOn n l f g s) :
    Coarsens l (fun L => TendsCOn n L f g s) :=
  h.coarsen_of_lindelof (isLindelof_iff_lindelofSpace.mpr inferInstance)

lemma TendsCAt.coarsen {x : E} (h : TendsCAt n l f g x) :
    Coarsens l (fun L => TendsCAt n L f g x) := by
  have ht : TendsCOn n l f g {x} := by rintro y rfl; exact h
  exact (ht.coarsen_of_lindelof isLindelof_singleton).mono fun _ ht => ht x rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
