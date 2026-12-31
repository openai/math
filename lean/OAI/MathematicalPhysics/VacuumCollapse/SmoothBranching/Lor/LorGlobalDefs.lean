module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManEnds

/-!
# Global causality definitions and limit curve API

As in local causality, paths may have pauses. `Ray` and `Line` here refer only
to inextendibility of the causal path; **no** geodesic, achronality or
maximization condition. We standardize the parameter intervals for
inextendible paths (any other interval with the corresponding endpoint
excluded can be reparametrized).

These notions are used for example in the spacetime-level causal arguments
of section `sec:causal`.

Our Cauchy condition includes acausality, as is appropriate for spacelike
initial hypersurfaces in this paper.

`LimitAPI` abstracts a collection of results in order to use them without
a large import. Main result there: `GoodOn.ray_or_limit`. Its proof and
the provider of `LimitAPI` live in `Lor.Global.Limit`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

open Set Filter
open scoped Topology

section
variable {M : Mfd 4} (g : Lor M)

/-- No (non-constant) causal path between points of S in U, including no
non-constant closed causal loop intersecting S. -/
def Acausal (U S : Set M) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃x⦄, g.Causal U a x → g.Causal U x b → a = x

/-- A future-inextendible causal path in U. -/
@[mk_iff ray_iff]
structure Ray (U : Set M) (p : ℝ → M) : Prop where
  causalOn : g.CausalOn p (Ici 0)
  mapsTo : MapsTo p (Ici 0) U
  future : ∀ x ∈ U, ¬ Tendsto p atTop (𝓝 x)

/-- A past- and future-inextendible causal path in U. -/
@[mk_iff line_iff]
structure Line (U : Set M) (p : ℝ → M) : Prop where
  causalOn : g.CausalOn p univ
  mem : ∀ t, p t ∈ U
  future : ∀ x ∈ U, ¬ Tendsto p atTop (𝓝 x)
  past : ∀ x ∈ U, ¬ Tendsto p atBot (𝓝 x)

/-- An (acausal) Cauchy set. -/
@[mk_iff cauchy_def]
structure Cauchy (U S : Set M) : Prop where
  subset : S ⊆ U
  acausal : g.Acausal U S
  meets : ∀ ⦃p⦄, g.Line U p → ∃ t, p t ∈ S

/-- Strong causality at x in U. -/
def StrongAt (U : Set M) (x : M) : Prop :=
  ∀ V ∈ 𝓝 x, ∃ W ∈ 𝓝 x, ∀ ⦃a⦄, a ∈ W → ∀ ⦃b⦄, b ∈ W →
    ∀ ⦃z⦄, g.Causal U a z → g.Causal U z b → z ∈ V

def StronglyCausal (U : Set M) : Prop :=
  ∀ ⦃x⦄, x ∈ U → g.StrongAt U x

def future (U S : Set M) : Set M := {y | ∃ x ∈ S, g.Causal U x y}

def past (U S : Set M) : Set M := {x | ∃ y ∈ S, g.Causal U x y}

def chronFuture (U S : Set M) : Set M := {y | ∃ x ∈ S, g.Chron U x y}

def chronPast (U S : Set M) : Set M := {x | ∃ y ∈ S, g.Chron U x y}

/-- Past set for the *causal* relation (relative to U). -/
def PastSet (U S : Set M) : Prop :=
  ∀ ⦃x y⦄, g.Causal U x y → y ∈ S → x ∈ S

/-- Global hyperbolicity: strong causality and compactness for causal diamonds
(in the compact-end-sets form). -/
@[mk_iff gh_iff]
structure GH (U : Set M) : Prop where
  strong : g.StronglyCausal U
  diamond : ∀ ⦃K L : Set M⦄, IsCompact K → K ⊆ U → IsCompact L → L ⊆ U →
    IsCompact (g.future U K ∩ g.past U L)

/-! ## Basic lemmas -/

variable {g} {U V : Set M} {p : ℝ → M} {x y : M} {a b : ℝ}

lemma Ray.zero_mem (hp : g.Ray U p) : p 0 ∈ U :=
  hp.mapsTo self_mem_Ici

lemma Ray.causal (hp : g.Ray U p) (ha : 0 ≤ a) (hab : a ≤ b) : g.Causal U (p a) (p b) := by
  have sub : Icc a b ⊆ Ici 0 := fun _ ht => ha.trans ht.1
  exact (hp.causalOn.mono sub).causal hab (hp.mapsTo.mono_left sub)

lemma Line.continuous (hp : g.Line U p) : Continuous p :=
  continuousOn_univ.mp hp.causalOn.continuousOn

lemma Line.causal (hp : g.Line U p) (hab : a ≤ b) : g.Causal U (p a) (p b) :=
  (hp.causalOn.mono (subset_univ _)).causal hab fun _ _ => hp.mem _

lemma Line.ray (hp : g.Line U p) : g.Ray U p :=
  ⟨hp.causalOn.mono (subset_univ _), fun _ _ => hp.mem _, hp.future⟩

lemma Ray.mono (hp : g.Ray U p) (h : V ⊆ U) (hm : MapsTo p (Ici 0) V) : g.Ray V p :=
  ⟨hp.causalOn, hm, fun x hx => hp.future x (h hx)⟩

lemma Ray.of_closed (hp : g.Ray U p) (h : U ⊆ V) (hc : closure U ∩ V ⊆ U) : g.Ray V p := by
  refine ⟨hp.causalOn, hp.mapsTo.mono_right h, fun x hx ht => hp.future x (hc ⟨?_, hx⟩) ht⟩
  exact isClosed_closure.mem_of_tendsto ht ((eventually_ge_atTop 0).mono fun _ hs =>
    subset_closure (hp.mapsTo hs))

lemma Line.mono (hp : g.Line U p) (h : V ⊆ U) (hm : ∀ t, p t ∈ V) : g.Line V p :=
  ⟨hp.causalOn, hm, fun x hx => hp.future x (h hx), fun x hx => hp.past x (h hx)⟩

lemma Ray.shift (hp : g.Ray U p) (ha : 0 ≤ a) : g.Ray U (fun t => p (t + a)) := by
  have hm : MapsTo (· + a) (Ici 0) (Ici 0) := fun _ ht => add_nonneg ht ha
  refine ⟨hp.causalOn.reparam hm (continuousOn_id.add continuousOn_const)
    (fun _ _ _ _ h => add_le_add_left h _), hp.mapsTo.comp hm, ?_⟩
  intro x hx ht
  rw [← Function.comp_def, ← tendsto_map'_iff, map_add_atTop_eq] at ht
  exact hp.future _ hx ht

lemma Line.shift (hp : g.Line U p) (a : ℝ) : g.Line U (fun t => p (t + a)) := by
  refine ⟨hp.causalOn.reparam (mapsTo_univ ..) (continuousOn_id.add continuousOn_const)
    (fun _ _ _ _ h => add_le_add_left h _), fun _ => hp.mem _, ?_, ?_⟩
  · intro x hx ht
    rw [← Function.comp_def, ← tendsto_map'_iff, map_add_atTop_eq] at ht
    exact hp.future _ hx ht
  · intro x hx ht
    rw [← Function.comp_def, ← tendsto_map'_iff, show map (· + a) atBot = atBot from
      (OrderIso.addRight a).map_atBot] at ht
    exact hp.past _ hx ht

lemma StrongAt.mono (hs : g.StrongAt U x) (h : V ⊆ U) : g.StrongAt V x := by
  intro W hw
  obtain ⟨S, hs, he⟩ := hs W hw
  exact ⟨S, hs, fun _ ha _ hb _ ha' hb' => he ha hb (ha'.mono h) (hb'.mono h)⟩

lemma StronglyCausal.mono (hs : g.StronglyCausal U) (h : V ⊆ U) : g.StronglyCausal V :=
  fun _ hx => (hs (h hx)).mono h

lemma StrongAt.antisymm (hs : g.StrongAt U x) (hxy : g.Causal U x y) (hyx : g.Causal U y x) :
    x = y := by
  by_contra hne
  obtain ⟨S, hs, he⟩ := hs _ (isOpen_compl_singleton.mem_nhds hne)
  exact (he (mem_of_mem_nhds hs) (mem_of_mem_nhds hs) hxy hyx) rfl

lemma StronglyCausal.antisymm (hs : g.StronglyCausal U) (hxy : g.Causal U x y)
    (hyx : g.Causal U y x) : x = y :=
  (hs hxy.left_mem).antisymm hxy hyx

variable {h : Lor M}

lemma SameCones.acausal (k : g.SameCones h) : g.Acausal = h.Acausal := by
  unfold Acausal
  rw [k.causal_rel]

lemma SameCones.pastSet (k : g.SameCones h) : g.PastSet = h.PastSet := by
  unfold PastSet
  rw [k.causal_rel]

lemma SameCones.future (k : g.SameCones h) : g.future = h.future := by
  unfold Lor.future
  rw [k.causal_rel]

lemma SameCones.past (k : g.SameCones h) : g.past = h.past := by
  unfold Lor.past
  rw [k.causal_rel]

lemma SameCones.chronFuture (k : g.SameCones h) : g.chronFuture = h.chronFuture := by
  unfold Lor.chronFuture
  rw [k.chron]

lemma SameCones.chronPast (k : g.SameCones h) : g.chronPast = h.chronPast := by
  unfold Lor.chronPast
  rw [k.chron]

lemma SameCones.strongAt (k : g.SameCones h) : g.StrongAt = h.StrongAt := by
  unfold StrongAt
  rw [k.causal_rel]

lemma SameCones.stronglyCausal (k : g.SameCones h) : g.StronglyCausal = h.StronglyCausal := by
  unfold StronglyCausal
  rw [k.strongAt]

lemma SameCones.ray (k : g.SameCones h) : g.Ray = h.Ray := by
  ext
  rw [ray_iff, ray_iff, k.causalOn]

lemma SameCones.line (k : g.SameCones h) : g.Line = h.Line := by
  ext
  rw [line_iff, line_iff, k.causalOn]

lemma SameCones.cauchy (k : g.SameCones h) : g.Cauchy = h.Cauchy := by
  ext
  rw [cauchy_def, cauchy_def, k.acausal, k.line]

lemma SameCones.gh (k : g.SameCones h) : g.GH = h.GH := by
  ext
  rw [gh_iff, gh_iff, k.stronglyCausal, k.future, k.past]

end

/-! ## Limit curve theory -/

/-- Limit curve theorem and supporting results. -/
class LimitAPI : Prop where
  reverse_line {M : Mfd 4} {g : Lor M} {U : Set M} {p : ℝ → M} :
    g.Line U p → g.reverse.Line U (fun t => p (-t))
  reverse_strongAt {M : Mfd 4} {g : Lor M} {U : Set M} {x : M} :
    g.StrongAt U x → g.reverse.StrongAt U x
  causal_upper {M : Mfd 4} {g : Lor M} {U : Set M} {p : ℝ → M} {I : Set ℝ} {x : M} {a : ℝ} :
    g.CausalOn p I → I.OrdConnected → MapsTo p I U → a ∈ I →
    Tendsto p (upperEnd I) (𝓝 x) → x ∈ U → g.Causal U (p a) x
  causal_lower {M : Mfd 4} {g : Lor M} {U : Set M} {p : ℝ → M} {I : Set ℝ} {x : M} {a : ℝ} :
    g.CausalOn p I → I.OrdConnected → MapsTo p I U → a ∈ I →
    Tendsto p (lowerEnd I) (𝓝 x) → x ∈ U → g.Causal U x (p a)
  reparam_ray {M : Mfd 4} {g : Lor M} {U : Set M} {p : ℝ → M} {I : Set ℝ} {a : ℝ} :
    g.CausalOn p I → I.OrdConnected → MapsTo p I U → a ∈ I →
    (∀ x ∈ U, ¬ Tendsto p (upperEnd I) (𝓝 x)) →
    ∃ f, g.Ray U (p ∘ f) ∧ f 0 = a ∧ f '' Ici 0 = I ∩ Ici a ∧
      ContinuousOn f (Ici 0) ∧ StrictMonoOn f (Ici 0)
  reparam_line {M : Mfd 4} {g : Lor M} {U : Set M} {p : ℝ → M} {I : Set ℝ} {a : ℝ} :
    g.CausalOn p I → I.OrdConnected → MapsTo p I U → a ∈ I →
    (∀ x ∈ U, ¬ Tendsto p (upperEnd I) (𝓝 x)) →
    (∀ x ∈ U, ¬ Tendsto p (lowerEnd I) (𝓝 x)) →
    ∃ f, g.Line U (p ∘ f) ∧ f 0 = a ∧ range f = I ∧ Continuous f ∧ StrictMono f
  restrict_line {M : Mfd 4} {g : Lor M} {U V : Set M} {p : ℝ → M} {a : ℝ} :
    g.Line V p → U ⊆ V → (∀ x ∈ U, U ∈ 𝓝[V] x) → p a ∈ U →
    ∃ f, g.Line U (p ∘ f) ∧ f 0 = a ∧ Continuous f ∧ StrictMono f
  prepend {M : Mfd 4} {g : Lor M} {U : Set M} {p q : ℝ → M} {a : ℝ} :
    g.Ray U p → 0 ≤ a → g.CausalOn q (Icc 0 a) → MapsTo q (Icc 0 a) U → q a = p 0 →
    ∃ r, g.Ray U r ∧ EqOn r q (Icc 0 a) ∧ EqOn r (fun t => p (t - a)) (Ici a)
  glue {M : Mfd 4} {g : Lor M} {U : Set M} {p q : ℝ → M} :
    g.Ray U p → g.reverse.Ray U q → p 0 = q 0 →
    ∃ r, g.Line U r ∧ EqOn r p (Ici 0) ∧ EqOn r (fun t => q (-t)) (Iic 0)
  exists_timelike_line {M : Mfd 4} {g : Lor M} {U : Set M} {x : M} :
    g.GoodOn U → IsOpen U → x ∈ U →
    ∃ p, g.Line U p ∧ p 0 = x ∧ g.TimelikeOn p univ
  extend {M : Mfd 4} {g : Lor M} {U : Set M} {p : ℝ → M} :
    g.Ray U p → g.GoodOn U → IsOpen U →
    ∃ q, g.Line U q ∧ EqOn q p (Ici 0)
  tendsto_upper {M : Mfd 4} {g : Lor M} {U K : Set M} {p : ℝ → M} {I : Set ℝ} :
    g.StronglyCausal U → g.CausalOn p I → I.OrdConnected → MapsTo p I U →
    IsCompact K → K ⊆ U → (∃ᶠ t in upperEnd I, p t ∈ K) →
    ∃ x ∈ K, Tendsto p (upperEnd I) (𝓝 x)
  tendsto_lower {M : Mfd 4} {g : Lor M} {U K : Set M} {p : ℝ → M} {I : Set ℝ} :
    g.StronglyCausal U → g.CausalOn p I → I.OrdConnected → MapsTo p I U →
    IsCompact K → K ⊆ U → (∃ᶠ t in lowerEnd I, p t ∈ K) →
    ∃ x ∈ K, Tendsto p (lowerEnd I) (𝓝 x)
  exists_compact_temporal {M : Mfd 4} {g : Lor M} {U V : Set M} {x : M} :
    g.GoodOn U → IsLocallyClosed U → x ∈ U → V ∈ 𝓝[U] x →
    ∃ K ∈ 𝓝[U] x, IsCompact K ∧ K ⊆ U ∧ K ⊆ V ∧ ∃ τ, g.TemporalOn τ K
  /-- Temporal control of short causal curves near a point. -/
  control {M : Mfd 4} {g : Lor M} {U V : Set M} {τ : M → ℝ} {x : M} :
    g.TemporalOn τ U → g.GoodOn U → x ∈ U → V ∈ 𝓝 x →
    ∃ W ∈ 𝓝 x, ∃ c > τ x, ∀ ⦃a b⦄, a ∈ W → g.Causal U a b → τ b < c → b ∈ V
  stronglyCausal {M : Mfd 4} {g : Lor M} {U : Set M} {τ : M → ℝ} :
    g.TemporalOn τ U → g.GoodOn U → g.StronglyCausal U
  /-- Factorization of a causal path through a temporal function. -/
  reparam {M : Mfd 4} {g : Lor M} {U : Set M} {τ : M → ℝ} {p : ℝ → M} {I : Set ℝ} :
    g.TemporalOn τ U → g.GoodOn U → g.CausalOn p I → I.OrdConnected → MapsTo p I U →
    ∃ q, g.CausalOn q ((τ ∘ p) '' I) ∧ ∀ t ∈ I, q (τ (p t)) = p t
  /-- The limit curve theorem, one-sided, in a form speaking only of the causal
  relation rather than curve convergence. If the starting points of a family of
  causal curves converge to x, then there is a ray from x, or their endpoints
  converge to a point in the causal future of x. Here convergence throughout
  is taken along an ultrafilter. -/
  ray_or_limit {M : Mfd 4} {g : Lor M} {U : Set M} {ι : Type} {p q : ι → M} {x : M}
      {l : Ultrafilter ι} :
    g.GoodOn U → IsLocallyClosed U → x ∈ U → Tendsto p l (𝓝 x) →
    (∀ᶠ i in l, g.Causal U (p i) (q i)) →
    (∃ r, g.Ray U r ∧ r 0 = x) ∨ ∃ y, Tendsto q l (𝓝 y) ∧ g.Causal U x y
  strongAt_of_no_ray {M : Mfd 4} {g : Lor M} {U : Set M} {x : M} :
    g.GoodOn U → IsLocallyClosed U → x ∈ U → (∀ r, g.Ray U r → r 0 ≠ x) → g.StrongAt U x

namespace CausalOn
export LimitAPI (causal_upper causal_lower reparam_ray reparam_line)
end CausalOn
namespace Line
export LimitAPI (restrict_line)
end Line
namespace Ray
export LimitAPI (prepend glue extend)
end Ray
namespace StronglyCausal
export LimitAPI (tendsto_upper tendsto_lower)
end StronglyCausal
namespace TemporalOn
export LimitAPI (stronglyCausal reparam control)
end TemporalOn
namespace GoodOn
export LimitAPI (exists_timelike_line exists_compact_temporal ray_or_limit strongAt_of_no_ray)
end GoodOn

alias Line.reverse := LimitAPI.reverse_line
alias StrongAt.reverse := LimitAPI.reverse_strongAt

variable {M : Mfd 4} {g : Lor M} {U K : Set M} {x : M}
variable [LimitAPI]

lemma StronglyCausal.reverse (hs : g.StronglyCausal U) : g.reverse.StronglyCausal U :=
  fun _ hx => (hs hx).reverse

lemma GoodOn.exists_line (hg : g.GoodOn U) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ p, g.Line U p ∧ p 0 = x := by
  obtain ⟨p, hp, e, _⟩ := hg.exists_timelike_line ho hx
  exact ⟨p, hp, e⟩

lemma GoodOn.exists_ray (hg : g.GoodOn U) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ p, g.Ray U p ∧ p 0 = x := by
  obtain ⟨p, hp, e⟩ := hg.exists_line ho hx
  exact ⟨p, hp.ray, e⟩

lemma Ray.prepend_causal {p : ℝ → M} (hp : g.Ray U p) (h : g.Causal U x (p 0)) :
    ∃ r, g.Ray U r ∧ r 0 = x ∧ EqOn r (fun t => p (t - 1)) (Ici 1) := by
  obtain ⟨q, hq, hm, rfl, e⟩ := h
  obtain ⟨r, hr, e₁, e₂⟩ := hp.prepend zero_le_one hq hm e
  exact ⟨r, hr, e₁ (left_mem_Icc.mpr zero_le_one), e₂⟩

lemma Ray.escapes {p : ℝ → M} (hp : g.Ray U p) (hs : g.StronglyCausal U)
    (hK : IsCompact K) (hKU : K ⊆ U) : ∀ᶠ t in atTop, p t ∉ K := by
  by_contra! hf
  rw [← upperEnd_Ici (0 : ℝ)] at hf
  obtain ⟨x, hx, ht⟩ := hs.tendsto_upper hp.causalOn ordConnected_Ici hp.mapsTo hK hKU hf
  rw [upperEnd_Ici] at ht
  exact hp.future _ (hKU hx) ht

lemma StronglyCausal.not_ray {p : ℝ → M} (hs : g.StronglyCausal U) (hc : IsCompact U) :
    ¬ g.Ray U p := by
  intro hp
  obtain ⟨t, ht, hn⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hp.escapes hs hc subset_rfl)).exists
  exact hn (hp.mapsTo ht)

lemma GoodOn.isCompact_causal_of_no_ray (hg : g.GoodOn U) (hl : IsLocallyClosed U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hr : ∀ p, g.Ray U p → p 0 ∉ K) :
    IsCompact {z : M × M | z.1 ∈ K ∧ g.Causal U z.1 z.2} := by
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro l hz
  change ∀ᶠ z : M × M in l, z.1 ∈ K ∧ g.Causal U z.1 z.2 at hz
  obtain ⟨x, hx, hlim⟩ := hK.ultrafilter_le_nhds' (l.map Prod.fst) (hz.mono fun _ h => h.1)
  change Tendsto Prod.fst (l : Filter (M × M)) (𝓝 x) at hlim
  rcases hg.ray_or_limit hl (hKU hx) hlim (q := Prod.snd) (hz.mono fun _ h => h.2)
    with ⟨p, hp, rfl⟩ | ⟨y, hy, hxy⟩
  · exact (hr _ hp hx).elim
  · exact ⟨(x, y), ⟨hx, hxy⟩, tendsto_id'.mp (hlim.prodMk_nhds hy)⟩

lemma GoodOn.isCompact_future_of_no_ray (hg : g.GoodOn U) (hl : IsLocallyClosed U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hr : ∀ p, g.Ray U p → p 0 ∉ K) :
    IsCompact (g.future U K) := by
  convert (hg.isCompact_causal_of_no_ray hl hK hKU hr).image continuous_snd using 1
  ext y
  exact ⟨fun ⟨x, h⟩ => ⟨(x, y), h, rfl⟩, by rintro ⟨z, h, rfl⟩; exact ⟨_, h⟩⟩

lemma StronglyCausal.isCompact_causal (hs : g.StronglyCausal U) (hg : g.GoodOn U)
    (hc : IsCompact U) : IsCompact {z : M × M | g.Causal U z.1 z.2} := by
  convert hg.isCompact_causal_of_no_ray hc.isClosed.isLocallyClosed hc subset_rfl
    (fun _ hp => (hs.not_ray hc hp).elim) using 1
  exact Set.ext fun _ => ⟨fun h => ⟨h.left_mem, h⟩, And.right⟩

lemma StronglyCausal.isClosed_causal (hs : g.StronglyCausal U) (hg : g.GoodOn U)
    (hc : IsCompact U) : IsClosed {z : M × M | g.Causal U z.1 z.2} :=
  (hs.isCompact_causal hg hc).isClosed

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
