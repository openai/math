module

public import OAI.MathematicalPhysics.NewtonianGravity.Wide
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Landing in a set of centers

A compact-local condition on a test family. Equivalently (in regular spaces),
it stays eventually in each neighborhood of some compact subset of the
center set. This subtlety matters for computation! For mere estimates, we
often give conclusions locally at each center; for algorithms on a family
of inputs here, we must have a **single algorithm** handling all of them,
so pointwise local algorithms might need a compactness argument to glue.

Ultrafilter formulation to play well with normalization proofs.
-/

@[expose] public section
open Filter Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

section

variable {ι κ E F : Type} [TopologicalSpace E] [TopologicalSpace F]

/-- Compactly tends into S. -/
def Lands (x : ι → E) (l : Filter ι) (S : Set E) : Prop :=
  ∀ v : Ultrafilter ι, ↑v ≤ l → ∃ a ∈ S, Tendsto x ↑v (𝓝 a)

namespace Lands

variable {l : Filter ι} {u : Filter κ} {S : Set E} {T : Set F}
  {x : ι → E}

theorem of_tendsto {a : E} (hx : Tendsto x l (𝓝 a)) (ha : a ∈ S) :
    Lands x l S :=
  fun _ hv => ⟨_, ha, hx.mono_left hv⟩

theorem of_mem (hs : IsCompact S) (hx : ∀ᶠ i in l, x i ∈ S) :
    Lands x l S :=
  fun v hv => hs.ultrafilter_le_nhds' (v.map x) (hv hx)

theorem mono (h : Lands x l S) {S'} (hs : S ⊆ S') :
    Lands x l S' := by
  intro v hv
  obtain ⟨a, ha, hv'⟩ := h v hv
  exact ⟨_, hs ha, hv'⟩

theorem filter_mono (h : Lands x l S) {l'} (hl : l' ≤ l) :
    Lands x l' S :=
  fun v hv => h v (hv.trans hl)

theorem congr (h : Lands x l S) {x' : ι → E} (he : x =ᶠ[l] x') :
    Lands x' l S := by
  intro v hv
  obtain ⟨a, ha, hx⟩ := h v hv
  exact ⟨_, ha, hx.congr' (he.filter_mono hv)⟩

theorem comp (h : Lands x l S) {p} (hp : Tendsto p u l) :
    Lands (fun b => x (p b)) u S :=
  fun v hv => h (v.map p) (hp.mono_left hv)

theorem map (h : Lands x l S) {f : E → F}
    (hf : ∀ a ∈ S, ContinuousAt f a) (hmap : Set.MapsTo f S T) :
    Lands (fun i => f (x i)) l T := by
  intro v hv
  obtain ⟨a, ha, hx⟩ := h v hv
  exact ⟨_, hmap ha, (hf a ha).tendsto.comp hx⟩

theorem prodMk (h : Lands x l S) {y : ι → F} (hy : Lands y l T) :
    Lands (fun i => (x i, y i)) l (S ×ˢ T) := by
  intro v hv
  obtain ⟨a, ha, hx⟩ := h v hv
  obtain ⟨b, hb, hy⟩ := hy v hv
  exact ⟨(a, b), ⟨ha, hb⟩, hx.prodMk_nhds hy⟩

theorem tendsto_nhdsSet (h : Lands x l S) : Tendsto x l (𝓝ˢ S) := by
  rw [tendsto_iff_ultrafilter]
  intro v hv
  obtain ⟨_, ha, hx⟩ := h v hv
  exact hx.mono_right (nhds_le_nhdsSet ha)

/-- We can shrink to a compact subset: use all the landing points of ultrafilters. -/
theorem compact [RegularSpace E] (h : Lands x l S) :
    ∃ K, IsCompact K ∧ K ⊆ S ∧ Lands x l K := by
  classical
  let U := {v : Ultrafilter ι | ↑v ≤ l}
  let K := {a ∈ S | ∃ v ∈ U, Tendsto x ↑v (𝓝 a)}
  have hk : Lands x l K := by
    intro v hv
    obtain ⟨a, ha, hxa⟩ := h v hv
    exact ⟨a, ⟨ha, v, hv, hxa⟩, hxa⟩
  refine ⟨K, ?_, fun _ ha => ha.1, hk⟩
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro w hw
  have ht : ∀ᶠ b in (w : Filter E), ∃ v ∈ U, Tendsto x ↑v (𝓝 b) :=
    (show ∀ᶠ b in (w : Filter E), b ∈ K from hw).mono fun _ => And.right
  obtain ⟨v, hv⟩ := ht.choice
  have wb : ((w.bind v : Ultrafilter ι) : Filter ι) ≤ l := by
    intro s hs
    exact show ∀ᶠ b in (w : Filter E), s ∈ v b from
      hv.mono fun _ h => h.1 hs
  obtain ⟨a, ha, ht⟩ := hk _ wb
  refine ⟨a, ha, ?_⟩
  intro s hs
  obtain ⟨t, hta, htc, hts⟩ := exists_mem_nhds_isClosed_subset hs
  have he : ∀ᶠ b in (w : Filter E), ∀ᶠ i in (v b : Filter ι), x i ∈ t := ht hta
  exact show ∀ᶠ b in (w : Filter E), b ∈ s from
    (hv.and he).mono fun _ hb => hts (htc.mem_of_tendsto hb.1.2 hb.2)

theorem of_tendsto_nhdsSet (hs : IsCompact S) (hx : Tendsto x l (𝓝ˢ S)) :
    Lands x l S := by
  intro v hv
  by_contra! h
  have hd : Disjoint (↑(v.map x)) (𝓝ˢ S) :=
    hs.disjoint_nhdsSet_right.mpr (fun a ha => Ultrafilter.disjoint_iff_not_le.mpr (h a ha))
  exact Ultrafilter.disjoint_iff_not_le.mp hd (hx.mono_left hv)

theorem iff_compact [RegularSpace E] :
    Lands x l S ↔ ∃ K, IsCompact K ∧ K ⊆ S ∧ Tendsto x l (𝓝ˢ K) := by
  constructor
  · intro h
    obtain ⟨K, hk, hks, hx⟩ := h.compact
    exact ⟨K, hk, hks, hx.tendsto_nhdsSet⟩
  · rintro ⟨_, hk, hks, hx⟩
    exact (of_tendsto_nhdsSet hk hx).mono hks

theorem eventually (h : Lands x l S) {P : E → Prop} (hp : ∀ a ∈ S, ∀ᶠ b in 𝓝 a, P b) :
    ∀ᶠ i in l, P (x i) :=
  h.tendsto_nhdsSet.eventually (mem_nhdsSet_iff_forall.mpr hp)

theorem exists_compact [RegularSpace E] [LocallyCompactSpace E] (h : Lands x l S)
    {P : E → Prop} (hp : ∀ a ∈ S, ∀ᶠ b in 𝓝 a, P b) :
    ∃ K : Set E, IsCompact K ∧ (∀ a ∈ K, P a) ∧ ∀ᶠ i in l, x i ∈ K := by
  obtain ⟨A, ha, has, hx⟩ := iff_compact.mp h
  have : {a | P a} ∈ 𝓝ˢ A := mem_nhdsSet_iff_forall.mpr fun _ hm => hp _ (has hm)
  obtain ⟨K, ⟨hm, hk⟩, hkp⟩ := ha.nhdsSet_basis_isCompact.mem_iff.mp this
  exact ⟨K, hk, fun _ h => hkp h, hx hm⟩

theorem cover [RegularSpace E] (h : Lands x l S) {U : E → Set E} (hu : ∀ a ∈ S, U a ∈ 𝓝 a) :
    ∃ A : Finset E, (∀ a ∈ A, a ∈ S) ∧ ∀ᶠ i in l, ∃ a ∈ A, x i ∈ U a := by
  obtain ⟨K, hk, hks, hx⟩ := iff_compact.mp h
  obtain ⟨A, hA, hc⟩ := hk.elim_nhds_subcover_nhdsSet (fun a ha => hu a (hks ha))
  refine ⟨A, fun a ha => hks (hA a ha), ?_⟩
  have : ∀ᶠ i in l, x i ∈ ⋃ a ∈ A, U a := hx hc
  exact this.mono fun _ hi => by
    obtain ⟨a, ha, hu⟩ := Set.mem_iUnion₂.mp hi
    exact ⟨a, ha, hu⟩

theorem congr_dist {X : Type} [PseudoMetricSpace X] {x y : ι → X} {S}
    (h : Lands x l S) (hxy : Tendsto (fun i => dist (x i) (y i)) l (𝓝 0)) :
    Lands y l S := by
  intro v hv
  obtain ⟨_, ha, hx⟩ := h v hv
  exact ⟨_, ha, hx.congr_dist (hxy.mono_left hv)⟩

theorem offset {X : Type} [NormedAddCommGroup X] {x y : ι → X} {S}
    (h : Lands x l S) (hy : Tendsto (fun i => y i - x i) l (𝓝 0)) :
    Lands y l S :=
  h.congr_dist (by simpa only [dist_eq_norm', norm_zero] using hy.norm)

theorem bounded {X : Type} [NormedAddCommGroup X] {x : ι → X} {S}
    (h : Lands x l S) : ∃ M, ∀ᶠ i in l, ‖x i‖ ≤ M := by
  obtain ⟨K, hk, -, hx⟩ := iff_compact.mp h
  obtain ⟨M, hM⟩ := hk.isBounded.exists_norm_le
  refine ⟨M + 1, ?_⟩
  have : ∀ᶠ a in 𝓝ˢ K, ‖a‖ < M + 1 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhdsSet.mpr
      fun a ha => (hM a ha).trans_lt (lt_add_one _)
  exact (hx.eventually this).mono (fun i => le_of_lt)

open Asymptotics in
theorem isBigO_one {X : Type} [NormedAddCommGroup X] {x : ι → X} {S}
    (h : Lands x l S) : x =O[l] (1 : ι → ℝ) :=
  (isBigO_one_iff _).mpr h.bounded

end Lands

end

/-! ## Point sets -/

variable {ι κ E F : Type}

/-- The sets compactly approach the center set. In regular spaces, they
approach some compact subset of it (see `Lands.iff_compact`). -/
def Approaches [TopologicalSpace E] (l : Filter ι) (S : Set E) (M : ι → Set E) : Prop :=
  Lands Prod.snd (wide l M) S

namespace Approaches

variable {l : Filter ι} {S : Set E} {T : Set F} {M : ι → Set E} {N : ι → Set F}

section
variable [TopologicalSpace E] [TopologicalSpace F]

theorem lands (h : Approaches l S M) {u : Filter κ} {p : κ → ι} (hp : Tendsto p u l)
    {x : κ → E} (hx : ∀ᶠ j in u, x j ∈ M (p j)) :
    Lands x u S :=
  Lands.comp (p := fun j => (p j, x j)) h (tendsto_wide.mpr ⟨hp, hx⟩)

theorem compact (l : Filter ι) {K : Set E} (hK : IsCompact K) (h : K ⊆ S) :
    Approaches l S (fun _ => K) :=
  (Lands.of_mem hK wide_mem).mono h

theorem mono (h : Approaches l S M) {M' : ι → Set E} (hm : ∀ᶠ i in l, M' i ⊆ M i) :
    Approaches l S M' :=
  h.lands wide_fst (eventually_wide.mpr (hm.mono fun _ hi _ h => hi h))

theorem reindex (h : Approaches l S M) {u : Filter κ} {f : κ → ι} (hf : Tendsto f u l) :
    Approaches u S (fun j => M (f j)) :=
  h.lands (hf.comp wide_fst) wide_mem

theorem prod (h : Approaches l S M) (g : Approaches l T N) :
    Approaches l (S ×ˢ T) (fun i => M i ×ˢ N i) := by
  let w := wide l (fun i => M i ×ˢ N i)
  have m : ∀ᶠ z in w, z.2.1 ∈ M z.1 ∧ z.2.2 ∈ N z.1 := wide_mem
  exact (h.lands (u := w) (x := fun z => z.2.1) wide_fst (m.mono fun _ => And.left)).prodMk
    (g.lands (x := fun z => z.2.2) wide_fst (m.mono fun _ => And.right))

end

variable [PseudoMetricSpace E] [Nonempty E]

theorem perturb (h : Approaches l S M) {N : ι → Set E}
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (hN : ∀ᶠ i in l, ∀ x ∈ N i, ∃ y ∈ M i, dist x y ≤ r i) :
    Approaches l S N := by
  obtain ⟨y, hy⟩ := Filter.skolem.mp (show ∀ᶠ z in wide l N, ∃ y ∈ M z.1, dist z.2 y ≤ r z.1 from
    eventually_wide.mpr hN)
  exact (h.lands (x := y) wide_fst (hy.mono fun _ => And.left)).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (hy.mono fun _ h => (dist_comm ..).le.trans h.2) (hr.comp wide_fst))

end Approaches

end OAI.MathematicalPhysics.NewtonianGravity.Three
