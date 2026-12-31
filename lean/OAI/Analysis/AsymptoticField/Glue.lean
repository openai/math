module

public import OAI.Analysis.AsymptoticField.KSet
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
public import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import Mathlib.Analysis.Calculus.TangentCone.Prod


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open Filter Set Topology

/-! ## Open sets and shadows -/

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

/-- Existential quantification is open. -/
theorem OpenRep.exists_proj {U : X → Y → Prop}
    (h : OpenRep {p : X × Y | U p.1 p.2}) :
    OpenRep {x | ∃ y, U x y} := by
  have h' : NOpen (fun u => ∃ v : ∀ i, Y₀ i,
      Reps {p : X × Y | U p.1 p.2} (fun i => (u i, v i))) :=
    NOpen.exists_seq h
  refine h'.congr fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, y⟩, hu, r⟩
    exact ⟨x, ⟨y, hu⟩, r.fst⟩
  · rintro ⟨x, ⟨y, hu⟩, r⟩
    exact ⟨_, (x, y), hu, r.prod (represents_reprSeq y)⟩

variable [Scale]

/-- Universal quantification over a compact set is open. -/
theorem OpenRep.forall_compact [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {K : Set Y} (hk : KSet K) {U : X → Y → Prop}
    (h : OpenRep {p : X × Y | U p.1 p.2}) :
    OpenRep {x | ∀ y ∈ K, U x y} := by
  obtain ⟨s, hs, rfl⟩ := hk
  have h' : NOpen fun u => ∀ v : ∀ i, Y₀ i, (Ev i, v i ∈ s i) →
      Reps {p : X × Y | U p.1 p.2} (fun i => (u i, v i)) := by
    apply NOpen.forall_seq
    exact (NClosed.ev (fun i (p : X₀ i × Y₀ i) => p.2 ∈ s i)).imp h
  refine ((OpenRep.univ (X := X)).nOpen.and h').congr fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨x, _, r⟩, hu⟩
    refine ⟨x, fun y hy => ?_, r⟩
    obtain ⟨v, hv, q⟩ := hy
    exact (Rep.mem_iff (r.prod q)).mpr (hu v hv)
  · rintro ⟨x, hx, r⟩
    refine ⟨⟨x, trivial, r⟩, fun v hv => ?_⟩
    obtain ⟨y, q⟩ := hs v hv
    exact ⟨(x, y), hx y ⟨v, hv, q⟩, r.prod q⟩

section Closed
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]

/-- Representatives of points of a compact set form a closed predicate
(not just relatively closed among polynomial sequences). -/
theorem KSet.closed_reps {K : Set X} (hk : KSet K) : NClosed (Reps K) := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := X₀)
  obtain ⟨s, hs, rfl⟩ := hk
  have hc : NClosed fun u : ∀ i, X₀ i =>
      ∃ v : ∀ i, X₀ i, (Ev i, v i ∈ s i) ∧ Rapid (u - v) := by ns_closed
  refine hc.congr fun u => ⟨?_, ?_⟩
  · rintro ⟨v, hv, hr⟩
    obtain ⟨y, q⟩ := hs v hv
    exact ⟨y, ⟨v, hv, q⟩, q.congr_rapid hr⟩
  · rintro ⟨_, ⟨v, hv, q⟩, r⟩
    exact ⟨v, hv, r.rapid_sub q⟩

theorem nClosed_represents (x : X) : NClosed (Represents · x) :=
  (kSet_singleton (y := x)).closed_reps.congr fun _ => by simp [Reps]

theorem CSet.openRep_compl {S : Set X} (h : CSet S) : OpenRep Sᶜ := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := X₀)
  obtain ⟨s, rfl⟩ := h
  have hc : NClosed fun u : ∀ i, X₀ i =>
      ∃ v : ∀ i, X₀ i, (Ev i, v i ∈ s i) ∧ Rapid (v - u) := by ns_closed
  refine ((OpenRep.univ (X := X)).nOpen.and hc.not).congr fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨x, _, r⟩, h⟩
    refine ⟨x, ?_, r⟩
    rintro ⟨v, hv, q⟩
    exact h ⟨v, hv, q.rapid_sub r⟩
  · rintro ⟨x, hx, r⟩
    refine ⟨⟨x, trivial, r⟩, ?_⟩
    rintro ⟨v, hv, hr⟩
    exact hx ⟨v, hv, r.congr_rapid hr⟩

/-- A countable open cover, each piece with compact envelope. -/
theorem OpenRep.cover {S : Set X} (h : OpenRep S) :
    ∃ U K : ℕ → Set X, S = ⋃ n, U n ∧
      ∀ n, OpenRep (U n) ∧ KSet (K n) ∧ U n ⊆ K n ∧ K n ⊆ S := by
  obtain ⟨p, hm, he⟩ := h.nOpen.not.decreasing
  let U n : Set X := (shadow (fun i => {x | p n i x}))ᶜ
  let K n : Set X := shadow (fun i => {x | ¬ p n i x})
  have good n (u : ∀ i, X₀ i) (hu : Ev i, ¬ p n i (u i)) : Reps S u := by
    by_contra hn
    exact holds_not.mp hu ((he u).mp hn n)
  have hs n : K n ⊆ S := by
    rintro x ⟨u, hu, r⟩
    exact (Rep.mem_iff r).mpr (good _ _ hu)
  have hk n : U n ⊆ K n := by
    intro x hx
    obtain ⟨u, r⟩ := exists_represents x
    exact ⟨u, holds_not.mpr (fun h => hx ⟨u, h, r⟩), r⟩
  refine ⟨U, K, ?_, fun n => ⟨?_, ?_, hk n, hs n⟩⟩
  · refine (iUnion_subset (fun n => (hk n).trans (hs n))).antisymm' ?_
    intro x hx
    rw [mem_iUnion]
    by_contra hn
    -- If x belongs to no U n, representatives witnessing failure at
    -- each n would give a single representative working for all n.
    have bad : ∀ n, ∃ u : ∀ i, X₀ i, (Ev i, p n i (u i)) ∧ Represents u x := by
      intro n
      by_contra hg
      exact hn ⟨n, hg⟩
    obtain ⟨u, hu⟩ := saturation_antitone
      (fun n => (NClosed.ev (p n)).and (nClosed_represents x))
      (fun _ _ h _ q => ⟨q.1.mono (fun _ => hm h _ _), q.2⟩) bad
    exact (he _).mpr (fun n => (hu n).1) ⟨x, hx, (hu 0).2⟩
  · exact CSet.openRep_compl ⟨_, rfl⟩
  · refine ⟨_, ?_, rfl⟩
    intro u hu
    obtain ⟨x, _, r⟩ := good n u hu
    exact ⟨x, r⟩

end Closed

/-! ## Closed graphs -/

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {S T : Set X} {f : X → Y}

/-- The closed-graph characterization of nearly internal maps. Only
representatives (`u`) of points (`x`) of `S` are queried by the relation;
no closure assumption on `S`. -/
theorem niOn_iff_closed_graph :
    NearlyInternalOn f S ↔ ∃ R : (∀ i, X₀ i) → (∀ i, Y₀ i) → Prop,
      NClosed (fun p : ∀ i, X₀ i × Y₀ i => R (fun i => (p i).1) (fun i => (p i).2)) ∧
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃u⦄, Represents u x → ∀ v, R u v ↔ Represents v (f x) := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨fun u v => Rapid (fun i => v i - F i (u i)), by dsimp only; ns_closed, ?_⟩
    intro x hx u r v
    have q := hF hx r
    exact ⟨fun h => q.congr_rapid h, fun h => h.rapid_sub q⟩
  · rintro ⟨R, hc, h⟩
    obtain ⟨F, hF⟩ := NClosed.selection hc
    refine ⟨F, fun u x hx r => ?_⟩
    exact (h hx r _).mp (hF u _ ((h hx r _).mpr (represents_reprSeq _)))

/-- Glue using relatively closed pieces of the target domain. Here U,V
are the respective relative complements, required `OpenRep`. -/
theorem niOn_of_diff {U V : Set X} (hU : OpenRep U) (hV : OpenRep V)
    (h : ∀ x ∈ S, x ∉ U ∨ x ∉ V)
    (hf : NearlyInternalOn f (S \ U)) (hg : NearlyInternalOn f (S \ V)) : NearlyInternalOn f S := by
  obtain ⟨P, hcP, hP⟩ := niOn_iff_closed_graph.mp hf
  obtain ⟨Q, hcQ, hQ⟩ := niOn_iff_closed_graph.mp hg
  refine niOn_iff_closed_graph.mpr
    ⟨fun u v => (¬Reps U u ∧ P u v) ∨ (¬Reps V u ∧ Q u v), ?_, ?_⟩
  · exact ((hU.nOpen.not.comp (fun _ => Prod.fst)).and hcP).or
      ((hV.nOpen.not.comp (fun _ => Prod.fst)).and hcQ)
  · intro x hx u r v
    simp only [← (Rep.mem_iff r)]
    constructor
    · rintro (⟨hn, hp⟩ | ⟨hn, hq⟩)
      · exact (hP ⟨hx, hn⟩ r v).mp hp
      · exact (hQ ⟨hx, hn⟩ r v).mp hq
    · intro hr
      rcases h x hx with hn | hn
      · exact Or.inl ⟨hn, (hP ⟨hx, hn⟩ r v).mpr hr⟩
      · exact Or.inr ⟨hn, (hQ ⟨hx, hn⟩ r v).mpr hr⟩

theorem NearlyInternalOn.union_closed (hf : NearlyInternalOn f S) (hg : NearlyInternalOn f T)
    (hS : OpenRep Sᶜ) (hT : OpenRep Tᶜ) : NearlyInternalOn f (S ∪ T) :=
  niOn_of_diff hS hT (by simp)
    (hf.mono fun _ hx => not_not.mp hx.2) (hg.mono fun _ hx => not_not.mp hx.2)

/-! ## Gluing over open covers -/

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]

/-- Glue over a countable cover pulled back along a nearly-internal map. -/
theorem niOn_of_pull_cover {ι : Type*} [Countable ι] {U : ι → Set Z} {g : X → Z}
    (hg : NearlyInternalOn g S)
    (hu : ∀ i, OpenRep (U i)) (h : ∀ x ∈ S, ∃ i, g x ∈ U i)
    (hf : ∀ i, NearlyInternalOn f (S ∩ g ⁻¹' U i)) : NearlyInternalOn f S := by
  choose P hc hP using fun i => niOn_iff_closed_graph.mp (hf i)
  obtain ⟨G, hG⟩ := hg
  refine niOn_iff_closed_graph.mpr
    ⟨fun u v => ∀ i, Reps (U i) (fun j => G j (u j)) → P i u v, ?_, ?_⟩
  · exact NClosed.forall_countable
      fun i => ((hu i).nOpen.comp (fun j p => G j p.1)).imp (hc i)
  · intro x hx u r v
    simp only [← (Rep.mem_iff (hG hx r))]
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := h x hx
      exact (hP i ⟨hx, hi⟩ r v).mp (hp i hi)
    · intro hr i hi
      exact (hP i ⟨hx, hi⟩ r v).mpr hr

/-- Glue along any countable `OpenRep` cover. -/
theorem niOn_of_cover {ι : Type*} [Countable ι] {U : ι → Set X}
    (hu : ∀ i, OpenRep (U i)) (h : S ⊆ ⋃ i, U i)
    (hf : ∀ i, NearlyInternalOn f (S ∩ U i)) : NearlyInternalOn f S :=
  niOn_of_pull_cover NearlyInternalOn.id hu (fun _ hx => mem_iUnion.mp (h hx)) hf

theorem niOn_iUnion {ι : Type*} [Countable ι] {U : ι → Set X}
    (hu : ∀ i, OpenRep (U i)) (hf : ∀ i, NearlyInternalOn f (U i)) : NearlyInternalOn f (⋃ i, U i) :=
  niOn_of_cover hu (Subset.refl _) (fun i => (hf i).mono inter_subset_right)

theorem niOn_of_pull_cover₂ {U V : Set Z} {g : X → Z} (hg : NearlyInternalOn g S)
    (hu : OpenRep U) (hv : OpenRep V) (h : ∀ x ∈ S, g x ∈ U ∨ g x ∈ V)
    (h₁ : NearlyInternalOn f (S ∩ g ⁻¹' U))
      (h₂ : NearlyInternalOn f (S ∩ g ⁻¹' V)) : NearlyInternalOn f S :=
  niOn_of_pull_cover (U := fun b => cond b V U) hg (Bool.forall_bool.mpr ⟨hu, hv⟩)
    (fun x hx => Bool.exists_bool.mpr (h x hx)) (Bool.forall_bool.mpr ⟨h₁, h₂⟩)

private theorem zero_or_one_cover (t : 𝓡) : t ≠ 0 ∨ t ≠ 1 :=
  (ne_or_eq t 0).imp_right fun (h : t = 0) => h ▸ zero_ne_one

theorem niOn_split_mask {g : X → 𝓡} (hg : NearlyInternalOn g S)
    (h₁ : NearlyInternalOn f {x ∈ S | g x ≠ 0})
      (h₂ : NearlyInternalOn f {x ∈ S | g x ≠ 1}) : NearlyInternalOn f S :=
  niOn_of_pull_cover₂ hg (.compl_singleton 0) (.compl_singleton 1)
    (fun _ _ => zero_or_one_cover _) h₁ h₂

/-! ## Descent -/

variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]

/-- Descent on compact sets: NI if NI after pullback. -/
theorem KSet.descend {g : Y → Z} (hk : KSet S)
    (hf : NearlyInternalOn f S) (hg : NearlyInternalOn (g ∘ f) S) : NearlyInternalOn g (f '' S) := by
  let K := (fun x => (f x, g (f x))) '' S
  have h : KSet K := hk.image (hf.prod hg)
  refine niOn_iff_closed_graph.mpr
    ⟨fun u v => Reps K (fun i => (u i, v i)), h.closed_reps, ?_⟩
  intro y hy u r v
  constructor
  · rintro ⟨_, ⟨x, _, rfl⟩, q⟩
    have he : y = f x := r.eq q.fst
    rw [he]
    exact q.snd
  · intro q
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨_, ⟨x, hx, rfl⟩, r.prod q⟩

/-- Descent on open sets under open maps. -/
theorem OpenRep.descend [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {g : Y → Z} (hs : OpenRep S) (hf : NearlyInternalOn f S)
    (ho : ∀ U ⊆ S, OpenRep U → OpenRep (f '' U))
    (hg : NearlyInternalOn (g ∘ f) S) : NearlyInternalOn g (f '' S) := by
  obtain ⟨U, K, he, hc⟩ := OpenRep.cover hs
  rw [he, image_iUnion]
  apply niOn_iUnion
  · intro i
    obtain ⟨hi, _, hu, hk⟩ := hc i
    exact ho _ (hu.trans hk) hi
  · intro i
    obtain ⟨_, hi, hu, hk⟩ := hc i
    exact (hi.descend (hf.mono hk) (hg.mono hk)).mono (image_mono hu)

/-! ## Unique roots -/

section
open Function
variable {K : Set Y} {g : X → Y}

/-- Unique roots in a compact are nearly internal as a function of parameters. -/
theorem NearlyInternalOn.root_kSet {F : X × Y → Z} (hf : NearlyInternalOn F (S ×ˢ K)) (hk : KSet K)
    (hm : MapsTo g S K) (hz : ∀ x ∈ S, ∀ y ∈ K, F (x, y) = 0 ↔ y = g x) :
    NearlyInternalOn g S := by
  obtain ⟨R, hR, he⟩ := niOn_iff_closed_graph.mp hf
  obtain ⟨z, hr⟩ := exists_represents (0 : Z)
  refine niOn_iff_closed_graph.mpr
    ⟨fun u v => Reps K v ∧ R (fun i => (u i, v i)) z, ?_, ?_⟩
  · exact (hk.closed_reps.comp fun _ p => p.2).and (hR.comp fun i p => (p, z i))
  · intro x hx u hu v
    constructor
    · rintro ⟨⟨y, hy, hv⟩, h⟩
      have eq : F (x, y) = 0 := ((he ⟨hx, hy⟩ (hu.prod hv) z).mp h).eq hr
      rwa [← (hz x hx y hy).mp eq]
    · intro hv
      refine ⟨⟨_, hm hx, hv⟩, (he ⟨hx, hm hx⟩ (hu.prod hv) z).mpr ?_⟩
      rwa [(hz x hx _ (hm hx)).mpr rfl]

theorem NearlyInternalOn.root_bounded {F : X × Y → Z} (hf : NearlyInternalOn F (S ×ˢ univ))
    {A : ℝ} (hb : ∀ x ∈ S, ‖g x‖ ≤ A) (hz : ∀ x ∈ S, ∀ y, F (x, y) = 0 ↔ y = g x) :
    NearlyInternalOn g S := by
  obtain ⟨K, hk, h⟩ := exists_kSet_superset
    (B := Metric.closedBall (0 : Y) A) Metric.isBounded_closedBall
  exact NearlyInternalOn.root_kSet (hf.mono (prod_mono_right (subset_univ K))) hk
    (fun x hx => h (mem_closedBall_zero_iff.mpr (hb x hx))) (fun x hx y _ => hz x hx y)

/-- Inverting a family of bijections of uniformly bounded displacement. -/
theorem NearlyInternalOn.invFun_bounded {p : X → Y → Y}
    (hp : NearlyInternalOn (uncurry p) (S ×ˢ univ))
    (hi : ∀ x ∈ S, Bijective (p x))
    {A : ℝ} (hb : ∀ x ∈ S, ∀ y, ‖p x y - y‖ ≤ A) :
    NearlyInternalOn (fun w : X × Y => invFun (p w.1) w.2) (S ×ˢ univ) := by
  let d (w : X × Y) := invFun (p w.1) w.2 - w.2
  suffices h : NearlyInternalOn d (S ×ˢ univ) by simpa [d] using h.add NearlyInternalOn.id.snd
  refine root_bounded (F := fun w => p w.1.1 (w.2 + w.1.2) - w.1.2) (A := A) ?_ ?_ ?_
  · exact (hp.comp (NearlyInternalOn.id.fst.fst.prod
      (NearlyInternalOn.id.snd.add NearlyInternalOn.id.fst.snd))
      (fun _ hw => ⟨hw.1.1, trivial⟩)).sub NearlyInternalOn.id.fst.snd
  · intro w hw
    have h := hb _ hw.1 (invFun (p w.1) w.2)
    rw [rightInverse_invFun (hi _ hw.1).surjective, norm_sub_rev] at h
    exact h
  · intro w hw y
    dsimp only [d]
    rw [sub_eq_zero, eq_sub_iff_add_eq, iff_comm, ← (hi _ hw.1).injective.eq_iff,
      rightInverse_invFun (hi _ hw.1).surjective]

end

/-! ## Gluing regular maps over open covers -/

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Regular gluing over a countable pulled-back cover. -/
theorem regularOn_of_pull_cover {ι : Type*} [Countable ι] {U : ι → Set Z} {g : X → Z}
    (hs : UniqueDiffOn 𝓡 S) (hg : NearlyInternalOn g S) (hgc : ContinuousOn g S)
    (hu : ∀ i, OpenRep (U i)) (h : ∀ x ∈ S, ∃ i, g x ∈ U i)
    (hf : ∀ i, RegularOn f (S ∩ g ⁻¹' U i)) : RegularOn f S := by
  intro n
  induction n generalizing X X₀ with
  | zero =>
    rw [RegularUpToOn]
    exact niOn_of_pull_cover hg hu h (fun i => (hf i).ni)
  | succ n ih =>
    have hloc i x (hx : x ∈ S ∩ g ⁻¹' U i) : S ∩ g ⁻¹' U i ∈ 𝓝[S] x :=
      inter_mem self_mem_nhdsWithin (hgc x hx.1 ((hu i).isOpen.mem_nhds hx.2))
    rw [RegularUpToOn]
    refine ⟨niOn_of_pull_cover hg hu h (fun i => (hf i).ni), fderivWithin 𝓡 f S, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := h x hx
      exact (((hf i).diff x ⟨hx, hi⟩).mono_of_mem_nhdsWithin (hloc i x ⟨hx, hi⟩)).hasFDerivWithinAt
    refine ih (hs.prod uniqueDiffOn_univ) (hg.comp NearlyInternalOn.id.fst (fun _ hp => hp.1))
      (hgc.comp continuousOn_fst (fun _ hp => hp.1)) (fun p hp => h _ hp.1) ?_
    intro i
    have huniq : UniqueDiffOn 𝓡 (S ∩ g ⁻¹' U i) := fun x hx =>
      (hs x hx.1).mono_nhds (nhdsWithin_le_iff.mpr (hloc i x hx))
    apply RegularOn.mono _ (show _ ⊆ (S ∩ g ⁻¹' U i) ×ˢ univ from
      fun _ hp => ⟨⟨hp.1.1, hp.2⟩, trivial⟩)
    refine ((hf i).tangent huniq).congr fun p hp => ?_
    dsimp only
    rw [fderivWithin_of_mem_nhdsWithin (hloc i p.1 hp.1) (hs _ hp.1.1) ((hf i).diff _ hp.1)]

theorem regularOn_of_pull_cover₂ {U V : Set Z} {g : X → Z}
    (hs : UniqueDiffOn 𝓡 S) (hg : NearlyInternalOn g S) (hgc : ContinuousOn g S)
    (hu : OpenRep U) (hv : OpenRep V) (h : ∀ x ∈ S, g x ∈ U ∨ g x ∈ V)
    (h₁ : RegularOn f (S ∩ g ⁻¹' U)) (h₂ : RegularOn f (S ∩ g ⁻¹' V)) : RegularOn f S :=
  regularOn_of_pull_cover (U := fun b => cond b V U) hs hg hgc (Bool.forall_bool.mpr ⟨hu, hv⟩)
    (fun x hx => Bool.exists_bool.mpr (h x hx)) (Bool.forall_bool.mpr ⟨h₁, h₂⟩)

theorem regularOn_split_mask {g : X → 𝓡}
    (hs : UniqueDiffOn 𝓡 S) (hg : NearlyInternalOn g S) (hgc : ContinuousOn g S)
    (h₁ : RegularOn f {x ∈ S | g x ≠ 0}) (h₂ : RegularOn f {x ∈ S | g x ≠ 1}) : RegularOn f S :=
  regularOn_of_pull_cover₂ hs hg hgc (.compl_singleton 0) (.compl_singleton 1)
    (fun _ _ => zero_or_one_cover _) h₁ h₂

theorem regularOn_split {g : X → 𝓡} {a b : 𝓡}
    (hs : UniqueDiffOn 𝓡 S) (hg : NearlyInternalOn g S) (hgc : ContinuousOn g S)
    (hab : a < b) (hlo : RegularOn f {x ∈ S | g x < b}) (hhi : RegularOn f {x ∈ S | a < g x}) :
    RegularOn f S :=
  regularOn_of_pull_cover₂ hs hg hgc (.Iio b) (.Ioi a)
    (fun _ _ => (lt_or_ge _ _).imp_right hab.trans_le) hlo hhi

variable [ModelVectorSpace X X₀]

theorem regularOn_of_cover {ι : Type*} [Countable ι] {U : ι → Set X}
    (ho : IsOpen S) (hu : ∀ i, OpenRep (U i)) (h : S ⊆ ⋃ i, U i)
    (hf : ∀ i, RegularOn f (S ∩ U i)) : RegularOn f S :=
  regularOn_of_pull_cover ho.uniqueDiffOn NearlyInternalOn.id continuousOn_id hu
    (fun _ hx => mem_iUnion.mp (h hx)) hf

theorem regularOn_iUnion {ι : Type*} [Countable ι] {U : ι → Set X}
    (hu : ∀ i, OpenRep (U i)) (hf : ∀ i, RegularOn f (U i)) : RegularOn f (⋃ i, U i) :=
  regularOn_of_cover (isOpen_iUnion fun i => (hu i).isOpen) hu Subset.rfl
    (fun i => (hf i).mono inter_subset_right)

theorem RegularOn.union (hf : RegularOn f S) (hg : RegularOn f T)
    (hS : OpenRep S) (hT : OpenRep T) : RegularOn f (S ∪ T) := by
  rw [union_eq_iUnion]
  exact regularOn_iUnion (Bool.forall_bool.mpr ⟨hT, hS⟩) (Bool.forall_bool.mpr ⟨hg, hf⟩)

end

/-! ## Widening a time interval -/

/-- A closed interval lying in an open set fits into an open interval in the set. -/
theorem widen_Icc {α : Type} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [NoMinOrder α] [NoMaxOrder α] {a b : α} {S : Set α}
    (o : IsOpen S) (hab : a ≤ b) (s : Icc a b ⊆ S) :
    ∃ l r, l < a ∧ b < r ∧ Ioo l r ⊆ S := by
  obtain ⟨l, _, ha, left⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds (s (left_mem_Icc.mpr hab)))
  obtain ⟨_, r, hb, right⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds (s (right_mem_Icc.mpr hab)))
  refine ⟨l, r, ha.1, hb.2, ?_⟩
  intro t ht
  rcases le_total t a with low | low
  · exact left ⟨ht.1, low.trans_lt ha.2⟩
  rcases le_total b t with hi | hi
  · exact right ⟨hb.1.trans_le hi, ht.2⟩
  exact s ⟨low, hi⟩

variable [Scale] {a b : 𝓡}

/-- Given regularity on a time interval and regularity near its right endpoint,
get regularity on an open interval extending through that endpoint. -/
theorem RegularOn.widen_right {V : Type} {V₀ : ℕ → Type} [Model V V₀]
    [NormedAddCommGroup V] [NormedSpace 𝓡 V] [ModelVectorSpace V V₀] {f : 𝓡 → V}
    (h : RegularOn f (Icc a b)) (hb : RegularAt f b) :
    ∃ r, b < r ∧ RegularOn f (Ioo a r) := by
  obtain ⟨_, o, mem, g⟩ := hb
  obtain ⟨l, r, hw, s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds mem)
  have reg := (h.mono Ioo_subset_Icc_self).union (g.mono s) (.Ioo ..) (.Ioo ..)
  refine ⟨r, hw.2, reg.mono ?_⟩
  intro t ht
  rcases lt_or_ge t b with ht' | ht'
  · exact .inl ⟨ht.1, ht'⟩
  exact .inr ⟨hw.1.trans_le ht', ht.2⟩

end AsymptoticField

end

end OAI.Analysis
