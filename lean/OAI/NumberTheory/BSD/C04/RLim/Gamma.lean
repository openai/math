module

public import OAI.NumberTheory.BSD.C04.RLim.Build
public import OAI.NumberTheory.HeckeWeil.AR.WithTop
import Mathlib.Topology.Sequences

/-!
# Variational limits

Relaxation of costs along an ultrafilter, in rank lattices.
Both lower- and upper-semicontinuous versions.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter TopologicalSpace
open scoped Topology

namespace OAI.NumberTheory.BSD.RLim

variable {ι : Type*} {U : Ultrafilter ι} {k : ι → ℝ}
variable {L : ι → Type*} {K α : Type*}

/-- Compact containment for the varying costs. -/
def Tight [TopologicalSpace α] (U : Ultrafilter ι) (c : ∀ i, L i → α) : Prop :=
  ∃ s : Set α, IsCompact s ∧ ∀ᶠ i in (U : Filter ι), ∀ x, c i x ∈ s

namespace Tight

variable [TopologicalSpace α] {c : ∀ i, L i → α}

lemma of_compactSpace [CompactSpace α] : Tight U c :=
  ⟨_, isCompact_univ, .of_forall fun _ _ => Set.mem_univ _⟩

lemma exists_limit (h : Tight U c) (x : ∀ i, L i) :
    ∃ a, Tendsto (fun i => c i (x i)) U (𝓝 a) := by
  obtain ⟨s, hs, he⟩ := h
  obtain ⟨a, -, ha⟩ := hs.ultrafilter_le_nhds' (U.map fun i => c i (x i))
    (he.mono fun _ hi => hi _)
  exact ⟨a, ha⟩

lemma tendsto [Nonempty α] (h : Tight U c) (x : ∀ i, L i) :
    Tendsto (fun i => c i (x i)) U (𝓝 (limUnder U fun i => c i (x i))) :=
  tendsto_nhds_limUnder (h.exists_limit x)

variable [Preorder α] [CompactIccSpace α]

lemma of_lower [OrderTop α] (a : α) (h : ∀ᶠ i in (U : Filter ι), ∀ x, a ≤ c i x) :
    Tight U c :=
  ⟨_, isCompact_Icc, h.mono fun _ hi x => ⟨hi x, le_top⟩⟩

lemma of_upper [OrderBot α] (a : α) (h : ∀ᶠ i in (U : Filter ι), ∀ x, c i x ≤ a) :
    Tight U c :=
  ⟨_, isCompact_Icc, h.mono fun _ hi x => ⟨bot_le, hi x⟩⟩

end Tight

variable [∀ i, ValLat (L i)] [RankLat K] [TopologicalSpace α]
variable (r : RLim U k L K) (c : ∀ i, L i → α)

/-- Set of cost limits attained at a cut. -/
def attainable (z : K) : Set α :=
  {a | ∃ x, r.lim x = z ∧ Tendsto (fun i => c i (x i)) U (𝓝 a)}

lemma attainable_nonempty (h : Tight U c) (z : K) : (r.attainable c z).Nonempty := by
  obtain ⟨a, ha⟩ := h.exists_limit (r.rep z)
  exact ⟨a, _, r.lim_rep z, ha⟩

lemma attainable_precompact [T2Space α] (h : Tight U c) :
    ∃ s : Set α, IsCompact s ∧ ∀ z, r.attainable c z ⊆ s := by
  obtain ⟨s, hs, he⟩ := h
  refine ⟨s, hs, ?_⟩
  rintro z a ⟨x, -, ha⟩
  exact hs.isClosed.mem_of_tendsto ha (he.mono fun _ hi => hi _)

section

variable [UFree U] [FirstCountableTopology α]

lemma isClosed_attainable_graph : IsClosed {p : K × α | p.2 ∈ r.attainable c p.1} := by
  apply isClosed_of_closure_subset
  intro p hp
  obtain ⟨q, hq, ht⟩ := mem_closure_iff_seq_limit.mp hp
  choose x hx he using hq
  rw [nhds_prod_eq] at ht
  obtain ⟨s, hs, hb⟩ := (nhds_basis_opens p.2).exists_antitone_subbasis
  have h (a) : ∀ᶠ n in atTop, ∀ᶠ i in (U : Filter ι), c i (x n i) ∈ s a := by
    filter_upwards [ht.snd.eventually ((hs a).2.mem_nhds (hs a).1)] with n hn
    exact (he n).eventually ((hs a).2.mem_nhds hn)
  obtain ⟨d, -, hd, hdiag⟩ := r.diag x (by simpa only [hx] using ht.fst) h
  exact ⟨_, hd, hb.toHasBasis.tendsto_right_iff.mpr (fun a _ => hdiag a)⟩

lemma isClosed_attainable (z) : IsClosed (r.attainable c z) :=
  (r.isClosed_attainable_graph c).preimage (continuous_const.prodMk continuous_id)

variable [T2Space α]

lemma isCompact_attainable (h : Tight U c) (z) : IsCompact (r.attainable c z) := by
  obtain ⟨s, hs, he⟩ := r.attainable_precompact c h
  exact hs.of_isClosed_subset (r.isClosed_attainable c z) (he z)

lemma isClosed_attainable_proj (h : Tight U c) {s : Set α} (hs : IsClosed s) :
    IsClosed {z | ∃ a ∈ r.attainable c z, a ∈ s} := by
  obtain ⟨t, ht, he⟩ := r.attainable_precompact c h
  have := isCompact_iff_compactSpace.mp (ht.inter_right hs)
  have e : {z | ∃ a ∈ r.attainable c z, a ∈ s} =
      Prod.fst '' {p : K × ↥(t ∩ s) | p.2.val ∈ r.attainable c p.1} := by
    ext z
    constructor
    · rintro ⟨a, ha, has⟩
      exact ⟨(z, ⟨a, he z ha, has⟩), ha, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hp, p.2.prop.2⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _
    ((r.isClosed_attainable_graph c).preimage
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

end

/-- The lower variational limit: actual minimum under a lower bound. -/
def gamma [InfSet α] (z : K) : α :=
  sInf (r.attainable c z)

/-- The upper variational limit: actual maximum under an upper bound. -/
def upperGamma [SupSet α] (z : K) : α :=
  sSup (r.attainable c z)

variable {c} [ConditionallyCompleteLinearOrder α] [OrderTopology α]
variable [FirstCountableTopology α] [UFree U] (h : Tight U c)

include h

lemma gamma_isLeast (z) : IsLeast (r.attainable c z) (r.gamma c z) := by
  obtain ⟨a, ha⟩ := (r.isCompact_attainable c h z).exists_isLeast (r.attainable_nonempty c h z)
  rwa [gamma, ha.csInf_eq]

lemma gamma_opt (z) :
    ∃ x, r.lim x = z ∧ Tendsto (fun i => c i (x i)) U (𝓝 (r.gamma c z)) :=
  (r.gamma_isLeast h z).1

lemma gamma_le {x : ∀ i, L i} {a : α} (hx : Tendsto (fun i => c i (x i)) U (𝓝 a)) :
    r.gamma c (r.lim x) ≤ a :=
  (r.gamma_isLeast h _).2 ⟨x, rfl, hx⟩

lemma gamma_lsc : LowerSemicontinuous (r.gamma c) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun b => ?_
  have e : (r.gamma c) ⁻¹' Set.Iic b = {z | ∃ a ∈ r.attainable c z, a ∈ Set.Iic b} := by
    ext z
    have hz := r.gamma_isLeast h z
    exact ⟨fun hb => ⟨_, hz.1, hb⟩, fun ⟨_, ha, hb⟩ => (hz.2 ha).trans hb⟩
  rw [e]
  exact r.isClosed_attainable_proj c h isClosed_Iic

lemma upperGamma_isGreatest (z) : IsGreatest (r.attainable c z) (r.upperGamma c z) :=
  r.gamma_isLeast (α := αᵒᵈ) h z

lemma upperGamma_opt (z) :
    ∃ x, r.lim x = z ∧ Tendsto (fun i => c i (x i)) U (𝓝 (r.upperGamma c z)) :=
  (r.upperGamma_isGreatest h z).1

lemma le_upperGamma {x : ∀ i, L i} {a : α} (hx : Tendsto (fun i => c i (x i)) U (𝓝 a)) :
    a ≤ r.upperGamma c (r.lim x) :=
  (r.upperGamma_isGreatest h _).2 ⟨x, rfl, hx⟩

lemma upperGamma_usc : UpperSemicontinuous (r.upperGamma c) :=
  r.gamma_lsc (α := αᵒᵈ) h

end OAI.NumberTheory.BSD.RLim

/-- For the degree (as opposed to cost) convention. -/
instance OAI.NumberTheory.BSD.secondCountable_withBot_real : SecondCountableTopology (WithBot ℝ) := by
  let e : WithBot ℝ ≃o (WithTop ℝᵒᵈ)ᵒᵈ :=
    ⟨WithBot.toDual, by intro a b; change WithBot.toDual b ≤ WithBot.toDual a ↔ _; simp⟩
  exact e.toHomeomorph.secondCountableTopology
