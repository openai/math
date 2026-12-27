module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Artin.Finite
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Profinite targets by finite-character probes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Artin

open CFT Common Filter Topology Function

variable {K : Type} [Field K] [NumberField K] [Places K]

abbrev Probes (G : Type) [TopologicalSpace G] [CommGroup G] :=
  {p : G →* QZ // Small p}

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

lemma probe_ext {x y : G} (h : ∀ p : Probes G, p.val x = p.val y) : x = y := by
  by_contra ne
  have d : x / y ≠ 1 := mt div_eq_one.mp ne
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isOpen_compl_singleton d.symm
  let q := QuotientGroup.mk' H.toSubgroup
  have s : Small q := by
    simpa [q, Small] using H.isOpen
  have e : Additive.ofMul (q (x / y)) = 0 := QModZ.eq_zero fun χ => by
    let p : G ⧸ H.toSubgroup →* QZ := AddMonoidHom.toMultiplicative χ
    change (p.comp q) (x / y) = 1
    exact (map_div _ _ _).trans (div_eq_one.mpr (h ⟨_, s.comp p⟩))
  exact hH ((QuotientGroup.eq_one_iff _).mp e) rfl

lemma reconstruct {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    (f : Probes G → L →* QZ) (c : ∀ p, Small (f p))
    (r : ∀ (t : Finset (Probes G)) (x : L), ∃ g, ∀ p ∈ t, p.val g = f p x) :
    ∃ F : L →* G, Continuous F ∧ ∀ p, p.val.comp F = f p := by
  have one (x : L) : ∃ g, ∀ p : Probes G, p.val g = f p x := by
    obtain ⟨g, -, e⟩ := isCompact_univ.inter_iInter_nonempty
      (fun p : Probes G => {g | p.val g = f p x})
      (fun p => isClosed_eq p.property.continuous continuous_const) (fun t => by
        obtain ⟨g, hg⟩ := r t x
        exact ⟨g, Set.mem_univ _, Set.mem_iInter₂.mpr hg⟩)
    exact ⟨g, Set.mem_iInter.mp e⟩
  choose F h using one
  refine ⟨⟨⟨F, probe_ext (by intro p; simp [h])⟩, ?_⟩, ?_,
    fun p => DFunLike.ext _ _ (fun x => h x p)⟩
  · intro x y
    change F (x*y) = F x * F y
    exact probe_ext (by intro p; simp [h])
  · have e : IsClosedEmbedding (fun g p => (p : Probes G).val g) :=
      (continuous_pi fun p => p.property.continuous).isClosedEmbedding
        fun _ _ h => probe_ext (congrFun h)
    exact e.isInducing.continuous_iff.mpr (continuous_pi fun p =>
      (c p).continuous.congr (fun x => (h x p).symm))

section

variable {I : Type} [Finite I]

lemma Small.pi {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    {f : I → L →* QZ} (h : ∀ i, Small (f i)) : Small (MonoidHom.pi f) := by
  have e : ∀ᶠ x in 𝓝 1, ∀ i, f i x = 1 :=
    eventually_all.mpr fun i => (h i).mem_nhds (f i).ker.one_mem
  exact Subgroup.isOpen_of_mem_nhds _ (e.mono fun _ hx => funext hx)

lemma tuple_range {θ : I → GalAbs K →* QZ} {A : I → Classes K →* QZ}
    (h : ∀ i, ExactMatch (θ i) (A i)) :
    (MonoidHom.pi θ).range = (MonoidHom.pi A).range := by
  refine Weak.range ⟨Small.pi fun i => (h i).g, Small.pi fun i => (h i).c, ?_⟩
  filter_upwards [eventually_all.mpr fun i => (h i).tail] with v hv x
  exact funext fun i => hv i x

end

lemma link {θ : GalAbs K →* G} {A : Classes K →* G}
    (h : ∀ p : Probes G, ExactMatch (p.val.comp θ) (p.val.comp A)) : Linked θ (A.comp q) := by
  have clean (v : FPlace K) (hv : v.inertia ≤ θ.ker) (p : Probes G) :
      v.inertia ≤ (p.val.comp θ).ker := fun σ hσ => by
    simp [show θ σ = 1 from hv hσ]
  constructor
  · intro v
    constructor
    · intro hv x hx
      exact probe_ext fun p => (((h p).linked.unram v).mp (clean v hv p) x hx).trans
        (map_one _).symm
    · intro ha σ hσ
      refine probe_ext fun p => ?_
      have e : Calm ((p.val.comp A).comp q) v := fun x hx =>
        (congrArg p.val (ha x hx)).trans (map_one _)
      rw [map_one]
      exact ((h p).linked.unram v).mpr e hσ
  · intro v hv x m hx
    refine probe_ext fun p => ?_
    rw [map_zpow]
    exact (h p).linked.frob v (clean v hv p) x m hx

lemma prof_forward (θ : GalAbs K →* G) (c : Continuous θ) :
    ∃ A : Classes K →* G, Continuous A ∧ Linked θ (A.comp q) := by
  choose f h using fun p : Probes G => forward (p.val.comp θ) (p.property.preimage c)
  obtain ⟨A, ch, e⟩ := reconstruct f (fun p => (h p).c) fun t x => by
    obtain ⟨σ, hσ⟩ := (tuple_range (fun i : t => h i)).ge ⟨x, rfl⟩
    exact ⟨θ σ, fun p hp => congrFun hσ ⟨p, hp⟩⟩
  exact ⟨A, ch, link fun p => by rw [e]; exact h p⟩

lemma prof_backward (A : Classes K →* G) (c : Continuous A) :
    ∃ θ : GalAbs K →* G, Continuous θ ∧ Linked θ (A.comp q) := by
  choose f h using fun p : Probes G => backward (p.val.comp A) (p.property.preimage c)
  obtain ⟨θ, ch, e⟩ := reconstruct f (fun p => (h p).g) fun t σ => by
    obtain ⟨x, hx⟩ := (tuple_range (fun i : t => h i)).le ⟨σ, rfl⟩
    exact ⟨A x, fun p hp => congrFun hx ⟨p, hp⟩⟩
  exact ⟨θ, ch, link fun p => by rw [e]; exact h p⟩

lemma embed {X Y : Type} [CommGroup X] [CommGroup Y] (i : X →* Y) (hi : Injective i)
    {θ : GalAbs K →* X} {A : Ide K →* X} (h : Linked θ A) : Linked (i.comp θ) (i.comp A) := by
  have ker : (i.comp θ).ker = θ.ker := by
    ext
    simp [map_eq_one_iff i hi]
  constructor
  · intro v
    simp only [ker, h.unram, Calm, MonoidHom.comp_apply, map_eq_one_iff i hi]
  · intro v hv x m hx
    rw [ker] at hv
    rw [MonoidHom.comp_apply, h.frob v hv x m hx, map_zpow]
    rfl

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

local instance : TotallyDisconnectedSpace Fˣ :=
  Units.isOpenEmbedding_val.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

theorem exists_idele (θ : GalAbs K →* Fˣ) (h : Continuous θ) :
    ∃ A : Ide K →* Fˣ, Continuous A ∧ TrivialOnPrincipal A ∧ Linked θ A := by
  have : CompactSpace θ.range := isCompact_iff_compactSpace.mp (isCompact_range h)
  obtain ⟨A, c, a⟩ := prof_forward θ.rangeRestrict (h.subtype_mk _)
  refine ⟨θ.range.subtype.comp (A.comp q),
    continuous_subtype_val.comp (c.comp open_q.continuous), fun x => ?_,
    embed θ.range.subtype Subtype.val_injective a⟩
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, q_one, map_one, map_one]

theorem exists_gal (A : Ide K →* Fˣ) (h : Continuous A) (hp : TrivialOnPrincipal A) :
    ∃ θ : GalAbs K →* Fˣ, Continuous θ ∧ Linked θ A := by
  let B : Classes K →* Fˣ := QuotientGroup.lift _ A (by rintro _ ⟨x, rfl⟩; exact hp x)
  have c : Continuous B := open_q.isQuotientMap.continuous_iff.mpr h
  have : CompactSpace B.range := isCompact_iff_compactSpace.mp (compact_chars c)
  obtain ⟨θ, ct, a⟩ := prof_backward B.rangeRestrict (c.subtype_mk _)
  exact ⟨B.range.subtype.comp θ, continuous_subtype_val.comp ct,
    embed B.range.subtype Subtype.val_injective a⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Artin
