module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology

/-!
# Extension and reduction of points
-/

@[expose] public section

noncomputable section

/-! ## Extension of points along embeddings of local topological rings -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

section

open AlgebraicGeometry CategoryTheory Topology Filter

namespace BSD.Common

open scoped Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [TopologicalSpace S] [IsTopologicalRing S] [IsLocalRing S] [IsOpenUnits S]
  [TopologicalSpace T] [IsTopologicalRing T] [IsLocalRing T] [IsOpenUnits T]
  {f : R →+* S} {g : R →+* T}

namespace Sch

variable (X : Sch R) (i : S →+* T) (h : i.comp f = g)

section Local

variable [IsLocalHom i]

variable {X} in
omit [TopologicalSpace S] [TopologicalSpace T] [IsTopologicalRing S] [IsTopologicalRing T]
  [IsOpenUnits S] [IsOpenUnits T] in
lemma AffChart.mem_range_map (hi : Function.Injective i)
    (c : X.AffChart) {z : X.pt g} (hz : c.contains z) :
    z ∈ Set.range (X.map i h) ↔ ∀ s, c.coord s z ∈ Set.range i := by
  constructor
  · rintro ⟨y,rfl⟩ s
    rw [c.coord_map ((c.contains_map_local_iff y i h).mp hz)]
    exact ⟨_,rfl⟩
  intro hs
  obtain ⟨y,hy⟩ := (generates_id.mem_range_map i h hi (c.liftPt hz)).mpr (fun s => by
    simp only [c.coord_of_contains hz] at hs
    exact hs s)
  exact ⟨c.hom.app _ y, by rw [← c.hom.naturality, hy, c.app_liftPt]⟩

theorem isEmbedding_map (hi : IsEmbedding i) : IsEmbedding (X.map i h) := by
  constructor
  · rw [isInducing_iff_nhds]
    intro x
    refine le_antisymm (map_le_iff_le_comap.mp ((X.continuous_map i h hi.continuous).tendsto x))
      (tendsto_id'.mp ?_)
    obtain ⟨c,hx⟩ := X.exists_affChart_contains x
    obtain ⟨hs,hc⟩ := (c.tendsto_iff (c.contains_map hx i h)).mp
      (tendsto_comap (f := X.map i h))
    refine (c.tendsto_iff hx).mpr ⟨hs.mono (fun y => (c.contains_map_local_iff y i h).mp), ?_⟩
    intro s
    rw [hi.tendsto_nhds_iff, ← c.coord_map hx i h]
    exact (hc s).congr' (hs.mono fun y hy =>
      c.coord_map ((c.contains_map_local_iff y i h).mp hy) i h s)
  · intro x y e
    obtain ⟨c,hx⟩ := X.exists_affChart_contains x
    have hy := (c.contains_map_local_iff y i h).mp (e ▸ c.contains_map hx i h)
    exact c.eq_of_coord_eq hx hy (fun s => hi.injective (by
      rw [← c.coord_map hx i h, ← c.coord_map hy i h, e]))

theorem isClosedEmbedding_map (hi : IsClosedEmbedding i) : IsClosedEmbedding (X.map i h) := by
  refine ⟨X.isEmbedding_map i h hi.isEmbedding, isClosed_iff_frequently.mpr ?_⟩
  intro z hz
  obtain ⟨c,hc⟩ := X.exists_affChart_contains z
  refine (c.mem_range_map i h hi.injective hc).mpr (fun s =>
    isClosed_iff_frequently.mp hi.isClosed_range _
      (Frequently.filter_mono ?_ (c.continuousAt_coord hc s)))
  rw [frequently_map]
  exact (hz.and_eventually (c.eventually_contains hc)).mono fun _ hw =>
    (c.mem_range_map i h hi.injective hw.2).mp hw.1 s

end Local

section Open
variable [LocallyOfFiniteType X.scheme.hom]

theorem isOpenMap_map (hi : IsOpenEmbedding i) : IsOpenMap (X.map i h) := by
  intro V hV
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨c,hc⟩ := X.exists_affChart_contains x
  obtain ⟨y,rfl⟩ := (c.contains_iff_range _).mp hc
  have ho := (c.isOpenEmbedding g).isOpenMap.comp
    (isOpenEmbedding_spec_map i h hi c.finiteType).isOpenMap
  refine ⟨_, ?_, ho _ (hV.preimage (c.isOpenEmbedding f).continuous),
    ⟨y,hx,c.hom.naturality i h y⟩⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_, hz, (c.hom.naturality i h z).symm⟩

theorem isOpenEmbedding_map (hi : IsOpenEmbedding i) [IsSeparated X.scheme.hom] :
    IsOpenEmbedding (X.map i h) := by
  refine .of_continuous_injective_isOpenMap (X.continuous_map i h hi.continuous)
    ?_ (X.isOpenMap_map i h hi)
  have := X.diagonal_isClosedImmersion
  intro x y e
  obtain ⟨z,hz⟩ := X.diagonal.range_app_joint (f := f) (x,y)
    (fun _ : Unit => i) (fun _ => h)
    (fun _ H => hi.injective ((H ()).trans (map_zero i).symm))
    (fun _ => ⟨X.map i h x, Prod.ext rfl e⟩)
  exact (congrArg Prod.fst hz).symm.trans (congrArg Prod.snd hz)

end Open

theorem tendsto_map {Z : Type*} {l : Filter Z} {x : Z → X.pt f} {y : X.pt f}
    (j : Z → S →+* T) (hj : ∀ z, (j z).comp f = g)
    (hi : ∀ {s : Z → S} {t}, Tendsto s l (𝓝 t) → Tendsto (fun z => j z (s z)) l (𝓝 (i t)))
    (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun z => X.map _ (hj z) (x z)) l (𝓝 (X.map i h y)) := by
  obtain ⟨c,hc⟩ := X.exists_affChart_contains y
  obtain ⟨hs,hx⟩ := (c.tendsto_iff hc).mp hx
  refine (c.tendsto_iff (c.contains_map hc i h)).mpr
    ⟨hs.mono (fun z hz => c.contains_map hz _ (hj z)), fun s => ?_⟩
  rw [c.coord_map hc]
  exact (hi (hx s)).congr' (hs.mono fun z hz => (c.coord_map hz _ (hj z) s).symm)

theorem continuous_map_varying {Z : Type*} [TopologicalSpace Z] {x : Z → X.pt f}
    (j : Z → S →+* T) (hj : ∀ z, (j z).comp f = g)
    (hc : Continuous (fun p : Z × S => j p.1 p.2)) (hx : Continuous x) :
    Continuous (fun z => X.map _ (hj z) (x z)) :=
  continuous_iff_continuousAt.mpr fun z =>
    X.tendsto_map _ (hj z) j hj (fun {_ t} h =>
      (hc.tendsto (z,t)).comp (tendsto_id.prodMk_nhds h)) (hx.tendsto z)

theorem continuousSMul_pts [Algebra R T] [TopologicalSpace (T ≃ₐ[R] T)]
    [ContinuousSMul (T ≃ₐ[R] T) T] :
    ContinuousSMul (T ≃ₐ[R] T) (X.pts T) :=
  ⟨X.continuous_map_varying _
    (fun z : (T ≃ₐ[R] T) × X.pts T => z.1.toAlgHom.comp_algebraMap)
    (continuous_fst.fst.smul continuous_snd) continuous_snd⟩

end Sch

namespace GS

variable (G : GS R) (i : S →+* T) (h : i.comp f = g)

theorem isEmbedding_map [IsLocalHom i] (hi : IsEmbedding i) : IsEmbedding (G.map i h) :=
  G.space.isEmbedding_map i h hi

theorem isClosedEmbedding_map [IsLocalHom i] (hi : IsClosedEmbedding i) :
    IsClosedEmbedding (G.map i h) :=
  G.space.isClosedEmbedding_map i h hi

theorem isOpenMap_map [G.LocallyFiniteType] (hi : IsOpenEmbedding i) : IsOpenMap (G.map i h) := by
  have : LocallyOfFiniteType G.space.scheme.hom := (inferInstance : LocallyOfFiniteType G.scheme.hom)
  exact G.space.isOpenMap_map i h hi

theorem isOpenEmbedding_map [G.LocallyFiniteType] [G.Separated] (hi : IsOpenEmbedding i) :
    IsOpenEmbedding (G.map i h) := by
  have : LocallyOfFiniteType G.space.scheme.hom := (inferInstance : LocallyOfFiniteType G.scheme.hom)
  have : IsSeparated G.space.scheme.hom := (inferInstance : IsSeparated G.scheme.hom)
  exact G.space.isOpenEmbedding_map i h hi

theorem continuousSMul_pts [Algebra R T] [TopologicalSpace (T ≃ₐ[R] T)]
    [ContinuousSMul (T ≃ₐ[R] T) T] :
    ContinuousSMul (T ≃ₐ[R] T) (G.pts T) :=
  G.space.continuousSMul_pts

end GS

end BSD.Common

end

/-! ## Neighborhood bases via congruences -/

section

open AlgebraicGeometry Topology Filter

namespace BSD.Common

open scoped Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [TopologicalSpace T] [IsTopologicalRing T]
  {a : R →+* S} {f : R →+* T}
  {ι : Type*} {p : ι → Prop}
  {U : ι → Type} [∀ i, CommRing (U i)]
  {g : ∀ i, R →+* U i}

namespace Sch

omit [IsTopologicalRing T] in
lemma basis_pi_zero {A : Type*} [Finite A] {B : ι → Set T}
    (h : (𝓝 0).HasBasis p B) :
    (𝓝 (0 : A → T)).HasBasis p (fun i => Set.pi Set.univ fun _ => B i) := by
  rw [nhds_pi]
  refine (h.pi_self (ι := A)).to_hasBasis (fun i hi => ⟨i.2, hi.2, ?_⟩)
    (fun i hi => ⟨(Set.univ,i), ⟨Set.finite_univ,hi⟩, Set.Subset.rfl⟩)
  exact fun _ hx j _ => hx j (Set.mem_univ _)

variable (q : ∀ i, T →+* U i) (hq : ∀ i, (q i).comp f = g i)
  (hb : (𝓝 0).HasBasis p (fun i => (RingHom.ker (q i) : Set T)))
include hb

lemma basis_spec (ha : a.FiniteType) (x : (spec a).pt f) :
    (𝓝 x).HasBasis p (fun i => {y | (spec a).map _ (hq i) y = (spec a).map _ (hq i) x}) := by
  obtain ⟨n,v,hv⟩ := exists_generates ha
  rw [(hv.isEmbedding f).nhds_eq_comap]
  refine (((basis_pi_zero hb).nhds_of_zero (evalCoords v x)).comap
    (evalCoords v)).congr (fun _ => Iff.rfl) ?_
  intro i _
  ext y
  change (∀ j ∈ Set.univ, q i (evalCoords v y j - evalCoords v x j) = 0) ↔
    (spec a).map _ (hq i) y = _
  rw [← hv.injective_evalCoords.eq_iff, evalCoords_map, evalCoords_map, funext_iff]
  simp [sub_eq_zero]

variable [IsLocalRing T] [IsOpenUnits T]

lemma basis_nontrivial :
    (𝓝 0).HasBasis (fun i => p i ∧ Nontrivial (U i))
      (fun i => (RingHom.ker (q i) : Set T)) := by
  have hopen : IsOpen {x : T | IsUnit (1 - x)} :=
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.preimage
      (continuous_const.sub continuous_id)
  refine hb.to_hasBasis ?_ (fun i hi => ⟨i,hi.1,Set.Subset.rfl⟩)
  intro i hi
  obtain ⟨j,hj,h⟩ := hb.mem_iff.mp
    (inter_mem (hb.mem_of_mem hi) (hopen.mem_nhds (by simp)))
  have h1 : q j 1 ≠ 0 := fun e => by simpa using (h (a := 1) e).2
  exact ⟨j, ⟨hj,⟨_,_,h1⟩⟩, h.trans Set.inter_subset_left⟩

theorem hasBasis_congruence (hs : ∀ i, p i → Function.Surjective (q i))
    (X : Sch R) [LocallyOfFiniteType X.scheme.hom] (x : X.pt f) :
    (𝓝 x).HasBasis p (fun i => {y | X.map _ (hq i) y = X.map _ (hq i) x}) := by
  obtain ⟨c,hc⟩ := X.exists_affChart_contains x
  obtain ⟨x,rfl⟩ := (c.contains_iff_range _).mp hc
  rw [← (c.isOpenEmbedding f).map_nhds_eq, hasBasis_iff]
  intro V
  rw [mem_map]
  constructor
  · intro h
    obtain ⟨i,⟨hi,nt⟩,hV⟩ :=
      (basis_spec q hq (basis_nontrivial q hb) c.finiteType x).mem_iff.mp h
    have := IsLocalHom.of_surjective _ (hs i hi)
    have := IsLocalRing.of_surjective _ (hs i hi)
    refine ⟨i, hi, fun y (hy : X.map _ (hq i) y = _) => ?_⟩
    have cy : c.contains y :=
      (c.contains_map_local_iff y _ (hq i)).mp (hy.symm ▸ c.contains_map hc _ (hq i))
    obtain ⟨z,rfl⟩ := (c.contains_iff_range _).mp cy
    rw [← c.hom.naturality, ← c.hom.naturality] at hy
    exact hV (c.hom.app_injective_of_mono _ hy)
  · rintro ⟨i,hi,hV⟩
    refine (basis_spec q hq hb c.finiteType x).mem_iff.mpr ⟨i,hi,fun y hy => hV ?_⟩
    rw [_root_.Set.mem_ofPred, ← c.hom.naturality, ← c.hom.naturality]
    exact congrArg _ hy

omit hb

variable (X : Sch R) [LocallyOfFiniteType X.scheme.hom]

theorem eventually_map_eq {g : R →+* S} (i : T →+* S) (h : i.comp f = g)
    (hk : (RingHom.ker i : Set T) ∈ 𝓝 0) (x : X.pt f) :
    ∀ᶠ y in 𝓝 x, X.map i h y = X.map i h x := by
  obtain ⟨c,hc⟩ := X.exists_affChart_contains x
  obtain ⟨x,rfl⟩ := (c.contains_iff_range _).mp hc
  obtain ⟨n,v,hv⟩ := exists_generates c.finiteType
  rw [← (c.isOpenEmbedding f).map_nhds_eq, eventually_map]
  have e (j) : ∀ᶠ y in 𝓝 x, i (evalCoords v y j) = i (evalCoords v x j) := by
    have ht : Tendsto (fun y => evalCoords v y j - evalCoords v x j) (𝓝 x) (𝓝 0) := by
      rw [← sub_self (evalCoords v x j)]
      exact ((continuous_spec (v j)).tendsto x).sub tendsto_const_nhds
    filter_upwards [ht hk] with y hy
    exact sub_eq_zero.mp ((map_sub i _ _).symm.trans hy)
  filter_upwards [eventually_all.mpr e] with y hy
  rw [← c.hom.naturality, ← c.hom.naturality]
  exact congrArg _ (hv.injective_evalCoords (funext hy))

theorem discrete_pt [DiscreteTopology T] (f : R →+* T) : DiscreteTopology (X.pt f) := by
  rw [discreteTopology_iff_singleton_mem_nhds]
  intro x
  have h := X.eventually_map_eq (g := f) (.id T) rfl (by simp [nhds_discrete]) x
  simp only [X.map_id] at h
  exact h

end Sch

namespace GS

variable (G : GS R) [G.LocallyFiniteType] [IsLocalRing T] [IsOpenUnits T]

theorem hasBasis_congruence (q : ∀ i, T →+* U i) (hq : ∀ i, (q i).comp f = g i)
    (hb : (𝓝 0).HasBasis p (fun i => (RingHom.ker (q i) : Set T)))
    (hs : ∀ i, p i → Function.Surjective (q i)) :
    (𝓝 0).HasBasis p (fun i => ((G.map _ (hq i)).ker : Set (G.pt f))) := by
  have : LocallyOfFiniteType G.space.scheme.hom :=
    (inferInstance : LocallyOfFiniteType G.scheme.hom)
  refine (G.space.hasBasis_congruence q hq hb hs (0 : G.pt f)).congr
    (fun _ => Iff.rfl) (fun i _ => ?_)
  change {x | G.map _ (hq i) x = G.map _ (hq i) 0} = _
  rw [map_zero]
  rfl

theorem discrete_pt [DiscreteTopology T] (f : R →+* T) : DiscreteTopology (G.pt f) := by
  have : LocallyOfFiniteType G.space.scheme.hom :=
    (inferInstance : LocallyOfFiniteType G.scheme.hom)
  exact G.space.discrete_pt f

end GS
end BSD.Common

end

end OAI.NumberTheory.BirchSwinnertonDyer
