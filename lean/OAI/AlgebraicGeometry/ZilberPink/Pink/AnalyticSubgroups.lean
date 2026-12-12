module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ExponentialMaps

/-!
# Analytic subgroups
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

section Warm

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

def warm (S : Subgroup G) : Subgroup G :=
  (Subgroup.connectedComponentOfOne S).map S.subtype

lemma warm_le (S : Subgroup G) : warm S ≤ S := by
  rintro _ ⟨x,-,rfl⟩; exact x.property

lemma mem_warm (S : Subgroup G) (x : S) : x.val ∈ warm S ↔ x ∈ connectedComponent 1 := by
  refine ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨y,h,e⟩
  exact (show y = x from Subtype.ext e) ▸ h

lemma connected_warm (S : Subgroup G) : IsConnected (SetLike.coe (warm S)) :=
  isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

lemma warm_map {S : Subgroup G} {T : Subgroup H}
    (f : G →* H) (c : Continuous f) (h : S ≤ T.comap f) :
    warm S ≤ (warm T).comap f := by
  rintro _ ⟨x,hx,rfl⟩
  let g : S → T := fun a => ⟨f a,h a.property⟩
  have c' : Continuous g := (c.comp continuous_subtype_val).subtype_mk _
  have e : g 1 = 1 := Subtype.ext (map_one f)
  exact (mem_warm T (g x)).mpr (e ▸ c'.mapsTo_connectedComponent 1 hx)

lemma warm_mono : Monotone (warm (G := G)) :=
  fun _ _ h => warm_map (.id _) continuous_id h

end Warm

namespace RealApproximation

open scoped Matrix.Norms.Operator

variable {n : Type} [Fintype n] [DecidableEq n] (S : LieSubalgebra ℂ (Matrix n n ℂ))

scoped instance : ContinuousSMul ℝ S :=
  inferInstanceAs (ContinuousSMul ℝ (S.toSubmodule.restrictScalars ℝ))

private lemma uniform (E : Type) [NormedAddCommGroup E] : IsUniformAddGroup E := inferInstance

scoped instance : IsUniformAddGroup S := uniform S

scoped instance : CompleteSpace S := FiniteDimensional.complete ℂ _

end RealApproximation

namespace QGrp

open scoped RealApproximation Matrix.Norms.Operator

variable {G H : QGrp}

structure AnalyticSubgroup (S : Subgroup G) (V : Submodule ℝ G.lie) : Prop where
  ex {X} : X ∈ V → G.ex X ∈ S
  near : ∀ᶠ X in 𝓝 0, G.ex X ∈ S → X ∈ V

namespace AnalyticSubgroup

variable {S T : Subgroup G} {V W : Submodule ℝ G.lie}

lemma top : AnalyticSubgroup (G := G) ⊤ ⊤ := ⟨fun _ => trivial, .of_forall fun _ _ => trivial⟩

lemma near_iff (h : AnalyticSubgroup S V) : ∀ᶠ X in 𝓝 0, G.ex X ∈ S ↔ X ∈ V :=
  h.near.mono fun _ e => ⟨e,h.ex⟩

lemma ln (h : AnalyticSubgroup S V) : ∀ᶠ g in 𝓝 1, g ∈ S ↔ G.ln g ∈ V := by
  rw [eventually_one]
  filter_upwards [G.ln_ex,h.near_iff] with X e hX
  rwa [e]

def lift (h : AnalyticSubgroup S V) (X : V) : S := ⟨G.ex X.val,h.ex X.property⟩

lemma lift_zero (h : AnalyticSubgroup S V) : h.lift 0 = 1 := Subtype.ext G.ex_zero

lemma continuous_lift (h : AnalyticSubgroup S V) : Continuous h.lift :=
  (G.continuous_ex.comp continuous_subtype_val).subtype_mk _

lemma tendsto_lift (h : AnalyticSubgroup S V) : Tendsto h.lift (𝓝 0) (𝓝 1) :=
  h.lift_zero ▸ h.continuous_lift.tendsto 0

lemma near_lift (h : AnalyticSubgroup S V) (p : S → Prop) :
    (∀ᶠ g in 𝓝 1, p g) ↔ ∀ᶠ X in 𝓝 0, p (h.lift X) := by
  refine ⟨fun e => h.tendsto_lift.eventually e,fun e => ?_⟩
  rw [nhds_subtype] at e
  obtain ⟨U,hU,hp⟩ := e
  have t : Tendsto (fun g : S => g.val) (𝓝 1) (𝓝 1) := continuous_subtype_val.tendsto _
  filter_upwards [t.eventually G.ex_ln,t.eventually h.ln,(G.tendsto_ln.comp t).eventually hU]
    with g he hl hu
  let X : V := ⟨_,hl.mp g.property⟩
  have : h.lift X = g := Subtype.ext he
  exact this ▸ hp hu

lemma comp_lift (h : AnalyticSubgroup S V) (X) : h.lift X ∈ connectedComponent 1 :=
  letI : PreconnectedSpace V := ⟨convex_univ.isPreconnected⟩
  h.lift_zero ▸ (isPreconnected_range h.continuous_lift).subset_connectedComponent
    (mem_range_self 0) (mem_range_self _)

lemma heated (h : AnalyticSubgroup S V) : AnalyticSubgroup (warm S) V :=
  ⟨fun hx => ⟨_,h.comp_lift ⟨_,hx⟩,rfl⟩,h.near.mono fun _ e hg => e (warm_le _ hg)⟩

lemma warm_le_of_ex (h : AnalyticSubgroup S V) (e : ∀ X ∈ V, G.ex X ∈ T) :
    warm S ≤ T := by
  let K := T.comap S.subtype
  have o : IsOpen (SetLike.coe K) :=
    K.isOpen_of_mem_nhds ((h.near_lift (· ∈ K)).mpr (.of_forall fun X => e _ X.property))
  have c : IsClopen (SetLike.coe K) := ⟨K.isClosed_of_isOpen o,o⟩
  rintro _ ⟨x,hx,rfl⟩
  exact c.connectedComponent_subset K.one_mem hx

lemma open_comp (h : AnalyticSubgroup S V) : IsOpen (connectedComponent (1 : S)) :=
  (Subgroup.connectedComponentOfOne S).isOpen_of_mem_nhds
    ((h.near_lift _).mpr (.of_forall h.comp_lift))

lemma intermediate (h : AnalyticSubgroup S V) (l : warm S ≤ T) (u : T ≤ S) : AnalyticSubgroup T V :=
  ⟨fun hx => l (h.heated.ex hx), h.near.mono fun _ e hg => e (u hg)⟩

lemma inf (h : AnalyticSubgroup S V) (k : AnalyticSubgroup T W) : AnalyticSubgroup (S ⊓ T) (V ⊓ W) where
  ex hx := ⟨h.ex hx.1,k.ex hx.2⟩
  near := by
    filter_upwards [h.near,k.near] with X e f hg using ⟨e hg.1,f hg.2⟩

lemma mem_iff (h : AnalyticSubgroup S V) (X) :
    X ∈ V ↔ ∀ t : ℝ, G.ex (t • X) ∈ S := by
  refine ⟨fun hx t => h.ex (V.smul_mem _ hx),fun e => ?_⟩
  have l : Tendsto (fun t : ℝ => t • X) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto _root_.id (𝓝[≠] (0 : ℝ)) (𝓝 0)).smul_const X)
  obtain ⟨t,ht,ne⟩ := ((l.eventually h.near).and self_mem_nhdsWithin).exists
  exact (V.smul_mem_iff (show t ≠ 0 from ne)).mp (ht (e _))

lemma warm_le_iff (h : AnalyticSubgroup S V) (k : AnalyticSubgroup T W) : warm S ≤ T ↔ V ≤ W :=
  ⟨fun le _ hx => (k.mem_iff _).mpr (fun _ => le (h.heated.ex (V.smul_mem _ hx))),
    fun le => h.warm_le_of_ex (fun _ hx => k.ex (le hx))⟩

lemma comap (h : AnalyticSubgroup S V) (f : H.Hom G) :
    AnalyticSubgroup (S.comap f.hom) (V.comap (f.d.toLinearMap.restrictScalars ℝ)) where
  ex {X} hx := by
    rw [Subgroup.mem_comap, f.map_ex]; exact h.ex hx
  near := by
    have t : Tendsto f.d (𝓝 0) (𝓝 0) := map_zero f.d ▸
      f.d.toLinearMap.continuous_of_finiteDimensional.tendsto 0
    filter_upwards [t.eventually h.near] with X e
    rw [Subgroup.mem_comap, f.map_ex]; exact e

lemma map_warm (h : AnalyticSubgroup S V) {T : Subgroup H} {W} (k : AnalyticSubgroup T W) (f : G.Hom H)
    (e : V.map (f.d.toLinearMap.restrictScalars ℝ) = W) :
    (warm S).map f.hom = warm T := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr
    ((h.warm_le_iff (k.heated.comap f)).mpr (Submodule.map_le_iff_le_comap.mp e.le)))
    (k.warm_le_of_ex ?_)
  rw [← e]
  rintro _ ⟨X,hx,rfl⟩
  exact ⟨_,h.heated.ex hx,f.map_ex X⟩

end AnalyticSubgroup

lemma steam_slice {S : Subgroup (GL G.n ℂ)} (hc : ZClosed (SetLike.coe S)) :
    AnalyticSubgroup (S.comap G.sub.subtype) ((G.slice S).restrictScalars ℝ) :=
  ⟨fun hx => OAI.NumberTheory.Transcendence.Exponential.Flow.Bridge.cexp_mem hc hx,
    (ex_mem_local (G := G) hc).mono fun _ e => e.mp⟩

lemma QSub.steam (S : G.QSub) :
    AnalyticSubgroup S.inside (S.skin.restrictScalars ℝ) :=
  steam_slice S.closed
