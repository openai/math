module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageOps
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Parametrizations by whole stages -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

namespace Stage

variable {M : Stage X} {N : Stage Y} {P : Stage Z} {Q : Stage W}
variable {x : X} {y : Y} {z : Z}
variable {f : X → Y} {g : Y → Z}

/-- Smooth embedding, diffeomorphism to open range. -/
structure Window (M : Stage X) (N : Stage Y) (f : X → Y) : Prop where
  inj : Injective f
  «local» : ∀ x, ∃ g, M.LocalIso N f g x

namespace Window

theorem smooth (h : M.Window N f) : M.Smooth N f :=
  fun x => (h.local x).choose_spec.smooth

theorem continuous (h : M.Window N f) : Continuous f := h.smooth.continuous

theorem homeo (h : M.Window N f) : IsLocalHomeomorph f :=
  LocalHomeo.isLocalHomeomorph fun x => ⟨_,(h.local x).choose_spec.homeo⟩

theorem openMap (h : M.Window N f) : IsOpenMap f := h.homeo.isOpenMap

theorem isOpen_range (h : M.Window N f) : IsOpen (range f) := h.openMap.isOpen_range

theorem localIso_of (h : M.Window N f) {g : Y → X}
    (hg : g ∘ f =ᶠ[𝓝 x] id) : M.LocalIso N f g x := by
  obtain ⟨_,hx⟩ := h.local x
  exact hx.congr .rfl (hx.homeo.symm_eq hg)

theorem localIso [Nonempty X] (h : M.Window N f) (x : X) :
    M.LocalIso N f (invFun f) x :=
  h.localIso_of <| Eventually.of_forall (leftInverse_invFun h.inj)

theorem smoothAt_inv [Nonempty X] (h : M.Window N f) (hy : y ∈ range f) :
    N.SmoothAt M (invFun f) y := by
  obtain ⟨x,rfl⟩ := hy
  exact (h.localIso x).smooth_inv

theorem bijective (h : M.Window N f) (x : X) : Bijective (M.D N f x) :=
  (h.local x).choose_spec.bijective

theorem dim_eq (h : M.Window N f) (x : X) : M.dim x = N.dim (f x) :=
  (h.local x).choose_spec.dim_eq

theorem openEmbedding (h : M.Window N f) : Topology.IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap h.continuous h.inj h.openMap

variable (M) in
theorem refl : M.Window M (fun x => x) :=
  ⟨injective_id, fun x => ⟨_, LocalIso.refl M x⟩⟩

theorem trans (h : M.Window N f) (k : N.Window P g) :
    M.Window P (fun x => g (f x)) :=
  ⟨k.inj.comp h.inj, fun x =>
    ⟨_, (h.local x).choose_spec.trans (k.local (f x)).choose_spec⟩⟩

theorem trans_map (h : M.Window N f) {e : OpenPartialHomeomorph Y Z}
    (k : N.Map P e) (he : ∀ x, f x ∈ e.source) :
    M.Window P (fun x => e (f x)) :=
  ⟨fun _ _ e' => h.inj <| e.injOn (he _) (he _) e',
   fun x => ⟨_, (h.local x).choose_spec.trans (k.localIso (he x))⟩⟩

theorem prod (h : M.Window N f) {g : Z → W} (k : P.Window Q g) :
    (M.prod P).Window (N.prod Q) (fun p => (f p.1, g p.2)) :=
  ⟨h.inj.prodMap k.inj, fun p =>
    ⟨_, (h.local p.1).choose_spec.prod (k.local p.2).choose_spec⟩⟩

theorem linear (a : E ≃ₗ[ℝ] F) : (Room E).Window (Room F) a :=
  ⟨a.injective, fun t => ⟨_, LocalIso.linear a t⟩⟩

theorem cancel (k : N.Window P g) :
    M.Window P (fun x => g (f x)) ↔ M.Window N f := by
  refine ⟨fun h => ⟨?_,fun x => ?_⟩, fun h => h.trans k⟩
  · exact fun _ _ he => h.inj (congrArg g he)
  let : Nonempty Y := ⟨f x⟩
  obtain ⟨_,hx⟩ := h.local x
  exact ⟨_, (hx.trans (k.localIso (f x)).symm).congr
    (Eventually.of_forall fun _ => leftInverse_invFun k.inj _) .rfl⟩

theorem smoothAt_iff (k : N.Window P g) :
    M.SmoothAt P (fun x => g (f x)) x ↔ M.SmoothAt N f x := by
  refine ⟨fun h => ?_, fun h => h.trans k.smooth.smoothAt⟩
  let : Nonempty Y := ⟨f x⟩
  exact (h.trans (k.localIso (f x)).smooth_inv).congr
    (Eventually.of_forall fun _ => leftInverse_invFun k.inj _)

end Window

variable (M) in
theorem window_cut (U : Opens X) : (M.cut U).Window M Subtype.val :=
  ⟨Subtype.val_injective, M.localIso_cut U⟩

theorem Map.window {e : OpenPartialHomeomorph X Y}
    (h : M.Map N e) (hs : e.source = univ) : M.Window N e :=
  (Window.refl M).trans_map h (by simp [hs])

variable (M)

open OpenPartialHomeomorph in
private theorem exists_window_inner {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {u : Set X} (hu : u ∈ 𝓝 x) (he : M.dim x = Module.finrank ℝ H) :
    ∃ f : H → X, (Room H).Window M f ∧ f 0 = x ∧ range f ⊆ u := by
  obtain ⟨_,_,h,_⟩ := M.exists_chart_of_dim x (0 : H) he
  obtain ⟨e,hx,he',rfl,rfl,heu,_⟩ := h.exists_map_sub hu univ_mem
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  let b : OpenPartialHomeomorph H H := univBall (e x) r
  have bt : b.target = Metric.ball (e x) r := univBall_target _ hr
  have bs : b.source = univ := univBall_source _ _
  have bw : (Room H).Window (Room H) b := by
    refine Map.window ?_ bs
    constructor
    · exact fun t _ => smooth_room_iff.mpr contDiff_univBall t
    · intro y hy
      rw [bt] at hy
      exact smoothAt_room_iff.mpr <|
        (Metric.isOpen_ball.eventually_mem hy).mono fun t ht =>
          contDiffOn_univBall_symm.contDiffAt (Metric.isOpen_ball.mem_nhds ht)
  rw [← bt] at hb
  have bi (t : H) : b t ∈ e.target := hb (b.map_source (by rw [bs]; trivial))
  refine ⟨_, bw.trans_map he'.symm bi, ?_, ?_⟩
  · exact (congrArg _ (univBall_apply_zero ..)).trans (e.left_inv hx)
  · rintro _ ⟨t,rfl⟩
    exact heu (e.map_target (bi t))

/-- A chart defined on a whole vector space, with prescribed 1-jet at zero,
inside any given neighborhood. -/
theorem exists_window_D {u : Set X} (hu : u ∈ 𝓝 x) (a : E ≃ₗ[ℝ] M.Tx x) :
    ∃ f : E → X, (Room E).Window M f ∧ f 0 = x ∧ range f ⊆ u ∧
      (Room E).DTo M f 0 x = a := by
  let H := EuclideanSpace ℝ (Fin (M.dim x))
  obtain ⟨g,w,h0,hru⟩ := M.exists_window_inner (H := H) hu finrank_euclideanSpace_fin.symm
  let b : H ≃ₗ[ℝ] M.Tx x := (w.localIso 0).equivTo h0
  let c := a.trans b.symm
  refine ⟨_, (Window.linear c).trans w, by rw [map_zero,h0], ?_, ?_⟩
  · rintro _ ⟨_,rfl⟩
    exact hru (mem_range_self _)
  rw [((Window.linear c).smooth 0).DTo_trans (w.smooth 0) (map_zero c) h0,
      DTo_room, show (Room E).D (Room H) c 0 = _ from D_linear c.toLinearMap 0]
  exact LinearMap.ext fun v => b.apply_symm_apply (a v)

theorem exists_window_of_dim {u : Set X} (hu : u ∈ 𝓝 x)
    (he : M.dim x = Module.finrank ℝ E) :
    ∃ f : E → X, (Room E).Window M f ∧ f 0 = x ∧ range f ⊆ u := by
  obtain ⟨f,w,h0,hr,_⟩ := M.exists_window_D hu
    (LinearEquiv.ofFinrankEq (R := ℝ) E (M.Tx x) he.symm)
  exact ⟨f,w,h0,hr⟩

theorem exists_window {u : Set X} (hu : u ∈ 𝓝 x) :
    ∃ f, (Room (Fin (M.dim x) → ℝ)).Window M f ∧ f 0 = x ∧ range f ⊆ u :=
  M.exists_window_of_dim hu (by simp)

section
include M

theorem locallyCompactSpace : LocallyCompactSpace X := by
  have := M.t2
  have : WeaklyLocallyCompactSpace X := by
    refine ⟨fun x => ?_⟩
    obtain ⟨f,w,h0,_⟩ := M.exists_window (x := x) univ_mem
    obtain ⟨s,hc,hs⟩ := exists_compact_mem_nhds (0 : Fin (M.dim x) → ℝ)
    exact ⟨f '' s, hc.image w.continuous, by simpa only [h0] using w.openMap.image_mem_nhds hs⟩
  infer_instance

theorem locallyPathConnectedSpace : LocallyPathConnectedSpace X := by
  refine ⟨fun x => ⟨fun u => ⟨fun hu => ?_, ?_⟩⟩⟩
  · obtain ⟨f,w,h0,hr⟩ := M.exists_window hu
    exact ⟨range f, ⟨w.isOpen_range.mem_nhds ⟨0,h0⟩, isPathConnected_range w.continuous⟩, hr⟩
  · rintro ⟨_,⟨h,_⟩,hs⟩
    exact mem_of_superset h hs

end
variable {M}

namespace Window

variable {A : Type*} [Zero A] {a : X → A} {b : Y → A}

theorem support_extend (h : M.Window N f) (a : X → A) :
    support (extend f a 0) = f '' support a := by
  ext y; constructor
  · intro hy
    by_cases h' : y ∈ range f
    · obtain ⟨x,rfl⟩ := h'
      rw [mem_support,h.inj.extend_apply] at hy
      exact ⟨x,hy,rfl⟩
    · exact (hy (extend_apply' a (0 : Y → A) y h')).elim
  · rintro ⟨x,hx,rfl⟩
    rwa [mem_support,h.inj.extend_apply]

theorem tsupport_extend (h : M.Window N f) (ha : HasCompactSupport a) :
    tsupport (extend f a 0) = f '' tsupport a := by
  have := N.t2
  rw [tsupport, h.support_extend]
  exact le_antisymm (closure_minimal (image_mono subset_closure)
    (ha.image h.continuous).isClosed)
    (image_closure_subset_closure_image h.continuous)

theorem compact_extend (h : M.Window N f) (ha : HasCompactSupport a) :
    HasCompactSupport (extend f a 0) := by
  rw [HasCompactSupport,h.tsupport_extend ha]
  exact ha.image h.continuous

theorem smoothAt_extend (h : M.Window N f) {a : X → Z}
    (ha : M.SmoothAt P a x) (b : Y → Z) :
    N.SmoothAt P (extend f a b) (f x) := by
  rw [(h.local x).choose_spec.smoothAt_iff]
  simpa only [h.inj.extend_apply]

theorem smooth_extend [Zero Z] (h : M.Window N f) {a : X → Z}
    (ha : M.Smooth P a) (hc : HasCompactSupport a) :
    N.Smooth P (extend f a 0) := by
  intro y
  by_cases h' : y ∈ tsupport (extend f a 0)
  · rw [h.tsupport_extend hc] at h'
    obtain ⟨x,_,rfl⟩ := h'
    exact h.smoothAt_extend (ha x) _
  · exact (N.smoothAt_const P).congr (notMem_tsupport_iff_eventuallyEq.mp h').symm

theorem tsupport_comp (h : M.Window N f) (b : Y → A) :
    tsupport (fun x => b (f x)) = f ⁻¹' tsupport b :=
  (h.openMap.preimage_closure_eq_closure_preimage h.continuous (support b)).symm

theorem compact_preimage (h : M.Window N f) {s : Set Y}
    (hc : IsCompact s) (hs : s ⊆ range f) : IsCompact (f ⁻¹' s) := by
  rwa [h.openEmbedding.isEmbedding.isCompact_iff,image_preimage_eq_of_subset hs]

theorem compact_comp (h : M.Window N f)
    (hb : HasCompactSupport b) (hs : tsupport b ⊆ range f) :
    HasCompactSupport (fun x => b (f x)) := by
  rw [HasCompactSupport,h.tsupport_comp]
  exact h.compact_preimage hb hs

end Window
end Stage
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
