module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.MotionOne
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Trace

/-!
# Trace in families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

set_option autoImplicit false

open Sing Set _root_.Topology Topology Filter
open Common
open scoped Common.Analytic

namespace PathSys

lemma flat_of_eventually {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    {F : X → Type} (t : PathSys F) {s : ∀ x, F x}
    (h : ∀ x, ∀ᶠ y in 𝓝 x, ∃ p : PathQ x y, t.along p (s x) = s y) :
    t.Flat s := by
  intro a b p
  let g x : PathQ x b := .mk (PathConnectedSpace.somePath _ _)
  have hf : IsLocallyConstant (fun x => t.along (g x) (s x)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [h x] with y hy
    obtain ⟨q,hq⟩ := hy
    rw [Subsingleton.elim (g x) (q.trans (g y)), along_trans, hq]
  have e := hf.apply_eq_of_preconnectedSpace a b
  rwa [Subsingleton.elim (g a) p, Subsingleton.elim (g b) (.refl b), along_refl] at e

end PathSys

variable {M : Type} [AddCommGroup M]

namespace Scene

variable {Y : Type} [TopologicalSpace Y]

/-- Point orientation class in absolute cohomology. -/
abbrev pointB (A : Scene Y) (y : Y) (m : M) : Betti Y M :=
  (kι _ M).H (A.orientation.point y m)

/-- Around a closed subset defined by mapping locally to a point, lift the
point class. We only record the absolute class and its effect on test fibers. -/
lemma lift_pointB (A : Scene Y) (y : Y) (m : M)
    {T : Type} [TopologicalSpace T] [NormalSpace T]
    {U Z : Set T} (ho : IsOpen U) (hc : IsClosed Z)
    {f : T → Y} (hf : ContinuousOn f U) (he : U ∩ f ⁻¹' {y} = Z) :
    ∃ a : Betti T M, ∀ {W : Type} [TopologicalSpace W] (B : Scene W)
      (w : W) (i : W → T) (hi : Continuous i)
      (_ : i ⁻¹' Z = {w}) (_ : ∃ g, B.LocalIso A (f ∘ i) g w),
      bPull hi M a = B.pointB w m := by
  have sub : Z ⊆ U := he ▸ inter_subset_left
  have h : (U.domRestrict f) ⁻¹' {y} = (Subtype.val : U → T) ⁻¹' Z := by
    ext x
    rw [← he]
    exact ⟨fun h => ⟨x.property,h⟩, And.right⟩
  obtain ⟨a,ha⟩ := (kPullIn_qi ho.isOpenEmbedding_subtypeVal hc
    (by rw [Subtype.range_val]; exact sub) rfl M).surjective
      ((kPullIn hf.domRestrict h.subset M).H (A.orientation.point y m))
  refine ⟨(kι _ M).H a, ?_⟩
  rintro W _ B w i hi hw ⟨g,hg⟩
  rw [pointB, ← kι_kPull_H hi (tendsto_outside.mpr hw.subset)]
  congr 1
  let V : TopologicalSpace.Opens W := ⟨_, ho.preimage hi⟩
  let w' : V := ⟨w, sub ((hw.symm.subset) (mem_singleton w))⟩
  have ew : (Subtype.val : V → W) ⁻¹' {w} = {w'} :=
    Set.ext fun x => (Subtype.ext_iff (a1 := x) (a2 := w')).symm
  have := B.metrizableSpace
  obtain ⟨g',cut⟩ := B.localIso_cut V w'
  apply (kPullIn_qi V.2.isOpenEmbedding_subtypeVal isClosed_singleton
    (singleton_subset_iff.mpr ⟨w',rfl⟩) ew M).injective
  rw [(B.cut V).orientation.kPullIn_point _ _ ew cut.preservesAt]
  let j : V → U := fun x => ⟨i x,x.property⟩
  have hj : Continuous j := (hi.comp continuous_subtype_val).subtype_mk _
  have hj' : j ⁻¹' (Subtype.val ⁻¹' Z) = {w'} :=
    (show (Subtype.val : V → W) ⁻¹' (i ⁻¹' Z) = _ by rw [hw, ew])
  unfold kPullIn at *
  rw [kPull_kPull_H]
  refine (kPull_kPull_H hj continuous_subtype_val (tendsto_outside.mpr hj'.subset)
    (tendsto_outside.mpr (Subset.refl _)) a).symm.trans ?_
  rw [ha, kPull_kPull_H]
  exact (B.cut V).orientation.kPullIn_point _ (hf.domRestrict.comp hj)
    (by rw [preimage_comp, h, hj']) (cut.trans hg).preservesAt m

lemma classic_of_pointB {V : Type} [TopologicalSpace V]
    [CompactSpace Y] [CompactSpace V] (A : Scene Y) (B : Scene V) {n : ℕ}
    (hy : ∀ y, A.dim y = n) (hv : ∀ v, B.dim v = n)
    (f : (Betti Y M).Hom (Betti V M))
    (h : ∀ y m, ∃ v, f (A.pointB y m) = B.pointB v m) (a : Betti Y M) :
    B.orientation.classic M (f a) = A.orientation.classic M a := by
  rw [← kι_kFull_H cocompact_eq_bot a]
  generalize (kFull _ M).H a = x
  induction x using A.orientation.compact_induction hy with
  | low i hi x hx =>
    have dx := (kι _ M).H.deg₀ hx
    rw [← A.orientation.classic_part hy, ← B.orientation.classic_part hv,
      dx.eq_zero hi.ne', (f.deg₀ dx).eq_zero hi.ne', map_zero, map_zero]
  | pt y m =>
    rw [Stage.Orientation.pointC_eq, kι_kIncl_H]
    obtain ⟨v,e⟩ := h y m
    unfold pointB at e
    rw [e, A.orientation.classic_point hy, B.orientation.classic_point hv]
  | add x y hx hy => simp only [map_add, hx, hy]

end Scene

open TopologicalSpace

namespace QP

variable {R : Type} [CommRing R] {X : QP R}
  {B : Type} [TopologicalSpace B] {σ : Param R B}

abbrev pointB (X : QP R) (r : R →+* ℂ) (x : X.pt r) (m : M) : X.B r M :=
  (X.scene r).pointB x m

lemma point_lift [MetrizableSpace B]
    (z : ∀ b, X.pt (σ b))
    (hz : Continuous (Y := X.space.total σ) (fun b => ⟨b,z b⟩))
    {U : Set (X.space.total σ)} (ho : IsOpen U) (hU : ∀ b, (⟨b,z b⟩ : X.space.total σ) ∈ U)
    {n : ℕ} (v : X.space.total σ → Fin n → ℂ) (hv : ContinuousOn v U)
    (hi : ∀ b x, (⟨b,x⟩ : X.space.total σ) ∈ U → v ⟨b,x⟩ = v ⟨b,z b⟩ → x = z b)
    (hl : ∀ b, ∃ g, (X.scene (σ b)).LocalIso (Salon (Fin n → ℂ))
      (fun x => v ⟨b,x⟩) g (z b))
    (m : M) :
    ∃ a, ∀ b, X.toFiber σ M b a = X.pointB _ (z b) m := by
  let Z : Set (X.space.total σ) := {x | x = ⟨x.1,z x.1⟩}
  have hc : IsClosed Z :=
    isClosed_eq continuous_id (hz.comp (X.space.continuous_projTotal σ))
  let f (x : X.space.total σ) := v x + - v ⟨x.1,z x.1⟩
  have hf : ContinuousOn f U := hv.add
    ((hv.comp_continuous hz hU).comp (X.space.continuous_projTotal σ)).continuousOn.neg
  have zmem (b : B) (x) : (⟨b,x⟩ : X.space.total σ) ∈ Z ↔ x = z b :=
    (X.space.isEmbedding_incl σ b).injective.eq_iff
  have he : U ∩ f ⁻¹' {0} = Z := by
    ext ⟨b,x⟩
    rw [zmem]
    simp [f, ← sub_eq_add_neg,sub_eq_zero]
    exact ⟨fun ⟨hx,h⟩ => hi b x hx h, by rintro rfl; exact ⟨hU _,rfl⟩⟩
  obtain ⟨a,ha⟩ := (Salon _).lift_pointB _ m ho hc hf he
  refine ⟨a, fun b => ha (X.scene (σ b)) (z b) (X.space.incl σ b)
    (X.space.continuous_incl σ b) (Set.ext fun _ => zmem _ _) ?_⟩
  obtain ⟨g,hg⟩ := hl b
  exact ⟨_,hg.trans (.translate (- v ⟨b,z b⟩) _)⟩

lemma point_lift_local [MetrizableSpace B] [LocallyPathConnectedSpace B]
    (z : ∀ b, X.pt (σ b))
    (hz : Continuous (Y := X.space.total σ) (fun b => ⟨b,z b⟩))
    (m : M) (b : B) :
    ∃ s ∈ 𝓝 b, PathConnectedSpace s ∧
      ∃ a, ∀ i : s, X.toFiber (σ.pull Subtype.val continuous_subtype_val) M i a =
        X.pointB _ (z i) m := by
  obtain ⟨c,n,v,hx,_⟩ := X.space.exists_etale_chart (z b)
  obtain ⟨e,h,he,hs⟩ := c.exists_total_homeo v (σ := σ) (x := ⟨b,z b⟩) hx
  obtain ⟨s,⟨hsb,hps⟩,k⟩ := (path_connected_basis b).mem_iff.mp
    (hz.continuousAt (e.open_source.mem_nhds h))
  have pb := X.space.topPB_pullTotal σ (Subtype.val : s → B) continuous_subtype_val
  refine ⟨s,hsb,isPathConnected_iff_pathConnectedSpace.mp hps, ?_⟩
  refine point_lift (σ := σ.pull Subtype.val continuous_subtype_val) (fun i : s => z i)
    (by apply pb.continuous; exact hz.comp continuous_subtype_val; exact continuous_id)
    (e.open_source.preimage pb.continuous_fst) (by intro i; exact k i.property)
    (fun x => c.coords v x.2) ?_ ?_ ?_ m
  · have hc := e.continuousOn.snd.comp pb.continuous_fst.continuousOn (mapsTo_preimage _ _)
    rw [he] at hc
    exact hc
  · intro i x hx h
    apply (X.space.isEmbedding_incl σ i).injective
    exact e.injOn hx (k i.property) (by rw [he]; exact Prod.ext rfl h)
  · intro i
    obtain ⟨e',h',eq,_,he'⟩ := c.exists_chart v (hs _ (k i.property))
    exact ⟨_, eq ▸ he'.sceneMap.localIso h'⟩

namespace Threaded

variable (h : X.Threaded σ)

lemma flat_point_sc [MetrizableSpace B] [LocallyPathConnectedSpace B]
    [SimplyConnectedSpace B] (z : ∀ b, X.pt (σ b))
    (hz : Continuous (Y := X.space.total σ) (fun b => ⟨b,z b⟩)) (m : M) :
    (h.transport M).Flat (fun b => X.pointB _ (z b) m) := by
  apply PathSys.flat_of_eventually
  intro b
  obtain ⟨s,hb,_,a,ha⟩ := point_lift_local z hz m b
  filter_upwards [hb] with c hc
  let x : s := ⟨b,mem_of_mem_nhds hb⟩
  let y : s := ⟨c,hc⟩
  let p : PathQ x y := .mk (PathConnectedSpace.somePath _ _)
  refine ⟨p.push continuous_subtype_val, ?_⟩
  exact (congrArg _ (ha x).symm).trans
    ((h.motionQ_restrict M continuous_subtype_val p a).trans (ha y))

lemma flat_point (z : ∀ b, X.pt (σ b))
    (hz : Continuous (Y := X.total σ) (fun b => ⟨b,z b⟩)) (m : M) :
    (h.transport M).Flat (fun b => X.pointB _ (z b) m) := by
  apply PathSys.flat_of_interval
  intro p hp
  have : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc _ _).locallyPathConnectedSpace _
  rw [transport_comap]
  refine (h.pull p hp).flat_point_sc (fun i => z (p i)) ?_ m
  apply (X.space.topPB_pullTotal σ p hp).continuous
  · exact hz.comp hp
  · exact continuous_id

include h

lemma section_through [MetrizableSpace B] [ContractibleSpace B] {b : B} (x : X.pt (σ b)) :
    ∃ z : ∀ b, X.pt (σ b), z b = x ∧
      Continuous (Y := X.total σ) (fun b => ⟨b,z b⟩) := by
  obtain ⟨e,_⟩ := h.family.iso_const b
  refine ⟨fun c => e.inv.app c (e.hom.app b x), ?_, ?_⟩
  · exact congrArg (fun f => f.app b x) e.hom_inv_id
  · exact e.inv.continuous_total.comp
      ((TopFam.constHomeo B _).symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := e.hom.app b x))))

lemma motionQ_point {a b : B} (p : PathQ a b) (x : X.pt (σ a)) :
    ∃ y, ∀ (M : Type) [AddCommGroup M] (m : M),
      h.motionQ M p (X.pointB _ x m) = X.pointB _ y m := by
  induction p using PathSys.path_induction with
  | step p hp =>
    obtain ⟨z,rfl,hz⟩ := (h.pull p hp).section_through (b := 0) x
    refine ⟨z 1, fun M _ m => ?_⟩
    rw [motionQ_push]
    exact (h.pull p hp).flat_point z hz m PathSys.unitPath

lemma classic_motionQ [X.Proj] {n : ℕ} (d : X.Dim n)
    {a b : B} (p : PathQ a b) (x : X.B (σ a) M) :
    (X.scene (σ b)).orientation.classic M (h.motionQ M p x) =
      (X.scene (σ a)).orientation.classic M x := by
  have dim c : ∀ y, (X.scene (σ c)).dim y = 2 * n := by
    intro y; rw [← Scene.two_cdim, d.cdim y]
  refine Scene.classic_of_pointB _ _ (dim a) (dim b) _ (fun y m => ?_) x
  obtain ⟨v,e⟩ := h.motionQ_point p y
  exact ⟨v,e M m⟩

end Threaded
end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
