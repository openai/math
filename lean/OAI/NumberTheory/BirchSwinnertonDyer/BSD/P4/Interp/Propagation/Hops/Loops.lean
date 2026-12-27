module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Loop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Curve
import Mathlib.Topology.Homotopy.Lifting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Finite loop generation on the low open curve
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops

open Common Scene Ad.RS Set Metric Filter
open scoped BSD.Common.Analytic Topology

open TruncPath

/-- Connectivity of an annulus. -/
public lemma annulus {s : Set ℝ} (hs : IsConnected s) (h : s ⊆ Ioi 0) :
    IsConnected {z : ℂ | ‖z‖ ∈ s} := by
  have e : {z : ℂ | ‖z‖ ∈ s} =
      (fun p => (p.1:ℂ) * p.2) '' (s ×ˢ sphere (0:ℂ) 1) := by
    ext z
    constructor
    · intro hz
      have hp := mem_Ioi.mp (h hz)
      refine ⟨(‖z‖, z / ‖z‖), ⟨hz, ?_⟩, ?_⟩
      · simp [hp.ne']
      · dsimp
        have : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
        field_simp
    · rintro ⟨⟨r, w⟩, ⟨hr, hw⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw
      simpa [hw, abs_of_pos (mem_Ioi.mp (h hr))]
  rw [e]
  exact (hs.prod (isConnected_sphere (by simp) _ zero_le_one)).image _ (by fun_prop)

section Removal
variable {X : Type} [TopologicalSpace X] [ConnectedSpace X]

lemma dense_remove {s : Set X}
    (h : ∀ x, ∀ u ∈ 𝓝 x, ∃ t ∈ 𝓝 x, t ⊆ u ∧ IsConnected (t ∩ s)) :
    IsConnected s := by
  have hd : Dense s := by
    intro x
    refine mem_closure_iff_nhds.mpr fun u hu => ?_
    obtain ⟨t, -, ht, ht'⟩ := h x u hu
    exact ht'.nonempty.mono (inter_subset_inter_left _ ht)
  refine ⟨hd.nonempty, isPreconnected_closed_iff.mpr ?_⟩
  intro a b ha hb hab h₁ h₂
  have e : closure (s ∩ a) ∪ closure (s ∩ b) = univ := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_self_of_subset_left hab,
      hd.closure_eq]
  obtain ⟨x, -, hx, hy⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    isClosed_closure isClosed_closure e.ge (by simpa using h₁.closure) (by simpa using h₂.closure)
  obtain ⟨t, ht, -, ht'⟩ := h x univ univ_mem
  obtain ⟨y, hy', hyy⟩ := isPreconnected_closed_iff.mp ht'.isPreconnected _ _ ha hb
    (inter_subset_right.trans hab)
    (by rw [inter_assoc]; exact mem_closure_iff_nhds.mp hx _ ht)
    (by rw [inter_assoc]; exact mem_closure_iff_nhds.mp hy _ ht)
  exact ⟨y, hy'.2, hyy⟩

lemma surface_remove [Surface X] {s : Set X}
    (h : ∀ x, ∀ᶠ y in 𝓝 x, y ≠ x → y ∈ s) :
    IsConnected s := by
  refine dense_remove fun x u hu => ?_
  obtain ⟨c, hc, rfl, ch⟩ := exists_chart_ball x 1 ((h x).and hu)
  have h0 : (0:ℂ) ∈ closedBall 0 1 := by simp
  refine ⟨_, c.image_mem_nhds (hc h0) (closedBall_mem_nhds _ one_pos),
    fun _ hy => (ch hy).2, ?_⟩
  by_cases hx : c 0 ∈ s
  · rw [inter_eq_self_of_subset_left]
    · exact (isConnected_closedBall zero_le_one).image _ (c.continuousOn.mono hc)
    · intro y hy
      rcases eq_or_ne y (c 0) with rfl|ne
      · exact hx
      · exact (ch hy).1 ne
  have e : c '' closedBall 0 1 ∩ s = c '' {z | ‖z‖ ∈ Ioc 0 1} := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      exact ⟨z, ⟨norm_pos_iff.mpr (by rintro rfl; contradiction),
        mem_closedBall_zero_iff.mp hz⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      have hz'' := mem_closedBall_zero_iff.mpr hz'
      refine ⟨⟨z, hz'', rfl⟩, (ch ⟨z, hz'', rfl⟩).1 ?_⟩
      exact fun he => (norm_pos_iff.mp hz) (c.injOn (hc hz'') (hc h0) he)
  rw [e]
  exact (annulus (isConnected_Ioc one_pos) (fun _ hz => hz.1)).image _
    (c.continuousOn.mono fun _ hz => hc (mem_closedBall_zero_iff.mpr hz.2))

lemma remove [LocallyPathConnectedSpace X] {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [Surface Y] {f : X → Y} (hf : IsLocalHomeomorph f) {s : Set Y} (hs : sᶜ.Finite) :
    IsPathConnected (f ⁻¹' s) := by
  let := Surface.pull hf
  apply ((isClosed_compl_iff.mp hs.isClosed).preimage hf.continuous)
    |>.isConnected_iff_isPathConnected.mp
  refine surface_remove fun x => ?_
  obtain ⟨g, hg, rfl⟩ := hf x
  filter_upwards [g.open_source.eventually_mem hg, (g.continuousAt hg).eventually
    ((hs.sdiff (t := {g x})).isClosed.isOpen_compl.eventually_mem
      (show g x ∈ (sᶜ \ {g x})ᶜ by simp))] with y hy hy' ne
  exact of_not_not (fun hh => hy' ⟨hh, fun e => ne (g.injOn hy hg e)⟩)

end Removal
variable {T : Tower} {C : Scene T}
attribute [local instance] Tower.j_open

public lemma foot_remove (hc : IsCoveringMap C.π)
    {s : Set ((T.C.bc C.τ).pts ℂ)} (hs : sᶜ.Finite) :
    IsPathConnected (C.foot ⁻¹' s) := by
  exact remove (Y := (T.C.bc C.τ).pts ℂ)
     ((T.j.isOpenEmbedding_app C.τ).isLocalHomeomorph.comp hc.isLocalHomeomorph) hs

open Path.Homotopic.Quotient

lemma fg_dense {D X A : Type} [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace A]
    [SimplyConnectedSpace D] {f : D → X} (hf : IsCoveringMap f) {i : A → X}
    (hi : Topology.IsEmbedding i) (hc : IsPathConnected (f ⁻¹' range i))
    (a : A) (p : D) (hp : f p = i a) [Group.FG (Loop a)] :
    Group.FG (Loop (f p)) := by
  rw [hp]
  let inc : C(A, X) := ⟨i, hi.continuous⟩
  let get : Loop a →* Loop (i a) := {
    toFun g := Loop.arc.symm ((Loop.arc g).map inc)
    map_one' := rfl
    map_mul' g h := Loop.arc.injective (by simp [TruncPath.map_trans])
  }
  refine Group.fg_of_surjective (f := get) (fun g => ?_)
  let x : f ⁻¹' {i a} := ⟨p, hp⟩
  let y := hf.monodromy (Loop.arc g) x
  obtain ⟨l, hl⟩ := hc.joinedIn x.val ⟨a, hp.symm⟩ y.val ⟨a, Eq.symm y.prop⟩
  choose k hk using (show ∀ t, ∃ b, i b = f (l t) from hl)
  let j : Path a a := {
    toFun := k
    continuous_toFun := hi.continuous_iff.mpr (by
      rw [show i ∘ k = f ∘ l from funext hk]
      exact hf.continuous.comp l.continuous)
    source' := hi.injective (by rw [hk, l.source]; exact hp)
    target' := hi.injective (by rw [hk, l.target]; exact y.prop)
  }
  refine ⟨Loop.arc.symm (mk j), Loop.arc.injective ?_⟩
  calc
    (mk j).map inc = ((mk l).map ⟨f, hf.continuous⟩).cast hp.symm (Eq.symm y.prop) := by
      rw [← mk_map, ← mk_map, ← mk_cast]
      exact congrArg mk (Path.ext (funext hk))
    _ = Loop.arc g := by
      rw [Subsingleton.elim (mk l) (hf.liftPathQuotient (Loop.arc g) x),
        hf.map_liftPathQuotient, Path.Homotopic.Quotient.cast_cast]
      simp

open AlgebraicGeometry CategoryTheory

attribute [local instance] Sch.smooth_dim_curve Sch.integral_curve

lemma curve_open_connected {K : Type} [Field K] {X Y : Sch K} [Y.IsCurve] (i : X ⟶ Y)
    [IsOpenImmersion i.scheme.left] (x : X.pts K) :
    ConnectedSpace X.scheme.left :=
  letI : Nonempty X.scheme.left := ⟨X.support x⟩
  letI := i.scheme.left.isOpenEmbedding.irreducibleSpace
  inferInstance

lemma affineCurve {K : Type} [Field K] {X Y : Sch K} [Y.IsCurve]
    [IsAffineHom X.scheme.hom] (i : X ⟶ Y) [IsOpenImmersion i.scheme.left]
    (x : X.pts K) : X.IsAffineCurve where
  affine := inferInstance
  smoothDim := Sch.smooth_dim_etale i
  connected := by
    constructor
    rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
    intro L _ _
    let j := algebraMap K L
    have := Sch.prop_bc @IsOpenImmersion i inferInstance j
    exact ObjectProperty.prop_of_iso (fun Y : Scheme => ConnectedSpace Y) (X.isPullback_bc j).isoPullback
      (curve_open_connected (i.bc j) (X.map j rfl x))

public lemma loop_fg (hc : IsCoveringMap C.π) (p : C.D) :
    Group.FG (Loop (C.π p)) := by
  obtain ⟨c, h⟩ := (T.O.bc C.τ).exists_affChart_contains (f:=.id ℂ) (C.π p)
  obtain ⟨a, ha⟩ := (c.contains_iff_range _).mp h
  have := Sch.prop_bc @IsOpenImmersion T.j T.j_open C.τ
  let i := c.hom ≫ T.j.bc C.τ
  have : IsOpenImmersion i.scheme.left := by
    unfold i
    rw [Sch.scheme_comp, Over.comp_left]; infer_instance
  have : IsAffineHom (Sch.spec c.a).scheme.hom :=
    (Sch.prop_model_iff @IsAffineHom (Sch.specModel _) _).mp
      (inferInstanceAs (IsAffineHom (spMap c.a)))
  have := affineCurve i a
  refine fg_dense hc (c.hom.isOpenEmbedding_app _).isEmbedding ?_ a p ha.symm
  have e : C.π ⁻¹' range (c.hom.app (.id ℂ)) = C.foot ⁻¹' range (i.onPts ℂ) := by
    ext x
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, congrArg _ hy⟩
    · rintro ⟨y, hy⟩; exact ⟨y, (T.j.isOpenEmbedding_app _).injective hy⟩
  rw [e]
  exact foot_remove hc (Sch.finite_compl_range i a)

/-- Connectivity on the open at any level. -/
public lemma open_path {σ : Emb} {n : ℕ+}
    (x : (Sch.fiberProd (T.p n) T.j).pt σ) :
    PathConnectedSpace ((Sch.fiberProd (T.p n) T.j).pt σ) := by
  let i := Sch.fiberFst (T.p n) T.j
  have : IsOpenImmersion i.scheme.left :=
    MorphismProperty.of_isPullback (Sch.fiberSquare ..).scheme.flip T.j_open
  have := Sch.prop_bc @IsOpenImmersion i inferInstance σ
  let Y := (Sch.fiberProd (T.p n) T.j).bc σ
  have : ConnectedSpace Y.scheme.left := curve_open_connected (i.bc σ) x
  have : SmoothOfRelativeDimension 1 Y.scheme.hom := Sch.smooth_dim_etale (i.bc σ)
  have := SmoothOfRelativeDimension.smooth 1 Y.scheme.hom
  have := Y.connected_complex
  exact Y.pathConnected_pt (.id ℂ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops
