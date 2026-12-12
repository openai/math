import OAI.Geometry.Manifold.SmoothJordanCurves
import OAI.Geometry.Skein.FramedCurve.Components
import OAI.Geometry.Skein.FramedFamily.CompactIsotopies

/-!
A regular level of dimension one admits curve charts and a decomposition into components.
-/

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein Skein.TangleCategory
variable {k l : ℕ} {A : OpenManifold k} {B : OpenManifold l} {x : A.X}

/-- Split off a first real variable, if derivative is onto with nullity one. -/
lemma split_one {f : A.X → B.X} (h : SmoothAt A B f x)
    (sur : Surjective (derivAt A B f x)) (dim : k = l + 1) :
    ∃ g : A.X → ℝ, LocalDiffeoAt A (R.prod B) (fun y => (g y, f y)) x := by
 obtain ⟨g, m⟩ := h.split sur
 let e : Diffeo (TangleCategory.Euclidean (k-l)) R :=
   (LinearEquiv.ofFinrankEq _ _
      (show Module.finrank ℝ (Skein.Euclidean (k-l)) = Module.finrank ℝ ℝ from
         (TangleCategory.Euclidean _).atlas.dim.trans (by simp [dim]))).toContinuousLinearEquiv.toDiffeomorph
 exact ⟨e ∘ g, ((localDiffeoAt_diffeo (A := TangleCategory.Euclidean _) (B := R) e (g x)).prod
       (localDiffeoAt_id (A := B))).comp
    (A := A) (B := (TangleCategory.Euclidean (k-l)).prod B) (x := x) (f := fun y => (g y, f y)) m⟩

lemma mid_of_localDiffeoAt {f : A.X → B.X} {g : A.X → ℝ}
    (h : LocalDiffeoAt A (R.prod B) (fun y => (g y, f y)) x) :
    InteriorPoint A (f ⁻¹' {f x}) x := by
 let p (t : ℝ) := (t, f x)
 have i : ImmersionAt R (R.prod B) p (g x) :=
    ImmersionAt.of_comp (g := Prod.fst) localDiffeoAt_id.immersionAt (smoothAt_id.pair (smoothAt_const _)) smoothAt_fst
 refine ⟨h.inv ∘ p, g x, h.at_inv,
   h.localDiffeoAt_inv.immersionAt.comp (A := R) (B := R.prod B) (x := g x) (f := p) i, le_antisymm ?_ ?_⟩
 · rw [nhdsWithin]
   apply le_inf
   · exact h.tendsto_inv.comp i.continuous
   rw [le_principal_iff, mem_map]
   filter_upwards [i.continuous.eventually h.right] with t e
   exact congrArg Prod.snd e
 · intro s ms
   rw [mem_map] at ms
   have m : (h.inv ∘ p) ⁻¹' s ∈ 𝓝 (g x) := ms
   have near := h.smoothAt.fst.continuous m
   filter_upwards [mem_nhdsWithin_of_mem_nhds near,
      self_mem_nhdsWithin, h.left.filter_mono nhdsWithin_le_nhds] with y hy fy ey
   change h.inv (g y, f x) ∈ s at hy
   rw [← show f y = f x from fy] at hy
   exact (show h.inv (g y, f y) = y from ey) ▸ hy

/-- Regular level is a curve at x if codimension leaves dimension one. -/
lemma mid_level {f : A.X → B.X} (h : SmoothAt A B f x)
    (sur : Surjective (derivAt A B f x)) (dim : k = l + 1) :
    InteriorPoint A (f ⁻¹' {f x}) x :=
 let ⟨_, m⟩ := split_one h sur dim; mid_of_localDiffeoAt m

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Topology.Schoenflies Metric
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

abbrev LocalDiffeoAt := IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (M := ℂ) (N := ℂ)

lemma chart_near {K} (closed : IsClosed K) (large : K ∈ cocompact ℂ)
    {f : ℂ → ℂ} (loc : ∀ x ∈ K, LocalDiffeoAt f x) (inj : InjOn f K)
    (fixed : f =ᶠ[cocompact ℂ] id) :
    ∃ g : SmoothCurves.PlaneChart, (g : ℂ → ℂ) = f ∧ K ⊆ g.source := by
 obtain ⟨b, cb, e⟩ := mem_cocompact.mp (inter_mem large fixed)
 obtain ⟨r, rb⟩ := cb.isBounded.subset_ball 0
 obtain ⟨a, sub, rfl⟩ := LocalDiffeomorphism.exists_partialDiffeomorph_of_isCompact
     ((isCompact_closedBall 0 r).inter_right closed) f (fun x => loc _ x.property.2)
     (inj.mono inter_subset_right)
 let u := a.source ∩ a ⁻¹' ball 0 r
 have o : IsOpen (u ∪ bᶜ) :=
    (a.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
       a.open_source isOpen_ball).union cb.isClosed.isOpen_compl
 have h : K ⊆ u ∪ bᶜ := by
   intro x hx
   by_cases p : x ∈ b
   · have y : a x ∈ b := by
       by_contra n
       have eq := inj (e n).1 hx (e n).2
       exact n (eq.symm ▸ p)
     exact Or.inl ⟨sub ⟨ball_subset_closedBall (rb p), hx⟩, rb y⟩
   exact Or.inr p
 have inj' : InjOn a (u ∪ bᶜ) := by
    have mix {x y} (h : x ∈ u) (k : y ∈ bᶜ) (eq : a x = a y) : x = y := by
      have v : y ∈ ball 0 r := (eq.trans (e k).2 : a x = y) ▸ (show a x ∈ ball 0 r from h.2)
      exact a.injOn_source h.1 (sub ⟨ball_subset_closedBall v, (e k).1⟩) eq
    rintro x (p|p) y (q|q) eq
    · exact a.injOn_source p.1 q.1 eq
    · exact mix p q eq
    · exact (mix q p eq.symm).symm
    · exact inj (e p).1 (e q).1 eq
 have t : IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (a : ℂ → ℂ) (u ∪ bᶜ) := by
    intro x
    rcases x.property with m|m
    · exact a.isLocalDiffeomorphAt _ _ _ m.1
    · exact loc _ (e m).1
 obtain ⟨g, s, j⟩ := LocalDiffeomorphism.exists_partialDiffeomorph_of_isOpen o _ t inj'
 exact ⟨g, j, by rwa [s]⟩

def RegularLevelDecomposition : Prop :=
 ∀ (f : ℂ → ℝ), ContDiff ℝ ∞ f → ∀ r, IsCompact (f ⁻¹' {r}) →
 (∀ x, f x = r → Surjective (fderiv ℝ f x)) →
 ∃ R : Set (Set ℂ), R.Finite ∧ (∀ ⦃s⦄, s ∈ R → SmoothJordanCurve s) ∧
    R.PairwiseDisjoint id ∧ ⋃₀ R = f ⁻¹' {r}

open MeasureTheory

lemma RegularLevelDecomposition.build (T : RegularLevelDecomposition) {K u} (closed : IsClosed K)
    (large : K ∈ cocompact ℂ)
    (con : IsPreconnected K) (o : IsOpen u) (sub : K ⊆ u) :
    ∃ A : CocompactRegion, K ⊆ A.region ∧ closure A.region ⊆ u := by
 obtain ⟨f, z, l, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℂ) (n := ⊤)
    closed o.isClosed_compl (disjoint_left.mpr fun _ x y => y (sub x))
 have d := f.contMDiff.contDiff
 have bad := Sard.measure_critical_values_zero volume f univ isOpen_univ (fun _ _ => d.contDiffAt)
 have p : 0 < volume (Ioo (0 : ℝ) 1) := by simp
 obtain ⟨r, ⟨pos, lt⟩, good⟩ := not_subset.mp (fun h => p.ne' (measure_mono_null h bad))
 have sep : K ⊆ (f ⁻¹' {r})ᶜ := fun _ x e => pos.ne ((z x).symm.trans e)
 have c : IsCompact (f ⁻¹' {r}) := by
   obtain ⟨b, c, h⟩ := mem_cocompact.mp large
   exact c.of_isClosed_subset (isClosed_singleton.preimage d.continuous)
      (compl_subset_compl.mp (h.trans sep))
 obtain ⟨R, fin, hoop, disj, rim⟩ := T f d r c
     (fun x e => Classical.byContradiction fun n => good ⟨x, ⟨mem_univ _, n⟩, e⟩)
 obtain ⟨A, m, w⟩ := cocompactRegion_of_smoothJordanCurves fin @hoop disj large con (by rwa [rim])
 rw [rim] at w
 obtain ⟨x, hx⟩ := Filter.nonempty_of_mem large
 have le : A.region ⊆ f ⁻¹' Iic r := by
   intro y hy
   change f y ≤ r
   by_contra! gt
   obtain ⟨v, t, e⟩ := A.connected.intermediate_value (m hx) hy
     d.continuous.continuousOn ⟨(z hx).trans_le pos.le, gt.le⟩
   exact w t e
 refine ⟨A, m, fun y hy => ?_⟩
 have t : f y ≤ r := closure_minimal le (isClosed_Iic.preimage d.continuous) hy
 by_contra n
 exact lt.not_ge ((l n).symm.trans_le t)

def DiffeoExtension : Prop :=
 ∀ ⦃K : Set ℂ⦄, IsClosed K → K ∈ cocompact ℂ → IsPreconnected K →
   ∀ ⦃f : ℂ → ℂ⦄, (∀ x ∈ K, LocalDiffeoAt f x) → InjOn f K → f =ᶠ[cocompact ℂ] id →
     ∃ a : PlaneDiffeomorph, (a : ℂ → ℂ) =ᶠ[𝓝ˢ K] f

theorem RegularLevelDecomposition.diffeoExtension (T : RegularLevelDecomposition) :
    DiffeoExtension := by
 intro K cl large con f loc inj fixed
 obtain ⟨g, rfl, m⟩ := chart_near cl large loc inj fixed
 obtain ⟨A, sub, src⟩ := T.build cl large con g.open_source m
 obtain ⟨a, e⟩ := A.fill g src fixed
 exact ⟨a, eventually_of_mem (A.isOpen.mem_nhdsSet.mpr sub) (fun _ h => e h)⟩

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

abbrev ComplexPlane := OpenManifold.self ℂ Complex.finrank_real_complex

lemma smoothJordanCurve_of_chunk {f} (h : EmbeddedArc ComplexPlane .loop f) :
    SmoothJordanCurve (range f) :=
 smoothJordanCurve_of_ring f (fun x => (h.reg x (mem_univ _)).smoothAt.atPoint)
   (fun x => (h.reg x (mem_univ _)).inj) (injOn_univ.mp h.inj)

lemma SmoothJordanCurve.exists_loop {s} (h : SmoothJordanCurve s) :
    ∃ f, EmbeddedArc ComplexPlane .loop f ∧ range f = s :=
 let ⟨f, d, i, j, e⟩ := h.ring
 ⟨f, ⟨fun x _ => ⟨smoothAt_of_global d x, i x⟩, j.injOn⟩, e⟩

lemma smoothJordanCurves_of_curve {s} (cp : IsCompact s) (m : ∀ x ∈ s,
      InteriorPoint ComplexPlane s x) :
    ∃ R : Set (Set ℂ), R.Finite ∧ (∀ ⦃s⦄, s ∈ R → SmoothJordanCurve s) ∧
      R.PairwiseDisjoint id ∧ ⋃₀ R = s := by
 let : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
 obtain ⟨ι, _, f, c, rfl⟩ := loops cp m
 let r (i : ι) := f i '' CurveShape.loop.span
 refine ⟨range r, finite_range _, ?_, ?_, sUnion_range _⟩
 · rintro _ ⟨i, rfl⟩
   rw [show r i = range (f i) from image_univ]
   exact smoothJordanCurve_of_chunk (c.embeddedArc i)
 · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ n
   exact c.sep (fun e => n (congrArg r e))

lemma regularLevelDecomposition : RegularLevelDecomposition := by
 intro f sm r cp reg
 apply smoothJordanCurves_of_curve cp
 intro x hx
 have h : SmoothAt ComplexPlane R f x := smoothAt_of_global sm.contMDiff _
 have p : Surjective (derivAt ComplexPlane R f x) := by
   rw [show derivAt ComplexPlane R f x = fderiv ℝ f x from mfderiv_eq_fderiv]
   exact reg x hx
 rw [← show f x = r from hx]
 exact mid_level h p rfl

/-- Plane local diffeomorphisms on an exterior continuum extend. -/
theorem diffeoExtension {K} (closed : IsClosed K) (large : K ∈ cocompact ℂ)
    (con : IsPreconnected K)
    {f : ℂ → ℂ} (loc : ∀ x ∈ K, PlanarIsotopy.LocalDiffeoAt f x) (inj : InjOn f K)
    (fixed : f =ᶠ[cocompact ℂ] id) :
    ∃ a : Topology.Schoenflies.PlaneDiffeomorph, (a : ℂ → ℂ) =ᶠ[𝓝ˢ K] f :=
 regularLevelDecomposition.diffeoExtension closed large con loc inj fixed

end

end OAI.Geometry.Manifold.PlanarIsotopy

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

open Metric

/-- Bounded connected plane window with connected outside. No boundary regularity. Includes
Jordan domains but also domains with slits. -/
structure BoundedDomain (u : Set ℂ) : Prop where
 isOpen : IsOpen u
 bounded : Bornology.IsBounded u
 connected : IsConnected u
 preconnected_compl : IsPreconnected uᶜ

variable {u s t : Set ℂ}

lemma BoundedDomain.complement_mem_cocompact (w : BoundedDomain u) : uᶜ ∈ cocompact ℂ :=
  mem_of_superset w.bounded.isCompact_closure.compl_mem_cocompact
     (compl_subset_compl.mpr subset_closure)

lemma SmoothJordanCurve.boundedDomain (h : SmoothJordanCurve s) : BoundedDomain (innerRegion s) :=
 ⟨h.open_innerRegion, h.compact_closedRegion.isBounded.subset (fun _ x => x.1),
   h.connected_innerRegion, h.closure_outerRegion ▸ h.connected_outerRegion.isPreconnected.closure⟩

lemma compact_connector (op : IsOpen u) (conn : IsConnected u)
    (cp : IsCompact s) (sub : s ⊆ u) :
    ∃ t, IsCompact t ∧ IsConnected t ∧ s ⊆ t ∧ t ⊆ u := by
 obtain ⟨x, hx⟩ := conn.nonempty
 let F := {K | IsCompact K ∧ IsConnected K ∧ x ∈ K ∧ K ⊆ u}
 let : Nonempty F := ⟨⟨{x}, isCompact_singleton, isConnected_singleton, rfl,
   singleton_subset_iff.mpr hx⟩⟩
 have dir : Directed (· ⊆ ·) (fun K : F => interior K.val) := by
   rintro ⟨a, ca, na, xa, la⟩ ⟨b, cb, nb, xb, lb⟩
   exact ⟨⟨_, ca.union cb, na.union ⟨_, xa, xb⟩ nb, Or.inl xa, union_subset la lb⟩,
      interior_mono subset_union_left, interior_mono subset_union_right⟩
 have cover : s ⊆ ⋃ K : F, interior K.val := by
   intro y hy
   obtain ⟨p, m⟩ := (op.isConnected_iff_isPathConnected.mp conn).joinedIn x hx y (sub hy)
   obtain ⟨r, pos, l⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds (sub hy))
   refine mem_iUnion.mpr ⟨⟨_, (isCompact_range p.continuous).union (isCompact_closedBall y r),
     (isConnected_range p.continuous).union ⟨_, ⟨1, p.target⟩, mem_closedBall_self pos.le⟩
       (isConnected_closedBall pos.le), Or.inl ⟨0, p.source⟩, union_subset (range_subset_iff.mpr m) l⟩, ?_⟩
   exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds _ pos)
      subset_union_right)
 obtain ⟨⟨K, c, n, _hx, l⟩, m⟩ := cp.elim_directed_cover _ (fun _ => isOpen_interior) cover dir
 exact ⟨_, c, n, m.trans interior_subset, l⟩

lemma BoundedDomain.enclose (w : BoundedDomain u) (cp : IsCompact s) (sub : s ⊆ u) :
    ∃ t, SmoothJordanCurve t ∧ s ⊆ innerRegion t ∧ closedRegion t ⊆ u := by
 obtain ⟨K, c, n, m, l⟩ := compact_connector w.isOpen w.connected cp sub
 obtain ⟨A, outer, h⟩ :=
   regularLevelDecomposition.build w.isOpen.isClosed_compl w.complement_mem_cocompact
     w.preconnected_compl
     c.isClosed.isOpen_compl (compl_subset_compl.mpr l)
 obtain ⟨x, hx⟩ := n.nonempty
 rcases A.full x with wet|⟨t,ht,i⟩
 · exact (h (subset_closure wet) hx).elim
 have d : K ⊆ tᶜ := fun _ x y => h (A.closure_of_ring ht y) x
 exact ⟨t, A.smoothJordanCurve ht, m.trans ((A.smoothJordanCurve ht).in_innerRegion n.isPreconnected
       d
    ⟨_, hx, i, d hx⟩), compl_subset_compl.mp (outer.trans (A.in_outerRegion ht))⟩

lemma boundedDomain_convex (op : IsOpen u) (ne : u.Nonempty) (cv : Convex ℝ u)
    (bd : Bornology.IsBounded u) : BoundedDomain u := by
 refine ⟨op, bd, ⟨ne, cv.isPreconnected⟩, ?_⟩
 obtain ⟨x, hx⟩ := ne
 obtain ⟨r, rb⟩ := bd.subset_ball x
 have pos : 0 < r := pos_of_mem_ball (rb hx)
 have conn := (sphere_smoothJordanCurve x pos).connected_outerRegion
 rw [outerRegion, sphere_closedRegion x pos] at conn
 obtain ⟨p, hp⟩ := conn.nonempty
 have ext := compl_subset_compl.mpr (rb.trans ball_subset_closedBall)
 have deepSub := conn.isPreconnected.subset_connectedComponentIn hp ext
 suffices uᶜ ⊆ connectedComponentIn uᶜ p by
   rw [Subset.antisymm this (connectedComponentIn_subset _ _)]
   exact isPreconnected_connectedComponentIn
 intro y hy
 let f (r : ℝ) := x + r • (y - x)
 have ray : f '' Ici 1 ⊆ uᶜ := by
   rintro _ ⟨t, ht, rfl⟩ m
   have g : 0 < t := zero_lt_one.trans_le ht
   have v := cv hx m (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht))
      (inv_pos.mpr g).le (sub_add_cancel 1 t⁻¹)
   unfold f at v
   rw [smul_add, inv_smul_smul₀ g.ne', ← add_assoc, ← add_smul, sub_add_cancel,
       one_smul, add_sub_cancel] at v
   exact hy v
 have nz : 0 < ‖y - x‖ := norm_pos_iff.mpr
   (sub_ne_zero.mpr fun eq => hy (eq ▸ hx))
 obtain ⟨t, lt⟩ := exists_gt (max 1 (r / ‖y - x‖))
 obtain ⟨g, k⟩ := max_lt_iff.mp lt
 have far : f t ∈ (closedBall x r)ᶜ := by
    rw [mem_compl_iff, mem_closedBall, not_le]
    unfold f
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (zero_lt_one.trans g).le]
    exact (div_lt_iff₀ nz).mp k
 rw [connectedComponentIn_eq (deepSub far)]
 exact (isPreconnected_Ici.image f (by unfold f; fun_prop)).subset_connectedComponentIn
    (mem_image_of_mem _ g.le) ray ⟨1, self_mem_Ici, by simp [f]⟩

private def dilate (c : ℂ) (r : ℝ) (p : 0 < r) : Topology.Schoenflies.PlaneDiffeomorph where
 toFun x := c + r • (x - c)
 invFun x := c + r⁻¹ • (x - c)
 left_inv x := by simp only [add_sub_cancel_left, add_sub_cancel, inv_smul_smul₀ p.ne']
 right_inv x := by simp only [add_sub_cancel_left, add_sub_cancel, smul_inv_smul₀ p.ne']
 contMDiff_toFun :=
   (show ContDiff ℝ ∞ (fun x => c + r • (x-c)) by fun_prop).contMDiff
 contMDiff_invFun :=
   (show ContDiff ℝ ∞ (fun x => c + r⁻¹ • (x-c)) by fun_prop).contMDiff

private lemma crowd_smooth {n} {A : OpenManifold n} (b : ℝ → Diffeo A A) (a c : Diffeo A A)
    (h : (R.prod A).atlas.SmoothMap A.atlas (fun p => b p.1 p.2)) :
    (R.prod A).atlas.SmoothMap A.atlas
     (fun p => b p.1 (a ((b p.1).symm (c p.2)))) := by
 have el : (R.prod A).atlas.SmoothMap (R.prod A).atlas
     (fun p => (p.1, c p.2)) := contMDiff_fst.prodMk (c.contMDiff.comp contMDiff_snd)
 have v := (smooth_symm (P := R) (A := A) (B := A) (f := b) h).comp el
 exact h.comp (contMDiff_fst.prodMk (a.contMDiff.comp v))

private lemma family_of_smooth (f : ℝ × ℂ → ℂ) (s : ContDiff ℝ ∞ f) :
    (R.prod ComplexPlane).atlas.SmoothMap ComplexPlane.atlas f := by
 change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ f
 exact s.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

lemma BoundedDomain.alexander_isotopy {K : Set ℂ} (w : BoundedDomain u)
    (cp : IsCompact K) (sub : K ⊆ u)
    (a : Topology.Schoenflies.PlaneDiffeomorph) (fixed : EqOn a id Kᶜ)
    (hole : (u \ closure s).Nonempty) :
    ∃ p : CompactIsotopy ComplexPlane, p.Within u ∧ (p.f 1 : ℂ → ℂ) =ᶠ[𝓝ˢ s] a := by
 obtain ⟨z, zu, zs⟩ := hole
 obtain ⟨t, h, inset, outer⟩ := w.enclose (cp.insert z) (insert_subset zu sub)
 obtain ⟨g, e⟩ := h.straightensCurve
 let F (p : ℝ × ℂ) := g.symm (g z + p.1 • (g p.2 - g z))
 have sm : ContDiff ℝ ∞ F := g.symm.contMDiff.contDiff.comp
    (by have := g.contMDiff.contDiff; fun_prop)
 have small : ∀ᶠ r in 𝓝 (0 : ℝ), MapsTo (fun x => F (r, x)) K (closure s)ᶜ := by
    have m : ({0} : Set ℝ) ×ˢ K ⊆ F ⁻¹' (closure s)ᶜ := by
      rintro ⟨_, x⟩ ⟨rfl : _ = _, _⟩
      change F (0, x) ∉ closure s
      simpa only [F, zero_smul, add_zero, g.symm_apply_apply] using zs
    obtain ⟨v, d, ov, -, l, k, b⟩ := generalized_tube_lemma isCompact_singleton cp
       (isClosed_closure.isOpen_compl.preimage sm.continuous) m
    exact eventually_of_mem (ov.mem_nhds (l rfl)) (fun _ p _ x => b ⟨p, k x⟩)
 obtain ⟨r₀, avoid, lo, hi⟩ : ∃ r : ℝ, MapsTo (fun x => F (r, x)) K (closure s)ᶜ ∧ 0 < r ∧ r < 1 :=
    ((small.filter_mono nhdsWithin_le_nhds).and
       (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < 1 from Ioo_mem_nhdsGT zero_lt_one)).exists
 let Rho (t : ℝ) := r₀ + Real.smoothTransition t * (1 - r₀)
 have pos (t) : 0 < Rho t := add_pos_of_pos_of_nonneg lo
    (mul_nonneg (Real.smoothTransition.nonneg t) (sub_nonneg.mpr hi.le))
 have le (t) : Rho t ≤ 1 := by
    unfold Rho
    linarith [mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one t)
               (sub_nonneg.mpr hi.le)]
 have dR : ContDiff ℝ ∞ Rho := contDiff_const.add
    (Real.smoothTransition.contDiff.mul contDiff_const)
 let b (r) := g.trans ((dilate (g z) (Rho r) (pos r)).trans g.symm)
 let H (r) := (b r).symm.trans (a.trans (b r))
 let P (r) := (H 0).symm.trans (H r)
 have stay (r) : b r '' K ⊆ closedRegion t := by
    rw [e.innerRegion_eq] at inset
    rintro _ ⟨x, hx, rfl⟩
    suffices m : b r x ∈ innerRegion t from m.1
    rw [e.innerRegion_eq]
    change g (g.symm (g z + Rho r • (g x - g z))) ∈ ball 0 1
    rw [g.apply_symm_apply, smul_sub, add_sub_left_comm]
    have eq : g z - Rho r • g z = (1 - Rho r) • g z := by rw [sub_smul,one_smul]
    rw [eq]
    exact convex_ball (0 : ℂ) 1 (inset (Or.inr hx)) (inset (Or.inl rfl))
       (pos r).le (sub_nonneg.mpr (le r)) (add_sub_cancel _ _)
 have off (r) : EqOn (H r) id (b r '' K)ᶜ := by
    intro x hx
    have n : (b r).symm x ∈ Kᶜ := fun p => hx ⟨_, p, (b r).apply_symm_apply _⟩
    change b r (a ((b r).symm x)) = x
    rw [fixed n, id_eq, (b r).apply_symm_apply]

 have inv : EqOn (H 0).symm id (b 0 '' K)ᶜ :=
    fun _ n => (H 0).injective (((H 0).apply_symm_apply _).trans (off 0 n).symm)
 have supp (r) : EqOn (P r) id (closedRegion t)ᶜ := by
    intro x n
    change H r ((H 0).symm x) = _
    rw [inv (fun m => n (stay 0 m)), id_eq]
    exact off r (fun m => n (stay r m))
 have db : (R.prod ComplexPlane).atlas.SmoothMap ComplexPlane.atlas (fun p => b p.1 p.2) := by
    have v := sm.comp ((dR.comp contDiff_fst).prodMk
       (contDiff_snd (E := ℝ) (F := ℂ)))
    exact family_of_smooth _ v
 have dP : (R.prod ComplexPlane).atlas.SmoothMap ComplexPlane.atlas (fun p => P p.1 p.2) :=
   crowd_smooth (A := ComplexPlane) b a (H 0).symm db
 refine ⟨⟨P, funext (H 0).apply_symm_apply, dP, ⟨_, h.compact_closedRegion, supp⟩⟩,
   ⟨_, outer, h.compact_closedRegion, supp⟩, ?_⟩
 change (P 1 : ℂ → ℂ) =ᶠ[𝓝ˢ s] a

 have sep : s ⊆ (b 0 '' K)ᶜ := by
    rintro _ y ⟨x, hx, rfl⟩
    change F (Rho 0, x) ∈ s at y
    rw [show Rho 0 = r₀ by simp [Rho]] at y
    exact avoid hx (subset_closure y)
 have last (x) : b 1 x = x := by
    change g.symm (g z + Rho 1 • (g x - g z)) = _
    rw [show Rho 1 = 1 by simp [Rho], one_smul, add_sub_cancel, g.symm_apply_apply]
 filter_upwards [(cp.image (b 0).continuous).isClosed.isOpen_compl.mem_nhdsSet.mpr sep]
    with y hy
 change H 1 ((H 0).symm y) = _
 rw [inv hy, id_eq]
 change b 1 (a ((b 1).symm y)) = _
 rw [last, ← last ((b 1).symm y), (b 1).apply_symm_apply]

/-- Local-to-global isotope in a plane window. -/
lemma BoundedDomain.extend_isotopy (w : BoundedDomain u)
    (cl : IsClosed s) (con : IsPreconnected (s ∪ uᶜ))
    (hole : (u \ s).Nonempty)
    {f : ℂ → ℂ} (loc : ∀ x ∈ s, PlanarIsotopy.LocalDiffeoAt f x)
    (fixed : f =ᶠ[𝓝ˢ uᶜ] id) (inj : InjOn f s)
    (maps : MapsTo f (s ∩ u) u) :
    ∃ p : CompactIsotopy ComplexPlane, p.Within u ∧ (p.f 1 : ℂ → ℂ) =ᶠ[𝓝ˢ s] f := by
 have L (x : ℂ) (hx : x ∈ uᶜ) : f =ᶠ[𝓝 x] id := mem_nhdsSet_iff_forall.mp fixed x hx
 have mix : ∀ ⦃x y⦄, x ∈ s → y ∈ uᶜ → f x = f y → x = y := by
   intro x y hx hy e
   have eq : f x = y := e.trans (L y hy).eq_of_nhds
   by_cases i : x ∈ u
   · exact (hy (eq ▸ maps ⟨hx, i⟩)).elim
   exact (L _ i).eq_of_nhds.symm.trans eq
 have j : InjOn f (s ∪ uᶜ) := by
   rintro x (a|a) y (b|b) e
   · exact inj a b e
   · exact mix a b e
   · exact (mix b a e.symm).symm
   exact (L _ a).eq_of_nhds.symm.trans (e.trans (L _ b).eq_of_nhds)
 have d : ∀ x ∈ s ∪ uᶜ, PlanarIsotopy.LocalDiffeoAt f x := by
   rintro x (a|a); exact loc x a
   exact IsLocalDiffeomorphAt.congr (show PlanarIsotopy.LocalDiffeoAt id x from localDiffeoAt_id
       (A := ComplexPlane)) (L _ a)
 obtain ⟨a, e⟩ := diffeoExtension (cl.union w.isOpen.isClosed_compl)
   (mem_of_superset w.complement_mem_cocompact subset_union_right) con d j
   (eventually_of_mem w.complement_mem_cocompact (fun x hx => (L x hx).eq_of_nhds))
 have near : (a : ℂ → ℂ) =ᶠ[𝓝ˢ uᶜ] id :=
   (e.filter_mono (nhdsSet_mono subset_union_right)).trans fixed
 obtain ⟨v, o, l, m⟩ := mem_nhdsSet_iff_exists.mp near
 have sub : vᶜ ⊆ u := compl_subset_comm.mpr l
 have cp :=
   w.bounded.isCompact_closure.of_isClosed_subset o.isClosed_compl (sub.trans subset_closure)
 obtain ⟨p, h, g⟩ := w.alexander_isotopy cp sub a
    (fun _ x => m (not_not.mp x)) (s := s) (by rwa [cl.closure_eq])
 exact ⟨p, h, g.trans (e.filter_mono (nhdsSet_mono subset_union_left))⟩

end

end OAI.Geometry.Manifold.PlanarIsotopy
