import OAI.Geometry.DifferentialTopology.RelativeHomotopy

/-!
Thicken a map by choosing a smooth independent family of normal vectors. Normal projection relates
this family to the tangent spaces along the map.
-/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z E F H : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

section
variable {x : X} {f : X→Y} {g h : Y→X}

lemma SmoothInverseAt.unique (a : SmoothInverseAt f g x) (b : SmoothLeftInverseAt f h x) :
    g =ᶠ[𝓝 (f x)] h := by
 have c := a.smooth_inverse.cont.tendsto; rw [a.left_apply] at c
 filter_upwards [c.eventually b.left, a.right] with y i j
 exact i.symm.trans (congrArg h j)

open Classical in
/-- Derivative of a local inverse. -/
def inverseDeriv (f : X→Y) (x : X) : Ambient Y→L[ℝ]Ambient X :=
 if h : ∃g, SmoothInverseAt f g x then ambientDeriv h.choose (f x) else 0

lemma SmoothInverseAt.inverseDeriv_eq (a : SmoothInverseAt f g x) :
    inverseDeriv f x = ambientDeriv g (f x) := by
 have b := a.regularAt.smoothInverseAt
 rw[inverseDeriv, dite_eq_left b, ambientDeriv_congr (b.choose_spec.unique a.toSmoothLeftInverseAt)]

lemma RegularAt.inv_left (a : DifferentialTopology.RegularAt f x) (v : Ambient X) :
    inverseDeriv f x (ambientDeriv f x v) = tangentProj x v :=
 let ⟨_,d⟩:=a.smoothInverseAt; by rw[d.inverseDeriv_eq,d.diff]

lemma RegularAt.inv_right (a : DifferentialTopology.RegularAt f x) (v : Ambient Y) :
    ambientDeriv f x (inverseDeriv f x v) = tangentProj (f x) v :=
 let ⟨_,d⟩:=a.smoothInverseAt; by rw[d.inverseDeriv_eq,←d.flip.diff,d.left_apply]

lemma RegularAt.inv_tangentProj (a : DifferentialTopology.RegularAt f x) (v : Ambient Y) :
    inverseDeriv f x (tangentProj (f x) v) = inverseDeriv f x v :=
 let ⟨_,d⟩:=a.smoothInverseAt; by rw[d.inverseDeriv_eq,d.smooth_inverse.deriv_tangentProj]

lemma RegularAt.smoothAt_inverseDeriv (a : DifferentialTopology.RegularAt f x) :
    SmoothAt (inverseDeriv f) x := by
 obtain ⟨g, e⟩ := a.smoothInverseAt
 refine (e.smoothAt.compWith e.smooth_inverse.ambientDeriv).congr ?_
 filter_upwards[e.eventually] with _ p using p.inverseDeriv_eq

lemma RegularAt.inv_comp {b : Y→Z} (a : DifferentialTopology.RegularAt f x)
    (c : DifferentialTopology.RegularAt b (f x)) :
    inverseDeriv (b∘f) x = inverseDeriv f x ∘L inverseDeriv b (f x) := by
 obtain ⟨g, d⟩ := a.smoothInverseAt; obtain ⟨h, l⟩ := c.smoothInverseAt
 rw[d.inverseDeriv_eq, l.inverseDeriv_eq, (d.compWith l).inverseDeriv_eq]
 simp only [comp_apply];rw[ambientDeriv_comp l.smooth_inverse (g := g) (by rw[l.left_apply];exact d.smooth_inverse), l.left_apply]

end

/-- A local thickening of an immersion. -/
structure ThickeningAt (j : X×E→Y) (f : X→Y) (x : X) : Prop where
 regularAt : DifferentialTopology.RegularAt j (x, 0)
 restrict_zero : (fun u => j (u, 0)) =ᶠ[𝓝 x] f

variable {x : X} {f : X→Y} {j : X×E→Y}
namespace ThickeningAt
variable (a : ThickeningAt j f x)
include a
lemma apply_zero : j (x, 0) = f x := a.restrict_zero.eq_of_nhds

lemma smoothAt : SmoothAt j (x, 0) := a.regularAt.smoothAt

lemma dim_eq : localDim x+finrank ℝ E = localDim (f x) := by
  rw[←a.apply_zero, ←a.regularAt.dim_eq, localDim_split, localDim_low]

lemma eventually : ∀ᶠu in 𝓝 x, ThickeningAt j f u := by
 filter_upwards[((continuousAt_id.prodMk continuousAt_const).tendsto).eventually
     a.regularAt.eventually,
     eventually_eventually_nhds.2 a.restrict_zero] with _ b c using ThickeningAt.mk b c

lemma congr {k : X×E→Y} (e : k =ᶠ[𝓝 (x, 0)] j) : ThickeningAt k f x :=
 ⟨a.regularAt.congr e, (e.comp_tendsto (continuousAt_id.prodMk continuousAt_const)).trans
     a.restrict_zero⟩

lemma first {g:X→Y} (e:f =ᶠ[𝓝 x] g): ThickeningAt j g x:=
 ⟨a.regularAt, a.restrict_zero.trans e⟩

lemma immersionAt : ImmersionAt f x :=
 ((show SmoothLeftInverseAt (fun x => (x, (0 : E))) Prod.fst x from
   ⟨by fun_prop,by fun_prop,EventuallyEq.rfl⟩).immersionAt.compWith a.regularAt.toImmersionAt).congr a.restrict_zero.symm

lemma compWith {r : Y→Z} (b : DifferentialTopology.RegularAt r (f x)) :
    ThickeningAt (r∘j) (r∘f) x :=
 ⟨a.regularAt.compWith (a.apply_zero.symm ▸
       b), by filter_upwards[a.restrict_zero] with _ i using congrArg r i⟩

end ThickeningAt

lemma thickeningAt_injectiveRegularOn {K : Set X} (a : ∀x ∈ K, ThickeningAt j f x) (i : InjOn f K) :
    InjectiveRegularOn j (K×ˢ{0}) := by
 refine ⟨?_, ?_⟩
 · rintro ⟨x, _⟩ ⟨m, rfl⟩;exact (a x m).regularAt
 · rintro ⟨x, _⟩ ⟨m, rfl⟩ ⟨y, _⟩ ⟨n, rfl⟩ q
   rw[(a x m).apply_zero, (a y n).apply_zero] at q
   exact Prod.ext (i m n q) rfl

def normalComponent (j : X×E→Y) (x : X) : Ambient Y→L[ℝ] E := .snd ℝ _ E ∘L inverseDeriv j (x, 0)

lemma normalComponent_eq (j : X×E→Y) (x : X) (v : Ambient Y) :
    normalComponent j x v = (inverseDeriv j (x, 0) v).2 := rfl

def verticalDeriv (j : X×E→Y) (x : X) : E→L[ℝ] Ambient Y := ambientDeriv (fun u => j (x, u)) 0

lemma verticalDeriv_eq (s : SmoothAt j (x, 0)) (v : E) :
    verticalDeriv j x v = ambientDeriv j (x, 0) (0, v) := d_right s v

namespace ThickeningAt
variable (a : ThickeningAt j f x)
include a
lemma der (v : Ambient (X×E)) :
    ambientDeriv j (x, 0) v = ambientDeriv f x v.1 + verticalDeriv j x v.2 := by
 rw[d_sum a.smoothAt, ambientDeriv_congr a.restrict_zero];rfl

lemma normalComponent_tangentProj (v : Ambient Y) :
    normalComponent j x (tangentProj (f x) v) = normalComponent j x v := by
 rw[normalComponent_eq, ←a.apply_zero, a.regularAt.inv_tangentProj];rfl

lemma normalComponent_d (v : Ambient (X×E)) :
    normalComponent j x (ambientDeriv j (x, 0) v) = v.2 := by
 rw [normalComponent_eq, a.regularAt.inv_left, tangentProj_mk];exact tangentProj_euclidean_apply ..

lemma normalComponent_verticalDeriv (v : E) : normalComponent j x (verticalDeriv j x v) = v := by
 rw[verticalDeriv_eq a.smoothAt, a.normalComponent_d]

lemma normalComponent_base (v : Ambient X) : normalComponent j x (ambientDeriv f x v) = 0 := by
 rw[←ambientDeriv_congr a.restrict_zero, d_left a.smoothAt, a.normalComponent_d]

lemma normalComponent_smoothAt : SmoothAt (normalComponent j) x := by
 have s := a.regularAt.smoothAt_inverseDeriv
 unfold normalComponent;fun_prop

lemma span (v : Ambient Y) :
    ∃u w, tangentProj (f x) v = ambientDeriv f x u + verticalDeriv j x w := by
 rw[←a.apply_zero, ←a.regularAt.inv_right, a.der];exact ⟨_, _, rfl⟩

end ThickeningAt

lemma SmoothAt.verticalDeriv_smoothAt (s : SmoothAt j (x, 0)) : SmoothAt (verticalDeriv j) x :=
 s.d_right_smoothAt.left

variable {k : X×F→Y}

/-- Express vertical vectors of the first thickening in the normal coordinates of the second. -/
def normalTransition (j : X×E→Y) (k : X×F→Y) (x : X) : E→L[ℝ] F :=
  normalComponent k x ∘L verticalDeriv j x

lemma normalTransition_eq (j : X×E→Y) (k : X×F→Y) (x : X) (v : E) :
    normalTransition j k x v = normalComponent k x (verticalDeriv j x v) := rfl

namespace ThickeningAt
variable (a : ThickeningAt j f x) (b : ThickeningAt k f x)
include a
include b
lemma normalTransition_smoothAt : SmoothAt (normalTransition j k) x := by
 have s := a.smoothAt.verticalDeriv_smoothAt;have t := b.normalComponent_smoothAt
 unfold normalTransition;fun_prop

omit b in
lemma normalTransition_self : normalTransition j j x = 1 :=
  ContinuousLinearMap.ext a.normalComponent_verticalDeriv

lemma normalTransition_normalComponent (v : Ambient Y) :
    normalTransition j k x (normalComponent j x v) = normalComponent k x v := by
 rw [← b.normalComponent_tangentProj v, ←a.normalComponent_tangentProj v]
 obtain ⟨u, w, h⟩ := a.span v
 rw[h, map_add, map_add (normalComponent k x), a.normalComponent_base, b.normalComponent_base,
     a.normalComponent_verticalDeriv]
 simp only [zero_add];rfl

lemma normalTransition_verticalDeriv {l : X×H→Y} (v : H) :
    normalTransition j k x (normalTransition l j x v) = normalTransition l k x v :=
      a.normalTransition_normalComponent b _

lemma normalTransition_comp (l : X×H→Y) :
    normalTransition j k x ∘L normalTransition l j x = normalTransition l k x :=
      ContinuousLinearMap.ext (a.normalTransition_verticalDeriv b)

lemma normalTransition_dual (v : F) : normalTransition j k x (normalTransition k j x v) = v :=
  (a.normalTransition_verticalDeriv (l := k) b v).trans (b.normalComponent_verticalDeriv _)

lemma invert : (normalTransition j k x).IsInvertible := invertible_of_bijective
 ⟨LeftInverse.injective (b.normalTransition_dual a), RightInverse.surjective
     (a.normalTransition_dual b)⟩

omit b
lemma relative (s : SmoothAt k (x, 0)) (e : (fun u => k (u, 0)) =ᶠ[𝓝 x] f)
    (h : (normalTransition k j x).IsInvertible) : ThickeningAt k f x := by
 obtain ⟨d, t⟩ := h
 refine ⟨ImmersionAt.regular_of_dim ⟨s, ?_⟩ (by
     rw[localDim_split, localDim_low, show k (x, 0) = f x from e.eq_of_nhds, ←a.dim_eq, d.toLinearEquiv.finrank_eq]),
    e⟩
 intro v m p
 rw[d_sum s, ambientDeriv_congr e] at p
 have z := congrArg (normalComponent j x) p
 rw[map_add, map_zero, a.normalComponent_base, zero_add] at z
 have u : v.2 = 0 :=
    ContinuousLinearMap.IsInvertible.injective (f := normalTransition k j x)
        ⟨d, t⟩ (z.trans (map_zero _).symm)
 rw[u, map_zero, add_zero] at p
 exact Prod.ext (a.immersionAt.injectiveDeriv _ (tangent_split.mp m).1 p) u

end ThickeningAt

end

end OAI.Geometry.DifferentialTopology

/-! Transport of frames in the images of varying projections. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {E F : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section

def IsProjection (m : F→L[ℝ] F) : Prop := ∀v, m (m v) = m v

variable {p q : F→L[ℝ] F}

omit [FiniteDimensional ℝ F] in
lemma IsProjection.close (a : IsProjection p) (d : ‖p-q‖ < 1)
    {v : F}(e : q (p v) = 0) : p v = 0 := by
 by_contra m
 have s := ContinuousLinearMap.le_opNorm (p-q) (p v)
 rw[sub_apply, a v, e, sub_zero] at s
 exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr m) d).not_ge s

/-- Independent vectors after projection. -/
def ProjectedIndependent (p : F→L[ℝ] F) (n : E→L[ℝ] F) : Prop := Injective (p ∘ n)

variable {n : E→L[ℝ] F}

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
lemma ProjectedIndependent.perturb (h : ProjectedIndependent p n) (a : IsProjection p)
    (d : ‖p-q‖ < 1) :
   ProjectedIndependent q (p ∘L n) := by
 intro v w e
 apply h
 rw[comp_apply, comp_apply, ←sub_eq_zero, ←map_sub]
 exact a.close d (by rw [map_sub, map_sub];exact sub_eq_zero.mpr e)

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
lemma ProjectedIndependent.eq_zero (h : ProjectedIndependent p n) {v : E} (e : p (n v) = 0) :
    v = 0 :=
 h <| show p (n v)=p (n 0) from by simp [e]

omit [FiniteDimensional ℝ F] in
lemma projectedIndependent_open :
    IsOpen {u:(F→L[ℝ] F) × (E→L[ℝ] F) | ProjectedIndependent u.1 u.2}:=
 ContinuousLinearMap.isOpen_injective.preimage
    (show Continuous (fun u : (F→L[ℝ] F) × (E→L[ℝ] F) => u.1 ∘L u.2) from by fun_prop)

lemma projectedIndependent_exists (a : IsProjection p) (b : finrank ℝ (p.range) = finrank ℝ E) :
   ∃n : E→L[ℝ] F, ProjectedIndependent p n := by
 obtain ⟨w⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq b.symm
 let n : E→L[ℝ] F := (p.range).subtypeL ∘L w.toLinearMap.toContinuousLinearMap
 have t(v : E) : p (n v) = n v :=
   let ⟨_,u⟩:=(w v).prop; show p (w v).val=(w v).val by rw [←u];exact a _
 exact ⟨n,fun x y m=>w.injective (Subtype.ext <| (t x).symm.trans (m.trans (t y)))⟩

end

section
variable {X Y : Type}[TopologicalSpace X][TopologicalSpace Y]
  {m : Y→F→L[ℝ] F}{K : Set X}{U : Set Y}

def HasProjectedFrame (m : Y→F→L[ℝ] F) (E : Type) [NormedAddCommGroup E][NormedSpace ℝ E]
    (K : Set X)(f : X→Y) : Prop :=
  ∃n : X→E→L[ℝ] F, ContinuousOn n K ∧ ∀x ∈ K, ProjectedIndependent (m (f x)) (n x)

variable {f g : X→Y}

omit [TopologicalSpace Y][FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
lemma HasProjectedFrame.congr (h : HasProjectedFrame m E K f) (e : EqOn f g K) :
    HasProjectedFrame m E K g :=
 let ⟨n, a, b⟩ := h; ⟨n, a, fun x i => e i ▸ b x i⟩

omit [TopologicalSpace Y][FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
lemma HasProjectedFrame.step (h : HasProjectedFrame m E K f)
    (a : ∀x ∈ K, IsProjection (m (f x)))
    (c : ContinuousOn (m∘f) K)
    (d : ∀x ∈ K, ‖m (f x)-m (g x)‖ < 1) :
    HasProjectedFrame m E K g :=
 let ⟨n, p, q⟩ := h
 ⟨fun x => m (f x) ∘L n x, c.clm_comp p, fun _ i => (q _ i).perturb (a _ i) (d _ i)⟩

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
lemma HasProjectedFrame.relativeHomotopy (k : IsCompact K)
    (a : ∀y ∈ U, IsProjection (m y))(c : ContinuousOn m U)
    (e : HomotopicOn f g K U)(h : HasProjectedFrame m E K f) :
    HasProjectedFrame m E K g := by
 obtain ⟨r, d⟩ := e
 let v := fun t => HasProjectedFrame m E K (fun x => r (t, x))
 suffices j :
     v 0→v 1 from (show HasProjectedFrame m E K (fun x => r (1, x)) from j
         (h.congr d.left.symm)).congr d.right
 have i := c.comp d.cont d.maps
 have y(t : ℝ)(n : t ∈ timeInterval) : ContinuousOn (fun x => m (r (t, x))) K :=
    i.comp (continuousOn_const.prodMk continuousOn_id) (fun _ u => ⟨n, u⟩)
 have z(t : ℝ)(n : t ∈ timeInterval)(x : X)(u : x ∈ K) := a _ (d.maps (x := (t, x)) ⟨n, u⟩)

 refine isPreconnected_Icc.induction₂' (fun t t' => v t→v t') ?_
    (fun _ _ _ _ _ _ y z h => z (y h)) zero_mem_timeInterval one_mem_timeInterval
 intro t n
 have q : ∀ᶠw in 𝓝[timeInterval] t, ∀x ∈ K,‖m (r (t, x))-m (r (w, x))‖ < 1 := by
    refine OAI.Topology.Compactness.eventually_forall_of_prod_nhdsWithin k (p := fun w x => _) ?_
    intro x u; rw [← nhdsWithin_prod_eq]

    let c' : ContinuousOn (fun p : ℝ×X=>‖m (r (t, p.2))-m (r p)‖) (timeInterval×ˢK) :=
      (((y _ n).comp continuousOn_snd (fun _ j => j.2)).sub i).norm
    exact (c' (t, x) ⟨n, u⟩).eventually_lt continuousWithinAt_const (by simp)
 filter_upwards[q, self_mem_nhdsWithin] with s p r
 exact ⟨fun w => HasProjectedFrame.step w (z t n) (y _ n) p,
    fun w => HasProjectedFrame.step w (z s r) (y _ r)
      (fun _ u=>by rw[norm_sub_rev]; exact p _ u)⟩

end

variable {X : Type} [TopologicalSpace X][SmoothRetract X] {m : X→F→L[ℝ] F} {K : Set X}

lemma HasProjectedFrame.smoothAt (k : IsCompact K)
    (c : ContinuousOn m K)(p : HasProjectedFrame m E K id) :
    ∃n : X→E→L[ℝ] F, ∀x ∈ K, SmoothAt n x ∧ ProjectedIndependent (m x) (n x) := by
 obtain ⟨u, d, q⟩ := p
 have s : ∀ᶠn in compactOpenNhds K u, ∀x ∈ K, ProjectedIndependent (m x) (n x) := by
   refine OAI.Topology.Compactness.eventually_forall_of_prod_nhdsWithin k (p := fun n x => _) ?_
   intro x v
   exact ((((c _ v).tendsto.comp tendsto_snd).prodMk_nhds
     (compactOpen_tendsto_eval k (d _ v))).eventually (projectedIndependent_open.eventually_mem (show (m x, u x) ∈ _
            from q x v)))
 obtain ⟨n, w, r⟩ := ((smooth_approx k d).and_eventually s).exists
 exact ⟨n, fun x v => ⟨w x v, r x v⟩⟩

end

end OAI.Geometry.DifferentialTopology

/-! Normal projection families for immersions. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {x : X} {f : X→Y}

structure NormalProjection (M : Ambient Y→L[ℝ] Ambient Y) (f : X→Y) (x : X) : Prop where
 immersionAt : ImmersionAt f x
 kills : ∀v, M (ambientDeriv f x v) = 0
 absorb : ∀v, M (tangentProj (f x) v) = M v
 span : ∀v, ∃u, tangentProj (f x) v = ambientDeriv f x u + M v

namespace NormalProjection
variable {M : Ambient Y→L[ℝ] Ambient Y} (a : NormalProjection M f x)
include a
lemma tangent (v : Ambient Y) : M v ∈ Tangent (f x) := by
 obtain ⟨u, e⟩ := a.span v
 rw[tangent_eq]
 rw[eq_sub_of_add_eq' e.symm]
 rw [map_sub, tangentProj_tangentProj, a.immersionAt.smoothAt.tangentProj_deriv]

lemma isProjection : IsProjection M := by
 intro v
 conv => rhs;rw[←a.absorb v]
 obtain ⟨u, e⟩ := a.span v
 rw[e, map_add, a.kills, zero_add]

lemma range_sub : M.range ≤ Tangent (f x):=by rintro _ ⟨t,rfl⟩;exact a.tangent _

/-- Tangent and normal dimensions. -/
def tangentSum : Tangent x × M.range →ₗ[ℝ] Tangent (f x) :=
 .coprod a.immersionAt.smoothAt.tangentMap (Submodule.inclusion a.range_sub)

lemma tangentSum_eq (u : Tangent x × M.range) :
    (a.tangentSum u).val = ambientDeriv f x u.1.val + u.2.val := rfl

lemma tangentSum_invertible : Bijective a.tangentSum := by
 constructor
 · rw[←LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
   rintro ⟨u, ⟨_, v, rfl⟩⟩ h
   have p := congrArg Subtype.val h; rw[tangentSum_eq] at p
   have c := congrArg M p
   change M (ambientDeriv f x u.val + M v) = M 0 at c
   rw[map_add, a.kills, a.isProjection v, zero_add, map_zero] at c
   change ambientDeriv f x u.val + M v = 0 at p
   rw[c, add_zero] at p
   exact Prod.ext (Subtype.ext (a.immersionAt.injectiveDeriv _ u.prop p)) (Subtype.ext c)

 intro v
 obtain ⟨u, d⟩ := a.span v.val
 rw[tangent_eq.1 v.prop] at d
 refine ⟨(projectTangent x u, ⟨M v.val, _, rfl⟩), Subtype.ext ?_⟩
 rw[tangentSum_eq]
 show ambientDeriv f x (tangentProj x u) + _ = _
 rw [a.immersionAt.smoothAt.deriv_tangentProj]; exact d.symm

lemma dim_eq : localDim x+finrank ℝ M.range = localDim (f x) := by
 unfold localDim; rw [←(LinearEquiv.ofBijective _ a.tangentSum_invertible).finrank_eq, finrank_prod]

lemma projectedIndependent (E : Type) [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    (d : localDim x+finrank ℝ E = localDim (f x)) :
    ∃n : E→L[ℝ] Ambient Y, ProjectedIndependent M n :=
 projectedIndependent_exists a.isProjection (Nat.add_left_cancel (a.dim_eq.trans d.symm))

end NormalProjection

section

abbrev leftInverses (f : X→Y) (x : X) : Set (Ambient Y→L[ℝ] Ambient X) :=
 {M | ∀v,M (ambientDeriv f x v)=tangentProj x v}

lemma convex_leftInverses : Convex ℝ (leftInverses f x) := by
 intro m u n i r t _ _ q v
 rw [add_apply, smul_apply, smul_apply, u v, i v, ←add_smul, q, one_smul]

def normalProj (f : X→Y) (x : X) (m : Ambient Y→L[ℝ] Ambient X) : Ambient Y→L[ℝ]Ambient Y :=
 tangentProj (f x)-ambientDeriv f x ∘L m ∘L tangentProj (f x)

lemma normalProjection_leftInverses (a : ImmersionAt f x) {m : Ambient Y→L[ℝ] Ambient X}
    (e : m ∈ leftInverses f x) :
    NormalProjection (normalProj f x m) f x := by

 have g(v) :
     normalProj f x m v = tangentProj (f x) v-ambientDeriv f x (m (tangentProj (f x) v)) := rfl
 exact ⟨a,
     (fun v => by rw[g, a.smoothAt.tangentProj_deriv, e v, a.smoothAt.deriv_tangentProj, sub_self]),
   fun v=>by rw [g,g v,tangentProj_tangentProj], fun v=>⟨m (tangentProj (f x) v),by rw[g,add_sub_cancel]⟩⟩

variable {K : Set X}

lemma exists_normalProjection (k : IsCompact K)
    (a : ∀x ∈ K, ImmersionAt f x) : ∃m : X→Ambient Y→L[ℝ]Ambient Y, ∀x ∈ K, SmoothAt m x ∧
      NormalProjection (m x) f x := by
 obtain ⟨h, s, e⟩ :=
   smooth_selection k (P := fun x => leftInverses f x) (fun _ _ => convex_leftInverses) (by
   intro x i
   obtain ⟨g, d⟩ := (a x i).smoothLeftInverseAt
   exact ⟨ambientDeriv g ∘ f, d.smoothAt.compWith d.smooth_inverse.ambientDeriv,
      (d.eventually.mono fun _ c => c.diff).filter_mono nhdsWithin_le_nhds⟩)
 refine ⟨fun x => normalProj f x (h x), fun x i => ⟨?_, normalProjection_leftInverses (a x i)
       (e x i)⟩⟩
 have t := (a _ i).smoothAt
 have u := s x
 unfold normalProj tangentProj
 fun_prop

end

section

def ambientTubeMap (f : X→Y) (n : X→E→L[ℝ] Ambient Y) (v : X×E) : Ambient Y :=
 embed (f v.1)+n v.1 v.2
/-- Local addition with a vertical frame. -/
def tubeMap (f : X→Y) (n : X→E→L[ℝ] Ambient Y) (v : X×E) : Y :=
 retract (h := ⟨f v.1⟩) (ambientTubeMap f n v)

omit [TopologicalSpace X] [SmoothRetract X] [FiniteDimensional ℝ E] in
@[simp] lemma tubeMap_zero (f : X→Y) (n : X→E→L[ℝ] Ambient Y) (x : X) :
    tubeMap f n (x, 0) = f x := by
  simp [tubeMap, ambientTubeMap]

variable {n : X→E→L[ℝ]Ambient Y}

lemma SmoothAt.tubeMap (s : SmoothAt f x) (t : SmoothAt n x) : SmoothAt (tubeMap f n) (x, 0) := by
 have : Nonempty Y := ⟨f x⟩
 have e:SmoothAt (ambientTubeMap f n) (x,0):=by unfold ambientTubeMap;fun_prop
 exact e.compWith (g := DifferentialTopology.retract) (by simpa[ambientTubeMap] using SmoothAt.retract (f x))

omit [TopologicalSpace X] [SmoothRetract X] in
lemma verticalDeriv_tubeMap (f : X→Y) (n : X→E→L[ℝ] Ambient Y) (x : X) (v : E) :
   verticalDeriv (tubeMap f n) x v = tangentProj (f x) (n x v) := by
 have : Nonempty Y := ⟨f x⟩
 have p:SmoothAt (fun u:E=>embed (f x)+n x u) 0:=by fun_prop
 show ambientDeriv (retract ∘ fun u : E => embed (f x)+n x u) _ _ = _
 rw[d_comp p (by simpa using SmoothAt.retract (f x))]
 simp [ambientDerivProc, d_retract]

lemma NormalProjection.tubeMap {M : Ambient Y→L[ℝ] Ambient Y} (a : NormalProjection M f x)
    (m : SmoothAt n x)(s : localDim x+finrank ℝ E = localDim (f x))(w : ProjectedIndependent M
        (n x)) :
    ThickeningAt (tubeMap f n) f x := by
 have z := a.immersionAt.smoothAt.tubeMap m
 refine ⟨ImmersionAt.regular_of_dim ⟨z, ?_⟩ (by rw[localDim_split, localDim_low, tubeMap_zero];exact s),
             Filter.Eventually.of_forall (tubeMap_zero f n)⟩
 intro v d e
 rw[d_sum z, show (fun u : X => DifferentialTopology.tubeMap f n (u, 0)) = f from funext (tubeMap_zero f n),
    ←verticalDeriv, verticalDeriv_tubeMap] at e
 have q := congrArg M e
 rw[map_add, map_zero, a.kills, a.absorb, zero_add] at q
 rw[w.eq_zero q, map_zero, map_zero, add_zero] at e
 exact Prod.ext (a.immersionAt.injectiveDeriv v.1 (tangent_split.mp d).1 e) (w.eq_zero q)

end

lemma immersionAt_thickeningAt (a : ImmersionAt f x) (E : Type)
    [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    (s : localDim x+finrank ℝ E = localDim (f x)) :
    ∃j : X×E→Y, ThickeningAt j f x := by
 obtain ⟨l, d⟩ := a.injectiveDeriv.split a.smoothAt
 have c := normalProjection_leftInverses (m := l) a d
 obtain ⟨n, w⟩ := c.projectedIndependent _ s
 exact ⟨_, c.tubeMap (.away _ n) s w⟩

variable (E) {K : Set X}

/-- Thicken an immersion of a compact contractible set. -/
lemma frame_thickeningAt (k : IsCompact K) (a : ∀x ∈ K, ImmersionAt f x)
    (s : ∀x ∈ K, localDim x+finrank ℝ E = localDim (f x)) (p : HomotopicOn (fun _ => x) id K K) :
    ∃j : X×E→Y, ∀y ∈ K, ThickeningAt j f y := by
 rcases K.eq_empty_or_nonempty with e|⟨y,i⟩
 · exact ⟨fun z => f z.1, fun _ i => by simp [e] at i⟩

 obtain ⟨m, t⟩ := exists_normalProjection k a
 have c : ContinuousOn m K := fun _ j => (t _ j).1.cont.continuousWithinAt
 have l : x ∈ K := p.maps i
 obtain ⟨n, r⟩ := (t _ l).2.projectedIndependent _ (s _ l)
 obtain ⟨u, d⟩ := HasProjectedFrame.smoothAt k c (HasProjectedFrame.relativeHomotopy (E := E) k
      (fun _ j => (t _ j).2.isProjection) c p ⟨fun _ => n, continuousOn_const, fun _ _ => r⟩)
 exact ⟨_, fun z j => (t z j).2.tubeMap (d z j).1 (s z j) (d z j).2⟩

end

end OAI.Geometry.DifferentialTopology
