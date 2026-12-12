import OAI.Geometry.Skein.FramedCurve.Components
import OAI.Geometry.Skein.FramedFamily.FramedPoints
import OAI.Geometry.Skein.FramedFamily.OrientedIsomorphisms

/-!
At a regular height the level set is finite. The local degrees at the two ends of each oriented arc
cancel.
-/

/-!
## Tangent sign of an oriented framed curve

Along a regular parametrization within a framed wire, append a local longitudinal coordinate
(positive unit speed) to local normal equations.
-/

namespace OAI.Geometry.Tangle.OrientedCut

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Skein
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve
open scoped _root_.Manifold ContDiff

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {n : ℕ}
open scoped Classical

/-- Sign of an oriented isomorphism. -/
def orientationSign (o : ModelOrientation E n) (p : ModelOrientation F n) (L : E →L[ℝ] F) : ℤ :=
  if OrientedIso o p L then 1 else -1

variable {o : ModelOrientation E n} {p : ModelOrientation F n} {q : ModelOrientation G n}
  {L : E →L[ℝ] F}

lemma orientationSign_eq_one (h : OrientedIso o p L) : orientationSign o p L = 1 := ite_eq_left h

lemma orientationSign_eq_neg_one (h : OrientedIso (-o) p L) : orientationSign o p L = -1 := by
  obtain ⟨e, rfl, g⟩ := h
  unfold orientationSign
  exact ite_eq_right (fun k => Module.Ray.ne_neg_self _
    ((map e n).injective (k.shift_eq.trans g.symm)))

lemma orientationSign_comp_positive (h : OrientedIso o p L) (K : F →L[ℝ] G)
    (q : ModelOrientation G n) :
    orientationSign o q (K.comp L) = orientationSign p q K := by
  have e : OrientedIso o q (K.comp L) ↔ OrientedIso p q K := by
    refine ⟨fun g => ?_, fun g => g.comp h⟩
    obtain ⟨l, rfl, s⟩ := h
    have t : OrientedIso p o l.symm :=
      ⟨l.symm, rfl, by rw [← s, map_symm, Equiv.symm_apply_apply]⟩
    have r : (K.comp l.toContinuousLinearMap).comp l.symm.toContinuousLinearMap = K :=
      ContinuousLinearMap.ext (fun x => congrArg K (l.apply_symm_apply x))
    exact r ▸ g.comp t
  simp only [orientationSign, e]

variable [FiniteDimensional ℝ E]

lemma orientationSign_neg (dim : Module.finrank ℝ E = n) (o : ModelOrientation E n)
    (p : ModelOrientation F n)
    (b : Bijective L) :
    orientationSign (-o) p L = - orientationSign o p L := by
  rcases OrientedIso.cases dim o p b with h|h
  · rw [orientationSign_eq_one h, orientationSign_eq_neg_one (by rw [neg_neg o]; exact h)]
  · rw [orientationSign_eq_neg_one h, orientationSign_eq_one h, neg_neg]

end

abbrev planeTimesLine := (TangleCategory.Euclidean 2).prod R

abbrev productOrientation : Orientation.Field planeTimesLine :=
  Manifold.Orientation.rightFirst (Manifold.Orientation.euclideanOrientation 2)
    Manifold.Orientation.realOrientation

abbrev modelOrientation : ModelOrientation (Skein.Euclidean 2 × ℝ) 3 :=
  Manifold.Orientation.RightFirst.mul (TangleCategory.Euclidean 2).atlas.dim R.atlas.dim
    (standardOrientation 2) Manifold.Orientation.realBasis.orientation

variable {A : OpenManifold 3} {w : Frame A} {o : Orientation.Field A} {x : A.X}

def localDegree (o : Orientation.Field A) (w : Frame A) (x : A.X)
    (ℓ : ModelSpace A →L[ℝ] ℝ) : ℤ :=
  orientationSign (o.field x) modelOrientation ((w x).prod ℓ)

variable {v : ModelSpace A} {ℓ : ModelSpace A →L[ℝ] ℝ}

lemma bijective_of_normalized (s : Surjective (w x)) (z : w x v = 0) (e : ℓ v = 1) :
    Bijective ((w x).prod ℓ) := by
  have g : Surjective ((w x).prod ℓ) := by
    rintro ⟨y, r⟩
    obtain ⟨u, rfl⟩ := s y
    refine ⟨u + (r - ℓ u) • v, Prod.ext ?_ ?_⟩
    · change w x (u + (r - ℓ u) • v) = w x u
      rw [map_add, map_smul, z, smul_zero, add_zero]
    · change ℓ (u + (r - ℓ u) • v) = r
      rw [map_add, map_smul, e, smul_eq_mul, mul_one, add_sub_cancel]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((w x).prod ℓ).toLinearMap) (A.atlas.dim.trans planeTimesLine.atlas.dim.symm)).mpr g, g⟩

lemma localDegree_change_form (o : Orientation.Field A) (s : Surjective (w x)) (z : w x v = 0)
    (e : ℓ v = 1)
    (m : ModelSpace A →L[ℝ] ℝ) :
    (0 < m v → localDegree o w x m = localDegree o w x ℓ) ∧
    (m v < 0 → localDegree o w x m = -localDegree o w x ℓ) := by
  let a := (w x).prod ℓ
  let b := (w x).prod m
  have eq (y) : b y = a y + (m - ℓ) y • a v := by
    simp [a, b, ContinuousLinearMap.prod_apply, z, e]
  have r : 1 + (m - ℓ) v = m v := by simp [e]
  change (0 < m v → orientationSign _ _ b = orientationSign _ _ a) ∧
      (m v < 0 → orientationSign _ _ b = -orientationSign _ _ a)
  have g : Bijective a := bijective_of_normalized s z e
  rcases OrientedIso.cases A.atlas.dim (o.field x) modelOrientation g with h|h
  · have p := h.pivot A.atlas.dim (m - ℓ) v eq
    rw [r] at p
    rw [orientationSign_eq_one h]
    refine ⟨fun i => orientationSign_eq_one (p.1.mpr i), fun i => orientationSign_eq_neg_one ?_⟩
    simpa only [neg_neg modelOrientation] using (p.2.mpr i).neg
  · have p := h.pivot A.atlas.dim (m - ℓ) v eq
    rw [r] at p
    rw [orientationSign_eq_neg_one h, neg_neg]
    refine ⟨fun i => orientationSign_eq_neg_one (p.1.mpr i), fun i => orientationSign_eq_one ?_⟩
    simpa only [neg_neg modelOrientation, neg_neg (o.field x)] using (p.2.mpr i).neg

open scoped Classical in
def dualForm (A : OpenManifold 3) (v : ModelSpace A) : ModelSpace A →L[ℝ] ℝ :=
  if h : ∃ ℓ : ModelSpace A →L[ℝ] ℝ, ℓ v = 1 then h.choose else 0

lemma dualForm_apply_self (e : ℓ v = 1) : dualForm A v v = 1 := by
  have h : ∃ ℓ : ModelSpace A →L[ℝ] ℝ, ℓ v = 1 := ⟨_, e⟩
  rw [dualForm, dite_eq_left h]
  exact h.choose_spec

def tangentSign (o : Orientation.Field A) (w : Frame A) (x : A.X) (v : ModelSpace A) : ℤ :=
  localDegree o w x (dualForm A v)

def velocity (A : OpenManifold 3) (f : ℝ → A.X) (t : ℝ) : ModelSpace A :=
  derivAt R A f t (show ℝ from 1)

variable {f : ℝ → A.X}

lemma derivative_velocity {g : A.X → ℝ} {t : ℝ}
    (hf : SmoothAt R A f t) (hg : SmoothAt A R g (f t))
    (h : g ∘ f =ᶠ[𝓝 t] id) :
    (derivAt A R g (f t)) (velocity A f t) = (1 : ℝ) := by
  have a := hg.d_comp hf
  rw [d_congr h, d_id] at a
  exact DFunLike.congr_fun a.symm (show ℝ from 1)

lemma dualForm_velocity {t : ℝ} (h : ImmersionAt R A f t) :
    dualForm A (velocity A f t) (velocity A f t) = 1 :=
  let ⟨_, r, e⟩ := h.ret
  dualForm_apply_self (derivative_velocity h.smoothAt r e)

lemma frame_velocity_eq_zero {t : ℝ} (ht : t ∈ seg) (hf : SmoothAt R A f t)
    (nice : RegularFrameAt A w (f t)) (sub : MapsTo f seg (TangleCategory.support w)) :
    w (f t) (velocity A f t) = 0 := by
  obtain ⟨g, hg, k⟩ := nice
  have h : (g ∘ f) =ᶠ[𝓝[seg] t] fun _ => (0 : Skein.Euclidean 2) := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [hf.continuous.eventually k] with u hu using fun h => hu.1.mpr (sub h)
  have hd : HasFDerivAt (g ∘ f) (derivAt R (TangleCategory.Euclidean 2) (g ∘ f) t) t := by
    erw [d_self]
    have p := hg.comp hf
    erw [smoothAt_self_iff] at p
    exact (p.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have e : derivAt R (TangleCategory.Euclidean 2) (g ∘ f) t = 0 :=
    (uniqueDiffOn_Icc zero_lt_one t ht).eq hd.hasFDerivWithinAt
      ((hasFDerivAt_const _ _).hasFDerivWithinAt.congr_of_eventuallyEq h
        (h.eq_of_nhdsWithin ht))
  rw [hg.d_comp hf, (k.self_of_nhds.2 (sub ht)).2] at e
  exact DFunLike.congr_fun e (show ℝ from 1)

lemma orientationSign_eventually_eq {B : OpenManifold 3} (o : Orientation.Field A)
    (p : Orientation.Field B)
    {g : A.X → B.X} (s : SmoothAt A B g x) (b : Bijective (derivAt A B g x)) :
    ∀ᶠ y in 𝓝 x, orientationSign (o.field y) (p.field (g y)) (derivAt A B g y) =
      orientationSign (o.field x) (p.field (g x)) (derivAt A B g x) := by
  rcases OrientedIso.cases A.atlas.dim (o.field x) (p.field (g x)) b with h|h
  · have u : Manifold.Orientation.PreservesOrientationAt o p g x := s.positive_iff.mpr h
    filter_upwards [s.near, u.eventually] with y g k
    exact (orientationSign_eq_one (g.positive_iff.mp k)).trans (orientationSign_eq_one h).symm
  · have u : Manifold.Orientation.PreservesOrientationAt o.neg p g x := s.positive_iff.mpr h
    filter_upwards [s.near, u.eventually] with y g k
    exact (orientationSign_eq_neg_one (g.positive_iff.mp k)).trans
      (orientationSign_eq_neg_one h).symm

theorem tangentSign_endpoints (o : Orientation.Field A) (r : ImmersedArc A f)
    (nice : ∀ x, RegularFrameAt A w x) (sub : MapsTo f seg (TangleCategory.support w)) :
    tangentSign o w (f 0) (velocity A f 0) = tangentSign o w (f 1) (velocity A f 1) := by
  let b t := tangentSign o w (f t) (velocity A f t)
  refine isPreconnected_Icc.constant (f := b) ?_ seg_zero seg_one
  intro t ht
  obtain ⟨u, hu, g⟩ := (r t ht).ret
  obtain ⟨c, hc, k⟩ := nice (f t)
  let G (x) := (c x, u x)
  let H (x) := orientationSign (o.field x) modelOrientation (derivAt A planeTimesLine G x)
  have bi : Bijective (derivAt A planeTimesLine G (f t)) := by
    unfold G
    rw [hc.d_pair hu, (k.self_of_nhds.2 (sub ht)).2]
    exact bijective_of_normalized ((nice _).surjective (sub ht))
      (frame_velocity_eq_zero ht (r t ht).smoothAt (nice _) sub)
      (derivative_velocity (r t ht).smoothAt hu g)
  have h : ∀ᶠ x in 𝓝 (f t), H x = H (f t) :=
    orientationSign_eventually_eq o productOrientation (hc.pair hu) bi
  have ct := (r t ht).smoothAt.continuous
  have p : b =ᶠ[𝓝[seg] t] fun _ => H (f t) := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [ct.eventually hc.near, ct.eventually hu.near, ct.eventually k,
      g.eventuallyEq_nhds, ct.eventually h] with z ac au kc e hz ht
    refine Eq.trans ?_ hz
    unfold H G
    rw [ac.d_pair au, (kc.2 (sub ht)).2]
    exact ((localDegree_change_form o ((nice _).surjective (sub ht))
          (frame_velocity_eq_zero ht (r z ht).smoothAt (nice _) sub)
      (dualForm_velocity (r z ht)) _).1
      (show (0 : ℝ) < derivAt A R u (f z) (velocity A f z) from
        (derivative_velocity (r z ht).smoothAt au e).symm ▸ zero_lt_one)).symm
  rw [ContinuousWithinAt, p.eq_of_nhdsWithin ht]
  exact tendsto_const_nhds.congr' p.symm

end

end OAI.Geometry.Tangle.OrientedCut

namespace OAI.Geometry.Tangle.OrientedCut

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Skein
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve
open scoped _root_.Manifold ContDiff

variable {A : OpenManifold 3} {w : Frame A} {g : A.X → ℝ} {x : A.X}

def Regular (w : Frame A) (g : A.X → ℝ) (x : A.X) : Prop :=
  SmoothAt A R g x ∧ Bijective ((w x).prod (derivAt A R g x))

lemma regular_exists (h : Surjective (w x)) : ∃ g, Regular w g x := by
  have hn : ¬Injective (w x) := by
    intro i
    have p := LinearMap.finrank_le_finrank_of_injective (f := (w x).toLinearMap) i
    erw [A.atlas.dim, (TangleCategory.Euclidean 2).atlas.dim] at p
    omega
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨v, z, n⟩ := hn
  obtain ⟨m, e⟩ := Module.Projective.exists_dual_eq_one ℝ n
  obtain ⟨g, hg, _, d⟩ := realize_d x R.atlas.dim (0 : ℝ) m.toContinuousLinearMap
  exact ⟨g, hg, bijective_of_normalized h z (by erw [d]; exact e)⟩

lemma Regular.exists_localParametrization (r : Regular w g x) (h : RegularFrameAt A w x)
    (hx : x ∈ TangleCategory.support w)
    (s : Set ℝ) :
    ∃ f : ℝ → A.X, f (g x) = x ∧ ImmersionAt R A f (g x) ∧
      map f (𝓝[s] (g x)) = 𝓝[TangleCategory.support w ∩ g ⁻¹' s] x := by
  obtain ⟨c, hc, k⟩ := h
  let p y := (c y, g y)
  have l : LocalDiffeoAt A planeTimesLine p x :=
    (hc.pair r.1).localDiffeoAt (by rw [hc.d_pair r.1, (k.self_of_nhds.2 hx).2]; exact r.2)
  let j (t : ℝ) := ((0 : Skein.Euclidean 2), t)
  have a : j (g x) = p x := Prod.ext (k.self_of_nhds.1.mpr hx).symm rfl
  have i : ImmersionAt R planeTimesLine j (g x) := by
    refine ⟨(smoothAt_const (0 : (TangleCategory.Euclidean 2).X)).pair smoothAt_id, ?_⟩
    change Injective (derivAt R planeTimesLine (fun t => ((0 : Skein.Euclidean 2), id t)) (g x))
    erw [(smoothAt_const (0 : (TangleCategory.Euclidean 2).X)).d_pair smoothAt_id, d_id]
    exact fun _ _ h => congrArg Prod.snd h
  let f := l.inv ∘ j
  have im : ImmersionAt R A f (g x) :=
    ImmersionAt.comp (by rw [a]; exact l.localDiffeoAt_inv.immersionAt) i
  have e : f (g x) = x := (congrArg l.inv a).trans l.at_inv
  have tend : Tendsto j (𝓝 (g x)) (𝓝 (p x)) := by rw [← a]; exact i.smoothAt.continuous
  have tend' := l.tendsto_inv.comp tend
  refine ⟨f, e, im, le_antisymm ?_ ?_⟩
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f
      (tend'.mono_left nhdsWithin_le_nhds) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [tend.eventually l.right, tend'.eventually k] with t ht z m
    have ee : (c (f t), g (f t)) = ((0 : Skein.Euclidean 2), t) := ht
    erw [Prod.mk.injEq] at ee
    exact ⟨z.1.mp ee.1, show g (f t) ∈ s from ee.2.symm ▸ m⟩
  · intro u hu
    have m := eventually_nhdsWithin_iff.mp (show ∀ᶠ t in 𝓝[s] (g x), f t ∈ u from hu)
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [r.1.continuous.eventually m, k, l.left] with y t z q hy
    have eq : f (g y) = y :=
      (congrArg l.inv (show j (g y) = p y from Prod.ext (z.1.mpr hy.1).symm rfl)).trans q
    exact eq ▸ t hy.2

lemma interior_of_regularFrame (h : RegularFrameAt A w x) (hx : x ∈ TangleCategory.support w) :
    InteriorPoint A (TangleCategory.support w) x := by
  obtain ⟨g, r⟩ := regular_exists (h.surjective hx)
  obtain ⟨f, e, i, t⟩ := r.exists_localParametrization h hx univ
  exact ⟨_, _, e, i, by simpa using t⟩

def superlevelSet (w : Frame A) (g : A.X → ℝ) (a : ℝ) :=
  TangleCategory.support w ∩ g ⁻¹' Ici a

def levelSet (w : Frame A) (g : A.X → ℝ) (a : ℝ) :=
  {x | x ∈ TangleCategory.support w ∧ g x = a}

structure Cut (w : Frame A) (g : A.X → ℝ) (a : ℝ) : Prop where
  regularFrame : ∀ x, RegularFrameAt A w x
  continuous : Continuous g
  compact : IsCompact (superlevelSet w g a)
  regular : ∀ x ∈ levelSet w g a, Regular w g x

namespace Cut

variable {a : ℝ}

lemma interior (p : Cut w g a) (hx : x ∈ TangleCategory.support w) (u : a < g x) :
    InteriorPoint A (superlevelSet w g a) x := by
  apply (interior_of_regularFrame (p.regularFrame x) hx).congr
  filter_upwards [p.continuous.continuousAt.eventually (eventually_ge_nhds u)] with y hy
  exact propext (and_iff_left hy).symm

lemma endpoint (p : Cut w g a) (hx : x ∈ levelSet w g a) : Endpoint A (superlevelSet w g a) x := by
  obtain ⟨f, e, i, h⟩ :=
    (p.regular _ hx).exists_localParametrization (p.regularFrame x) hx.1 (Ici (g x))
  exact ⟨f, g x, e, i, h.trans (by unfold superlevelSet; rw [hx.2])⟩

lemma curveSet (p : Cut w g a) : CompactCurve A (superlevelSet w g a) := by
  refine ⟨p.compact, fun x hx => ?_⟩
  rcases (show a ≤ g x from hx.2).eq_or_lt with e|u
  · exact .inr (p.endpoint ⟨hx.1, e.symm⟩)
  exact .inl (p.interior hx.1 u)

lemma levelSet_eq_endpoints (p : Cut w g a) :
    levelSet w g a = endpoints A (superlevelSet w g a) := by
  refine Subset.antisymm (fun _ => p.endpoint) ?_
  intro x t
  change Endpoint A _ x at t
  exact ⟨t.mem.1, (show a ≤ g x from t.mem.2).eq_of_not_lt
    (fun u => t.not_interiorPoint (p.interior t.mem.1 u)) |>.symm⟩

lemma finite [T2Space A.X] (p : Cut w g a) : (levelSet w g a).Finite := by
  rw [p.levelSet_eq_endpoints]
  exact p.curveSet.finite_endpoints

lemma cancellation (p : Cut w g a) (o : Orientation.Field A)
    {f : ℝ → A.X} (r : ImmersedArc A f) (sub : MapsTo f seg (superlevelSet w g a))
    (l : f 0 ∈ levelSet w g a) (u : f 1 ∈ levelSet w g a) :
    localDegree o w (f 0) (derivAt A R g (f 0)) + localDegree o w (f 1) (derivAt A R g (f 1)) =
      0 := by
  have m : MapsTo f seg (TangleCategory.support w) := fun _ h => (sub h).1
  let v t := velocity A f t
  let L (t : ℝ) : ℝ := derivAt A R g (f t) (v t)
  have z (t) (ht : t ∈ seg) : w (f t) (v t) = 0 :=
    frame_velocity_eq_zero ht (r t ht).smoothAt (p.regularFrame _) m
  have ne (t) (ht : t ∈ seg) (h : f t ∈ levelSet w g a) : L t ≠ 0 := by
    intro e
    have q : ((w (f t)).prod (derivAt A R g (f t))) (v t) = 0 := Prod.ext (z t ht) e
    have vz : v t = 0 := (p.regular _ h).2.1 (q.trans (map_zero _).symm)
    have n : dualForm A (v t) (v t) = 1 := dualForm_velocity (r t ht)
    rw [vz, map_zero] at n
    exact zero_ne_one n
  have pos (t) (ht : t ∈ seg) (h : f t ∈ levelSet w g a)
      (b : ℝ) (hb : b ∈ seg) : 0 ≤ (b-t) * L t := by
    have minimum : IsMinOn (g ∘ f) seg t :=
      fun _ hx => h.2.trans_le (sub hx).2
    have hd : HasFDerivAt (g ∘ f) (derivAt R R (g ∘ f) t) t := by
      erw [d_self]
      have k := (p.regular _ h).1.comp (r t ht).smoothAt
      erw [smoothAt_self_iff] at k
      exact (k.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have q := minimum.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc _ _).segment_subset ht hb))
    have e : b - t = (b - t) • (1 : ℝ) := by simp
    erw [e, map_smul, (p.regular _ h).1.d_comp (r t ht).smoothAt] at q
    exact q
  have left : 0 < L 0 :=
    lt_of_le_of_ne (by simpa using pos _ seg_zero l _ seg_one) (ne _ seg_zero l).symm
  have right : L 1 < 0 :=
    lt_of_le_of_ne (by linarith [pos _ seg_one u _ seg_zero]) (ne _ seg_one u)
  have relation (t) (ht : t ∈ seg) :=
    localDegree_change_form o ((p.regularFrame _).surjective (m ht)) (z t ht)
      (dualForm_velocity (r t ht)) (derivAt A R g (f t))
  rw [(relation _ seg_zero).1 left, (relation _ seg_one).2 right]
  exact sub_eq_zero.mpr (tangentSign_endpoints o r p.regularFrame m)

theorem sum_localDegree_eq_zero [T2Space A.X] (p : Cut w g a) (o : Orientation.Field A) :
    ∑ᶠ x ∈ levelSet w g a, localDegree o w x (derivAt A R g x) = 0 := by
  obtain ⟨ι, fin, j, f, s, e⟩ := p.curveSet.strands
  have eq := p.levelSet_eq_endpoints
  rw [← e, s.endpoints_eq] at eq
  have sub (i) : f i '' (j i).ends ⊆ levelSet w g a := by
    rw [eq]
    exact fun _ h => mem_iUnion.mpr ⟨i, h⟩
  rw [eq, finsum_mem_iUnion]
  · let D x := localDegree o w x (derivAt A R g x)
    have k (m : CurveShape) (u : m.dom.X → A.X) (c : EmbeddedArc A m u)
        (h : u '' m.span ⊆ superlevelSet w g a) (k : u '' m.ends ⊆ levelSet w g a) :
        ∑ᶠ x ∈ u '' m.ends, D x = 0 := by
      cases m with
      | loop => simp [CurveShape.ends]
      | edge =>
        rw [finsum_mem_image (c.inj.mono CurveShape.edge.ends_sub)]
        change ∑ᶠ x ∈ ({0, 1} : Set ℝ), D (u x) = 0
        rw [finsum_mem_insert _ (by simp) (finite_singleton _), finsum_mem_singleton]
        exact p.cancellation o c.immersedArc (mapsTo_iff_image_subset.mpr h)
          (k ⟨_, .inl rfl, rfl⟩) (k ⟨_, .inr rfl, rfl⟩)
    have m (i) : ∑ᶠ x ∈ f i '' (j i).ends, D x = 0 :=
      k _ _ (s.embeddedArc i) (e ▸ route_subset i) (sub i)
    change ∑ᶠ i, ∑ᶠ x ∈ f i '' (j i).ends, D x = 0
    rw [funext m]
    simp
  · intro i k h
    exact (s.sep h).mono (image_mono (j i).ends_sub) (image_mono (j k).ends_sub)
  · exact fun i => p.finite.subset (sub i)

end Cut

end

end OAI.Geometry.Tangle.OrientedCut
