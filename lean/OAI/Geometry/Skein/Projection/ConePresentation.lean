import Mathlib.Analysis.InnerProductSpace.Dual
import OAI.Geometry.Skein.Projection.RadialExtension

/-!
Choose a positive time direction and parametrize a regular cone by a generic link.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

structure RegularCone(W : FramedSurface) : Prop extends HomogeneousSurface W where
  reg(x : SpaceTime)(n : x ≠ 0) : FramedLocus.RegularAt (fun _ : ℝ => framedLocus W) 0 x

namespace RegularCone
variable {W : FramedSurface} {x : SpaceTime}

lemma closed (w : RegularCone W) {S : Set SpaceTime} (a : IsClosed S) (b : 0 ∉ S) :
    IsClosed (W.support ∩ S) := by
   refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr ?_)
   intro x y
   by_cases u : x ∈ S
   · have h : ∀ᶠ z in 𝓝 x, z ∉ W.support :=
       (continuousAt_const.prodMk continuousAt_id).eventually
          ((w.reg x (ne_of_mem_of_not_mem u b)).away fun i => y ⟨i, u⟩)
     exact ⟨interior W.supportᶜ, fun _ i t => interior_subset i t.1, isOpen_interior,
         mem_interior_iff_mem_nhds.mpr h⟩
   exact ⟨Sᶜ, fun _ i t => i t.2, a.isOpen_compl, u⟩

def slice(W:FramedSurface):Set SpaceTime := W.support ∩ {x|euclideanRadius x=1}

lemma compact_unit_slice (w : RegularCone W) : IsCompact (slice W) :=
   (euclideanRadius.compact_closedBall 1).of_isClosed_subset
     (w.closed (isClosed_eq euclideanRadius.continuous continuous_const)
     (by simp)) (fun _ h=>h.2.le)

lemma normalize_mem(w : RegularCone W) (p : x ∈ W.support) :
    (euclideanRadius x)⁻¹ • x ∈ slice W := by
 have u := ne_of_mem_of_not_mem p w.avoidsOrigin
 refine ⟨((w.scale_invariant _ (inv_pos.mpr (euclideanRadius.pos u)) _).1.mpr p), ?_⟩
 change euclideanRadius _ = 1
 rw[euclideanRadius.smul_of_nonneg (inv_pos.mpr (euclideanRadius.pos u)).le,
     inv_mul_cancel₀ (euclideanRadius.pos u).ne']

variable {f : AmbientHomeomorph}

lemma pullsBackAt (w : RegularCone W) (n : RadialIsometry f) (x) :
    PullsBackAt W (W.pullback f) f x := by
 by_cases i : x = 0
 · subst x
   have m:f 0∉W.support:=by rw [n.apex];exact w.avoidsOrigin
   exact .of_not_mem m m
 exact PullsBackAt.pullback (n.locallyInvertible _ i)

lemma etch (w : RegularCone W) (n : RadialIsometry f) : RegularCone (W.pullback f) := by
 have z : 0 ∉ (W.pullback f).support :=
   fun y => w.avoidsOrigin (n.apex ▸ ((w.pullsBackAt n _).mem.mpr y))
 refine ⟨⟨w.zeroOffSupport.etch _, z, ?_, ?_⟩, ?_⟩

 · intro x
   by_cases u : x = 0
   · subst x;rw [map_zero]
   have a := n.locallyInvertible _ u
   have D:HasDerivAt (fun s:ℝ=>s • x) x 1:=by simpa using ((hasDerivAt_id' (1:ℝ)).smul_const x)
   have h : fderiv ℝ f x x = f x := by
      have k := ((show DifferentiableAt ℝ f ((1 : ℝ) • x) by rw [one_smul];exact a.differentiableAt).hasFDerivAt.comp_hasDerivAt _ D)
      erw[one_smul] at k
      exact (k.congr_of_eventuallyEq (f₁ := fun s => s • f x)
        (Eventually.mono (Ioi_mem_nhds (zero_lt_one' ℝ) : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t)
           fun _ y => (n.ray _ y x).symm)).unique
           (by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const (f x))
   change W.conormal _ (fderiv ℝ _ _ _) = _
   rw[h, w.radial_tangent]
 · intro k p x
   have v := dilationHomeomorph.smoothInvertible p.ne'
   have r := w.pullsBackAt n
   suffices g :
       PullsBackAt (W.pullback f) (W.pullback f) (k • ·) x from g.agrees_pullback
         (w.zeroOffSupport.etch _) (w.zeroOffSupport.etch _)
   have u : PullsBackAt W W (k •·) (f x) := .make (v.locallyInvertible _) (w.scale_invariant k p _)
   have y:PullsBackAt (W.pullback f) W f.symm (k • f x):=by rw [←n.ray _ p];exact (r _).inv
   exact ((y.comp u).comp (r _)).resp (Eventually.of_forall fun a => by
     rw[Function.comp_apply, Function.comp_apply, ←n.ray _ p, f.symm_apply_apply])
 intro x u

 let a := n.locallyInvertible _ u
 exact FramedLocus.RegularAt.pullback (r := fun _ => 0)
    (Eventually.of_forall fun _ => contDiffAt_const) (l := fun _ => f)
    ((continuousAt_snd.eventually a.smoothNear).mono fun _ j => j.comp _ contDiffAt_snd)
    (w.reg _ (n.map_ne_zero u)) a.surjective_deriv

lemma exists_missing_direction(w : RegularCone W) :
   ∃x : SpaceTime, euclideanRadius x = 1 ∧ x ∉ W.support := by
 by_contra! a
 have s : ∀x : SpaceTime, x ≠ 0→x ∈ W.support := by
    intro x h
    have p := inv_pos.mpr (euclideanRadius.pos h)
    exact (w.scale_invariant _ p x).1.mp
      (a _
        (by rw [euclideanRadius.smul_of_nonneg p.le, inv_mul_cancel₀ (euclideanRadius.pos h).ne']))

 obtain ⟨x, m⟩ := exists_ne (0 : SpaceTime)
 have t := w.reg x m
 obtain ⟨g, h, u, v⟩ := t.form (s _ m)
 have e : (fun y => g (0, y))=ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually u,
        isOpen_ne.eventually_mem m] with y h i
    exact h.mp (s _ i)

 have j := w.reg x m
 have k := j.rank (s _ m)
 rw [←v.self_of_nhds (s _ m)] at k

 obtain ⟨b, p⟩ := exists_ne (0 : TransversePlane)
 obtain ⟨r, y⟩ := k b
 change fderiv ℝ (fun y => g (0, y)) x _ = _ at y
 rw [e.fderiv_eq, fderiv_fun_const] at y
 exact p y.symm

end RegularCone

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

lemma euclideanRadius.square(x : SpaceTime) :
   euclideanRadius x^2 = x.1^2+x.2.1^2+x.2.2.1^2+x.2.2.2^2 := by
   rw [euclideanRadius, EuclideanSpace.norm_sq_eq]
   simp [Fin.sum_univ_succ, euclideanEquiv];ring

lemma euclideanRadius.abs_time_le(x:SpaceTime):|x.1|≤euclideanRadius x:=by
   nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2,
     euclideanRadius.nonneg x, sq_abs x.1, euclideanRadius.square x]

lemma euclideanRadius.eq_southPole(x : SpaceTime) (h : euclideanRadius x = 1) (j : x.1 ≤ -1) :
    x = (-1, 0) := by
   have z := -((1 : ℝ))
   have y : x.1=-1 := le_antisymm j (h ▸ (abs_le.mp (euclideanRadius.abs_time_le x)).1)
   have e := euclideanRadius.square x
   rw [h, y] at e
   exact Prod.ext y (Prod.ext
     (show x.2.1 = 0 by nlinarith [sq_nonneg x.2.2.1, sq_nonneg x.2.2.2])
     (Prod.ext
       (show x.2.2.1 = 0 by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2.2])
       (show x.2.2.2=0 by nlinarith [sq_nonneg x.2.1,sq_nonneg x.2.2.1])))

namespace Boost
open RadialIsotopy
variable {x : SpaceTime} {a : ℝ}

def boostMap (a : ℝ) (x : SpaceTime) : SpaceTime :=
  (x.1+a * euclideanRadius x, Real.sqrt (1-a^2) • x.2)

lemma one_sub_sq_pos (u:|a|<1):0<1-a^2:= sub_pos.mpr (by nlinarith [sq_abs a,abs_nonneg a])

lemma radius_boost (u:|a|<1):
   euclideanRadius (boostMap a x) = euclideanRadius x+a*x.1 := by
 let y := euclideanRadius x
 let k := Real.sqrt (1-a^2)
 have e : (euclideanRadius (boostMap a x))^2 = (euclideanRadius x+a*x.1)^2 := by
   rw [euclideanRadius.square]
   change (_+a*y)^2+(k*x.2.1)^2+(k*x.2.2.1)^2+(k*x.2.2.2)^2 = _
   rw [mul_pow, mul_pow, mul_pow]
   rw [show k^2 = 1-a^2 from Real.sq_sqrt (one_sub_sq_pos u).le]
   dsimp [y]
   linear_combination (a^2-1) * euclideanRadius.square x
 have n : 0 ≤ euclideanRadius x+a*x.1 := by
   have := (abs_le.mp (euclideanRadius.abs_time_le x))
   have h := abs_lt.mp u
   nlinarith
 nlinarith [euclideanRadius.nonneg (boostMap a x)]

lemma reverse (m: |a|<1): boostMap (-a) (boostMap a x)=(1-a^2) • x:=by
 rw [boostMap, radius_boost m]
 unfold boostMap
 simp only [neg_sq]
 rw[smul_smul, Real.mul_self_sqrt (one_sub_sq_pos m).le]
 exact Prod.ext (show x.1 + _+_ = (1-a^2)*x.1 by ring) rfl

def phase(a p : ℝ) := Real.smoothTransition p*a

lemma phase_lt_one (m:|a|<1)(p): |phase a p|<1:=by
 unfold phase;rw[abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg p)]
 exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one p)).trans_lt m

lemma line(m:|a|<1):RayFamily (fun p=>boostMap (phase a p)) where
 sm p x h := by
   let c := phase a
   let f : ℝ×SpaceTime→SpaceTime := Function.uncurry (fun p => boostMap (c p))
   have d : ContDiff ℝ ∞ c := Real.smoothTransition.contDiff.mul contDiff_const
   filter_upwards [(continuousAt_snd (p := (p, x))).eventually (euclideanRadius.smooth h)] with z n
   have w : ContDiffAt ℝ ∞ (c ∘ Prod.fst) z := (d.contDiffAt.comp _ contDiffAt_fst)
   exact (contDiffAt_snd.fst.add (w.mul (n.comp z contDiffAt_snd))).prodMk
      (((contDiffAt_const.sub (w.pow 2)).sqrt (one_sub_sq_pos (phase_lt_one m z.1)).ne').smul contDiffAt_snd.snd)
 proper p y n := by
   dsimp
   intro h
   have w := reverse (x := y) (phase_lt_one m p)
   rw [h] at w
   exact smul_ne_zero (one_sub_sq_pos (phase_lt_one m p)).ne' n (w.symm.trans
     (Prod.ext (by simp[boostMap]) (by simp[boostMap])))
 ray p k u z := by
   exact Prod.ext
      (show k*z.1+phase a p*euclideanRadius (k • z) = k*(z.1+_) by rw[euclideanRadius.smul_of_nonneg u.le];ring)
      (smul_comm ..)
 first:=by funext x;simp[boostMap,phase]

lemma dual(m:|a|<1):InverseUpToScale (fun p=>boostMap (phase a p)) (fun p=>boostMap (phase (-a) p)):=by
 rintro p x _
 exact ⟨_, one_sub_sq_pos (phase_lt_one m p), by
     dsimp;rw [show phase (-a) p = -phase a p from mul_neg .., reverse (phase_lt_one m p)]⟩

variable {W : FramedSurface}

lemma exists_positive_boost (w : RegularCone W) (pole : (-1, 0) ∉ W.support) :
  ∃a:ℝ, |a|<1 ∧ ∀x∈W.support,0<(boostMap a x).1:=by
 rcases Set.eq_empty_or_nonempty (RegularCone.slice W) with n|n
 · exact ⟨0, by simp, fun _ x => False.elim (n ▸ w.normalize_mem x : _ ∈ (∅:Set SpaceTime))⟩
 obtain ⟨x, j, h⟩ := w.compact_unit_slice.exists_isMinOn n continuous_fst.continuousOn
 have e:-1 < x.1 := lt_of_not_ge fun n => pole ((euclideanRadius.eq_southPole x j.2 n) ▸ j.1)
 obtain ⟨a, s, t⟩ := exists_between (max_lt (show -x.1 < 1 by linarith) (zero_lt_one' ℝ))
 refine ⟨a, by rw[abs_of_pos (lt_of_le_of_lt (le_max_right _ _) s)];exact t, ?_⟩
 intro y p
 let q := (euclideanRadius y)⁻¹ • y
 have m : x.1 ≤ q.1 := h (w.normalize_mem p)
 have pos := euclideanRadius.pos (ne_of_mem_of_not_mem p w.avoidsOrigin)
 change x.1 ≤ (euclideanRadius y)⁻¹*y.1 at m
 have r:-a < x.1:=by have := (le_max_left _ _).trans_lt s; linarith
 change 0 < y.1 + a *euclideanRadius y
 have o := mul_lt_mul_of_pos_left (r.trans_le m) pos
 rw[←mul_assoc, mul_inv_cancel₀ pos.ne'] at o
 linarith

lemma preserves_zero_x {a x}(m:|a|<1)(p):
   (normalize (fun s => boostMap (phase a s)) p x).2.1 = 0 ↔ x.2.1 = 0 := by
 by_cases h : x = 0
 · subst x; simp[RadialIsotopy.normalize, boostMap]
 have e := (euclideanRadius.pos h).ne'
 have u : euclideanRadius (boostMap (phase a p) x) ≠ 0 :=
   (euclideanRadius.pos ((line m).proper p x h)).ne'
 have d : Real.sqrt (1-phase a p^2) ≠ 0 := (Real.sqrt_pos.2 (one_sub_sq_pos (phase_lt_one m p))).ne'
 unfold RadialIsotopy.normalize
 change euclideanRadius x /euclideanRadius (boostMap (phase a p) x)* (Real.sqrt _ *x.2.1) = _ ↔ _
 rw[mul_eq_zero_iff_left (div_ne_zero e u), mul_eq_zero_iff_left d]

lemma exists_positive_extension (w : RegularCone W) (pole : (-1, 0) ∉ W.support) :
   ∃h U : AmbientHomeomorph, RadialIsometry h ∧ PositiveExtension U h ∧
     (∀x ∈ (W.pullback h).support, 0 < x.1) ∧
    (∀x, (U x).2.1 = 0 ↔ x.2.1 = 0) := by
 obtain ⟨a, m, v⟩ := exists_positive_boost w pole
 have e:|-a|<1:=by rwa[abs_neg]
 obtain ⟨k, V, t, p, d, _, _, r⟩ := (InverseUpToScale.normalized_radialEquivalence (line m) (line e) (dual m)
    (by simpa using dual e)).reach
 refine ⟨k.symm, V.symm, t.inv, p.inverse, ?_, by rw [r];exact fun _ => preserves_zero_x e _⟩
 intro x y
 have u : k.symm x ∈ W.support := y
 obtain ⟨x, rfl⟩ := k.surjective x
 rw [k.symm_apply_apply] at u
 have z := ne_of_mem_of_not_mem u w.avoidsOrigin
 rw [d, RadialIsotopy.normalize]
 exact mul_pos (div_pos (euclideanRadius.pos z) (euclideanRadius.pos ((line m).proper 1 x z))) (by
    change 0 < (boostMap (phase a 1) _).1
    rw[show phase a 1 = a by simp [phase]]
    exact v x u)

end Boost

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace Rotate

abbrev Orth := RealEuclidean 4 ≃ₗᵢ[ℝ] RealEuclidean 4

open scoped RealInnerProductSpace

lemma exists_positive_isometry {v w : RealEuclidean 4} (e : ‖v‖ = ‖w‖) (u : v ≠ 0) :
    ∃q : Orth, q v = w ∧ 0 < LinearMap.det q.toLinearMap := by
 by_cases i : v = w
 · subst i; refine ⟨LinearIsometryEquiv.refl ℝ _, rfl, ?_⟩
   exact (zero_lt_one' ℝ).trans_eq (LinearMap.det_id.symm)

 let K := ℝ ∙ v
 let Y := ℝ ∙ (v-w)
 have t : Module.finrank ℝ Kᗮ = 3 := by
    have p := K.finrank_add_finrank_orthogonal
    unfold K at p ⊢
    rw [finrank_span_singleton u, show Module.finrank ℝ (RealEuclidean 4) =
        4 from finrank_euclideanSpace_fin] at p
    omega
 refine ⟨K.reflection.trans Yᗮ.reflection,
         ?_, ?_⟩
 · change Yᗮ.reflection (K.reflection v) = _
   rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self (R := ℝ) v)]
   exact Submodule.reflection_sub e
 change 0 < LinearMap.det (Yᗮ.reflection.toLinearMap ∘ₗ K.reflection.toLinearMap)
 rw[LinearMap.det_comp, Submodule.det_reflection, Submodule.det_reflection, t,
    Submodule.orthogonal_orthogonal, finrank_span_singleton (sub_ne_zero.mpr i)]
 norm_num

def coordinateIsometry(q : Orth) : SpaceTime≃L[ℝ]SpaceTime :=
  (euclideanEquiv.trans q.toContinuousLinearEquiv).trans euclideanEquiv.symm

lemma radial_extension(q : Orth) (w : 0 < LinearMap.det q.toLinearMap) :
    RadialIsometry (coordinateIsometry q).toHomeomorph ∧ PositiveExtension
      (coordinateIsometry q).toHomeomorph (coordinateIsometry q).toHomeomorph := by
 let F := coordinateIsometry q
 have i : SmoothInvertible F :=
    ⟨F.contDiff, F.bijective, fun x => by rw [F.fderiv]; exact F.surjective⟩
 refine ⟨⟨?_, fun _ _ _ => F.map_smul _ _, fun _ _ => i.locallyInvertible _⟩,
   i, ?_, EventuallyEq.rfl⟩
 · intro x; change ‖euclideanEquiv (euclideanEquiv.symm (q (euclideanEquiv x)))‖ = ‖euclideanEquiv x‖
   rw [euclideanEquiv.apply_symm_apply, q.norm_map]
 change 0 < (fderiv ℝ F 0).det
 rw[F.fderiv]
 exact w.trans_eq (q.toLinearMap.det_conj euclideanEquiv.symm.toLinearEquiv).symm

lemma exists_avoiding_rotation {W : FramedSurface} (w : RegularCone W) (q : SpaceTime→L[ℝ]ℝ)
    (h : q ≠ 0→∀x ∈ W.support, q x ≠ 0) :
    ∃f : AmbientHomeomorph, RadialIsometry f ∧ PositiveExtension f f ∧ f (-1, 0) ∉ W.support ∧
      (q ≠ 0→∀x, q (f x) = 0 ↔ x.2.1 = 0) := by
 by_cases e : q = 0
 · obtain ⟨x, t, u⟩ := w.exists_missing_direction
   let b : SpaceTime := (-1, 0)
   have v : euclideanRadius b = 1 := by
      nlinarith [(show euclideanRadius b^2 = 1 by rw [euclideanRadius.square];simp[b]), euclideanRadius.nonneg b]
   obtain ⟨g, z, p⟩ :=
     exists_positive_isometry (v.trans t.symm) (norm_ne_zero_iff.mp (show euclideanRadius b ≠
           0 from v.symm ▸ one_ne_zero))
   exact ⟨(coordinateIsometry g).toHomeomorph, (radial_extension g p).1, (radial_extension g p).2,
      by change euclideanEquiv.symm (g (euclideanEquiv b))∉_;rwa [z,euclideanEquiv.symm_apply_apply],fun m=>(m e).elim⟩

 let b : RealEuclidean 4 := EuclideanSpace.single 1 1
 have v:‖b‖=1:=by simp[b]
 obtain ⟨w, j⟩ := (InnerProductSpace.toDual ℝ _).surjective
    (q ∘L euclideanEquiv.symm.toContinuousLinearMap)
 have link(y : SpaceTime) : q y=⟪w, euclideanEquiv y⟫:=by
    rw [←InnerProductSpace.toDual_apply_apply, j]
    simp
 have t : w ≠ 0 := by
    rintro rfl
    exact e (by apply ContinuousLinearMap.ext;intro x; rw [link, inner_zero_left];rfl)
 obtain ⟨g, z, p⟩ := exists_positive_isometry (show ‖b‖ = ‖(‖w‖)⁻¹ • w‖ by rw [v, norm_smul, Real.norm_eq_abs];simp [t]) (show b ≠ 0 by exact norm_ne_zero_iff.mp (by rw[v];simp))
 let F := (coordinateIsometry g).toHomeomorph
 have y(x : SpaceTime) : q (F x) = 0 ↔ x.2.1 = 0 := by
    rw [link]
    change ⟪w, euclideanEquiv (euclideanEquiv.symm (g (euclideanEquiv x)))⟫=0 ↔ _
    rw [euclideanEquiv.apply_symm_apply]
    have h := g.inner_map_map b (euclideanEquiv x)
    rw [z, real_inner_smul_left] at h
    have n : ‖w‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr t)
    rw [←mul_eq_zero_iff_left n, h]
    simp [b, EuclideanSpace.inner_single_left, euclideanEquiv]
 exact ⟨F, (radial_extension g p).1, (radial_extension g p).2,
    fun i => h e _ i ((y _).mpr rfl), fun _ => y⟩

end Rotate

lemma RegularCone.exists_positive_reparam {W : FramedSurface} (w : RegularCone W)
    (q : SpaceTime→L[ℝ]ℝ) (h : q ≠ 0→∀x ∈ W.support, q x ≠ 0) :
   ∃F H : AmbientHomeomorph, RadialIsometry H ∧ PositiveExtension F H ∧
     (∀x ∈ (W.pullback H).support, 0 < x.1) ∧
     (q ≠ 0→∀x, q (F x) = 0 ↔ x.2.1 = 0) := by
 obtain ⟨f, a, p, y, k⟩ := Rotate.exists_avoiding_rotation w q h
 obtain ⟨u, v, e, i, m, g⟩ := Boost.exists_positive_extension (w.etch a) y
 exact ⟨f*v, f*u, a.mul e, p.then i, m, fun j _ => (k j _).trans (g _)⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Function
namespace RegularCone
variable {W : FramedSurface}

lemma regular_unit_slice(w : RegularCone W) (d : ∀x ∈ W.support, 0 < x.1) :
    (W.slice 1).regular := by

 have e(y:Space):((1:ℝ),y)≠(0:SpaceTime):=by simp
 refine ⟨?_, ?_⟩
 · let F := fun x : SpaceTime => x.1⁻¹ • x.2
   suffices k : F '' slice W = (W.slice 1).support by
      rw [←k]
      exact w.compact_unit_slice.image_of_continuousOn (continuousOn_fst.inv₀
         (fun _ i => (d _ i.1).ne') |>.smul continuousOn_snd)
   ext y; constructor
   · rintro ⟨x, i, rfl⟩
     convert (w.scale_invariant _ (inv_pos.mpr (d _ i.1)) x).1.mpr i.1 using 1
     change ((1 : ℝ), F x) ∈ W.support ↔ x.1⁻¹ • x ∈ W.support
     simp[F, (d _ i.1).ne', show x.1⁻¹ • x = (x.1⁻¹*x.1, x.1⁻¹ • x.2) from rfl]
   intro h
   refine ⟨_, w.normalize_mem h, ?_⟩
   have n := (euclideanRadius.pos (e y)).ne'
   simp [F, n]
 intro y

 let i := w.reg _ (e y)
 refine ⟨fun r => ((continuousAt_const (y := (0 : ℝ))).prodMk
       ((continuousAt_const (y := (1 : ℝ))).prodMk continuousAt_snd (x := ((0 : ℝ), y)))).eventually
     (i.away r),
    ?_, fun r => ?_⟩
 · intro a b
   obtain ⟨u, m⟩ := i.rank a b
   change W.conormal _ _ = _ at m
   have p:W.conormal (1,y) (u - u.1 • ((1:ℝ),y))=b:=by rw [map_sub,m,map_smul,w.radial_tangent];simp
   refine ⟨u.2-u.1 • y, ?_⟩
   apply Eq.trans (congrArg (W.conormal (1, y)) _) p
   exact Prod.ext (by simp) (by simp)
 convert (i.form r).pullback (r := fun _ : ℝ => 0) (Eventually.of_forall fun _ => contDiffAt_const)
    (l := fun _ (v : Space) => (1, v)) (Eventually.of_forall fun _ => contDiffAt_const.prodMk contDiffAt_snd) using 1

 funext t
 ext1
 · rfl
 funext z
 change _ = _ ∘L fderiv ℝ _ z
 erw [((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) z).prodMk (hasFDerivAt_id z)).fderiv];rfl

lemma agrees_with_cone (w : HomogeneousSurface W) (d : ∀x ∈ W.support, 0 < x.1) {M : GenericLink}
    (i : M.curve = W.slice 1) (x) :
    W.AgreeAt (M.Cone 0) x := by
 by_cases h : 0 < x.1
 · let p := GenericLink.radialCoordinate (0 : Space)
   let k := w.pullback_scale (f := fun z => z) (p := x) differentiableAt_id
       (r := fun z => z.1⁻¹) (differentiableAt_fst.inv h.ne') (inv_pos.mpr h)
   have z:(W.pullback (fun x=>x)).AgreeAt W x:=by rw [FramedSurface.pullback_id];exact .refl ..
   refine FramedSurface.AgreeAt.trans (FramedSurface.AgreeAt.trans ((k.trans z).symm) ?_)
     (GenericLink.radial_pullback h).symm
   rw [i]
   have e : (fun z : SpaceTime => z.1⁻¹ • z)=ᶠ[𝓝 x] fun z => ((1 : ℝ), p z) :=
     (continuousAt_fst.eventually (isOpen_ne.eventually_mem h.ne')).mono fun a b => by
       exact Prod.ext (inv_mul_cancel₀ b) (by simp [p, GenericLink.radialCoordinate])
   refine ⟨iff_of_eq (congrArg (· ∈ W.support) e.self_of_nhds), ?_⟩
   change W.conormal _ ∘L _ = _
   erw [e.fderiv_eq, e.self_of_nhds,
      ((hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).prodMk (((GenericLink.smoothAt_radialCoordinate h).differentiableAt (by simp)).hasFDerivAt)).fderiv];rfl
 have t : x ∉ (M.Cone 0).support := fun y => h (GenericLink.shell y).1
 exact (w.zeroOffSupport.copy (fun y => h (d _ y))).trans ((M.zeroOffSupport_cone _).copy t).symm

end RegularCone

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Function
namespace RadialIsotopy

def conicalLift (f : ℝ→Space→Space) (p : ℝ) (x : SpaceTime) : SpaceTime :=
   if 0 < x.1 then (x.1, x.1 • f p (x.1⁻¹ • x.2)) else x

variable {f : ℝ→Space→Space} {p : ℝ} {x : SpaceTime}

lemma rayFamily_conicalLift (d : DiffeomorphismFamily f) {K : Set Space} (h : IsCompact K)
    (i : ∀p x, x ∉ K→ f p x = x)
    (u : f 0 = id) : RayFamily (conicalLift f) where
 sm p x m := by
   by_cases j : 0 < x.1
   · let g : SpaceTime×ℝ→SpaceTime := fun y => (y.1.1, y.1.1 • f y.2 (y.1.1⁻¹ • y.1.2))
     let b := fun y : ℝ×SpaceTime => g (y.2, y.1)
     have s : ∀z : ℝ×SpaceTime, 0 < z.2.1→ContDiffAt ℝ ∞ b z := fun z y =>
       contDiffAt_snd.fst.prodMk (contDiffAt_snd.fst.smul (d.smooth.contDiffAt.comp _
          (contDiffAt_fst.prodMk ((contDiffAt_snd.fst.inv y.ne').smul contDiffAt_snd.snd))))
     exact ((continuousAt_snd (p := (p, x))).fst.eventually (isOpen_Ioi.eventually_mem j)).mono
        fun z y => (s z y).congr_of_eventuallyEq (((continuousAt_snd (p := z)).fst.eventually
          (isOpen_Ioi.eventually_mem y)).mono fun _ h => ite_eq_left h)

   have s : ∀ᶠ z in 𝓝 (p, x), conicalLift f z.1 z.2 = z.2 := by
     by_cases a : x.1 = 0
     · have k : x.2 ≠ 0 := fun y => m (Prod.ext a y)
       filter_upwards [
         UpperCompactAt.near_uniform (P := fun z v => (z : ℝ×SpaceTime).2.2 ≠ z.2.1•v) (p := (p, x)) h fun v _ =>
           ((show Continuous (fun z : (ℝ×SpaceTime)×Space => z.1.2.2-z.1.2.1 • z.2) from by fun_prop).continuousAt (x := ((p, x), v))|>.eventually
             (isOpen_ne.eventually_mem (show x.2-x.1 • v≠0 by simpa [a] using k))).mono fun _=>sub_ne_zero.mp
        ] with z u
       by_cases q : 0 < z.2.1
       · unfold conicalLift;rw [ite_eq_left q, i _ _
           (fun y => u _ y ((smul_inv_smul₀ q.ne' _).symm)), smul_inv_smul₀ q.ne']
       exact ite_eq_right q
     exact ((continuousAt_snd (p := (p, x))).fst.eventually (eventually_le_nhds
           ((le_of_not_gt j).lt_of_ne a))).mono
       fun _ h => ite_eq_right (not_lt.mpr h)
   exact s.eventually_nhds.mono fun z k => contDiffAt_snd.congr_of_eventuallyEq k

 proper p x m := by
   by_cases j : 0 < x.1
   · simp [conicalLift, j, j.ne']
   simpa [conicalLift, j]
 ray p r e x := by
   by_cases j : 0 < x.1
   · rw [conicalLift, conicalLift, ite_eq_left (show 0 < (r • x).1 from mul_pos e j), ite_eq_left j]
     simp [smul_smul, e.ne']
   rw [conicalLift, conicalLift, ite_eq_right (show ¬0 < (r • x).1 from not_lt.mpr
       (mul_nonpos_of_nonneg_of_nonpos e.le (le_of_not_gt j))), ite_eq_right j]
 first:=by
   funext x; by_cases j : 0 < x.1
   · simp [conicalLift, j, u, j.ne']
   simp [conicalLift, j]

lemma conicalLift_inverse (d : DiffeomorphismFamily f) (p x) :
   conicalLift d.inv p (conicalLift f p x) = x ∧ conicalLift f p (conicalLift d.inv p x) = x := by
 by_cases j : 0 < x.1
 · simp [conicalLift, j, inv_smul_smul₀ j.ne', DiffeomorphismFamily.inv, (d.invertible _).left_inv,
       (d.invertible _).right_inv, smul_inv_smul₀ j.ne']
 simp[conicalLift, j]

end RadialIsotopy

open RadialIsotopy

lemma RegularCone.presentation_of_positive (W) (a : RegularCone W) (p : ∀x ∈ W.support, 0 < x.1)
    (sep : Prop) (m : sep→∀x ∈ W.support, x.2.1 ≠ 0) :
  ∃F T : AmbientHomeomorph, ∃M : GenericLink, RadialIsometry T ∧ PositiveExtension F T ∧
    (∀x, PullsBackAt W (M.Cone 0) T x) ∧
     (sep→∀x, (F x).2.1 = 0 ↔ x.2.1 = 0) := by
 let U:Set Space:={v|sep→v.1≠0}
 have u : IsOpen U := isOpen_iff_forall_mem_open.mpr fun x y => by
   by_cases b : sep
   · exact ⟨{v|v.1≠0},fun _ i _=>i,isOpen_ne.preimage continuous_fst,y b⟩
   exact ⟨univ, fun _ _ h => (b h).elim, isOpen_univ, trivial⟩
 obtain ⟨Θ, _, _, _, g, d, j, i, ⟨K, h, k⟩, z⟩ :=
   FramedCurve.exists_generic_perturbation (a.regular_unit_slice p) U u
   (fun y r b => m b (1, y) r)
 obtain ⟨ε, x, r⟩ := Metric.mem_nhds_iff.mp i
 obtain ⟨θ, s, y⟩ := ((mem_closure_iff_frequently.mp (z.dense 0)).and_eventually
     (Metric.ball_mem_nhds (0 : Θ) x)).exists

 let t : ℝ→Θ := fun p => Real.smoothTransition p • θ
 let f := g ∘ t
 have e:f 0=id:= by simp [f,t,Function.id_def,j]
 have b : DiffeomorphismFamily f := by
   refine ⟨fun p => r ?_, d.comp (f := fun z : ℝ×Space => (t z.1, z.2))
       (((Real.smoothTransition.contDiff.comp
      contDiff_fst).smul contDiff_const).prodMk contDiff_snd)⟩
   have h := (convex_ball (0 : Θ) ε)
      (Metric.mem_ball_self (x:=(0:Θ)) x) y (sub_nonneg.mpr <| Real.smoothTransition.le_one _)
       (Real.smoothTransition.nonneg p) (sub_add_cancel 1 _)
   rwa [smul_zero, zero_add] at h
 have gn : (W.slice 1).pullback (f 1) |>.generic := by
   dsimp [f, t];rw[ Real.smoothTransition.one_of_one_le (le_refl ..), one_smul]
   exact by_contra fun c => s c
 have v := rayFamily_conicalLift b h (fun _ _ l => k _ _ fun c => l c.2) e
 have w := rayFamily_conicalLift b.back h
    (fun _ _ l => (b.invertible _).bijective.1 ((b.invertible _).right_inv ..|>.trans (show f _ _ = _ from k _ _ fun c => l c.2).symm))
    (funext fun x => (b.invertible 0).bijective.1 ((b.invertible 0).right_inv x |>.trans (congrFun e _).symm))

 obtain ⟨T, F, l, u, c, _, eq, _⟩ := InverseUpToScale.normalized_radialEquivalence v w
    (fun p x _ => ⟨1, one_pos, (conicalLift_inverse b p x).1.trans (one_smul _ _).symm⟩)
    (fun p x _ => ⟨1, one_pos, (conicalLift_inverse b p x).2.trans (one_smul _ _).symm⟩)|>.reach
 have q : ∀x ∈ (W.pullback T).support, 0 < x.1 := fun x h => by
    by_contra! i
    have j := p _ h
    change 0 < (T x).1 at j
    have n : x ≠ 0 :=
      fun e => a.avoidsOrigin ((congrArg T e |>.trans l.apex) ▸ (show T x ∈ W.support from h))
    rw[c, RadialIsotopy.normalize, conicalLift, ite_eq_right (not_lt.mpr i)] at j
    apply i.not_gt
    simpa [(euclideanRadius.pos n).ne'] using j

 have at1 : (W.pullback T).slice 1 = (W.slice 1).pullback (f 1) := by
    have n (x:Space):((1:ℝ),x)≠(0:SpaceTime):=by simp
    have D (x : Space) : DifferentiableAt ℝ (conicalLift f 1) (1, x) := (ContDiffAt.comp
      ((1 : ℝ), x) ((v.sm 1 _ (n x)).self_of_nhds)
       (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    suffices m : ((W.pullback (conicalLift f 1)).slice 1) = (W.slice 1).pullback (f 1) by
      rw [←m]
      have o(x : Space) : (W.pullback T).AgreeAt (W.pullback (conicalLift f 1)) (1, x) := by
        have y := v.proper 1 _ (n x)
        rw[c]
        apply a.pullback_scale (f := conicalLift f 1)
        · exact D x
        · simp_rw [div_eq_mul_inv]
          exact ((euclideanRadius.smooth (n x)).self_of_nhds.differentiableAt (by simp)).mul
           ((((euclideanRadius.smooth y).self_of_nhds.differentiableAt (by simp)).comp _ (D x)).inv
             (euclideanRadius.pos y).ne')
        · exact div_pos (euclideanRadius.pos (n x)) (euclideanRadius.pos y)
      unfold FramedSurface.slice
      refine congr (congrArg FramedCurve.mk (Set.ext fun x => (o x).1)) ?_
      funext x
      rw [(o x).2]

    have ff(x): conicalLift f 1 (1,x)=(1,f 1 x):=by simp[conicalLift]
    refine congr (congrArg FramedCurve.mk (Set.ext fun x => iff_of_eq
          (congrArg (· ∈ W.support) (ff x)))) ?_
    funext x
    change (W.conormal _ ∘L _) ∘L _ = (W.conormal _ ∘L _) ∘L _
    rw[ff]
    have e := ((D x).hasFDerivAt.comp x ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).prodMk
       (hasFDerivAt_id x)))

    rw [show conicalLift f 1 ∘ Prod.mk 1 = (fun x => (1, f 1 x)) from funext ff] at e
    refine congrArg (ContinuousLinearMap.comp (W.conormal (1, f 1 x)))
      (e.unique ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).prodMk
          (((b.invertible _).smooth.differentiable (by simp) _).hasFDerivAt)))
 let M : GenericLink :=
   ⟨_, (a.etch l).zeroOffSupport.framedCurve _, (a.etch l).regular_unit_slice q, at1.symm ▸ gn⟩
 refine ⟨F, T, M, l, u, fun x => ?_ , ?_⟩

 · have m := agrees_with_cone (a.etch l).toHomogeneousSurface q (M := M) rfl x
   exact ⟨m.1, fun y => (a.pullsBackAt l _).locallyInvertible (m.1.mpr y), fun _ => m.2⟩
 intro sp z
 -- F fixes plane pointwise.
 suffices hh : ∀x : SpaceTime, x.2.1 = 0→ F x = x by
   exact ⟨fun i => (F.injective (hh _ i).symm ▸ i : z.2.1 = 0), fun i => by rwa [hh _ i]⟩
 intro y i
 rw[eq, reparametrized, RadialIsotopy.normalize]
 by_cases j : y = 0
 · simp [j]
 rw [show conicalLift f _ y = y from ?_];swap
 · unfold conicalLift
   split
   · next h =>
      rw [show f _ _ = _ from k _ _ ?_]
      swap
      · exact fun b => b.1 sp (by simp [i])
      rw [smul_inv_smul₀ h.ne']
   exact rfl
 simp [(euclideanRadius.pos j).ne']

lemma PositiveExtension.deflate{F H} (f : PositiveExtension F H) (u : RadialIsometry H)
   (q : SpaceTime→L[ℝ]ℝ)(m : ∀x, q (F x) = 0 ↔ x.2.1 = 0)(x : SpaceTime) :
     q (H x) = 0 ↔ x.2.1 = 0 := by
 by_cases j : x = 0
 · simp[j, u.apex]
 have dd : Tendsto (fun k : ℝ => k • x) atTop (cocompact SpaceTime) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact Tendsto.congr' (f₁ := fun k : ℝ => k*‖x‖)
      ((eventually_ge_atTop 0).mono fun k h => by simp[norm_smul, abs_of_nonneg h])
      (tendsto_id.atTop_mul_const (norm_pos_iff.mpr j))
 obtain ⟨k, t, e⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (dd.eventually f.agreesAtInfinity.eventually)).exists
 · have h := m (k • x); rw [e, u.ray _ t, map_smul] at h
   simpa [t.ne'] using h

lemma RegularCone.exists_cone_presentation {W} (w : RegularCone W) (q : SpaceTime→L[ℝ]ℝ)
  (m : q ≠ 0→∀x ∈ W.support, q x ≠ 0) :
  ∃F T : AmbientHomeomorph, ∃M : GenericLink, RadialIsometry T ∧ PositiveExtension F T ∧
    (∀x, PullsBackAt W (M.Cone 0) T x) ∧
    (q ≠ 0→∀x, q (F x) = 0 ↔ x.2.1 = 0) := by
 obtain ⟨G, H, a, b, r, p⟩ := w.exists_positive_reparam q m
 obtain ⟨F, T, M, u, g, d, h⟩ := presentation_of_positive _ (w.etch a) r (q ≠ 0)
    (fun y x i j => m y _ i ((b.deflate a q (p y) x).mpr j))
 exact ⟨G*F, H*T, M, a.mul u, b.then g, fun x => (w.pullsBackAt a _).comp (d x),
    fun y x => (p y _).trans (h y _)⟩

end

end OAI.Geometry.Skein.Projection
