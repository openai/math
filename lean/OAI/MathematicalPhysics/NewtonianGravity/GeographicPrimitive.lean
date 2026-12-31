module

public import OAI.MathematicalPhysics.NewtonianGravity.GeographicAnalytic
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton

/-!
# Geographic primitive identities and canonicity

Pullback of primitives for all geographic charts (primitive of
the **negative** of the symplectic form). Use the cotangent one-form
on rays and on centers, and the radial one-form on spinors.

Also the moment interpretation: in the full chart, rotation can be
realized locally in time as Hamiltonian motion for the corresponding
component of total angular momentum.
-/

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity
open scoped FastNormed RealInnerProductSpace
open Filter Topology

/-! ## Linear primitives and the center cotangent form -/

namespace Symp

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {B Ω : Bil E} {C σ : Bil F}

/-- The linear one-form `B` (point in first slot, tangent in second)
has negative exterior derivative `Ω`. -/
@[expose] def IsLiouville (B Ω : Bil E) : Prop := ∀ u v, B v u - B u v = Ω u v

lemma IsLiouville.d1_swap (h : IsLiouville B Ω) (x u v : E) :
    d1 B x v u = Ω u v := by
  rw [d1_apply, B.fderiv]
  exact h u v

lemma IsLiouville.prod (hB : IsLiouville B Ω) (hC : IsLiouville C σ) :
    IsLiouville (prodForm B C) (prodForm Ω σ) := by
  intro u v
  rw [prodForm_apply, prodForm_apply, prodForm_apply, add_sub_add_comm, hB, hC]

lemma IsLiouville.pull (hC : IsLiouville C σ) (A : E →L[ℝ] F) :
    IsLiouville (pull C A) (pull σ A) := by
  intro u v
  rw [pull_apply, pull_apply, pull_apply, hC]

lemma IsLiouville.preserves (hB : IsLiouville B Ω) (hC : IsLiouville C σ)
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (h : ∀ᶠ y in 𝓝 x, ∀ u, C (f y) (fderiv ℝ f y u) = B y u) :
    Preserves Ω σ (fderiv ℝ f x) := by
  have he : pull1 C f =ᶠ[𝓝 x] B :=
    h.mono fun _ hy => ContinuousLinearMap.ext hy
  intro u v
  rw [← hB.d1_swap x, ← d1_congr he, d1_pull1 C.differentiableAt hf, pull2_apply, hC.d1_swap]

/-- Radial (skew) primitive: half the pairing of velocity against position. -/
@[expose] def radialForm (Ω : Bil E) : Bil E := (1 / 2 : ℝ) • Ω.flip

lemma radialForm_apply (Ω : Bil E) (x v : E) :
    radialForm Ω x v = Ω v x / 2 := by
  exact (one_div_mul_eq_div ..)

lemma IsSkew.isLiouville (h : IsSkew Ω) : IsLiouville (radialForm Ω) Ω := by
  intro u v
  rw [radialForm_apply, radialForm_apply, h v u]
  ring

variable (Q : Type*) [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- The tautological one-form, p dq. -/
@[expose] def liouville : Bil (Q × Q) :=
  (innerSL ℝ).flip.bilinearComp (.snd ..) (.fst ..)

lemma liouville_apply (x v : Q × Q) :
    liouville Q x v = ⟪v.1, x.2⟫ := by
  rw [liouville, ContinuousLinearMap.bilinearComp_apply]
  rfl

lemma isLiouville_canon : IsLiouville (liouville Q) (canon Q) := by
  intro u v
  rw [liouville_apply, liouville_apply, canon_apply]

end Symp

open Symp Center

/-- Tautological one-form on the center pairs. -/
@[expose] def centerLiouville (d : ℕ) : Bil (Center d) :=
  pull (liouville _) (toQP d).toContinuousLinearMap

lemma centerLiouville_apply (d) (x v : Center d) :
    centerLiouville d x v = ⟪qq d v, pp d x⟫ := by
  rw [centerLiouville, pull_apply, liouville_apply]
  rfl

lemma isLiouville_center (d) : IsLiouville (centerLiouville d) (centerForm d) := by
  intro u v
  rw [centerLiouville_apply, centerLiouville_apply, centerForm_apply]

namespace Geographic

open scoped FastRotation

variable {d : ℕ} (hd : d = 2 ∨ d = 3)

/-! ## Primitive identities -/

section

open ContinuousLinearMap renaming map_zero → clm_zero, map_add → clm_add, map_smul → clm_smul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x v : E}

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma dx_unique {f g : E → F} {a b}
    (hf : Dx x v f a) (hg : Dx x v g b) (h : ∀ t, f t = g t) : a = b := by
  rw [← hf.eq, ← hg.eq, funext h]

private lemma dx_through {f : E → F} {a} (hf : Dx x v f a) (g : F → G)
    (hg : AnalyticAt ℝ g (f x)) :
    ∃ b, Dx x v (fun t => g (f t)) b :=
  ⟨_, (Dx.fderiv hg.differentiableAt a).comp hf⟩

end

variable {s c : E → Center d} {ds dc : Center d}

/-! ### Stereographic -/

local notation "X" => axis d 0
local notation "T" => tailIncl d

include hd in
lemma stereoDen_smul_dx {q : E → V (d - 1)} {dq dn}
    (hq : Dx x v q dq) (hn : Dx x v (fun t => stereoDir d (q t)) dn) :
    stereoDen (q x) • dn = shortestRot X (stereoDir d (q x)) (T dq) := by
  have hD : Dx x v (fun t => stereoDen (q t)) (⟪q x, dq⟫ / 2) :=
    ((hq.norm_sq.div_const 4).const_add 1).congr (by ring)
  rw [shortest_stereoDir_tail (by omega), eq_sub_iff_add_eq, add_comm]
  have hf := hD.smul (hn.add_const X)
  refine dx_unique hf ((hq.clm_comp T).const_add ((2 : ℝ) • X)) ?_
  intro t
  rw [stereoDir_add, smul_inv_smul₀ (stereoDen_ne _)]

include hd in
lemma primitive_stereo (hc : Dx x v c dc) {dy}
    (hy : Dx x v (fun t => stereo (c t)) dy) :
    liouville (V d) (stereo (c x)) dy = centerLiouville d (c x) dc := by
  rw [liouville_apply, centerLiouville_apply, stereo_snd_eq (by omega),
    real_inner_smul_right, ← real_inner_smul_left,
    stereoDen_smul_dx hd (hc.clm_comp _) hy.fst, ← stereo_fst,
    (isRot_shortest_stereo hd _).isOrth.inner_map_map, inner_tailIncl_tailIncl]

include hd in
lemma preserves_stereo (c : Center d) :
    Preserves (centerForm d) (canon (V d)) (fderiv ℝ stereo c) := by
  refine (isLiouville_center d).preserves (isLiouville_canon _) (analyticAt_stereo c).contDiffAt
    (Eventually.of_forall fun c dc => ?_)
  exact primitive_stereo hd (Dx.id ..) (Dx.fderiv (analyticAt_stereo c).differentiableAt dc)

/-! ### Rotation term -/

abbrev raysLiouville (d : ℕ) : Bil (Rays d) := prodForm (liouville (V d)) (liouville (V d))
abbrev raysForm (d : ℕ) : Bil (Rays d) := prodForm (canon (V d)) (canon (V d))

lemma raysLiouville_apply (d) (x v : Rays d) :
    raysLiouville d x v = liouville (V d) x.1 v.1 + liouville (V d) x.2 v.2 :=
  prodForm_apply ..

lemma isLiouville_rays (d) : IsLiouville (raysLiouville d) (raysForm d) :=
  (isLiouville_canon (V d)).prod (isLiouville_canon _)

variable {R : E → V d →L[ℝ] V d} {dR : V d →L[ℝ] V d}
variable {z : E → Rays d} {dz : Rays d}

lemma primitive_mapRay (hR : Dx x v R dR) (hr : ∀ᶠ t in 𝓝 x, IsOrth (R t))
    {y : E → Ray d} {dy dout} (hy : Dx x v y dy)
    (ho : Dx x v (fun t => mapRay (R t) (y t)) dout) :
    liouville (V d) (mapRay (R x) (y x)) dout =
      ⟪wedge (y x).1 (y x).2, bodyMC (R x) dR⟫ + liouville (V d) (y x) dy := by
  have hi := hr.self_of_nhds
  have he := dx_unique ho.fst (hR.clm_apply hy.fst) (fun _ => rfl)
  rw [← hR.mul_spin_bodyMC hr, mul_apply_eq_comp] at he
  simp only [liouville_apply, he, mapRay_apply, inner_add_left, hi.inner_map_map]
  rw [inner_spin_left, real_inner_comm (wedge _ _)]

lemma primitive_rotate (hR : Dx x v R dR) (hr : ∀ᶠ t in 𝓝 x, IsOrth (R t))
    (hz : Dx x v z dz) {dout}
    (ho : Dx x v (fun t => rotate (R t) (z t)) dout) :
    raysLiouville d (rotate (R x) (z x)) dout =
      ⟪totalJ (z x), bodyMC (R x) dR⟫ + raysLiouville d (z x) dz := by
  simp only [raysLiouville_apply, rotate_apply, totalJ, inner_add_left]
  rw [primitive_mapRay hR hr hz.fst ho.fst, primitive_mapRay hR hr hz.snd ho.snd,
    add_add_add_comm]

/-! ### Attitude -/

include hd

private lemma dx_east (θ r : ℝ) :
    Dx θ r (turn (east d)) (turn (east d) θ * spin (r • east d)) := by
  rcases hd with rfl | rfl
  · rw [east_two]
    simp only [show turn (0 : Biv 2) = fun _ => 1 from funext turn_pole_zero,
      smul_zero, clm_zero, mul_zero]
    exact Dx.const ..
  · rw [east_three]
    refine (dx_turn (Or.inr rfl) (norm_axis (by decide)) _ _).congr ?_
    rw [clm_smul]
    refine ContinuousLinearMap.ext fun x => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, smul_apply, smul_apply, clm_smul, turn_spin]

lemma dx_attFrame (hs : Dx x v s ds) :
    Dx x v (fun t => attFrame (s t))
      (spin ((pair1 d ds).1 • north d) * attFrame (s x) +
        attFrame (s x) * spin ((-(pair2 d ds).1) • east d)) := by
  have ha := (dx_azimuth hd _ _).comp ((hs.clm_comp (pair1 d)).fst)
  have hb := (dx_east hd _ _).comp (hs.clm_comp (pair2 d)).fst.neg
  simp only [attFrame, frame]
  exact (ha.mul hb).congr (by simp only [mul_assoc])

omit hd in
private lemma bodyMC_spin_mul {A : V d →L[ℝ] V d} (ha : IsOrth A) (a : Biv d) :
    bodyMC A (spin a * A) = wedgeMap (vadj A) a := by
  apply ha.isOrth_wedgeMap.injective
  rw [wedgeMap_bodyMC ha, labMC_spin_mul ha, ← vadj_wedgeMap,
    ha.isOrth_wedgeMap.map_vadj_apply]

lemma primitive_attFrame (hs : Dx x v s ds) (h : FullOK (s x))
    (hR : Dx x v (fun t => attFrame (s t)) dR) (u : ℝ) :
    ⟪attBodyJ (s x) u, bodyMC (attFrame (s x)) dR⟫ = centerLiouville d (s x) ds := by
  have hi := (isRot_attFrame hd (s x)).isOrth
  rw [dx_unique hR (dx_attFrame hd hs) (fun _ => rfl), clm_add,
    bodyMC_spin_mul hi, bodyMC_mul_spin hi, inner_add_right,
    ← inner_wedgeMap_left, ← attJ, real_inner_smul_right, inner_attJ_north hd h,
    real_inner_smul_right, inner_attBodyJ_east hd, neg_mul_neg,
    centerLiouville_apply, inner_qq_pp hd]

lemma primitive_attitude (hs : Dx x v s ds) (h : FullOK (s x))
    (hz : Dx x v z dz) {u : ℝ} (hJ : totalJ (z x) = attBodyJ (s x) u)
    {dout} (ho : Dx x v (fun t => rotate (attFrame (s t)) (z t)) dout) :
    raysLiouville d (rotate (attFrame (s x)) (z x)) dout =
      centerLiouville d (s x) ds + raysLiouville d (z x) dz := by
  rw [primitive_rotate (dx_attFrame hd hs)
      (Eventually.of_forall fun _ => (isRot_attFrame hd _).isOrth) hz ho,
    hJ, primitive_attFrame hd hs h (dx_attFrame hd hs)]

/-! ### Full chart -/

lemma primitive_body (hc : Dx x v c dc) {dz}
    (hz : Dx x v (fun t => body (s t) (c t)) dz) :
    raysLiouville d (body (s x) (c x)) dz = centerLiouville d (c x) dc := by
  have he : dz.1.1 = 0 := dx_unique hz.fst.fst (Dx.const x v X) (fun _ => rfl)
  rw [raysLiouville_apply, liouville_apply, he, inner_zero_left, zero_add]
  exact primitive_stereo hd hc hz.snd

lemma primitive_full (hs : Dx x v s ds) (hc : Dx x v c dc) (h : FullOK (s x)) {dz}
    (hz : Dx x v (fun t => full (s t) (c t)) dz) :
    raysLiouville d (full (s x) (c x)) dz =
      centerLiouville d (s x) ds + centerLiouville d (c x) dc := by
  obtain ⟨db, hb⟩ := dx_through (hs.prodMk hc) (fun p => body p.1 p.2)
    (AnalyticAt.ngBody (AnalyticAt.ngFst analyticAt_id) (AnalyticAt.ngSnd analyticAt_id) h)
  change Dx x v (fun t => body (s t) (c t)) db at hb
  rw [full_def, primitive_attitude hd hs h hb (totalJ_body hd _ _) hz, primitive_body hd hc hb]

lemma preserves_full {p : Center d × Center d} (h : FullOK p.1) :
    Preserves (prodForm (centerForm d) (centerForm d)) (raysForm d)
      (fderiv ℝ (fun q => full q.1 q.2) p) := by
  refine ((isLiouville_center d).prod (isLiouville_center d)).preserves (isLiouville_rays d)
    (analyticAt_full h).contDiffAt ?_
  filter_upwards [continuous_fst.continuousAt (x := p) |>.eventually h.eventually] with p hp v
  conv_rhs => rw [prodForm_apply]
  exact primitive_full hd (Dx.id p v).fst (Dx.id p v).snd hp
    (Dx.fderiv (analyticAt_full hp).differentiableAt v)

/-! ### Reduction -/

variable {θ j u : E → ℝ} {dθ dj : ℝ}

/-- No latitude variation enters: the conjugate momentum is zero. -/
lemma primitive_reducedAtt (hθ : Dx x v θ dθ)
    (hs : Dx x v (fun t => reducedAtt d (θ t) (j t) (u t)) ds) :
    centerLiouville d (reducedAtt d (θ x) (j x) (u x)) ds = dθ * j x := by
  have hf := dx_unique (hs.clm_comp (pair1 d)).fst hθ (fun _ => by rw [pair1_reducedAtt hd])
  rw [centerLiouville_apply, inner_qq_pp hd, hf, pair1_reducedAtt hd,
    pair2_snd_reducedAtt hd, mul_zero, add_zero]

lemma primitive_reduced (hθ : Dx x v θ dθ) (hj : Dx x v j dj)
    (hc : Dx x v c dc) (h : ReducedOK (j x) (c x)) {dz}
    (hz : Dx x v (fun t => reduced (θ t) (j t) (c t)) dz) :
    raysLiouville d (reduced (θ x) (j x) (c x)) dz =
      dθ * j x + centerLiouville d (c x) dc := by
  obtain ⟨ds, hs⟩ := dx_through ((hθ.prodMk hj).prodMk hc)
    (fun p => reducedAtt d p.1.1 p.1.2 (area d p.2))
    (AnalyticAt.ngReducedAtt hd (AnalyticAt.ngFst (AnalyticAt.ngFst analyticAt_id))
      (AnalyticAt.ngSnd (AnalyticAt.ngFst analyticAt_id))
      (AnalyticAt.ngArea (AnalyticAt.ngSnd analyticAt_id)) h)
  change Dx x v (fun t => reducedAtt d (θ t) (j t) (area d (c t))) ds at hs
  rw [reduced, primitive_full hd hs hc (fullOK_reducedAtt hd h _) hz,
    primitive_reducedAtt hd hθ hs]

lemma preserves_reduced {p : Pair × Center d} (h : ReducedOK p.1.2 p.2) :
    Preserves (prodForm (canon ℝ) (centerForm d)) (raysForm d)
      (fderiv ℝ (fun q => reduced q.1.1 q.1.2 q.2) p) := by
  refine ((isLiouville_canon ℝ).prod (isLiouville_center d)).preserves (isLiouville_rays d)
    (analyticAt_reduced hd h).contDiffAt ?_
  filter_upwards [h.eventually] with p hp v
  conv_rhs => rw [prodForm_apply, liouville_apply, Real.inner_apply]
  exact primitive_reduced hd (Dx.id p v).fst.fst (Dx.id p v).fst.snd (Dx.id p v).snd hp
    (Dx.fderiv (analyticAt_reduced hd hp).differentiableAt v)

/-! ### Lift -/

local notation "Ω" => canon (V (d - 1))

lemma primitive_lift {w : E → Spinor d} {dw} (hw : Dx x v w dw)
    (hc : Dx x v c dc) (h : LiftOK (w x) (c x)) {dout}
    (ho : Dx x v (fun t => lift (w t) (c t)) dout) :
    raysLiouville d (lift (w x) (c x)) dout =
      Ω dw (w x) / 2 + centerLiouville d (c x) dc := by
  have hR := (Dx.fderiv (Spinor.analyticAt_frame hd h.1).differentiableAt dw).comp hw
  have hr : ∀ᶠ t in 𝓝 x, IsOrth (w t).frame :=
    (hw.diff.continuousAt.eventually_ne h.1).mono fun t ht => (Spinor.isRot_frame hd ht).isOrth
  obtain ⟨dj, hj⟩ := dx_through hw Spinor.I (Spinor.analyticAt_I _)
  obtain ⟨dz, hz⟩ := dx_through (hj.prodMk hc) (fun p => reduced 0 p.1 p.2)
    (AnalyticAt.ngReduced hd analyticAt_const (AnalyticAt.ngFst analyticAt_id)
      (AnalyticAt.ngSnd analyticAt_id) h.2)
  change Dx x v (fun t => reduced 0 (w t).I (c t)) dz at hz
  rw [lift, primitive_rotate hR hr hz ho, totalJ_reduced hd h.2, Spinor.primitive_body hd h.1,
    primitive_reduced hd (Dx.const ..) hj hc h.2 hz, zero_mul, zero_add]

lemma preserves_lift {p : Spinor d × Center d} (h : LiftOK p.1 p.2) :
    Preserves (prodForm Ω (centerForm d)) (raysForm d)
      (fderiv ℝ (fun q => lift q.1 q.2) p) := by
  refine ((isSymp_canon _).skew.isLiouville.prod (isLiouville_center d)).preserves
    (isLiouville_rays d) (analyticAt_lift hd h).contDiffAt ?_
  filter_upwards [h.eventually] with p hp v
  conv_rhs => rw [prodForm_apply, radialForm_apply]
  exact primitive_lift hd (Dx.id p v).fst (Dx.id p v).snd hp
    (Dx.fderiv (analyticAt_lift hd hp).differentiableAt v)

end

/-! ## Rotation as Hamiltonian motion in the full chart -/

variable {a : Biv d}

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x v : E}

lemma dx_inner_wedge {y : E → Ray d} {dy} (hy : Dx x v y dy) (a : Biv d) :
    Dx x v (fun t => ⟪a, wedge (y t).1 (y t).2⟫)
      (canon (V d) (mapRay (spin a) (y x)) dy) := by
  refine ((Dx.const _ _ a).inner (hy.fst.bilinear wedge hy.snd)).congr ?_
  simp only [inner_zero_left, zero_add, inner_add_right, mapRay_apply, canon_apply]
  rw [← inner_spin_left, ← inner_spin_left, spin_skew, add_comm, sub_eq_add_neg]

lemma dx_inner_totalJ {z : E → Rays d} {dz} (hz : Dx x v z dz) (a : Biv d) :
    Dx x v (fun t => ⟪a, totalJ (z t)⟫)
      (raysForm d (rotate (spin a) (z x)) dz) := by
  simp only [totalJ, inner_add_right, raysForm, prodForm_apply, rotate_apply]
  exact (dx_inner_wedge hz.fst a).add (dx_inner_wedge hz.snd a)

/-- If infinitesimal rotation is represented, canonicity identifies its preimage. -/
lemma ham_inner_totalJ [FiniteDimensional ℝ E]
    {Ω : Bil E} (hs : IsSymp Ω) {z : E → Rays d}
    (hz : DifferentiableAt ℝ z x)
    (hp : Preserves Ω (raysForm d) (fderiv ℝ z x))
    (hv : fderiv ℝ z x v = rotate (spin a) (z x)) :
    ham (fun _ => Ω) (fun t => ⟪a, totalJ (z t)⟫) x = v := by
  rw [ham, hs.inverse_eq_iff]
  refine ContinuousLinearMap.ext fun u => ?_
  rw [(dx_inner_totalJ (Dx.fderiv hz u) a).eq, ← hp, hv]

end General

include hd

lemma hasDerivAt_rotate_turn (ha : ‖a‖ = 1) (z : Rays d) (t) :
    HasDerivAt (fun t => rotate (turn a t) z)
      (rotate (spin a) (rotate (turn a t) z)) t := by
  have h := dx_turn hd ha t 1
  rw [one_smul] at h
  have hf (x : V d) :
      Dx t 1 (fun t => turn a t x) (spin a (turn a t x)) :=
    (h.clm_apply (Dx.const _ _ x)).congr (by rw [map_zero, add_zero, mul_apply_eq_comp])
  simp only [rotate_apply, mapRay_apply]
  exact (((hf _).prodMk (hf _)).prodMk ((hf _).prodMk (hf _))).hasDerivAt

omit hd

/-- Hamiltonian for generator a. -/
@[expose] def fullHamilton (a : Biv d) (p : Center d × Center d) : ℝ :=
  ⟪a, attJ p.1 (area d p.2)⟫

abbrev fullForm (d) := prodForm (centerForm d) (centerForm d)

variable {p v : Center d × Center d}

lemma analyticAt_fullHamilton (h : FullOK p.1) (a : Biv d) :
    AnalyticAt ℝ (fullHamilton a) p :=
  AnalyticAt.ngInner analyticAt_const (AnalyticAt.ngAttJ (AnalyticAt.ngFst analyticAt_id)
    (AnalyticAt.ngArea (AnalyticAt.ngSnd analyticAt_id)) h)

lemma isSymp_fullForm (d) : IsSymp (fullForm d) :=
  (isSymp_centerForm d).prodForm (isSymp_centerForm d)

include hd

lemma ham_fullHamilton_eq (h : FullOK p.1)
    (hv : fderiv ℝ (fun q => full q.1 q.2) p v = rotate (spin a) (full p.1 p.2)) :
    ham (fun _ => fullForm d) (fullHamilton a) p = v := by
  have he : fullHamilton a = fun q => ⟪a, totalJ (full q.1 q.2)⟫ :=
    funext fun q => by rw [totalJ_full hd, fullHamilton]
  rw [he]
  exact ham_inner_totalJ (isSymp_fullForm d)
    (analyticAt_full h).differentiableAt (preserves_full hd h) hv

lemma full_curve_deriv (ha : ‖a‖ = 1) {t : ℝ}
    {p : ℝ → Center d × Center d}
    (hp : DifferentiableAt ℝ p t) (h : FullOK (p t).1)
    {z : Rays d} (he : ∀ᶠ s in 𝓝 t, full (p s).1 (p s).2 = rotate (turn a s) z) :
    HasDerivAt p (ham (fun _ => fullForm d) (fullHamilton a) (p t)) t := by
  rw [ham_fullHamilton_eq hd h (v := deriv p t)]
  · exact hp.hasDerivAt
  · let F (q : Center d × Center d) := full q.1 q.2
    have hf : DifferentiableAt ℝ F (p t) := (analyticAt_full h).differentiableAt
    rw [he.self_of_nhds]
    exact (hf.hasFDerivAt.comp_hasDerivAt t hp.hasDerivAt).unique
      ((hasDerivAt_rotate_turn hd ha z t).congr_of_eventuallyEq he)

lemma GeoOK.rotate {z : Rays d} (hz : GeoOK z)
    {R : V d →L[ℝ] V d} (hr : IsOrth R)
    {θ} (h : LongitudeOK θ (rotate R z).1.1) :
    GeoOK (rotate R z) :=
  ⟨hz.1.rotate hr, spin_ne_of_longitudeOK hd (hz.1.rotate hr).1.1 h,
    by rw [inner_rotate hr]; exact hz.2.2⟩

/-- Hamiltonian curve of any component of the full angular momentum,
representing the corresponding rotation. -/
lemma exists_full_curve (h : FullOK p.1) (ha : ‖a‖ = 1) :
    ∃ c : ℝ → Center d × Center d, c 0 = p ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        full (c t).1 (c t).2 = rotate (turn a t) (full p.1 p.2) ∧
        HasDerivAt c (ham (fun _ => fullForm d) (fullHamilton a) (c t)) t := by
  let θ := (pair1 d p.1).1
  let z t := rotate (turn a t) (full p.1 p.2)
  have hz (t) : DifferentiableAt ℝ z t :=
    (hasDerivAt_rotate_turn hd ha (full p.1 p.2) t).differentiableAt
  have hz0 : z 0 = full p.1 p.2 := by unfold z; rw [turn_zero, rotate_one]
  let c := fun t => fullInv θ (z t)
  refine ⟨c, ?_, ?_⟩
  · show fullInv θ (z 0) = p
    rw [hz0, fullInv_full hd h]
    dsimp only [θ]
    rw [sub_self, abs_zero]
    exact Real.pi_div_two_pos
  have hl0 : LongitudeOK θ (z 0).1.1 := by
    rw [hz0]
    exact longitudeOK_full hd h _
  have hl : ∀ᶠ t in 𝓝 (0 : ℝ), LongitudeOK θ (z t).1.1 :=
    (hz 0).continuousAt.fst.fst.eventually hl0.eventually
  have hg (t) (ht : LongitudeOK θ (z t).1.1) : GeoOK (z t) :=
    (geoOK_full hd h p.2).rotate hd (isRot_turn hd ha t).isOrth ht
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), full (c t).1 (c t).2 = z t :=
    hl.mono fun t ht => full_fullInv hd (hg t ht) ht
  filter_upwards [hl, he.eventually_nhds] with t ht he
  have hc : DifferentiableAt ℝ c t :=
    (analyticAt_fullInv hd (hg t ht) ht).differentiableAt.comp t (hz t)
  exact ⟨he.self_of_nhds,
    full_curve_deriv hd ha hc (fullOK_fullInv hd (hg t ht) ht) he⟩

end Geographic
end OAI.MathematicalPhysics.NewtonianGravity
