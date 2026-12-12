import OAI.Geometry.Skein.Projection.ConePresentation

/-!
A radial change of coordinates places a framed cone in the positive hemisphere and aligns a
separating hyperplane with a coordinate plane.
-/

/-! For the aligned-chart construction. -/

namespace OAI.Geometry.Skein.TangleMovie.SplitLink

noncomputable section
open scoped ContDiff _root_.Topology Classical
open Projection
open Set Filter
open Lee.Diagram

structure SameSign (a b : ℝ) : Prop where
  zero_iff : a = 0 ↔ b = 0
  neg_iff : a < 0 ↔ b < 0

lemma SameSign.pos_iff {a b : ℝ} (k : SameSign a b) : 0 < a ↔ 0 < b := by
  rw [lt_iff_not_ge, le_iff_lt_or_eq, k.zero_iff, k.neg_iff, lt_iff_not_ge (a := 0),
      le_iff_lt_or_eq]

lemma SameSign.of_pos_mul {a b r : ℝ} (h : 0 < r) (e : r*a = b) : SameSign a b := by
  subst b
  exact ⟨(mul_eq_zero_iff_left h.ne').symm, (show r*a < 0 ↔ a < 0 by nth_rw 1 [←mul_zero r];exact mul_lt_mul_iff_right₀ h).symm⟩

lemma SameSign.pos_mul {a r : ℝ} (h : 0 < r) : SameSign (r*a) a :=
  ⟨mul_eq_zero_iff_left h.ne', show r*a < 0 ↔ a < 0 by nth_rw 1 [←mul_zero r];exact mul_lt_mul_iff_right₀ h⟩

lemma SameSign.refl (a : ℝ) : SameSign a a := ⟨.rfl, .rfl⟩

lemma SameSign.trans {a b c : ℝ} (h : SameSign a b) (g : SameSign b c) : SameSign a c :=
  ⟨h.zero_iff.trans g.zero_iff, h.neg_iff.trans g.neg_iff⟩

open Projection.Boost Projection.Rotate Projection.RadialIsotopy
variable {W : FramedSurface}

lemma preserves_sign {a x}(m:|a|<1)(p):
   SameSign (normalize (fun s => boostMap (phase a s)) p x).2.1 x.2.1 := by
 by_cases h : x = 0
 · subst x; simp [Projection.RadialIsotopy.normalize, boostMap, SameSign.refl]
 have e := euclideanRadius.pos h
 have u := (euclideanRadius.pos ((line m).proper p x h))
 have d := Real.sqrt_pos.2 (one_sub_sq_pos (phase_lt_one m p))
 unfold RadialIsotopy.normalize
 exact (SameSign.pos_mul (div_pos e u)).trans (SameSign.pos_mul d)

lemma exists_positive_placement (w : RegularCone W) (pole : (-1, 0) ∉ W.support) :
   ∃h U : AmbientHomeomorph, RadialIsometry h ∧ PositiveExtension U h ∧
     (∀x ∈ (W.pullback h).support, 0 < x.1) ∧
    (∀x, SameSign (U x).2.1 x.2.1) := by
 obtain ⟨a, m, v⟩ := exists_positive_boost w pole
 have e:|-a|<1:=by rwa[abs_neg]
 obtain ⟨k, V, t, p, d, _, _, r⟩ := (InverseUpToScale.normalized_radialEquivalence (line m) (line e) (dual m)
    (by simpa using dual e)).reach
 refine ⟨k.symm, V.symm, t.inv, p.inverse, ?_, by rw [r];exact fun _ => preserves_sign e _⟩
 intro x y
 have u : k.symm x ∈ W.support := y
 obtain ⟨x, rfl⟩ := k.surjective x
 rw [k.symm_apply_apply] at u
 have z := ne_of_mem_of_not_mem u w.avoidsOrigin
 rw [d, Projection.RadialIsotopy.normalize]
 exact mul_pos (div_pos (euclideanRadius.pos z) (euclideanRadius.pos ((line m).proper 1 x z))) (by
    change 0 < (boostMap (phase a 1) _).1
    rw[show phase a 1 = a by simp [phase]]
    exact v x u)

open scoped RealInnerProductSpace

lemma exists_rotation_avoiding_pole {W : FramedSurface} (w : RegularCone W) (q : SpaceTime→L[ℝ]ℝ)
    (h : q ≠ 0→∀x ∈ W.support, q x ≠ 0) :
    ∃f : AmbientHomeomorph, RadialIsometry f ∧ PositiveExtension f f ∧ f (-1, 0) ∉ W.support ∧
      (q ≠ 0→∀x, SameSign (q (f x)) x.2.1) := by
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
 have y(x : SpaceTime) : SameSign (q (F x)) x.2.1 := by
    rw [link]
    change SameSign ⟪w, euclideanEquiv (euclideanEquiv.symm (g (euclideanEquiv x)))⟫ x.2.1
    rw [euclideanEquiv.apply_symm_apply]
    have h := g.inner_map_map b (euclideanEquiv x)
    rw [z, real_inner_smul_left] at h
    apply SameSign.of_pos_mul (inv_pos.mpr (norm_pos_iff.mpr t))
    rw [h]
    simp [b, EuclideanSpace.inner_single_left, euclideanEquiv]
 exact ⟨F, (radial_extension g p).1, (radial_extension g p).2,
    fun i => h e _ i ((y _).zero_iff.mpr rfl), fun _ => y⟩

lemma exists_aligned_placement {W : FramedSurface} (w : RegularCone W) (q : SpaceTime→L[ℝ]ℝ)
    (h : q ≠ 0→∀x ∈ W.support, q x ≠ 0) :
   ∃F H : AmbientHomeomorph, RadialIsometry H ∧ PositiveExtension F H ∧
     (∀x ∈ (W.pullback H).support, 0 < x.1) ∧
     (q ≠ 0→∀x, SameSign (q (F x)) x.2.1) := by
 obtain ⟨f, a, p, y, k⟩ := exists_rotation_avoiding_pole w q h
 obtain ⟨u, v, e, i, m, g⟩ := exists_positive_placement (w.etch a) y
 exact ⟨f*v, f*u, a.mul e, p.then i, m, fun j _ => (k j _).trans (g _)⟩

lemma sameSign_of_preserves_plane {f : SpaceTime → SpaceTime} (c : Continuous f)
    (h : f =ᶠ[𝓝 0] id) (p : ∀ x, (f x).2.1 = 0 ↔ x.2.1 = 0) (x) :
    SameSign (f x).2.1 x.2.1 := by
  refine ⟨p _, ?_⟩
  have s : Continuous (fun r:ℝ => r • x) := by fun_prop
  obtain ⟨u, ⟨a, b⟩, i⟩ :=
    (Eventually.and (Ioc_mem_nhdsGT zero_lt_one : ∀ᶠu in 𝓝[>] (0 : ℝ), u ∈ Ioc 0 1)
    ((s.continuousAt (x:=0)|>.eventually ((show ∀ᶠ y in _, f y=y from by simp only[zero_smul];exact h))).filter_mono nhdsWithin_le_nhds)).exists
  change f (u • x) = u • x at i
  have g : ContinuousOn _ (Icc u 1) := (c.comp s).snd.fst.continuousOn
  have t {v} (m : v ∈ Icc u 1) (e : (f (v•x)).2.1 = 0) : x.2.1 = 0 :=
    (mul_eq_zero_iff_left (a.trans_le m.1).ne').mp ((p _).mp e)
  change ContinuousOn (fun t => (f (t•x)).2.1) (Icc u 1) at g
  constructor <;> intro y
  · by_contra l
    obtain ⟨_, n, j⟩ := intermediate_value_Icc' b g (show 0 ∈ _ from ⟨by rw [one_smul];exact y.le , by rw [i];exact mul_nonneg a.le (not_lt.mp l)⟩)
    exact y.ne ((p _).mpr <| t n j)
  by_contra l
  obtain ⟨_, n, j⟩ := intermediate_value_Icc b g (show 0 ∈ _ from
    ⟨by rw [i];exact (mul_neg_of_pos_of_neg a y).le,by rw [one_smul];exact not_lt.mp l⟩)
  exact y.ne (t n j)

open Function Projection.RegularCone

lemma exists_aligned_cone (W) (a : RegularCone W) (p : ∀x ∈ W.support, 0 < x.1) (sep : Prop)
    (m : sep→∀x ∈ W.support, x.2.1 ≠ 0) :
  ∃F T : AmbientHomeomorph, ∃M : GenericLink, RadialIsometry T ∧ PositiveExtension F T ∧
    (∀x, PullsBackAt W (M.Cone 0) T x) ∧
     (sep→∀x, SameSign (F x).2.1 x.2.1) := by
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
    rw[c, Projection.RadialIsotopy.normalize, conicalLift, ite_eq_right (not_lt.mpr i)] at j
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
 intro sp
 apply sameSign_of_preserves_plane F.continuous ?_
 swap
 · have z : (F : SpaceTime→SpaceTime)=ᶠ[𝓝 0]id := by
      rw [eq]
      filter_upwards [euclideanRadius.continuous.continuousAt.eventually
        (isOpen_Iio.eventually_mem (show euclideanRadius 0∈Iio (1:ℝ) by simp))]
        with x y
      unfold reparametrized RadialIsotopy.cutoff
      rw[Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt y))]
      rw [RadialIsotopy.normalize,v.first]
      by_cases i : x = 0; simp[i]
      simp [(euclideanRadius.pos i).ne']
   exact z
 intro z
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

lemma sameSign_radial_part{F H} (f : PositiveExtension F H) (u : RadialIsometry H)
   (q : SpaceTime→L[ℝ]ℝ)(m : ∀x, SameSign (q (F x)) x.2.1)(x : SpaceTime) :
     SameSign (q (H x)) x.2.1 := by
 by_cases j : x = 0
 · simp[j, u.apex, SameSign.refl]
 have dd : Tendsto (fun k : ℝ => k • x) atTop (cocompact SpaceTime) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact Tendsto.congr' (f₁ := fun k : ℝ => k*‖x‖)
      ((eventually_ge_atTop 0).mono fun k h => by simp[norm_smul, abs_of_nonneg h])
      (tendsto_id.atTop_mul_const (norm_pos_iff.mpr j))
 obtain ⟨k, t, e⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (dd.eventually f.agreesAtInfinity.eventually)).exists
 · have h := m (k • x); rw [e, u.ray _ t, map_smul] at h
   exact (SameSign.of_pos_mul t rfl).trans (h.trans (SameSign.pos_mul t))

lemma exists_cone_with_normal {W} (w : RegularCone W) (q : SpaceTime→L[ℝ]ℝ)
  (m : q ≠ 0→∀x ∈ W.support, q x ≠ 0) :
  ∃F T : AmbientHomeomorph, ∃M : GenericLink, RadialIsometry T ∧ PositiveExtension F T ∧
    (∀x, PullsBackAt W (M.Cone 0) T x) ∧
    (q ≠ 0→∀x, SameSign (q (F x)) x.2.1) := by
 obtain ⟨G, H, a, b, r, p⟩ := exists_aligned_placement w q m
 obtain ⟨F, T, M, u, g, d, h⟩ := exists_aligned_cone _ (w.etch a) r (q ≠ 0)
    (fun y x i j => m y _ i ((sameSign_radial_part b a q (p y) x).zero_iff.mpr j))
 exact ⟨G*F, H*T, M, a.mul u, b.then g, fun x => (w.pullsBackAt a _).comp (d x),
    fun y x => (p y _).trans (h y _)⟩

end

end OAI.Geometry.Skein.TangleMovie.SplitLink
