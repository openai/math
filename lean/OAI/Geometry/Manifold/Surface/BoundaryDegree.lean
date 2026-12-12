import Mathlib.Analysis.RCLike.Sqrt
import OAI.Geometry.Manifold.Surface.RiemannSphere

/-!
On the Riemann sphere with disjoint holomorphic disk charts, boundary power maps extend smoothly
over the complement when their degrees sum to zero. These maps induce rotations of the circle
fibers.
-/

/-! ## Squaring in surface charts/at the angular tori -/

namespace OAI.Geometry.Manifold.Surface.Squaring

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Gluing Holomorphic
open scoped ContDiff
noncomputable section
variable {x y : ℂ}

def square (z : ℂ) : ℂ := z^2

lemma square_neg (z : ℂ) : square (-z) = square z := by simp [square]

lemma square_eq_iff : square x = square y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have H : (x-y)*(x+y) = 0 := sub_eq_zero.mpr h ▸ (show _ = square x-square y from by unfold square;ring)
    exact Or.imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left (mul_eq_zero.mp H)
  rintro (e|e); rw [e]; rw [e,square_neg]

lemma square_sqrt (z : ℂ) : square z.sqrt = z := by simp [square, Complex.sqrt]

lemma sqrt_square (h : 0 < x.re) : (square x).sqrt = x := Complex.sq_cpow_two_inv h

lemma sqrt_re_pos (h : 0 < x.re) : 0 < x.sqrt.re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re]; positivity

theorem localBiholomorphAt_of_deriv_ne_zero {f : ℂ → ℂ} {x : ℂ} (U : Opens ℂ) (h : x ∈ U)
    (A : ContDiffOn ℂ ∞ f U) (L : ∀ y ∈ U, deriv f y ≠ 0) : IsLocalBiholomorphAt f x := by
  let D (x : ℂ) (e : x ∈ U) : ℂ ≃L[ℂ] ℂ := .unitsEquivAut ℂ (.mk0 _ (L _ e))
  have d (x : ℂ) (e : x ∈ U) : ContDiffAt ℂ ∞ f x := A.contDiffAt (U.2.mem_nhds e)
  have V (x : ℂ) (e : x ∈ U) : HasFDerivAt f (D x e).toContinuousLinearMap x :=
    ((d _ e).differentiableAt (by simp)).hasDerivAt
  let W := (d x h).toOpenPartialHomeomorph _ (V x h) (by simp)
  have I : x ∈ W.source := ContDiffAt.mem_toOpenPartialHomeomorph_source ..
  let M := W.restrOpen U U.2
  have e {y} (k : y ∈ M.source) : y ∈ U := k.2
  have K : ContDiffOn ℂ ∞ M.symm M.target := by
    intro y k
    exact (M.contDiffAt_symm k (V (M.symm y) (e (M.map_target k)))
        (d (M.symm y) (e (M.map_target k)))).contDiffWithinAt
  exact ⟨{ __ := M
           contMDiffOn_toFun := (A.mono (show M.source ⊆ _ from fun _ hx => e hx)).contMDiffOn
           contMDiffOn_invFun := K.contMDiffOn }, ⟨I, h⟩, fun _ _ => rfl⟩

lemma localBiholomorphAt_square (u : ℂ) (h : u ≠ 0) : IsLocalBiholomorphAt square u := by
  refine localBiholomorphAt_of_deriv_ne_zero puncturedPlane h (show ContDiff ℂ ∞
      (fun x : ℂ => x^2) from by fun_prop).contDiffOn ?_
  intro x hx; rw [(show HasDerivAt square (2*x) x from by
    simpa [square] using! hasDerivAt_pow 2 x).deriv]; exact mul_ne_zero (by norm_num) (show x ≠ 0 from hx)

lemma localBiholomorphAt_sqrt (h : 0 < x.re) : IsLocalBiholomorphAt Complex.sqrt x := by
  have k : x.sqrt ≠ 0 :=
    fun e => (sqrt_re_pos h).ne' ((congrArg Complex.re e).trans Complex.zero_re)
  have A : IsLocalBiholomorphAt (Complex.sqrt ∘ square) x.sqrt := by
    refine localBiholomorphAt_congr (f := id)
      ((Diffeomorph.refl complexModel ℂ ∞).isLocalDiffeomorph x.sqrt) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (sqrt_re_pos h)] with x hx using (sqrt_square hx).symm
  exact square_sqrt x ▸ localBiholomorphAt_of_comp (localBiholomorphAt_square x.sqrt k) A

def circleSquare (x : Circle) : Circle := x*x

lemma square_coe (x : Circle) : square (x : ℂ) = (circleSquare x : ℂ) := pow_two _

lemma circleSquare_neg (x : Circle) : circleSquare (-x) = circleSquare x := Circle.coe_injective (by
  rw [← square_coe, ← square_coe]; exact square_neg _)

lemma mem_range_circleSquare (x : Circle) : x ∈ range circleSquare := by
  obtain ⟨a, A⟩ := (show ∃ a : ℝ, Circle.exp a = x from ⟨argument x, Circle.exp_arg _⟩)
  refine ⟨Circle.exp (a/2), ?_⟩
  rw [← A, circleSquare, ← Circle.exp_add]; ring_nf

lemma localDiffeomorph_circleSquare : circleStructure.LocalDiffeo circleStructure circleSquare := by
  intro x
  obtain ⟨a, rfl⟩ := (show ∃ a : ℝ, Circle.exp a = x from ⟨argument x, Circle.exp_arg _⟩)
  apply SmoothStructure.LocalDiffeoAt.cancel_right (isLocalDiffeomorph_circle_exp a)
  rw [show circleSquare ∘ Circle.exp = Circle.exp ∘ (affine 2 0 (by norm_num)) from funext
      (fun x => by
    change circleSquare _ = Circle.exp (2*x+0); rw [circleSquare, ← Circle.exp_add]; ring_nf)]
  exact SmoothStructure.LocalDiffeo.comp (affine _ _ _).isLocalDiffeomorph
    isLocalDiffeomorph_circle_exp _

lemma square_logPolar (x : Circle) (t : ℝ) :
    square (logPolar (x, t)) = logPolar (circleSquare x, t+t) := by
  change square (Real.exp _ • _) = Real.exp (_+_) • _; rw [real_smul_eq_mul, real_smul_eq_mul, ← square_coe, Real.exp_add, Complex.ofReal_mul]; unfold square; ring

end

end OAI.Geometry.Manifold.Surface.Squaring

/-! ## Angular phase on a system of puncture legs -/

namespace OAI.Geometry.Manifold.Surface.BoundaryDegree

open Set Function Filter _root_.Topology TopologicalSpace _root_.Manifold Metric Gluing
  RiemannSphere Holomorphic
open scoped ContDiff
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {n : ℕ} {R : SmoothStructure X n} {C : Circle} {z : X}

lemma contMDiffAt_mul (f g : X → Circle) (h : ContMDiffAt R.I circleStructure.I ∞ f z)
    (k : ContMDiffAt R.I circleStructure.I ∞ g z) :
    ContMDiffAt R.I circleStructure.I ∞ (fun x => f x*g x) z := h.mul k

lemma contMDiffAt_inv (f : X → Circle) (h : ContMDiffAt R.I circleStructure.I ∞ f z) :
    ContMDiffAt R.I circleStructure.I ∞ (fun x => (f x)⁻¹) z :=
      (Surface.reflection.contMDiff (f z)).comp z h

-- Extend a phase map off core, to be trivial outside chart.
open ChartExtension
variable {M : Type} [TopologicalSpace M] [T2Space M] {A : SmoothStructure M 2}

private lemma extend_of_compact_support (P : DiskChart A) {y : (openDisk P.radius) → Circle}
    {K : Set ↥(openDisk P.radius)}
    (T : (planeStructure.restrict (openDisk P.radius)).SmoothMap circleStructure y)
      (E : IsCompact K) (p : ∀ x ∉ K, y x = 1) :
    ∃ φ : M → Circle, A.SmoothMap circleStructure φ ∧ (∀ x, φ (P.map x) = y x) ∧ ∀ x ∉ range P.map,
      φ x = 1 := by
  classical
  let φ := fun x => if h : x ∈ range P.map then y h.choose else 1
  have h (x) : φ (P.map x) = y x := by dsimp [φ]; rw [dite_eq_left (mem_range_self x), P.injective (mem_range_self _).choose_spec]
  have k : ∀ x ∉ range P.map, φ x = 1 := fun x q => by dsimp [φ]; rw [dite_eq_right q]
  refine ⟨φ, ?_, h, k⟩
  intro x; by_cases X : x ∈ range P.map
  · obtain ⟨x, rfl⟩ := X; apply SmoothStructure.LocalDiffeoAt.contMDiffAt_cancel_right (P.localDiffeomorph x); rw [show φ ∘ P.map = y from funext h]; exact T x
  apply ContMDiffAt.congr_of_eventuallyEq (f := fun _ => 1) contMDiffAt_const
  filter_upwards [(E.image P.isOpenEmbedding.continuous).isClosed.isOpen_compl.mem_nhds (x := x)
    (show x ∈ (P.map '' K)ᶜ from fun t => X (image_subset_range _ _ t))] with x hx
  by_cases t : x ∈ range P.map
  · obtain ⟨x, rfl⟩ := t; exact (h x).trans (p x fun p => hx (mem_image_of_mem _ p))
  exact k x t

theorem extend_on_disk (C : DiskChart A) (g : openDisk C.radius → Circle)
    (v : (planeStructure.restrict (openDisk C.radius)).SmoothMap circleStructure g) :
    ∃ φ : M → Circle, A.SmoothMap circleStructure φ ∧ (∀ x, ‖x.val‖ ≤ C.collarWidth.outerRadius →
        φ (C.map x) = g x) ∧
              ∀ x ∉ range C.map, φ x = 1 := by
  obtain ⟨r, w, t⟩ := exists_between C.outerRadius_lt
  let u : ContDiffBump (0 : ℂ) := ⟨C.collarWidth.outerRadius, r, Real.exp_pos _, w⟩
  have nu (x : ℂ) : (0 ≤ u x ∧ u x ≤ 1) := ⟨u.nonneg, u.le_one⟩
  let h (x : openDisk C.radius) : openDisk C.radius := ⟨u x.val • x.val,mem_openDisk.2 <| (le_trans
    ((norm_smul _ _).le) (show ‖u x.val‖*‖x.val‖ ≤ ‖x.val‖ by
      rw [Real.norm_eq_abs, abs_of_nonneg (nu x.val).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (nu x.val).2)).trans_lt (mem_openDisk.1 x.2)⟩
  let x : openDisk C.radius :=
    ⟨0, mem_openDisk.2 (by simpa using zero_lt_one.trans C.one_lt_radius)⟩
  let χ := argument ((g x)⁻¹)
  let ψ (y : openDisk C.radius) : Circle := g (h y) * Circle.exp ((1-u y.val)*χ)
  have hu : ContDiff ℝ ∞ u := u.contDiff
  have D : (planeStructure.restrict (openDisk C.radius)).SmoothMap circleStructure ψ := by
    let E := planeStructure.restrict (openDisk C.radius)
    have I := SmoothStructure.localDiffeoAt_inclusion (A := planeStructure) (openDisk C.radius)
    have j : E.SmoothMap E h := by
      intro p; apply SmoothStructure.contMDiffAt_cancel_left (I (show _ from h p)) Subtype.val_injective
      exact ((((hu.smul contDiff_id).contMDiff (p.val : ℂ)).comp p (IsLocalDiffeomorphAt.contMDiffAt
              (I p))))
    have k : ContMDiff E.I realLine.I ∞ (fun p : openDisk C.radius => (1-u p.val)*χ) :=
      (((contDiff_const.sub hu).mul contDiff_const).contMDiff.comp (IsLocalDiffeomorph.contMDiff I))
    exact (ContMDiff.comp v j).mul (contMDiff_circleExp.comp k)
  let K := (Subtype.val : openDisk C.radius → ℂ) ⁻¹' (Metric.closedBall 0 r)
  have U : IsCompact K := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [show Subtype.val '' K = Metric.closedBall (0 : ℂ) r by
      ext x; constructor; rintro ⟨x, H, rfl⟩; exact H
      intro H; exact ⟨⟨x,mem_openDisk.mpr (lt_of_le_of_lt (by simpa using H) t)⟩,H,rfl⟩]
    exact isCompact_closedBall ..
  have i (y : openDisk C.radius) (H : y ∉ K) : ψ y = 1 := by
    have H : u y.val = 0 := u.zero_of_le_dist (le_of_not_ge (fun k => H k))
    unfold ψ; rw [H, show h y = x from Subtype.ext (show u y.val • y.val = 0 by rw [H, zero_smul])]
    rw [sub_zero, one_mul, (show Circle.exp χ = _ from (Circle.exp_arg (g x)⁻¹))]; exact mul_inv_cancel _
  obtain ⟨φ, F, J, k⟩ := extend_of_compact_support C D U i
  refine ⟨φ, F, fun x t => ?_, k⟩
  rw [J]; unfold ψ
  have hP : u x.val = 1 := u.one_of_mem_closedBall (by simpa using t)
  rw [hP, show h x = x from Subtype.ext (show u x.val • x.val = x.val by rw [hP, one_smul])]
  simp

-- Longitude about 0.

def longitude (x : RiemannSphere) : Circle :=
  OnePoint.rec 1 (fun t => if h : t = 0 then 1 else normalize t h) x

lemma longitude_ofComplex (x : ℂ) (h : x ≠ 0) : longitude (ofComplex x) = normalize x h := by
  change dite _ _ _ = _; rw [dite_eq_right h]

lemma longitude_ray (x : Circle) (u : ℝ) (h : 0 < u) : longitude (ofComplex (u • (x : ℂ))) = x :=
  (longitude_ofComplex _ (ray_ne_zero _ _ h.ne')).trans (normalize_smul x u h)

lemma contMDiffAt_longitude (x : RiemannSphere) (h : x ≠ infty) (k : x ≠ ofComplex 0) :
    ContMDiffAt smoothStructure.I circleStructure.I ∞ longitude x := by
  obtain ⟨a, rfl⟩ := (eq_infty_or_mem_range x).resolve_left h
  obtain ⟨⟨v, t⟩, rfl⟩ := mem_range_logPolar a fun e => k (congrArg ofComplex e)
  apply SmoothStructure.LocalDiffeoAt.contMDiffAt_cancel_right
    ((SmoothStructure.LocalDiffeo.comp isLocalDiffeomorph_logPolar localDiffeomorph_ofComplex)
      (v, t))
  rw [show longitude ∘ ofComplex ∘ logPolar = Prod.fst from funext fun x => longitude_ray x.1 _
      (Real.exp_pos _)]
  exact contMDiffAt_fst

lemma longitude_reciprocal_ray (x : Circle) (u : ℝ) (h : 0 < u) :
    longitude (ofReciprocal (u • (x : ℂ))) = x⁻¹ := by
  rw [ofReciprocal_eq_ofComplex_inv _ (ray_ne_zero x u h.ne'), show (u • (x : ℂ))⁻¹ = u⁻¹ • ((x⁻¹ : Circle) : ℂ) by rw [real_smul_eq_mul, real_smul_eq_mul, mul_inv_rev]; simp [mul_comm]]
  exact longitude_ray _ _ (inv_pos.mpr h)

end

end OAI.Geometry.Manifold.Surface.BoundaryDegree

/-! ## Shearing between a pair of the legs, trivial on the others -/

namespace OAI.Geometry.Manifold.Surface.BoundaryDegree

open Pants RiemannSphere Set TopologicalSpace _root_.Topology Filter _root_.Manifold Function Real
  ChartExtension ChartExtension.CollarMatching Holomorphic Gluing
open scoped ContDiff
noncomputable section
variable {ι : Type} [Finite ι]

private lemma exists_aut_to_infty_zero (a b : RiemannSphere) (h : a ≠ b) :
    ∃ f : HolomorphicAut, f a = infty ∧ f b = ofComplex 0 := by
  obtain ⟨f, k⟩ := exists_aut_to_infty a; obtain ⟨w, e⟩ := (eq_infty_or_mem_range (f b)).resolve_left (fun e => h (f.injective (k.trans e.symm)))
  refine ⟨f.trans (affineAut (-w) 1 one_ne_zero), ?_, ?_⟩
  · exact (congrArg (affineAut (-w) 1 one_ne_zero) k).trans (affine_infty (-w) 1)
  change RiemannSphere.affine _ _ (f b) = _; rw [← e, affine_ofComplex, one_mul, neg_add_cancel]

omit [Finite ι] in
lemma exists_pair_of_matching_collars {P : DiskFamily smoothStructure ι} {i j : ι} (h : i ≠ j)
    (A : HolomorphicCharts P) :
    ∃ e : smoothStructure.Diffeo smoothStructure,
    MatchesCollar (P.chart i) (D := standardDisks.chart 1) planeIdent e ∧ MatchesCollar (P.chart j)
      (D := standardDisks.chart 0) planeIdent e := by
  let k (b : Bool) : ι := b.rec i j; let p (b : Bool) : Fin 3 := b.rec 1 0
  have kh : Injective k := by rintro (_|_) (_|_) e <;> first | rfl | exact (h e).elim | exact (h e.symm).elim
  have ph : Injective p := by rintro (_|_) (_|_) e <;> first | rfl | simp [p] at e
  let U : DiskFamily smoothStructure Bool :=
    ⟨P.chart ∘ k, fun _ _ h => P.pairwise_disjoint (kh.ne h)⟩
  let V : DiskFamily smoothStructure Bool :=
    ⟨standardDisks.chart ∘ p, fun _ _ h => standardDisks.pairwise_disjoint (ph.ne h)⟩
  obtain ⟨f, r, s⟩ :=
    exists_aut_to_infty_zero (P.chart j).center (P.chart i).center (injective_center.ne h.symm)
  have H (b : Bool) : f (U.chart b).center = (V.chart b).center := by
    cases b; exact s.trans (standardDisk.center_affineChart 0).symm; exact r.trans standardDisk.center_infinityChart.symm
  obtain ⟨e, E⟩ :=
    exists_matching_of_germs U V (Equiv.refl _) (fun _ => planeIdent) (f := realDiffeomorph f)
      (fun b : Bool =>
    (exists_transitionGerm _ _ f (A (k b)) (holomorphicCharts_standard (p b)) (H b)).some)
  exact ⟨e, E false, E true⟩

lemma zero_mem_openImage : ofComplex 0 ∈ (standardDisks.chart 1).openImage :=
  (standardDisk.mem_affine_openImage 0 0).2 (by simp)

lemma infty_mem_openImage : infty ∈ (standardDisks.chart 0).openImage :=
  ofReciprocal_zero ▸ ((standardDisk.reciprocal_mem_infinity_openImage 0).2 (by simp))

theorem longitude_zero_collar (t : Circle × Band) :
    longitude ((standardDisks.chart 1).collar t) = t.1 := by
  change longitude (ofComplex ((0 : ℂ) + standardDisk.scale • (exp _ • (t.1 : ℂ)))) = _
  rw [zero_add, smul_smul]; exact longitude_ray _ _ (mul_pos standardDisk.scale_pos (exp_pos _))

theorem longitude_infty_collar (t : Circle × Band) :
    longitude ((standardDisks.chart 0).collar t) = t.1⁻¹ := by
  change longitude (ofReciprocal ((0 : ℂ) + standardDisk.scale • (exp _ • (t.1 : ℂ)))) = _
  rw [zero_add, smul_smul]; exact longitude_reciprocal_ray _ _ (mul_pos standardDisk.scale_pos (exp_pos _))

omit [Finite ι] in
lemma contMDiffAt_prod {M : Type} [TopologicalSpace M] {n : ℕ} (A : SmoothStructure M n)
    (f : ι → M → Circle) (i : Finset ι)
    (x : M) (h : ∀ t ∈ i, ContMDiffAt A.I circleStructure.I ∞ (f t) x) :
    ContMDiffAt A.I circleStructure.I ∞ (fun y => ∏ t ∈ i, f t y) x := by
  classical
  induction i using Finset.induction_on with
  | empty => simpa using (show ContMDiffAt A.I circleStructure.I ∞ (fun x : M => (1:Circle)) x from contMDiffAt_const)
  | @insert v i k ih =>
    simp_rw [Finset.prod_insert k]; exact contMDiffAt_mul _ _ (h v (Finset.mem_insert_self ..))
      (ih fun t p => h t (Finset.mem_insert_of_mem p))

variable {M : Type} [TopologicalSpace M] {A : SmoothStructure M 2}

structure Realizes (P : DiskFamily A ι) (k : ι → ℤ) (f : M → Circle) : Prop where
  smooth : ∀ x : M, x ∈ P.complement → ContMDiffAt A.I circleStructure.I ∞ f x
  on_collar : ∀ i, ∀ z : Circle × Band, f ((P.chart i).collar z) = z.1 ^ k i

variable {P : DiskFamily smoothStructure ι} {i j : ι}

def degreeDifference [DecidableEq ι] (i j k : ι) : ℤ :=
  (if k = i then 1 else 0) - (if k = j then 1 else 0)

lemma exists_realizes_difference [DecidableEq ι] (D : HolomorphicCharts P) (h : i ≠ j) :
    ∃ f : RiemannSphere → Circle, Realizes P (degreeDifference i j) f := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨e, I, J⟩ := exists_pair_of_matching_collars h D
  let f := longitude ∘ e
  have n (x : RiemannSphere) (a : x ∉ (P.chart i).openImage) (b : x ∉ (P.chart j).openImage) :
      ContMDiffAt smoothStructure.I circleStructure.I ∞ f x := (contMDiffAt_longitude (e x) (by
        intro k; exact b ((J.openImage_iff x).2 (k.symm ▸ infty_mem_openImage))) (by
        intro k; exact a ((I.openImage_iff x).2 (k.symm ▸ zero_mem_openImage)))).comp x (e.contMDiff x)
  have occ (k) (ki : k ≠ i) (kj : k ≠ j) (x : openDisk (P.chart k).radius) :
      ContMDiffAt smoothStructure.I circleStructure.I ∞ f ((P.chart k).map x) := by
    apply n
    · rintro ⟨a, -, p⟩; exact ki (P.index_eq_of_map_eq _ _ p.symm)
    · rintro ⟨b, -, p⟩; exact kj (P.index_eq_of_map_eq _ _ p.symm)
  have w (k : ι) :
      ∃ χ : RiemannSphere → Circle, smoothStructure.SmoothMap circleStructure χ ∧
        (∀ x : RiemannSphere, x ∉ range (P.chart k).map → χ x = 1) ∧
      (k = i ∨ k = j → ∀ x : RiemannSphere, χ x = 1) ∧
      (k ≠ i ∧ k ≠ j → ∀ z, χ ((P.chart k).collar z) = (f ((P.chart k).collar z))⁻¹) := by
    by_cases t : k = i ∨ k = j
    · exact ⟨fun _ => 1, contMDiff_const, fun _ _ => rfl, fun _ _ => rfl,
          fun u => (not_or.mpr u t).elim⟩
    obtain ⟨φ, W, U, V⟩ :=
      extend_on_disk (P.chart k) (fun z => (f ((P.chart k).map z))⁻¹) (fun x => contMDiffAt_inv _
      ((occ k (not_or.mp t).1 (not_or.mp t).2 x).comp x (IsLocalDiffeomorphAt.contMDiffAt ((P.chart k).localDiffeomorph x))))
    exact ⟨φ, W, V, fun K => (t K).elim, fun h z => U _ ((P.chart k).collarWidth.norm_outward_lt
          z).le⟩
  choose φ W U u v using w
  let f' := fun x => ∏ k : ι, φ k x
  have k (i : ι) (x) : f' ((P.chart i).map x) = φ i ((P.chart i).map x) := by
    apply Finset.prod_eq_single i
    · rintro j - h; apply U; rintro ⟨a, p⟩; exact h (P.index_eq_of_map_eq _ _ p)
    simp
  refine ⟨fun x => f x * f' x, ⟨fun x p => contMDiffAt_mul f _
        (n x (fun k => p (mem_iUnion.2 ⟨i, k⟩))
    (fun k => p (mem_iUnion.2 ⟨j, k⟩))) (contMDiffAt_prod smoothStructure φ _ x (fun i _ => W i x)), ?_⟩⟩
  rintro i' z
  have E : f' ((P.chart i').collar z) = _ := (show _ = φ i' ((P.chart i').collar z) from k _ _)
  rw [E]; by_cases a : i' = i
  · subst a; rw [u i' (Or.inl rfl), mul_one]
    have H : f ((P.chart i').collar z) = z.1 :=
      (congrArg longitude (I.on_collar z)).trans (longitude_zero_collar z)
    rw [H]; simp [degreeDifference, h]
  by_cases b : i' = j
  · subst b; rw [u i' (Or.inr rfl), mul_one]
    have H : f ((P.chart i').collar z) = z.1⁻¹ :=
      (congrArg longitude (J.on_collar z)).trans (longitude_infty_collar z)
    rw [H]; simp [degreeDifference, a]
  rw [v i' ⟨a, b⟩, mul_inv_cancel]; simp [degreeDifference, a, b]

end

end OAI.Geometry.Manifold.Surface.BoundaryDegree

/-! ## All zero-sum shears on a sphere minus the disks -/

namespace OAI.Geometry.Manifold.Surface.BoundaryDegree

open Function Set _root_.Topology Filter TopologicalSpace _root_.Manifold
open scoped ContDiff
open Gluing Holomorphic RiemannSphere Pants
noncomputable section

variable {θ : Type}

lemma contMDiffAt_pow {M : Type} [TopologicalSpace M] {n : ℕ} {A : SmoothStructure M n} {x}
    {f : M → Circle} (L : ContMDiffAt A.I circleStructure.I ∞ f x)
    (p : ℕ) : ContMDiffAt A.I circleStructure.I ∞ (fun x => f x ^ p) x := by
  induction p with
  | zero => simpa using (show ContMDiffAt A.I circleStructure.I ∞ (fun _ : M => (1:Circle)) x from contMDiffAt_const)
  | succ p ih => simp_rw [pow_succ]; exact contMDiffAt_mul (fun y => f y ^ p) f ih L

lemma contMDiffAt_zpow {M : Type} [TopologicalSpace M] {n : ℕ} {A : SmoothStructure M n} {x}
    {f : M → Circle} (L : ContMDiffAt A.I circleStructure.I ∞ f x)
    (p : ℤ) : ContMDiffAt A.I circleStructure.I ∞ (fun x => f x ^ p) x := by
  cases p with
  | ofNat p => simp_rw [Int.ofNat_eq_natCast,zpow_natCast]; exact contMDiffAt_pow L p
  | negSucc p => simp_rw [zpow_negSucc]; exact contMDiffAt_inv _ (contMDiffAt_pow L _)

private lemma zpow_sum (t : Circle) (f : θ → ℤ) (U : Finset θ) :
    t^(∑ i ∈ U, f i) = ∏ i ∈ U, t^ (f i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, zpow_add,ih]

variable [Fintype θ] {P : DiskFamily smoothStructure θ}

theorem exists_realizes_of_sum_eq_zero (A : HolomorphicCharts P) (k : θ → ℤ) (h : ∑ i, k i = 0) :
    ∃ f, Realizes P k f := by
  classical
  cases isEmpty_or_nonempty θ with
  | inl x => exact ⟨fun _ => 1, ⟨fun _ _ => contMDiffAt_const, fun i => isEmptyElim i⟩⟩
  | inr x =>
    let p : θ := Classical.choice x
    have F (i : θ) : ∃ f, Realizes P (degreeDifference i p) f := by
      by_cases E : i = p
      · exact E ▸ ⟨fun _ => 1, ⟨fun _ _ => contMDiffAt_const, by
          intro x k; simp [degreeDifference, E]⟩⟩
      exact exists_realizes_difference A E
    choose f K using F; let g := fun x => ∏ i : θ, (f i x) ^ (k i)
    refine ⟨g, ⟨fun x p => contMDiffAt_prod smoothStructure _ _ _ (fun i _ => contMDiffAt_zpow
            ((K i).smooth x p) _), fun x v => ?_⟩⟩
    change (∏ i : θ, f i ((P.chart x).collar v) ^ k i) = _
    have A (_ : Unit) (i) := (K i).on_collar x v
    simp_rw [A (), ← zpow_mul, ← zpow_sum]
    have I : ∑ i : θ, degreeDifference i p x * k i = k x := by
      simp_rw [degreeDifference, sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero, sub_zero]; simp [ite_mul]
    rw [I]

end

end OAI.Geometry.Manifold.Surface.BoundaryDegree

namespace OAI.Geometry.Manifold.Surface.BoundaryDegree

open Set TopologicalSpace _root_.Topology Function Filter _root_.Manifold Gluing Holomorphic
open scoped ContDiff
noncomputable section
variable {M : Type} [TopologicalSpace M] {n : ℕ} {A : SmoothStructure M n}

def fiberRotation (f : M → Circle) (h : Continuous f) : (Circle × M) ≃ₜ (Circle × M) where
  toFun x := (x.1*f x.2, x.2)
  invFun x := (x.1/(f x.2), x.2)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
  left_inv x := Prod.ext (mul_div_cancel_right x.1 _) rfl
  right_inv x := Prod.ext (div_mul_cancel x.1 _) rfl

def smoothFiberRotation (f : M → Circle) (h : A.SmoothMap circleStructure f) :
    (circleStructure.prod A).Diffeo (circleStructure.prod A) := by
  let g := fiberRotation f (ContMDiff.continuous h)
  have A :
      ContMDiff (circleStructure.I.prod A.I) circleStructure.I ∞ (fun x : Circle × M => f x.2) :=
    ContMDiff.comp h contMDiff_snd
  exact { toEquiv := g
          contMDiff_toFun := (contMDiff_fst.mul A).prodMk contMDiff_snd
          contMDiff_invFun := (contMDiff_fst.div A).prodMk contMDiff_snd }

variable {R : OpenManifold n} (P : CollaredManifold M R) (f : M → Circle) (p : R.X → Circle)

structure IsCollaredMap : Prop where
  continuous : Continuous f
  smooth_boundary : R.atlas.SmoothMap circleStructure p
  on_collar (t : R.X) (z : Half) : f (P.collar.map (t, z)) = p t
  smooth_interior : P.inner.domain.atlas.SmoothMap circleStructure (f ∘ P.inner.f)

theorem fiberRotation_preservesCollar (E : IsCollaredMap P f p) :
    (P.prodLeft smoothCircle).PreservesCollar (P.prodLeft smoothCircle)
      (smoothFiberRotation p E.smooth_boundary) (fiberRotation f E.continuous) := by
  constructor
  · intro x t; exact Prod.ext (congrArg (fun z => (x.1 : Circle)*z) (E.on_collar x.2 t)) rfl
  · exact ⟨smoothFiberRotation _ E.smooth_interior, fun _ => rfl⟩

variable [T2Space M] {B : SmoothStructure M 2} {θ : Type} [Finite θ] [TopologicalSpace θ]
  [DiscreteTopology θ]
  {P : DiskFamily B θ} {f : M → Circle} {k : θ → ℤ} (Q : Realizes P k f)
open ChartExtension ChartExtension.CollarMatching

def boundaryPower (k : θ → ℤ) (x : θ × Circle) := x.2 ^ k x.1

omit [Finite θ] in
lemma smooth_boundaryPower (k : θ → ℤ) :
    (DiskFamily.boundaryCircles θ).atlas.SmoothMap circleStructure (boundaryPower k) := by
  rintro ⟨x, y⟩; exact SmoothStructure.LocalDiffeoAt.contMDiffAt_cancel_right (DiscreteProduct.includeFiber_local circleStructure x y) (contMDiffAt_zpow (A := circleStructure) (x := y) (f := id) (contMDiffAt_id) (k x))

namespace Realizes
include Q
lemma isCollaredMap : IsCollaredMap P.collaredSurface (f ∘ Subtype.val) (boundaryPower k) := by
  constructor
  · exact continuousOn_iff_continuous_domRestrict.mp fun x h => (Q.smooth x
        h).continuousAt.continuousWithinAt
  · exact smooth_boundaryPower k
  · rintro ⟨i, x⟩ v; exact Q.on_collar i (x, Band.pos v)
  · intro x; exact (Q.smooth _ (P.collaredSurface.inner.f x).2).comp (f := Subtype.val ∘ P.collaredSurface.inner.f) x
      (IsLocalDiffeomorph.contMDiff (SmoothStructure.localDiffeoAt_inclusion (A := B) P.oneSidedRegion.inside) (show P.oneSidedRegion.inside from x))

/-- Prescriptions on slopes throughout collars. -/
def rotation : (Circle × ↥P.complement) ≃ₜ (Circle × ↥P.complement) :=
  fiberRotation _ Q.isCollaredMap.continuous

theorem rotation_preservesCollar :
    (P.collaredSurface.prodLeft smoothCircle).PreservesCollar
      (P.collaredSurface.prodLeft smoothCircle)
    (smoothFiberRotation (boundaryPower k) (smooth_boundaryPower k)) Q.rotation :=
      fiberRotation_preservesCollar _ _ _ Q.isCollaredMap

end Realizes
end

end OAI.Geometry.Manifold.Surface.BoundaryDegree

namespace OAI.Geometry.Manifold.Surface

open Set Filter Metric Function _root_.Topology TopologicalSpace _root_.Manifold Gluing Squaring
open scoped ContDiff
noncomputable section
namespace PolarCoordinates
variable (u v w : Circle) (x y : ℂ)

def rotate := (u : ℂ)*x

@[simp] lemma rotate_one (x : ℂ) : rotate 1 x = x := by simp [rotate]

lemma rotate_add : rotate u (x+y) = rotate u x+rotate u y := mul_add ..

lemma rotate_sub : rotate u (x-y) = rotate u x-rotate u y := mul_sub ..

lemma rotate_smul (r : ℝ) : rotate u (r • x) = r • rotate u x := by
  simp_rw [rotate, real_smul_eq_mul]; ring

lemma neg_rotate : rotate (-u) x = -(rotate u x) := neg_mul (u : ℂ) _

lemma rotate_real (r : ℝ) : rotate u (r : ℂ) = r • (u : ℂ) := by
  rw [rotate, real_smul_eq_mul, mul_comm]

lemma rotate_rotate : rotate u (rotate v x) = rotate (u*v) x := (mul_assoc (u : ℂ) (v : ℂ) x).symm

lemma norm_rotate : ‖rotate u x‖ = ‖x‖ := by rw [rotate, norm_mul, u.norm_coe, one_mul]

lemma rotate_ne_zero (e : x ≠ 0) : rotate u x ≠ 0 := mul_ne_zero u.coe_ne_zero e

lemma normalize_rotate (x : puncturedPlane) :
    normalize (rotate u x.val) (rotate_ne_zero u x.val (puncturedPlane.ne_zero x)) = u *
      normalize x.val (puncturedPlane.ne_zero x) :=
  Subtype.ext (by change ‖rotate u x.val‖⁻¹ • rotate u x.val = rotate u _; rw [norm_rotate]; exact (rotate_smul ..).symm)

lemma rotate_logPolar (r : ℝ) : rotate u (logPolar (v, r)) = logPolar (u*v, r) := rotate_smul ..

lemma square_rotate : square (rotate u x) = rotate (circleSquare u) (square x) := by
  rw [square, rotate, mul_pow]; exact congrArg (· * (x^2)) (square_coe u)

def orientedEquiv (b : Bool) : circleStructure.Diffeo circleStructure :=
  if b then (Diffeomorph.refl circleStructure.I Circle ∞) else Surface.reflection

@[simp] lemma orientedEquiv_false : orientedEquiv false u = u⁻¹ := rfl

@[simp] lemma orientedEquiv_true : orientedEquiv true u = u := rfl

lemma orientedEquiv_mul (b : Bool) :
    orientedEquiv b (u*v) = orientedEquiv b u * orientedEquiv b v := by
  cases b <;> simp [mul_comm]

lemma orientedEquiv_involutive (b : Bool) : orientedEquiv b (orientedEquiv b u) = u := by
  cases b <;> simp

lemma orientedEquiv_neg (b : Bool) : orientedEquiv b (-u) = -(orientedEquiv b u) := by
  cases b <;> apply Circle.coe_injective <;> simp

-- All radial heights (positive for border height, since these measure legs at hole-edge).
def scaledCollar (D : CollarWidth) (r : ℝ) (u : Circle) (x : Band) := r • D.outward (u, x)

lemma scaledCollar_ne_zero (D r u x) (p : 0 < r) : scaledCollar D r u x ≠ 0 :=
  smul_ne_zero p.ne' (logPolar_ne_zero _)

lemma rotate_scaledCollar (D r t) : rotate u (scaledCollar D r v t) = scaledCollar D r (u*v) t :=
  (rotate_smul ..).trans (congrArg (r • ·) (rotate_logPolar u v _))

lemma scaledCollar_eq (D r u x) : scaledCollar D r u x = (r * Real.exp (D.width*x.val)) • (u : ℂ) :=
  (mul_smul ..).symm

lemma normalize_scaledCollar (D r u t) (h : 0 < r) :
    normalize (scaledCollar D r u t) (scaledCollar_ne_zero _ _ _ _ h) = u := by
  apply Circle.coe_injective
  change ‖scaledCollar D r u t‖⁻¹ • scaledCollar D r u t = _; rw [scaledCollar_eq]; exact congrArg Subtype.val (normalize_smul u _ (show 0 < r * Real.exp _ from mul_pos h (Real.exp_pos (D.width*t.val))))

lemma inv_scaledCollar (D r u t) :
    (scaledCollar D r u t)⁻¹ = scaledCollar D r⁻¹ u⁻¹ (Band.reflect t) := by
  rw [scaledCollar_eq, scaledCollar_eq]; change (_ • _)⁻¹ = (r⁻¹ * Real.exp (D.width * -t.val)) • _
  rw [mul_neg, Real.exp_neg, real_smul_eq_mul, real_smul_eq_mul]; simp; ring

lemma affine_collar (p : Pants.RoundDisk) (c : ℂ) (x y) :
    (p.affineChart c).collar (x, y) = RiemannSphere.ofComplex
      (c+ scaledCollar p.collarWidth p.scale x y) := rfl

lemma reciprocal_collar (p : Pants.RoundDisk) (x y) :
    p.infinityChart.collar (x, y) = RiemannSphere.ofComplex
      (scaledCollar p.collarWidth p.scale⁻¹ x⁻¹ (Band.reflect y)) := by
  change RiemannSphere.ofReciprocal (0 + scaledCollar p.collarWidth p.scale x y) = _; rw [zero_add, RiemannSphere.ofReciprocal_eq_ofComplex_inv _ (scaledCollar_ne_zero _ _ _ _ p.scale_pos), inv_scaledCollar]

end PolarCoordinates
end

end OAI.Geometry.Manifold.Surface
