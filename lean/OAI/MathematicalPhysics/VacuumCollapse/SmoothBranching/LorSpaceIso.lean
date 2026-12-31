module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse

/-!
# Calculus of local isometries

The differential transports cones by definition; these equalities compose
without assuming regularity or goodness. Charts as a special case.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

namespace Lor

variable {M N P : Mfd 4} {g g' : Lor M} {h h' : Lor N} {k : ℕ∞ω}
  {U : Set M} {W : Set N} {x : M} {f f' : M → N}

theorem LocalIso.cdAt_one (hf : g.LocalIso h k U W f) (hx : x ∈ U) : CdAt M N 1 f x :=
  (hf.cdAt hx).of_le le_add_self

theorem LocalIso.congr (hf : g.LocalIso h k U W f) (he : EqOn f' f U) :
    g.LocalIso h k U W f' where
  isOpen := hf.isOpen
  mapsTo := hf.mapsTo.congr he.symm
  cd := hf.cd.congr he
  cone x hx := by
    rw [he hx, jac_congr (he.eventuallyEq_of_mem (hf.isOpen.mem_nhds hx))]
    exact hf.cone x hx
  det x hx := by
    rw [jac_congr (he.eventuallyEq_of_mem (hf.isOpen.mem_nhds hx))]
    exact hf.det x hx

theorem IsoEmb.congr (hf : g.IsoEmb h k U W f) (he : EqOn f' f U) :
    g.IsoEmb h k U W f' :=
  ⟨hf.toLocalIso.congr he, hf.injOn.congr he.symm⟩

theorem LocalIso.congr_cone (hf : g.LocalIso h k U W f)
    (hg : EqOn g'.cone g.cone U) (hh : EqOn h'.cone h.cone W) :
    g'.LocalIso h' k U W f :=
  { hf with cone := fun x hx => by rw [hh (hf.mapsTo hx), hf.cone x hx, hg hx] }

theorem IsoEmb.congr_cone (hf : g.IsoEmb h k U W f)
    (hg : EqOn g'.cone g.cone U) (hh : EqOn h'.cone h.cone W) :
    g'.IsoEmb h' k U W f :=
  ⟨hf.toLocalIso.congr_cone hg hh, hf.injOn⟩

theorem isoEmb_id (g : Lor M) (hU : IsOpen U) (hc : CdOn M M (k + 1) id U) :
    g.IsoEmb g k U U id where
  isOpen := hU
  mapsTo := mapsTo_id _
  cd := hc
  cone x _ := by rw [jac_id, Cone.pull_one]; rfl
  det x _ := by rw [jac_id, Matrix.det_one]; exact one_ne_zero
  injOn := injOn_id _

theorem Regular.isoEmb_id (hg : g.Regular k U) : g.IsoEmb g k U U id :=
  Lor.isoEmb_id g hg.isOpen hg.reg

theorem LocalIso.comp {i : Lor P} {S : Set P} {a : N → P}
    (ha : h.LocalIso i k W S a) (hf : g.LocalIso h k U W f) :
    g.LocalIso i k U S (a ∘ f) where
  isOpen := hf.isOpen
  mapsTo := ha.mapsTo.comp hf.mapsTo
  cd := ha.cd.comp hf.cd hf.mapsTo
  cone x hx := by
    rw [jac_comp _ (ha.cdAt_one (hf.mapsTo hx)) (hf.cdAt_one hx),
      Cone.pull_mul, Function.comp_apply, ha.cone _ (hf.mapsTo hx), hf.cone _ hx]
  det x hx := by
    rw [jac_comp _ (ha.cdAt_one (hf.mapsTo hx)) (hf.cdAt_one hx), Matrix.det_mul]
    exact mul_ne_zero (ha.det _ (hf.mapsTo hx)) (hf.det _ hx)

theorem IsoEmb.comp {i : Lor P} {S : Set P} {a : N → P}
    (ha : h.IsoEmb i k W S a) (hf : g.IsoEmb h k U W f) :
    g.IsoEmb i k U S (a ∘ f) :=
  ⟨ha.toLocalIso.comp hf.toLocalIso, ha.injOn.comp hf.injOn hf.mapsTo⟩

theorem LocalIso.reverse (hf : g.LocalIso h k U W f) :
    g.reverse.LocalIso h.reverse k U W f :=
  { hf with
    cone := fun x hx => by
      change (h.cone _).reverse.pull _ = (g.cone _).reverse
      rw [← hf.cone _ hx, Cone.pull_reverse] }

theorem IsoEmb.reverse (hf : g.IsoEmb h k U W f) :
    g.reverse.IsoEmb h.reverse k U W f :=
  ⟨hf.toLocalIso.reverse, hf.injOn⟩

theorem LocalIso.scale (hf : g.LocalIso h k U W f) (r : ℝ) :
    (g.scale r).LocalIso (h.scale r) k U W f :=
  { hf with
    cone := fun x hx => by
      change ((h.cone _).scale r).pull _ = (g.cone _).scale r
      rw [← hf.cone _ hx, Cone.pull_scale] }

theorem IsoEmb.scale (hf : g.IsoEmb h k U W f) (r : ℝ) :
    (g.scale r).IsoEmb (h.scale r) k U W f :=
  ⟨hf.toLocalIso.scale r, hf.injOn⟩

/-! ## Geometry -/

theorem LocalIso.causal_iff (hf : g.LocalIso h k U W f) (hx : x ∈ U) {v : V 4} :
    h.causal (f x) (jac M N f x *ᵥ v) ↔ g.causal x v := by
  unfold causal
  rw [← hf.cone x hx, Cone.pull_causal _ (hf.det _ hx)]

theorem LocalIso.eventuallyEq_mat (hf : g.LocalIso h k U W f) (hx : x ∈ U) :
    M.pullback N f h.mat =ᶠ[𝓝 x] g.mat :=
  (hf.isOpen.eventually_mem hx).mono fun _ hy => hf.mat hy

theorem LocalIso.bil (hf : g.LocalIso h k U W f) (hx : x ∈ U) (v w : V 4) :
    SmoothBranching.bil (h.mat (f x)) (jac M N f x *ᵥ v) (jac M N f x *ᵥ w) =
      SmoothBranching.bil (g.mat x) v w := by
  rw [← hf.mat hx, bil_pull]

theorem LocalIso.temporal_iff (hf : g.LocalIso h k U W f) (hx : x ∈ U) {p : V 4} :
    (g.cone x).temporal ((jac M N f x)ᵀ *ᵥ p) ↔ (h.cone (f x)).temporal p := by
  rw [← hf.cone x hx, Cone.pull_temporal _ (hf.det _ hx)]

theorem LocalIso.good (hf : g.LocalIso h k U W f) (hx : x ∈ U)
    (hh : (h.cone (f x)).Good) : (g.cone x).Good := by
  rw [← hf.cone x hx]
  exact hh.pull (hf.det _ hx)

/-! ## Reversal and scaling algebra -/

section

variable (g)

protected theorem scale_one : g.scale 1 = g :=
  ext (funext fun _ => Cone.scale_one _)

protected theorem scale_scale (r s : ℝ) : (g.scale r).scale s = g.scale (s * r) :=
  ext (funext fun _ => Cone.scale_scale ..)

protected theorem scale_reverse (r : ℝ) : g.reverse.scale r = (g.scale r).reverse := rfl

protected theorem reverse_mat : g.reverse.mat = g.mat := rfl

protected theorem reverse_time (x : M) (v : V 4) :
    g.reverse.time x v ↔ g.time x (-v) := Iff.rfl

protected theorem reverse_causal (x : M) (v : V 4) :
    g.reverse.causal x v ↔ g.causal x (-v) :=
  Cone.reverse_causal ..

protected theorem scale_mat (r : ℝ) : (g.scale r).mat = r • g.mat := rfl

protected theorem scale_time (r : ℝ) : (g.scale r).time = g.time := rfl

protected theorem scale_causal {v : V 4} {r : ℝ} (hr : 0 < r) :
    (g.scale r).causal x v ↔ g.causal x v :=
  Cone.scale_causal _ hr

end

/-! ## Openness and inversion -/

theorem LocalIso.map_nhds (hf : g.LocalIso h k U W f) (hx : x ∈ U) :
    map f (𝓝 x) = 𝓝 (f x) :=
  (hf.cdAt hx).map_nhds_eq le_add_self (hf.det _ hx)

theorem LocalIso.isOpen_image (hf : g.LocalIso h k U W f) : IsOpen (f '' U) :=
  hf.cd.isOpen_image le_add_self hf.isOpen hf.det

theorem LocalIso.exists_isoEmb (hf : g.LocalIso h k U W f) (hx : x ∈ U) :
    ∃ S, x ∈ S ∧ S ⊆ U ∧ g.IsoEmb h k S W f := by
  obtain ⟨e, he, heq, _⟩ := (hf.cdAt hx).local_inverse le_add_self (hf.det _ hx)
  exact ⟨U ∩ e.source, ⟨hx, he⟩, inter_subset_left,
    hf.restrict (hf.isOpen.inter e.open_source) inter_subset_left,
    (e.injOn.congr heq.symm).mono inter_subset_right⟩

/-- A continuous section of a local isometry (on an open set) is an isometric embedding. -/
theorem LocalIso.isoEmb_of_section (hf : g.LocalIso h k U W f)
    {S : Set N} {s : N → M} (hS : IsOpen S) (hc : ContinuousOn s S)
    (hm : MapsTo s S U) (hi : LeftInvOn f s S) :
    h.IsoEmb g k S U s := by
  have he (y) (hy : y ∈ S) : f ∘ s =ᶠ[𝓝 y] id :=
    (hS.eventually_mem hy).mono fun _ hz => hi hz
  have hd (y) (hy : y ∈ S) : CdAt N M (k + 1) s y := by
    have hy' := hf.cdAt (hm hy)
    have hn := hf.det _ (hm hy)
    have hr := hy'.cdAt_of_comp_right (g := id) le_add_self hn hy'
    rw [hi hy] at hr
    exact hy'.cdAt_of_comp_left le_add_self hn (hc.continuousAt (hS.mem_nhds hy))
      (hr.congr_of_eventuallyEq (he _ hy))
  have hj (y) (hy : y ∈ S) : jac M N f (s y) * jac N M s y = 1 := by
    rw [← jac_comp _ (hf.cdAt_one (hm hy)) ((hd y hy).of_le le_add_self),
      jac_congr (he y hy), jac_id]
  refine ⟨⟨hS, hm, fun y hy => (hd y hy).cdWithinAt, ?_, ?_⟩, hi.injOn⟩
  · intro y hy
    rw [← hf.cone _ (hm hy), ← Cone.pull_mul, hj y hy, Cone.pull_one, hi hy]
  · intro y hy
    exact Matrix.det_ne_zero_of_left_inverse (hj y hy)

theorem LocalIso.symm {e : OpenPartialHomeomorph M N}
    (hf : g.LocalIso h k e.source W e) :
    h.IsoEmb g k e.target e.source e.symm :=
  hf.isoEmb_of_section e.open_target e.symm.continuousOn e.symm.mapsTo e.rightInvOn

/-- An isometric embedding gives an open partial homeomorphism
(with `Function.invFunOn` as inverse). -/
def IsoEmb.toOpenPartialHomeomorph [Nonempty M] (hf : g.IsoEmb h k U W f) :
    OpenPartialHomeomorph M N :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hf.injOn.toPartialEquiv f U) hf.continuousOn (by
      intro s hs
      rw [domRestrict_eq, image_comp]
      exact (hf.restrict (hf.isOpen.isOpenMap_subtype_val _ hs)
        image_val_subset).isOpen_image) hf.isOpen

section

variable [Nonempty M]

@[simp]
theorem IsoEmb.toOpenPartialHomeomorph_source (hf : g.IsoEmb h k U W f) :
    hf.toOpenPartialHomeomorph.source = U := rfl

@[simp]
theorem IsoEmb.toOpenPartialHomeomorph_target (hf : g.IsoEmb h k U W f) :
    hf.toOpenPartialHomeomorph.target = f '' U := rfl

@[simp]
theorem IsoEmb.coe_toOpenPartialHomeomorph (hf : g.IsoEmb h k U W f) :
    ⇑hf.toOpenPartialHomeomorph = f := rfl

@[simp]
theorem IsoEmb.coe_toOpenPartialHomeomorph_symm (hf : g.IsoEmb h k U W f) :
    ⇑hf.toOpenPartialHomeomorph.symm = Function.invFunOn f U := rfl

theorem IsoEmb.invFunOn (hf : g.IsoEmb h k U W f) :
    h.IsoEmb g k (f '' U) U (Function.invFunOn f U) :=
  LocalIso.symm (e := hf.toOpenPartialHomeomorph) hf.toLocalIso

end

theorem IsoEmb.inverse (hf : g.IsoEmb h k U W f) {s : N → M} (hi : LeftInvOn s f U) :
    h.IsoEmb g k (f '' U) U s := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨localIso_of_locally hf.isOpen_image (fun y _ => isEmptyElim (s y)),
      fun {y} _ => isEmptyElim (s y)⟩
  · apply hf.invFunOn.congr
    rintro _ ⟨x, hx, rfl⟩
    rw [hf.injOn.leftInvOn_invFunOn hx, hi hx]

theorem LocalIso.exists_section (hf : g.LocalIso h k U W f) {y : N} (hy : y ∈ f '' U) :
    ∃ S, y ∈ S ∧ S ⊆ f '' U ∧ ∃ s, h.IsoEmb g k S U s ∧ LeftInvOn f s S := by
  obtain ⟨x, hx, rfl⟩ := hy
  have : Nonempty M := ⟨x⟩
  obtain ⟨T, hxT, hs, hi⟩ := hf.exists_isoEmb hx
  exact ⟨f '' T, mem_image_of_mem _ hxT, image_mono hs, _,
    hi.invFunOn.maps (hi.invFunOn.mapsTo.mono_right hs),
    hi.toOpenPartialHomeomorph.rightInvOn⟩

/-- The local isometry induces the atlas regularity required on its domain. -/
theorem LocalIso.reg (hf : g.LocalIso h k U W f) : CdOn M M (k + 1) id U := by
  intro x hx
  have h := hf.cdAt hx
  exact (h.cdAt_of_comp_left (g := id) (a := x) le_add_self (hf.det _ hx)
    continuousAt_id h).cdWithinAt

/-! ## Charts -/

section

variable (g) {e : OpenPartialHomeomorph M (V 4)}

theorem isoEmb_chart_symm (he : IsChart M (k + 1) e) :
    (g.inChart e).IsoEmb g k e.target e.source e.symm :=
  ⟨localIso_pullback e.open_target e.symm.mapsTo he.symm_cdOn
      (fun _ hz => by
        have hj := (he.of_le le_add_self).jac_right_inv (e.map_target hz)
        rw [e.right_inv hz] at hj
        exact Matrix.det_ne_zero_of_left_inverse hj),
    e.symm.injOn⟩

theorem isoEmb_chart (he : IsChart M (k + 1) e) :
    g.IsoEmb (g.inChart e) k e.source e.target e :=
  LocalIso.symm (M := flat 4) (N := M) (e := e.symm) (g.isoEmb_chart_symm he).toLocalIso

theorem isoEmb_chart_symm₁ (he : IsChart M 1 e) :
    (g.inChart e).IsoEmb g 0 e.target e.source e.symm :=
  g.isoEmb_chart_symm (by rwa [zero_add])

theorem isoEmb_chart₁ (he : IsChart M 1 e) :
    g.IsoEmb (g.inChart e) 0 e.source e.target e :=
  g.isoEmb_chart (by rwa [zero_add])

@[simp]
theorem inChart_chart_cone (x : M) : (g.inChart (M.chart x)).cone (M.chart x x) = g.cone x := by
  change (g.cone ((M.chart x).symm (M.chart x x))).pull _ = _
  rw [jac_chart_symm, Cone.pull_one, (M.chart x).left_inv (M.mem x)]

@[simp]
theorem inChart_chart_mat (x : M) : (g.inChart (M.chart x)).mat (M.chart x x) = g.mat x :=
  congrArg Cone.g (g.inChart_chart_cone x)

end

/-! ## Flat manifold -/

section

variable {a : Lor (flat 4)} {S : Set (V 4)}

theorem inChart_flat (p : V 4) : a.inChart ((flat 4).chart p) = a :=
  ext (funext fun x => a.inChart_chart_cone x)

theorem goodOn_flat : a.GoodOn S ↔ (∀ x ∈ S, (a.cone x).Good) ∧ ContinuousOn a.cone S := by
  refine ⟨fun h => ⟨h.good, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · intro x hx
    have hc := h.cont _ hx x trivial
    rwa [inChart_flat] at hc
  · intro x hx p _
    rw [inChart_flat]
    exact h.2 x hx

theorem GoodOn.continuousOn (ha : a.GoodOn S) : ContinuousOn a.cone S :=
  (goodOn_flat.mp ha).2

theorem Regular.contDiffAt (ha : a.Regular k S) {x : V 4} (hx : x ∈ S) :
    ContDiffAt ℝ k (fun y : V 4 => a.mat y) x := by
  have h := ha.smooth _ hx x trivial
  rwa [inChart_flat] at h

theorem Regular.contDiffOn (ha : a.Regular k S) :
    ContDiffOn ℝ k (fun y : V 4 => a.mat y) S :=
  fun _ hx => (ha.contDiffAt hx).contDiffWithinAt

theorem regular_flat :
    a.Regular k S ↔ a.GoodOn S ∧ IsOpen S ∧
      ContDiffOn ℝ k (fun y : V 4 => a.mat y) S where
  mp h := ⟨h.toGoodOn, h.isOpen, h.contDiffOn⟩
  mpr := by
    rintro ⟨hg, ho, hc⟩
    refine ⟨hg, ho, reg_flat, reg_flat.id.cdOn, ?_⟩
    intro x hx p _
    rw [inChart_flat]
    exact hc.contDiffAt (ho.mem_nhds hx)

end

/-! ## Compatibility with metric regularity -/

theorem Regular.isMetricAt (hg : g.Regular k U) (hx : x ∈ U) :
    M.IsMetricAt k g.mat x where
  tensorAt := hg.smooth x hx
  eventually_isSymm := (hg.isOpen.eventually_mem hx).mono fun y hy => (hg.good y hy).isSymm
  det_ne := (hg.good x hx).det_ne

theorem Regular.isMetricAt_flat {a : Lor (flat 4)} {S : Set (V 4)}
    (ha : a.Regular k S) {z : V 4} (hz : z ∈ S) :
    Coord.IsMetricAt k a.mat z where
  contDiffAt := ha.contDiffAt hz
  eventually_isSymm := (ha.isMetricAt hz).eventually_isSymm
  det_ne := (ha.isMetricAt hz).det_ne

end Lor

/-! ## Choosing chart coordinates

One can choose charts with prescribed basis at a point, e.g., an
orthonormal basis for the given Lorentz metric.
-/

section
variable {n : ℕ} {M : Mfd n} {U : Set M} {k : ℕ∞ω}

theorem isChart_restrOpen (p : M) (ho : IsOpen U) (hr : CdOn M M k id U) :
    IsChart M k ((M.chart p).restrOpen U ho) where
  cdOn x hx := (cdAt_chart (hr.cdAt (ho.mem_nhds hx.2)) hx.1).cdWithinAt
  symm_cdOn z hz := by
    have h := cdAt_chart_symm (hr.cdAt (ho.mem_nhds hz.2)) ((M.chart p).map_target hz.1)
    rw [(M.chart p).right_inv hz.1] at h
    exact h.cdWithinAt

private theorem exists_affine (k : ℕ∞ω) (z : V n) {A : Mat n n} (hA : A.det ≠ 0) :
    ∃ f : V n ≃ₜ V n, f 0 = z ∧
      Cd (flat n) (flat n) k f ∧ Cd (flat n) (flat n) k f.symm ∧
      HasJacAt (flat n) (flat n) f A 0 := by
  let L : V n ≃L[ℝ] V n :=
    (LinearEquiv.ofBijective (matCL n n A).toLinearMap
      ⟨mulVec_injective_iff_det_ne.mpr hA,
       mulVec_surjective_iff_det_ne.mpr hA⟩).toContinuousLinearEquiv
  refine ⟨L.toHomeomorph.trans (.addRight z), ?_, cd_flat_iff.mpr ?_,
    cd_flat_iff.mpr ?_, hasJacAt_flat_iff.mpr ?_⟩
  · change L 0 + z = z
    rw [map_zero, zero_add]
  · exact L.contDiff.add contDiff_const
  · exact L.symm.contDiff.comp (contDiff_id.add contDiff_const)
  · exact (matCL n n A).hasFDerivAt.add_const z

theorem exists_chart_with_jac (ho : IsOpen U) (hr : CdOn M M k id U)
    {x : M} (hx : x ∈ U) {A : Mat n n} (hA : A.det ≠ 0) :
    ∃ e : OpenPartialHomeomorph M (V n), x ∈ e.source ∧ e.source ⊆ U ∧
      e x = 0 ∧ IsChart M k e ∧ jac (flat n) M e.symm 0 = A := by
  obtain ⟨f, hf0, hf, hfs, hj⟩ := exists_affine k (M.chart x x) hA
  have he := isChart_restrOpen x ho hr
  refine ⟨((M.chart x).restrOpen U ho).trans f.symm.toOpenPartialHomeomorph,
    ⟨⟨M.mem _, hx⟩, trivial⟩, fun _ hy => hy.1.2, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact f.symm_apply_eq.mpr hf0.symm
  · exact hfs.comp_cdOn (he.cdOn.mono inter_subset_left)
  · exact he.symm_cdOn.comp hf.cdOn (fun _ hz => hz.2)
  · have hc : HasJacAt (flat n) M (M.chart x).symm 1 (f 0) := by
      rw [hf0]; exact hasJacAt_chart_symm
    exact (hc.comp _ hj).jac.trans (Matrix.one_mul _)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
