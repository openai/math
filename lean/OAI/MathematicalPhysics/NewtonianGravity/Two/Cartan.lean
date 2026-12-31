module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.HarborDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Slice
import OAI.MathematicalPhysics.NewtonianGravity.GeographicAnalytic
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass

/-!
# Attitude sections and the derivative at collinearity

See `HarborDefs` for conventions.
Both spatial and planar reduced slices follow from the full attitude chart. The
latitude in space is solved from angular momentum; this can also be used in reverse
to put the endpoint of a passage into reduced coordinates.

For a passage through the common symmetry axis (zero spin, attitude and center at
both ends), consider its continuation in full coordinates. The derivative, restricted
to the attitude *positions*, is the identity — in particular, a common tilt does
not affect even the center and longitudinal pairs to first order.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter Symp Triple Geographic ContinuousLinearMap
open scoped ContDiff FastNormed Real Topology

namespace FullPort

variable {ρ : ℝ}

lemma isSymp_formAt (hρ : ρ ≠ 0) : IsSymp (formAt ρ) :=
  (isSymp_centerForm 3).prodForm ((isSymp_portForm 3).smul hρ)

lemma area_analytic (x : Center 3) : AnalyticAt ℝ (Center.area 3) x :=
  AnalyticAt.ngArea analyticAt_id

lemma continuous_area : Continuous (Center.area 3) :=
  continuous_iff_continuousAt.mpr fun _ => (area_analytic _).continuousAt

lemma attitude_analytic (p : Pair) (hp : |p.2| < |p.1|) :
    AnalyticAt ℝ (fun y : Pair => reducedAtt 3 0 y.1 y.2) p :=
  AnalyticAt.ngReducedAtt (.inr rfl) analyticAt_const analyticAt_fst analyticAt_snd (fun _ => hp)

lemma pole_analytic (a : Biv 3) (s : Center 3) :
    AnalyticAt ℝ (fun z => wedgeMap (attFrame z) a) s :=
  open scoped FastRotation in
  (AnalyticAt.ngClmApply ((analyticAt_wedgeMap _).fun_comp (AnalyticAt.ngAttFrame analyticAt_id)))
    analyticAt_const

lemma isOpen_redOK (ρ : ℝ) : IsOpen {u | RedOK ρ u} :=
  isOpen_lt (continuous_const.mul (continuous_area.comp continuous_snd.fst)).abs continuous_fst.abs

lemma RedOK.j_ne {u : ℝ × Port 3} (hu : RedOK ρ u) : u.1 ≠ 0 :=
  abs_pos.mp ((abs_nonneg _).trans_lt hu)

lemma analyticAt_red {u : ℝ × Port 3} (hu : RedOK ρ u) :
    AnalyticAt ℝ (red ρ) u := by
  have h := analyticAt_id (𝕜 := ℝ) (z := u)
  exact (AnalyticAt.ngReducedAtt (.inr rfl) analyticAt_const (AnalyticAt.ngFst h)
    (analyticAt_const.mul (AnalyticAt.ngArea (AnalyticAt.ngFst (AnalyticAt.ngSnd h)))) (fun _ =>
      hu)).prod (AnalyticAt.ngSnd h)

lemma mom_red {u : ℝ × Port 3} (hu : RedOK ρ u) :
    mom ρ (red ρ u) = u.1 • north 3 :=
  attJ_reducedAtt (.inr rfl) (fun _ => hu) _

lemma red_of_mom {j : ℝ} {z : FullPort} (hj : j ≠ 0) (hl : |z.1.2.1| < π / 2)
    (hz : mom ρ z = j • north 3) :
    RedOK ρ (j, z.2) ∧ yaw z.1.1.1 (red ρ (j, z.2)) = z := by
  obtain ⟨h, e⟩ :=
    (vertical_iff (.inr rfl) (s := z.1) hl (fun _ => hj) _).mp hz
  refine ⟨h rfl, Prod.ext ?_ (add_zero z.2)⟩
  change reducedAtt 3 0 j _ + Center.pack 3 ((z.1.1.1, 0), 0) = _
  rw [add_comm, ← reducedAtt_shift, add_zero]
  exact e.symm

lemma mom_plane (ρ : ℝ) (u : ℝ × Port 2) : mom ρ (plane u) = u.1 • north 3 := by
  change attJ (Center.incl (0, u.1)) (ρ * Center.area 3 (Center.incl u.2.1)) = _
  rw [Center.area_incl, mul_zero, attJ_incl]

lemma red_incl (ρ : ℝ) (u : ℝ × Port 2) : red ρ (u.1, Port.incl u.2) = plane u := by
  refine Prod.ext ?_ rfl
  change reducedAtt 3 0 u.1 (ρ * Center.area 3 (Center.incl u.2.1)) = _
  rw [Center.area_incl, mul_zero]
  exact (incl_reducedAtt _ _ 0).symm

/-! ### Forms on the slices -/

lemma formAt_apply (ρ : ℝ) (x y : FullPort) :
    formAt ρ x y =
      (canon ℝ x.1.1 y.1.1 + canon ℝ x.1.2 y.1.2) + ρ * portForm 3 x.2 y.2 := by
  rw [formAt, prodForm_apply, centerForm_three, prodForm_apply]
  rfl

private lemma flat (ρ j j' l l' : ℝ) (x y : Port 3) :
    formAt ρ (((0, j), (l, 0)), x) (((0, j'), (l', 0)), y) =
      (ρ • portForm 3) x y := by
  simp only [formAt_apply, canon_apply, inner_zero_left, inner_zero_right, sub_self, zero_add]
  rfl

/-- In the flat subspace `lon = pLat = 0`, differentiation is componentwise. -/
lemma flat_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {j l : E → ℝ} {p : E → Port 3}
    {j' : E →L[ℝ] ℝ} {p' : E →L[ℝ] Port 3}
    {f : E → FullPort} (hf : DifferentiableAt ℝ f z)
    (h : f = fun x => (((0, j x), (l x, 0)), p x))
    (hj : HasFDerivAt j j' z) (hp : HasFDerivAt p p' z) (x : E) :
    ∃ a : ℝ, fderiv ℝ f z x = (((0, j' x), (a, 0)), p' x) := by
  subst f
  have hl : DifferentiableAt ℝ l z := hf.fst.snd.fst
  have h0 := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z
  rw [(((h0.prodMk hj).prodMk (hl.hasFDerivAt.prodMk h0)).prodMk hp).fderiv]
  exact ⟨_, rfl⟩

lemma preserves_red {u : ℝ × Port 3} (hu : RedOK ρ u) :
    Preserves (pull (ρ • portForm 3) (snd ℝ ℝ _)) (formAt ρ) (fderiv ℝ (red ρ) u) := by
  have h (x : ℝ × Port 3) : ∃ l : ℝ, fderiv ℝ (red ρ) u x = (((0, x.1), (l, 0)), x.2) :=
    flat_fderiv (j' := fst ℝ ℝ (Port 3)) (p' := snd ℝ ℝ (Port 3))
      (analyticAt_red hu).differentiableAt rfl
      (fst ℝ ℝ (Port 3)).hasFDerivAt (snd ℝ ℝ (Port 3)).hasFDerivAt x
  intro x y
  obtain ⟨l, hx⟩ := h x
  obtain ⟨l', hy⟩ := h y
  rw [hx, hy, flat, pull_apply]
  rfl

/-- The plane inclusion as a linear map. -/
def planeL : ℝ × Port 2 →L[ℝ] FullPort :=
  (((0 : ℝ × Port 2 →L[ℝ] ℝ).prod (fst ℝ ℝ _)).prod 0).prod
    (Port.incl ∘L snd ℝ ℝ _)

lemma coe_planeL : ⇑planeL = plane := rfl

lemma port_incl : Preserves (portForm 2) (portForm 3) Port.incl := by
  intro x y
  simp only [portForm, centerForm_three, centerForm_two, prodForm_apply]
  change canon ℝ x.1 y.1 + canon ℝ 0 0 + canon ℝ x.2 y.2 = _
  rw [map_zero, add_zero]

lemma preserves_plane (ρ : ℝ) :
    Preserves (pull (ρ • portForm 2) (snd ℝ ℝ _)) (formAt ρ) planeL := by
  intro x y
  rw [pull_apply]
  exact (flat ρ x.1 y.1 0 0 (Port.incl x.2) (Port.incl y.2)).trans
    (port_incl.smul ρ x.2 y.2)

end FullPort

lemma CutAt.pull_comp {d : ℕ} {n : ℕ∞ω} {m : M} {h : ℝ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Bil E} {ψ : Bil F} {A : E → RPt d} {f : F → E} {x : F}
    (hA : CutAt n m h Ω A (f x)) (hf : DifferentiableAt ℝ f x)
    (hs : Preserves ψ Ω (fderiv ℝ f x)) :
    pull2 (regForm d) (A ∘ f) x = ψ := by
  have hd := hA.contDiffAt.differentiableAt ((zero_lt_one.trans_le hA.one_le).ne')
  rw [pull2, fderiv_comp _ hd hf, Symp.pull_comp]
  change pull (pull2 _ _ _) _ = _
  rw [hA.pull_eq, hs.pull_eq]

namespace CartanAt

open FullPort

variable {n : ℕ∞ω} {ρ : ℝ} {m : M} {h : ℝ} {A : FullPort → RPt 3}

lemma eventually {z : FullPort} (hA : CartanAt n m h ρ A z) :
    ∀ᶠ y in 𝓝 z, CartanAt n m h ρ A y := by
  have ht : Tendsto (fun y : FullPort => ((0 : ℝ), y)) (𝓝 z) (𝓝 (0, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hl := continuousAt_fst.snd.fst.abs.eventually (gt_mem_nhds hA.latitude)
  filter_upwards [hA.cut.eventually, hl, hA.mom.eventually_nhds,
    ht.eventually hA.yaw.eventually_nhds, hA.meridian.eventually_nhds, hA.equator.eventually_nhds]
    with y hc hl hm hy hd he using ⟨hA.scale_pos, hc, hl, hm, hy, hd, he⟩

/-- Symplectic reduction at a nonzero spin. -/
lemma spatial {u : ℝ × Port 3} (hu : RedOK ρ u)
    (hA : CartanAt n m h ρ A (red ρ u)) :
    SliceAt n m h (ρ • portForm 3) (A ∘ red ρ) u := by
  have ac := (analyticAt_red hu).continuousAt.eventually hA.eventually
  have ok := (isOpen_redOK ρ).eventually_mem hu
  refine ⟨hA.cut.one_le, hA.cut.pos, (isSymp_portForm 3).smul hA.scale_pos.ne',
    .inr rfl, fun _ => hu.j_ne, finrank_port (by decide), ?_,
    ac.mono fun _ hy => hy.cut.good, ?_, ?_⟩
  · filter_upwards [ok, ac] with y ho hy
    exact hy.cut.contDiffAt.comp _ (analyticAt_red ho).contDiffAt
  · filter_upwards [ok, ac] with y ho hy
    exact hy.mom.self_of_nhds.trans (mom_red ho)
  · filter_upwards [ok, ac] with y ho hy
    exact hy.cut.pull_comp (analyticAt_red ho).differentiableAt (preserves_red ho)

private lemma J_plane (z : Pt 2) :
    J (mapPt planeIncl z) = J z 0 • north 3 := by
  change wedge (planeIncl z.1.1) (planeIncl z.2.1) +
    wedge (planeIncl z.1.2) (planeIncl z.2.2) = _
  rw [wedge_planeIncl, wedge_planeIncl, ← add_smul]
  rfl

private lemma of_plane {x : RPt 2} {j : ℝ} (hm : m.Pos)
    (hg : (sys m 3).Good h (mapR planeIncl x))
    (hj : regJ (mapR planeIncl x) = j • north 3) :
    regJ x = j • north 2 := by
  rw [regJ_eq_phys hm hg, phys_mapR, J_plane] at hj
  rw [regJ_eq_phys hm ((good_mapR hm norm_planeIncl).mp hg)]
  refine (biv_two_eq _).trans ?_
  have hn : north 3 ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_north (.inr rfl)]; exact one_ne_zero)
  rw [smul_left_injective ℝ hn hj]

private lemma plane_left (x : RPt 2) : mapR (vadj planeIncl) (mapR planeIncl x) = x := by
  have e : vadj planeIncl ∘L planeIncl = 1 :=
    ContinuousLinearMap.ext vadj_planeIncl_planeIncl
  rw [mapR_mapR, e, mapR_one]

private lemma smooth_pull {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {i : Y →L[ℝ] X} {p : X →L[ℝ] Y} (pinv : Function.LeftInverse p i)
    {Ω : X → Bil X} {Ψ : Y → Bil Y}
    (s : ∀ y, Preserves (Ψ y) (Ω (i y)) i)
    {a : E → X} {b : E → Y} {x : E}
    (hn : 1 ≤ n) (ha : ContDiffAt ℝ n a x)
    (he : i ∘ b =ᶠ[𝓝 x] a) :
    ContDiffAt ℝ n b x ∧ pull2 Ψ b x = pull2 Ω a x := by
  have hb : ContDiffAt ℝ n b x := by
    apply (p.contDiff.contDiffAt.comp _ ha).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    rw [Function.comp_apply, ← hy, Function.comp_apply, pinv]
  refine ⟨hb, ?_⟩
  have hd := i.hasFDerivAt.comp x
    (hb.differentiableAt ((zero_lt_one.trans_le hn).ne')).hasFDerivAt
  refine bil_ext fun p q => ?_
  rw [pull2_apply, pull2_apply, ← he.self_of_nhds,
    ← he.fderiv_eq, hd.fderiv]
  exact (s _ _ _).symm

/-- Reduction on the plane in a symmetry section, with no nonzero-spin requirement. -/
lemma planar {u : ℝ × Port 2} (hA : CartanAt n m h ρ A (plane u))
    {B : ℝ × Port 2 → RPt 2}
    (he : ∀ᶠ v in 𝓝 u, mapR planeIncl (B v) = A (plane v)) :
    SliceAt n m h (ρ • portForm 2) B u := by
  have ac := planeL.continuous.continuousAt.eventually hA.eventually
  have hg : ∀ᶠ v in 𝓝 u, (sys m 3).Good h (mapR planeIncl (B v)) := by
    filter_upwards [ac, he] with v hv ev
    rw [ev]
    exact hv.cut.good
  have hs : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ n B v ∧
      pull2 (regForm 2) B v = pull2 (regForm 3) (A ∘ planeL) v := by
    filter_upwards [ac, he.eventually_nhds] with v hv ev
    exact smooth_pull (X := RPt 3) (Y := RPt 2) (Ω := regForm 3) (Ψ := regForm 2)
      (i := mapR planeIncl) (p := mapR (vadj planeIncl))
      plane_left (regForm_mapR norm_planeIncl) hA.cut.one_le
      (hv.cut.contDiffAt.comp _ planeL.contDiff.contDiffAt) ev
  refine ⟨hA.cut.one_le, hA.cut.pos, (isSymp_portForm 2).smul hA.scale_pos.ne',
    .inl rfl, by simp, finrank_port (by decide), hs.mono fun _ hv => hv.1,
    hg.mono fun _ hv => (good_mapR hA.cut.pos norm_planeIncl).mp hv, ?_, ?_⟩
  · filter_upwards [ac, he, hg] with v hv ev gv
    apply of_plane hA.cut.pos gv
    rw [ev]
    exact hv.mom.self_of_nhds.trans (mom_plane ρ v)
  · filter_upwards [ac, hs] with v hv sv
    refine sv.2.trans (hv.cut.pull_comp planeL.differentiableAt ?_)
    rw [planeL.fderiv]
    exact preserves_plane ρ

private lemma yaw_cancel (a : ℝ) (x : FullPort) :
    FullPort.yaw (-a) (FullPort.yaw a x) = x := by
  simp only [FullPort.yaw, add_assoc, Prod.mk_add_mk, add_neg_cancel, add_zero]
  exact add_zero x

/-- Local recovery, including yaw, at vertical momenta. -/
lemma of_vertical {z : FullPort} (hA : CartanAt n m h ρ A z) (hz : z.1.1.1 = 0) :
    ∀ᶠ y in 𝓝 z, ∀ {j : ℝ}, j ≠ 0 → regJ (A y) = j • north 3 →
      RedOK ρ (j, y.2) ∧ mapR (azimuth 3 y.1.1.1) (A (red ρ (j, y.2))) = A y := by
  have lon : Tendsto (fun y : FullPort => y.1.1.1) (𝓝 z) (𝓝 0) :=
    hz ▸ continuousAt_fst.fst.fst
  have undo : Tendsto (fun y : FullPort => FullPort.yaw (-y.1.1.1) y) (𝓝 z) (𝓝 z) := by
    have ht : Tendsto (fun y : FullPort => (((-y.1.1.1, 0), 0), 0) : FullPort → FullPort)
        (𝓝 z) (𝓝 0) := by
      have hn : Tendsto (fun y : FullPort => -y.1.1.1) (𝓝 z) (𝓝 0) :=
        neg_zero (G := ℝ) ▸ lon.neg
      exact ((hn.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds).prodMk_nhds
        tendsto_const_nhds
    simpa only [add_zero] using! tendsto_id.add ht
  filter_upwards [hA.eventually, (lon.prodMk_nhds undo).eventually hA.yaw] with y hy hrot j hj hJ
  obtain ⟨ok, e⟩ := red_of_mom hj hy.latitude (hy.mom.self_of_nhds.symm.trans hJ)
  have hred : FullPort.yaw (-y.1.1.1) y = red ρ (j, y.2) :=
    (congrArg _ e.symm).trans (yaw_cancel _ _)
  rw [hred, e] at hrot
  exact ⟨ok, hrot.symm⟩

end CartanAt

/-! ### Passages at collinearity -/

namespace FullPort

/-- Attitude (including conjugates) and center zero. -/
def axial (w : Pair) : FullPort := (0, 0, w)

lemma axial_continuous : Continuous axial :=
  continuous_const.prodMk (continuous_const.prodMk continuous_id)

lemma meridian_axial (w) : meridian (axial w) = axial w := by
  change ((-0, 0), (-0, 0), w) = _
  rw [neg_zero]
  rfl

lemma equator_axial (w) : equator (axial w) = axial w := by
  change ((0, -0), (0, -0), w) = _
  rw [neg_zero]
  rfl

/-- Properties of a transition at an axial point, used to study its derivative. -/
structure Aligned (ρ σ : ℝ) (f : FullPort → FullPort) (w : Pair) : Prop where
  left : ρ ≠ 0
  right : σ ≠ 0
  value : ∃ v, f (axial w) = axial v
  diff : DifferentiableAt ℝ f (axial w)
  symp : Preserves (formAt ρ) (formAt σ) (fderiv ℝ f (axial w))
  momentum : ∀ᶠ x in 𝓝 (axial w), mom σ (f x) = mom ρ x
  mer : ∀ᶠ x in 𝓝 (axial w), f (meridian x) = meridian (f x)
  eqr : ∀ᶠ x in 𝓝 (axial w), f (equator x) = equator (f x)

end FullPort

open FullPort

variable {n : ℕ∞ω} {ρ σ : ℝ} {m : M}

namespace CartanAt
variable {h : ℝ}

private lemma reflect {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → RPt d} {x y : E} {Ω : Bil E} (hb : CutAt n m h Ω B y)
    {f : E → E} {e : E → ℝ} (hf : Tendsto f (𝓝 x) (𝓝 y)) (he : ContinuousAt e x)
    (hp : ∀ᶠ z in 𝓝 x, Pass m h (A z) (B (f z)) (e z))
    {s : E →L[ℝ] E} (sx : s x = x) (sy : s y = y)
    {R : V d →L[ℝ] V d} (hR : ∀ v, ‖R v‖ = ‖v‖)
    (sA : ∀ᶠ z in 𝓝 x, A (s z) = mapR R (A z))
    (sB : ∀ᶠ z in 𝓝 y, B (s z) = mapR R (B z)) :
    f ∘ s =ᶠ[𝓝 x] s ∘ f := by
  have tx := s.continuous.tendsto x
  have ty := s.continuous.tendsto y
  rw [sx] at tx
  rw [sy] at ty
  refine (hb.unique (hf.comp tx) (ty.comp hf) (e := e ∘ s) (e' := e) ?_
    (x := A ∘ s) (tx.eventually hp) ?_).1
  · simpa only [sub_self] using (he.tendsto.comp tx).sub he
  · filter_upwards [hp, sA, hf.eventually sB] with z hpass hz hz'
    rw [Function.comp_apply, Function.comp_apply, hz, hz']
    exact (pass_map_iff hb.pos hR).mpr hpass

variable {A : FullPort → RPt 3}

lemma alignment {B : FullPort → RPt 3} {w v : Pair}
    (hA : CartanAt n m h ρ A (axial w))
    (hB : CartanAt n m h σ B (axial v))
    {f : FullPort → FullPort} {e : FullPort → ℝ}
    (hf : DifferentiableAt ℝ f (axial w)) (he : DifferentiableAt ℝ e (axial w))
    (hv : f (axial w) = axial v)
    (hp : ∀ᶠ x in 𝓝 (axial w), Pass m h (A x) (B (f x)) (e x)) :
    Aligned ρ σ f w := by
  have ht := hf.continuousAt.tendsto
  rw [hv] at ht
  refine ⟨hA.scale_pos.ne', hB.scale_pos.ne', ⟨_, hv⟩, hf,
    hA.cut.preserves hf (hv.symm ▸ hB.cut) he hp, ?_, ?_, ?_⟩
  · filter_upwards [hp, hA.mom, ht.eventually hB.mom] with x hpass a b
    exact b.symm.trans ((hpass.angular hA.cut.pos).trans a)
  · exact reflect hB.cut ht he.continuousAt hp (meridian_axial w) (meridian_axial v)
      (isOrth_flipAxis 3 1).norm_map hA.meridian hB.meridian
  · exact reflect hB.cut ht he.continuousAt hp (equator_axial w) (equator_axial v)
      (isOrth_flipAxis 3 2).norm_map hA.equator hB.equator

end CartanAt

namespace FullPort

open Geographic
open scoped RealInnerProductSpace

variable {f : FullPort → FullPort} {w : Pair}

lemma latitude_axial (w : Pair) : ∀ᶠ x in 𝓝 (axial w), |x.1.2.1| < π / 2 := by
  have h : |(axial w).1.2.1| < π / 2 :=
    (abs_zero (α := ℝ)).trans_lt Real.pi_div_two_pos
  exact continuousAt_fst.snd.fst.abs.eventually (gt_mem_nhds h)

lemma mom_vertical (ρ : ℝ) {x : FullPort} (hx : |x.1.2.1| < π / 2) :
    ⟪mom ρ x, north 3⟫ = x.1.1.2 :=
  inner_attJ_north (.inr rfl) (s := x.1) hx _

private def eastPole (s : Center 3) := wedgeMap (attFrame s) (east 3)

private lemma eastPole_diff : Differentiable ℝ eastPole :=
  fun _ => (pole_analytic _ _).differentiableAt

private lemma mom_east (ρ : ℝ) (x : FullPort) :
    ⟪mom ρ x, eastPole x.1⟫ = -x.1.2.2 :=
  inner_attJ_east (.inr rfl) _ _

private lemma mom_diff (ρ : ℝ) (w : Pair) : DifferentiableAt ℝ (mom ρ) (axial w) := by
  have h := analyticAt_id (𝕜 := ℝ) (z := axial w)
  exact (AnalyticAt.ngAttJ (AnalyticAt.ngFst h) (analyticAt_const.mul
    (AnalyticAt.ngArea (AnalyticAt.ngFst (AnalyticAt.ngSnd h))))
    (fullOK_zero 3)).differentiableAt

private lemma mom_axial (ρ : ℝ) (w : Pair) : mom ρ (axial w) = 0 := by
  have e : plane (0, 0, w) = axial w := rfl
  rw [← e, mom_plane, zero_smul]

namespace Aligned

variable (h : Aligned ρ σ f w)
include h

lemma vertical : ∀ᶠ x in 𝓝 (axial w), (f x).1.1.2 = x.1.1.2 := by
  obtain ⟨v, hv⟩ := h.value
  have ht := h.diff.continuousAt.tendsto
  rw [hv] at ht
  filter_upwards [h.momentum, latitude_axial w, ht.eventually (latitude_axial v)]
    with x hx hl hl'
  rw [← mom_vertical σ hl', hx, mom_vertical ρ hl]

lemma vertical_fderiv (x : FullPort) :
    (fderiv ℝ f (axial w) x).1.1.2 = x.1.1.2 := by
  have hf := h.diff.hasFDerivAt.fst.fst.snd
  have hi := (hasFDerivAt_id (𝕜 := ℝ) (axial w)).fst.fst.snd
  exact DFunLike.congr_fun (hf.unique (hi.congr_of_eventuallyEq h.vertical)) x

omit h in
private lemma quadratic_inner {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {z : E} {u v : E → H}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z)
    (hu0 : u z = 0) (hv0 : v z = 0) :
    HasFDerivAt (fun x => ⟪u x, v x⟫) (0 : E →L[ℝ] ℝ) z := by
  have hc := hu.hasFDerivAt.inner ℝ hv.hasFDerivAt
  rw [hu0, hv0] at hc
  have he : fderivInnerCLM ℝ ((0 : H), 0) = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [fderivInnerCLM_apply, inner_zero_left, inner_zero_right, zero_apply, add_zero]
  rw [he, zero_comp] at hc
  exact hc

-- The latitude momentum is minus the projection on local east.
-- East may itself move, but this correction is quadratic here.
lemma north_fderiv (x : FullPort) :
    (fderiv ℝ f (axial w) x).1.2.2 = x.1.2.2 := by
  obtain ⟨v, hv⟩ := h.value
  have hd : DifferentiableAt ℝ (fun y : FullPort => eastPole y.1 - eastPole (f y).1)
      (axial w) :=
    ((eastPole_diff _).comp _ differentiableAt_fst).sub
      ((eastPole_diff _).comp _ h.diff.fst)
  have h0 := quadratic_inner (mom_diff ρ w) hd (mom_axial ρ w) (by rw [hv]; exact sub_self _)
  have h1 := (hasFDerivAt_id (𝕜 := ℝ) (axial w)).fst.snd.snd.add h0
  rw [add_zero] at h1
  have hf := h.diff.hasFDerivAt.fst.snd.snd
  exact DFunLike.congr_fun (hf.unique (h1.congr_of_eventuallyEq (by
    filter_upwards [h.momentum] with y hy
    rw [Pi.add_apply, id_eq, inner_sub_right, mom_east, ← hy, mom_east]
    rw [← add_sub_assoc, add_neg_cancel, zero_sub, neg_neg]))) x

omit h in
private lemma pair_tilt (a b r : ℝ) (x : FullPort) :
    formAt r (((a, 0), (b, 0)), 0) x = ⟪a, x.1.1.2⟫ + ⟪b, x.1.2.2⟫ := by
  simp only [formAt_apply, canon_apply, inner_zero_right, sub_zero, map_zero,
    zero_apply, mul_zero, add_zero]

/-- Conservation of the linearized attitude momenta, plus symplecticity. -/
lemma tilt (a b : ℝ) :
    fderiv ℝ f (axial w) (((a, 0), (b, 0)), 0) = (((a, 0), (b, 0)), 0) := by
  refine (isSymp_formAt h.right).ext_right fun y => ?_
  obtain ⟨x, rfl⟩ := (h.symp.isInvertible (isSymp_formAt h.left)).surjective y
  rw [h.symp, pair_tilt, pair_tilt, h.vertical_fderiv, h.north_fderiv]

end Aligned

end FullPort

namespace CartanAt

variable {h : ℝ} {A : FullPort → RPt 3}

/-- Symmetries and tilt derivative for full maps through two axial points. -/
lemma aligned {ρ' : ℝ} {B : FullPort → RPt 3} {w v : Pair}
    (hA : CartanAt n m h ρ A (0, 0, w))
    (hB : CartanAt n m h ρ' B (0, 0, v))
    {f : FullPort → FullPort} {e : FullPort → ℝ}
    (hf : DifferentiableAt ℝ f (0, 0, w)) (he : DifferentiableAt ℝ e (0, 0, w))
    (hv : f (0, 0, w) = (0, 0, v))
    (hp : ∀ᶠ x in 𝓝 (0, 0, w), Pass m h (A x) (B (f x)) (e x)) :
    (∀ᶠ x in 𝓝 (0, 0, w),
      f (FullPort.meridian x) = FullPort.meridian (f x) ∧
      f (FullPort.equator x) = FullPort.equator (f x)) ∧
    ∀ a b, fderiv ℝ f (0, 0, w) (((a, 0), (b, 0)), 0) = (((a, 0), (b, 0)), 0) := by
  have ha := hA.alignment hB hf he hv hp
  exact ⟨ha.mer.and ha.eqr, ha.tilt⟩

end CartanAt

end OAI.MathematicalPhysics.NewtonianGravity.Two
