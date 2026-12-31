module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Dyad
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Witness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.ConEmb
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-!
# The extension wedge

In a hypothetical continuous conformal extension chart at a cluster point,
pull back points in a strict past cone along timelike segments. They lift
in the chamber by backwards outflow, and escape down the tube. Thus the
dyadic blowup setting.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Wedge

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.World
open SmoothBranching.Tip (endI tube Outflow)

open SmoothBranching SmoothBranching.Cone.Extensions

variable {c : Cell} {z : Zoom}

private def cut (a : ℝ) : Set X := {x | a ≤ x 0 ∧ x ∈ iCoords}

private lemma basis : endI.HasBasis (fun _ => True) cut :=
  (atTop_basis.comap fun x : X => x 0).inf_principal iCoords

private lemma tube_sub {a b : ℝ} (ha : 0 ≤ a) : tube a b ⊆ cut a :=
  fun _ h => ⟨h.1.1, ha.trans h.1.1, h.2⟩

private lemma cuts {S : Set X} (hs : S ∈ endI) : ∀ᶠ a in atTop, cut a ⊆ S := by
  obtain ⟨d, -, h⟩ := basis.mem_iff.mp hs
  exact (eventually_ge_atTop d).mono fun _ ha _ hx => h ⟨ha.trans hx.1, hx.2⟩

private def lifted (z : Zoom) (S : Set X) := z.U ∩ z.f ⁻¹' S
private def gate (z : Zoom) (K : Set X) (a b : ℝ) := K ∩ lifted z (tube a b)

/-- In extension coordinates centered at the cluster point. -/
private structure Chart (c : Cell) (z : Zoom) (K : Set X) : Prop where
  zoom : z.In c
  cone : Tendsto z.h.cone (𝓝 0) (𝓝 (Cone.minkowski 4))
  domain : K ∈ 𝓝 0
  closed : ∀ᶠ a in atTop, ∀ b, IsClosed (gate z K a b)
  cluster (a : ℝ) : ∃ᶠ x in 𝓝 0, x ∈ lifted z (cut a)

/-! ## Backward continuation -/

private lemma left (reg : c.Regular) (out : Outflow c.lor iCoords)
    {a b : ℝ} (ha : 0 ≤ a) {p : ℝ → X} {t : ℝ} {v : X}
    (hx : p t ∈ tube a b) (hi : a < p t 0) (hu : p t ∈ c.U)
    (d : HasDerivAt p v t) (hv : c.lor.time (p t) v) :
    ∀ᶠ s in 𝓝[<] t, p s ∈ tube a b := by
  have h := (tube_sub ha hx).2
  have g := reg.1.good _ hu
  have aux (f : X → ℝ) (hf : c.lor.TemporalAt f (p t)) : ∀ᶠ s in 𝓝[<] t, f (p s) < f (p t) := by
    have pos := hf.pos v (g.causal_of_time hv) (g.ne_zero hv)
    rw [jac_mulVec] at pos
    have cf := (cdAt_iff_contDiffAt (flat 4) line).mp hf.cdAt
    have df := (cf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t d
    filter_upwards [((hasDerivAt_iff_tendsto_slope.mp df).mono_left
      (nhdsLT_le_nhdsNE _)).eventually (eventually_gt_nhds pos), self_mem_nhdsWithin] with s hs st
    rw [slope_comm] at hs
    exact (slope_pos_iff_of_le (f := f ∘ p) (le_of_lt st)).mp hs
  have ht := aux _ (out.time _ h)
  have pc := d.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))
  have stay : ∀ᶠ s in 𝓝[<] t, rad (sp (p s)) < rim := by
    rcases lt_or_eq_of_le (show rad (sp (p t)) ≤ rim from hx.2) with r|r
    · exact ((continuous_rad.comp Tip.cont_sp).continuousAt.tendsto.comp pc).eventually
        (eventually_lt_nhds r)
    · exact (ht.and (aux _ (out.out _ h r))).mono fun s hs =>
        Tip.rim_lt hs.1 hs.2.le hx.2
  filter_upwards [ht, stay,
    (Tip.continuous_slice.continuousAt.tendsto.comp pc).eventually (eventually_gt_nhds hi)]
    with s st r lo using ⟨⟨lo.le, st.le.trans hx.1.2⟩, r.le⟩

open AffineMap
variable {K B : Set X} {a : ℝ} {x y : X}

/-- Lift a timelike segment backwards. It can't leave through the rim
(local backward invariance), nor through the bottom (avoidance hypothesis). -/
private lemma pull (reg : c.Regular) (out : Outflow c.lor iCoords) (hz : z.In c)
    (ha : 0 ≤ a) (closed : ∀ b, IsClosed (gate z K a b))
    (conv : Convex ℝ B) (avoids : B ⊆ K \ gate z K a a)
    (hx : x ∈ B) (hy : y ∈ B) (time : ∀ u ∈ B, z.h.time u (y - x))
    (start : y ∈ lifted z (cut a)) : x ∈ lifted z (cut a) := by
  let b := z.f y 0
  let p : ℝ → X := lineMap x y
  have d t : HasDerivAt p (y-x) t := hasDerivAt_lineMap
  obtain ⟨t, ⟨ht, hk, hu, hm⟩, least⟩ :=
    (isCompact_Icc.inter_right ((closed b).preimage (show Continuous p from
      continuous_iff_continuousAt.mpr fun t => (d t).continuousAt))).exists_isLeast
      ⟨1, right_mem_Icc.mpr zero_le_one, by
        change lineMap x y (1:ℝ) ∈ gate z K a b
        rw [lineMap_apply_one]
        exact ⟨(avoids hy).1, start.1, ⟨start.2.1, le_rfl⟩, start.2.2.2⟩⟩
  rcases ht.1.eq_or_lt with rfl|ht₀
  · simpa [p] using (show p 0 ∈ lifted z (cut a) from ⟨hu, tube_sub ha hm⟩)
  exfalso
  have path := conv.mapsTo_lineMap hx hy
  have hi : a < z.f (p t) 0 := lt_of_not_ge fun h =>
    (avoids (path ht)).2 ⟨hk, hu, ⟨hm.1.1, h⟩, hm.2⟩
  have cd := (cdAt_iff_contDiffAt (flat 4) (flat 4)).mp (hz.2.iso.cdAt_one hu)
  have vel := (hz.2.time_iff hu).mpr (time _ (path ht))
  rw [jac_mulVec] at vel
  have back := left reg out ha hm hi (hz.2.mapsTo hu)
    ((cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (d t)) vel
  obtain ⟨s, ms, ⟨us, lo⟩, st⟩ := (back.and
    ((((d t).continuousAt.tendsto.eventually (hz.2.isOpen.eventually_mem hu)).and
      (eventually_gt_nhds ht₀) |>.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨lo.le, (le_of_lt st).trans ht.2⟩
  exact (not_lt_of_ge (least ⟨hs, (avoids (path hs)).1, us, ms⟩)) st

private def r (n : ℕ) := ((2:ℝ)⁻¹)^n

private lemma small (x : X) :
    Tendsto (fun p => r p.1 • p.2) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
  have h : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [zero_smul, Function.comp_apply] using (h.comp tendsto_fst).smul (tendsto_snd (g := 𝓝 x))

private lemma wedge (reg : c.Regular) (out : Outflow c.lor iCoords) (h : Chart c z K)
    (hx : x ∈ past) {S : Set X} (hs : S ∈ endI) :
    ∀ᶠ p in atTop ×ˢ 𝓝 x, r p.1 • p.2 ∈ lifted z S := by
  obtain ⟨a, cl, sub, a₀, hi⟩ := (h.closed.and ((cuts hs).and
    ((eventually_ge_atTop 0).and (eventually_gt_atTop (z.f 0 0))))).exists
  have avoid : K \ gate z K a a ∈ 𝓝 0 :=
    sdiff_mem h.domain ((cl a).isOpen_compl.mem_nhds (fun bad => hi.not_ge bad.2.2.1.1))
  -- Timelike segments with stable direction.
  have t : Tendsto (fun p : X × X => z.h.cone p.1) (𝓝 0 ×ˢ 𝓝 x) _ := h.cone.comp tendsto_fst
  have g : (Cone.minkowski 4).Good := Cone.good_minkowski _
  obtain ⟨U, hU, D, hD, time⟩ := eventually_prod_iff.mp
    ((t.eventually_good g).and (t.eventually_time tendsto_snd.neg g hx))
  obtain ⟨ε, e, incl⟩ := Metric.mem_nhds_iff.mp (inter_mem avoid hU)
  have ball := Metric.ball_mem_nhds (0:X) e
  filter_upwards [(small x) ball, tendsto_snd.eventually hD.eventually_nhds] with ⟨n, w⟩ hw dw
  have t' : Tendsto (fun y => w - (r n)⁻¹ • y) (𝓝 0) (𝓝 w) := by
    nth_rw 2 [← show w - (r n)⁻¹ • 0 = w by simp]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.smul tendsto_id)
  obtain ⟨y, hy, yb, yd⟩ := ((h.cluster a).and_eventually (inter_mem ball (t'.eventually dw))).exists
  have line u (hu : u ∈ Metric.ball (0:X) ε) : z.h.time u (y - r n • w) := by
    obtain ⟨gu, tu⟩ := time (incl hu).2 yd
    have pos : 0 < r n := by unfold r; positivity
    simpa [smul_sub, smul_inv_smul₀ pos.ne'] using gu.time_smul pos tu
  obtain ⟨m, tail⟩ := pull reg out h.zoom a₀ cl (convex_ball _ _) (fun _ he => (incl he).1)
    hw yb line hy
  exact ⟨m, sub tail⟩

private lemma impossible [CurvatureAPI] [ConformalAPI] [Frames]
    (echo : Echo c endI) (out : Outflow c.lor iCoords) (h : Chart c z K) : False := by
  have w {x} := wedge (x := x) echo.vacuum.1 out h
  refine Dyad.contradiction echo (tendsto_comap_iff.mp (tendsto_id'.mpr inf_le_left))
    (z := fun n => z.magnify 0 (r n)) ⟨?_, ?_, ?_⟩ ?_
  · exact .of_forall fun n => h.zoom.magnify _ (by unfold r; positivity)
  · intro x hx
    filter_upwards [open_past.eventually_mem hx] with y hy
    simp only [Zoom.magnify, Function.comp_apply, mem_preimage, focus, zero_add]
    exact ⟨(w hy univ_mem).mono (fun _ hp => hp.1), h.cone.comp (small y)⟩
  · intro x hx
    simp only [Zoom.magnify, Function.comp_apply, focus, zero_add]
    exact tendsto_def.mpr fun _ hs => (w hx hs).mono fun _ hp => hp.2
  · intro n x
    simp only [Zoom.magnify, Function.comp_apply, focus, r, pow_succ, mul_smul]

/-! ## Build the chart -/

private lemma chart {N : Mfd 4} {k : Lor N} {W : Set N} {p : N} {S : Set X} {f : X → N}
    (hs : S ∈ endI) (sub : S ⊆ c.U)
    (emb : c.lor.ConEmb k S W f) (o : IsOpen W) (g : k.GoodOn W)
    (hp : p ∈ W) (cl : ClusterPt p (map f endI)) :
    ∃ z K, Chart c z K := by
  obtain ⟨e, pe, src, eq, he, mink⟩ :=
    Lor.exists_flatChart o N.reg_one.id.cdOn hp (g.good _ hp)
  have G := g.inChart he Subset.rfl (e.mapsTo_symm.mono_right src)
  have nh := e.open_target.mem_nhds (eq ▸ e.map_source pe : (0:X) ∈ e.target)
  obtain ⟨K, kn, kc, ks⟩ := exists_mem_nhds_isClosed_subset nh
  let inv := Function.invFunOn f S
  have hi : LeftInvOn inv f S := emb.injOn.leftInvOn_invFunOn
  let z : Zoom := ⟨inv ∘ e.symm, k.inChart e, e.target ∩ e.symm ⁻¹' (f '' S)⟩
  refine ⟨z, K, ?_, mink ▸ (G.continuousOn.continuousAt nh).tendsto, kn, ?_, ?_⟩
  · have back := emb.inverse hi
    exact ⟨G.mono inter_subset_left, (back.mono back.isOpen Subset.rfl
      (back.mapsTo.mono_right sub)).comp ((k.isoEmb_chart_symm₁ he).conEmb.mono
        (e.symm.isOpen_inter_preimage back.isOpen) inter_subset_left fun _ h => h.2)⟩
  · filter_upwards [cuts hs, eventually_ge_atTop 0] with a ha pos b
    have s : tube a b ⊆ S := (tube_sub pos).trans ha
    -- The image of a finite tube is compact.
    have eq' : gate z K a b = K ∩ e.symm ⁻¹' (f '' tube a b) := by
      ext q
      have lift x (hx : x ∈ S) (ex : f x = e.symm q) :
          z.f q ∈ tube a b ↔ x ∈ tube a b := by
        change inv (e.symm q) ∈ tube a b ↔ _
        rw [← ex, hi hx]
      constructor
      · rintro ⟨h, ⟨-, x, hx, ex⟩, m⟩
        exact ⟨h, x, (lift x hx ex).mp m, ex⟩
      · rintro ⟨h, x, hx, ex⟩
        exact ⟨h, ⟨ks h, x, s hx, ex⟩, (lift x (s hx) ex).mpr hx⟩
    rw [eq']
    exact (e.continuousOn_symm.mono ks).preimage_isClosed_of_isClosed kc
      (Tip.tube_compact.image_of_continuousOn (emb.cd.continuousOn.mono s)).isClosed
  · intro a bad
    have near := (e.continuousAt pe).tendsto
    rw [eq] at near
    obtain ⟨x, ⟨fx, no⟩, hx, hi'⟩ := ((frequently_map.mp
      (cl.frequently ((e.open_source.eventually_mem pe).and (near.eventually bad)))).and_eventually
      (inter_mem hs (basis.mem_of_mem (i := a) trivial))).exists
    refine no ⟨⟨e.map_source fx, x, hx, (e.left_inv fx).symm⟩, ?_⟩
    change inv (e.symm (e (f x))) ∈ cut a
    rwa [e.left_inv fx, hi hx]

theorem test [CurvatureAPI] [ConformalAPI] [Frames]
    (echo : Echo c endI) (mem : c.U ∈ endI) (out : Outflow c.lor iCoords) :
    Test c.g := by
  intro S hs N k W f emb o g p hp
  rw [disjoint_comm]
  by_contra fail
  obtain ⟨_, _, h⟩ := chart (inter_mem hs mem) inter_subset_right
    (emb.restrict (emb.isOpen.inter echo.vacuum.1.1.isOpen) inter_subset_left)
    o g hp (clusterPt_iff_not_disjoint.mpr fail)
  exact impossible echo out h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Wedge
