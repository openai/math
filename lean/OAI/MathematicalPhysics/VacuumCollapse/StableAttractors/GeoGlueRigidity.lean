module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.IsoAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWhitneyRound
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTConnection
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzNormal
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Rigidity of isometry germs

An isometry germ is determined by its first jet, even at a
boundary with the short-path property.

We first give a point propagation lemma for total differential
systems (follow short paths, apply Gronwall). Then use the
equation for the first jet in coordinates (`move`): the connection
identity solves for all second derivatives. To get the version
with prescribed values on a spacelike hypersurface, apply
Lorentz linear algebra.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive

set_option autoImplicit false

section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- begin internal

private theorem vanish_short {s : Set (X n)} {x : X n} (hx : x ∈ s) (hr : RoundAt s x)
    {f : X n → E} (hf : f x = 0) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ y in 𝓝[s] x, DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ C * ‖f y‖) :
    f =ᶠ[𝓝[s] x] 0 := by
  obtain ⟨u, hu, _, _, L, _, short⟩ := hr.basis _ h
  filter_upwards [hu] with y hy
  obtain ⟨a⟩ := short x (mem_of_mem_nhdsWithin hx hu) y hy
  have hd t (ht : t ∈ Icc (0 : ℝ) 1) :=
    (a.mem ht).2.1.hasFDerivAt.comp_hasDerivAt t (a.deriv t ht)
  -- Along the path use Gronwall's inequality.
  have z0 : (f ∘ a.path) 0 = 0 := (congrArg f a.start).trans hf
  suffices z : (f ∘ a.path) 1 = 0 from (congrArg f a.finish).symm.trans z
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := C * (L * dist x y))
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    z0 (fun t ht => ?_) 1 (right_mem_Icc.mpr zero_le_one)
  have ht := Ico_subset_Icc_self ht
  rw [mul_right_comm C]
  exact ((fderiv ℝ f _).le_opNorm _).trans (mul_le_mul (a.mem ht).2.2 (a.speed t ht)
    (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))

-- end internal

/-- Uniqueness of solutions to a total differential system at a
point with the local short-path property. -/
public theorem RoundAt.determined {s : Set (X n)} {x : X n} (hx : x ∈ s) (hr : RoundAt s x)
    {f g : X n → E} (h : f x = g x)
    {rhs : Fin n → X n × E → E} (hc : ∀ i, CAt 1 (rhs i) (x, f x))
    (hf : ∀ᶠ y in 𝓝[s] x, DifferentiableAt ℝ f y ∧ ∀ i, pd i f y = rhs i (y, f y))
    (hg : ∀ᶠ y in 𝓝[s] x, DifferentiableAt ℝ g y ∧ ∀ i, pd i g y = rhs i (y, g y)) :
    f =ᶠ[𝓝[s] x] g := /-impl-/ by
  let D : X n × E → (X n →L[ℝ] E) := fun p =>
    ∑ i, columnL (X n) E i (rhs i p)
  have dc : ContDiffAt ℝ 1 D (x, f x) := ContDiffAt.sum fun i _ => (hc i).clm _
  obtain ⟨C, v, hv, hl⟩ := dc.exists_lipschitzOnWith
  have ef := (hf.self_of_nhdsWithin hx).1.continuousAt
  have eg := (hg.self_of_nhdsWithin hx).1.continuousAt
  have vf : ∀ᶠ y in 𝓝[s] x, (y, f y) ∈ v :=
    nhdsWithin_le_nhds ((continuousAt_id.prodMk_nhds ef) hv)
  have vg : ∀ᶠ y in 𝓝[s] x, (y, g y) ∈ v :=
    nhdsWithin_le_nhds ((continuousAt_id.prodMk_nhds eg) (by rwa [← h]))
  suffices he : f - g =ᶠ[𝓝[s] x] 0 from he.mono fun _ hy => sub_eq_zero.mp hy
  apply vanish_short hx hr (f := f - g) (sub_eq_zero.mpr h) C.coe_nonneg
  filter_upwards [hf, hg, vf, vg] with y hf hg vf vg
  have eval (u) (hu : ∀ i, pd i u y = rhs i (y, u y)) :
      fderiv ℝ u y = D (y, u y) := by
    rw [← sum_columnL_pd]
    simp only [hu, D]
  refine ⟨hf.1.sub hg.1, ?_⟩
  rw [fderiv_sub hf.1 hg.1, eval _ hf.2, eval _ hg.2]
  simpa only [Pi.sub_apply, Prod.mk_sub_mk, Prod.norm_mk, sub_self, norm_zero,
    max_eq_right (norm_nonneg _)] using hl.norm_sub_le vf vg

end

-- begin internal

namespace Rigidity

section
open scoped Est

variable {n : ℕ}

abbrev State (n : ℕ) := X n × Mat n

/-- First jet, storing the derivative matrix transposed. -/
def state (f : X n → X n) (x : X n) : State n := (f x, fun i => pd i f x)

def move (G H : X n → Mat n) (i : Fin n) (p : X n × State n) : State n :=
  (p.2.2 i, fun j =>
    p.2.2.tp.mv (fun a => christ G p.1 a i j) -
      fun a => (christ H p.2.1 a).bil (p.2.2 i) (p.2.2 j))

variable {x : X n} {F : X n → X n} {G H : X n → Mat n}

theorem move_cAt (p : X n × State n)
    (hG : MetricAt 2 G p.1) (hH : MetricAt 2 H p.2.1) (i : Fin n) :
    CAt 1 (move G H i) p := by
  have a : CAt 1 (christ G) p.1 := christ_reg hG.reg hG.det
  have b : CAt 1 (christ H) p.2.1 := christ_reg hH.reg hH.det
  unfold move
  est

theorem move_pd (hF : CAt 2 F x) (hne : (jac F x).det ≠ 0)
    (he : christ G x = pullChrist F x (christ H (F x))) :
    DifferentiableAt ℝ (state F) x ∧ ∀ i,
      pd i (state F) x = move G H i (x, state F x) := by
  have hd := hF.differentiableAt (by decide)
  have hi (j : Fin n) := (hF.pd j (l := 1) le_rfl).differentiableAt (by decide)
  have hp := differentiableAt_pi.mpr hi
  refine ⟨hd.prodMk hp, fun i => ?_⟩
  unfold state
  rw [pd_prod i hd hp, pd_pi i hi]
  exact Prod.ext rfl (funext fun j => pd_pd_of_pullChrist hne he i j)

end

open StableAttractors.ST

/-- Write the jet and its system in a pair of charts; use ambient
representatives satisfying the system at points in the chart domain. -/
theorem coords {S T : ST} {p : S} {f : S → T}
    (hs : S.Regular 2) (ht : T.Regular 2)
    {c : Chart 4 S} {b : Chart 4 T}
    (hc : S.IsChart (2+1) c) (hb : T.IsChart (2+1) b)
    (hp : p ∈ c.dom) (hf : S.IsoAt T f p) (hfp : f p ∈ b.dom) :
    ∃ F : X 4 → State 4,
      (∀ᶠ q in 𝓝[S.pts] p, f q ∈ b.dom ∧
        F (c.coord q) = (b.coord (f q),
          (((b.jac (f q)).mm (S.diff T.toAtlas f q)).mm (c.jac q).inv).tp)) ∧
      ∀ᶠ y in 𝓝[c.box] (c.coord p), DifferentiableAt ℝ F y ∧
        ∀ i, pd i F y = move (c.repMetric 2 S.g) (b.repMetric 2 T.g) i (y, F y) := by
  obtain ⟨F, hF⟩ := hf.map.exists_rep hs.good ht.good (hc.of_le (by decide))
    (hb.of_le (by decide)) hp hfp
  have le12 : (1 : ℕ∞) ≤ 2 := by decide
  refine ⟨state F, ?_, ?_⟩
  · filter_upwards [hf.map.tendsto (hb.dom_mem hfp), hc.dom_mem hp,
      (hc.coord_tendsto hp).eventually hF.eq,
      (hf.map.of_le le12).eventually_jac_chart hs.good ht.good hc hb hp hfp
        (hF.of_le le12)] with q hq hqc he hj
    refine ⟨hq, ?_⟩
    rw [← hj]
    exact Prod.ext (he.trans (congrArg (b.coord ∘ f) (hc.left hqc))) rfl
  · have hd := hf.metricIsoAt.det_chart hs.goodMetric ht.good hc hb hp hfp (hF.of_le le12)
    have hj := jac_reg (k := 1) hF.reg
    filter_upwards [nhdsWithin_le_nhds (hF.reg.eventually (by decide)),
      nhdsWithin_le_nhds (hj.det.continuousAt.eventually_ne hd),
      hf.metricIsoAt.eventually_christ hs.good ht.good hc hb hp hfp hF
        ((hs.repMetricAt hc hp).of_le le12) ((ht.repMetricAt hb hfp).of_le le12)]
      with _ hF hd he using move_pd hF hd he

theorem rigid_aux {S T : ST} {p : S} {f g : S → T}
    (hf : S.IsoAt T f p) (hg : S.IsoAt T g p)
    (hs : S.Regular 2) (ht : T.Regular 2)
    (hp : p ∈ S.pts) (hr : S.RoundAt p)
    (h : ∃ᶠ q in 𝓝[S.pts] p, f q = g q ∧ S.diff T.toAtlas f q = S.diff T.toAtlas g q) :
    f =ᶠ[𝓝[S.pts] p] g := by
  have e := tendsto_nhds_unique_of_frequently_eq hf.map.cont hg.map.cont (h.mono fun _ => And.left)
  obtain ⟨c, hc', hpc⟩ := hs.good.cover _ hp
  have hc := hs.good.isChart hc'
  obtain ⟨b, hb, hfp⟩ := ht.good.exists_chart (hf.map.mem_pts hp)
  obtain ⟨F, ef, df⟩ := coords hs ht hc hb hpc hf hfp
  obtain ⟨G, eg, dg⟩ := coords hs ht hc hb hpc hg (e ▸ hfp)
  have hx := hc.maps hpc
  have t := (hc.coord_tendsto hpc).mono_right nhdsWithin_le_nhds
  have j : F (c.coord p) = G (c.coord p) := by
    apply tendsto_nhds_unique_of_frequently_eq
      ((df.self_of_nhdsWithin hx).1.continuousAt.tendsto.comp t)
      ((dg.self_of_nhdsWithin hx).1.continuousAt.tendsto.comp t)
    refine (h.and_eventually (ef.and eg)).mono fun q hq => ?_
    rw [Function.comp_apply, Function.comp_apply, hq.2.1.2, hq.2.2.2, hq.1.1, hq.1.2]
  have E := RoundAt.determined hx (hr c hc' hpc) j (move_cAt _
    (hs.repMetricAt hc hpc).metricAt
    (by rw [(ef.self_of_nhdsWithin hp).2]; exact (ht.repMetricAt hb hfp).metricAt)) df dg
  filter_upwards [ef, eg, (hc.coord_tendsto hpc).eventually E] with q ef eg eq
  exact (hb.left ef.1).symm.trans ((congrArg (b.pt ∘ Prod.fst)
    (ef.2.symm.trans (eq.trans eg.2))).trans (hb.left eg.1))

end Rigidity

-- end internal

public section

namespace ST

variable {S T : ST} {p : S} {f g : S → T}

/-- Determination by value and derivative at p. -/
theorem IsoAt.rigid (hf : S.IsoAt T f p) (hg : S.IsoAt T g p)
    (hs : S.Regular 2) (ht : T.Regular 2)
    (hp : p ∈ S.pts) (hr : S.RoundAt p)
    (h : f p = g p) (hd : S.diff T.toAtlas f p = S.diff T.toAtlas g p) :
    f =ᶠ[𝓝[S.pts] p] g := /-impl-/
  Rigidity.rigid_aux hf hg hs ht hp hr fun hn => (hn.self_of_nhdsWithin hp) ⟨h, hd⟩

/-- Germ agreement locus is relatively closed where round. -/
theorem IsoAt.rigid_frequently (hf : S.IsoAt T f p) (hg : S.IsoAt T g p)
    (hs : S.Regular 2) (ht : T.Regular 2)
    (hp : p ∈ S.pts) (hr : S.RoundAt p)
    (h : ∃ᶠ q in 𝓝[S.pts] p, f =ᶠ[𝓝[S.pts] q] g) :
    f =ᶠ[𝓝[S.pts] p] g := /-impl-/
  Rigidity.rigid_aux hf hg hs ht hp hr
    ((h.and_eventually eventually_mem_nhdsWithin).mono fun _ hq =>
      ⟨hq.1.self_of_nhdsWithin hq.2, Atlas.diff_congr hs.good hq.2 hq.1⟩)

/-- Determination by values on a spacelike section. -/
theorem IsoAt.rigid_space {M : Atlas 3} {a : M → S} {x : M}
    (hf : S.IsoAt T f (a x)) (hg : S.IsoAt T g (a x))
    (hs : S.Regular 2) (ht : T.Regular 2)
    (hM : M.Good 1) (hx : x ∈ M.pts) (ha : M.MapAt S.toAtlas 1 a x)
    (hspace : (M.pull S.toAtlas a S.g x).PosDef)
    (hr : S.RoundAt (a x)) (h : f ∘ a =ᶠ[𝓝[M.pts] x] g ∘ a) :
    f =ᶠ[𝓝[S.pts] (a x)] g := /-impl-/ by
  have hp := ha.mem_pts hx
  have e : f (a x) = g (a x) := h.self_of_nhdsWithin hx
  apply hf.rigid hg hs ht hp hr e
  refine (hs.oriented _ hp).ext_iso (n := 3) hspace
    (ht.oriented _ (hf.map.mem_pts hp)) (hf.eq hp)
    (fun _ => (hf.future_iff hs ht hp).mpr) ?_ ?_ ?_
  · rw [e]
    exact hg.eq hp
  · rw [e]
    exact fun _ => (hg.future_iff hs ht hp).mpr
  · rw [← (hf.map.of_le (by decide)).diff_comp ha hM hs.good ht.good hx,
      ← (hg.map.of_le (by decide)).diff_comp ha hM hs.good ht.good hx]
    exact Atlas.diff_congr hM hx h

end ST
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
