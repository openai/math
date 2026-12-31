module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryStress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic

/-!
# Convergence of the marked boundary stress

For wall solutions in local coordinates, convergence of compact fields
and of the wall parametrization imply convergence of stress, as a tensor
on the cylinder. Direct from the third jet formula.

* `ADS.Wall.tends_stress`.
* The version `tends_stressIn` does not even need solution hypotheses.
* Also some facts on the cylinder time coefficient and the scale factor
  of the parametrization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

variable {ι : Type*} {l : Filter ι} {k m : ℕ∞ω}

namespace TendsCAt

section
variable {f : ι → V 4 → Mat 4 4} {g : V 4 → Mat 4 4} {x : V 4}

lemma schouten4 (h : TendsCAt m l f g x) (hm : k + 2 ≤ m) (hd : (g x).det ≠ 0) :
    TendsCAt k l (fun i => Coord.schouten (f i)) (Coord.schouten g) x := by
  have hg := h.of_le ((self_le_add_right _ _).trans hm)
  have hi := hg.post (contDiffAt_id.matrix_inv hd)
  have hr := h.riemannUp hm hd
  have hc : TendsCAt k l (fun i => Coord.ricci (f i)) (Coord.ricci g) x :=
    pi fun a => pi fun b => sum (s := .univ) fun i _ =>
      (((hr.apply i).apply a).apply i).apply b
  have hs : TendsCAt k l (fun i => Coord.scalar (f i)) (Coord.scalar g) x :=
    sum fun _ _ => sum fun _ _ => (hi.matrix_elem _ _).mul (hc.matrix_elem _ _)
  exact (tendsCAt_fixed (c := (1/2 : ℝ))).smul
    (hc.sub ((hs.post (contDiffAt_id.div_const 6)).smul hg))

lemma weyl4 (h : TendsCAt m l f g x) (hm : k + 2 ≤ m) (hd : (g x).det ≠ 0) :
    TendsCAt k l (fun i => Coord.weyl (f i)) (Coord.weyl g) x := by
  have g' := (h.of_le ((self_le_add_right _ _).trans hm)).matrix_elem
  have p := (h.schouten4 hm hd).matrix_elem
  unfold Coord.weyl
  refine (h.riemann hm hd).sub (pi fun _ => pi fun _ => pi fun _ => pi fun _ => ?_)
  exact ((((g' _ _).mul (p _ _)).add ((p _ _).mul (g' _ _))).sub
    ((g' _ _).mul (p _ _))).sub ((p _ _).mul (g' _ _))

end

lemma gradUp_of_partial {n : ℕ} {f : ι → V n → Mat n n} {g : V n → Mat n n}
    {a : ι → V n → ℝ} {b : V n → ℝ} {x : V n}
    (h : TendsCAt k l f g x) (hd : (g x).det ≠ 0) (ha : TendsCAt (k+1) l a b x) :
    TendsCAt k l (fun i => Coord.gradUp (f i) (a i)) (Coord.gradUp g b) x := by
  have hi := h.post (contDiffAt_id.matrix_inv hd)
  have hp : TendsCAt k l (fun i y j => pd j (a i) y) (fun y j => pd j b y) x :=
    pi fun _ => (ha.fderiv_right le_rfl).clm_apply tendsCAt_fixed
  exact (hi.prodMk hp).post (contDiffAt_fst.matrix_mulVec contDiffAt_snd)

end TendsCAt

namespace ADS.Wall

/-- Expression for `stress0` at a zero of the defining function. -/
def crest (W : Wall (flat 4)) (x : V 4) : Mat 4 4 :=
  (-2 / 3 : ℝ) • Matrix.of fun i j =>
    let n := Coord.gradUp W.h.mat W.Ω x
    eval4 (fderiv ℝ (Coord.weyl W.h.mat) x n) n (Pi.single i 1) n (Pi.single j 1)

lemma crest_eq {W : Wall (flat 4)} {x : V 4} (hx : W.Ω x = 0) :
    W.crest x = W.stress0 x := by
  rw [stress0, rWeyl, ite_eq_left hx, normal, Mfd.gradUp, Mfd.inChart_flat]
  rfl

lemma tends_crest {W : ι → Wall (flat 4)} {W₀ : Wall (flat 4)} {x : V 4}
    (hg : TendsCAt (k+3) l (fun i => (W i).h.mat) W₀.h.mat x)
    (hd : (W₀.h.mat x).det ≠ 0)
    (hΩ : TendsCAt (k+1) l (fun i => (W i).Ω) W₀.Ω x) :
    TendsCAt k l (fun i => (W i).crest) W₀.crest x := by
  have hn := (hg.of_le (self_le_add_right _ _)).gradUp_of_partial hd hΩ
  have hw := hg.weyl4 (k := k+1) (by rw [add_assoc]; exact le_rfl) hd
  have hr := (hw.fderiv_right le_rfl).clm_apply hn
  unfold crest
  refine tendsCAt_fixed.smul (TendsCAt.pi fun i => TendsCAt.pi fun j => ?_)
  exact (hr.prodMk hn).post (contDiffAt_fst.eval4 contDiffAt_snd
    (contDiffAt_const (c := Pi.single i 1)) contDiffAt_snd
    (contDiffAt_const (c := Pi.single j 1)))

end ADS.Wall

namespace ADS

lemma cyl_chart (p q : cyl) :
    cyl.chart p q = tx q.1 ((sph 2).chart p.2 q.2) := by
  rw [chart_prod_apply, vprod_eq_append]
  funext i
  fin_cases i <;> rfl

lemma jac_cyl_chart_time {p q : cyl} (hq : q ∈ (cyl.chart p).source) :
    jac cyl (flat 3) (cyl.chart p) q *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  have h := jac_partial_left (x := q.1) (y := q.2) ((cyl.isChart p).cdAt hq) 1
  have he : (fun t => cyl.chart p (t, q.2)) =
      fun t => tx (id t) ((sph 2).chart p.2 q.2) :=
    funext fun _ => cyl_chart ..
  have hu : vprod 1 2 (1, 0) = (Pi.single 0 1 : V 3) := by
    rw [vprod_eq_append]
    funext i
    fin_cases i <;> rfl
  rw [hu, he, jac_tx_mulVec (reg_line _) cdAt_const, jac_id, jac_const,
    Matrix.one_mulVec, Matrix.zero_mulVec] at h
  exact h.symm.trans (by funext i; fin_cases i <;> rfl)

lemma jac_cyl_chart_symm_time {p : cyl} {x : V 3} (hx : x ∈ (cyl.chart p).target) :
    jac (flat 3) cyl (cyl.chart p).symm x *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  have hq := (cyl.chart p).map_target hx
  conv_lhs => rw [← jac_cyl_chart_time hq]
  have h := (cyl.isChart p).jac_left_inv hq
  rw [(cyl.chart p).right_inv hx] at h
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

lemma cyl_inChart_time (a : cyl → Mat 3 3) {p : cyl} {x : V 3} (hx : x ∈ (cyl.chart p).target) :
    cyl.inChart a (cyl.chart p) x 0 0 = a ((cyl.chart p).symm x) 0 0 := by
  refine (bil_single (cyl.inChart a (cyl.chart p) x) 0 0).symm.trans ?_
  rw [Mfd.inChart, Mfd.pullback, bil_pull, jac_cyl_chart_symm_time hx, bil_single]

namespace Wall

lemma tends_scale {M : Mfd 4} {W : ι → Wall M} {W₀ : Wall M}
    {f : ι → cyl → M} {f₀ : cyl → M} {q : cyl}
    (hg : M.TendsTensorAt k l (fun i => (W i).h.mat) W₀.h.mat (f₀ q))
    (hf : TendsMCAt cyl M (k+1) l f f₀ q)
    (ht : W₀.h.first cyl f₀ q 0 0 < 0) :
    TendsMCAt cyl line k l (fun i => (W i).scale (f i)) (W₀.scale f₀) q := by
  have hc := (hg.pullback hf q (cyl.mem q)).matrix_elem 0 0
  have hs := hc.neg.post (Real.contDiffAt_sqrt (by
    rw [cyl.inChart_center]
    exact neg_ne_zero.mpr ht.ne))
  refine (tendsMCAt_iff (reg_cyl.isChart q) (reg_line.isChart _) (cyl.mem q)
    (line.mem _)).mpr ⟨.of_forall fun _ => trivial, .of_forall fun _ => trivial,
    TendsCAt.pi fun _ => hs.congr ?_ ?_⟩
  · have h := (cyl.chart q).open_target.mem_nhds ((cyl.chart q).map_source (cyl.mem q))
    filter_upwards [tendsto_snd.eventually h] with z hz
    rw [cyl_inChart_time _ hz]
    rfl
  · filter_upwards [(cyl.chart q).open_target.mem_nhds ((cyl.chart q).map_source (cyl.mem q))]
      with x hx
    rw [cyl_inChart_time _ hx]
    rfl

lemma cdAt_scale {M : Mfd 4} {W : Wall M} {f : cyl → M} {q : cyl}
    (hg : M.TensorAt k W.h.mat (f q)) (hf : CdAt cyl M (k+1) f q)
    (ht : W.h.first cyl f q 0 0 < 0) :
    CdAt cyl line k (W.scale f) q :=
  (tends_scale (W := fun _ => W) (l := pure ()) hg.tendsTensorAt hf.tendsMCAt ht).cdAt

/-- Convergence in a local marking; all in fixed V4 coordinates. -/
lemma tends_stressIn {W : ι → Wall (flat 4)} {W₀ : Wall (flat 4)}
    {f : ι → cyl → V 4} {f₀ : cyl → V 4} {q : cyl}
    (hg : TendsCAt (k+3) l (fun i => (W i).h.mat) W₀.h.mat (f₀ q))
    (hd : (W₀.h.mat (f₀ q)).det ≠ 0)
    (hΩ : TendsCAt (k+1) l (fun i => (W i).Ω) W₀.Ω (f₀ q))
    (hf : TendsMCAt cyl (flat 4) (k+1) l f f₀ q)
    (ht : W₀.h.first cyl f₀ q 0 0 < 0)
    (hz₀ : ∀ᶠ y in 𝓝 q, W₀.Ω (f₀ y) = 0)
    (hz : ∀ᶠ z in l ×ˢ 𝓝 q, (W z.1).Ω (f z.1 z.2) = 0) :
    cyl.TendsTensorAt k l (fun i => (W i).stressIn (f i)) (W₀.stressIn f₀) q := by
  refine Mfd.TendsTensorAt.smul ?_
    (tends_scale (Mfd.tendsTensorAt_flat_iff.mpr (hg.of_le (self_le_add_right _ _))) hf ht)
  have hc := Mfd.tendsTensorAt_flat_iff.mpr (tends_crest hg hd hΩ)
  refine (hc.pullback hf).congr ?_ ?_
  · filter_upwards [hz] with z h
    unfold Mfd.pullback
    rw [crest_eq h]
  · filter_upwards [hz₀] with y h
    unfold Mfd.pullback
    rw [crest_eq h]

section

variable {M : Mfd 4} {W : Wall M} {U : Set M} {f f' : cyl → M} {D : Set cyl} {q : cyl}

lemma stress_of_mem [Nonempty M] (hq : q ∈ W.dom U) :
    W.stress U q = W.stressIn (W.param U) q := by
  rw [stress, dite_eq_left (by infer_instance), indicator_of_mem hq]

lemma stress_of_notMem (hq : q ∉ W.dom U) :
    W.stress U q = 0 := by
  unfold stress
  split
  · exact indicator_of_notMem hq _
  · rfl

lemma scale_congr (he : f =ᶠ[𝓝 q] f') : W.scale f q = W.scale f' q := by
  unfold scale Lor.first Mfd.pullback
  rw [he.eq_of_nhds, jac_congr he]

lemma stressIn_congr (he : f =ᶠ[𝓝 q] f') : W.stressIn f q = W.stressIn f' q := by
  unfold stressIn Mfd.pullback
  rw [scale_congr he, he.eq_of_nhds, jac_congr he]

lemma IsParam.stressIn_eq (p : W.IsParam k U D f) (hi : InjOn W.mark (W.face U))
    (hq : q ∈ D) :
    W.stressIn f q = W.stress U q := by
  let : Nonempty M := ⟨f q⟩
  rw [stress_of_mem (p.subset_dom hq)]
  apply stressIn_congr
  filter_upwards [p.isOpen.mem_nhds hq] with y hy
  have h := hi.leftInvOn_invFunOn (p.maps hy)
  rw [p.mark _ hy] at h
  exact h.symm

lemma IsParam.first_time_neg (p : W.IsParam k U D f) (hq : q ∈ D) :
    W.h.first cyl f q 0 0 < 0 := by
  obtain ⟨a, ha, e⟩ := p.conformal _ hq
  rwa [e, Matrix.smul_apply, cylMetric_zero_zero, smul_eq_mul, mul_neg_one, neg_lt_zero]

lemma IsParam.scale_pos (p : W.IsParam k U D f) (hq : q ∈ D) :
    0 < W.scale f q :=
  Real.sqrt_pos.2 (neg_pos.mpr (p.first_time_neg hq))

lemma IsParam.first_eq (p : W.IsParam k U D f) (hq : q ∈ D) :
    W.h.first cyl f q = W.scale f q ^ 2 • cylMetric q := by
  obtain ⟨a, ha, e⟩ := p.conformal _ hq
  rw [scale, e, Matrix.smul_apply, cylMetric_zero_zero, smul_eq_mul, mul_neg_one, neg_neg,
    Real.sq_sqrt ha.le]

end

/-- Convergence in the marking on domains that uniformly include a neighborhood. -/
lemma tends_stress {W : ι → Wall (flat 4)} {W₀ : Wall (flat 4)}
    {U : ι → Set (V 4)} {U₀ : Set (V 4)} {q : cyl}
    (h : W₀.Good m U₀) (hq : q ∈ W₀.dom U₀)
    (hg : TendsCAt (k+3) l (fun i => (W i).h.mat) W₀.h.mat (W₀.param U₀ q))
    (hΩ : TendsCAt (k+1) l (fun i => (W i).Ω) W₀.Ω (W₀.param U₀ q))
    (hf : TendsMCAt cyl (flat 4) (k+1) l (fun i => (W i).param (U i)) (W₀.param U₀) q)
    (hd : ∀ᶠ z in l ×ˢ 𝓝 q, z.2 ∈ (W z.1).dom (U z.1)) :
    cyl.TendsTensorAt k l (fun i => (W i).stress (U i)) (W₀.stress U₀) q := by
  have hq' := h.dom_open.mem_nhds hq
  have hdet := (h.good (h.isParam.maps hq).1).det_ne
  refine (tends_stressIn hg hdet hΩ hf (h.isParam.first_time_neg hq) ?_ ?_).congr ?_ ?_
  · filter_upwards [hq'] with y hy using (h.isParam.maps hy).2
  · filter_upwards [hd] with z hz using (Function.invFunOn_pos hz).1.2
  · exact hd.mono fun _ hz => (stress_of_mem hz).symm
  · filter_upwards [hq'] with y hy using (stress_of_mem hy).symm

end Wall

namespace Rep
variable {U : Set (V 4)} {q : cyl}

lemma param_eq {a : Rep} (hq : q ∈ a.wall.dom U) :
    a.wall.param U q = cylMap q := by
  have h := Function.invFunOn_pos hq
  exact (cylMap_mark a h.1.2).symm.trans (congrArg cylMap h.2)

/-- Stress computation in representative coordinates. -/
lemma stress_wall {a : Rep} (h : a.wall.dom U ∈ 𝓝 q) :
    a.wall.stress U q = a.stress q := by
  rw [Wall.stress_of_mem (mem_of_mem_nhds h)]
  apply Wall.stressIn_congr
  filter_upwards [h] with y hy using param_eq hy

end Rep

end ADS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
