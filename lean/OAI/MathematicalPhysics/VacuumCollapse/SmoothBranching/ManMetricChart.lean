module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# Regularity, pullbacks, and coordinate charts

Basic API independent of curvature identities. In `Mfd`:
* `inChart_pullback`: pullback in fixed preferred charts
* `TensorAt.pullback` etc. (no atlas regularity assumption)
* `IsMetricAt.chart` and `IsMetricAt.coord`: transfer to preferred chart
* `tensorAt_iff_chart` etc.: test in one chart given local atlas regularity
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
public section

open SmoothBranching.Extensions
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff

variable {n : ℕ} {r s : ℕ∞ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u : Set E} {x : E} {a b c d : E → V n}

lemma Extensions.ContDiffWithinAt.t3 {t : E → T3 n} (ht : ContDiffWithinAt ℝ r t u x)
    (i j k : Fin n) : ContDiffWithinAt ℝ r (fun y => t y i j k) u x := by
  simp only [contDiffWithinAt_pi] at ht
  exact ht i j k

lemma Extensions.ContDiffWithinAt.t4 {t : E → T4 n} (ht : ContDiffWithinAt ℝ r t u x)
    (i j k l : Fin n) : ContDiffWithinAt ℝ r (fun y => t y i j k l) u x := by
  simp only [contDiffWithinAt_pi] at ht
  exact ht i j k l

lemma Extensions.ContDiffAt.t3 {t : E → T3 n} (ht : ContDiffAt ℝ r t x)
    (i j k : Fin n) : ContDiffAt ℝ r (fun y => t y i j k) x :=
  ContDiffWithinAt.t3 ht i j k

lemma Extensions.ContDiffAt.t4 {t : E → T4 n} (ht : ContDiffAt ℝ r t x)
    (i j k l : Fin n) : ContDiffAt ℝ r (fun y => t y i j k l) x :=
  ContDiffWithinAt.t4 ht i j k l

lemma Extensions.ContDiffWithinAt.eval3 {t : E → T3 n} (ht : ContDiffWithinAt ℝ r t u x)
    (ha : ContDiffWithinAt ℝ r a u x) (hb : ContDiffWithinAt ℝ r b u x)
    (hc : ContDiffWithinAt ℝ r c u x) :
    ContDiffWithinAt ℝ r (fun y => eval3 (t y) (a y) (b y) (c y)) u x := by
  rw [contDiffWithinAt_pi] at ha hb hc
  exact .sum fun i _ => .sum fun j _ => .sum fun k _ =>
    (((ht.t3 i j k).mul (ha i)).mul (hb j)).mul (hc k)

lemma Extensions.ContDiffWithinAt.eval4 {t : E → T4 n} (ht : ContDiffWithinAt ℝ r t u x)
    (ha : ContDiffWithinAt ℝ r a u x) (hb : ContDiffWithinAt ℝ r b u x)
    (hc : ContDiffWithinAt ℝ r c u x) (hd : ContDiffWithinAt ℝ r d u x) :
    ContDiffWithinAt ℝ r (fun y => eval4 (t y) (a y) (b y) (c y) (d y)) u x := by
  rw [contDiffWithinAt_pi] at ha hb hc hd
  exact .sum fun i _ => .sum fun j _ => .sum fun k _ => .sum fun l _ =>
    ((((ht.t4 i j k l).mul (ha i)).mul (hb j)).mul (hc k)).mul (hd l)

lemma Extensions.ContDiffAt.eval3 {t : E → T3 n} (ht : ContDiffAt ℝ r t x)
    (ha : ContDiffAt ℝ r a x) (hb : ContDiffAt ℝ r b x)
    (hc : ContDiffAt ℝ r c x) :
    ContDiffAt ℝ r (fun y => eval3 (t y) (a y) (b y) (c y)) x :=
  ContDiffWithinAt.eval3 ht ha hb hc

lemma Extensions.ContDiffAt.eval4 {t : E → T4 n} (ht : ContDiffAt ℝ r t x)
    (ha : ContDiffAt ℝ r a x) (hb : ContDiffAt ℝ r b x)
    (hc : ContDiffAt ℝ r c x) (hd : ContDiffAt ℝ r d x) :
    ContDiffAt ℝ r (fun y => eval4 (t y) (a y) (b y) (c y) (d y)) x :=
  ContDiffWithinAt.eval4 ht ha hb hc hd

namespace Coord

variable {g h : V n → Mat n n} {p : V n}

lemma IsMetricAt.inv_contDiffAt (hg : IsMetricAt r g p) :
    ContDiffAt ℝ r (fun y => (g y)⁻¹) p :=
  hg.contDiffAt.matrix_inv hg.det_ne

lemma IsMetricAt.christ_contDiffAt (hg : IsMetricAt r g p) (hs : s + 1 ≤ r) :
    ContDiffAt ℝ s (christ g) p := by
  have hp (i j k : Fin n) := (hg.contDiffAt.pd i hs).matrix_elem j k
  have hi := hg.inv_contDiffAt.of_le ((self_le_add_right s 1).trans hs)
  simp only [contDiffAt_pi]
  exact fun i j k => contDiffAt_const.mul (.sum fun l _ =>
    (hi.matrix_elem i l).mul (((hp j k l).add (hp k j l)).sub (hp l j k)))

lemma IsMetricAt.nabla_contDiffAt (hg : IsMetricAt r g p) (hs : s + 1 ≤ r)
    (hh : ContDiffAt ℝ (s + 1) h p) :
    ContDiffAt ℝ s (nabla g h) p := by
  have hc := hg.christ_contDiffAt hs
  have hh' := hh.of_le (self_le_add_right s 1)
  simp only [contDiffAt_pi]
  exact fun i j k => ((hh.pd i le_rfl).matrix_elem j k).sub (.sum fun l _ =>
    ((hc.t3 l i j).mul (hh'.matrix_elem l k)).add ((hc.t3 l i k).mul (hh'.matrix_elem j l)))

lemma IsMetricAt.div_contDiffAt (hg : IsMetricAt r g p) (hs : s + 1 ≤ r)
    (hh : ContDiffAt ℝ (s + 1) h p) :
    ContDiffAt ℝ s (div g h) p := by
  have hn := hg.nabla_contDiffAt hs hh
  have hi := hg.inv_contDiffAt.of_le ((self_le_add_right s 1).trans hs)
  exact contDiffAt_pi.mpr fun j => .sum fun a _ => .sum fun b _ =>
    (hi.matrix_elem a b).mul (hn.t3 a b j)

lemma IsMetricAt.riemannUp_contDiffAt (hg : IsMetricAt r g p) (hs : s + 2 ≤ r) :
    ContDiffAt ℝ s (riemannUp g) p := by
  have hc := hg.christ_contDiffAt (s := s + 1) (by rwa [add_assoc])
  have hd := hc.of_le (self_le_add_right s 1)
  simp only [contDiffAt_pi]
  exact fun i j k l =>
    (((hc.pd k le_rfl).t3 i l j).sub ((hc.pd l le_rfl).t3 i k j)).add (.sum fun a _ =>
      ((hd.t3 i k a).mul (hd.t3 a l j)).sub ((hd.t3 i l a).mul (hd.t3 a k j)))

lemma IsMetricAt.riemann_contDiffAt (hg : IsMetricAt r g p) (hs : s + 2 ≤ r) :
    ContDiffAt ℝ s (riemann g) p := by
  have hu := hg.riemannUp_contDiffAt hs
  have hg' := hg.contDiffAt.of_le ((self_le_add_right s 2).trans hs)
  simp only [contDiffAt_pi]
  exact fun i j k l => .sum fun a _ => (hg'.matrix_elem i a).mul (hu.t4 a j k l)

lemma IsMetricAt.ricci_contDiffAt (hg : IsMetricAt r g p) (hs : s + 2 ≤ r) :
    ContDiffAt ℝ s (ricci g) p := by
  simp only [contDiffAt_matrix, Coord.ricci, Matrix.of_apply]
  exact fun j l => .sum fun i _ => (hg.riemannUp_contDiffAt hs).t4 i j i l

lemma IsMetricAt.scalar_contDiffAt (hg : IsMetricAt r g p) (hs : s + 2 ≤ r) :
    ContDiffAt ℝ s (scalar g) p := by
  have hi := hg.inv_contDiffAt.of_le ((self_le_add_right s 2).trans hs)
  exact .sum fun i _ => .sum fun j _ =>
    (hi.matrix_elem i j).mul ((hg.ricci_contDiffAt hs).matrix_elem i j)

lemma IsMetricAt.einstein_contDiffAt (hg : IsMetricAt r g p) (hs : s + 2 ≤ r) :
    ContDiffAt ℝ s (einstein g) p :=
  (hg.ricci_contDiffAt hs).sub ((contDiffAt_const.mul (hg.scalar_contDiffAt hs)).smul
    (hg.contDiffAt.of_le ((self_le_add_right s 2).trans hs)))

variable {f : E → V n}

lemma IsMetricAt.christApply_contDiffWithinAt (hg : IsMetricAt r g (f x)) (hs : s + 1 ≤ r)
    (hf : ContDiffWithinAt ℝ s f u x) (ha : ContDiffWithinAt ℝ s a u x)
    (hb : ContDiffWithinAt ℝ s b u x) :
    ContDiffWithinAt ℝ s (fun y => christApply g (f y) (a y) (b y)) u x := by
  have hc := (hg.christ_contDiffAt hs).comp_contDiffWithinAt x hf
  rw [contDiffWithinAt_pi] at ha hb ⊢
  exact fun i => .sum fun j _ => .sum fun k _ =>
    ((hc.t3 i j k).mul (ha j)).mul (hb k)

lemma IsMetricAt.riemannOp_contDiffWithinAt (hg : IsMetricAt r g (f x)) (hs : s + 2 ≤ r)
    (hf : ContDiffWithinAt ℝ s f u x) (hb : ContDiffWithinAt ℝ s b u x)
    (hc : ContDiffWithinAt ℝ s c u x) (hd : ContDiffWithinAt ℝ s d u x) :
    ContDiffWithinAt ℝ s (fun y => riemannOp g (f y) (b y) (c y) (d y)) u x := by
  have hu := contDiffWithinAt_pi.mp ((hg.riemannUp_contDiffAt hs).comp_contDiffWithinAt x hf)
  exact contDiffWithinAt_pi.mpr fun i => (hu i).eval3 hb hc hd

lemma IsMetricAt.riemannApply_contDiffWithinAt (hg : IsMetricAt r g (f x)) (hs : s + 2 ≤ r)
    (hf : ContDiffWithinAt ℝ s f u x) (ha : ContDiffWithinAt ℝ s a u x)
    (hb : ContDiffWithinAt ℝ s b u x) (hc : ContDiffWithinAt ℝ s c u x)
    (hd : ContDiffWithinAt ℝ s d u x) :
    ContDiffWithinAt ℝ s (fun y => riemannApply g (f y) (a y) (b y) (c y) (d y)) u x :=
  ((hg.riemann_contDiffAt hs).comp_contDiffWithinAt x hf).eval4 ha hb hc hd

lemma IsMetricAt.christApply_contDiffAt (hg : IsMetricAt r g (f x)) (hs : s + 1 ≤ r)
    (hf : ContDiffAt ℝ s f x) (ha : ContDiffAt ℝ s a x) (hb : ContDiffAt ℝ s b x) :
    ContDiffAt ℝ s (fun y => christApply g (f y) (a y) (b y)) x :=
  hg.christApply_contDiffWithinAt hs hf ha hb

lemma IsMetricAt.riemannOp_contDiffAt (hg : IsMetricAt r g (f x)) (hs : s + 2 ≤ r)
    (hf : ContDiffAt ℝ s f x) (hb : ContDiffAt ℝ s b x)
    (hc : ContDiffAt ℝ s c x) (hd : ContDiffAt ℝ s d x) :
    ContDiffAt ℝ s (fun y => riemannOp g (f y) (b y) (c y) (d y)) x :=
  hg.riemannOp_contDiffWithinAt hs hf hb hc hd

lemma IsMetricAt.riemannApply_contDiffAt (hg : IsMetricAt r g (f x)) (hs : s + 2 ≤ r)
    (hf : ContDiffAt ℝ s f x) (ha : ContDiffAt ℝ s a x) (hb : ContDiffAt ℝ s b x)
    (hc : ContDiffAt ℝ s c x) (hd : ContDiffAt ℝ s d x) :
    ContDiffAt ℝ s (fun y => riemannApply g (f y) (a y) (b y) (c y) (d y)) x :=
  hg.riemannApply_contDiffWithinAt hs hf ha hb hc hd

end Coord

open _root_.Filter

variable {m l : ℕ}

namespace Mfd

section

variable {M : Mfd m} {N : Mfd n} {P : Mfd l} {x : M} {f f' : M → N} {k : N → P}

lemma bil_pullback (M : Mfd m) (N : Mfd n) (f : M → N) (g : N → Mat n n)
    (x : M) (u v : V m) :
    bil (M.pullback N f g x) u v = bil (g (f x)) (jac M N f x *ᵥ u) (jac M N f x *ᵥ v) :=
  bil_pull ..

lemma pullback_flat (f : V m → V n) (g : V n → Mat n n) :
    (flat m).pullback (flat n) f g = Coord.pullback f g := by
  funext x
  rw [pullback, Coord.pullback, jacmat_eq_jac]

lemma pullback_id (M : Mfd m) (g : M → Mat m m) : M.pullback M id g = g := by
  funext x
  rw [pullback, jac_id, pull_one]
  rfl

lemma pullback_congr (hf : f =ᶠ[𝓝 x] f') (g : N → Mat n n) :
    M.pullback N f g =ᶠ[𝓝 x] M.pullback N f' g := by
  filter_upwards [hf.eventuallyEq_nhds] with y e
  rw [pullback, pullback, jac_congr e, e.eq_of_nhds]

lemma pullback_congr_of_continuousAt (hf : ContinuousAt f x)
    {g g' : N → Mat n n} (hg : g =ᶠ[𝓝 (f x)] g') :
    M.pullback N f g =ᶠ[𝓝 x] M.pullback N f g' := by
  filter_upwards [hf.eventually hg] with y e
  rw [pullback, pullback, e]

lemma pullback_comp (hk : CdAt N P 1 k (f x)) (hf : CdAt M N 1 f x) (g : P → Mat l l) :
    M.pullback P (k ∘ f) g x = M.pullback N f (N.pullback P k g) x := by
  rw [pullback, pullback, pullback, jac_comp _ hk hf, pull_mul]
  rfl

lemma eventuallyEq_pullback_comp (hk : CdAt N P 1 k (f x)) (hf : CdAt M N 1 f x)
    (g : P → Mat l l) :
    M.pullback P (k ∘ f) g =ᶠ[𝓝 x] M.pullback N f (N.pullback P k g) := by
  filter_upwards [hf.eventually M.reg_one N.reg_one (by decide), hf.continuousAt.eventually
    (hk.eventually N.reg_one P.reg_one (by decide))] with y hy hky
  exact pullback_comp hky hy g

variable {e : OpenPartialHomeomorph M (V m)}

lemma pullback_inChart (he : IsChart M 1 e) (hx : x ∈ e.source) (g : M → Mat m m) :
    M.pullback (flat m) e (M.inChart g e) x = g x := by
  rw [inChart, ← pullback_comp (he.symm_cdAt (e.map_source hx)) (he.cdAt hx)]
  exact (pullback_congr (e.eventually_left_inverse hx) g).eq_of_nhds.trans (congrFun (pullback_id M g) x)

lemma eventuallyEq_pullback_inChart (he : IsChart M 1 e) (hx : x ∈ e.source) (g : M → Mat m m) :
    M.pullback (flat m) e (M.inChart g e) =ᶠ[𝓝 x] g := by
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact pullback_inChart he hy g

lemma bil_inChart (he : IsChart M 1 e) (hx : x ∈ e.source)
    (g : M → Mat m m) (u v : V m) :
    bil (M.inChart g e (e x)) (jac M (flat m) e x *ᵥ u) (jac M (flat m) e x *ᵥ v)
      = bil (g x) u v := by
  rw [← bil_pullback M (flat m) e (M.inChart g e), pullback_inChart he hx]

lemma inChart_pullback' {d : OpenPartialHomeomorph N (V n)} (hf : CdAt M N 1 f x)
    (he : IsChart M 1 e) (hx : x ∈ e.source)
    (hd : IsChart N 1 d) (hy : f x ∈ d.source)
    (g : N → Mat n n) :
    M.inChart (M.pullback N f g) e =ᶠ[𝓝 (e x)]
      Coord.pullback (d ∘ f ∘ e.symm) (N.inChart g d) := by
  rw [← pullback_flat]
  have he' := he.symm_cdAt (e.map_source hx)
  have hf' : CdAt M N 1 f (e.symm (e x)) := by rwa [e.left_inv hx]
  have hy' : (f ∘ e.symm) (e x) ∈ d.source := by rwa [Function.comp_apply, e.left_inv hx]
  have hfe := hf'.comp _ he'
  exact (eventuallyEq_pullback_comp hf' he' g).symm.trans
    ((pullback_congr_of_continuousAt hfe.continuousAt
      (eventuallyEq_pullback_inChart hd hy' g).symm).trans
      (eventuallyEq_pullback_comp (M := flat m) (f := f ∘ e.symm) (x := e x)
        (hd.cdAt hy') hfe _).symm)

lemma inChart_pullback (hf : CdAt M N 1 f x)
    {p : M} {q : N} (hp : x ∈ (M.chart p).source) (hq : f x ∈ (N.chart q).source)
    (g : N → Mat n n) :
    M.inChart (M.pullback N f g) (M.chart p) =ᶠ[𝓝 (M.chart p x)]
      Coord.pullback (inCharts M N f p q) (N.inChart g (N.chart q)) :=
  inChart_pullback' hf (M.isChart _) hp (N.isChart _) hq g

lemma inChart_center (M : Mfd m) (g : M → Mat m m) (x : M) :
    M.inChart g (M.chart x) (M.chart x x) = g x := by
  simpa only [pullback, jac_chart, pull_one] using pullback_inChart (M.isChart x) (M.mem x) g

lemma inChart_flat (g : V n → Mat n n) (p : V n) :
    (flat n).inChart g ((flat n).chart p) = g :=
  pullback_id (flat n) g

lemma tensorAt_flat_iff {g : V n → Mat n n} {x : V n} :
    (flat n).TensorAt r g x ↔ ContDiffAt ℝ r g x := by
  constructor
  · intro h
    have h' := h x trivial
    rw [inChart_flat _ x] at h'
    exact h'
  · intro h p _
    rw [inChart_flat _ p]
    exact h

lemma isMetricAt_flat_iff {g : V n → Mat n n} {x : V n} :
    (flat n).IsMetricAt r g x ↔ Coord.IsMetricAt r g x :=
  ⟨fun h => ⟨tensorAt_flat_iff.mp h.tensorAt, h.eventually_isSymm, h.det_ne⟩,
    fun h => ⟨tensorAt_flat_iff.mpr h.contDiffAt, h.eventually_isSymm, h.det_ne⟩⟩

end

end Mfd

namespace Coord

section

variable {f f' : V m → V n} {x : V m}

lemma bil_pullback (f : V m → V n) (g : V n → Mat n n)
    (x : V m) (u v : V m) :
    bil (pullback f g x) u v = bil (g (f x)) (jacmat f x *ᵥ u) (jacmat f x *ᵥ v) :=
  bil_pull ..

lemma pullback_id (g : V n → Mat n n) : pullback id g = g :=
  (Mfd.pullback_flat _ _).symm.trans ((flat n).pullback_id g)

lemma pullback_comp {k : V n → V l}
    (hk : DifferentiableAt ℝ k (f x)) (hf : DifferentiableAt ℝ f x)
    (g : V l → Mat l l) :
    pullback (k ∘ f) g x = pullback f (pullback k g) x := by
  rw [pullback, pullback, pullback, jacmat_comp hk hf, pull_mul]
  rfl

lemma pullback_congr (hf : f =ᶠ[𝓝 x] f') (g : V n → Mat n n) :
    pullback f g =ᶠ[𝓝 x] pullback f' g := by
  rw [← Mfd.pullback_flat, ← Mfd.pullback_flat]
  exact Mfd.pullback_congr (M := flat m) (N := flat n) hf g

lemma contDiffAt_pullback {g : V n → Mat n n} (hg : ContDiffAt ℝ r g (f x))
    (hf : ContDiffAt ℝ (r + 1) f x) :
    ContDiffAt ℝ r (pullback f g) x :=
  let hJ := hf.jacmat le_rfl
  (hJ.matrix_transpose.matrix_mul (hg.comp x (hf.of_le (self_le_add_right r 1)))).matrix_mul hJ

end

end Coord

namespace Mfd

lemma TensorAt.pullback {M : Mfd m} {N : Mfd n} {f : M → N} {x : M} {g : N → Mat n n}
    (hg : N.TensorAt r g (f x)) (hf : CdAt M N (r + 1) f x) :
    M.TensorAt r (M.pullback N f g) x := by
  intro p hp
  let q := f x
  have hq : f x ∈ (N.chart q).source := N.mem _
  have h : ContDiffAt ℝ r (N.inChart g (N.chart q)) (inCharts M N f p q (M.chart p x)) := by
    simpa only [inCharts, Function.comp_apply, (M.chart p).left_inv hp] using hg q hq
  exact (Coord.contDiffAt_pullback h (hf.contDiffAt hp hq)).congr_of_eventuallyEq
    (inChart_pullback (hf.of_le (self_le_add_left 1 r)) hp hq g)

lemma IsMetricAt.pullback {M N : Mfd n} {f : M → N} {x : M} {g : N → Mat n n}
    (hg : N.IsMetricAt r g (f x)) (hf : CdAt M N (r + 1) f x) (hn : (jac M N f x).det ≠ 0) :
    M.IsMetricAt r (M.pullback N f g) x where
  tensorAt := hg.tensorAt.pullback hf
  eventually_isSymm := by
    filter_upwards [hf.continuousAt.eventually hg.eventually_isSymm] with y hy
    exact hy.pull _
  det_ne := pull_det_ne hg.det_ne hn

end Mfd

lemma Coord.IsMetricAt.pullback {f : V n → V n} {x : V n} {g : V n → Mat n n}
    (hg : Coord.IsMetricAt r g (f x)) (hf : ContDiffAt ℝ (r + 1) f x) (hn : (jacmat f x).det ≠ 0) :
    Coord.IsMetricAt r (Coord.pullback f g) x := by
  rw [jacmat_eq_jac] at hn
  rw [← Mfd.pullback_flat]
  exact Mfd.isMetricAt_flat_iff.mp
    ((Mfd.isMetricAt_flat_iff.mpr hg).pullback (cdAt_flat_iff.mpr hf) hn)

namespace Mfd

variable {M : Mfd n} {g : M → Mat n n} {x p : M} {e : OpenPartialHomeomorph M (V n)}

lemma TensorAt.inChart_of_symm (hg : M.TensorAt r g x) (hx : x ∈ e.source)
    (he : CdAt (flat n) M (r + 1) e.symm (e x)) :
    ContDiffAt ℝ r (M.inChart g e) (e x) := by
  have h : M.TensorAt r g (e.symm (e x)) := by rwa [e.left_inv hx]
  exact tensorAt_flat_iff.mp (h.pullback he)

lemma TensorAt.inChart (hg : M.TensorAt r g x)
    (he : IsChart M (r + 1) e) (hx : x ∈ e.source) :
    ContDiffAt ℝ r (M.inChart g e) (e x) :=
  hg.inChart_of_symm hx (he.symm_cdAt (e.map_source hx))

lemma tensorAt_of_inChart (he : IsChart M 1 e) (hx : x ∈ e.source)
    (hd : CdAt M (flat n) (r + 1) e x) (hg : ContDiffAt ℝ r (M.inChart g e) (e x)) :
    M.TensorAt r g x :=
  ((tensorAt_flat_iff.mpr hg).pullback hd).congr (eventuallyEq_pullback_inChart he hx g).symm

lemma tensorAt_iff (he : IsChart M (r + 1) e) (hx : x ∈ e.source) :
    M.TensorAt r g x ↔ ContDiffAt ℝ r (M.inChart g e) (e x) :=
  ⟨fun h => h.inChart he hx,
    tensorAt_of_inChart (he.of_le (self_le_add_left _ _)) hx (he.cdAt hx)⟩

lemma tensorAt_iff_chart (hM : CdAt M M (r + 1) id x)
    (hp : x ∈ (M.chart p).source) :
    M.TensorAt r g x ↔ ContDiffAt ℝ r (M.inChart g (M.chart p)) (M.chart p x) :=
  ⟨fun h => h p hp, tensorAt_of_inChart (M.isChart p) hp (cdAt_chart hM hp)⟩

lemma TensorAt.eventually_of_eventually (hg : M.TensorAt r g x)
    (hM : ∀ᶠ y in 𝓝 x, CdAt M M (r + 1) id y) (hr : r ≠ ∞) :
    ∀ᶠ y in 𝓝 x, M.TensorAt r g y := by
  filter_upwards [hM, (M.chart x).open_source.mem_nhds (M.mem x),
    ((M.chart x).continuousAt (M.mem x)).eventually ((hg x (M.mem x)).eventually hr)]
    with y hMy hy h
  exact (tensorAt_iff_chart hMy hy).mpr h

lemma TensorAt.eventually (hg : M.TensorAt r g x)
    (hM : Reg M (r + 1)) (hr : r ≠ ∞) :
    ∀ᶠ y in 𝓝 x, M.TensorAt r g y :=
  hg.eventually_of_eventually (.of_forall hM) hr

lemma det_inChart_ne_iff (he : IsChart M 1 e) (hx : x ∈ e.source) :
    (M.inChart g e (e x)).det ≠ 0 ↔ (g x).det ≠ 0 := by
  constructor
  · rw [inChart, pullback, e.left_inv hx]
    exact fun h => (pull_det_ne_iff.mp h).1
  · rw [← pullback_inChart he hx g]
    exact fun h => (pull_det_ne_iff.mp h).1

lemma IsMetricAt.inChart_of_contDiffAt (hg : M.IsMetricAt s g x)
    (he : IsChart M 1 e) (hx : x ∈ e.source) (hc : ContDiffAt ℝ r (M.inChart g e) (e x)) :
    Coord.IsMetricAt r (M.inChart g e) (e x) where
  contDiffAt := hc
  eventually_isSymm := by
    have h : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto
    filter_upwards [h.eventually hg.eventually_isSymm] with y hy
    exact hy.pull _
  det_ne := (det_inChart_ne_iff he hx).mpr hg.det_ne

lemma IsMetricAt.inChart (hg : M.IsMetricAt r g x)
    (he : IsChart M (r + 1) e) (hx : x ∈ e.source) :
    Coord.IsMetricAt r (M.inChart g e) (e x) :=
  hg.inChart_of_contDiffAt (he.of_le (self_le_add_left _ _)) hx (hg.tensorAt.inChart he hx)

lemma IsMetricAt.chart (hg : M.IsMetricAt r g x) (hp : x ∈ (M.chart p).source) :
    Coord.IsMetricAt r (M.inChart g (M.chart p)) (M.chart p x) :=
  hg.inChart_of_contDiffAt (M.isChart p) hp (hg.tensorAt p hp)

lemma IsMetricAt.coord (hg : M.IsMetricAt r g x) :
    Coord.IsMetricAt r (M.inChart g (M.chart x)) (M.chart x x) :=
  hg.chart (M.mem x)

lemma isMetricAt_of_inChart (he : IsChart M 1 e) (hx : x ∈ e.source)
    (hd : CdAt M (flat n) (r + 1) e x) (hg : Coord.IsMetricAt r (M.inChart g e) (e x)) :
    M.IsMetricAt r g x where
  tensorAt := tensorAt_of_inChart he hx hd hg.contDiffAt
  eventually_isSymm := by
    filter_upwards [hd.continuousAt.eventually hg.eventually_isSymm,
      eventuallyEq_pullback_inChart he hx g] with y hy h
    rw [← h]
    exact hy.pull _
  det_ne := (det_inChart_ne_iff he hx).mp hg.det_ne

lemma isMetricAt_iff (he : IsChart M (r + 1) e) (hx : x ∈ e.source) :
    M.IsMetricAt r g x ↔ Coord.IsMetricAt r (M.inChart g e) (e x) :=
  ⟨fun h => h.inChart he hx,
    isMetricAt_of_inChart (he.of_le (self_le_add_left _ _)) hx (he.cdAt hx)⟩

lemma isMetricAt_iff_chart (hM : CdAt M M (r + 1) id x) (hp : x ∈ (M.chart p).source) :
    M.IsMetricAt r g x ↔ Coord.IsMetricAt r (M.inChart g (M.chart p)) (M.chart p x) :=
  ⟨fun h => h.chart hp, isMetricAt_of_inChart (M.isChart p) hp (cdAt_chart hM hp)⟩

lemma IsMetricAt.eventually_det_ne (hg : M.IsMetricAt r g x) : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 := by
  filter_upwards [(M.chart x).open_source.mem_nhds (M.mem x),
    ((M.chart x).continuousAt (M.mem x)).eventually hg.coord.eventually_det_ne] with y hy h
  exact (det_inChart_ne_iff (M.isChart x) hy).mp h

lemma IsMetricAt.eventually_of_eventually (hg : M.IsMetricAt r g x)
    (hM : ∀ᶠ y in 𝓝 x, CdAt M M (r + 1) id y) (hr : r ≠ ∞) :
    ∀ᶠ y in 𝓝 x, M.IsMetricAt r g y := by
  filter_upwards [hg.tensorAt.eventually_of_eventually hM hr, hg.eventually_det_ne,
    eventually_eventually_nhds.mpr hg.eventually_isSymm] with y h1 h2 h3
  exact ⟨h1, h3, h2⟩

lemma IsMetricAt.eventually (hg : M.IsMetricAt r g x)
    (hM : Reg M (r + 1)) (hr : r ≠ ∞) :
    ∀ᶠ y in 𝓝 x, M.IsMetricAt r g y :=
  hg.eventually_of_eventually (.of_forall hM) hr

end Mfd

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
