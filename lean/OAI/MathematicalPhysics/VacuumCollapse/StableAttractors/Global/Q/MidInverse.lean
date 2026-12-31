module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SmoothStep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CData.GeoHomothetyBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid.Stage
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyInduced
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzNormal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ZoomFacts

/-!
# Toolbox: geometry, jets, local inverses

Contents:

* Zoom, errors, and twin jets: cover arbitrary spatial sequences by
  `Wide` test zooms (`represent_space`, `represent_point`).
* Comparing geometric jets (`Twin` through curvature and induced data).
* Charts and scaling: `Timely` Jacobians; slicing pullbacks and
  rescalings; estimates when changing between comparable scales.
* Capping the reference: `exists_base`.
* Local inverses; radial inverse through an edge (`Stamp` API).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

set_option autoImplicit false

/-!
## Zoom, errors, and twin jets
-/

section
namespace Mid

open Set Filter Topology
open Cyl (rad)

variable {D ε δ : ℋ ℝ} {r : ℝ} {p : ℋ (X 4)} {p₀ : X 4}

/-! ### Limits -/

theorem cv_pair {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {x : ℋ E} {y : ℋ F} {a : E} {b : F} (hx : Cv x a) (hy : Cv y b) :
    Cv (x, y) (a, b) :=
  hx.prodMk_nhds hy

theorem cv_lt {x y : ℋ ℝ} {a b : ℝ} (hx : Cv x a) (hy : Cv y b)
    (h : a < b) : Ev (x < y) :=
  hx.eventually_lt hy h

theorem cv_le {x y : ℋ ℝ} {a b : ℝ} (hx : Cv x a) (hy : Cv y b)
    (h : Ev (x ≤ y)) : a ≤ b :=
  le_of_tendsto_of_tendsto hx hy h

theorem cv_time (hp : Cv p p₀) : Cv (p 0) (p₀ 0) :=
  hp.post (continuous_apply 0).continuousAt

theorem cv_tail (hp : Cv p p₀) : Cv (X.tail p) (X.tail p₀) :=
  hp.post (X.tailL 3).continuous.continuousAt

theorem cv_cons {t : ℋ ℝ} {x : ℋ (X 3)} {t₀ : ℝ} {x₀ : X 3}
    (ht : Cv t t₀) (hx : Cv x x₀) : Cv (X.cons t x) (X.cons t₀ x₀) :=
  (cv_pair ht hx).post (X.consEquiv 3).continuous.continuousAt

theorem cv_len {x : ℋ (X 3)} {x₀ : X 3}
    (hx : Cv x x₀) : Cv (len x) (len x₀) :=
  hx.post continuous_len.continuousAt

theorem cv_rad (hp : Cv p p₀) : Cv (rad p) (rad p₀) := cv_len (cv_tail hp)

/-- Bound the radius to get convergence. -/
theorem limit_space {x : ℋ (X 3)} (hx : ordinary.Dom (len x) 1) :
    ∃ x₀, Cv x x₀ :=
  (hx.mono_left (Ev.all ((norm_le_len x).trans (le_abs_self _)))).exists_cv

theorem limit_or_top (hn : Ev (0 ≤ D)) :
    (∃ d, Cv D d) ∨ Tendsto @D curU atTop := by
  by_cases h : ∃ d, Cv D d
  · exact .inl h
  refine .inr (tendsto_atTop.mpr fun b => ?_)
  change Ev (b ≤ D)
  by_contra h'
  have hmem : Ev (D ∈ Icc (0 : ℝ) b) := by
    evt [hn, Ev.not_iff.mpr h'] with hn hb
    exact ⟨hn, le_of_not_ge hb⟩
  obtain ⟨d, _, hd⟩ := exists_cv_mem isCompact_Icc hmem
  exact h ⟨_, hd⟩

/-! ### Zoom sizes -/

theorem Wide.pos (h : Wide D r) : Ev (0 < D) := by
  cases h with
  | compact cv pos => exact cv_lt cv_const cv pos
  | tail top => exact top.eventually (eventually_gt_atTop 0)

theorem Wide.one : Wide 1 r := .compact cv_const one_pos

theorem Wide.of_lower (hr : 0 < r) {b : ℝ} (hb : 0 < b) (h : Ev (b ≤ D)) :
    Wide D r := by
  rcases limit_or_top (h.mono fun h => hb.le.trans h) with ⟨_, cv⟩ | top
  · exact .compact cv (hb.trans_le (cv_le cv_const cv h))
  · exact .tail top hr

theorem Wide.inv_limit (h : Wide D r) :
    ∃ d ≥ 0, Cv D⁻¹ d ∧ (0 < d ∨ 0 < r) := by
  cases h with
  | compact cv pos => exact ⟨_, (inv_pos.mpr pos).le, cv.inv₀ pos.ne', .inl (inv_pos.mpr pos)⟩
  | tail top pos => exact ⟨0, le_rfl, tendsto_inv_atTop_zero.comp top, .inr pos⟩

theorem Tiny.lt (h : Tiny δ) {a : ℝ} (ha : 0 < a) : Ev (δ < a) :=
  cv_lt h.cv cv_const ha

theorem Tiny.pow (h : Tiny δ) {n : ℕ} (hn : 0 < n) : Tiny (δ ^ n) :=
  ⟨by simpa only [zero_pow hn.ne'] using h.cv.pow n,
   h.pos.mono fun hh => pow_pos hh _⟩

theorem Tiny.dom (h : Tiny δ) {n m : ℕ} (hn : m ≤ n) :
    ordinary.Dom (δ ^ n) (δ ^ m) := by
  apply Gauge.Dom.of_le
  evt [h.pos, h.lt one_pos] with hp h
  rw [Real.norm_of_nonneg (pow_nonneg hp.le n)]
  exact (pow_le_pow_of_le_one hp.le h.le hn).trans (le_abs_self _)

theorem err_mono (h : ordinary.Dom ε δ) :
    ordinary.Dom (err ε D) (err δ D) :=
  h.mul_right _

theorem err_one (a : ℝ) : err a 1 = a := by simp [err]

theorem Wide.err_dom (h : Wide D r) :
    ordinary.Dom (err ε D) ε := by
  have : ordinary.Dom (D ^ (-3/2 : ℝ)) 1 := by
    cases h with
    | compact cv pos =>
      exact Cv.dom (cv.rpow_const (.inl pos.ne'))
    | tail top pos =>
      simp only [neg_div]
      exact Cv.dom ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3/2)).comp top)
  exact (this.mul_left ε).congr_right (Ev.all (mul_one _))

theorem dom_err (h : Cv D r) (hr : 0 < r) : ordinary.Dom ε (err ε D) := by
  have : ordinary.Dom (1 : ℋ ℝ) (D ^ (-3/2 : ℝ)) :=
    Cv.lower_dom (h.rpow_const (.inl hr.ne')) (Real.rpow_pos_of_pos hr _).ne'
  exact (this.mul_left ε).congr (Ev.all (mul_one _))

theorem Tiny.err (he : Tiny ε) (h : Wide D r) : Tiny (Mid.err ε D) := by
  refine ⟨h.err_dom.cv_zero he.cv, ?_⟩
  evt [he.pos, h.pos] with he h
  exact mul_pos he (Real.rpow_pos_of_pos h _)

theorem err_enlarge (h : Ev (0 < D)) {c : ℝ} (hc : 0 < c) :
    ordinary.Dom (err ε (c*D)) (err ε D) := by
  refine ((Gauge.Dom.refl (a := err ε D)).const_mul (c ^ (-3/2 : ℝ))).congr ?_
  evt [h]
  unfold err
  rw [Real.mul_rpow hc.le h.le, mul_left_comm]

/-! ### Basic zoom operations -/

section
variable (d e : ℝ) (q : X 4)

theorem zoom_rad (hd : 0 < d) : rad (zoom d q) = d * rad q := by
  rw [Cyl.rad, zoom_tail, len_smul, abs_eq_self.mpr hd.le]
  rfl

theorem zoom_inv (hd : 0 < d) : zoom d (zoom d⁻¹ q) = q := by
  rw [← zoom_mul, mul_inv_cancel₀ hd.ne', zoom_one]

theorem inv_zoom (hd : 0 < d) : zoom d⁻¹ (zoom d q) = q := by
  rw [← zoom_mul, inv_mul_cancel₀ hd.ne', zoom_one]

end

theorem cv_zoom (hd : Cv D r) (hp : Cv p p₀) :
    Cv (zoom D p) (zoom r p₀) :=
  cv_cons (cv_time hp) (hd.smul (cv_tail hp))

theorem unscale_tail (hd : Follows D atTop)
    {x : ℋ (X 3)} {x₀ : X 3} (hx : Cv x x₀) (hr : 0 < len x₀) :
    Follows (len (D • x)) atTop := by
  simp only [len_smul]
  have habs : Follows |D| atTop := tendsto_atTop_mono (fun _ => le_abs_self _) hd
  exact habs.atTop_mul_pos hr (cv_len hx)

theorem unzoom_tail (hd : Follows D atTop)
    (hp : Cv p p₀) (hr : 0 < rad p₀) :
    Follows (rad (zoom D p)) atTop := by
  simp only [Cyl.rad, zoom_tail]
  exact unscale_tail hd (cv_tail hp) hr

/-- Every spatial sequence is covered by a wide test zoom. -/
theorem represent_space (x : ℋ (X 3)) :
    ∃ (D : ℋ ℝ) (z : ℋ (X 3)) (z₀ : X 3),
      @x = (D • z : ℋ (X 3)) ∧ Wide D (len z₀) ∧ Cv z z₀ := by
  rcases limit_or_top (.all (len_nonneg x)) with ⟨_, h⟩ | top
  · obtain ⟨_, hx⟩ := limit_space h.dom
    exact ⟨1, x, _, funext (fun _ => (one_smul ℝ _).symm), .one, hx⟩
  · have cv : Cv (len (ang x)) 1 := cv_const.congr_ev
      ((top.eventually (eventually_gt_atTop 0)).mono fun _ hp =>
        (len_ang (len_pos.mp hp)).symm)
    obtain ⟨_, hx⟩ := limit_space cv.dom
    exact ⟨len x, ang x, _, funext (fun _ => (len_smul_ang x).symm),
      .tail top (tendsto_nhds_unique cv (cv_len hx) ▸ one_pos), hx⟩

theorem represent_point {t₀ : ℝ} (ht : Cv (p 0) t₀) :
    ∃ (D : ℋ ℝ) (q : ℋ (X 4)) (q₀ : X 4),
      @p = (zoom D q : ℋ (X 4)) ∧ Wide D (rad q₀) ∧ Cv q q₀ ∧ q₀ 0 = t₀ := by
  obtain ⟨D, x, x₀, heq, w, cv⟩ := represent_space (X.tail p)
  refine ⟨D, X.cons (p 0) x, X.cons t₀ x₀, ?_, ?_, cv_cons ht cv, rfl⟩
  · funext i
    rw [zoom_cons, ← congrFun heq i, X.cons_tail]
  · simpa only [Cyl.rad, X.tail_cons]

theorem reg_cons {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞} {a : E} {t : E → ℝ} {x : E → X 3}
    (ht : CAt k t a) (hx : CAt k x a) :
    CAt k (fun z => X.cons (t z) (x z)) a :=
  CAt.clm (ht.prodMk hx) (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

theorem smooth_zoom : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × X 4 => zoom z.1 z.2) := by
  exact contDiff_iff_contDiffAt.mpr zoom_reg

def zoomL (d : ℝ) : X 4 →L[ℝ] X 4 :=
  (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).prod
      (d • X.tailL 3))

theorem zoomL_apply (d : ℝ) (q : X 4) : zoomL d q = zoom d q := rfl

theorem reg_zoom {k : ℕ∞} {q : X 4} {d : ℝ} : CAt k (zoom d) q :=
  (zoomL d).contDiff.contDiffAt

theorem diff_zoom {d : ℝ} {q : X 4} : DifferentiableAt ℝ (zoom d) q :=
  reg_zoom.diff1

end Mid
end

section

open Set Filter Topology
open Mid

/-! ### Some shorthand for comparing jets -/

variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {ε : ℋ ℝ} {x y : ℋ E} {f : ℋ (E → F)}

namespace Twin

theorem tail {a b : ℋ (E → X 4)} (h : Twin k ε a b x y) :
    Twin k ε (fun z => X.tail (a z)) (fun z => X.tail (b z)) x y :=
  h.lin (X.tailL 3)

theorem cons {s t : ℋ (E → ℝ)} {a b : ℋ (E → X 3)}
    (hs : Twin k ε s t x y) (ha : Twin k ε a b x y) :
    Twin k ε (fun z => X.cons (s z) (a z)) (fun z => X.cons (t z) (b z)) x y :=
  (hs.prod ha).lin (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

theorem zoom_const {D : ℋ ℝ} {d : ℝ} {p q : ℋ (X 4)}
    (hD : Cv D d) (hp : Close ε p q) :
    Twin k ε (zoom D) (zoom D) p q :=
  ((const (Close.refl hD)).prod (id hp)).post _ smooth_zoom

/-- Compare a field with itself at nearby points, assuming the next jet
bound for any evaluation converging to the same limit. -/
theorem move [Fintype ι] [ProperSpace F]
    {b : E} (hy : Cv y b) (hxy : Close ε x y)
    (hf : ∀ z : ℋ E, Cv z b → OB (k+1 : ℕ) f z 1) :
    Twin k ε f f x y :=
  segment hxy fun z hz => hf z (cv_segment (hxy.left hy) hy hz)

end Twin

namespace Mid

theorem ob_fixed {b : E} {L : E → F} (hx : Cv x b) (hL : CAt k L b) :
    OB k L x 1 :=
  (CvJet.fixed hL hx).sym

theorem ob_pt (h : OB k f x ε) (hxy : Ev (x = y)) :
    OB k f y ε := by
  refine OB.intro ?_ (fun w hw =>
    (h.jet w (by exact_mod_cast hw)).congr (hxy.mono fun he => congrArg _ he))
  evt [h.uc k le_rfl, hxy] with h he
  exact he ▸ h

/-- Standard large parameter. -/
theorem spill_large {p : ℋ (ℝ → Prop)}
    (h : ∀ C : ℋ ℝ, Follows C atTop → Ev (p C)) :
    ∃ C > 0, Ev (p C) :=
  ((eventually_gt_atTop _).and (Spillover.standard h)).exists

end Mid
end

/-!
## Comparing geometric jets
-/

section

open Set Filter Topology
open Cyl (rad)

open Mid

/-! ### Temporal stability -/

namespace Mid

variable {a b : ℋ (Mat 4)}

theorem Stable.temporal (h : Stable a) (hs : Ev a.Symm) :
    Ev (Temporal a) := by
  obtain ⟨_, cv, ht⟩ := h
  exact hs.mp (cv.ev ht.eventually)

theorem Stable.close {ε : ℋ ℝ} (h : Stable b) (hc : Close ε a b) :
    Stable a :=
  let ⟨_, cv, ht⟩ := h
  ⟨_, hc.left cv, ht⟩

theorem Stable.congr (h : Stable a) (hc : Ev (a = b)) :
    Stable b :=
  let ⟨_, cv, ht⟩ := h
  ⟨_, cv.congr_ev hc, ht⟩

end Mid

namespace Twin

variable {ε : ℋ ℝ} {d e k : ℕ}

section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {x y : ℋ E}
  {A B : ℋ (E → Mat d e)} {a b : ℋ (E → X d)} {u v : ℋ (E → X e)}
  {g h : ℋ (E → Mat d)}

theorem mv (hA : Twin k ε A B x y) (hu : Twin k ε u v x y) :
    Twin k ε (fun z => (A z).mv (u z)) (fun z => (B z).mv (v z)) x y :=
  (hA.prod hu).post _ Mat.smooth_mv

theorem bil (hA : Twin k ε A B x y)
    (ha : Twin k ε a b x y) (hu : Twin k ε u v x y) :
    Twin k ε (fun z => (A z).bil (a z) (u z)) (fun z => (B z).bil (b z) (v z)) x y :=
  (hA.prod (ha.prod hu)).post _ Mat.smooth_bil

theorem pull (hg : Twin k ε g h x y) (hA : Twin k ε A B x y) :
    Twin k ε (fun z => (g z).pull (A z)) (fun z => (h z).pull (B z)) x y :=
  (hg.prod hA).post _ Mat.smooth_pull

theorem matInv (hg : Twin k ε g h x y)
    {h₀ : Mat d} (cv : Cv (h y) h₀) (hn : h₀.det ≠ 0) :
    Twin k ε (fun z => (g z).inv) (fun z => (h z).inv) x y :=
  hg.smooth _ cv ((Mat.smoothAt_inv hn).lower le_top)

theorem div_const {p q : ℋ (E → ℝ)} (hp : Twin k ε p q x y) (r : ℝ) :
    Twin k ε (fun z => p z / r) (fun z => q z / r) x y :=
  hp.post (· / r) (by fun_prop)

theorem entry (hA : Twin k ε A B x y) (i : Fin d) (j : Fin e) :
    Twin k ε (fun z => A z i j) (fun z => B z i j) x y :=
  (hA.apply i).apply j

end

section
variable {x y : ℋ (X d)} {F G : ℋ (X d → X e)}
  {g h : ℋ (X e → Mat e)}

theorem jacobian (hF : Twin (k+1) ε F G x y) :
    Twin k ε (jac F) (jac G) x y :=
  pi fun i => pi fun j => (hF.slope j).apply i

theorem pull_metric (hg : Twin k ε g h (F x) (G y)) (hF : Twin (k+1) ε F G x y) :
    Twin k ε (pullMetric F g) (pullMetric G h) x y :=
  (hg.comp hF.down).pull hF.jacobian

end

theorem pull_data {x y : ℋ (X 3)} {F G : ℋ (X 3 → X 3)}
    {a b : ℋ Data} (ha : Twin k ε a.eval b.eval (F x) (G y)) (hF : Twin (k+1) ε F G x y) :
    Twin k ε (a.pull F).eval (b.pull G).eval x y :=
  (ha.fst.pull_metric hF).prod (ha.snd.pull_metric hF)

/-! ### Curvature -/

section
variable {g h : ℋ (X d → Mat d)}
  {x y : ℋ (X d)} {h₀ : Mat d}

theorem christoffel (hg : Twin (k+1) ε g h x y)
    (cv : Cv (h y) h₀) (hn : h₀.det ≠ 0) :
    Twin k ε (christ g) (christ h) x y := by
  have d := hg.slope
  have b := hg.down.matInv cv hn
  exact pi fun m => pi fun i => pi fun j => sum _ fun l _ =>
    ((b.entry m l).mul ((((d i).entry j l).add ((d j).entry i l)).sub
      ((d l).entry i j))).div_const 2

theorem curv {Γ Γ' : ℋ (X d → Arr3 d)} (hg : Twin (k+1) ε Γ Γ' x y) :
    Twin k ε (curvature Γ) (curvature Γ') x y := by
  have d := hg.slope
  have b := hg.down.apply
  exact pi fun a => pi fun s => pi fun i => pi fun j =>
    ((((d i).apply a).entry j s).sub (((d j).apply a).entry i s)).add <|
      sum _ fun c _ =>
        (((b a).entry i c).mul ((b c).entry j s)).sub
          (((b a).entry j c).mul ((b c).entry i s))

theorem ricci (hg : Twin (k+2) ε g h x y)
    (cv : Cv (h y) h₀) (hn : h₀.det ≠ 0) :
    Twin k ε (ric g) (ric h) x y := by
  have c := (hg.christoffel cv hn).curv
  exact pi fun i => pi fun j => sum _ fun l _ =>
    ((c.apply l).apply i).entry l j

theorem einstein (hg : Twin (k+2) ε g h x y)
    (cv : Cv (h y) h₀) (hn : h₀.det ≠ 0) :
    Twin k ε (ein g) (ein h) x y := by
  have r := hg.ricci cv hn
  have gk := hg.down.down
  have b := gk.matInv cv hn
  have s : Twin k ε (scal g) (scal h) x y :=
    sum Finset.univ fun i _ => sum Finset.univ fun j _ => (b.entry i j).mul (r.entry i j)
  exact r.sub ((s.div_const 2).smul gk)

end

/-! ### Induced data -/

section
variable {x y : ℋ (X 3)} {F G : ℋ (X 3 → X 4)} {g h : ℋ Ten}
  {h₀ : Mat 4} {A : Mat 4 3}

private theorem form (hg : Twin (k+1) ε g h (F x) (G y))
    (hF : Twin (k+2) ε F G x y) (cv : Cv (h (G y)) h₀) (hn : h₀.det ≠ 0)
    {N N' : ℋ (X 3 → X 4)} (hN : Twin k ε N N' x y) :
    Twin k ε (fun z => second F g z (N z)) (fun z => second G h z (N' z)) x y := by
  have c := (hg.christoffel cv hn).comp hF.down.down
  have gk := hg.down.comp hF.down.down
  have f := hF.down.slope
  exact pi fun i => pi fun j =>
    (gk.bil hN (pi fun a => (((hF.slope j).slope i).apply a).add
      ((c.apply a).bil (f i) (f j)))).neg

theorem induce (hg : Twin (k+1) ε g h (F x) (G y))
    (hF : Twin (k+2) ε F G x y)
    {τ σ : ℋ (X 4 → X 4)} (ht : Twin k ε (τ ∘ F) (σ ∘ G) x y)
    (cv : Cv (h (G y)) h₀) (cj : Cv (jac G y) A)
    {b : X 4} (ct : Cv (σ (G y)) b)
    (ho : Oriented h₀ b) (hp : (h₀.pull A).PosDef) :
    Twin k ε (induced F g τ).eval (induced G h σ).eval x y := by
  have t := (hg.down.comp hF.down.down).prod (ht.prod hF.down.jacobian)
  have n := t.smooth _ (cv_pair cv (cv_pair ct cj)) ((ho.unitNormal_reg hp).lower le_top)
  exact ((hg.pull_metric hF).down).prod (hg.form hF cv ho.lorentz.det n)

theorem on_slice {t : ℝ}
    (hg : Twin (k+1) ε g h (X.cons t x) (X.cons t y))
    (hs : Stable (h (X.cons t y))) (hxy : Close ε x y) :
    Twin k ε (slice g t).eval (slice h t).eval x y := by
  obtain ⟨h₀, cv, ht⟩ := hs
  have cj : Cv (jac (X.cons t) y) (jac (X.cons t) 0) :=
    cv_const.congr_ev (Ev.all (Mat.ext_mv fun v => by rw [jac_cons_mv, jac_cons_mv]))
  refine hg.induce ((fixed_const t).cons (id hxy)) (fixed_const dtCov)
    cv cj cv_const ht ?_
  change (pullMetric (X.cons t) (fun _ => h₀) 0).PosDef
  rw [pullMetric_cons]
  exact ht.slice_posDef

end

end Twin

namespace Mid

/-! ### Smooth capping to Minkowski -/

def damp (a : ℝ) (g : Mat 4) : Mat 4 :=
  Mat.adm (1 + a * (g.lapse - 1)) (a • g.shift)
    (Mat.one 3 + a • (g.slice - Mat.one 3))

theorem damp_zero (g : Mat 4) : damp 0 g = mink 3 := by
  simp [damp, mink_eq_adm]

theorem damp_one {g : Mat 4} (h : Temporal g) : damp 1 g = g := by
  simpa [damp] using h.adm_eq

theorem damp_temporal {a : ℝ} {g : Mat 4}
    (ha : a ∈ Icc (0 : ℝ) 1) (h : Temporal g) :
    Temporal (damp a g) := by
  have hl : 1 + a * (g.lapse - 1) ∈ Ioi 0 :=
    (convex_Ioi 0).add_smul_sub_mem (mem_Ioi.mpr zero_lt_one) h.lapse_pos ha
  exact Mat.temporal_adm hl _
    (Mat.convex_posDef.add_smul_sub_mem Mat.PosDef.one h.slice_posDef ha)

theorem reg_damp {a : ℝ} {g : Mat 4} (h : Temporal g) :
    CAt ⊤ (fun z : ℝ × Mat 4 => damp z.1 z.2) (a, g) := by
  have f : CAt ⊤ Prod.fst (a, g) := contDiffAt_fst
  have s : CAt ⊤ Prod.snd (a, g) := contDiffAt_snd
  have l := h.lapse_reg.chain s
  have b := h.shift_reg.chain s
  have t := (Mat.slice_reg _).chain s
  have r : CAt ⊤ (fun _ => (1 : ℝ)) (a, g) := contDiffAt_const
  have m : CAt ⊤ (fun _ => Mat.one 3) (a, g) := contDiffAt_const
  have hi := (r.add (f.mul (l.sub r))).prodMk ((f.smul b).prodMk (m.add (f.smul (t.sub m))))
  have ho := (Mat.adm_reg _).chain hi
  exact ho

theorem Stable.damp {g : ℋ (Mat 4)} {a : ℋ ℝ} (h : Stable g)
    (ha : Ev (a ∈ Icc (0 : ℝ) 1)) :
    Stable (Mid.damp a g) := by
  obtain ⟨g₀, cv, ht⟩ := h
  obtain ⟨_, h₀, ca⟩ := exists_cv_mem isCompact_Icc ha
  have hd := (cv_pair ca cv).post (reg_damp ht).continuousAt
  exact ⟨_, hd, damp_temporal h₀ ht⟩

end Mid
end

/-!
## Charts and scaling identities
-/

section
namespace Mid

open Set Filter Topology
open Cyl (rad)

variable {k : ℕ∞}

/-! ### Time-compatible Jacobians -/

/-- Preserves dt up to a positive factor. -/
structure Timely (A : Mat 4) : Prop where
  det : A.det ≠ 0
  time : ∃ c > 0, ∀ v, A.mv v 0 = c * v 0

namespace Timely

variable {A g : Mat 4}

theorem of_eq (hd : A.det ≠ 0) (h : ∀ v, A.mv v 0 = v 0) :
    Timely A :=
  ⟨hd, 1, one_pos, fun v => (h v).trans (one_mul _).symm⟩

private theorem align (h : Timely A) (hg : Temporal g) :
    IsTime (g.pull A) (A.tp.mv dtCov) dtCov := by
  have o := hg.pull h.det
  obtain ⟨c, hc, ht⟩ := h.time
  refine o.isTime_iff.mpr fun v hv hn => ?_
  have hp := o.dot_pos hv hn
  rw [dotProduct_comm, Mat.dot_tp_mv, dtCov_dot, ht] at hp
  exact (dtCov_dot v).symm ▸ pos_of_mul_pos_right hp hc.le

theorem temporal (h : Timely A) (hg : Temporal g) : Temporal (g.pull A) :=
  (hg.pull h.det).oriented (h.align hg)

theorem future (h : Timely A) (hg : Temporal g) {v : X 4} :
    Future (g.pull A) dtCov v ↔ Future g dtCov (A.mv v) :=
  ((hg.pull h.det).future_iff (h.align hg)).symm.trans future_pull

theorem lightlike (h : Timely A) (hg : Temporal g) {v : X 4} :
    Lightlike (g.pull A) dtCov v ↔ Lightlike g dtCov (A.mv v) :=
  ((hg.pull h.det).lightlike_iff (h.align hg)).symm.trans lightlike_pull

theorem isTime (h : Timely A) (hg : Temporal g) {u : X 4} :
    IsTime (g.pull A) dtCov (A.tp.mv u) ↔ IsTime g dtCov u :=
  ((hg.pull h.det).time_iff (h.align hg)).symm.trans (isTime_pull h.det)

end Timely

theorem pull_temporal {φ : X 4 → X 4} {g : Ten} {x : X 4}
    (hg : TemporalAt k g (φ x)) (hφ : CAt (k+1) φ x)
    (ht : Timely (jac φ x)) :
    TemporalAt k (pullMetric φ g) x :=
  TemporalAt.of_symm (pullMetric_reg hφ hg.smooth) (ht.temporal hg.temporal)
    ((hφ.continuousAt.eventually hg.metricAt.symm).mono fun _ hs => hs.pull _)

/-! ### Slice data -/

theorem reg_plane {t : ℝ} {x : X 3} : CAt k (X.cons t) x :=
  reg_cons contDiffAt_const contDiffAt_id

section
variable {g : Ten} {t : ℝ} {x : X 3}

theorem slice_fst : (slice g t).1 x = (g (X.cons t x)).slice :=
  pullMetric_cons ..

theorem slice_pos (h : Temporal (g (X.cons t x))) :
    ((slice g t).1 x).PosDef := by
  rw [slice_fst]
  exact h.slice_posDef

theorem slice_good (h : TemporalAt 1 g (X.cons t x)) :
    GoodDataAt (slice g t) x :=
  ⟨slice_pos h.temporal, induced_symm _ reg_plane h.metricAt⟩

theorem slice_congr {h : Ten} (he : g =ᶠ[𝓝 (X.cons t x)] h) :
    (slice g t).eval x = (slice h t).eval x :=
  induced_congr (.refl ..) he rfl

/-- Re-parametrize the slice. -/
theorem slice_pre {φ : X 3 → X 3}
    (hg : TemporalAt 1 g (X.cons t (φ x)))
    (hφ : CAt 2 φ x) (hd : (jac φ x).det ≠ 0) :
    (induced (X.cons t ∘ φ) g).eval x = ((slice g t).pull φ).eval x :=
  induced_precomp hφ hd reg_plane hg.metricAt hg.temporal (slice_pos hg.temporal)

theorem slice_pull {F : X 4 → X 4}
    (hg : TemporalAt 1 g (F (X.cons t x)))
    (hF : CAt 2 F (X.cons t x)) (ht : Timely (jac F (X.cons t x))) :
    (slice (pullMetric F g) t).eval x = (induced (F ∘ X.cons t) g).eval x :=
  (induced_postcomp (τ := fun _ => dtCov) (τ' := fun _ => dtCov)
    hF reg_plane hg.metricAt (ht.temporal hg.temporal) hg.temporal
    (.refl ..) (fun _ => (ht.future hg.temporal).mp) (slice_pos (ht.temporal hg.temporal))).symm

/-- Slice matched under pullback. -/
theorem slice_keep {F : X 4 → X 4} {u : ℝ}
    (he : F ∘ X.cons t =ᶠ[𝓝 x] X.cons u)
    (hg : TemporalAt 1 g (X.cons u x))
    (hF : CAt 2 F (X.cons t x)) (ht : Timely (jac F (X.cons t x))) :
    (slice (pullMetric F g) t).eval x = (slice g u).eval x := by
  have e : F (X.cons t x) = _ := he.self_of_nhds
  rw [slice_pull (e.symm ▸ hg) hF ht]
  exact induced_congr he (.refl ..) rfl

theorem slice_relabel {F : X 4 → X 4} {u : ℝ} {φ : X 3 → X 3}
    (he : F ∘ X.cons t =ᶠ[𝓝 x] X.cons u ∘ φ)
    (hg : TemporalAt 1 g (X.cons u (φ x)))
    (hF : CAt 2 F (X.cons t x)) (ht : Timely (jac F (X.cons t x)))
    (hφ : CAt 2 φ x) (hd : (jac φ x).det ≠ 0) :
    (slice (pullMetric F g) t).eval x = ((slice g u).pull φ).eval x := by
  have e : F (X.cons t x) = X.cons u (φ x) := he.self_of_nhds
  rw [slice_pull (e.symm ▸ hg) hF ht, ← slice_pre hg hφ hd]
  exact induced_congr he (.refl ..) rfl

end

/-! ### Spacetime scaling -/

/-- Matrix of zoom. -/
def Z (D : ℝ) : Mat 4 := jac (zoom D) 0

/-- Length factor and tensor pullback for scaled metrics. -/
def shrink (D : ℝ) (g : Mat 4) := (D^2)⁻¹ • g.pull (Z D)

section
variable {D : ℝ}

theorem Z_mv (D : ℝ) (v : X 4) : (Z D).mv v = zoom D v :=
  jac_zoom_mv ..

theorem jac_zoom (D : ℝ) (p : X 4) : jac (zoom D) p = Z D :=
  Mat.ext_mv fun _ => (jac_zoom_mv ..).trans (Z_mv ..).symm

theorem Z_timely (hd : 0 < D) : Timely (Z D) := by
  refine .of_eq ?_ (fun v => by rw [Z_mv, zoom_zero])
  exact det_zoom_ne hd.ne' _

theorem zoom_timely (hd : 0 < D) {p : X 4} : Timely (jac (zoom D) p) := by
  rw [jac_zoom]
  exact Z_timely hd

theorem scaled_eq (D : ℝ) (g : Ten) (p : X 4) :
    scaled D g p = shrink D (g (zoom D p)) := by
  unfold scaled pullMetric
  rw [Pi.smul_apply, jac_zoom]
  rfl

theorem shrink_temporal (hd : 0 < D) {a : Mat 4} (ha : Temporal a) :
    Temporal (shrink D a) :=
  ((Z_timely hd).temporal ha).smul (by positivity)

theorem scaled_temporalAt (hd : 0 < D) {g : Ten} {p : X 4}
    (hg : TemporalAt k g (zoom D p)) :
    TemporalAt k (scaled D g) p :=
  (pull_temporal hg reg_zoom (zoom_timely hd)).smul
    (contDiffAt_const (c := (D^2)⁻¹)) (by positivity)

theorem shrink_future (hd : 0 < D) {a : Mat 4} (ha : Temporal a) {v : X 4} :
    Future (shrink D a) dtCov v ↔ Future a dtCov (zoom D v) := by
  unfold shrink
  rw [future_smul (by positivity), (Z_timely hd).future ha, Z_mv]

theorem shrink_time (hd : 0 < D) {a : Mat 4} (ha : Temporal a) {u : X 4} :
    IsTime (shrink D a) dtCov ((Z D).tp.mv u) ↔ IsTime a dtCov u := by
  unfold shrink
  rw [isTime_smul (by positivity), (Z_timely hd).isTime ha]

theorem zoom_pull_inv (hd : 0 < D) (g : Ten) :
    pullMetric (zoom D⁻¹) (pullMetric (zoom D) g) = g := by
  have e : zoom D ∘ zoom D⁻¹ = id := funext fun p => zoom_inv _ _ hd
  funext p
  rw [← pullMetric_comp g diff_zoom diff_zoom, e, pullMetric_id]

theorem scaled_inv (hd : 0 < D) (g : Ten) :
    scaled D⁻¹ (scaled D g) = g := by
  rw [← scaled_mul, mul_inv_cancel₀ hd.ne', scaled_one]

theorem inv_scaled (hd : 0 < D) (g : Ten) :
    scaled D (scaled D⁻¹ g) = g := by
  rw [← scaled_mul, inv_mul_cancel₀ hd.ne', scaled_one]

theorem scaled_congr {g h : Ten} {p : X 4} (he : g =ᶠ[𝓝 (zoom D p)] h) :
    scaled D g =ᶠ[𝓝 p] scaled D h := by
  filter_upwards [diff_zoom.continuousAt.eventually he] with y hy
  rw [scaled_eq, scaled_eq, hy]

end

/-! ### Data scaling -/

theorem rescale_mul (D c : ℝ) (d : Data) :
    rescaleData c (rescaleData D d) = rescaleData (D*c) d := by
  simp only [rescaleData, smul_smul, mul_comm c D]

theorem rescale_one (d : Data) : rescaleData 1 d = d := by
  simp [rescaleData]

def shrinkData (D : ℝ) (p : Mat 3 × Mat 3) := (p.1, D • p.2)

theorem rescale_eval (D : ℝ) (d : Data) (x : X 3) :
    (rescaleData D d).eval x = shrinkData D (d.eval (D • x)) := rfl

def dil (D : ℝ) (x : X 3) := D • x

def dil_chart (D : ℝ) (F : X 3 → X 3) (x : X 3) := D⁻¹ • F (D • x)

section
variable {D : ℝ} {x : X 3}

theorem reg_dil : CAt k (dil D) x := by
  unfold CAt dil
  fun_prop

theorem det_dil (hd : 0 < D) : (jac (dil D) x).det ≠ 0 :=
  jac_left_det (G := dil D⁻¹) reg_dil.diff1 reg_dil.diff1
    (Eventually.of_forall fun _ => inv_smul_smul₀ hd.ne' _)

theorem jac_dil_mv (v : X 3) : (jac (dil D) x).mv v = D • v := by
  rw [jac_mv]
  change fderiv ℝ (D • ContinuousLinearMap.id ℝ (X 3)) x v = _
  rw [ContinuousLinearMap.fderiv]
  rfl

theorem pull_dil (f : X 3 → Mat 3) :
    pullMetric (dil D) f x = D^2 • f (D • x) := by
  apply Mat.ext_bil
  intro u v
  rw [pullMetric, Mat.pull_bil, jac_dil_mv, jac_dil_mv, Mat.bil_smul_left,
    Mat.bil_smul_right, Mat.smul_bil, smul_smul, sq]
  rfl

theorem rescale_eq (hd : 0 < D) (d : Data) :
    rescaleData D d = (d.pull (dil D)).scale D⁻¹ := by
  apply CData.ext_eval
  intro x
  rw [CData.eval_scale]
  change (_, _) = ((D⁻¹)^2 • pullMetric (dil D) d.1 x, D⁻¹ • pullMetric (dil D) d.2 x)
  rw [pull_dil, pull_dil, inv_pow, inv_smul_smul₀ (by positivity),
    sq, mul_smul, inv_smul_smul₀ hd.ne']
  rfl

theorem rescale_pull (hd : 0 < D) (d : Data) {F : X 3 → X 3}
    (hF : DifferentiableAt ℝ F (D • x)) :
    (rescaleData D (d.pull F)).eval x =
      ((rescaleData D d).pull (dil_chart D F)).eval x := by
  have hs : DifferentiableAt ℝ (dil_chart D F) x :=
    (reg_dil (D := D⁻¹)).diff1.comp x
      (hF.comp x (reg_dil (D := D)).diff1)
  rw [rescale_eq hd, rescale_eq hd, CData.pull_scale]
  apply CData.eval_scale_congr
  rw [← d.pull_comp (reg_dil (D := D)).diff1 hF, ← d.pull_comp hs reg_dil.diff1]
  have he : dil D ∘ dil_chart D F = F ∘ dil D :=
    funext fun _ => smul_inv_smul₀ hd.ne' _
  rw [he]

theorem slice_scaled (hd : 0 < D) {g : Ten} {t : ℝ}
    (hg : TemporalAt 1 g (X.cons t (D • x))) :
    (slice (scaled D g) t).eval x = (rescaleData D (slice g t)).eval x := by
  rw [slice, scaled, ← inv_pow, induced_scale (inv_pos.mpr hd), rescale_eq hd]
  apply CData.eval_scale_congr
  change (slice (pullMetric (zoom D) g) t).eval x = _
  exact slice_relabel (Eventually.of_forall (zoom_cons D t)) hg reg_zoom
    (zoom_timely hd) reg_dil (det_dil hd)

theorem rescale_congr {a b : Data} (he : a.eval =ᶠ[𝓝 (D • x)] b.eval) :
    (rescaleData D a).eval =ᶠ[𝓝 x] (rescaleData D b).eval :=
  ((reg_dil (D := D)).diff1.continuousAt.eventually he).mono fun _ h =>
    congrArg (shrinkData D) h

end

/-! ### Changing zoom by comparable factors -/

section
variable {k : ℕ} {D ε : ℋ ℝ} {r : ℝ}
  {p q : ℋ (X 4)} {g h : ℋ Ten}

theorem twin_scale (hd : Cv D r) (hr : 0 < r) (hp : Close ε p q)
    (hg : Twin k ε g h (zoom D p) (zoom D q)) :
    Twin k ε (scaled D g) (scaled D h) p q :=
  (Twin.const (Close.refl ((hd.pow 2).inv₀ (by positivity)))).smul
    (hg.pull_metric (Twin.zoom_const hd hp))

theorem ob_scale {p₀ : X 4} (hd : Cv D r) (hr : 0 < r) (hp : Cv p p₀)
    (hg : OB k g (zoom D p) 1) :
    OB k (scaled D g) p 1 :=
  (twin_scale hd hr (Close.refl hp) (hg.refl (ε := 1))).ob

theorem twin_dil {x y : ℋ (X 3)} (hd : Cv D r) (hx : Close ε x y) :
    Twin k ε (dil D) (dil D) x y :=
  (Twin.const (Close.refl hd)).smul (Twin.id hx)

theorem twin_rescale {x y : ℋ (X 3)} {a b : ℋ Data}
    (hd : Cv D r) (hx : Close ε x y)
    (ha : Twin k ε a.eval b.eval (D • x) (D • y)) :
    Twin k ε (rescaleData D a).eval (rescaleData D b).eval x y := by
  have f := ha.comp (twin_dil hd hx)
  exact f.fst.prod ((Twin.const (Close.refl hd)).smul f.snd)

theorem Z_apply (d : ℝ) (i j) : Z d i j = zoom d (axis (X 4) j) i :=
  (Mat.mv_axis_apply ..).symm.trans (congrFun (Z_mv ..) i)

theorem cv_Z (hd : Cv D r) : Cv (Z D) (Z r) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [Z_apply]
  exact tendsto_pi_nhds.mp (cv_zoom hd cv_const) i

theorem cv_shrink (hd : Cv D r) (hr : 0 < r)
    {A : ℋ (Mat 4)} {a : Mat 4} (ha : Cv A a) :
    Cv (shrink D A) (shrink r a) :=
  ((hd.pow 2).inv₀ (by positivity)).smul
    ((cv_pair ha (cv_Z hd)).post Mat.smooth_pull.continuous.continuousAt)

theorem Stable.scale (hd : Cv D r) (hr : 0 < r)
    (hs : Stable (g (zoom D p))) :
    Stable (scaled D g p) := by
  obtain ⟨a, cv, ht⟩ := hs
  simp only [scaled_eq]
  exact ⟨_, cv_shrink hd hr cv, shrink_temporal hr ht⟩

end

end Mid
end

/-!
## Capping the reference
-/

section
namespace Mid

open Set Filter Topology
open Cyl (rad)

/-! ### Cutoffs -/

open SmoothStep

variable {k : ℕ∞}

theorem reg_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {a b : ℝ} (hf : CAt k f x) :
    CAt k (fun y => step a b (f y)) x :=
  (step_contDiff a b).contDiffAt.comp x hf

theorem cont_rad : Continuous rad :=
  continuous_len.comp (X.tailL 3).continuous

theorem reg_len {x : X 3} (hx : 0 < len x) : CAt k len x :=
  contDiffAt_len (len_pos.mp hx)

theorem reg_rad {p : X 4} (hp : 0 < rad p) : CAt k rad p :=
  (reg_len hp).chain (X.tailL 3).contDiff.contDiffAt

theorem reg_step_len {a b : ℝ} (ha : 0 < a) (hb : a < b) {x : X 3} :
    CAt k (fun y => step a b (len y)) x := by
  rcases lt_or_ge (len x) a with h | h
  · exact CAt.congr (contDiffAt_const (c := 0))
      ((continuous_len.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hy => step_zero hb hy.le)
  · exact reg_step (reg_len (ha.trans_le h))

theorem reg_step_rad {a b : ℝ} (ha : 0 < a) (hb : a < b) {p : X 4} :
    CAt k (fun y => step a b (rad y)) p :=
  (reg_step_len ha hb).chain (X.tailL 3).contDiff.contDiffAt

/-! ### Reference cap -/

variable {B : RefBox}

theorem time_open : IsOpen B.time := isOpen_Ioo

theorem time_zero (hb : B.Valid) : 0 ∈ B.time :=
  ⟨neg_neg_of_pos hb.small.1, add_pos one_pos hb.small.1⟩

theorem time_nhds {p : X 4} (hp : p 0 ∈ B.time) :
    ∀ᶠ q in 𝓝 p, q 0 ∈ B.time :=
  (continuous_apply 0).continuousAt (time_open.mem_nhds hp)

theorem domain_nhds {p : X 4} (hp : p ∈ B.domain) :
    ∀ᶠ q in 𝓝 p, q ∈ B.domain :=
  (time_nhds hp.1).and (cont_rad.continuousAt.eventually (lt_mem_nhds hp.2))

theorem ref_temporalAt (hb : B.Valid) {p : X 4} (hp : p ∈ B.domain) :
    TemporalAt 1020 B.g p :=
  ⟨hb.smooth p hp, (domain_nhds hp).mono hb.temporal⟩

private def fill (B : RefBox) (p : X 4) :=
  damp (step (1-3*B.a/4) (1-B.a/2) (rad p)) (B.g p)

theorem damp_at {G : Ten} {p : X 4} {χ : X 4 → ℝ}
    (hg : TemporalAt k G p) (hc : CAt k χ p) (hm : ∀ q, χ q ∈ Icc (0 : ℝ) 1) :
    TemporalAt k (fun q => damp (χ q) (G q)) p where
  smooth := CAt.chain (x := p) (f := fun z => (χ z, G z))
    ((reg_damp hg.temporal).lower le_top) (hc.prodMk hg.smooth)
  eventually_temporal := hg.eventually_temporal.mono fun q h => damp_temporal (hm q) h

theorem mink_at {p : X 4} :
    TemporalAt k (fun _ => mink 3) p :=
  ⟨contDiffAt_const, Eventually.of_forall fun _ => temporal_mink 3⟩

private theorem fill_metric (hb : B.Valid) {p : X 4} (hp : p 0 ∈ B.time) :
    TemporalAt 1000 (fill B) p := by
  obtain ⟨lo, hi⟩ := hb.small
  have hh : 1 - 3*B.a/4 < 1-B.a/2 := by linarith only [lo]
  rcases lt_or_ge (rad p) (1 - 3*B.a/4) with hr | hr
  · apply mink_at.congr
    filter_upwards [cont_rad.continuousAt.eventually (gt_mem_nhds hr)] with q hq
    rw [fill, step_zero hh hq.le, damp_zero]
  · have m := ref_temporalAt hb (p := p) ⟨hp, by linarith only [lo, hr]⟩
    exact damp_at (m.of_le (by decide)) (reg_step_rad (by linarith only [hi]) hh)
      (fun _ => step_mem ..)

private theorem fill_agree (hb : B.Valid) {p : X 4}
    (hp : p 0 ∈ B.time) (hr : 1 - B.a/2 < rad p) :
    fill B =ᶠ[𝓝 p] B.g := by
  have lo := hb.small.1
  have hh : 1 - 3*B.a/4 < 1-B.a/2 := by linarith only [lo]
  have hp' : p ∈ B.domain := ⟨hp, by linarith only [hr, lo]⟩
  filter_upwards [cont_rad.continuousAt.eventually (lt_mem_nhds hr), domain_nhds hp']
    with q hq mem
  rw [fill, step_one hh hq.le, damp_one (hb.temporal q mem)]

/-- Cap on the inside to get a regular spacetime metric on the full
time slab (not vacuum there). -/
theorem exists_base (hb : B.Valid) : ∃ β, Base B β := by
  refine ⟨fill B, fun _ => fill_metric hb, fun _ => fill_agree hb, ?_⟩
  intro D p p₀ hd hp ht
  cases hd with
  | @compact r cv pos =>
    have m := fill_metric hb (p := zoom r p₀) ht
    exact ⟨ob_scale cv pos hp (ob_fixed (cv_zoom cv hp) m.smooth),
      Stable.scale cv pos ⟨_, (cv_zoom cv hp).post m.smooth.continuousAt, m.temporal⟩⟩
  | tail top pos =>
    obtain ⟨bounds, stable⟩ := hb.tail D top p p₀ hp ht pos
    have he : Ev (scaled D (fill B) =ᶠ[𝓝 p] scaled D B.g) := by
      evt [hp.ev (time_nhds ht), (unzoom_tail top hp pos).ev
        (eventually_gt_atTop (1 - B.a/2))] with ht hr
      exact scaled_congr (fill_agree hb ht hr)
    exact ⟨(((bounds.refl (ε := 1)).congr_left he).lower (by decide)).ob,
      Stable.congr stable (he.mono fun h => h.self_of_nhds.symm)⟩

/-! ### Consequences -/

namespace Base

variable {β : Ten}

theorem vacuum (h : Base B β) (hb : B.Valid) {p : X 4}
    (ht : p 0 ∈ B.time) (hr : 1 ≤ rad p) :
    ric β p = 0 := by
  have ha := hb.small.1
  rw [ric_congr (h.agree p ht (by linarith only [ha, hr]))]
  exact hb.vacuum p ⟨ht, by linarith only [ha, hr]⟩ hr

theorem zero (h : Base B β) (hb : B.Valid) {p : X 4}
    (ht : p 0 ∈ B.time) (hr : 1 < rad p) :
    ein β =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [time_nhds ht, cont_rad.continuousAt.eventually (lt_mem_nhds hr)] with q ht hr
  simp [ein, scal, h.vacuum hb ht hr.le, Mat.trace]

theorem slice_ob (h : Base B β) (hb : B.Valid)
    {x : ℋ (X 3)} {x₀ : X 3} (hx : Cv x x₀) :
    OB 999 (slice β 0).eval x 1 := by
  have hp := cv_cons (t := 0) cv_const hx
  have m := h.metric (X.cons 0 x₀) (time_zero hb)
  exact (((ob_fixed hp m.smooth).refl (ε := 1)).on_slice
    ⟨_, hp.post m.smooth.continuousAt, m.temporal⟩ (Close.refl hx)).ob

theorem stress_ob (h : Base B β)
    {p : ℋ (X 4)} {p₀ : X 4} (hp : Cv p p₀) (ht : p₀ 0 ∈ B.time) :
    OB 998 (ein β) p 1 := by
  have m := h.metric p₀ ht
  exact (((ob_fixed hp m.smooth).refl (ε := 1)).einstein
    (hp.post m.smooth.continuousAt) m.temporal.lorentz.det).ob

theorem slice_agree (h : Base B β) (hb : B.Valid) {x : X 3} (hr : 1 < len x) :
    (slice β 0).eval =ᶠ[𝓝 x] (slice B.g 0).eval := by
  filter_upwards [continuous_len.continuousAt.eventually (lt_mem_nhds hr)] with y hy
  apply slice_congr
  refine h.agree _ (time_zero hb) ?_
  rw [Cyl.rad, X.tail_cons]
  exact lt_trans (sub_lt_self _ (half_pos hb.small.1)) hy

theorem slice_zoom (h : Base B β) (hb : B.Valid) {D : ℝ} (hd : 0 < D) :
    (slice (scaled D β) 0).eval = (rescaleData D (slice β 0)).eval :=
  funext fun _ => slice_scaled hd ((h.metric _ (time_zero hb)).of_le (by decide))

end Base

/-! ### Some utilities on data -/

def datum (f : X 3 → Mat 3 × Mat 3) : Data :=
  (fun x => (f x).1, fun x => (f x).2)

theorem datum_eval (f : X 3 → Mat 3 × Mat 3) : (datum f).eval = f := rfl

variable {a b : Data} {x : X 3}

theorem data_fst (he : a.eval =ᶠ[𝓝 x] b.eval) :
    a.1 =ᶠ[𝓝 x] b.1 :=
  he.mono fun _ h => congrArg Prod.fst h

theorem data_snd (he : a.eval =ᶠ[𝓝 x] b.eval) :
    a.2 =ᶠ[𝓝 x] b.2 :=
  he.mono fun _ h => congrArg Prod.snd h

theorem GoodDataAt.congr (h : GoodDataAt a x) (he : b.eval x = a.eval x) :
    GoodDataAt b x := by
  change (b.eval x).1.PosDef ∧ (b.eval x).2.Symm
  rwa [he]

theorem constraints_germ (h : ConstraintsAt 0 a.1 a.2 x)
    (he : b.eval =ᶠ[𝓝 x] a.eval) :
    ConstraintsAt 0 b.1 b.2 x :=
  (constraints_congr (data_fst he) (data_snd he)).mpr h

theorem GoodDataAt.mix {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (ha : GoodDataAt a x) (hb : GoodDataAt b x)
    {d : Data} (he : d.eval x = b.eval x + c • (a.eval x - b.eval x)) :
    GoodDataAt d x := by
  change (d.eval x).1.PosDef ∧ (d.eval x).2.Symm
  rw [he]
  exact ⟨Mat.convex_posDef.add_smul_sub_mem hb.1 ha.1 hc, hb.2.add ((ha.2.sub hb.2).smul _)⟩

end Mid
end

/-!
## Local inverses; radial inverse through an edge
-/

namespace Mid

open Set Filter Topology
open Cyl (rad)

/-! ### Local inverses -/

/-- Pair of mutually inverse germs, at x and f x. -/
structure Opp {d : ℕ} (k : ℕ∞) (f g : X d → X d) (x : X d) : Prop where
  reg : CAt k f x
  back : CAt k g (f x)
  left : g ∘ f =ᶠ[𝓝 x] id
  right : f ∘ g =ᶠ[𝓝 (f x)] id

namespace Opp

variable {d : ℕ} {k : ℕ∞} {f g : X d → X d} {x : X d}

theorem eq (h : Opp k f g x) : g (f x) = x := h.left.self_of_nhds

theorem lower (h : Opp k f g x) {l : ℕ∞} (hl : l ≤ k) : Opp l f g x :=
  ⟨h.reg.lower hl, h.back.lower hl, h.left, h.right⟩

theorem symm (h : Opp k f g x) : Opp k g f (f x) :=
  ⟨h.back, by rw [h.eq]; exact h.reg, h.right, by rw [h.eq]; exact h.left⟩

theorem det (h : Opp k f g x) (hk : 1 ≤ k) : (jac f x).det ≠ 0 :=
  jac_left_det (h.back.diff hk) (h.reg.diff hk) h.left

theorem comp {e v : X d → X d}
    (h : Opp k e v (f x)) (h' : Opp k f g x) :
    Opp k (e ∘ f) (g ∘ v) x := by
  have ht : Tendsto v (𝓝 (e (f x))) (𝓝 (f x)) :=
    by simpa only [h.eq] using h.back.continuousAt.tendsto
  have hb : CAt k g (v (e (f x))) := by rw [h.eq]; exact h'.back
  refine ⟨h.reg.comp x h'.reg, hb.comp _ h.back, ?_, ?_⟩
  · filter_upwards [h'.reg.continuousAt.eventually h.left, h'.left] with z hv hg
    exact (congrArg g hv).trans hg
  · filter_upwards [ht.eventually h'.right, h.right] with z hg hv
    exact (congrArg e hg).trans hv

theorem around (h : Opp k f g x) (hk : k ≠ ⊤) :
    ∀ᶠ y in 𝓝 x, Opp k f g y := by
  filter_upwards [h.reg.ev hk, h.left.eventuallyEq_nhds,
    h.reg.continuousAt.eventually ((h.back.ev hk).and h.right.eventuallyEq_nhds)]
    with _ hf hl hg
  exact ⟨hf, hg.1, hl, hg.2⟩

theorem of_left (hk : 1 ≤ k) (hf : CAt k f x) (hd : (jac f x).det ≠ 0)
    (he : g ∘ f =ᶠ[𝓝 x] id) :
    Opp k f g x := by
  obtain ⟨hm, reg, -⟩ := hf.inverse_facts hk (jac_det_ne_iff.mp hd)
  refine ⟨hf, reg g he, he, ?_⟩
  rw [← hm]
  exact eventually_map.mpr (he.mono fun _ h => congrArg f h)

theorem of_inj (hk : 1 ≤ k) (hf : CAt k f x) (hd : (jac f x).det ≠ 0)
    {s : Set (X d)} (hs : s ∈ 𝓝 x) (hi : InjOn f s) :
    Opp k f (Function.invFunOn f s) x := by
  apply of_left hk hf hd
  filter_upwards [hs] with _ hy using hi.leftInvOn_invFunOn hy

end Opp

/-! ### Stamps (radial diffeomorphisms of exterior regions)

The inverse must be a smooth germ even at the edge. We select as
univalent branch the radii beyond which w is positive, regular,
and increasing.
-/

open RefBox (mark)

structure Rim (b : X 3 → ℝ) : Prop where
  pos {θ} : len θ = 1 → 0 < b θ
  cont {θ} : len θ = 1 → ContinuousAt b θ

theorem rim_const {r : ℝ} (hr : 0 < r) : Rim (fun _ => r) :=
  ⟨fun _ => hr, fun _ => continuousAt_const⟩

def beyond (b : X 3 → ℝ) : Set (X 3) :=
  {z | 0 < len z ∧ b (ang z) ≤ len z}

structure Rises (w : X 3 → ℝ) (z : X 3) : Prop where
  reg : CAt 950 w z
  pos : 0 < fderiv ℝ w z (ang z)

/-- Certifies that `mark w` maps the (closed) exterior of the rim b
diffeomorphically to that of c. -/
structure Stamp (w b c : X 3 → ℝ) : Prop where
  source : Rim b
  target : Rim c
  rises {z} : z ∈ beyond b → Rises w z
  edge {θ} : len θ = 1 → w (b θ • θ) = c θ
  top {θ} : len θ = 1 → Tendsto (fun r : ℝ => w (r • θ)) atTop atTop

def bright (w : X 3 → ℝ) : Set (X 3) :=
  {z | 0 < len z ∧ 0 < w z ∧ ∀ r ≥ len z, Rises w (r • ang z)}

def unmark (w : X 3 → ℝ) := Function.invFunOn (mark w) (bright w)

variable {w b c : X 3 → ℝ} {z θ : X 3} {r : ℝ}

theorem unit_ang (hz : 0 < len z) : len (ang z) = 1 :=
  len_ang (len_pos.mp hz)

theorem len_ray (hθ : len θ = 1) (hr : 0 < r) : len (r • θ) = r := by
  rw [len_smul, hθ, mul_one, abs_of_pos hr]

theorem ang_ray (hθ : len θ = 1) (hr : 0 < r) : ang (r • θ) = θ := by
  rw [ang_smul hr, ang_of_mem hθ]

theorem len_mark (hz : 0 < len z) (hw : 0 < w z) : len (mark w z) = w z :=
  len_ray (unit_ang hz) hw

theorem ang_mark (hz : 0 < len z) (hw : 0 < w z) : ang (mark w z) = ang z :=
  ang_ray (unit_ang hz) hw

theorem mark_mono (hθ : len θ = 1) (hr : 0 < r)
    (h : ∀ s ≥ r, Rises w (s • θ)) :
    StrictMonoOn (fun s => w (s • θ)) (Ici r) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · intro s hs
    exact ((h s hs).reg.continuousAt.comp (f := fun s => s • θ)
      (continuousAt_id.smul continuousAt_const)).continuousWithinAt
  · intro s hs
    have hp := h s (interior_subset hs)
    have d : HasDerivAt (fun s : ℝ => s • θ) θ s := by
      simpa using (hasDerivAt_id' s).smul_const θ
    have de := ((hp.reg.diff (by decide)).hasFDerivAt.comp_hasDerivAt s d).deriv
    change deriv (fun s => w (s • θ)) _ = _ at de
    rw [de]
    simpa only [ang_ray hθ (hr.trans_le (interior_subset hs))] using hp.pos

private theorem bright_le {y : X 3} (hz : z ∈ bright w) (hy : y ∈ bright w)
    (he : mark w z = mark w y) (hl : len z ≤ len y) : z = y := by
  have ha : ang z = ang y := by rw [← ang_mark hz.1 hz.2.1, he, ang_mark hy.1 hy.2.1]
  have hm : len z = len y := by
    apply (mark_mono (unit_ang hz.1) hz.1 hz.2.2).injOn self_mem_Ici hl
    change w (_ • _) = w (_ • _)
    rw [len_smul_ang, ha, len_smul_ang, ← len_mark hz.1 hz.2.1, he, len_mark hy.1 hy.2.1]
  exact (len_smul_ang z).symm.trans (by rw [hm, ha, len_smul_ang])

theorem bright_inj : InjOn (mark w) (bright w) := by
  intro z hz y hy he
  rcases le_total (len z) (len y) with h | h
  · exact bright_le hz hy he h
  · exact (bright_le hy hz he.symm h).symm

theorem Rises.around (h : Rises w z) (hz : 0 < len z) :
    ∀ᶠ y in 𝓝 z, Rises w y := by
  have hc : ContinuousAt (fun y => fderiv ℝ w y (ang y)) z :=
    (h.reg.continuousAt_fderiv (by decide)).clm_apply
      (continuousAt_ang (len_pos.mp hz))
  filter_upwards [h.reg.ev (by decide), hc.eventually (lt_mem_nhds h.pos)]
    with _ hw hp using ⟨hw, hp⟩

private theorem mark_ker (hr : CAt 1 w z) (hw : 0 < w z) (h0 : z ≠ 0)
    (hs : 0 < fderiv ℝ w z (ang z))
    (v : X 3) (hv : fderiv ℝ (mark w) z v = 0) : v = 0 := by
  have hz := len_pos.mpr h0
  unfold mark at hv
  rw [fderiv_fun_smul hr.diff1 (differentiableAt_ang h0)] at hv
  change w z • fderiv ℝ ang z v + fderiv ℝ w z v • ang z = 0 at hv
  rw [fderiv_ang h0] at hv
  have hd : fderiv ℝ w z v = 0 := by
    simpa only [dotProduct_add, dotProduct_smul, dot_tanPart (ang_mem h0),
      dot_of_mem_shell (ang_mem h0), mul_zero, zero_add, dotProduct_zero, smul_eq_mul,
      mul_one] using congrArg (dotProduct (ang z)) hv
  rw [hd, zero_smul, add_zero, smul_eq_zero_iff_right hw.ne',
    smul_eq_zero_iff_right (inv_ne_zero hz.ne'), tanPart, sub_eq_zero] at hv
  rw [hv, map_smul, smul_eq_mul, mul_eq_zero_iff_right hs.ne'] at hd
  rw [hv, hd, zero_smul]

theorem mark_det (hr : CAt 1 w z) (hp : 0 < w z) (hz : z ≠ 0)
    (hs : 0 < fderiv ℝ w z (ang z)) :
    (jac (mark w) z).det ≠ 0 := by
  apply Mat.det_ne_iff.mpr
  intro v u he
  rw [jac_mv, jac_mv] at he
  exact sub_eq_zero.mp (mark_ker hr hp hz hs (v-u) (by rw [map_sub, he, sub_self]))

theorem Rises.det (h : Rises w z) (hz : 0 < len z) (hw : 0 < w z) :
    (jac (mark w) z).det ≠ 0 :=
  mark_det (h.reg.lower (by decide)) hw (len_pos.mp hz) h.pos

theorem Rim.mem (h : Rim b) (hθ : len θ = 1) (hr : b θ ≤ r) :
    r • θ ∈ beyond b := by
  have hp := (h.pos hθ).trans_le hr
  constructor
  · rwa [len_ray hθ hp]
  · rwa [len_ray hθ hp, ang_ray hθ hp]

namespace Stamp

variable (h : Stamp w b c)
include h

theorem mono (hθ : len θ = 1) :
    StrictMonoOn (fun r : ℝ => w (r • θ)) (Ici (b θ)) :=
  mark_mono hθ (h.source.pos hθ) fun _ hr => h.rises (h.source.mem hθ hr)

theorem lower (hz : z ∈ beyond b) : c (ang z) ≤ w z := by
  have hu := unit_ang hz.1
  have hm := (h.mono hu).monotoneOn self_mem_Ici hz.2 hz.2
  simpa only [len_smul_ang, h.edge hu] using hm

theorem pos (hz : z ∈ beyond b) : 0 < w z :=
  (h.target.pos (unit_ang hz.1)).trans_le (h.lower hz)

/-- The univalent branch covers a neighborhood even at edge points.
Indeed the radial derivative is positive locally, and this extends all
the way out from nearby points since the source rim is continuous. -/
theorem around (hz : z ∈ beyond b) : bright w ∈ 𝓝 z := by
  refine eventually_of_follows (p := fun y => y ∈ bright w) fun y (hy : Cv y z) => ?_
  have hr := h.rises hz
  have ha : Cv (ang y) (ang z) := hy.post (continuousAt_ang (len_pos.mp hz.1))
  have hb := ha.post (h.source.cont (unit_ang hz.1))
  have hp : Ev (0 < len y) := (cv_len hy).ev (lt_mem_nhds hz.1)
  refine Ev.and_iff.mpr ⟨hp, Ev.and_iff.mpr ⟨
    (hy.post hr.reg.continuousAt).ev (lt_mem_nhds (h.pos hz)),
    Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hlo => ?_⟩⟩
  by_cases he : Ev (b (ang y) ≤ r)
  · evt [hp, he]
    exact h.rises (h.source.mem (unit_ang hp) he)
  have hm : Cv (max (len y) (b (ang y))) (len z) := by
    simpa only [max_eq_left hz.2] using (cv_len hy).max hb
  have hu : Ev (r ≤ max (len y) (b (ang y))) :=
    (Ev.not_iff.mpr he).mono fun h => le_max_of_le_right (le_of_not_ge h)
  have hc : Cv r (len z) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (cv_len hy) hm hlo hu
  have hw : Cv (r • ang y) z := by simpa only [len_smul_ang] using hc.smul ha
  exact hw.ev (hr.around hz.1)

theorem opp (hz : z ∈ beyond b) :
    Opp 950 (mark w) (unmark w) z :=
  Opp.of_inj (by decide)
    ((h.rises hz).reg.smul (contDiffAt_ang (len_pos.mp hz.1)))
    ((h.rises hz).det hz.1 (h.pos hz))
    (h.around hz) bright_inj

theorem maps (hz : z ∈ beyond b) : mark w z ∈ beyond c :=
  h.target.mem (unit_ang hz.1) (h.lower hz)

theorem edge_to (hz : z ∈ beyond b) :
    c (ang (mark w z)) = len (mark w z) ↔ b (ang z) = len z := by
  rw [ang_mark hz.1 (h.pos hz), len_mark hz.1 (h.pos hz)]
  have hu := unit_ang hz.1
  rw [← h.edge hu]
  conv_lhs => rhs; rw [← len_smul_ang z]
  exact (h.mono hu).injOn.eq_iff self_mem_Ici hz.2

theorem hit (hθ : len θ = 1) (hr : c θ ≤ r) :
    ∃ z ∈ beyond b, mark w z = r • θ := by
  obtain ⟨s, hs, ht⟩ := ((eventually_ge_atTop (b θ)).and
    ((h.top hθ).eventually (eventually_ge_atTop r))).exists
  have hc : ContinuousOn (fun t : ℝ => w (t • θ)) (Icc (b θ) s) := by
    intro t ht
    exact ((h.rises (h.source.mem hθ ht.1)).reg.continuousAt.comp
      (f := fun t => t • θ) (continuousAt_id.smul continuousAt_const)).continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hs hc
    (show r ∈ _ from ⟨(h.edge hθ).le.trans hr, ht⟩)
  change w _ = _ at he
  exact ⟨_, h.source.mem hθ ht.1,
    by rw [mark, he, ang_ray hθ ((h.source.pos hθ).trans_le ht.1)]⟩

variable {x : X 3}

theorem onto (hx : x ∈ beyond c) :
    ∃ z ∈ beyond b, mark w z = x := by
  simpa only [len_smul_ang] using h.hit (unit_ang hx.1) hx.2

theorem back (hx : x ∈ beyond c) : unmark w x ∈ beyond b := by
  obtain ⟨z, hz, rfl⟩ := h.onto hx
  rwa [(h.opp hz).eq]

theorem inv (hx : x ∈ beyond c) :
    Opp 950 (unmark w) (mark w) x := by
  obtain ⟨z, hz, rfl⟩ := h.onto hx
  exact (h.opp hz).symm

theorem edge_back (hx : x ∈ beyond c) :
    b (ang (unmark w x)) = len (unmark w x) ↔ c (ang x) = len x := by
  rw [← h.edge_to (h.back hx), (h.inv hx).eq]

end Stamp

/-! ### Quantitative inverse germs -/

section
variable {d k : ℕ} {ε : ℋ ℝ} {x y : ℋ (X d)} {f g a a' : ℋ (X d → X d)}

theorem twin_opp (hf : Ev (Opp k f a x)) (hg : Ev (Opp k g a' y))
    (ha : Twin k ε a a' (f x) (g y)) (hb : Close ε x y) (hv : Close ε (f x) (g y))
    {p : X d →L[ℝ] X d} (hp : Cv (fderiv ℝ a' (g y)) p) (hi : p.IsInvertible) :
    Twin k ε f g x y :=
  Twin.lift ha (Twin.id hb)
    (hf.mono fun h => h.reg) (hg.mono fun h => h.reg)
    (hf.mono fun h => h.left) (hg.mono fun h => h.left) hv hp hi

/-- If a germ a converges to the identity (locally in jets), and f is
its inverse about the nearby points, then f stays bounded in jets too. -/
theorem opposite_identity (hk : 1 ≤ (k : ℕ∞)) {x₀ : X d}
    (ha : ∀ z : ℋ (X d), Cv z x₀ → CvJet k a z id x₀)
    (hf : ∀ z : ℋ (X d), Cv z x₀ → Ev (Opp k a f z))
    (hx : Cv x x₀) :
    Cv (f x) x₀ ∧ OB k f x 1 := by
  obtain ⟨z, hz, he⟩ := CvJet.exists_cv_preimage (fun z hz => (ha z hz).lower hk)
    (by rw [fderiv_id]; exact Function.surjective_id) hx
  have hv : Cv (f x) x₀ := hz.congr_ev (by
    evt [he, hf z hz] with he ho
    rw [← he, ho.eq])

  have ho : Ev (Opp k f a x) := by
    evt [he, hf z hz] with he ho
    rw [← he]; exact ho.symm
  have hc := ha _ hv
  exact ⟨hv, (twin_opp ho ho (OB.refl hc.sym (ε := 1))
    (.refl hx) (.refl hv) (hc.fderiv_cv hk)
    (by rw [fderiv_id]; exact ⟨.refl ℝ _, rfl⟩)).ob⟩

end

section
variable {k : ℕ∞} {d : ℝ} {x : X 3} {f g : X 3 → X 3}

theorem dil_opp (hd : 0 < d) : Opp k (dil d) (dil d⁻¹) x :=
  ⟨reg_dil, reg_dil,
    Eventually.of_forall fun _ => inv_smul_smul₀ hd.ne' _,
    Eventually.of_forall fun _ => smul_inv_smul₀ hd.ne' _⟩

theorem Opp.dilate (h : Opp k f g (d • x)) (hd : 0 < d) :
    Opp k (dil_chart d f) (dil_chart d g) x := by
  have hi (y : X 3) : Opp k (dil d⁻¹) (dil d) y := by
    simpa only [inv_inv] using dil_opp (k := k) (x := y) (inv_pos.mpr hd)
  exact (hi _).comp (h.comp (dil_opp hd))

end

variable {D : ℋ ℝ} {x : ℋ (X 3)} {x₀ : X 3}

theorem Rim.large (h : Rim b) (hd : Follows D atTop) (hx : Cv x x₀)
    (hx₀ : 0 < len x₀) :
    Ev (D • x ∈ beyond b) := by
  have hl := unscale_tail hd hx hx₀
  have hc := (hx.post (continuousAt_ang (len_pos.mp hx₀))).post (h.cont (unit_ang hx₀))
  have m : b (ang x₀) < _ := lt_add_one _
  evt [hd.ev (eventually_gt_atTop 0), hc.ev (gt_mem_nhds m),
    hl.ev (eventually_ge_atTop (b (ang x₀) + 1)), hl.ev (eventually_gt_atTop 0)]
    with hd hc hh hp
  exact ⟨hp, by rw [ang_smul hd]; exact (le_of_lt hc).trans hh⟩

variable {E : EarlySlab}

theorem mark_tail (hw : RefBox.GoodMark E w)
    (hd : Follows D atTop) (hx : Cv x x₀) (hx₀ : 0 < len x₀) :
    CvJet 1020 (dil_chart D (mark w)) x id x₀ := by
  have hr := hw.tail D hd _ _ hx hx₀
  have ha : CvJet 1020 ang x ang x₀ :=
    .fixed (contDiffAt_ang (len_pos.mp hx₀)) hx
  apply (hr.smul ha).congr
  · evt [hd.ev (eventually_gt_atTop 0)] with hp
    exact Eventually.of_forall fun y => by
      rw [dil_chart, mark, ang_smul hp, smul_smul]
      change _ = (_ / D) • _
      rw [div_eq_inv_mul]
  · exact Eventually.of_forall fun _ => (len_smul_ang _).symm

theorem Stamp.tail (h : Stamp w b c) (hw : RefBox.GoodMark E w)
    (hd : Follows D atTop) (hx : Cv x x₀) (hx₀ : 0 < len x₀) :
    Cv (dil_chart D (unmark w) x) x₀ ∧ OB 950 (dil_chart D (unmark w)) x 1 := by
  refine opposite_identity (k := 950) (by decide)
    (fun _ hz => (mark_tail hw hd hz hx₀).lower (by decide))
    (fun z hz => ?_) hx
  evt [hd.ev (eventually_gt_atTop 0), h.source.large hd hz hx₀] with hp he
  exact (h.opp he).dilate hp

theorem mark_top (hw : RefBox.GoodMark E w) (hθ : len θ = 1) :
    Tendsto (fun r : ℝ => w (r • θ)) atTop atTop := by
  refine tendsto_of_follows fun r hr => ?_
  have hp : 0 < len θ := by rw [hθ]; exact one_pos
  have hv := (hw.tail r hr θ θ cv_const hp).val
  refine (hr.atTop_mul_pos hp hv).congr' ?_
  change Ev (r * (w (r • θ) / r) = w (r • θ))
  evt [hr.ev (eventually_gt_atTop 0)] with hr
  rw [mul_div_cancel₀ _ hr.ne']

end Mid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
