module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Furnace.Core.SingleDeckEstimates
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Staff.Primed.DeterminantPricingAndQuietInverse

/-!
# Vertical row and freezing

Geometry for core solve. `O` is the coolant (through the core it is
the inverse muted frame on flat labels). Only its last row matters
for the freezing test, since horizontal directions satisfy `Lag`.
We obtain:

* A cheap unscaled spatial derivative of that row, including in
  passive gaps. For horizontal derivatives this again uses the QC
  estimate. For vertical we use Piola together with determinant control.
* Relative control of row vector (`normal`) on core tiles.
  `focusJac` has that same row in its inverse thanks to horizontality
  of the static relabeling gauge. Hence control across `Step`.
  For vertical variation apply the first bullet.
* Hence take isotropic frozen bath with diffusion given by the
  squared norm of that row at a center (`roof`).

-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Furnace

open Filter Set _root_.MeasureTheory
open scoped ContDiff Topology FastNormed FastVector FastPacket

namespace Core
open Grid

variable {p : CostBounds} {c : Camera p} {f : Staff} {k : ℕ} {s s' : Slot} {a : ℝ}

lemma row_formula {x : R3} {y : R3 → R3} {O : R3 → Mat 3 3} {d : R3 → ℝ}
    (hy : ContDiffAt ℝ 2 y x) (ho : DifferentiableAt ℝ O x) (hd : DifferentiableAt ℝ d x)
    (pos : ∀ z, 0 < 1 + d z)
    (form : ∀ z, O z = (1 + d z)⁻¹ • adjug (fderiv ℝ y z))
    (j : Fin 3) :
    let Y z := O z (unitVec j)
    let C i z := mentry (O z) i j
    partialDeriv 2 (C 2) x =
      - ((1 + d x)⁻¹ * fderiv ℝ d x (Y x)) - (partialDeriv 0 (C 0) x + partialDeriv 1 (C 1) x) := by
  intro Y C
  have eq : (fun z => (1 + d z) • Y z) =
      fun z => adjug (jacobian y z) (unitVec j) := by
    funext z
    dsimp only [Y]
    rw [jacobian_eq_fderiv, form, smul_apply, smul_inv_smul₀ (pos z).ne']
  have dy : DifferentiableAt ℝ Y x := ho.clm_apply (differentiableAt_const _)
  have g : coordDivergence (fun z => (1 + d z) • Y z) x = 0 := by
    rw [eq]; exact piola_column hy j
  rw [coordDivergence_smul (hd.const_add 1) dy, advect_eq_fderiv, fderiv_const_add] at g
  have b : (1 + d x)⁻¹ * fderiv ℝ d x (Y x) + coordDivergence Y x = 0 := by
    linear_combination (1 + d x)⁻¹ * g - coordDivergence Y x * (inv_mul_cancel₀ (pos x).ne')
  have coord i : partialDeriv i Y x i = partialDeriv i (C i) x :=
    (partialDeriv_clm i (EuclideanSpace.proj i) dy).symm
  simp only [coordDivergence, Fin.sum_univ_three, coord] at b
  linarith

lemma hor {i} (hi : i ∈ slow) : (unitVec i : R3) 2 = 0 := by
  rw [unitVec_apply, ite_eq_right (Ne.symm hi)]

variable [p.Ready] (h : Task f c k s s' a)
include h

lemma lag (z) : Lag (rack c s z) slow where
  tap := by
    intro m l v B Q g hk i hi t β hr
    have b := g.bp t
    have f (y) := QC.horizontal h.ok.toFlatOk
      (d := c.lane z) (z := y) ((g.qc t).subset (subset_univ _) subset_rfl) (by omega)
      (B := B t) (by spend [b, hr]) (fun _ => (g.sharp t _).subset (subset_univ _)) (hor hi) β
    exact ((sharp_of_strips p.V_pos f).order (by omega)).weaken (by rw [norm_unitVec]; spend [b])

open Staff.Primed
local notation "O" => ice c f

lemma density (t b) :
    Sharp p k (fderiv ℝ (slice (defect c f.o t) b)) (p.a 885) := by
  have hk := h.low
  have local_cost : JetBoundOn 401 1 1 (fun x => (f.o.F t (x, b)).det - 1) (c.C 1000) (p.a 880) := by
    intro x hx
    by_cases hz : x ∈ c.A 0
    · exact (((h.woven.muted.trim.active t b x
        (.inl (h.ok.A.mono (by norm_num) hz))).order (by decide)).det3.sub (.const 1)).weaken
          (by rw [norm_one]; spend [])
    refine (((h.woven.flat_det t b x hx).order (by decide)).weaken (by spend [])).congr ?_
    filter_upwards [(h.ok.A.closed 0).isOpen_compl.mem_nhds hz] with y hy
    rw [h.slate.F.same_off t hy b b]
  have m := sealNest h.ok.C (r := 950) (s := 1000) (by constructor <;> norm_num) (by norm_num)
  exact ((m.gradSharp local_cost (by spend [])).order (by omega)).weaken (by spend [])

lemma row (j) : Mild p k (cells O 2 j) (p.a 887) := by
  intro l t b
  have hk := h.low
  let pack := h.ice_cheap.pack
  have g := pack.ultra t
  have cheap i d (hd : d ∈ slow) : Sharp p k (slice (dx d (cells O i j) t) b) (p.a 886) := by
    have e := g.horizontal h.ok.toFlatOk (by decide) (by spend []) (g.sharp p.V_pos) (hor hd) b
    exact cell_dx pack.good
      ((e.order (by omega)).weaken (by rw [norm_unitVec]; spend [])) i j
  by_cases hi : l ≠ 2
  · exact (cheap 2 l hi).weaken (by spend [])
  push Not at hi; subst l
  -- Piola
  have r := ((h.defect_thin.recip.pack.ultra t).sharp p.V_pos b).order (l := k) (by omega)
  have Y := ((g.sharp p.V_pos b).order (l := k) (by omega)).clm_apply (.const (unitVec j))
  refine ((((r.smul ((density h t b).clm_apply Y)).neg).sub
    ((cheap 0 0 (by simp [slow])).add (cheap 1 1 (by simp [slow])))).weaken ?_).congr
      (fun _ _ => .of_forall fun x => ?_)
  · rw [norm_unitVec]; spend []
  · exact row_formula
      (((smooth_slice_good h.slate.y.thin.good t b).of_le (by decide)).contDiffAt)
      (diff_slice pack.good t b x) (diff_slice h.defect_thin.pack.good t b x)
      (fun _ => lt_of_lt_of_le (by norm_num) (h.defect_thin.base t _)) (fun _ => rfl) j

lemma cell_good (j) : Good (cells O 2 j) :=
  h.ice_cheap.pack.good.map (mentryCLM ℝ 2 j)

def strut (c : Camera p) (f : Staff) (z : ℝ) : Sheet :=
  wt (fun _ => brace p z) (ice c f)

variable {z : ℝ}

omit h in
lemma hall_eq {x : World} (hx : x.1 ∈ hall c z) (t) : strut c f z t x = O t x := by
  rcases x with ⟨_, b⟩
  rw [strut, wt, brace_one (deck_mono (by norm_num) hx.2), one_smul]

lemma liner (z) : Liner f c (strut c f z) (lip c z) := by
  refine ⟨(h.ok.C.closed _).inter (deck_closed ..),
    inter_subset_left.trans (h.ok.C.mono (by norm_num)), ?_⟩
  intro t x hx
  have n := mem_interior_iff_mem_nhds.mp (h.ok.C.inner (j := 600)
    (by constructor <;> norm_num) (by norm_num) hx.1)
  filter_upwards [n, brace_around hx.2] with y hy hz
  rw [strut, wt, hz, one_smul]
  exact h.ice_eq t (h.ok.C.mono (by norm_num) hy)

lemma frame (z) : Bare (rack c s z) 361 (strut c f z) (p.a 894) := by
  let g := h.ice_cheap
  have sub : c.A 0 ⊆ s.wide c := h.ok.A_into_W (by norm_num) (by linarith [h.lo.1])
  exact (braced h le_rfl g.pack.good g.pack.cyclic
    (fun t => (wave_zero_iff _).mpr (g.quiet t)) (fun t => (g.pack.ultra t).order (by decide))
    (fun t => (g.zone t).mono sub) z).bare (fun _ => by spend [])

lemma mild (z j) : Mild p k (cells (strut c f z) 2 j) (p.a 894) := by
  have hk := h.low
  rw [show cells (strut c f z) 2 j = wt (fun _ => brace p z) (cells O 2 j) from
    funext₂ fun _ _ => mentry_smul ..]
  exact ((mask_brace (c := c) (s := s) z).order (by omega)).wrap (cell_good h j)
    (fun t b => cell_sharp
      ((((h.ice_cheap.pack.ultra t).sharp p.V_pos b).order (by omega)).weaken (by spend [])) 2 j)
    (row h j) (by spend [])

open Metric

/-! ## Relative freezing of vertical normal -/

def normal (W : Sheet) (t : ℝ) (x : World) := transp (W t x) (unitVec 2)

omit h [p.Ready] in
lemma normal_coord (W t x i) : normal W t x i = cells W 2 i t x := by
  rw [normal, transp_apply, dot_unitVec_left]; rfl

variable {x y : World}

lemma F_le (x t) : ‖f.o.F t x‖ ≤ p.a 889 :=
  ((h.thin h.slate.F).norm t x).trans (by spend [])

omit [p.Ready] in
lemma cancel (hx : x.1 ∈ c.C 600) (t) : O t x * f.o.F t x = 1 := by
  rw [h.ice_eq t (h.ok.C.mono (by norm_num) hx)]
  exact mat_inverse_mul (h.woven.muted.det_ne _ _ (h.ok.C.mono (by norm_num) hx))

lemma low (hx : x.1 ∈ c.C 600) (t) :
    (p.a 889.5)⁻¹ ≤ ‖normal O t x‖^2 := by
  simpa [energy, normal] using square_low (cancel h hx t) (F_le h x t) (unitVec 2)

lemma low' (hx : x.1 ∈ c.C 600) (t) :
    (p.a 890)⁻¹ ≤ ‖normal O t x‖ := by
  spend [low h hx t]

lemma focus (hx : x.1 ∈ c.C 600) (t) :
    (f.focusJac t x).det ≠ 0 ∧ transp (f.focusJac t x) (normal O t x) = unitVec 2 := by
  let A := 1 + jac (f.u t) x
  have ha : A.det ≠ 0 := by
    have near : |A.det - 1| ≤ (p.a 701)⁻¹ :=
      (h.static t (x := x) (h.ok.C.mono (by norm_num) hx)).det
    linarith [abs_le.mp near, show (p.a 701)⁻¹ < 1 by spend []]
  have both : A * (O t x * f.focusJac t x) = 1 := by
    change A * (O t x * (f.o.F t x * A.inverse)) = _
    rw [← mul_assoc (O t x), cancel h hx, one_mul, mat_mul_inverse ha]
  constructor
  · have d := congrArg ContinuousLinearMap.det both
    rw [mat_det_mul, mat_det_mul] at d
    intro e; simp [e] at d
  have fix : transp A (unitVec 2) = unitVec 2 := by
    ext i
    rw [transp_apply, dot_unitVec_left]
    let G := slice (f.u t) x.2
    let L : R3 →L[ℝ] ℝ := EuclideanSpace.proj 2
    have z : (jac (f.u t) x) (unitVec i) 2 = 0 := by
      have e : (fun y => L (G y)) = 0 := funext fun y => h.slate.u_horizontal t (y, x.2)
      have hd : DifferentiableAt ℝ G x.1 :=
        (smooth_slice (h.slate.u_wide t 0).smooth _).differentiable (by simp) _
      change L (partialDeriv i G x.1) = 0
      rw [← partialDeriv_clm i L hd, e]
      simp
    simp [A, z, unitVec_apply, eq_comm]
  rw [normal, ← mul_apply_eq_comp, ← transp_mul]
  nth_rw 1 [← fix]
  rw [← mul_apply_eq_comp, ← transp_mul, both, transp_one, one_apply_eq_self]

lemma step (hx : x.1 ∈ c.C 600) (hy : y.1 ∈ c.C 600) (hs : c.Step x y) (t) :
    ‖normal O t x - normal O t y‖ ≤ ‖normal O t x‖ / p.a 700.9 := by
  obtain ⟨d, ex⟩ := focus h hx t
  have ey := (focus h hy t).2
  let X := f.focusJac t x
  let Y := f.focusJac t y
  have ei : transp X.inverse (unitVec 2) = normal O t x := by
    rw [← ex, ← mul_apply_eq_comp, ← transp_mul, mat_mul_inverse d, transp_one, one_apply_eq_self]
  have rel : ‖(Y - X) * X.inverse‖ ≤ (p.a 701)⁻¹ :=
    (h.static t (h.ok.C.mono (by norm_num) hx)).relative hs
  have eq : transp ((Y - X) * X.inverse) (normal O t y) = normal O t x - normal O t y := by
    rw [sub_mul, mat_mul_inverse d]
    rw [show transp (Y * X.inverse - 1) = transp (Y * X.inverse) - transp (1 : Mat 3 3)
          from map_sub (transpCLM ℝ) _ _,
      transp_mul, transp_one, sub_apply, mul_apply_eq_comp, one_apply_eq_self, ey, ei]
  have b : ‖normal O t x - normal O t y‖ ≤ (p.a 701)⁻¹ * ‖normal O t y‖ := by
    rw [← eq]; exact (ContinuousLinearMap.le_opNorm ..).trans
      (by rw [norm_transp]; gcongr)
  have halve : ‖normal O t x - normal O t y‖ ≤ ‖normal O t y‖ / 2 := by spend [b]
  have small : ‖normal O t y‖ ≤ 2 * ‖normal O t x‖ := by
    linarith [abs_le.mp (abs_norm_sub_norm_le (normal O t x) (normal O t y))]
  spend [b, small]

lemma change (hx : x.1 ∈ hall c z) (hy : y.1 ∈ hall c z) (ht : together c s z x y) (t) :
    ‖normal O t x - normal O t y‖ ≤ ‖normal O t x‖ / p.a 700.8 := by
  have xd := deck_mono (by norm_num : (2 : ℝ) ≤ 10) hx.2
  obtain ⟨b, be, s⟩ := align h (frame h z) xd ht
  have e : O t (y.1, b) = O t y := by
    rw [← hall_eq (f := f) (x := (y.1, b)) hy, be, hall_eq hy]
  let w := high y.1 (x.1 2)
  have g : ‖w - y.1‖ ≤ 20 / p.a 892 :=
    (high_dist ..).trans_le (near xd (deck_mono (by norm_num) hy.2))
  have v : ‖w - y.1‖ ≤ (p.a 814)⁻¹ := by spend [g]
  have xc := h.ok.C.mono (show (500 : ℝ) ≤ 600 by norm_num) hx.1
  have wc : w ∈ c.C 600 :=
    h.ok.C.mono (p.tick_room (by norm_num))
      (h.ok.C.margin (by constructor <;> norm_num) hy.1
        (by rwa [mem_closedBall, dist_eq_norm_sub]))
  have col : ‖normal O t (w, b) - normal O t y‖ ≤ (p.a 891)⁻¹ := by
    rw [← show normal O t (y.1, b) = normal O t y from by simp [normal, e]]
    apply (norm_le_sum_coord _).trans
    simp only [PiLp.sub_apply, normal_coord]
    exact (Finset.sum_le_sum (fun j _ => (row h j).lip (cell_good h j) t b y.1 w)).trans
      (by simp; spend [g])
  exact (norm_sub_le_norm_sub_add_norm_sub _ (normal O t (w, b)) _).trans
    (by spend [col, step h xc wc s t, low' h xc t])

lemma roof (z) : Roof h z (strut c f z) := by
  have hk := h.low
  refine ⟨lag h z, liner h z, (frame h z).order (by omega), mild h z, ?_⟩
  intro x hx
  let r t := ‖normal O t x‖^2
  have lo t : (p.a 894)⁻¹ ≤ r t := le_trans (by spend [])
      (low h (h.ok.C.mono (by norm_num) hx.1) t)
  have pos t : 0 < r t := by spend [lo t]
  have hi t : r t ≤ p.a 894 := by
    have e : ‖normal O t x‖ ≤ p.a 886 :=
      ((transp (O t x)).le_opNorm (unitVec 2)).trans
        (by
          rw [norm_transp, norm_unitVec, mul_one]
          exact (h.ice_cheap.norm t x).trans (by spend []))
    unfold r
    spend [e]
  have rc : ContinuousOnR r univ := by
    simpa only [gram_diag, r, normal] using gram_right h.ice_cheap.pack.good x 2
  refine ⟨⟨r, fun t => r t • 1, pos, lo, hi, ?_, fun _ => le_rfl, rc,
    fun t ht => (rc t ht).smul continuousWithinAt_const⟩, ?_⟩
  · intro t
    rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (pos t).le]
    exact hi t
  intro y hy ht t
  rw [gram_diag, hall_eq hy]
  simp only [Bath.glass, mentry_smul, mentry_one, ite_true, mul_one]
  change |‖normal O t y‖^2 - ‖normal O t x‖^2| ≤ ‖normal O t x‖^2 / _
  rw [abs_sub_comm, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
  have g := (abs_norm_sub_norm_le ..).trans (change h hx hy ht t)
  have b : ‖normal O t y‖ ≤ 2 * ‖normal O t x‖ := by
    linarith [abs_le.mp (g.trans (show _ ≤ ‖normal O t x‖ by spend []))]
  spend [g, b]

theorem answer [Moments p] : CoreCase h :=
  ready h (fun z => ⟨_, roof h z⟩)

end Core
end PressureFeedback.ChamberPackets.Furnace

namespace PressureFeedback.ChamberPackets

open Furnace

theorem provided_thermal : Provided ThermalLaw := by
  refine (provided_ready.and provided_moments).mono ?_
  rintro p ⟨ready, moments⟩
  exact thermal_of_cases (fun h => ⟨Edge.answer h, Core.answer h⟩)

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
