module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubeRaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym

/-!
# Screen geometry, contact, and macro transversality

* Recover full comoving momentum (`needle`); through first derivatives.
* The deep plane uses the spatial comoving momentum to set the
  transverse slope, exactly normal to the null generator. Near the
  mast the `spindle` is chosen by Gram–Schmidt on a current or earlier
  plane, then parallel propagation. Thus it too is exactly normal.
  On this arc it is the common reference frame for testing the blend:
  pairings `cross` with spindle vectors give a lower triangular matrix
  with positive diagonal. This uses that while we actually blend,
  the latch is at the current time; later there is no blending. See
  `High` for validity.
* `Tide` is validity along the axis; columns and contact.
* `Look`: input (enlarged berth). `Late`, `Early` are the macro
  and deep parts; they overlap just above the mast. On Late inputs,
  `Solid` estimates apply to the embedding, by composing raw charts.
  We control thin transverse moves by the margin between derivative
  costs and the reciprocal width (see `Tiny.move`). Thus clock rate has
  compact lower bound (`Late.forward_ok`). Early inputs and
  determinants are taken up in `Sheet`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate

open Rig (spindle)

open Ribbon Set Filter Function Topology

@[expose] section
open StableAttractors.Extensions
open scoped Dominance Price

open Ribbon.Launch

/-! ## Full comoving momentum -/

/-- The analogue of `Launch.N`. Transform into master by
`needle_push` wherever we have `Deep`. -/
def needle (L : Launch) (s : ℝ) (w : Wind) :=
  Ray.momentum L.moving 0 s (L.Z s w)

section
variable {L : Launch} {s : ℝ} {w : Wind}

theorem needle_push (h : L.Deep s w) :
    L.N s w = (chart L s w).inv.tp.mv (needle L s w) := by
  rw [N, h.push]
  rfl

/-- Time component recovered from spatial momentum and velocity by nullness. -/
theorem needle_eq (h : L.Deep s w) :
    needle L s w = X.cons
      (-Ray.taut (L.Z s w) (pd (Sum.inl ()) (uncurry L.Z) (s, w)))
      (L.Z s w).2 := by
  have hd : pd (Sum.inl ()) (uncurry L.Z) (s, w) = Ray.rhs L.moving 0 s (L.Z s w) :=
    (h.reg.diff (by decide)).along_left.unique h.flows.hasDerivAt
  have hg : Ray.Good L.moving 0 s (L.Z s w) := h.flows.good
  rw [hd, hg.taut_rhs]; rfl

theorem deep_dot (h : L.Deep s w) (x : X 4) :
    L.N s w ⬝ᵥ (chart L s w).mv x = needle L s w ⬝ᵥ x := by
  rw [needle_push h, dotProduct_comm, Mat.dot_tp_mv, Mat.inv_mv_mv (perch_deep h).det]

end

/-- Comoving momentum through first derivatives; no need of a lower
bound on depth (or of a short timeline). -/
theorem needle_sym {L : ℋ Launch} {s : ℋ ℝ} {w : ℋ Wind}
    (hi : Ev (L.Deep s w))
    (hz : ordinary.Sym 2 (uncurry L.Z) (s, w) 1 1) :
    ordinary.Sym 1 (uncurry (needle L)) (s, w) 1 1 := by
  have hp := (hz.lower (show (1 : ℕ∞) ≤ 2 by decide)).snd
  have ht := hp.bilinear (hz.pd (Sum.inl ()) (by decide)).fst (dotCLM _)
  simp only [Pi.one_apply, one_mul] at ht
  apply ((ht.neg.prodMk hp).clm (X.consEquiv 3).toContinuousLinearMap).congr
  evt [hi]
  exact hi.eventually.mono fun _ h => needle_eq h

/-! ## Exact screen geometry -/

section
variable (L : Launch) (s : ℝ) (w : Wind)

/-- The deep plane is in service. -/
structure Ice : Prop where
  deep : L.Deep s w
  nz : (L.Z s w).2 0 ≠ 0

/-- The spindle is in service. -/
structure High : Prop where
  runs : L.Runs s w
  mast : L.Runs L.mid w
  atLatch : Ice L (Rig.latch L s) w

/-- The necessary geometry for whichever terms are active. -/
structure Clear : Prop where
  runs : L.Runs s w
  ice : Rig.weight L s ≠ 1 → Ice L s w
  high : Rig.weight L s ≠ 0 → High L s w

/-- Velocity for mixed clock. -/
def tangent : X 4 := L.vel (L.state s w)
/-- Ratio to physical affine velocity, as calibrated by momentum. -/
def factor : ℝ := Real.exp (-2 * L.E s w 0) / L.rate (L.state s w)

/-- Columns after Gram–Schmidt, before transport. -/
def spoke : Mat 4 2 := Rig.orth (backdrop L s w) (brace L s w)

/-- Orthonormal pair normal to generator. -/
structure Propeller (e : Mat 4 2) : Prop where
  normal (i : Fin 2) : L.N s w ⬝ᵥ e.tp i = 0
  square : Square (backdrop L s w) e

end

section

variable {L : Launch} {s : ℝ} {w : Wind}

section
variable (h : L.Runs s w)
include h

theorem metric : (backdrop L s w).IsMetric :=
  (h.endReady.oriented.smul (Real.exp_pos _)).isMetric

theorem derivE : HasDerivAt (fun t => L.E t w) (tangent L s w) s :=
  h.deriv.fst_val

theorem speed : tangent L s w = factor L s w • Rig.null L s w :=
  (derivE h).unique (hasDerivWithinAt_univ.mp h.nullAt_g.deriv)

theorem factor_pos : 0 < factor L s w :=
  div_pos (Real.exp_pos _) h.endReady.rate

theorem dual (x : X 4) :
    (backdrop L s w).bil (Rig.null L s w) x = L.N s w ⬝ᵥ x :=
  (metric h).bil_inv_mv_left _ _

theorem contact (x : X 4) :
    (backdrop L s w).bil (tangent L s w) x = factor L s w * (L.N s w ⬝ᵥ x) := by
  rw [speed h, Mat.bil_smul_left, dual h, smul_eq_mul]

theorem null_zero : L.N s w ⬝ᵥ Rig.null L s w = 0 :=
  (Mat.bil_eq_dot ..).symm.trans h.nullAt_g.null

theorem tangent_zero : L.N s w ⬝ᵥ tangent L s w = 0 := by
  rw [speed h, dotProduct_smul, null_zero h, smul_zero]

theorem B_invertible (hm : L.Runs L.mid w) :
    (L.B s w).IsInvertible := by
  apply invertible
  intro x hx
  have hh := metric hm
  refine (Mat.det_ne_iff.mp hh.det) ?_
  rw [Mat.mv_zero]
  ext i
  rw [← Mat.bil_axis_left]
  unfold backdrop
  rw [← h.B_bil hm, hx, Mat.bil_zero_right]
  rfl

end

namespace Ice

theorem normal (h : Ice L s w) (x : X 2) :
    L.N s w ⬝ᵥ (brace L s w).mv x = 0 := by
  rw [brace_mv h.deep, deep_dot h.deep, strut_apply, needle, Ray.momentum, Ray.cov]
  rw [X.dot_cons, mul_zero, zero_add, X.dot_tail,
    X.cons_zero, X.tail_cons]
  field_simp [h.nz]
  ring

theorem propeller (h : Ice L s w) : Propeller L s w (spoke L s w) where
  square := Orth.square (deep_safe h.deep)
  normal i := by rw [spoke, Rig.orth, ← mv_axis, Mat.mm_mv, h.normal]

theorem mast (h : Ice L s w) (hm : L.Runs L.mid w) (i : Fin 2) :
    L.B s w ((Rig.basis L s w).tp i) = (spoke L s w).tp i :=
  (B_invertible h.deep.runs hm).self_apply_inverse _

end Ice

theorem spindle_col (i : Fin 2) :
    (spindle L s w).tp i = L.B s w ((Rig.basis L (Rig.latch L s) w).tp i) := rfl

namespace High

theorem spindle_frame (h : High L s w) :
    Propeller L s w (spindle L s w) := by
  have hu := h.atLatch.deep.runs
  exact {
    normal i := by
      rw [spindle_col, h.runs.B_N h.mast, ← hu.B_N h.mast, h.atLatch.mast h.mast]
      exact h.atLatch.propeller.normal i
    square i j := by
      rw [spindle_col, spindle_col, backdrop, h.runs.B_bil h.mast, ← hu.B_bil h.mast,
        h.atLatch.mast h.mast, h.atLatch.mast h.mast]
      exact h.atLatch.propeller.square i j
  }

theorem normal (h : High L s w) (lift : X 2) (i : Fin 2) :
    L.N s w ⬝ᵥ (Rig.screen L s w lift).tp i = 0 := by
  change _ ⬝ᵥ ((spindle L s w).tp i + _) = _
  rw [dotProduct_add, dotProduct_smul, null_zero h.runs,
    h.spindle_frame.normal, smul_zero, add_zero]

theorem cross_screen (h : High L s w) (lift : X 2) (i j : Fin 2) :
    (backdrop L s w).bil ((spindle L s w).tp i) ((Rig.screen L s w lift).tp j) =
      if i = j then 1 else 0 := by
  change (backdrop L s w).bil _ ((spindle L s w).tp j + _) = _
  rw [Mat.bil_add_right, h.spindle_frame.square, Mat.bil_smul_right,
    (metric h.runs).symm.bil, dual h.runs, h.spindle_frame.normal,
    smul_zero, add_zero]

theorem screen (h : High L s w) (lift : X 2) :
    Propeller L s w (Rig.screen L s w lift) where
  normal := h.normal lift
  square i j := by
    change (backdrop L s w).bil ((spindle L s w).tp i + _) _ = _
    rw [Mat.bil_add_left, h.cross_screen, Mat.bil_smul_left, dual h.runs,
      h.normal, smul_zero, add_zero]

end High

end

/-! ## Sail at the axis -/

/-- Actual transverse column, blending. -/
def bar (L : Launch) (s : ℝ) (w : Wind) (lift : X 2) (i : Fin 2) :=
  Rig.weight L s • (Rig.screen L s w lift).tp i +
    (1 - Rig.weight L s) • (brace L s w).tp i

open Rig (quadStep)

theorem quad_deriv (g : X 4 → Mat 4) (y v w : X 4)
    (hs : (conn g y w).mv v = (conn g y v).mv w) :
    HasDerivAt (fun r : ℝ => quadStep g y (v + r • w)) (w - (conn g y v).mv w) 0 := by
  have h := hasDerivAt_affine v w 0
  have hc : HasDerivAt (fun r : ℝ => conn g y (v + r • w)) (conn g y w) 0 := by
    simp only [conn_add, conn_smul]
    exact hasDerivAt_affine ..
  have hq := ContinuousLinearMap.hasDerivAt_of_bilinear
    (B := Mat.clmEquiv.toContinuousLinearMap) (fun _ => hc) (fun _ => h)
  simp only [zero_smul, add_zero] at hq
  refine ((h.const_add y).sub (hq.const_smul (2 : ℝ)⁻¹)).congr_deriv ?_
  change w - _ • ((conn g y v).mv w + (conn g y w).mv v) = _
  rw [hs, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

section
variable (L : Launch) (s : ℝ) (w : Wind) (lift : X 2)

theorem wall_zero : Rig.wall L s w lift 0 = L.E s w := by
  simp [Rig.wall, quadStep]

theorem wall_deriv (i : Fin 2) :
    HasDerivAt (fun r : ℝ => Rig.wall L s w lift (r • axis (X 2) i))
      ((Rig.screen L s w lift).tp i) 0 := by
  simp only [Rig.wall, Mat.mv_smul, mv_axis]
  simpa [conn_zero] using! quad_deriv L.g (L.E s w) 0 ((Rig.screen L s w lift).tp i)
    (by simp [conn_zero])

variable {L s w}

namespace Clear

theorem axis_eq (h : Clear L s w) :
    Rig.sail L s w lift 0 = L.E s w := by
  unfold Rig.sail
  rw [wall_zero]
  by_cases he : Rig.weight L s = 1
  · simp [he]
  rw [deep_zero (h.ice he).deep, ← add_smul]; simp

theorem axis_deriv (h : Clear L s w) (i : Fin 2) :
    HasDerivAt (fun r : ℝ => Rig.sail L s w lift (r • axis (X 2) i))
      (bar L s w lift i) 0 := by
  unfold Rig.sail bar
  refine ((wall_deriv L s w lift i).const_smul (Rig.weight L s)).add ?_
  by_cases he : Rig.weight L s = 1
  · simp only [he, sub_self, zero_smul]; exact hasDerivAt_const ..
  simpa only [zero_add] using!
    ((deep_deriv (h.ice he).deep).differentiableAt.along_line (axis (X 2) i)).const_smul
      (1 - Rig.weight L s)

theorem normal (h : Clear L s w) (i : Fin 2) :
    L.N s w ⬝ᵥ bar L s w lift i = 0 := by
  unfold bar
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
  · by_cases he : Rig.weight L s = 0
    · rw [he, zero_smul]
    rw [(h.high he).normal, smul_zero]
  · by_cases he : Rig.weight L s = 1
    · rw [he, sub_self, zero_smul]
    rw [← mv_axis, (h.ice he).normal, smul_zero]

end Clear
end

/-- Diagonal of the cross pairing while the spindle is in service.
Interpolate with the unit length; use the Gram lengths at latch,
which while blending is just here. -/
def pivot (L : Launch) (s : ℝ) (w : Wind) (i : Fin 2) :=
  Rig.weight L s + (1 - Rig.weight L s) * length L (Rig.latch L s) w i

theorem pivot_ge (L : Launch) (s : ℝ) (w : Wind) (i : Fin 2) :
    min 1 (length L (Rig.latch L s) w i) ≤ pivot L s w i := by
  unfold pivot
  have h₁ : 0 ≤ Rig.weight L s := Real.smoothTransition.nonneg _
  have h₂ : 0 ≤ 1 - Rig.weight L s := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  generalize length .. = x
  price

namespace High
variable {L : Launch} {s : ℝ} {w : Wind}

theorem latch (hw : Rig.weight L s ≠ 1) : Rig.latch L s = s := by
  apply hitch_id
  by_contra he
  exact hw (bright (by price))

theorem clear (h : High L s w) : Clear L s w where
  runs := h.runs
  ice hw := by simpa only [latch hw] using h.atLatch
  high _ := h

/-- The lower triangularity. (Not using an affine partner to the null generator:
the pairing takes place modulo that generator.) -/
theorem cross (h : High L s w) (lift : X 2) (i j : Fin 2) (hij : i ≤ j) :
    (backdrop L s w).bil ((spindle L s w).tp i) (bar L s w lift j) =
      if i = j then pivot L s w i else 0 := by
  rw [bar, Mat.bil_add_right, Mat.bil_smul_right, h.cross_screen, Mat.bil_smul_right, pivot]
  by_cases he : Rig.weight L s = 1
  · simp [he]
  have hi := h.clear.ice he
  have hb : (backdrop L s w).bil ((spindle L s w).tp i) ((brace L s w).tp j) =
      if i = j then length L s w i else 0 := by
    rw [spindle_col, latch he, hi.mast h.mast]
    exact Orth.cross (deep_safe hi.deep) i j hij
  rw [latch he, hb]
  split <;> simp [smul_eq_mul]

end High

/-! ## Sampling: which geometry is available? -/

section
variable [Epoch] [Steering] {n : ℕ} {D : Reed n} {A : ℋ Rail}
    {s : ℋ ℝ} {w : ℋ Wind}

theorem Moon.ice (h : Moon D A s w) :
    Ev (∀ᶠ z : X n × Port in 𝓝 (D.p, s, w), Ice (D.plot A z.1) z.2.1 z.2.2) := by
  evt [h.high.reg 0 (by simp), h.high.deep, h.sign] with hr hd hs
  have hn : ContinuousAt (fun z => ((D.plot A z.1).Z z.2.1 z.2.2).2 0) (D.p, s, w) :=
    (continuous_apply 0).continuousAt.comp hr.continuousAt.snd
  filter_upwards [hd, hn.eventually (gt_mem_nhds hs)] with z hz he
  exact ⟨hz, ne_of_lt he⟩

/-- Spindle is in service in the macro arc, including through plots. -/
theorem Sun.flag (h : Sun D A s w) :
    Ev (∀ᶠ z : X n × Port in 𝓝 (D.p, s, w), High (D.plot A z.1) z.2.1 z.2.2) := by
  have hm : Sun D A A.mast w :=
    { h with
      late := Ev.all le_rfl
      reach := ⟨_, h.pilot.order.mono (fun hp => ⟨hp.1, by price! only [hp]⟩), .refl _⟩ }
  evt [h.high.runs, hm.high.runs, h.latch_moon.ice] with hr hm hl
  have ht : ContinuousAt (fun z : X n × Port => (z.1, A.mast, z.2.2)) (D.p, s, w) :=
    by fun_prop
  have ht' : ContinuousAt (fun z : X n × Port => (z.1, hitch A.mast z.2.1, z.2.2)) (D.p, s, w) := by
    unfold hitch; fun_prop
  filter_upwards [hr, ht.eventually hm, ht'.eventually hl] with _ hr hm hl
  exact ⟨hr, hm, hl⟩

theorem Point.clear (h : Point D A s w) :
    Ev (∀ᶠ z : X n × Port in 𝓝 (D.p, s, w), Clear (D.plot A z.1) z.2.1 z.2.2) := by
  by_cases he : Ev (A.mast ≤ s)
  · exact (Sun.flag ⟨h, he⟩).mono fun hh => hh.mono fun _ hz => hz.clear
  rw [← Ev.not_iff] at he
  have hm : Moon D A s w := ⟨h, he.mono (fun a => by price)⟩
  evt [hm.ice, he] with hi he
  have ht : ContinuousAt (fun z : X n × Port => z.2.1) (D.p, s, w) := by fun_prop
  filter_upwards [hi, ht.eventually (ge_mem_nhds (show s < A.mast + 0.25 by price))]
    with z hz he
  exact ⟨hz.deep.runs, fun _ => hz, fun hw => False.elim (hw (deep he))⟩

theorem Sun.pivot_lower [Ladder] (h : Sun D A s w) (i : Fin 2) :
    ordinary.Dom (1 : ℋ ℝ) (pivot (boat D A) s w i) := by
  obtain ⟨hp, hm⟩ := h.latch_sun.length_lower h.latch_moon i
  exact (blend_lower hp hm (Ev.all (pivot_ge ..))).2

end

/-! ## The rig at the axis -/

/-- Sheet of rulings (axis for each front). Curried version of `axisPt`. -/
def ax (u t : ℝ) : X 4 := ixt u 0 t

def wire (s : Ribbon.Span) (σ : Seed) (p : ℝ × ℝ) : Port :=
  (σ.slide s p.1 p.2, σ.label p.1)

/-- Axis query with the required geometry available, even nearby on axis. -/
structure Tide (L : Launch) (s : Ribbon.Span) (σ : Seed) (u t : ℝ) : Prop where
  diff : DifferentiableAt ℝ (wire s σ) (u, t)
  clear : ∀ᶠ y : ℝ × ℝ in 𝓝 (u, t), Clear L (wire s σ y).1 (wire s σ y).2

theorem ax_u (u t : ℝ) : HasDerivAt (fun v => ax v t) (axis (X 4) 0) u :=
  hasDerivAt_ixt_u u 0 t

theorem ax_t (u t : ℝ) : HasDerivAt (ax u) (axis (X 4) 3) t :=
  hasDerivAt_ixt_t u 0 t

theorem tx_line (u t : ℝ) (i : Fin 2) :
    HasDerivAt (fun r : ℝ => ixt u (r • axis (X 2) i) t)
      (axis (X 4) (tx i)) 0 := by
  simpa only [zero_add] using! hasDerivAt_ixt_tx u 0 t i 0

theorem ax_smooth (p : ℝ × ℝ) : CAt ⊤ (uncurry ax) p :=
  contDiff_axisPt.contDiffAt

open ContinuousLinearMap in
private def axisLine : (ℝ × ℝ) →L[ℝ] X 4 :=
  (ixtCLM ℝ).comp ((fst ..).prod ((0 : _ →L[ℝ] X 2).prod (snd ..)))

theorem ax_fits (z : ℋ (ℝ × ℝ)) :
    ordinary.Fits 1 (uncurry ax) z 1 1 :=
  (Gauge.Drift.id.clm axisLine).fits_one

theorem board {n : ℕ} (p : X n) (u t : ℝ) :
    Tendsto (fun z : X n × ℝ × ℝ => (z.1, ax z.2.1 z.2.2))
      (𝓝 (p, u, t)) (𝓝 (p, ax u t)) :=
  (continuous_fst.prodMk (axisPt_continuous.comp continuous_snd)).tendsto (p, u, t)

namespace Tide
variable {L : Launch} {s : Ribbon.Span} {σ : Seed} {u t : ℝ}
    (h : Tide L s σ u t)

local notation "S" => σ.slide s u t
local notation "W" => σ.label u
local notation "emb" => Rig.embedding L s σ

include h

theorem sample : Clear L S W := h.clear.self_of_nhds

theorem axisNear : ∀ᶠ y : ℝ × ℝ in 𝓝 (u, t),
    emb (ax y.1 y.2) = uncurry L.E (wire s σ y) := by
  filter_upwards [h.clear] with y hy
  rw [Rig.embedding, ax, xx_ixt, ixt_zero, ixt_last]
  exact hy.axis_eq _

theorem base : emb (ax u t) = L.E S W := h.axisNear.self_of_nhds

theorem diff_t : DifferentiableAt ℝ (σ.slide s u) t :=
  h.diff.along_right.fst_val.differentiableAt

theorem velocity (hd : DifferentiableAt ℝ emb (ax u t)) :
    pd 3 emb (ax u t) = deriv (σ.slide s u) t • tangent L S W := by
  refine (hd.hasFDerivAt.comp_hasDerivAt t (ax_t u t)).unique ?_
  refine ((derivE h.sample.runs).scomp t h.diff_t.hasDerivAt).congr_of_eventuallyEq ?_
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.axisNear

theorem clock (hd : DifferentiableAt ℝ emb (ax u t)) :
    L.T (emb (ax u t)) ⬝ᵥ pd 3 emb (ax u t) = deriv (σ.slide s u) t := by
  rw [h.velocity hd, dotProduct_smul, h.base,
    show L.T (L.E S W) ⬝ᵥ tangent L S W = 1 from h.sample.runs.clock,
    smul_eq_mul, mul_one]

theorem slot (hd : DifferentiableAt ℝ emb (ax u t)) (i : Fin 2) :
    pd (tx i) emb (ax u t) = bar L S W (σ.lift u) i := by
  refine (hd.along_path (tx_line u t i) (by simp [ax])).unique ?_
  simpa only [Rig.embedding, ixt_zero, ixt_last, xx_ixt] using!
    h.sample.axis_deriv (σ.lift u) i

theorem pd_u (hd : DifferentiableAt ℝ emb (ax u t)) {v : Port}
    (hv : HasDerivAt (fun a => wire s σ (a, t)) v u) :
    pd 0 emb (ax u t) = fderiv ℝ (uncurry L.E) (S, W) v := by
  refine (hd.hasFDerivAt.comp_hasDerivAt u (ax_u u t)).unique ?_
  have hr : DifferentiableAt ℝ (uncurry L.E) (wire s σ (u, t)) :=
    (h.sample.runs.reg.differentiableAt (by decide)).fst
  refine (hr.hasFDerivAt.comp_hasDerivAt u hv).congr_of_eventuallyEq ?_
  exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.axisNear

omit h in
theorem label_dir (σ : Seed) (u : ℝ) :
    HasDerivAt (fun a => (σ.label a).1) (axis (X 3) 0) u := by
  rw [← X.cons_one_zero]
  exact ((hasDerivAt_id' u).const_add σ.z).xcons (hasDerivAt_const u σ.y)

/-- Conservation of contact (`taut`) applied to `u`-variation.
This one pairing detects that column regardless of how
the labeling momentum and slide vary. -/
theorem budget (hd : DifferentiableAt ℝ emb (ax u t)) :
    L.N S W ⬝ᵥ pd 0 emb (ax u t) = -1 := by
  obtain ⟨v, hv⟩ : ∃ v, HasDerivAt (fun a => wire s σ (a, t)) v u :=
    ⟨_, h.diff.along_left⟩
  have hz : v.2.1 = axis (X 3) 0 := hv.snd_val.fst_val.unique (label_dir σ u)
  rw [h.pd_u hd hv, h.sample.runs.taut v, hz]
  simp [axis_pi, Seed.label]

/-- On axis, pullback of the ruling momentum is `-du`. -/
theorem contact (hd : DifferentiableAt ℝ emb (ax u t)) (j : Fin 4) :
    L.N S W ⬝ᵥ pd j emb (ax u t) = if j = 0 then -1 else 0 := by
  cases j using tx_cases with
  | zero => exact h.budget hd
  | tx i =>
    rw [h.slot hd, h.sample.normal, ite_eq_right (tx_ne_zero _)]
  | last =>
    rw [h.velocity hd, dotProduct_smul, tangent_zero h.sample.runs]; simp

end Tide

/-! ## The scope of the estimates -/

variable [Epoch] {n : ℕ} {D : Reed n} {A : ℋ Rail}
  {σ : ℋ (X n → Seed)} {x : ℋ (X 4)} {u t : ℋ ℝ}

section
variable (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed))

/-- The tag is the input to a launch query. -/
def tag : ℋ (X n → X 4 → Port) :=
  fun q y => wire A.c.s (σ q) (y 0, y 3)

def emb : ℋ (X n → X 4 → X 4) :=
  fun q => Rig.embedding (D.plot A q) A.c.s (σ q)

/-- Other inputs for `roof`. -/
def sailcloth : ℋ (X n → X 4 → Extra) :=
  fun q y => (xx y, (σ q).lift (y 0) ⬝ᵥ xx y)

def slideAt (x : ℋ (X 4)) : ℋ ℝ := (σ D.p).slide A.c.s (x 0) (x 3)
def labelAt (x : ℋ (X 4)) : ℋ Wind := (σ D.p).label (x 0)

/-- Sample on deck. -/
structure Look (x : ℋ (X 4)) : Prop extends Ride D A σ where
  berth : Berth A x

structure Late (x : ℋ (X 4)) : Prop extends Look D A σ x where
  late : Ev (A.mast + 0.05 ≤ x 3)

structure Early (x : ℋ (X 4)) : Prop extends Look D A σ x where
  early : Ev (x 3 ≤ A.mast + 0.2)

end

theorem Look.room (h : Look D A σ x) : Room A x := h.berth.room

theorem Look.reclock (h : Look D A σ x) :
    Fleck (slideAt D A σ x) (x 3) :=
  h.near h.room.label _

theorem Look.sample (h : Look D A σ x) :
    Point D A (slideAt D A σ x) (labelAt D σ x) where
  toReady := h.toReady
  reach := reach_near h.room.reach h.reclock
  near := h.loaded.base.key _ h.room.label

theorem Late.sample (h : Late D A σ x) :
    Sun D A (slideAt D A σ x) (labelAt D σ x) where
  toPoint := h.toLook.sample
  late := by
    evt [h.late, h.reclock.ev (show 0 < (0.05 : ℝ) by norm_num)] with hl hh
    price

theorem Late.time_bd (h : Late D A σ x) : ordinary.Dom (x 3) 1 :=
  h.reclock.symm.bounded h.sample.bd

theorem Early.sample (h : Early D A σ x) :
    Moon D A (x 3) (labelAt D σ x) where
  toReady := h.toReady
  reach := h.room.reach
  near := h.toLook.sample.near
  early := h.early.mono fun a => by price

section
variable {y : ℋ (X 4)}

/-- For power-close inputs the macro/early choice can be shared. -/
theorem Look.fellow (h : Look D A σ x) (h' : Look D A σ y) (he : Fleck x y) :
    Early D A σ x ∧ Early D A σ y ∨ Late D A σ x ∧ Late D A σ y := by
  have hd := (he.coord 3).ev (show 0 < (0.05 : ℝ) by norm_num)
  by_cases he : Ev (x 3 ≤ A.mast + 0.1)
  · refine .inl ⟨⟨h, he.mono fun a => by price⟩, h', ?_⟩
    evt [hd, he]
    price
  · rw [← Ev.not_iff] at he
    refine .inr ⟨⟨h, he.mono fun a => by price⟩, h', ?_⟩
    evt [hd, he]
    price

theorem Look.fleck (h : Look D A σ x) (h' : Look D A σ y)
    (he : Fleck (x 3) (y 3)) : Fleck x y := by
  refine Fleck.pi fun i => ?_
  cases i using tx_cases with
  | zero => exact (h.room_label h.room).trans (h'.room_label h'.room).symm
  | tx i => exact ((h.room_xx h.room).trans (h'.room_xx h'.room).symm).coord i
  | last => exact he

end

theorem Look.region (h : Look D A σ x) :
    Early D A σ x ∨ Late D A σ x :=
  (h.fellow h (.refl _)).imp And.left And.left

namespace Look
variable [Ladder]

theorem tag_path (h : Look D A σ x) :
    (here D A x).Path (tag A σ) (meter D A) 1 :=
  h.macro_path h.berth

theorem wire_slope (h : Look D A σ (ax u t)) :
    ordinary.Drift 1 (wire A.c.s (σ D.p)) (u, t) 1 1 :=
  h.tag_path.compact.drift_one.comp (f := uncurry ax) (x := (u, t)) (ax_fits _)

theorem wire_reg (h : Look D A σ (ax u t)) :
    UCAt ⊤ (uncurry (fun q => wire A.c.s (σ q))) (D.p, u, t) :=
  h.tag_path.high.uc.comp (f := fun z => (z.1, axisLine z.2)) (x := (D.p, u, t)) (by
    intro k _; evt []; unfold CAt; fun_prop)

/-- Axis queries behave correctly, even through plots. -/
theorem tide [Steering] (h : Look D A σ (ax u t)) :
    Ev (∀ᶠ z : X n × ℝ × ℝ in 𝓝 (D.p, u, t),
      Tide (D.plot A z.1) A.c.s (σ z.1) z.2.1 z.2.2) := by
  evt [slice_diff h.wire_reg, h.wire_reg 0 le_top, h.sample.clear] with hd hc hy
  have hh : ∀ᶠ z : X n × ℝ × ℝ in 𝓝 (D.p, u, t),
      Clear (D.plot A z.1) ((wire A.c.s (σ z.1) z.2).1) ((wire A.c.s (σ z.1) z.2).2) :=
    (continuousAt_fst.prodMk_nhds hc.continuousAt).eventually hy
  filter_upwards [hd, eventually_eventually_nhds.mpr hh] with z hz he
  exact ⟨hz, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he⟩

omit [Ladder] in
theorem tick_ok (h : Look D A σ (ax u t)) :
    Ev (0 < deriv ((σ D.p).slide A.c.s u) t) ∧
      ordinary.Dom (1 : ℋ ℝ) (deriv ((σ D.p).slide A.c.s u) t) :=
  h.tick h.room.label _

end Look

/-! ## Rig on the macro canopy -/

namespace Late

variable [Ladder]

theorem roof_path (h : Late D A σ x) :
    (here D A x).Path (fun q y => (tag A σ q y, sailcloth σ q y))
      (Sum.elim (meter D A) (fun _ => D.R)) 1 :=
  h.tag_path.pair ((h.xx_glide h.berth).pair (h.extra_glide h.berth)).path

omit [Ladder] in
theorem extra (h : Late D A σ x) : Fleck (sailcloth σ D.p x) 0 := by
  have hb := h.room_xx h.room
  have hl := (h.loaded.base.compact _ h.room.label).2.1
  have hd := small_clm (hl.clm (dotCLM _)) hb
  exact hb.pair hd

omit [Ladder] in
theorem pay (h : Late D A σ x) :
    Weaker (bill D A (slideAt D A σ x)) (here D A x).pc :=
  weaker (show pen ≤ eye by norm_num [pen, eye]) (h.cost_near h.reclock)

variable [Steering]

/-- Embedding estimates in macro arc. A version of
this argument (for extra transverse derivatives) will be needed in
the scale geometry. -/
theorem solid (h : Late D A σ x) :
    (here D A x).Solid (emb D A σ) 1 := by
  refine (h.roof_path.read (h.sample.roof_solid h.extra) h.pay
    (show (120 : ℕ∞) ≤ 190 by decide) (show (1 : ℕ∞) ≤ 3 by decide)).eq ?_
  exact Ev.all fun _ _ => (roof_eq ..).symm

theorem axis_halo (h : Late D A σ (ax u t)) :
    Fleck (emb D A σ D.p (ax u t)) (A.nominal.E (slideAt D A σ (ax u t)) A.key) :=
  (Fleck.of_eq (h.tide.mono fun a => a.self_of_nhds.base)).trans h.sample.halo

end Late

/-! ## Segments on deck -/

variable {y z : ℋ (X 4)}

section
omit [Epoch]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b c d : ℋ F}

abbrev OnWay (a b c : ℋ F) := Ev (c ∈ segment ℝ a b)

theorem OnWay.mem (hc : OnWay a b c) {s : ℋ (Set F)} (hs : ∀ [Cur], Convex ℝ s)
    (ha : Ev (a ∈ s)) (hb : Ev (b ∈ s)) : Ev (c ∈ s) := by
  evt [ha, hb, hc]
  exact Convex.segment_subset hs ha hb hc

theorem OnWay.norm (hc : OnWay a b c) {r : ℋ ℝ}
    (ha : Ev (‖a‖ ≤ r)) (hb : Ev (‖b‖ ≤ r)) : Ev (‖c‖ ≤ r) := by
  simp only [← mem_closedBall_zero_iff] at ha hb ⊢
  exact hc.mem (fun [_] => convex_closedBall ..) ha hb

theorem OnWay.trans (hc : OnWay a b c) (hd : OnWay a c d) : OnWay a b d :=
  hd.mem (fun [_] => convex_segment ..) (Ev.all (left_mem_segment ..)) hc

theorem OnWay.coord (h : OnWay x y z) (i : Fin 4) : OnWay (x i) (y i) (z i) := by
  evt [h]
  obtain ⟨p, q, hp, hq, he, hv⟩ := h
  exact ⟨p, q, hp, hq, he, congrFun hv i⟩

theorem OnWay.xx (h : OnWay x y z) : OnWay (xx x) (xx y) (xx z) := by
  evt [h]
  obtain ⟨p, q, hp, hq, he, hv⟩ := h
  exact ⟨p, q, hp, hq, he, congrArg Ribbon.xx hv⟩

end

/-- For nearby times, stay on deck along segment. -/
theorem Look.along (h : Look D A σ x) (h' : Look D A σ y)
    (he : Fleck (x 3) (y 3)) (hz : OnWay x y z) : Look D A σ z where
  toRide := h.toRide
  berth := {
    label := (hz.coord 0).norm h.berth.label h'.berth.label
    thin := hz.xx.norm h.berth.thin h'.berth.thin
    reach := reach_near h.berth.reach (he.seg (hz.coord 3))
  }

theorem Late.along (h : Late D A σ x) (h' : Late D A σ y)
    (he : Fleck (x 3) (y 3)) (hz : OnWay x y z) : Late D A σ z where
  toLook := h.toLook.along h'.toLook he hz
  late := (hz.coord 3).mem (s := Ici _) (fun [_] => convex_Ici ..) h.late h'.late

theorem Early.along (h : Early D A σ x) (h' : Early D A σ y)
    (he : Fleck (x 3) (y 3)) (hz : OnWay x y z) : Early D A σ z where
  toLook := h.toLook.along h'.toLook he hz
  early := (hz.coord 3).mem (s := Iic _) (fun [_] => convex_Iic ..) h.early h'.early

section
omit [Epoch]

/-- A step small even at cost squared. -/
structure Tiny (c : ℋ ℝ) (x y : ℋ (X 4)) : Prop where
  unit : K.g.Dom (1 : ℋ ℝ) c
  tight : ¬ K.Lo 0 (c ^ 2 * ‖y - x‖)

namespace Tiny

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} {c : ℋ ℝ}

theorem one (he : Fleck y x) : Tiny 1 x y :=
  ⟨.refl, by dominance only [he.not_lo]⟩

theorem move (h : Tiny c x y)
    (hf : ∀ z, OnWay x y z → K.g.Drift 1 f z (fun _ => c) c) :
    Fleck (f y) (f x) :=
  Fleck.of_not_lo (by dominance only [Gauge.Dom.self_norm.iso_segment hf, h.tight])

theorem step (h : Tiny c x y)
    (hf : ∀ z, OnWay x y z → K.g.Drift 1 f z (fun _ => c) 1) :
    Fleck (f y) (f x) :=
  h.move fun _ hz => (hf _ hz).mono h.unit

theorem jac_move (h : Tiny c x y) {g : ℋ (X 4 → X 4)}
    (hg : ∀ z, OnWay x y z → K.g.Drift 2 g z (fun _ => c) 1) :
    Fleck (jac g y) (jac g x) :=
  h.move fun z hz => by simpa only [one_mul] using ((hg z hz).along_jac_iso (l := 1) le_rfl).drift

end Tiny
end

/-! ## Across the width

`center` projects to axis; it's a tiny step even wrt shutter costs. -/

abbrev center (x : X 4) := ax (x 0) (x 3)

omit [Epoch] in
theorem across_bound (x : X 4) : ‖x - center x‖ ≤ ‖xx x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
  intro i
  cases i using tx_cases with
  | zero => simp [center, ax, ixt_zero]
  | last => simp [center, ax, ixt_last]
  | tx i =>
    simp only [Pi.sub_apply, center, ax, ixt_tx, Pi.zero_apply, sub_zero]
    exact norm_le_pi_norm (xx x) i

theorem Look.axis (h : Look D A σ x) : Look D A σ (center x) where
  toRide := h.toRide
  berth := {
    label := h.berth.label
    thin := by
      evt [h.berth.thin] with hx
      rw [center, ax, xx_ixt, norm_zero]
      exact (norm_nonneg _).trans hx
    reach := h.berth.reach
  }

theorem Early.axis (h : Early D A σ x) : Early D A σ (center x) :=
  ⟨h.toLook.axis, h.early⟩

theorem Late.axis (h : Late D A σ x) : Late D A σ (center x) :=
  ⟨h.toLook.axis, h.late⟩

theorem Early.across (h : Early D A σ x) (hy : OnWay (center x) x y) : Early D A σ y :=
  h.axis.along h (.refl _) hy

theorem Late.across (h : Late D A σ x) (hy : OnWay (center x) x y) : Late D A σ y :=
  h.axis.along h (.refl _) hy

namespace Look
variable (h : Look D A σ x)
include h

theorem width_dom : K.g.Dom (x - center x) A.c.s.width := by
  have : Ev (‖x - center x‖ ≤ 3 * A.c.s.width) :=
    h.berth.thin.mono fun a => (across_bound _).trans a
  dominance only [this]

theorem tiny [Ladder] : Tiny A.c.s.r⁻¹ (center x) x := by
  refine ⟨h.coin, ?_⟩
  dominance only [h.width_dom, h.sep.mono (fun a => a.2), h.width_pos, h.r_pos,
    Fleck.zero_iff.mp h.narrow]

end Look

theorem Ready.abeam [Steering] (h : Ready D A)
    (ht : Rail.Reach A t) (hu : Fleck u t) :
    Fleck (A.nominal.E u A.key) (A.nominal.E t A.key) := by
  obtain ⟨a, ha, ht⟩ := ht
  simpa only [add_sub_cancel_right] using
    ((h.pilot.halo ha (hu.trans ht)).trans
      (h.pilot.halo ha ht).symm).sub (Fleck.refl A.c.offset)

namespace Late

theorem warm (h : Late D A σ x) : ¬ Frost A (x 3) :=
  fun hf => hf (h.depth_lo h.time_bd).of_ordinary

variable [Ladder] [Steering]

theorem drift (h : Late D A σ x) :
    K.g.Drift 2 (emb D A σ D.p) x (fun _ => A.c.s.r⁻¹) 1 :=
  h.solid.base.drift.lower (show (2 : ℕ∞) ≤ 120 by decide)

/-- Axis control plus a tiny step across. -/
theorem halo (h : Late D A σ x) :
    Fleck (emb D A σ D.p x) (A.nominal.E (x 3) A.key) :=
  (h.tiny.step (fun _ hy => (h.across hy).drift.lower (by decide))).trans
    (h.axis.axis_halo.trans (h.abeam h.room.reach h.reclock))

theorem gear (h : Late D A σ x) :
    D.Gear A (x 3) (emb D A σ D.p x) (fun _ => D.R) (fun _ => id) :=
  h.eligible.gear h.room.reach h.warm h.halo

end Late

def velocity (L : Launch) (s : Ribbon.Span) (σ : Seed) (x : X 4) :=
  L.T (Rig.embedding L s σ x) ⬝ᵥ pd 3 (Rig.embedding L s σ) x

def forward (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) : ℋ (X 4 → ℝ) :=
  velocity (boat D A) A.c.s (σ D.p)

/-- Clock pairing against last column is uniformly positive. -/
def Forward (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) (x : ℋ (X 4)) :=
  Ev (0 < forward D A σ x) ∧ ordinary.Dom (1 : ℋ ℝ) (forward D A σ x)

namespace Late
variable [Ladder] [Steering]

theorem velocity_bound (h : Late D A σ x) :
    K.g.Drift 1 (forward D A σ) x (fun _ => A.c.s.r⁻¹) A.c.s.r⁻¹ := by
  have hc : K.g.Sym 1 (fun y => (boat D A).T (emb D A σ D.p y)) x
      (fun _ => A.c.s.r⁻¹) 1 :=
    (h.gear.clock.low.of_ordinary.lower (show (1 : ℕ∞) ≤ 214 by decide)).comp
      (f := emb D A σ D.p) (x := x) (h.drift.lower (by decide)).fits_one
  have hd := h.drift.pd (l := 1) 3 le_rfl
  simpa only [one_mul] using! (hc.bilinear hd (dotCLM _)).drift

theorem forward_ok (h : Late D A σ x) : Forward D A σ x := by
  have he : Fleck (forward D A σ x)
      (deriv ((σ D.p).slide A.c.s (x 0)) (x 3)) := by
    refine (h.tiny.move (fun _ hy => (h.across hy).velocity_bound)).trans (Fleck.of_eq ?_)
    evt [h.axis.tide, h.axis.solid.compact.uc 1 (show (1 : ℕ∞) ≤ 1 from le_rfl)]
      with ht hd
    exact ht.self_of_nhds.clock (hd.differentiableAt (by decide))
  exact nearby_lower he h.axis.tick_ok

end Late

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck
