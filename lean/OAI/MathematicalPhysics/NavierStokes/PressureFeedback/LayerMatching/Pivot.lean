module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Spindle.Green
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DeepLedger
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.LayerNaturality
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.NonlinearStackPrice
import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.StressTransfer
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.Structure
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.AsymptoticField.MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LayerMatching

open Analysis.AsymptoticField Set
open PressureFeedback NonlinearStack
open scoped FastCol Asymptotic.FastAngles Matrix Matrix.Norms.Elementwise

/-! ## Schedule -/

section Clipping

open MovingDomain

variable [Scale] {I : Type} [Fintype I] {J : ℕ}

/-- A clipped schedule at this leg's prices and depth. -/
structure Schedule (E : Estate) (b : Banner I J) (t : Terms J) : Prop where
  estate : E.OK
  pass : Pass b E
  ok : t.OK
  ell : t.ell = b.ell
  precision (j) : t.a j ≤ 10 ^ 15 * E.p
  slow (i) : b.Slow E.dx (Geo.rod E.d) i (t.a i.castSucc)
  crew (i) : ∃ c, E.g ≤ c ∧ 100000 * c ≤ t.p i ∧ Crew b E.d i c

/-! ## Numerical clip -/

private def ceiling (P : ℝ) (j : Node J) : ℝ :=
  10 ^ 12 * (150 * P - j.val * P)

private def clip (t : Terms J) (P : ℝ) : Terms J :=
  { t with
    p := fun i => min (t.p i) P
    q := min t.q P
    a := fun j => min (t.a j) (ceiling P j)
    h := fun i => min (t.a i.castSucc) (ceiling P i.castSucc) }

variable {t : Terms J}

private theorem clip_precision {P : ℝ} (hp : 0 < P) (j) : (clip t P).a j ≤ 10 ^ 15 * P := by
  apply (min_le_right ..).trans
  unfold ceiling
  apply Real.exp_le_exp.mp
  trop [lin% hp, lin% show (0 : ℝ) ≤ j.val * P by positivity]

private theorem clip_floor (ht : t.OK) {P : ℝ} (hp : 0 < P) (slots : J < 128) (j) :
    100000 * (clip t P).total ≤ (clip t P).a j := by
  apply le_min
  · refine le_trans ?_ (ht.floor j)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)
  have J₀ : (J : ℝ) + 2 ≤ 129 := by exact_mod_cast Nat.add_le_add_right (Nat.le_pred_of_lt slots) 2
  have h : (clip t P).total ≤ 129 * P := by
    exact (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)).trans
      (mul_le_mul_of_nonneg_right J₀ hp.le)
  have j₀ : (j.val : ℝ) ≤ (J : ℝ) + 2 := by exact_mod_cast j.isLt.le
  unfold ceiling
  apply Real.exp_le_exp.mp
  trop [lin% h, lin% hp, lin% mul_le_mul_of_nonneg_right (j₀.trans J₀) hp.le]

private theorem clip_ok (ht : t.OK) {P : ℝ} (hp : 0 < P) (slots : J < 128) :
    (clip t P).OK := by
  have shrink {n : ℝ} (hn : 0 ≤ n) (i : Slot J) :
      (clip t P).a i.succ + n * tax ((clip t P).p i) ≤ t.a i.succ + n * tax (t.p i) :=
    add_le_add (min_le_left ..) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)) hn)
  refine {
    norm_ell := ht.norm_ell
    p_pos := fun i => lt_min (ht.p_pos i) hp
    q_pos := lt_min ht.q_pos hp
    floor := clip_floor ht hp slots
    amp_lo := ?_
    amp_hi := fun _ => le_rfl
    gap := fun i => (shrink (by norm_num) i).trans (ht.gap i)
  }
  intro i
  apply le_min
  · exact ((shrink (by norm_num) i).trans (ht.amp_lo i)).trans (ht.amp_hi i)
  calc
    _ ≤ ceiling P i.succ + 50 * tax P :=
      add_le_add (min_le_right ..) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)) (by norm_num))
    _ ≤ ceiling P i.castSucc := by
      unfold ceiling tax
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_mul]
      apply Real.exp_le_exp.mp
      trop [lin% hp]

/-! ## Apply the leg depth and rates -/

variable {E : Estate} {b : Banner I J} {i : Slot J}

omit [Scale] in
theorem load_pos {d : ℝ} (hd : 0 < d) (j) : 0 < load d j := by
  unfold load
  split
  · exact pow_pos hd _
  · exact one_pos

theorem Estate.OK.norm_diag (e : E.OK) (j) :
    ‖Banner.diag (Geo.rod E.d) j‖ = (load E.d j)⁻¹ := by
  unfold Banner.diag load
  split
  · rw [norm_inv, norm_pow, Geo.norm_rod e.d]
  · rw [norm_one, inv_one]

theorem Crew.mono {d D c : ℝ} (h : Crew b d i c) (hd : 0 < d) (hD : d ≤ D) :
    Crew b D i c := by
  have h' {p : ℝ} {j} :
      Real.exp p * load d j ≤ Real.exp p * load D j := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    unfold load
    split
    · exact pow_le_pow_left₀ hd.le hD _
    · exact le_rfl
  exact {
    angle := h.angle
    grad := fun k hk x hx j => (h.grad k hk x hx j).trans h'
    variation := fun k hk x hx y hy j => (h.variation k hk x hx y hy j).trans h'
    min_pitch := h.min_pitch
  }

private theorem reprice (e : E.OK) (v : Pass b E) {a a' : ℝ} (ha : 0 < a) (haa : a ≤ a')
    (h : b.Slow b.dx 1 i a') : b.Slow E.dx (Geo.rod E.d) i a := by
  obtain ⟨_, _, w⟩ := v.warrant
  refine ⟨ha, fun j => ?_, fun k j hk x hx => ?_⟩
  · have use := h.label j
    rw [Banner.diag_one, mul_one, norm_mul] at use
    have rate : ‖E.dx j‖ ≤ load E.d j * ‖b.dx j‖ := by
      by_cases hj : j = 2
      · subst j
        rw [load, ite_eq_left rfl]
        trop [e.d, e.depth, lin% e.p, e.vert, w.dx 2]
      · rw [load, ite_eq_right hj, one_mul, v.horiz j hj]
    rw [norm_mul, norm_mul, e.norm_diag]
    trop [load_pos e.d j, rate, use, lin% haa]
  · have use := h.earlier k j hk x hx
    rw [Banner.diag_one, mul_one] at use
    have lo : 1 ≤ load E.d j := by
      unfold load
      split
      · trop [e.depth, lin% e.p]
      · exact le_rfl
    rw [norm_mul, e.norm_diag]
    trop [use, lo, lin% haa]

theorem Pass.schedule (e : E.OK) (v : Pass b E) : ∃ t, Schedule E b t := by
  obtain ⟨d, hD, w⟩ := v.warrant
  obtain ⟨t, ht, ell, slow, crew⟩ := w.terms
  have ok := clip_ok ht e.p w.slots
  exact ⟨clip t E.p, {
    estate := e
    pass := v
    ok := ok
    ell := ell
    precision := clip_precision e.p
    slow := fun i => reprice e v (ok.a_pos i.castSucc) (min_le_left ..) (slow i)
    crew := fun i =>
      let ⟨c, g, p, q, h⟩ := crew i
      ⟨c, g, le_min p q, h.mono w.D_pos hD⟩
  }⟩

/-! ## A world at estate rates -/

theorem Pass.small_box (v : Pass b E) (y : AsymptoticVector3) : ‖b.dx * y‖ ≤ ‖E.dx * y‖ :=
  Banner.dx_le v.rates y

/-- The solver world (smaller label domain than the `stage`). -/
def Estate.pocket (E : Estate) (b : Banner I J) : World I :=
  { E.stage b with W := b.W }

theorem Pass.fits (e : E.OK) (v : Pass b E) : b.Fits (E.pocket b) where
  ok := v.ok
  world :=
    let h := e.stage v
    {
      bt := h.bt
      dx := h.dx
      da := h.da
      start := h.start
      ord := h.ord
      span := h.span
      u_add := h.u_add
      w_add := fun hx hy => v.ok.w_add hx (lt_of_le_of_lt (v.small_box _) hy)
      ne := v.ok.ne
    }
  W := rfl
  rates := v.rates
  angles := rfl

theorem Crew.fast {c p : ℝ} (e : E.OK) (h : Crew b E.d i c)
    (hc : 0 < c) (hp : 2 * c ≤ p) : b.Fast (Geo.rod E.d) i p where
  nn := le_trans (mul_nonneg (by norm_num) hc.le) hp
  own k j hk x hx := by
    rw [mul_right_comm, norm_mul, e.norm_diag]
    trop [h.angle k hk, h.grad k hk x hx j, load_pos e.d j, lin% hp]

theorem Schedule.fast (h : Schedule E b t) (i) : b.Fast (Geo.rod E.d) i (t.p i) := by
  obtain ⟨c, g, p, k⟩ := h.crew i
  have hc := h.estate.g.trans_le g
  exact k.fast h.estate hc ((mul_le_mul_of_nonneg_right (by norm_num) hc.le).trans p)

end Clipping

/-!
## Static units for deep solver pricing

In the deep piece use apron `Stock` with constant multipliers,
R=1. The second, large, multiplier Q records depth gain after
paying solver costs/degradation. Its log in this file is u.
-/

section Pocket

open MovingDomain
open DifferentialLayer Real

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A]

/-- Flat depth unit; gain exp u. -/
def tender (u : ℝ) : LayerSplice.Stock A :=
  ⟨fun _ b => (Gauge.norm A).shift (-(b * u))⟩

namespace Tender

variable {u r : ℝ}

theorem test {a b} {x : A} : ((tender u).test a b).B x r ↔ ‖x‖ ≤ exp (r - b * u) := by
  rw [sub_eq_add_neg]
  rfl

open scoped Topology in
theorem ok [Scale] [NormOneClass A] [NormedAlgebra 𝓡 A] (hu : 0 ≤ u) :
    (Stock.OK (tender u : LayerSplice.Stock A)) where
  radial {a b x r} h := by
    have lim : Filter.Tendsto (fun s : ℝ => exp (s - b * u)) (𝓝[>] r) (𝓝 (exp (r - b * u))) :=
      (continuous_id.sub continuous_const).rexp.continuousWithinAt
    exact test.mpr (ge_of_tendsto lim ((Filter.eventually_mem_set.mpr self_mem_nhdsWithin).mono
      fun s hs => test.mp (h s hs)))
  closed a b r := by
    simp only [test]
    exact isClosed_le continuous_norm continuous_const
  smul _ _ _ _ _ _ hc hx := test.mpr <| (norm_smul_le ..).trans (by trop [hc, test.mp hx])
  one := test.mpr (by simp)
  mul _ _ _ _ _ _ _ _ hx hy := test.mpr <| (norm_mul_le ..).trans (by
    rw [Int.cast_add, add_mul]
    trop [test.mp hx, test.mp hy])
  weaken _ _ _ _ _ _ hx h _ := test.mpr (by
    trop [test.mp hx, lin% mul_le_mul_of_nonneg_right (Int.cast_le.mpr h) hu])
  compare a b c d := ⟨d * u - b * u, fun _ _ hx => test.mpr (by dsimp only [id]; trop [test.mp hx])⟩
  bound _ _ hx := by simpa using test.mp hx

private theorem vec {b} {x : DifferentialLayer.Vec A} :
    ((tender u).test 0 b).vec.B x r ↔ ‖x‖ ≤ exp (r - b * u) := by
  rw [pi_norm_le_iff_of_nonneg (exp_pos _).le]
  exact forall_congr' fun _ => test

private theorem mat {b} {x : DifferentialLayer.Mat3 A} :
    ((tender u).test 0 b).mat3.B x r ↔ ‖x‖ ≤ exp (r - b * u) := by
  rw [Matrix.norm_le_iff (exp_pos _).le]
  exact forall_congr' fun _ => forall_congr' fun _ => test

private theorem deformation {b} {x : DifferentialLayer.Defo A} :
    ((tender u).test 0 b).defo.B x r ↔ ‖x‖ ≤ exp (r - b * u) := by
  rw [Prod.norm_def, max_le_iff]
  exact and_congr mat mat

theorem frame {x : DifferentialLayer.Defo A} : (tender u).F.B x r ↔ ‖x‖ ≤ exp r := by
  simpa using! deformation (u := u) (b := 0) (r := r) (x := x)

theorem dF {x : DifferentialLayer.Defo A} : (tender u).dF.B x r ↔ ‖x‖ ≤ exp (r - u) := by
  simpa using! deformation (u := u) (b := 1) (r := r) (x := x)

theorem shift {x : DifferentialLayer.Vec A} : (tender u).shift.B x r ↔ ‖x‖ ≤ exp (r - u) := by
  simpa using! vec (u := u) (b := 1) (r := r) (x := x)

theorem stress {x : DifferentialLayer.Mat3 A} : (tender u).S.B x r ↔ ‖x‖ ≤ exp (r - 2 * u) := by
  simpa using! mat (u := u) (b := 2) (r := r) (x := x)

theorem state {x : DifferentialLayer.State A} : (tender u).X.B x r ↔ ‖x‖ ≤ exp (r - u) := by
  rw [Prod.norm_def, max_le_iff]
  refine and_congr (shift (u := u)) ?_
  simpa using test (a := 2) (u := u) (b := 1) (r := r) (x := x.2)

theorem knob {x : LayerSplice.Knob A} : (tender u).knob.B x r ↔ ‖x‖ ≤ exp (r - u) := by
  rw [Prod.norm_def, max_le_iff]
  exact and_congr (shift (u := u)) state

theorem residual {x : DifferentialLayer.State A}
    {c : DifferentialLayer.Cell A} (h : ((tender u).res c).B x r) :
    ‖x‖ ≤ exp (r - u) := by
  let y := LayerSplice.Stock.onState c.avg x
  have hy : ‖y‖ ≤ exp (r - u) := state.mp h.1
  have hd : ‖x - y‖ ≤ exp (r - u) := state.mp h.2
  exact um_pass hd hy

private theorem cost {f : A → A} (h : (Gauge.norm A).Cost (Gauge.norm A) f r) (a b) :
    ((tender u).test a b).Cost ((tender u).test a b) f r :=
  fun _ _ hx => test.mpr ((h (test.mp hx)).mono (by exact le_of_eq (by abel)))

theorem law [Scale] {I : Type} [Fintype I] [DecidableEq I]
    {w : World I} {J : ℕ} {s : Score w J} {p gap : ℝ} {i}
    (h : s.OK) (c : s.Cost i p gap) :
    CellLaw (tender u) (s.cell i) p gap :=
  let g := h.cellGood c
  h.cellLaw c (cost g.bound_avg)
    (fun a b j => cost (g.bound_d j) a b)
    (fun a b j => cost (g.small j) a b)
    (fun a b _ => cost g.bound_prim a b)

end Tender

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
variable {E : Estate} {b : Banner I J} {t : Terms J}

/-- Depth gain used on the pocket. -/
def Estate.gain (E : Estate) : ℝ :=
  log E.d - 10 ^ 20 * E.p

theorem Estate.OK.gain (e : E.OK) : exp E.gain = E.d / exp (10 ^ 20 * E.p) := by
  rw [Estate.gain, exp_sub, exp_log e.d]

theorem Estate.OK.good_gain (e : E.OK) : 0 ≤ E.gain := by
  apply exp_le_exp.mp
  trop [e.gain, e.depth, lin% e.p]

/-- Pocket score (solver world). -/
def Estate.score (E : Estate) (b : Banner I J) : Score (E.pocket b) J :=
  b.score (E.pocket b) (Geo.rod E.d)

theorem Pass.score (e : E.OK) (p : Pass b E) : (E.score b).OK :=
  (p.fits e).score (cpowN_pos _)

namespace Schedule

variable (h : Schedule E b t)
include h

theorem score : (E.score b).OK := h.pass.score h.estate

theorem cost (i) : (E.score b).Cost i (t.p i) (t.a i.castSucc) :=
  (h.pass.fits h.estate).cost (h.fast i) (h.slow i)

theorem setup : Setup (E.score b).stack (tender E.gain) t :=
  h.score.setup h.ok (Tender.ok h.estate.good_gain) h.ell fun i =>
    Tender.law h.score (h.cost i)

end Schedule

end Pocket

/-!
## Slot inversion

Single frozen layer for deep leg solver. With pure incoming
deformation $F$ and otherwise zero frozen inputs, the Gram
$G=F_1^t F_1$ uses an angle-independent matrix, and
$F_1^t F_2$ is symmetric (no background vorticity).
Stripping off means, the pivot reads

    r = G u - b P
    t = b · u

with $b$ the fast derivatives. Given the slot Green operator (for
the Laplacian with $W = G^{-1}$) we construct the apron seat:
right inverse, locality, prices and shift equivariance (for probe
grading). Transmission at this seat is just averaging.

See `Fitted.mount`.
-/

namespace Lathe

open SymbolAlgebra DifferentialLayer Matrix Spindle
open Real (exp exp_pos exp_le_exp)

/-! ## Algebra -/

section

variable {A : Type} [CommRing A]
variable (d : DifferentialLayer.Cell A) (F : DifferentialLayer.Defo A)
  (W : DifferentialLayer.Mat3 A) (T : A → A)

private def fixMean (x r : A) := x + d.avg (r - x)

private def rhs (r : DifferentialLayer.State A) := r.2 - DifferentialLayer.divergence d.b (W *ᵥ r.1)
private def free (r : DifferentialLayer.State A) := T (rhs d W r)
private def tryspeed (r : DifferentialLayer.State A) :=
    W *ᵥ (r.1 + DifferentialLayer.grad d.b (free d W T r))

/-- Solve first without caring for means (pressure from the divergence equation),
then set means from RHS. -/
private def repair (r : DifferentialLayer.State A) : DifferentialLayer.State A :=
  (fun j => fixMean d (tryspeed d W T r j) (r.1 j),
   fixMean d (free d W T r) r.2)

variable {d F W T}

private theorem repair_pack (l : d.Laws)
    {G} (i : G * W = 1) (st : d.SlowM G) {r : DifferentialLayer.State A}
    (green : d.slow (Spindle.lap d W (free d W T r) - rhs d W r)) :
    let z := repair d W T r
    d.frozen.pack (d.avg ∘ z.1) (G *ᵥ z.1) (DifferentialLayer.divergence d.b z.1) z.2 = r := by
  have avg (x r) : d.avg (fixMean d x r) = d.avg r := by
    rw [fixMean, map_add, l.avg_avg, map_sub, add_sub_cancel]
  have b (j x r) : d.b j (fixMean d x r) = d.b j x := by
    rw [fixMean, map_add, l.b_avg, add_zero]
  have osc {x y} (h : d.slow (x - y)) : d.osc x + d.avg y = y := by
    unfold Cell.slow at h
    rw [map_sub] at h
    rw [Cell.osc, sub_eq_iff_eq_add.mp h]; abel
  intro z
  let v := tryspeed d W T r
  let p := free d W T r
  have mv : G *ᵥ v = r.1 + DifferentialLayer.grad d.b p := by
    dsimp only [v, tryspeed]
    rw [mulVec_mulVec, i, one_mulVec]
  have gm : d.Slow (G *ᵥ z.1 - DifferentialLayer.grad d.b p - r.1) := by
    rw [sub_right_comm, sub_sub, ← mv, ← mulVec_sub]
    refine l.slow_mulVec st fun j => ?_
    change d.slow (fixMean d (v j) (r.1 j) - v j)
    rw [fixMean, add_sub_cancel_left]
    exact l.slow_avg _
  have tr : d.slow (DifferentialLayer.divergence d.b z.1 - r.2) := by
    have dv : DifferentialLayer.divergence d.b z.1 = DifferentialLayer.divergence d.b v :=
      Finset.sum_congr rfl fun _ _ => b ..
    rw [dv]
    have eq : DifferentialLayer.divergence d.b v - r.2 = Spindle.lap d W p - rhs d W r := by
      change DifferentialLayer.divergence d.b (W *ᵥ (r.1 + DifferentialLayer.grad d.b p)) - _ = _
      rw [mulVec_add]
      unfold rhs Spindle.lap DifferentialLayer.divergence
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      abel
    exact eq ▸ green
  refine Prod.ext (funext fun j => ?_) ?_
  · change d.avg (fixMean d (v j) (r.1 j)) +
      d.osc ((G *ᵥ z.1) j - d.b j (fixMean d p r.2)) = _
    rw [avg, b, add_comm]
    exact osc (gm j)
  · change d.osc (DifferentialLayer.divergence d.b z.1) + d.avg (fixMean d p r.2) = _
    rw [avg]
    exact osc tr

open Cell

private theorem km0 (d : DifferentialLayer.Cell A) : d.km 0 = 1 := by rw [km,
    h_zero, DifferentialLayer.jacobian_zero, add_zero]

private theorem child0 (hp : d.parent F = F) : d.fChild F 0 = F := by
  simp [fChild, hp, km0, DifferentialLayer.jacobian_zero]

variable [Algebra ℚ A]

private theorem quad0 (d : DifferentialLayer.Cell A) (G B v) :
    d.fcQuad G B 0 v = 0 ∧ d.fcQuad G B v 0 = 0 := by
  simp [fcQuad, h_zero, DifferentialLayer.jacobian_zero]

private theorem fc0 (d : DifferentialLayer.Cell A) (G B) : d.fc G B 0 = 0 := by
  simp [fc, (quad0 ..).1,
    fcLin, h_zero]

-- Pivot at zero becomes momentum-divergence with means.
private theorem lin0 (hp : d.parent F = F)
    (hb : DifferentialLayer.beta F = 0) (z : DifferentialLayer.State A) :
    d.lin F 0 0 0 0 z =
      d.frozen.pack (d.avg ∘ z.1) (DifferentialLayer.gram F *ᵥ z.1)
        (DifferentialLayer.divergence d.b z.1) z.2 := by
  have det : d.frozen.linDetRate 0 z.1 = DifferentialLayer.divergence d.b z.1 := by
    rw [linDetRate, DifferentialLayer.jacobian_zero,
      mul_zero, zero_add, km0, adjugate_one, one_mul]
    rfl
  simp only [lin, hp, hb, linFc,
    fc0, (quad0 ..).1, (quad0 ..).2, fcLin, zero_mulVec,
    DifferentialLayer.force_zero, DifferentialLayer.post_zero, add_zero, zero_add, sub_zero, det]

private theorem fRes0 (d : DifferentialLayer.Cell A) (F) : d.fRes F 0 0 0 = 0 := by
  simp [fRes, fc0, DifferentialLayer.force_zero,
    detRate, DifferentialLayer.jacobian_zero,
    pack, DifferentialLayer.grad_zero, osc_zero]

end

/-! ## Specification and result -/

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}

abbrev Back (A : Type) [NormedAddCommGroup A] [NormedSpace 𝓡 A] :=
  DifferentialLayer.State A →L[𝓡] LayerSplice.Knob A

def seat (F : DifferentialLayer.Defo w.Sym) (L : Back w.Sym) : Seat w.Sym where
  F := F
  m := 0
  X := 0
  back := L

variable (s : Score w J) (i : Slot J) (F : DifferentialLayer.Defo w.Sym)

/-- Frozen assumptions. -/
structure Fitted (W : DifferentialLayer.Mat3 w.Sym) (c : ℝ) : Prop extends Safe s i W c where
  cost : ∃ gap, s.Cost i (2 * c) gap
  normW : ‖W‖ ≤ exp (10 * c)
  normF : ‖F‖ ≤ exp (10 * c)
  earlyF : DifferentialLayer.DPred (s.Early 0) F
  skew : DifferentialLayer.beta F = 0
  inverse : DifferentialLayer.gram F * W = 1

/-- Frozen slot certificate. -/
structure Ready (u p q : ℝ) (L : Back w.Sym) : Prop where
  ready : (seat F L).Ready (tender u) (s.cell i) (s.stack.compactAt i.succ) p q
  seam : (s.cell i).fChild F 0 = F
  launch (r) : (L r).1 = 0
  shift (a r) : L (DifferentialLayer.mapS (w.shift a) r) =
    (DifferentialLayer.mapV (w.shift a) (L r).1, DifferentialLayer.mapS (w.shift a) (L r).2)

/-! ## Building the linear operator with prices, locality and shifts -/

/-- Invariants through scalar steps of the solution map, including log cost. -/
private structure Wire (f : DifferentialLayer.State w.Sym → w.Sym) (a : ℝ) : Prop where
  add (r t) : f (r + t) = f r + f t
  smul (x : 𝓡) (r) : f (x • r) = x • f r
  shift (v r) : f (DifferentialLayer.mapS (w.shift v) r) = w.shift v (f r)
  cost (r) : ‖f r‖ ≤ exp a * ‖r‖
  localize {r} : DifferentialLayer.SPred (s.stack.compactAt i.succ) r → s.stack.compactAt i.succ (f r)

variable {s i F}
variable {f g : DifferentialLayer.State w.Sym → w.Sym} {a b c : ℝ}

namespace Wire

private theorem mono (hf : Wire s i f a) (h : a ≤ b) : Wire s i f b :=
  { hf with
    cost := fun r => (hf.cost r).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (norm_nonneg _)) }

private theorem source (ha : 0 ≤ a) (j) : Wire s i (fun r => r.1 j) a :=
  mono ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun r => by simpa using (norm_le_pi_norm r.1 j).trans (norm_fst_le r),
    fun h => h.1 j⟩ ha

private theorem last (ha : 0 ≤ a) : Wire s i (fun r => r.2) a :=
  mono ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun r => by simpa using norm_snd_le r, fun h => h.2⟩ ha

variable (hs : s.OK)
include hs

private theorem plus (hf : Wire s i f a) (hg : Wire s i g a) :
    Wire s i (fun r => f r + g r) a where
  add r t := by rw [hf.add, hg.add, add_add_add_comm]
  smul x r := by rw [hf.smul, hg.smul, smul_add]
  shift v r := by rw [hf.shift, hg.shift, map_add]
  cost r := um_add (hf.cost _) (hg.cost _)
  localize h := (Stack.Structure.compact_inv hs.stackLaws _).add (hf.localize h) (hg.localize h)

private theorem neg (hf : Wire s i f a) : Wire s i (fun r => -f r) a where
  add r t := by rw [hf.add, neg_add]
  smul x r := by rw [hf.smul, smul_neg]
  shift v r := by rw [hf.shift, map_neg]
  cost r := (norm_neg _).trans_le (hf.cost _)
  localize h := (Stack.Structure.compact_inv hs.stackLaws _).neg (hf.localize h)

private theorem sub (hf : Wire s i f a) (hg : Wire s i g a) :
    Wire s i (fun r => f r - g r) a := by
  simpa only [sub_eq_add_neg] using hf.plus hs (hg.neg hs)

private theorem sum {f : Fin 3 → DifferentialLayer.State w.Sym → w.Sym} (hf : ∀ j, Wire s i (f j) a) :
    Wire s i (fun r => ∑ j, f j r) a := by
  simp only [Fin.sum_univ_three]
  exact ((hf 0).plus hs (hf 1)).plus hs (hf 2)

end Wire

private theorem norm_avg (f : w.Sym) : ‖(s.cell i).avg f‖ ≤ ‖f‖ :=
  Score.avg_induction (P := fun x => ‖x‖ ≤ ‖f‖)
    (fun _ _ _ h => (A.norm_avg ..).trans h) le_rfl

private theorem Wire.avg (hs : s.OK) (hf : Wire s i f a) :
    Wire s i (fun r => (s.cell i).avg (f r)) a where
  add r t := by rw [hf.add, map_add]
  smul x r := by
    rw [hf.smul, s.smul_avg]
  shift v r := by rw [hf.shift]; exact ((hs.shiftHom i v).avg _).symm
  cost r := (norm_avg _).trans (hf.cost _)
  localize hr := ⟨(hs.pref_inv le_rfl).avg (hf.localize hr).1,
    (hs.ideal i).avg (hf.localize hr).2⟩

private theorem Wire.fix (hs : s.OK) (hf : Wire s i f a) (hg : Wire s i g a) :
    Wire s i (fun r => fixMean (s.cell i) (f r) (g r)) a :=
  hf.plus hs ((hg.sub hs hf).avg hs)

namespace Fitted

variable {W : DifferentialLayer.Mat3 w.Sym} (h : Fitted s i F W c)
include h

private theorem cost_fast (j) (f : w.Sym) : ‖(s.cell i).b j f‖ ≤ exp (2 * c) * ‖f‖ := by
  obtain ⟨_, cost⟩ := h.cost
  by_cases hr : f = 0
  · simp [hr]
  have pos := norm_pos_iff.mpr hr
  exact (Gauge.norm_B.mp (h.score.desk_norm.cost_fast cost j
    (Gauge.norm_B.mpr (Real.exp_log pos).symm.le))).trans
      (by rw [Real.exp_add, Real.exp_log pos, mul_comm])

private theorem wire_fast (hf : Wire s i f a) (j) :
    Wire s i (fun r => (s.cell i).b j (f r)) (a + 2 * c) where
  add r t := by rw [hf.add, map_add]
  smul x r := by
    rw [hf.smul]
    exact (h.score.curved_fast i j).real ..
  shift v r := by rw [hf.shift]; exact ((h.score.shiftHom i v).b j _).symm
  cost r := (h.cost_fast j _).trans (by trop [hf.cost r])
  localize hr := ⟨(h.score.pref_inv le_rfl).b j (hf.localize hr).1,
    (h.score.ideal i).b j (hf.localize hr).2⟩

private theorem wire_mul (hf : Wire s i f a) (j k) :
    Wire s i (fun r => W j k * f r) (a + 10 * c) where
  add r t := by rw [hf.add, mul_add]
  smul x r := by rw [hf.smul, mul_smul_comm]
  shift v r := by
    have e : w.shift v (W j k) = W j k := by
      refine h.score.world.ext fun p hp => ?_
      rw [h.score.world.shift_apply _ _ hp]
      exact h.score.world.eq_of_indep hp fun _ _ => h.early j k _ (Fin.zero_le _)
    rw [hf.shift, map_mul, e]
  cost r := (norm_mul_le ..).trans (by
    trop [hf.cost r, (Matrix.norm_le_iff (exp_pos _).le).mp h.normW j k])
  localize hr :=
    Stack.Structure.compact_mul h.score.stackLaws
      (Score.pref_mono (h.score.pref_zero_iff.mpr (h.early j k)) (Fin.zero_le _))
      (hf.localize hr)

private theorem wire_mat {u : DifferentialLayer.State w.Sym → DifferentialLayer.Vec w.Sym}
    (hu : ∀ k, Wire s i (fun r => u r k) a) (j) :
    Wire s i (fun r => (W *ᵥ u r) j) (a + 10 * c) :=
  Wire.sum h.score fun k => h.wire_mul (hu k) j k

private theorem wire_rhs : Wire s i (rhs (s.cell i) W) (12 * c) := by
  have nn := h.pos
  refine Wire.sub h.score (Wire.last (by positivity)) ?_
  have wr j := h.wire_fast
    (h.wire_mat (u := Prod.fst) (Wire.source (le_refl 0)) j) j
  exact (Wire.sum h.score wr).mono (by apply exp_le_exp.mp; trop)

variable {T : w.Sym → w.Sym} (green : Green s i W c T)
include green

private theorem wire_free : Wire s i (free (s.cell i) W T) (312 * c) where
  add r t := by unfold free; rw [h.wire_rhs.add, green.add]
  smul x r := by unfold free; rw [h.wire_rhs.smul, green.smul]
  shift v r := by unfold free; rw [h.wire_rhs.shift, green.shift]
  cost r := (green.cost _).trans (by trop [h.wire_rhs.cost r])
  localize hr := green.compact (h.wire_rhs.localize hr)

private theorem wire_speed (j) :
    Wire s i (fun r => (repair (s.cell i) W T r).1 j) (324 * c) := by
  have nn := h.pos
  refine Wire.fix h.score ?_ (Wire.source (by positivity) _)
  let u (r : DifferentialLayer.State w.Sym) := r.1 +
    DifferentialLayer.grad (s.cell i).b (free (s.cell i) W T r)
  exact (h.wire_mat (u := u) (fun k =>
    (Wire.source (by positivity) k).plus h.score (h.wire_fast (h.wire_free green) k)) j).mono
      (by apply exp_le_exp.mp; trop)

private theorem wire_pressure :
    Wire s i (fun r => (repair (s.cell i) W T r).2) (324 * c) := by
  have nn := h.pos
  exact Wire.fix h.score ((h.wire_free green).mono (by apply exp_le_exp.mp; trop [lin% nn]))
    (Wire.last (by positivity))

private theorem repair_cost (r) :
    ‖repair (s.cell i) W T r‖ ≤ exp (324 * c) * ‖r‖ :=
  max_le ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => (h.wire_speed green j).cost r)
    ((h.wire_pressure green).cost r)

private theorem as_map :
    ∃ L : Back w.Sym, ∀ r, L r = (0, repair (s.cell i) W T r) := by
  let lm : DifferentialLayer.State w.Sym →ₗ[𝓡] LayerSplice.Knob w.Sym := {
    toFun r := (0, repair (s.cell i) W T r)
    map_add' r t := Prod.ext (zero_add _).symm <|
      Prod.ext (funext fun j => (h.wire_speed green j).add r t) ((h.wire_pressure green).add r t)
    map_smul' x r := Prod.ext (smul_zero _).symm <|
      Prod.ext (funext fun j => (h.wire_speed green j).smul x r) ((h.wire_pressure green).smul x r)
  }
  refine ⟨lm.mkContinuous (exp (324 * c)) ?_, fun _ => rfl⟩
  intro r
  rw [Prod.norm_def]
  exact max_le ((norm_zero).trans_le (by positivity)) (h.repair_cost green r)

/-! ## The apron seat -/

omit green in
private theorem slowF : (s.cell i).SlowM F.1 ∧ (s.cell i).SlowM F.2 :=
  ⟨fun j k => ((h.earlyF.1 j k).mono (Fin.zero_le _)).slow,
    fun j k => ((h.earlyF.2 j k).mono (Fin.zero_le _)).slow⟩

omit green in
private theorem parent : (s.cell i).parent F = F :=
  Prod.ext (Matrix.ext h.slowF.1) (Matrix.ext h.slowF.2)

private theorem right {r} (hr : DifferentialLayer.SPred (s.stack.compactAt i.succ) r) :
    (s.cell i).lin F 0 0 0 0 (repair (s.cell i) W T r) = r := by
  rw [lin0 h.parent h.skew]
  refine repair_pack (h.score.laws i) h.inverse ?_ (green.inverse (h.wire_rhs.localize hr))
  intro j k
  change (s.cell i).slow (∑ m, F.1 m j * F.1 m k)
  exact Cell.slow_sum (fun _ _ =>
    (h.score.laws i).slow_mul (h.slowF.1 ..) (h.slowF.1 ..))

variable {u p q : ℝ} {L : Back w.Sym}

private theorem pivot (e : ∀ r, L r = (0, repair (s.cell i) W T r)) (hp : 324 * c ≤ p) :
    (seat F L).Pivot (tender u) (s.cell i) (s.stack.compactAt i.succ) p where
  right {x _} hx _ := by
    change (seat F L).pivot _ (L x) = _
    rw [e]
    exact h.right green hx
  localize {x _} hx _ := by
    change KPred _ (L x)
    rw [e]
    exact ⟨fun _ => (Stack.Structure.compact_inv h.score.stackLaws _).zero,
      fun j => (h.wire_speed green j).localize hx, (h.wire_pressure green).localize hx⟩
  cost {x _} _ hx := by
    refine Tender.knob.mpr ?_
    change ‖L x‖ ≤ _
    rw [e, Prod.norm_def]
    refine max_le ((norm_zero).trans_le (exp_pos _).le) ((h.repair_cost green x).trans ?_)
    trop [Tender.residual hx, lin% hp]
  add _ _ _ _ _ _ _ := map_add L _ _
  smul _ _ _ _ _ := map_smul L _ _

omit h green

private theorem sigma : (seat F L).sigma (s.cell i) = 0 := by
  simp [Seat.sigma, seat, Cell.fStress, Cell.fSlip]

private theorem send (S) :
    (seat F L).send (s.cell i) S = S.map (s.cell i).avg := by
  simp [Seat.send, seat, Cell.linStress,
    DifferentialLayer.odot, Cell.fSlip]

include h green

private theorem ready (e : ∀ r, L r = (0, repair (s.cell i) W T r))
    (hp : 324 * c ≤ p) (hq : 0 ≤ q) :
    (seat F L).Ready (tender u) (s.cell i) (s.stack.compactAt i.succ) p q where
  toPivot := h.pivot green e hp
  fRes := fRes0 ..
  knob_loc :=
    let z := (Stack.Structure.compact_inv h.score.stackLaws i.succ).zero
    ⟨fun _ => z, fun _ => z, z⟩
  knob_bound := Gauge.zero _
  F_bound := Tender.frame.mpr (h.normF.trans (by trop [lin% hp, lin% h.pos]))
  sigma_bound := by rw [sigma]; exact Gauge.zero _
  send_cost {S r} _ b := by
    rw [send]
    refine Tender.stress.mpr ((Matrix.norm_le_iff (exp_pos _).le).mpr fun j k => ?_)
    refine (norm_avg _).trans ?_
    trop [(Matrix.norm_le_iff (exp_pos _).le).mp (Tender.stress.mp b) j k, lin% hq]

omit green

theorem mount (hp : 324 * c ≤ p) (hq : 0 ≤ q) : ∃ L, Ready s i F u p q L := by
  obtain ⟨T, green⟩ := h.toSafe.green
  obtain ⟨L, e⟩ := h.as_map green
  refine ⟨L, h.ready green e hp hq, child0 h.parent, fun r => by rw [e], ?_⟩
  intro a r
  rw [e, e]
  exact Prod.ext (funext fun _ => (map_zero (w.shift a)).symm) <|
    Prod.ext (funext fun j => (h.wire_speed green j).shift a r)
      ((h.wire_pressure green).shift a r)

end Fitted
end Lathe
end PressureFeedback.LayerMatching

end

end OAI.MathematicalPhysics.NavierStokes
