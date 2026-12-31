module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Return
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Peeler
import OAI.Tactic.TinyLinarith.SmallLinearGoals
import OAI.Analysis.AsymptoticField.GaugeSpace.LayerEstimates

/-!
# Prices and recognition on single-angle slots

* Estimates. In particular transmission `via` is a cheap operation.
  The large carrier is paired with angular differentiation of launch;
  only the product is charged.
  `Paid.bill` gives the fast solver certificate.
* Recognition by the pivot reduction (`Paid.detects`);
  curl-lift (`Paid.curlLift`).
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Set
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}

variable {s : Score w J} {i : Slot J}

/-! ## Linearity -/

omit [Scale] in
private theorem pivot_scale {A : Type} [CommRing A] [Algebra ℚ A] {c : DifferentialLayer.Cell A}
    (l : c.Laws) {a} (ha : c.slow a) (ht : c.dt a = 0) (v : Seat A) (x) :
    v.pivot c (a • x) = a • v.pivot c x := by
  have e := LayerSplice.lin_smul l ha ht v.F v.X.1 (0, 0, x)
  simp only [Prod.smul_mk, smul_zero] at e
  exact congrArg (fun t => t.2.2) e

theorem Score.OK.pivot_smul (hs : s.OK) (v : Seat w.Sym) (k : 𝓡) (x) :
    v.pivot (s.cell i) (k • x) = k • v.pivot (s.cell i) x := by
  rw [← algebraMap_smul w.Sym k x, ← algebraMap_smul w.Sym k (v.pivot (s.cell i) x)]
  have b : (s.cell i).slow (algebraMap 𝓡 w.Sym k) := (s.pref_const i.castSucc k).1.slow
  exact pivot_scale (hs.laws i) b (A.static_const k).dt v x

namespace SingleAngleGeometry

open Matrix

variable {u : SingleAngleGeometry w}
local notation "post" => s.stack.pref i.succ

namespace Station
variable (h : u.Station s i) {m : DifferentialLayer.Vec w.Sym} {x y : DifferentialLayer.State w.Sym}
include h

theorem undo_add (l : Launch s i m) (hx : DifferentialLayer.SPred post x)
    (hy : DifferentialLayer.SPred post y) :
    u.undo m (x + y) = u.undo m x + u.undo m y := by
  let k := h.slot l
  let f := k.fits h.self
  have e := f.left (h.inv.addS (k.undo_pref hx) (k.undo_pref hy))
  rwa [Cell.pivot_add, f.right hx, f.right hy] at e

omit h in
private theorem seat_pivot (z) : (u.seat m u.F).pivot (s.cell i) (0, z) =
    (s.cell i).pivot u.F (u.v m) z := rfl

theorem undo_smul (l : Launch s i m) (r : 𝓡) (hx : DifferentialLayer.SPred post x) :
    u.undo m (r • x) = r • u.undo m x := by
  let k := h.slot l
  let f := k.fits h.self
  have hz := k.undo_pref hx
  have a := s.pref_const i.succ r
  have b : DifferentialLayer.SPred post (r • u.undo m x) :=
    ⟨fun j => h.inv.mul a (hz.1 j), h.inv.mul a hz.2⟩
  have e := h.ok.pivot_smul (i := i) (u.seat m u.F) r (0, u.undo m x)
  rw [Prod.smul_mk, smul_zero, seat_pivot, seat_pivot, f.right hx] at e
  rw [← e, f.left b]

theorem across_static (j) : Across s i.castSucc (AddMonoidHom.mulLeft (u.k j)) where
  prim x := ((h.static j).prim_mul x).symm
  mul _ _ := mul_left_comm ..

theorem tangent_scale (j) (x) :
    u.tangent (u.k j • x) = u.k j • u.tangent x :=
  (h.tangent (h.across_static j) x).symm

theorem static_prim (j) (a : DifferentialLayer.Vec w.Sym) :
    u.k j • (A.prim ∘ a) = A.prim ∘ (u.k j • a) :=
  (h.across_static j).pv a

end Station

/-! ## Cheap operations -/

/-- Combine the price assumptions with the good station. -/
structure Paid (u : SingleAngleGeometry w) (s : Score w J) (i : Slot J)
    (g : LayerSplice.Stock w.Sym) (p c : ℝ) : Prop extends u.Priced g p c where
  ok : s.OK
  good : u.Good s i

section
variable {g : LayerSplice.Stock w.Sym} {p c t r : ℝ}
variable {a b m : DifferentialLayer.Vec w.Sym} {M S : DifferentialLayer.Mat3 w.Sym}
  {x : w.Sym} {z : DifferentialLayer.State w.Sym}

theorem shift_fee (hg : (Stock.OK g)) (hM : (g.columns 0).B M t) (ha : g.v.B a r) :
    g.shift.B (M *ᵥ a) (t + r) :=
  fun i => dot fun j => charge hg (hM i j) (ha j) (by omega)

theorem unshift_fee (hg : (Stock.OK g)) (hM : (g.columns 0).B M t) (ha : g.shift.B a r) :
    g.m.B (Mᵀ *ᵥ a) (t + r) :=
  fun i => dot fun j => charge hg (hM j i) (ha j) (by omega)

theorem load_fee (hg : (Stock.OK g)) (ha : g.shift.B a t) (hm : g.shift.B m r) :
    g.S.B (vecMulVec a m) (t + r) :=
  fun i j => hg.mul (ha i) (hm j)

namespace Paid
variable (h : u.Paid s i g p c)
include h

theorem station : u.Station s i := ⟨h.good, h.ok, h.mild.settles⟩

theorem tangent (hm : g.m.B m r) : g.v.B (u.tangent m) (r + 7 * c) :=
  h.mild.tangent h.ok.world h.stock h.pos.le h.F.1 h.P hm

theorem v (hm : u.Cheap g c m) : g.v.B (u.v m) (8 * c) :=
  (h.tangent hm.base).mono (by tiny_linarith)

theorem pv (ha : g.v.B a r) : g.v.B (A.prim ∘ a) (r + c) :=
  fun i => h.prim _ _ (by have := LayerSplice.tilt_range i; omega) (ha i)

theorem pm (ha : g.m.B a r) : g.m.B (A.prim ∘ a) (r + c) :=
  fun i => h.prim _ _ (by have := LayerSplice.tilt_range i; omega) (ha i)

private theorem outer (hm : (g.columns 0).B M c)
    (ha : ∀ j, g.v.B (u.k j • a) r) :
    (g.columns 1).B (vecMulVec (M *ᵥ a) u.k) (c + r) := by
  intro i j
  have b := shift_fee h.stock hm (ha j)
  rw [mulVec_smul] at b
  rw [vecMulVec_apply, mul_comm]
  exact relax h.stock (b i) (by have := LayerSplice.tilt_range j; omega)

theorem scale (hm : u.Cheap g c m) (j) :
    g.v.B (u.k j • u.n m) (8 * c) := by
  rw [SingleAngleGeometry.n, ← h.station.tangent_scale]
  exact (h.tangent (hm.fast j)).mono (by tiny_linarith)

theorem offset (hm : u.Cheap g c m) : g.dF.B (u.offset m) (10 * c) := by
  have d := h.scale hm
  have a j : g.v.B (u.k j • (A.prim ∘ u.n m)) (8 * c + c) := by
    rw [h.station.static_prim]; exact h.pv (d j)
  rw [show 10 * c = c + (8 * c + c) by tiny_linarith]
  dsimp only [SingleAngleGeometry.offset]
  rw [mul_vecMulVec, mul_vecMulVec]
  exact ⟨h.outer h.F.1 a, (h.outer h.F.2 a).add
    ((h.outer h.F.1 d).mono (by tiny_linarith [h.pos]))⟩

theorem load (hm : u.Cheap g c m) : g.S.B (u.load m) (18 * c) :=
  let a := shift_fee h.stock h.F.1 (h.v hm)
  (load_fee h.stock a a).mono (by tiny_linarith)

/-- The response split according to the components of k.
This allows a large k: only the product with a derivative
of launch is charged. -/
private def piece (u : SingleAngleGeometry w) (S : DifferentialLayer.Mat3 w.Sym) (j) :=
  u.F.1 *ᵥ u.tangent (A.prim ∘ (u.F.1ᵀ *ᵥ (S *ᵥ u.cof.col j)))

private theorem piece_fee (hS : g.S.B S r) (j) :
    g.shift.B (piece u S j) (r + 12 * c) := by
  have b : g.shift.B (S *ᵥ u.cof.col j) (r + 2 * c) :=
    fun i => dot fun k =>
      charge h.stock (hS i k) (cof_fee h.stock h.F.1 k j)
        (by have := LayerSplice.tilt_range j; omega)
  have e := h.tangent (h.pm (unshift_fee h.stock h.F.1 b))
  exact (shift_fee h.stock h.F.1 e).mono (by tiny_linarith)

private theorem scaled_N (hm : u.Cheap g c m) (j) :
    g.shift.B (u.k j • u.N m) (9 * c) := by
  rw [N, ← mulVec_smul]
  exact (shift_fee h.stock h.F.1 (h.scale hm j)).mono (by tiny_linarith)

private theorem pieces (S) : u.F.1 *ᵥ u.echo S = ∑ j, u.k j • piece u S j := by
  have p : u.K = ∑ j, u.k j • u.cof.col j := by
    rw [K, ← vecMul_transpose, vecMul_eq_sum]
    rfl
  have q (v : Fin 3 → DifferentialLayer.Vec w.Sym) :
      A.prim ∘ (∑ j, v j) = ∑ j, A.prim ∘ v j := by
    funext i
    rw [Function.comp_apply, Finset.sum_apply, map_sum, Finset.sum_apply]
    rfl
  have r (v : Fin 3 → DifferentialLayer.Vec w.Sym) :
      u.tangent (∑ j, v j) = ∑ j, u.tangent (v j) :=
    map_sum u.tangentHom _ _
  rw [echo, p, mulVec_sum, mulVec_sum, q, r, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_smul, mulVec_smul, ← h.station.static_prim, h.station.tangent_scale,
      mulVec_smul, piece]

theorem via (hm : u.Cheap g c m) (hS : g.S.B S r) :
    g.S.B (u.via m S) (r + 21 * c) := by
  apply Gauge.B.add (hS.mono (by tiny_linarith [h.pos]))
  rw [h.pieces]
  intro i k

  have f i k : (g.test 2 2).B (u.N m i * (∑ j, u.k j • piece u S j) k) (r + 21 * c) := by
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Gauge.sum_bound _ fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm (u.N m i)]
    exact (h.stock.mul (h.scaled_N hm j i) (h.piece_fee hS j k)).mono (by tiny_linarith)
  rw [DifferentialLayer.odot, Matrix.add_apply,
    vecMulVec_apply, vecMulVec_apply, mul_comm _ (u.N m k)]
  exact (f i k).add (f k i)

/-! ## Inverse and certification -/

theorem rat (ha : g.m.B a t) (q : ℚ) : g.m.B (q • a) t := by
  rw [← Rat.cast_smul_eq_qsmul 𝓡]
  refine h.stock.pay_m.unit ha ?_
  rw [← map_ratCast (fixedHom : ℝ →+* 𝓡)]
  exact norm_fixed_le (q : ℝ)

theorem G (ha : g.v.B a t) : g.m.B (DifferentialLayer.gram u.F *ᵥ a) (t + 3 * c) := by
  rw [DifferentialLayer.gram, ← mulVec_mulVec]
  exact (unshift_fee h.stock h.F.1 (shift_fee h.stock h.F.1 ha)).mono
    (by tiny_linarith [h.pos])

theorem B (ha : g.v.B a t) : g.m.B (DifferentialLayer.beta u.F *ᵥ (A.prim ∘ a)) (t + 3 * c) := by
  rw [DifferentialLayer.beta, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    show t + 3 * c = c + (c + (t + c)) by tiny_linarith]
  exact (unshift_fee h.stock h.F.1 (shift_fee h.stock h.F.2 (h.pv ha))).sub
    (unshift_fee h.stock h.F.2 (shift_fee h.stock h.F.1 (h.pv ha)))

theorem linear (ha : g.v.B a t) : g.m.B (u.linear a) (t + 3 * c) :=
  (h.G ha).add (h.B ha)

theorem quad (ha : g.v.B a t) (hb : g.v.B b r) :
    (g.test 2 1).B (u.quad a b) (t + r + 5 * p) :=
  have f : g.v.B (u.d ∘ a) (t + p) := fun j => h.d _ _ (ha j)
  have l := (h.G hb).add (h.rat (h.B hb) (1 / 2))
  dot fun j => (charge h.stock (h.pv f j) (l j) (by omega)).mono
    (by tiny_linarith [h.le])

theorem normal (ha : g.m.B a t) : (g.test 2 1).B (u.r ⬝ᵥ a) (t + p) := by
  rw [add_comm]
  exact dot fun j => charge h.stock (h.r j) (ha j) (by omega)

theorem lift (hx : (g.test 0 1).B x t) : g.v.B (u.lift x) (t + 2 * p) := by
  rw [two_mul, ← add_assoc]
  exact fun j => charge h.stock (h.anti _ _ hx) (h.r j) (by omega)

theorem back (hz : DifferentialLayer.SPred post z) (hr : (g.res (s.cell i)).B z r) :
    g.X.B (u.back z) (r + 17 * p) := by
  have wv : g.m.B (u.wave z) r := by rw [wave, h.station.avgV hz.1]; exact hr.2.1
  have x : (g.test 0 1).B z.2 r := by
    have a : (g.test 2 1).B ((s.cell i).avg z.2) r := hr.1.2
    simpa only [sub_add_cancel] using
      (show (g.test 0 1).B (z.2 - (s.cell i).avg z.2) r from hr.2.2).add
        (relax h.stock a (by decide))
  have l := h.lift x
  have c0 := h.pos
  have cp := h.le
  have b : g.v.B (u.response z) (r + 12 * p) := by
    have a := h.tangent ((wv.mono (by tiny_linarith)).sub (h.linear l))
    exact (l.mono (by tiny_linarith)).add (a.mono (by tiny_linarith))
  dsimp only [SingleAngleGeometry.back]
  rw [h.station.avgV hz.1, h.station.avg hz.2]
  have mu : g.X.B ((s.cell i).avg ∘ z.1, (s.cell i).avg z.2) (r + 17 * p) :=
    (show g.X.B _ r from hr.1).mono (by tiny_linarith)
  have n := h.normal ((h.linear b).sub (wv.mono (by tiny_linarith)))
  exact ⟨Gauge.B.add mu.1 (b.mono (by tiny_linarith)),
    Gauge.B.add mu.2 ((h.anti _ _ n).mono (by tiny_linarith))⟩

theorem undo (hm : u.Cheap g c m) (hz : DifferentialLayer.SPred post z)
    (hr : (g.res (s.cell i)).B z r) :
    g.X.B (u.undo m z) (r + tax p) := by
  have b := h.back hz hr
  rw [← u.linearCut_undo m] at b
  have v := h.v hm
  set y := u.undo m z
  have d : g.v.B y.1 (r + 17 * p) := b.1
  have a := h.anti _ _ ((h.quad d v).add ((h.quad v d).mono (by tiny_linarith)))
  have e : r + 17 * p ≤ r + tax p := by unfold tax; tiny_linarith [h.pos, h.le]
  refine ⟨d.mono e, ?_⟩
  let q := u.anti (u.quad y.1 (u.v m) + u.quad (u.v m) y.1)
  have t : (g.test 2 1).B (y.2 - q) (r + 17 * p) := b.2
  rw [← sub_add_cancel y.2 q]
  exact (t.mono e).add (a.mono (by unfold tax; tiny_linarith [h.pos, h.le]))

theorem X (hm : u.Cheap g c m) : g.X.B (u.X m) (tax p) := by
  have v := h.v hm
  have n := h.normal ((h.linear v).sub (hm.base.mono (by tiny_linarith [h.pos])))
  have a := h.anti _ _ ((n.mono (by tiny_linarith [h.pos, h.le])).add (h.quad v v))
  exact ⟨v.mono (by unfold tax; tiny_linarith [h.pos, h.le]),
    a.mono (by unfold tax; tiny_linarith [h.pos, h.le])⟩

theorem avgS (hp : DifferentialLayer.MPred post S) (hS : g.S.B S r) :
    g.S.B (S.map (s.cell i).avg) (r + c) := by
  intro j k
  rw [map_apply, ← h.station.avg (hp j k)]
  exact h.avg _ _ (hS j k)

open Station in
theorem ready {F p' c'} (l : Launch s i m) (hm : u.Cheap g c m)
    (hf : u.Suits s i F) (fee : g.F.B F p') (hp : tax p ≤ p') (hc : tax c ≤ c') :
    (u.seat m F).Ready g (s.cell i) (s.stack.compactAt i.succ) p' c' :=
  let k := h.station.slot l
  let f := k.fits hf
  { right := by
      intro _ _ hx _
      simp only [Seat.pivot, seat_F, seat_v, seat_back]
      exact f.right (SPred.pref hx)
    localize := by
      intro _ _ hx _
      rw [seat_back]
      exact ⟨(Stack.Structure.compact_inv h.ok.stackLaws _).zeroV, k.undo_loc hx⟩
    cost := by
      intro _ _ hx e
      rw [seat_back]
      exact ⟨Gauge.zero _, (h.undo hm (SPred.pref hx) e).mono (by tiny_linarith)⟩
    add := by
      intro x y r hx hy _ _
      simp only [seat_back, Prod.mk_add_mk, zero_add,
        h.station.undo_add l (SPred.pref hx) (SPred.pref hy)]
    smul := by
      intro a x r hx _
      simp only [seat_back, Prod.smul_mk, smul_zero, h.station.undo_smul l a (SPred.pref hx)]
    fRes := f.zero
    knob_loc := ⟨l.loc, k.X⟩
    knob_bound := ⟨hm.base.mono (by unfold tax at hp; tiny_linarith [h.pos, h.le]),
      (h.X hm).mono hp⟩
    F_bound := fee
    sigma_bound := by
      rw [f.sigma]
      exact (h.avgS (MPred.pref k.load) (h.load hm)).mono
        (by unfold tax at hc; tiny_linarith [h.pos])
    send_cost := by
      intro _ _ x e
      rw [f.send (MPred.pref x)]
      exact (h.avgS (k.via_pref (MPred.pref x)) (h.via hm e)).mono
        (by unfold tax at hc; tiny_linarith [h.pos]) }

theorem bill (l : Launch s i m) (hm : u.Cheap g c m) : u.Bill s i m g p c where
  v := (h.v hm).mono (by unfold tax; tiny_linarith [h.pos])
  offset := (h.offset hm).mono (by unfold tax; tiny_linarith [h.pos])
  load := (h.load hm).mono (by unfold tax; tiny_linarith [h.pos])
  via _ _ x := (h.via hm x).mono (by unfold tax; tiny_linarith [h.pos])
  undo hz := h.undo hm hz
  ready hf := h.ready l hm hf

end Paid
end

/-! ## Recognition -/

namespace Paid

variable {g : Gauge w.Sym} {p c r t q gap : ℝ}
local notation "C" => s.cell i
local notation "P" => s.stack.compactAt i.succ

variable (h : u.Paid s i (.flat g) p c)
include h

variable {v : DifferentialLayer.Vec w.Sym} {a : w.Sym}

private theorem pay : g.Pay := h.stock.pay_test 0 0

private theorem inverts (ha : Tone s i a) :
    u.anti (u.d a) = a := by
  rw [anti, d, h.ok.world.anti_da, A.osc_eq]
  change a - u.avg a = _
  rw [h.station.pure ha, sub_zero]

private theorem anti_fee (ha : g.B a r) : g.B (u.anti a) (r + p) :=
  h.anti 0 0 ha

private theorem dot_fee (hv : g.vec.B v r) : g.B (u.r ⬝ᵥ v) (r + p) := by
  exact h.normal hv

private def tail (c : DifferentialLayer.Cell w.Sym) (x : w.Sym) : DifferentialLayer.Vec w.Sym :=
  DifferentialLayer.grad c.d x - DifferentialLayer.grad c.b x

variable (hc : CellLaw (.flat g) (s.cell i) q gap)
include hc

omit h in
private theorem tail_fee (ha : g.B a r) :
    g.vec.B (tail (C) a) (r + -gap) :=
  fun j => hc.gap_cost 0 0 j ha

section

omit hc

private theorem tone_grad (ha : Tone s i a) : Tones s i (DifferentialLayer.grad (C).d a) :=
  fun j => ⟨h.station.inv.d j ha.1, ((h.ok.laws i).d_avg j a).symm.trans (by rw [ha.2, map_zero])⟩

private theorem tail_tones (ha : Tone s i a) : Tones s i (tail (C) a) :=
  (h.tone_grad ha).sub fun j => ⟨h.station.inv.b j ha.1, (h.ok.laws i).avg_b _ _⟩

private theorem tail_loc (ha : P a) : DifferentialLayer.VPred P (tail (C) a) :=
  let t := h.ok.stackLaws
  (Stack.Structure.compact_inv t _).subV
    (fun j => ⟨h.station.inv.d j ha.1, (t.core i).d j ha.2⟩)
    (fun j => ⟨h.station.inv.b j ha.1, (t.core i).b j ha.2⟩)

private theorem dot_loc (hv : DifferentialLayer.VPred P v) : P (u.r ⬝ᵥ v) :=
  let t := h.ok.stackLaws
  (Stack.Structure.compact_inv t _).sum _ fun j _ => Stack.Structure.compact_mul t
    (h.station.r' j) (hv j)

end

variable (hg : tax p < gap)
include hg

-- Scalar potential for a vector input, matching the normal equation.
private theorem scalar (hv : DifferentialLayer.VPred P v) (e : g.vec.B v r) :
    ∃ a, P a ∧ g.B a (r + p + p) ∧ u.anti (u.r ⬝ᵥ (v - tail (C) a)) = a := by
  let f x := u.anti (u.r ⬝ᵥ (v - tail (C) x))
  have base : g.B (f 0) (r + p + p) := by
    simpa [f, tail, DifferentialLayer.grad_zero] using h.anti_fee (h.dot_fee e)
  have lip {x y s} (d : g.B (x - y) s) : g.B (f x - f y) (s - p) := by
    have diff : tail (C) (y - x) = tail (C) y - tail (C) x := by
      simp only [tail, DifferentialLayer.grad_sub]; exact sub_sub_sub_comm ..
    unfold f
    rw [← map_sub, ← dotProduct_sub, sub_sub_sub_cancel_left, ← diff]
    exact (h.anti_fee (h.dot_fee (tail_fee hc d.symm))).mono
      (by unfold tax at hg; tiny_linarith [h.le, h.pos])
  obtain ⟨cost, eq, lim⟩ :=
    (Gauge.Picard.ball h.pay (h.pos.trans_le h.le) base fun _ _ => lip).converges rfl
  let k := Stack.Structure.compact_inv h.ok.stackLaws i.succ
  have p : MapsTo f P P :=
    fun _ ih => h.station.loc.anti (h.dot_loc (k.subV hv (h.tail_loc ih)))
  exact ⟨_, k.closed.mem_of_tendsto lim (.of_forall fun n => p.iterate n k.zero), cost, eq⟩

omit hc hg in
-- Use curl on the residual after matching the normal.
-- Every component can be recovered from the tail derivatives;
-- this forces the residual to vanish (strict gain).
private theorem curl_identity (hv : Tones s i v) (z : u.r ⬝ᵥ v = 0)
    (he : DifferentialLayer.curl (C).d v = 0) (j) :
    u.d (v j) =
      u.r ⬝ᵥ ((fun k => tail (C) (v k) j) - tail (C) (v j)) := by
  have dj := h.station.dtone (hv.pref j)
  have e : ((fun k => tail (C) (v k) j) - tail (C) (v j)) =
      u.d (v j) • u.k - u.k j • (u.d ∘ v) := by
    funext k
    have eq : (C).d k (v j) = (C).d j (v k) :=
      congrArg (· j k) ((DifferentialLayer.curl_eq_zero_iff _ _).mp he)
    change (C).d j (v k) - (C).b j (v k) - ((C).d k (v j) - (C).b k (v j)) =
      u.d (v j) * u.k k - u.k j * u.d (v k)
    rw [eq, sub_sub_sub_cancel_left, h.station.fast (hv.pref k), h.station.fast (hv.pref j),
      mul_comm (u.k k)]
  have e' : u.r ⬝ᵥ (u.d ∘ v) = 0 :=
    (h.station.across_d.dot h.good.r v).symm.trans (by rw [z, map_zero])
  rw [e, dotProduct_sub, h.station.r_dot dj, dotProduct_smul, e', smul_zero, sub_zero]

private theorem curl_kill (hv : Tones s i v) (z : u.r ⬝ᵥ v = 0)
    (he : DifferentialLayer.curl (C).d v = 0) (hr : g.vec.B v r) : v = 0 := by
  have pay : g.vec.Pay := .pi fun _ => h.pay
  apply pay.separated
  intro a
  apply hr.improve (h.pos.trans_le h.le)
  intro s _ _ e
  apply Gauge.B.mono _ (le_max_right ..)
  intro j
  rw [← h.inverts (hv j), h.curl_identity hv z he]
  have b k := tail_fee hc (e k)
  have d : g.vec.B (fun k => tail (C) (v k) j) (s + -gap) :=
    fun k => b k j
  exact (h.anti_fee (h.dot_fee (d.sub (b j)))).mono
    (by unfold tax at hg; tiny_linarith [h.pos, h.le])

theorem curlLift (ht : tax p ≤ t) : CurlLift (C) g (P) t where
  solve v r loc cost mean he := by
    obtain ⟨a, ha, d, eq⟩ := h.scalar hc hg loc cost
    have t : Tone s i a := ⟨ha.1, by rw [← eq, h.station.avg_anti]⟩
    refine ⟨a, ha, d.mono (by unfold tax at ht; tiny_linarith [h.pos, h.le]), t.2, ?_⟩
    have tv : Tones s i v := fun j => ⟨(loc j).1, congrFun mean j⟩
    have z := (tv.sub (h.tail_tones t)).dot h.good.r
    have da := congrArg (fun b => u.d b) eq
    rw [h.station.d_anti z.1, z.osc_self] at da

    symm
    apply sub_eq_zero.mp
    have e : g.vec.B (DifferentialLayer.grad (C).d a) (r + p + p + q) := fun j => hc.d_cost 0 0 j d
    refine h.curl_kill hc hg (tv.sub (h.tone_grad t)) ?_ ?_
      ((cost.mono (le_max_left ..)).sub (e.mono (le_max_right ..)))
    · rw [show v - DifferentialLayer.grad (C).d a = v - tail
        (C) a - DifferentialLayer.grad (C).b a by unfold tail; abel,
        dotProduct_sub, da, h.station.grad t.1, h.station.r_dot (h.station.dtone t.1), sub_self]
    · rw [DifferentialLayer.curl_sub, he, DifferentialLayer.curl_grad (h.ok.laws i).dd, sub_self]

omit hc hg

private theorem res_fee {z : DifferentialLayer.State w.Sym}
    (hz : DifferentialLayer.SPred post z) (e : g.state.B z r) :
    ((LayerSplice.Stock.flat g).res (C)).B z (r + c) := by
  have m : g.state.B (LayerSplice.Stock.onState (C).avg z) (r + c) := by
    change g.state.B ((C).avg ∘ z.1, (C).avg z.2) _
    rw [← h.station.avgV hz.1, ← h.station.avg hz.2]
    exact ⟨fun j => h.avg 0 0 (e.1 j), h.avg 0 0 e.2⟩
  -- Avoid expensive reduction of the specific cell's average
  generalize (C) = d at *
  exact ⟨m, (e.mono (by tiny_linarith [h.pos])).sub m⟩

variable {F : DifferentialLayer.Defo w.Sym}
  {m : DifferentialLayer.Vec w.Sym} {y x : DifferentialLayer.State w.Sym}

-- Detecting: small residual means the cut state (after subtracting
-- the quadratic term) must be close to the one for our exact solution.
private theorem cut_fee (hf : u.Suits s i F) (l : Tones s i m)
    (hy : DifferentialLayer.SPred post y) (e : g.state.B ((C).fRes F 0 m y) r) :
    g.state.B (u.cut y - u.cut (u.X m)) (r + c + 17 * p) := by
  let s' := h.station
  have k := s'.inv.subS (s'.cut_pref hy) (s'.cut_pref (s'.pref.X l.pref))
  have eq : (C).fRes F 0 m y = u.body (u.cut y - u.cut (u.X m)) := by
    rw [s'.residual hf l hy, body_sub, s'.cut_X l, s'.body_back ⟨l.pref, s'.inv.zero⟩]
  rw [eq] at e
  have b := s'.body_pref k
  rw [← s'.back_body k]
  exact h.back b (h.res_fee b e)

-- Undo the triangular quadratic correction on this ball.
private theorem uncut (hx : g.vec.B x.1 t) (nn : 0 ≤ t) (le : r ≤ t)
    (e : g.state.B (u.cut y - u.cut x) r) :
    g.state.B (y - x) (r + t + 6 * p) := by
  have b : g.vec.B (y.1 - x.1) r := e.1
  have hy : g.vec.B y.1 t := by simpa using (b.mono le).add hx
  let q (z : DifferentialLayer.State w.Sym) := u.quad z.1 z.1
  have eq : q y - q x = u.quad (y.1 - x.1) y.1 + u.quad x.1 (y.1 - x.1) := by
    rw [sub_eq_iff_eq_add, add_assoc]
    unfold q
    rw [← quad_add, sub_add_cancel, ← add_quad, sub_add_cancel]
  have d : g.B (q y - q x) (r + t + 5 * p) := by
    rw [eq]
    exact (h.quad b hy).add ((h.quad hx b).mono (by tiny_linarith))
  have charge := (h.anti_fee d).mono (show r + t + 5 * p + p ≤ r + t + 6 * p by tiny_linarith)
  have rt : r ≤ r + t + 6 * p := by tiny_linarith [h.pos, h.le]
  refine ⟨b.mono rt, ?_⟩
  have p0 : g.B (y.2 - u.anti (q y) - (x.2 - u.anti (q x))) r := e.2
  rw [sub_sub_sub_comm, ← map_sub] at p0
  change g.B (y.2 - x.2) _
  simpa only [sub_add_cancel] using (p0.mono rt).add charge

theorem detects (hf : u.Suits s i F) (l : Launch s i m)
    (hm : u.Cheap (.flat g) c m) (ht : tax (tax p) ≤ t) :
    Detects (C) g (P) F m (u.X m) t where
  recognize y k hk hy _ e := by
    have d := h.cut_fee hf l.tones (SPred.pref hy) e
    have v : g.vec.B (u.X m).1 (8 * c) := h.v hm
    unfold tax at ht
    exact (h.uncut v (by tiny_linarith [h.pos]) (by tiny_linarith [h.pos, h.le]) d).mono
      (by tiny_linarith [h.pos, h.le])

end Paid

end SingleAngleGeometry
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
