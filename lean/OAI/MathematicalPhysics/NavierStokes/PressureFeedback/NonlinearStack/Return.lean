module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Pivot

/-!
# Solving a single-angle slot and returning a stress

* Chop the nonlinear system and the linear pivot down to the
  core system (see `Pivot`), by taking out pressure-normal terms.
* Account for the deformation and the returned stress. We obtain
  the full slot solution in `Station.fits` and `Station.slot`.
* More about deformation updates: the formula for propagating variations
  in geometry which preserve beta.
* Composite returns: one can defer averaging.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Set
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix
set_option maxHeartbeats 20000

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}

namespace SingleAngleGeometry
open Matrix
variable {u : SingleAngleGeometry w} {s : Score w J} {i : Slot J}

/-! ## Reduction to the core pivot by chopping pressure -/

/-- Put a normal motion term into the pressure. -/
def chop (u : SingleAngleGeometry w) (q : w.Sym) (z : DifferentialLayer.State w.Sym) :
    DifferentialLayer.State w.Sym :=
  (z.1, z.2 - u.anti q)

def cut (u : SingleAngleGeometry w) (z : DifferentialLayer.State w.Sym) :=
  u.chop (u.quad z.1 z.1) z

def linearCut (u : SingleAngleGeometry w) (a : DifferentialLayer.Vec w.Sym) (z : DifferentialLayer.State w.Sym) :=
  u.chop (u.quad z.1 a + u.quad a z.1) z

def stretch (u : SingleAngleGeometry w) (a : DifferentialLayer.Vec w.Sym) :=
  A.prim ∘ (u.d ∘ a)

theorem linearCut_injective (u : SingleAngleGeometry w) (a) : Function.Injective (u.linearCut a) := by
  rintro ⟨x, r⟩ ⟨y, s⟩ e
  simp only [linearCut, chop, Prod.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  exact Prod.ext rfl (sub_left_inj.mp e)

theorem linearCut_undo (u : SingleAngleGeometry w) (m r) :
    u.linearCut (u.v m) (u.undo m r) = u.back r := by
  dsimp only [linearCut, chop, undo, back, ripple]
  rw [add_assoc _ (u.quad _ _), map_add u.anti, ← add_assoc, add_sub_cancel_right]

namespace Station

local notation "pre" => s.stack.pref i.castSucc
local notation "post" => s.stack.pref i.succ
local notation "c" => s.cell i

variable (h : u.Station s i)
include h
variable {a b m : DifferentialLayer.Vec w.Sym}
  {F : DifferentialLayer.Defo w.Sym} {S : DifferentialLayer.Mat3 w.Sym}
variable {z : DifferentialLayer.State w.Sym} {q : w.Sym}

theorem chop_pref (hz : DifferentialLayer.SPred post z)
    (hq : post q) : DifferentialLayer.SPred post (u.chop q z) :=
  ⟨hz.1, h.inv.sub hz.2 (h.pref.anti hq)⟩

theorem cut_pref (hz : DifferentialLayer.SPred post z) : DifferentialLayer.SPred post (u.cut z) :=
  h.chop_pref hz (h.pref.quad hz.1 hz.1)

theorem linearCut_pref (ha : DifferentialLayer.VPred post a) (hz : DifferentialLayer.SPred post z) :
    DifferentialLayer.SPred post (u.linearCut a z) :=
  h.chop_pref hz (h.inv.add (h.pref.quad hz.1 ha) (h.pref.quad ha hz.1))

theorem cut_X (hm : Tones s i m) :
    u.cut (u.X m) = u.back (m, 0) := by
  simp [cut, chop, SingleAngleGeometry.X, back, SingleAngleGeometry.ripple, SingleAngleGeometry.response, SingleAngleGeometry.wave, SingleAngleGeometry.lift, v,
    h.pureV hm, linear_zero]

theorem stretch (ha : DifferentialLayer.VPred post a) : Tones s i (u.stretch a) :=
  fun j => h.prim (h.dtone (ha j))

theorem jac_h (ha : DifferentialLayer.VPred post a) :
    DifferentialLayer.jacobian (c).b ((c).h a) = vecMulVec (u.stretch a) u.k := by
  rw [h.jacobian (show DifferentialLayer.VPred post ((c).h a) from fun j => h.inv.prim (ha j))]
  congr 1
  exact funext fun _ => d_prim u _

theorem km (ha : DifferentialLayer.VPred post a) :
    (c).frozen.km a = DB.shear (u.stretch a) u.k :=
  congrArg (1 + ·) (h.jac_h ha)

theorem detRate (ha : DifferentialLayer.VPred post a) :
    (c).frozen.detRate a = u.k ⬝ᵥ (u.d ∘ a) := by
  rw [Cell.detRate, h.km ha]
  rw [show (c).frozen.d = (c).b from rfl]
  rw [h.jacobian ha, DB.trace_vec, DB.shear, DB.row_adjugate]

theorem linDetRate (ha : DifferentialLayer.VPred post a) (hb : DifferentialLayer.VPred post b) :
    (c).frozen.linDetRate a b = u.k ⬝ᵥ (u.d ∘ b) := by
  rw [Cell.linDetRate, h.km ha, trace_add]
  rw [show (c).frozen.d = (c).b from rfl, show (c).frozen.h = (c).h from rfl]
  rw [h.jac_h hb, h.jacobian ha, h.jacobian hb, DB.trace_vec, DB.row_ladj,
    zero_dotProduct, zero_add, DB.trace_vec, DB.shear, DB.row_adjugate]

theorem mass_wave (z : DifferentialLayer.State w.Sym) :
    u.k ⬝ᵥ (u.d ∘ z.1) = u.d (u.k ⬝ᵥ u.wave z) := by
  refine Eq.trans ?_ (h.across_d.dot h.k (u.wave z)).symm
  have e : u.d ∘ (u.avg ∘ z.1) = 0 := funext fun _ => d_avg _
  change _ = u.k ⬝ᵥ (u.d ∘ _)
  rw [SingleAngleGeometry.wave, map_comp_sub, e, sub_zero]

omit h in
private theorem fcLin : (c).fcLin (DifferentialLayer.gram u.F)
    (DifferentialLayer.beta u.F) = u.linear := rfl

theorem fcQuad (ha : DifferentialLayer.VPred post a) (b) :
    (c).fcQuad (DifferentialLayer.gram u.F) (DifferentialLayer.beta u.F) a b = u.quad a b • u.k := by
  rw [Cell.fcQuad, h.jac_h ha, transpose_vecMulVec, GramTriple.outer_mulVec]
  rfl

theorem audible (hf : u.Suits s i F) : DifferentialLayer.DRel (s.Audible i) F u.F :=
  Score.audible_frame hf.pref h.F hf.agree

theorem osc_scale (q) :
    (c).oscAdd ∘ (q • u.k) = (c).osc q • u.k := by
  funext j
  change q * u.k j - (c).avg (q * u.k j) = (q - _) * _
  rw [(across_slot h.ok i).mul' (h.k j), sub_mul]

theorem osc_linear (hz : DifferentialLayer.SPred post z) :
    (c).oscAdd ∘ u.linear z.1 = u.linear (u.wave z) := by
  change u.linear z.1 - (c).avg ∘ _ = _
  rw [h.linear (across_slot h.ok i), SingleAngleGeometry.wave, h.avgV hz.1, sub_eq_iff_eq_add, ← linear_add,
      sub_add_cancel]

omit h in
theorem pure_osc (ha : Tones s i a) : (c).oscAdd ∘ a = a :=
  funext fun j => (ha j).osc_self

omit h in
theorem pack (a b x y) : (c).frozen.pack a b x y =
    (a + (c).oscAdd ∘ (b - DifferentialLayer.grad (c).b y), (c).osc x + (c).avg y) := rfl

private theorem pack_body (hz : DifferentialLayer.SPred post z) (hq : post q) (hm : Tones s i m) :
    (c).frozen.pack ((c).avg ∘ z.1) (u.linear z.1 + q • u.k - m)
      (u.k ⬝ᵥ (u.d ∘ z.1)) z.2 =
    u.body (u.chop q z) - (m, 0) := by
  have e : u.wave (u.chop q z) = u.wave z := rfl
  rw [pack, h.mass_wave z, (h.mass hz).osc_self, h.grad hz.2, body, e]
  dsimp only [chop]
  rw [Prod.mk_sub_mk, map_comp_sub, map_comp_sub, map_comp_add, h.osc_linear hz,
    h.osc_scale, pure_osc hm, h.osc_scale, (h.dtone hz.2).osc_self,
    map_sub, h.d_anti hq, sub_smul, h.avgV hz.1, map_sub,
    h.avg hz.2, h.pure (h.anti_tone hq), sub_zero, sub_zero]
  rw [sub_sub_eq_add_sub, sub_right_comm, ← add_sub_assoc]
  exact Prod.ext rfl (add_comm ..)

/-- Conjugacy for the nonlinear system. -/
theorem residual (hf : u.Suits s i F) (hm : Tones s i m) (hz : DifferentialLayer.SPred post z) :
    (c).fRes F 0 m z = u.body (u.cut z) - (m, 0) := by
  rw [h.ok.audible_res (h.audible hf) h.inv.zeroM hm.pref hz]
  dsimp only [Cell.fRes]
  rw [DifferentialLayer.force_zero, map_comp_zero, add_zero, Score.parent_eq h.F, h.detRate hz.1,
      Cell.fc, h.fcQuad hz.1, fcLin]
  exact h.pack_body hz (h.pref.quad hz.1 hz.1) hm

theorem linFc_zero (ha : DifferentialLayer.VPred post a) (hb : DifferentialLayer.VPred post b) :
    (c).linFc (DifferentialLayer.gram u.F) (DifferentialLayer.beta u.F) a
      (Cell.linGram u.F 0) (Cell.linBeta u.F 0) b =
      u.linear b + (u.quad b a + u.quad a b) • u.k := by
  rw [Cell.linFc, h.fcQuad hb, h.fcQuad ha, add_smul, ← add_assoc,
    Cell.linGram_zero, Cell.linBeta_zero,
      Cell.fc_zero, zero_add, fcLin]

/-- Conjugacy for the linear pivot. -/
theorem pivot (hf : u.Suits s i F) (ha : DifferentialLayer.VPred post a)
    (hz : DifferentialLayer.SPred post z) :
    (c).pivot F a z = u.body (u.linearCut a z) := by
  rw [Cell.pivot, h.ok.audible_lin (h.audible hf) ha h.inv.zeroM h.inv.zeroV hz]
  dsimp only [Cell.lin]
  rw [DifferentialLayer.force_zero, map_comp_zero, add_zero,
    Score.parent_eq h.F, Cell.parent_zero,
    h.linFc_zero ha hz.1, h.linDetRate ha hz.1,
    h.pack_body hz (h.inv.add (h.pref.quad hz.1 ha) (h.pref.quad ha hz.1)) Tones.zero]
  exact sub_zero _

theorem solution (hf : u.Suits s i F) (hm : Tones s i m) :
    (c).fRes F 0 m (u.X m) = 0 := by
  rw [h.residual hf hm (h.pref.X hm.pref), h.cut_X hm, h.body_back ⟨hm.pref, h.inv.zero⟩,
      sub_self]

theorem v (hm : Tones s i m) : Tones s i (u.v m) := h.tangent_tones hm

theorem left (hf : u.Suits s i F) (hm : Tones s i m) (hz : DifferentialLayer.SPred post z) :
    u.undo m ((c).pivot F (u.v m) z) = z := by
  apply u.linearCut_injective (u.v m)
  have hv := (h.v hm).pref
  rw [linearCut_undo, h.pivot hf hv hz, h.back_body (h.linearCut_pref hv hz)]

theorem right (hf : u.Suits s i F) (hm : Tones s i m) (hz : DifferentialLayer.SPred post z) :
    (c).pivot F (u.v m) (u.undo m z) = z := by
  rw [h.pivot hf (h.v hm).pref (h.pref.undo hm.pref hz), linearCut_undo, h.body_back hz]

/-! ## Deformation, drive and return -/

theorem act {G H} (hg : DifferentialLayer.MPred pre G) (hh : DifferentialLayer.MPred pre H)
    (he : ∀ x, x.1 ∈ w.W → s.Active i x → ∀ t ∈ w.U, w.pathM x G t = w.pathM x H t)
    (ha : Tones s i a) : G *ᵥ a = H *ᵥ a := by
  apply h.extV (ha.mv hg) (ha.mv hh)
  intro x hx hc t ht
  have e := he x hx hc t ht
  unfold World.pathM at e
  simp [World.pathV, e]

theorem act₁ (hf : u.Suits s i F) (ha : Tones s i a) :
    F.1 *ᵥ a = u.F.1 *ᵥ a :=
  h.act hf.pref.1 h.F.1 (fun _ x p _ t => (hf.agree x p _ t).1) ha

theorem act₂ (hf : u.Suits s i F) (ha : Tones s i a) :
    F.2 *ᵥ a = u.F.2 *ᵥ a :=
  h.act hf.pref.2 h.F.2 (fun _ x p _ t => (hf.agree x p _ t).2) ha

theorem slip (hf : u.Suits s i F) (ha : Tones s i a) :
    (c).fSlip F a = u.F.1 *ᵥ a := by rw [Cell.fSlip,
      Score.parent_eq hf.pref, h.act₁ hf ha]

theorem child (hf : DifferentialLayer.DPred pre F) (ha : DifferentialLayer.VPred post a) :
    (c).fChild F a = DB.child F u.k (u.stretch a) (u.d ∘ a) := by
  dsimp only [Cell.fChild]
  rw [Score.parent_eq hf, h.km ha, h.jacobian ha]
  rfl

theorem tickTones (ha : DifferentialLayer.VPred post a) : Tones s i (u.d ∘ a) :=
  fun j => h.dtone (ha j)

theorem n (hm : DifferentialLayer.VPred post m) : Tones s i (u.n m) :=
  h.tangent_tones (h.tickTones hm)

theorem offset (hf : u.Suits s i F) (hm : DifferentialLayer.VPred post m) :
    (c).fChild F (u.v m) = F + u.offset m := by
  have hv : DifferentialLayer.VPred post (u.v m) := h.pref.tangent hm
  have hn := h.n hm
  rw [h.child hf.pref hv, SingleAngleGeometry.stretch, h.dv]
  simp only [DB.child, DB.shear, mul_add, mul_one, SingleAngleGeometry.offset, N, mul_vecMulVec,
    h.act₁ hf (h.primV hn), h.act₂ hf (h.primV hn), h.act₁ hf hn, add_assoc]
  rfl

theorem sigma (hf : u.Suits s i F) (hm : Tones s i m) :
    (u.seat m F).sigma (c) = (u.load m).map (c).avg := by
  change (c).fStress F 0 (u.v m) = _
  rw [Cell.fStress, zero_add, h.slip hf (h.v hm)]
  rfl

omit h in
private theorem linFc_only (G B a dG dB) :
    (c).linFc G B a dG dB 0 = (c).fc dG dB a := by
  simp [Cell.linFc, Cell.fcLin,
    Cell.fcQuad, Cell.h_zero, DifferentialLayer.jacobian_zero]

variable {dF : DifferentialLayer.Defo w.Sym}

/-- If variation inputs drive some tone modulo k, they
produce the corresponding tangent response. -/
theorem drive (hf : DifferentialLayer.DPred pre F)
    (hd : DifferentialLayer.DPred pre dF) (ha : DifferentialLayer.VPred post a)
    (hb : Tones s i b) (hq : post q)
    (he : (c).fc (Cell.linGram F dF) (Cell.linBeta F dF) a +
        ((c).prim ∘ DifferentialLayer.force (c).b ((c).fChild F a).1 S) = b + q • u.k) :
    (u.undo m (-(c).lin F a dF S 0 0)).1 = -(u.tangent b) := by
  have et := h.osc hq
  have e : (c).lin F a dF S 0 0 = (b + (c).osc q • u.k, 0) := by
    dsimp only [Cell.lin, Prod.fst_zero, Prod.snd_zero]
    rw [Score.parent_eq hf, Score.parent_eq hd, linFc_only, sub_zero, he,
      h.linDetRate ha h.inv.zeroV, map_comp_zero, map_comp_zero, dotProduct_zero, pack,
      Cell.osc_zero, map_zero,
        DifferentialLayer.grad_zero, sub_zero, map_comp_add, pure_osc hb,
      h.osc_scale, zero_add, zero_add]
  rw [e, Prod.neg_mk, neg_zero]
  change (u.back _).1 = _
  rw [h.back_tangent (hb.add (et.scale h.k)).neg]
  exact (map_neg u.tangentHom _).trans (congrArg Neg.neg (h.tangent_shift et))

private theorem k_child (ha : DifferentialLayer.VPred post a) :
    u.k ᵥ* ((c).fChild u.F a).1.adjugate = u.K := by
  rw [h.child h.F ha]
  dsimp only [DB.child]
  rw [adjugate_mul_distrib, ← vecMul_vecMul, DB.shear, DB.row_adjugate, SingleAngleGeometry.K,
    SingleAngleGeometry.cof, mulVec_transpose]

private theorem div_child (ha : DifferentialLayer.VPred post a)
    (hS : DifferentialLayer.MPred post S) :
    DifferentialLayer.div (c).b ((c).fChild u.F a).1 S = S.map u.d *ᵥ u.K := by
  funext j
  rw [← h.k_child ha, DifferentialLayer.div, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [vecMul, dotProduct, Finset.mul_sum, map_apply, h.fast (hS j k)]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem force_child (ha : DifferentialLayer.VPred post a)
    (hS : DifferentialLayer.MPred post S) :
    let b := u.F.1ᵀ *ᵥ (S.map u.d *ᵥ u.K)
    DifferentialLayer.force (c).b ((c).fChild u.F a).1 S = b + (u.stretch a ⬝ᵥ b) • u.k := by
  dsimp
  rw [DifferentialLayer.force, h.div_child ha hS, h.child h.F ha]
  dsimp only [DB.child]
  rw [transpose_mul, ← mulVec_mulVec, DB.shear, transpose_add, transpose_one,
    transpose_vecMulVec, add_mulVec, one_mulVec, GramTriple.outer_mulVec]

theorem static (j) : A.Static (u.k j) := congrFun h.fixed j

theorem prim_normal (x : w.Sym) : (c).prim ∘ (x • u.k) = A.prim x • u.k := by
  funext j
  change A.prim (x * u.k j) = A.prim x * _
  rw [mul_comm, (h.static j).prim_mul, mul_comm]

private theorem return_ref (ha : DifferentialLayer.VPred post a)
    (hS : DifferentialLayer.MPred post S) :
    (u.undo m (-(c).lin u.F a 0 S 0 0)).1 = -(u.echo (S.map u.d)) := by
  let b := u.F.1ᵀ *ᵥ (S.map u.d *ᵥ u.K)
  have d : Tones s i (S.map u.d *ᵥ u.K) :=
    fun j => Tone.sum (t := Finset.univ) fun l _ => (h.dtone (hS j l)).mul (h.K l)
  have hb : Tones s i b := d.mv (Cell.Inv.transpose h.F.1)
  apply h.drive h.F h.before.zeroD ha (h.primV hb)
    (h.inv.prim (h.inv.dotProduct (h.stretch ha).pref hb.pref))
  rw [Cell.linGram_zero, Cell.linBeta_zero,
    Cell.fc_zero, zero_add,
    h.force_child ha hS, map_comp_add, h.prim_normal]
  rfl

section

omit h

theorem seat_F (u : SingleAngleGeometry w) (m F) : (u.seat m F).F = F := rfl

theorem seat_v (u : SingleAngleGeometry w) (m F) : (u.seat m F).X.1 = u.v m := rfl

theorem seat_back (u : SingleAngleGeometry w) (m F z) : (u.seat m F).back z = (0, u.undo m z) := rfl

theorem shift_eq (u : SingleAngleGeometry w) (m F) (c' : DifferentialLayer.Cell w.Sym) (S) :
    (u.seat m F).shift c' S = (0, u.undo m (-(c'.lin F (u.v m) 0 S 0 0))) := by
  simp only [Seat.shift, seat_F, seat_v, seat_back]

end

/-- Velocity response to a child stress. -/
theorem shift (hf : u.Suits s i F) (hm : Tones s i m)
    (hS : DifferentialLayer.MPred post S) :
    ((u.seat m F).shift (c) S).2.1 = -(u.d ∘ u.echo S) := by
  have hv := (h.v hm).pref
  rw [shift_eq]
  dsimp only
  rw [h.ok.audible_lin (h.audible hf) hv hS h.inv.zeroV h.inv.zeroS, h.return_ref hv hS]
  exact congrArg Neg.neg (h.echo h.across_d S).symm

theorem parts (x y : w.Sym) :
    (c).avg (x * (-(u.d y))) = (c).avg (u.d x * y) := by
  have z := h.avg_d (x * y)
  rw [DifferentialLayer.der_mul, map_add] at z
  rw [mul_neg, map_neg]
  exact (eq_neg_of_add_eq_zero_left z).symm

private theorem parts_stress (a b S) :
    (S + DifferentialLayer.odot a (-(u.d ∘ b))).map (c).avg =
      (S + DifferentialLayer.odot (u.d ∘ a) b).map (c).avg := by
  ext j k : 1
  simp only [DifferentialLayer.odot, map_apply, Matrix.add_apply, vecMulVec_apply, Pi.neg_apply,
    Function.comp_apply, map_add]
  rw [mul_comm (-(u.d (b j))), h.parts, h.parts, mul_comm (u.d (a k))]

theorem differentiate (a) :
    u.d ∘ (u.F.1 *ᵥ a) = u.F.1 *ᵥ (u.d ∘ a) :=
  h.across_d.mv h.F.1 a

/-- The stress passed to the parent. Integration by parts moves
the angular derivative off the input stress, giving the `via`
formula *without* derivatives there. -/
theorem send (hf : u.Suits s i F) (hm : Tones s i m)
    (hS : DifferentialLayer.MPred post S) :
    (u.seat m F).send (c) S = (u.via m S).map (c).avg := by
  rw [Seat.send, h.shift hf hm hS, seat_F, seat_v,
    Cell.linStress, h.slip hf (h.v hm)]
  have z : (c).fSlip 0 (u.v m) =
    0 := by simp [Cell.fSlip, Cell.parent_zero]
  rw [z, zero_add, Cell.fSlip, Score.parent_eq hf.pref, mulVec_neg,
    h.act₁ hf (h.tickTones (h.pref.echo hS)),
      ← h.differentiate, h.parts_stress, h.differentiate, h.dv]
  rfl

theorem fits (hf : u.Suits s i F) (hm : Tones s i m) : u.Fits s i m F where
  child := h.offset hf hm.pref
  sigma := h.sigma hf hm
  slip := h.slip hf (h.v hm)
  zero := h.solution hf hm
  left := fun hz => h.left hf hm hz
  right := fun hz => h.right hf hm hz
  send := fun hS => h.send hf hm hS

theorem slot (hm : Launch s i m) : u.SlotFacts s i m :=
  let t := hm.tones
  { X := h.loc.X hm.loc
    dv := h.dv m
    mean := (h.v t).mean
    offset := h.loc.offset hm.loc
    load := h.loc.load hm.loc
    fits := fun hf => h.fits hf t
    undo_pref := fun hz => h.pref.undo t.pref hz
    undo_loc := fun hz => h.loc.undo hm.loc hz
    via_pref := fun hz => h.pref.via t.pref hz
    dormant := fun x d ht =>
      ⟨h.blankV t x d ht, h.blankV (h.tickTones t.pref) x d ht,
       h.blankV (h.v t) x d ht, h.blankV (h.n t.pref) x d ht⟩ }

/-! ## Deformation updates in an aperture -/
variable {D : DifferentialLayer.Defo w.Sym}

/-- Rank-one formula for the updated deformation. -/
theorem update (hf : u.Suits s i F) (hm : DifferentialLayer.VPred post m) :
    F + u.offset m = DB.child F u.k (A.prim ∘ u.n m) (u.n m) := by
  rw [← h.offset hf hm, h.child (a := u.v m) hf.pref (h.pref.tangent hm), SingleAngleGeometry.stretch, h.dv]

theorem dg (hd : DifferentialLayer.DPred pre D) :
    DifferentialLayer.MPred pre (Cell.linGram u.F D) :=
  h.before.linGram h.F hd

/-- Velocity variation induced by varying the parent frame. -/
theorem dVel (hm : Tones s i m) (hd : DifferentialLayer.DPred pre D)
    (e : Cell.linBeta u.F D = 0) :
    (u.undo m (-(c).lin u.F (u.v m) D 0 0 0)).1 = u.tangent
      (-(Cell.linGram u.F D *ᵥ u.v m)) := by
  have hv := h.v hm
  have b := hv.mv (h.dg hd)
  refine Eq.trans ?_ (map_neg u.tangentHom _).symm
  apply h.drive h.F hd hv.pref b (h.inv.dotProduct (h.stretch hv.pref).pref b.pref)
  rw [e, DifferentialLayer.force_zero, map_comp_zero, add_zero]
  simp only [Cell.fc, Cell.fcLin,
    Cell.fcQuad, h.jac_h hv.pref, transpose_vecMulVec,
    GramTriple.outer_mulVec, zero_mulVec, smul_zero, add_zero]

/-- Time-response map applied to vary a given rate. -/
def _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.SingleAngleGeometry.bend (u : SingleAngleGeometry w)
    (D : DifferentialLayer.Defo w.Sym) (a : DifferentialLayer.Vec w.Sym) :=
  u.tangent (-(Cell.linGram u.F D *ᵥ a))

theorem bendRHS (hd : DifferentialLayer.DPred pre D) (ha : Tones s i a) :
    Tones s i (-(Cell.linGram u.F D *ᵥ a)) :=
  (ha.mv (h.dg hd)).neg

theorem bend (hd : DifferentialLayer.DPred pre D) (ha : Tones s i a) :
    Tones s i (u.bend D a) :=
  h.tangent_tones (h.bendRHS hd ha)

theorem d_bend (hd : DifferentialLayer.DPred pre D) (m) :
    u.d ∘ u.bend D (u.v m) = u.bend D (u.n m) := by
  change u.daMap ∘ u.tangent (-(Cell.linGram u.F D *ᵥ _)) = _
  rw [h.tangent h.across_d, map_comp_neg, h.across_d.mv (h.dg hd),
    show u.daMap ∘ u.v m = u.n m from h.dv m]; rfl

theorem lin_child (hm : Tones s i m) (hd : DifferentialLayer.DPred pre D) :
    (c).linChild u.F (u.v m) D (u.bend D (u.v m)) =
    DB.tangent u.F D u.k (A.prim ∘ u.n m) (u.n m)
      (A.prim ∘ u.bend D (u.n m)) (u.bend D (u.n m)) := by
  have hv := h.v hm
  have hz := (h.bend hd hv).pref
  dsimp only [Cell.linChild]
  rw [Score.parent_eq h.F, h.child hd hv.pref, h.jac_h hz, h.jacobian hz,
    SingleAngleGeometry.stretch, SingleAngleGeometry.stretch, h.dv, h.d_bend hd]; rfl

theorem wedge (ha : Tones s i a) :
    DB.wedge (u.linear (u.tangent a) - a) u.k = 0 := by
  rw [h.tangent_normal ha, DB.wedge_parallel]

theorem lin_beta (hm : Tones s i m) (hd : DifferentialLayer.DPred pre D)
    (e : Cell.linBeta u.F D = 0) :
    Cell.linBeta (u.F + u.offset m)
      ((c).linChild u.F (u.v m) D (u.bend D (u.v m))) = 0 := by
  rw [h.update h.self hm.pref, h.lin_child hm hd, DB.linBeta_tangent,
    e, zero_mulVec, add_zero, zero_add]
  simpa only [sub_neg_eq_add, SingleAngleGeometry.bend, SingleAngleGeometry.linear] using h.wedge (h.bendRHS hd (h.n hm.pref))

end Station

/-! ## Composing cup returns -/

variable {js : List I} {n : Node J} {R S : DifferentialLayer.Mat3 w.Sym}

theorem hear_self {x : w.Sym} (hx : s.stack.pref 0 x) :
    w.avgList js x = x :=
  w.avgList_eq_self.mpr fun k _ => hx.1 k (Fin.zero_le _)

theorem hear_avg (h : ∀ j, j ∈ js) (x) :
    w.avgList js ((s.cell i).avg x) = w.avgList js x := by
  have e : Function.Commute (w.avgList js) (s.cell i).avg :=
    Score.commute_avg fun k _ => (w.commute_avgList fun l _ => A.avg_comm k l).symm
  rw [e]
  exact Score.slow_iff.mpr fun k _ => w.indep_avgList (h k) x

theorem Across.comp {A B} (a : Across s n A) (b : Across s n B) :
    Across s n (A.comp B) where
  mul hx y := by simp only [AddMonoidHom.comp_apply, b.mul hx, a.mul hx]
  prim x := by simp only [AddMonoidHom.comp_apply, b.prim x, a.prim (B x)]

/-- Accumulated averages deferred. `R` is the actual return;
`S` the result of composing the unaveraged maps. -/
def Delay (s : Score w J) (js : List I) (n : Node J) (R S : DifferentialLayer.Mat3 w.Sym) : Prop :=
  DifferentialLayer.MPred (s.stack.pref n) R ∧ ∃ B, Across s n B ∧
    (∀ x, w.avgList js (B x) = w.avgList js x) ∧ R = S.map B

theorem Delay.refl (h : DifferentialLayer.MPred (s.stack.pref n) R) : Delay s js n R R :=
  ⟨h, AddMonoidHom.id _, ⟨fun _ _ => rfl, fun _ => rfl⟩, fun _ => rfl, rfl⟩

theorem Delay.via (h : Delay s js i.succ R S) (g : u.Station s i)
    {m} (hm : DifferentialLayer.VPred (s.stack.pref i.succ) m) :
    Delay s js i.succ (u.via m R) (u.via m S) :=
  ⟨g.pref.via hm h.1, by
    obtain ⟨B, b, e, rfl⟩ := h.2
    exact ⟨B, b, e, (g.via b hm S).symm⟩⟩

theorem Delay.avg (h : Delay s js i.succ R S) (hs : s.OK) (hj : ∀ j, j ∈ js) :
    Delay s js i.castSucc (R.map (s.cell i).avg) S := by
  refine ⟨fun j k => Score.pref_step.mpr
    ⟨(hs.pref_inv le_rfl).avg (h.1 j k), s.slow_avg ..⟩, ?_⟩
  obtain ⟨B, b, e, rfl⟩ := h.2
  exact ⟨_, (across_slot hs i).comp (b.shorter (Nat.le_succ _)),
    fun x => (hear_avg hj _).trans (e x), rfl⟩

theorem Delay.root (h : Delay s js 0 R S) : R = S.map (w.avgList js) := by
  obtain ⟨B, -, e, rfl⟩ := h.2
  exact Matrix.ext fun j k => (hear_self (h.1 j k)).symm.trans (e _)

variable {a : Slot J → SingleAngleGeometry w} {m : Slot J → DifferentialLayer.Vec w.Sym} {k : Slot J}

theorem spool : reel a m k S k.castSucc = S := by
  rw [reel, Fin.reverseInduction_castSucc]
  simp

theorem play (hik : i < k) : reel a m k S i.castSucc =
    (a i).via (m i) (reel a m k S i.succ) := by
  rw [reel, Fin.reverseInduction_castSucc]
  exact ite_eq_left hik

/-- Leading stress at any slot k can be returned through the earlier slots
without averaging along the way: apply their transmission maps, then average at
the root. This makes available the pathwise calculations. -/
theorem collapse {b : Batch w.Sym J} (hs : s.OK)
    (hall : ∀ i, i < k → (a i).Good s i ∧ (a i).Settles ∧ Launch s i (b.m i) ∧
      (a i).Suits s i (b.F i.castSucc) ∧ b.seat i = (a i).seat (b.m i) (b.F i.castSucc))
    (here : (b.seat k).sigma (s.cell k) = S.map (s.cell k).avg)
    (hS : DifferentialLayer.MPred (s.stack.pref k.succ) S)
    (hj : ∀ j, j ∈ js) :
    lead s.stack b k = (reel a b.m k S 0).map (w.avgList js) := by
  suffices hh : ∀ n ≤ k.castSucc,
      Delay s js n (leadAt s.stack b k n) (reel a b.m k S n) from
    (hh 0 (Fin.zero_le _)).root
  intro n
  induction n using Fin.reverseInduction with
  | last => exact fun h => False.elim ((Fin.castSucc_lt_last _).not_ge h)
  | cast i ih =>
    intro le
    rw [leadAt, Fin.reverseInduction_castSucc]
    rcases lt_or_eq_of_le (show i ≤ k from le) with e | rfl
    · obtain ⟨g, st, launch, hf, seat⟩ := hall i e
      have h : (a i).Station s i := ⟨g, hs, st⟩
      have d := ih e
      rw [ite_eq_left e, play e]
      change Delay _ _ _ ((b.seat i).send (s.cell i) (leadAt s.stack b k i.succ)) _
      rw [seat, h.send hf launch.tones d.1]
      exact (d.via h launch.tones.pref).avg hs hj
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, spool]
      change Delay _ _ _ ((b.seat i).sigma (s.cell i)) _
      rw [here]
      exact (Delay.refl hS).avg hs hj

end SingleAngleGeometry
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
