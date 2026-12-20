module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Launch.Labels
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Ticket
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Sample
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.TicketAPI
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Unary
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.ProductSystem
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Subst

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL

open Filter Topology Energy

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete]

namespace Ticket

variable {D : Desk C} (p : Ticket D) (β : Beta) (K : ℕ)

def sample : Sample C β where
  W := D.W
  σ := D.σ
  raw := D.r
  A := p.X
  chain := p.c
  t := p.lot.tint K

theorem act (x : Axis) :
    (p.sample β K).subst.act x = QMat.coord (p.X x) := by
  rw [Sample.subst, Subst.act_ofLinear]; rfl

theorem sample_e (x y : Axis) :
    (p.sample β K).e (β.sq x) (β.sq y) = p.e x y := by
  have push (x : Axis) :
      (p.sample β K).subst.push (β.sq x) =
        β.sq ((p.sample β K).subst.act x) :=
    (p.sample β K).subst.push_sq () x
  rw [Sample.e, Subst.euler_apply, push, push, β.qe_sq, act, act]
  change D.r.e ((QMat.split D.σ).vec (QMat.coord (p.X x))).cov
    ((QMat.split D.σ).vec (QMat.coord (p.X y))).cov = _
  simp [e]

theorem sample_test (x : Axis) :
    (p.sample β K).letter.single.test (β.sq x) = p.h x := by
  rw [p.h_eq β]
  refine Deg.ext (fun _ => .rfl) fun z => ?_
  let g := (D.r.realLetter β).single.deg z
  change (β.sq x).dot ((p.sample β K).subst.pull g) = (β.sq _).dot g
  rw [β.sq_dot, β.sq_dot, Subst.quad_pull, act]

theorem sample_g (a) (x) :
    ((p.sample β K).g a).quad x = p.lot.g false x a := by
  rw [← β.sq_dot, Sample.g, ← Deg.test_means, sample_test]
  rfl

def dForm (a : p.c.ι) : (1 : Beta).Form (Fin 2) :=
  (Subst.ofLinear 1 p.Y).pull (p.sec.means p.c a)

theorem d_quad (a) (x) : (p.dForm a).quad x = p.lot.g true x a := by
  rw [dForm, Subst.quad_pull, Subst.act_ofLinear, ← Beta.sq_dot, ← Deg.test_means]
  rfl

end Ticket

theorem Lot.corr_eq (l : Lot) (i) (β : Beta) (g : l.ι → β.Form (Fin 2))
    (quad : ∀ a x, (g a).quad x = l.g i x a) (x y) :
    l.corr β i x y = l.avg (fun a => (g a).Q (g a) (β.sq x) (β.sq y)) := by
  rw [corr, polar]
  unfold gram
  rw [← avg_sub, ← avg_sub, ← avg_add, div_eq_inv_mul, ← avg_mul, ← avg_mul, ← avg_sub]
  apply avg_congr
  intro a
  have e : (g a).quad (x+y) - (g a).quad (x-y) = 4 * (g a).bilin x y := by
    simp only [Form.quad, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Form.bilin_comm _ y x]
    ring
  simp only [β.Q_sq_self, ← quad]
  rw [show (g a).quad (x+y) = _ from sub_eq_iff_eq_add.mp e]
  ring

private theorem det_sq (g : (1 : Beta).Form (Fin 2)) :
    g.Q g ((1 : Beta).sq (test 0)) ((1 : Beta).sq (test 1)) = (g ()).mat.det := by
  have e (i j : Fin 2) : g.bilin (Pi.single i 1) (Pi.single j 1) = (g ()).mat i j := by
    change Pi.single i 1 ⬝ᵥ (g ()).mat.mulVec (Pi.single j 1) = _
    simp
  rw [Beta.Q_sq_self, test0, test1, Form.quad, Form.quad, e, e, e, Beta.val_one,
    Matrix.det_fin_two, (g ()).isSymm.apply 0 1]
  ring

namespace Ticket
variable {D : Desk C} (p : Ticket D) (β : Beta) (K : ℕ)

theorem sample_centered (x y : Axis) :
    (p.sample β K).centeredE (β.sq x) (β.sq y) = p.defect β false x y := by
  change _ = p.e x y - p.lot.corr β false x y
  rw [Sample.centeredE]
  simp only [sub_apply, sum_apply, smul_apply, sample_e]
  rw [p.lot.corr_eq false β _ (p.sample_g β K)]
  rfl

theorem det :
    p.lot.avg (fun a => (p.dForm a ()).mat.det) = - p.defect β true (CAL.test 0) (CAL.test 1) := by
  change _ = - -(p.lot.corr (1:Beta) true _ _)
  rw [neg_neg, p.lot.corr_eq true 1 _ p.d_quad]
  simp only [det_sq]

end Ticket

namespace Calibrated
variable [C.Rectangle] {β : Beta} {G : Guard C} {u : Ultrafilter ℕ}
  {K : ℕ} {D : ℕ → Desk C} {p : ∀ n, Ticket (D n)}
  (h : Calibrated β G u K D p)
include h

theorem moments : MatrixMoments u β (fun n => (p n).lot) K
    (fun n => ((p n).sample β K).gMat) (fun n a => ((p n).dForm a ()).mat) where
  valid := h.lot
  symm _ _ := SymMat.isSymm _
  d_symm _ _ := SymMat.isSymm _
  quad n := (p n).sample_g β K
  d_quad n := (p n).d_quad
  fourth := h.fourth
  cube := h.cube
  corners := h.corners
  det := by
    simp_rw [Ticket.det _ β]
    simpa using (h.defect true (test 0) (test 1)).neg
  mix := h.mix

theorem sample : Sample.ValidSeq u (shades K) (fun n => (p n).sample β K) where
  valid n := {
    raw := (h.desk n).raw
    regular := ⟨((h.valid n).h 0).lo, ((h.valid n).h 0).hi⟩
    finite := h.finite n
  }
  tendsto_withinV := h.vh
  tendsto_centeredE_sq x y := by
    simp_rw [Ticket.sample_centered]
    exact h.defect false x y
  labels := h.moments.labels

end Calibrated
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
