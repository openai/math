module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.LimitCat
public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Horizon
public import OAI.ArithmeticGeometry.Langlands.LAND.Local.ShakeEval
public import OAI.NumberTheory.Langlands.LMS.VLimitAPI
public import OAI.NumberTheory.Langlands.BT.Limit
import OAI.NumberTheory.Langlands.LMS.LimitSolar

/-! # A horizon after a tight limit -/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open ArithmeticIntersections _root_.Filter _root_.Topology Hall

variable {I : Type} (V : UFrame I) {R : Arith} (S : LMS R.B)

structure Vista where
  M : LMS (cat V S)
  L : LMS.VLimit (limit V S) (fun _ => Seat.system S) M
  H : Horizon M

instance [HasHorizons] [LMS.VLimitTheory.{0}] [S.Pure] : Nonempty (Vista V S) := by
  obtain ⟨M, L⟩ := LMS.VLimitTheory.exists_vlimit (limit V S) (fun _ => Seat.system S)
  have := L.some.pure
  exact ⟨⟨M, L.some, (HasHorizons.exists_horizon M).some⟩⟩

variable {V S}

namespace Vista

variable (w : Vista V S) {A B : Row (cat V S)}

def row (A : Row (cat V S)) : BT.Limit V.ultra (fun i => Seat.system S (atRow A i)) (w.M A) :=
  w.L.row (rep A)

lemma shiftSum (h : A.Same B) (t : ℝ) :
    (w.row h.sum).Rep (fun i =>
      split (Seat.system S) (Row.same (atRow A i) (atRow B i)) t) (split w.M h t) :=
  w.L.rep_sum (ha := rep A) (hb := rep B)
    ((w.row A).rep_shift (w.row A).rep_zero t) (w.row B).rep_zero
    h (fun _ => Row.same _ _)

lemma tendsto_shake (h : A.Same B) (f : ∀ i, Mor (atRow A i).obj (atRow B i).obj) (t : ℝ) :
    Tendsto (fun i => shake (Seat.system S) (Row.same (atRow A i) (atRow B i)) (f i) t) V.f
      (𝓝 (shake w.M h (V.arrow A.obj.1 B.obj.1 f) t)) := by
  let e := Row.Iso.shear h (V.arrow A.obj.1 B.obj.1 f)
  let g (i : I) : (atRow h.sum i).Iso (atRow h.sum i) :=
    Row.Iso.shear (Row.same (atRow A i) (atRow B i)) (f i)
  have m := mark_of_arrow e (fun i => (g i).hom) rfl
  have l := w.shiftSum h t
  have q := w.L.rep_act (ha := rep _) (rep _) l e g
    (m.mono fun _ mi => mi _ rfl)
  exact (Hall.tendsto_dim h.sum).mul (l.tendsto_gap q)

end Vista

section

variable [LMS.RevalueAPI.{0}] {v : R.Place} (e : v.Eval)
variable {X Y : R.N}

/-- Neutral row, seated at zero. -/
@[instance_reducible] def chair (hx : 0 < len R.N X) : Row (Seat.cat e.system) :=
  Seat.seat (0 : e.system (hold hx))

lemma shake_chair (hx : 0 < len R.N X) (hy : 0 < len R.N Y)
    (f : Mor X Y) {t : ℝ} (ht : 0 ≤ t) :
    shake (Seat.system e.system) (Row.same (chair e hx) (chair e hy))
      ((Seat.enter _).map (R.nIncl.map f)) t = (len R.N).rk f * t := by
  erw [shake, Seat.gap_eq]
  exact shake_eval e hx hy f ht

end
end OAI.ArithmeticGeometry.Langlands.LAND.Local
