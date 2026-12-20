module

public import OAI.NumberTheory.BSD.C11.H.W.Limit
public import OAI.NumberTheory.BSD.C11.A.Center.Fee
public import OAI.NumberTheory.BSD.C05.Energy.Limit.LimitAPI
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Tail

/-!
# Energy control in word charts after grading a RawW

Interface: estimates to make each limit (of ctr or raw scripts)
exist, with good energy control for Bridge purposes and Euler bounds.
An AirWord just fixes the shape; the low-stage data do not affect the conclusions.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness Filter Topology Paints
open scoped Matrix.Norms.Frobenius

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full] {R : RawW C}

namespace RawW.Grades

structure Ready (g : R.Grades) (β : Set.Ioc (0:ℝ) 1) : Prop where
  raw_fit {B : Stage} [B.Tensor] {Y : B.Obj} (w : AirWord (fun n => (R.P n).Y) Y (Fin 2))
    (p : Page w.hiObj w.loObj) :
    ∃ e, MatrixDegree.Fit (P := qPaint w.axis β) wFilter
      (fun n => (((g.raw n).col (w.hi n)).d (p.hi n)).real β) e
  ctr_fit {B : Stage} [B.Tensor] {Y : B.Obj} (w : AirWord (fun n => (R.P n).Y) Y (Fin 2))
    (p : Page w.hiObj w.loObj) :
    MatrixDegree.Fit (P := qPaint w.axis β) wFilter
      (fun n => (((g.ctr n).col (w.hi n)).d (p.hi n)).real β) 0
  raw_safe {B : Stage} [B.Tensor] {Y : B.Obj} (w : AirWord (fun n => (R.P n).Y) Y (Fin 2))
    (p : Page w.hiObj w.loObj) (X : (qPaint w.axis β).Swatch) (hx : 0 ≤ X) :
    Degree.Safe wFilter (fun n => ((((g.raw n).col (w.hi n)).d (p.hi n)).real β).view X)
  ctr_energy {B : Stage} [B.Tensor] {Y : B.Obj} (w : AirWord (fun n => (R.P n).Y) Y (Fin 2))
    (p : Page w.hiObj w.loObj) (X : (qPaint w.axis β).Swatch) (hx : 0 ≤ X) :
    Tendsto (fun n => (((((g.ctr n).col (w.hi n)).d (p.hi n)).real β).view X).energy) wFilter (𝓝 0)
  light {B : Stage} [B.Tensor] {Y : B.Obj} (w : AirWord (fun n => (R.P n).Y) Y (Fin 2))
    (p : Page w.hiObj w.loObj) {v : ℕ → QCol w.axis} {x} (hv : Tendsto v wFilter (𝓝 x)) :
    Tendsto (fun n => (R.P n).lightFee β (w.hi n) (p.hi n) (v n)) wFilter (𝓝 0) ∧
    Tendsto (fun n => ((((g.ctr n).col (w.hi n)).d (p.hi n)).probe (v n)).energy) wFilter (𝓝 0) ∧
    ∀ n, ((((g.ctr n).col (w.hi n)).d (p.hi n)).probe (v n)).Finite
  raw_ei (n) (w : Word (R.P n).Y (Fin 2)) (t : Sheet w.obj) :
    ((((g.raw n).col w).d t).real β).EI (((R.P n).euler w (Nat.card t.idx)).asEuler β)
  euler_bounded (w : Shape (Fin 2)) (k : ℕ) :
    (wFilter : Filter ℕ).IsBoundedUnder (· ≤ ·)
      (fun n => ‖((R.P n).euler w k).asEuler β‖)

end RawW.Grades

class ReadyAPI : Prop where
  ready {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
    [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol] {R : RawW C} {a : ℝ} {β : Set.Ioc (0:ℝ) 1}
    (h : R.Good a β) (g : R.Grades) (hg : g.Good) : g.Ready β

lemma RawW.Good.ready [ReadyAPI]
    [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
    {a : ℝ} {β : Set.Ioc (0:ℝ) 1}
    (h : R.Good a β) (g : R.Grades) (hg : g.Good) : g.Ready β :=
  ReadyAPI.ready h g hg

end OAI.NumberTheory.BSD.C11
