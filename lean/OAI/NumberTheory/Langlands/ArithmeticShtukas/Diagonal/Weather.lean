module

public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
public import OAI.NumberTheory.Langlands.Wires.RunPort
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.Length.ProfileDefs
import OAI.NumberTheory.Langlands.Wires.Flow

/-!
# Through specialization over active horizontal coefficients

A family of specializations from a child stock `G` to every positive
window of a through system. In the application `H` specializes
horizontally, the residue of a predicate in `G` lies in `H`,
and the system receives the specializations of a cut and its
residue as cuts with distance o(d) in short windows of length d.
All in **V** orientation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} (G H : Stock K S)

structure Tie where
  inc : H.port.Emb G.port
  res : G.port.Spec H.port

variable {G H}

structure Tie.Laws (t : Tie G H) : Prop where
  res_inc {X} (p : Sb (H.F X)) : t.res.sb (t.inc.sb p) = p
  move_inc (m) {X} (p : Sb (H.F X)) :
    t.inc.sb ((H.ctrl.run m).wireSb p) = (G.ctrl.run m).wireSb (t.inc.sb p)
  move_res (m) {X} (p : Sb (G.F X)) :
    t.res.sb ((G.ctrl.run m).wireSb p) = (H.ctrl.run m).wireSb (t.res.sb p)

variable [Wires.ExtensionKit.{0,0}] (G H) (B : Cloud) (F : TFun K B.N)

structure Weather where
  /-- Through specialization on child cuts. -/
  sp {d} (hd : 0 < d) : G.port.Spec ((B.R.port hd).pull F)
  /-- Embedding on parent cuts, compatible by `Laws`. -/
  hor {d} (hd : 0 < d) : H.port.Emb ((B.R.port hd).pull F)

namespace Weather

variable {G H B F} (w : Weather G H B F)

/-- Totalized by assigning ⊥ at nonpositive widths. -/
def cut (d : ℝ) {X} (p : Sb (G.F X)) : Sb (B.W.eval d (F X)) :=
  if hd : 0 < d then (w.sp hd).sb p else ⊥

theorem cut_eq {d} (hd : 0 < d) {X} (p : Sb (G.F X)) :
    w.cut d p = (w.sp hd).sb p :=
  dite_eq_left hd

structure Laws (t : Tie G H) : Prop where
  horizontal {d} (hd : 0 < d) {X} (p : Sb (H.F X)) :
    (w.hor hd).sb p = w.cut d (t.inc.sb p)
  down {c d} (le : c ≤ d) {X} (p : Sb (G.F X)) :
    (B.W.down le (F X)).push (w.cut d p) = w.cut c p
  short {X} (p : Sb (G.F X)) :
    Tendsto (fun d => dist (w.cut d p) (w.cut d (t.inc.sb (t.res.sb p))) / d)
      (𝓝[>] 0) (𝓝 0)

/-- Long law in child units (for `G` of unit mass normalization). -/
def Long : Prop :=
  ∀ {X} (p q : Sb (G.F X)),
    Tendsto (fun d => dist (w.cut d p) (w.cut d q) / d) atTop (𝓝 (dist p q))

def Move (m : S.Move) (n : B.S.Move) : Prop :=
  ∀ (d : ℝ) {X} (p : Sb (G.F X)),
    w.cut d ((G.ctrl.run m).wireSb p) = B.R.moveSb n (w.cut d p)

def Supports (a : S.Region) (b : B.S.Region) : Prop :=
  ∀ (d : ℝ) {X} {p : Sb (G.F X)},
    G.ctrl.Supports a p → B.R.SupportsSb b (w.cut d p)


theorem size (d : ℝ) {X} (p : Sb (G.F X)) :
    (len B.C).sb (w.cut d p) = ((len G.C).sb p / G.port.W) * max d 0 := by
  by_cases hd : 0 < d
  · rw [cut_eq _ hd, max_eq_left hd.le]
    exact (div_eq_iff hd.ne').mp (Porthole.Spec.size (w.sp hd) p)
  · rw [cut, dite_eq_right hd, max_eq_right (not_lt.mp hd), mul_zero, Length.sb_bot]

variable {w} {t : Tie G H}

theorem Laws.flat (h : w.Laws t) (d : ℝ) {X} (p : Sb (G.F X)) :
    (len B.C).Flat d (w.cut d p).obj :=
  B.W.flat_of_push_down (fun d => w.cut d p)
    (fun le => h.down le p) _ (fun d => w.size d p) d

end Weather

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
