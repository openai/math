module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill.Dye
import OAI.NumberTheory.Langlands.GraphSquare

/-!
# A primitive gives a through matrix at a slot
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] {c : Trio} (m : c.Mill) {X Y Z : c.B.R.N}
variable [Serre.Available.{0}] [Brew] [HavePrior]

abbrev stage (P : m.Row) :=
  (c.G.seq m.F).toAF.seq (tLeft P.T)
abbrev action (P : m.Row) (t : ℝ) := (m.stage P).seq (m.ev t)

namespace Row
variable {m} (P : m.Row) (w : m.W) {t : ℝ}

def sample (ht : 0 < t) (x : c.S.pred X) :
    m.raw t (m.stage P X) :=
  fun i => (P.p i).front (m.V i) (m.atPt w i) ht x

def view (ht : 0 < t) (x : c.S.pred X) : Sb (m.action P t X) :=
  m.drop (P.sample w ht x)

lemma view_free (ht : 0 < t) (x : c.S.pred X) :
    m.E.R.SupportsSb ⊥ (P.view w ht x) :=
  m.drop_free _ (fun _ => Plate.front_free ..)

lemma view_down {u} (hu : 0 < u) (ht : 0 < t) (h : u ≤ t) (x : c.S.pred X) :
    (m.E.W.down h _).push (P.view w ht x) = P.view w hu x := by
  rw [view, ← m.drop_down]
  exact congrArg _ (funext fun i => (P.p i).front_down _ _ ht x hu h)

end Row

omit [HavePrior] in
lemma rank_constant (Z : c.A.N) :
    m.E.W.rank (m.F Z) = c.A.W.rank Z :=
  tendsto_nhds_unique (m.U.tendsto_spoolRank m.Aseq (m.F Z)) tendsto_const_nhds

variable {x : c.S.pred (bip X Y)} {f : c.Loop (c.G X) (c.G Y)}

lemma view_graph (hx : c.Tracks x f) (w) {t} (ht : 0 < t) {a} (ha : 0 < a) :
    ∃ g, (m.action (m.whole a) t).graphSb g = (m.whole a).view w ht x := by
  have lenX : len _ (m.action (m.whole a) t X) = t * (a * c.A.W.rank (c.G X)) := by
    change len _ (m.ev t (m.T a ⊗ₒ m.F (c.G X))) = _
    rw [ev,Wires.len_eval,m.E.R.rank_tensor,m.weight ha.le,m.rank_constant,max_eq_left ht.le]
  apply graph_of_len
  · rw [lenX]
    refine le_of_tendsto_of_tendsto
      (m.drop_len ((m.whole a).sample w ht x))
      ((hx.surf m.focus ha).const_mul t)
      (.of_forall fun i => le_of_eq ?_)
    dsimp only
    refine (((m.r i).panel a).front_rank (m.V i) (m.atPt w i) ht x).trans ?_
    rw [m.rank,mul_assoc, ← div_eq_mul_inv]
  apply eq_of_le_of_rk_ge le_top
  rw [show rk (⊤ : Sb (m.action (m.whole a) t X)) = _ from
    (Length.sb_top ..).trans lenX]
  refine le_of_tendsto_of_tendsto ((hx.surge m.focus ha).const_mul t)
    (m.post_len ((m.stage (m.whole a)).map bip.fst) ((m.whole a).sample w ht x))
    (.of_forall fun i => ?_)
  dsimp only
  rw [div_eq_mul_inv, ← mul_assoc, ← m.rank]
  exact Plate.front_push ..

abbrev TypeOf (a) (X) := m.stage (m.whole a) X

def Casts (a w) (x : c.S.pred (bip X Y)) (g : m.E.W.Mat (m.TypeOf a X) (m.TypeOf a Y)) :=
  ∀ t (ht : 0 < t), (m.action (m.whole a) t).graphSb (m.k g t) = (m.whole a).view w ht x

open Classical in
def line (w a) (x : c.S.pred (bip X Y)) :=
  epsilon (m.Casts a w x)

lemma casts (hx : c.Tracks x f) (w) {a} (ha : 0 < a) :
    m.Casts a w x (m.line w a x) := by
  classical
  apply Classical.epsilon_spec
  let P := m.whole a
  let k (t) : Mor (m.action P t X) (m.action P t Y) :=
    if h : 0 < t then (m.view_graph hx w h ha).choose else 0
  have g (t) (ht : 0 < t) : (m.action P t).graphSb (k t) = P.view w ht x := by
    simp only [k,dite_eq_left ht]
    exact (m.view_graph hx w ht ha).choose_spec
  refine ⟨m.E.W.mkMat k ?_, g⟩
  intro t u h
  rcases le_or_gt u 0 with hu | hu
  · rw [← sub_eq_zero]
    apply (len_faithful _).rk_eq_zero.mp
    apply le_antisymm _ (Length.rk_nonneg ..)
    exact ((len _).rk_le_tgt _).trans_eq
      ((m.E.W.len_eval ..).trans (by rw [max_eq_right hu,zero_mul]))
  let D : AT (m.action P t) (m.action P u) := ⟨fun _ => m.E.W.down h _, fun f =>
    m.E.W.coeff_down (m.lift.map ((m.stage P).map f)) h⟩
  refine ((D.graphSb_inc (k t) (k u)).mp ?_).symm
  rw [g u hu,g t (hu.trans_le h)]
  exact (P.view_down w hu _ h x).le

lemma line_free (hx : c.Tracks x f) (w) {a} (ha : 0 < a) :
    m.E.R.stored.Supports ⊥ (m.line w a x) := by
  intro i j h
  refine m.ext _ _ fun t ht => (m.action (m.whole a) t).graphSb_inj.mp ?_
  have e (i) :
      (m.action (m.whole a) t).graphSb
          (m.k (m.E.R.stored.move i (m.line w a x)) t) =
        m.E.R.moveSb i ((m.whole a).view w ht x) := by
    rw [k,m.E.R.coeff_move, ← m.casts hx w ha t ht, ← m.E.R.movePP_map]
    exact ((m.E.R.movePP t i).wireSb_graph_seq (m.stage _) _).symm
  rw [e,e]
  exact (m.whole a).view_free w ht x h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
