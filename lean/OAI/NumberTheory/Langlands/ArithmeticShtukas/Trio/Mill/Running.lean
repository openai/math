module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill.Line
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill.Cross
import OAI.NumberTheory.Langlands.GraphSquare

/-!
# Intertwining families
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] {c : Trio} (m : c.Mill) {X Y Z : c.B.R.N}
variable [Serre.Available.{0}] [Brew] [HavePrior]

abbrev left (P) {A B} (f : m.E.W.Mat A B) := m.E.R.active.wl P f
abbrev right {A B} (f : m.E.W.Mat A B) := m.E.R.active.wr f

variable {m} {P Q : m.Row}

abbrev stageX (m : c.Mill) (X) := (c.G.seq m.F) X

def ride (f : Mor P.T Q.T) (t : ℝ) : AT (m.action P t) (m.action Q t) where
  app X := (m.ev t).map (f ▷ₐ m.stageX X)
  natural g := by
    change (m.ev t).map (P.T ◁ₐ (c.G.seq m.F).map g) ≫ₐ _ =
      _ ≫ₐ (m.ev t).map (Q.T ◁ₐ (c.G.seq m.F).map g)
    rw [← (m.ev t).map_seq, ← (m.ev t).map_seq,wr_seq_wl,wl_seq_wr]

lemma ride_k (u : m.Thread P Q) (w t X) :
    m.k (m.right (u.mat w) (m.stageX X)) t = (ride (u.tick w) t).app X := by
  rw [right,Thread.mat,m.E.R.active.wr_passive]
  rfl

lemma run_view {w w' : m.W} {t} (ht : 0 < t) (u : m.Thread P Q) (x : c.S.pred X)
    (h : ∀ᶠ i in m.U.f, c.sends (c.G X ◁ₐ u.run i (m.atPt w' i))
      ((P.p i).side (m.V i) (m.atPt w i) ht x)
      ((Q.p i).side (m.V i) (m.atPt w' i) ht x)) :
    ((ride (u.tick w') t).app X).push (P.view w ht x) ≤ Q.view w' ht x :=
  m.sends_drop (u.tick w' ▷ₐ m.stageX X) _ _
    (h.mono fun i hi => (P.p i).front_sends _ _ ht x (Q.p i) _ _ hi)

lemma run_flow (u : m.Thread P Q) (h : u.flow) (w) {t} (ht : 0 < t) (x : c.S.pred X) :
    ((ride (u.tick w) t).app X).push (P.view w ht x) ≤ Q.view w ht x :=
  run_view ht u x (.of_forall fun _ => h _ _ _ _)

variable {x : c.S.pred (bip X Y)} {f : c.Loop (c.G X) (c.G Y)}
variable (m) {a b : ℝ}

lemma run_line (hx : c.Tracks x f) (ha : 0 < a) (hb : 0 < b)
    (u : m.Thread (m.whole a) (m.whole b))
    {w w' : m.W} {t} (ht : 0 < t)
    (h : ((ride (u.tick w') t).app (bip X Y)).push ((m.whole a).view w ht x) ≤
      (m.whole b).view w' ht x) :
    m.k (m.right (u.mat w') (m.stageX X) ≫ₐ m.line w' b x) t =
      m.k (m.line w a x ≫ₐ m.right (u.mat w') (m.stageX Y)) t := by
  rw [k,k,Wires.coeff_seq,Wires.coeff_seq]
  change m.k _ _ ≫ₐ _ = _ ≫ₐ m.k _ _
  rw [ride_k,ride_k]
  exact (AT.graphSb_inc ..).mp (by rw [m.casts hx w ha t ht,m.casts hx w' hb t ht]; exact h)

lemma line_flow (hx : c.Tracks x f) (ha : 0 < a) (hb : 0 < b)
    (u : m.Thread (m.whole a) (m.whole b)) (h : u.flow) (w) :
    m.right (u.mat w) (m.stageX X) ≫ₐ m.line w b x =
      m.line w a x ≫ₐ m.right (u.mat w) (m.stageX Y) :=
  m.ext _ _ fun _ ht => m.run_line hx ha hb u ht (run_flow u h w ht x)

lemma line_cross [LevelSourceAPI] (hx : c.Tracks x f) (hb : 0 < b) (ha : b ≤ a)
    {w w' : m.W} {q} (h : w.Close w' q) :
    m.E.W.Delay
      (m.right ((m.snip a b).mat w') (m.stageX X) ≫ₐ m.line w' b x -
        m.line w a x ≫ₐ m.right ((m.snip a b).mat w') (m.stageX Y)) (q*(a-b)) :=
  m.delay _ _ _ fun _ ht lt =>
    m.run_line hx (hb.trans_le ha) hb _ ht (run_view ht _ x
      ((m.meet h hb ha ht lt).mono fun _ hi => Plate.side_snip hi ht _ x))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
