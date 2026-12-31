module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill.Dye

/-!
# Crossing law for restrictions and radicals
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] {c : Trio} (m : c.Mill) {X Y Z : c.B.R.N}

def Meet (a b : ℝ) (w w' : m.W) (t : ℝ) [HavePrior] : Prop :=
  ∀ᶠ i in m.U.f,
    ((m.r i).panel a).Catch ((m.r i).panel b) (m.atPt w i) (m.atPt w' i) t

variable [HavePrior]
variable {a b t q : ℝ}

lemma meet_self (h : b ≤ a) (w) (t) : m.Meet a b w w t :=
  .of_forall fun i => Plate.catch_same (m.mono h i) _ _

lemma meet {w w' : m.W} (h : w.Close w' q) (hb : 0 < b) (ha : b ≤ a)
    (ht : 0 < t) (lt : t < q*(a-b)) :
    m.Meet a b w w' t :=
  (m.close h).mono fun i hi =>
    (m.r i).catches hb (ha.lt_of_ne (by rintro rfl; simp at lt; exact ht.not_gt lt)) _ _ hi ht lt

omit [HavePrior] in
private lemma wr {A B : c.A.N} {f g : Mor A B}
    (h : (c.EV t).map f = (c.EV t).map g) (V) :
    (c.EV t).map ((tRight V).map f) = (c.EV t).map ((tRight V).map g) :=
  ((c.A.R.activeAt t).wr_passive ..).symm.trans
    ((congrArg (fun k => (c.A.R.activeAt t).wr k V) h).trans
      ((c.A.R.activeAt t).wr_passive ..))

variable [Serre.Available.{0}] [Brew]

lemma cut_cross {w w' : m.W} (h : w.Close w' q) {l}
    (hl : 0 < l) (hb : l ≤ b) (ha : b ≤ a) :
    m.E.W.Delay ((m.snip a b).mat w ≫ₐ (m.snip b l).mat w' -
      (m.snip a l).mat w') (q*(b-l)) := by
  apply m.delay
  intro t ht lt
  rw [Thread.mat, Thread.mat, ← m.lift.map_seq]
  refine m.edge_eq _ ((m.snip a l).tick w') ((m.meet h hl hb ht lt).mono ?_)
  intro i hi
  have e := wr (hi.proj_cut (Plate.size_le (m.mono ha i))) (m.V i)
  rw [AF.map_seq ( tRight _)] at e
  exact e

lemma rad_eq {w w' : m.W} (h : m.Meet a b w w' t) {s} (hs : 0 ≤ s) :
    m.k ((m.snip a b).mat w' ≫ₐ (m.rad s b).mat w') t =
      m.k ((m.rad s a).mat w ≫ₐ (m.snip a b).mat w') t := by
  unfold Thread.mat
  rw [← m.lift.map_seq,← m.lift.map_seq]
  refine m.edge_eq _ _ (h.mono ?_)
  intro i hi
  have e := wr (hi.shift (mul_nonneg c.d.P_pos.le hs)) (m.V i)
  rw [AF.map_seq ( tRight _),AF.map_seq ( tRight _)] at e
  exact e

lemma cut_rad (w) (hab : b ≤ a) {s} (hs : 0 ≤ s) :
    (m.snip a b).mat w ≫ₐ (m.rad s b).mat w =
      (m.rad s a).mat w ≫ₐ (m.snip a b).mat w :=
  m.E.W.coeff_ext fun t => m.rad_eq (m.meet_self hab w t) hs

lemma rad_cross {w w' : m.W} (h : w.Close w' q)
    (hb : 0 < b) (ha : b ≤ a) {s} (hs : 0 ≤ s) :
    m.E.W.Delay ((m.snip a b).mat w' ≫ₐ (m.rad s b).mat w' -
      (m.rad s a).mat w ≫ₐ (m.snip a b).mat w') (q*(a-b)) :=
  m.delay _ _ _ (fun _ ht lt => m.rad_eq (m.meet h hb ha ht lt) hs)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
