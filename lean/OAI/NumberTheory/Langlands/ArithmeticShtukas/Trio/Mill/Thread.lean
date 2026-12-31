module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill

/-!
# The componentwise families and resulting matrices
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] {c : Trio} (m : c.Mill) {X Y Z : c.B.R.N}

structure Thread (P Q : m.Row) where
  run (i : m.I) (z : c.Pt) : Mor (P.slot i) (Q.slot i)

namespace Thread
variable {m} {P Q R : m.Row} (f : m.Thread P Q)

def poly : Prop := ∀ i, c.Polynomial (f.run i)

def flow : Prop :=
  ∀ i z {t} (ht : 0 < t) {X} (x : c.S.pred X),
    c.sends (c.G X ◁ₐ f.run i z) ((P.p i).side (m.V i) z ht x)
      ((Q.p i).side (m.V i) z ht x)

abbrev low (i z) := c.A.W.wire.map (f.run i z)
variable [Serre.Available.{0}] [Brew] [HavePrior]

def tick (w : m.W) : Mor P.T Q.T :=
  m.knit P.T Q.T (fun i => f.run i (m.atPt w i))

def mat (w) := m.lift.map (f.tick w)

lemma mat_seq (g : m.Thread Q R) (w) :
    f.mat w ≫ₐ g.mat w = m.lift.map (f.tick w ≫ₐ g.tick w) :=
  (m.lift.map_seq ..).symm

lemma pure (w) : m.E.R.stored.Supports ⊥ (f.mat w) :=
  fun _ _ _ => (m.E.R.stored.move_passive ..).trans (m.E.R.stored.move_passive ..).symm

lemma bmat (w) :
    m.U.bmat _ P.T Q.T (fun i => f.low i (m.atPt w i)) = f.mat w :=
  m.U.bmat_wire _ _ _ (f.tick w)

lemma lifts (h : f.poly) : Slots.Seed.Lifts c.guitar f.mat :=
  ⟨⟨f.low,h, fun x => f.bmat (.point x)⟩, _,f.bmat .origin⟩

end Thread

lemma knit_ext [Serre.Available.{0}] [Brew] {X Y : m.spool} (f g : Mor X Y)
    (h : ∀ i, (m.pass i).map f = (m.pass i).map g) : f = g :=
  m.U.spoolMor_ext _ h

namespace Row
variable {m} (P Q R : m.Row)

instance : LE m.Row := ⟨fun A B => ∀ i, A.p i ≤ B.p i⟩

def snip : m.Thread P Q := ⟨fun i => (P.p i).snip (m.V i) (Q.p i)⟩

def rise (i) := (P.p i).inc (m.V i) (Q.p i)

variable [HavePrior]

lemma snip_poly (h : Q ≤ P) : (P.snip Q).poly :=
  fun i => ((Q.p i).poly_proj (Plate.size_le (h i))).wr _

lemma snip_flow [LevelSourceAPI] (h : Q ≤ P) : (P.snip Q).flow :=
  fun i z _ ht _ x => Plate.side_snip (Plate.catch_same (h i) z _) ht _ x

lemma snip_self (i z) : (P.snip P).run i z = aid _ := by
  rw [snip]
  change (P.p i).cut _ z ▷ₐ _ = _
  rw [Plate.cut_self,tMap_aid]

lemma snip_seq (h : R ≤ Q) (k : Q ≤ P) (i z) :
    (P.snip Q).run i z ≫ₐ (Q.snip R).run i z = (P.snip R).run i z := by
  have e := (Q.p i).cut_proj (R.p i) (Plate.size_le (k i)) (h i) z
  exact ((tRight (m.V i)).map_seq ..).symm.trans (congrArg _ e)

omit [HavePrior] in
lemma rise_self (i) : P.rise P i = aid _ := by
  rw [rise,Plate.inc,up,c.ride_self,tMap_aid]

omit [HavePrior] in
lemma rise_seq (h : P ≤ Q) (k : Q ≤ R) (i) :
    P.rise Q i ≫ₐ Q.rise R i = P.rise R i :=
  ((tRight (m.V i)).map_seq ..).symm.trans
    (congrArg _ (c.ride_seq c.q (Plate.size_le (h i)) (Plate.size_le (k i))))

lemma rise_snip (h : P ≤ Q) (i z) : P.rise Q i ≫ₐ (Q.snip P).run i z = aid _ := by
  let F := tRight (m.V i)
  exact ((F.map_seq ..).symm.trans
    (congrArg _ ((P.p i).cancel (Plate.size_le (h i)) z))).trans (F.map_aid _)

variable [Serre.Available.{0}] [Brew]

def inc : Mor P.T Q.T := m.knit P.T Q.T (P.rise Q)

def incl := m.lift.map (P.inc Q)

lemma snip_mat_self (w) : (P.snip P).mat w = aid _ := by
  rw [Thread.mat,← m.lift.map_aid]
  exact congrArg _ (m.knit_ext _ _ fun i => P.snip_self i _)

lemma snip_mat_seq (h : R ≤ Q) (k : Q ≤ P) (w) :
    (P.snip Q).mat w ≫ₐ (Q.snip R).mat w = (P.snip R).mat w := by
  rw [Thread.mat_seq]
  exact congrArg _ (m.knit_ext _ _ fun i => P.snip_seq Q R h k i _)

lemma incl_mat (h : P ≤ Q) (w) :
    P.incl Q ≫ₐ (Q.snip P).mat w = aid _ := by
  rw [incl,Thread.mat,← m.lift.map_seq,← m.lift.map_aid]
  exact congrArg _ (m.knit_ext _ _ fun i => P.rise_snip Q h i _)

end Row

abbrev snip (a b) := (m.whole a).snip (m.whole b)
abbrev proj (a n g) := (m.whole a).snip (m.spot a n g)

def rad (s a : ℝ) : m.Thread (m.whole a) (m.whole a) :=
  ⟨fun i => (m.r i).rad (m.V i) a s⟩

variable [HavePrior] {a b s : ℝ}

lemma rad_poly (hs : 0 ≤ s) (a) : (m.rad s a).poly :=
  fun i => (((m.r i).panel a).poly_shift (mul_nonneg c.d.P_pos.le hs)).wr _

lemma rad_flow (hs : 0 ≤ s) (a) : (m.rad s a).flow :=
  fun _ z _ ht _ x => Plate.side_needle _ (mul_nonneg c.d.P_pos.le hs) _ z ht x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
