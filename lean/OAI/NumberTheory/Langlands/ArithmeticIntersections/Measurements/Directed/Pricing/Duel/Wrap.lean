module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Circuit
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.FiniteArrowSums
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Gather
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Coherence

/-!
# Wrap a dueling session in an offer and probes

This gives the operations underlying closure in context.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac NNReal

namespace Duel

variable {C : Ac.{0}} [Tensor C]

/-- Shuffle catalyst factors to join the two probes. -/
abbrev spliceShuffle (O X Y a b : C) :
    IsoA ((O ⊗ₒ X ⊗ₒ Y) ⊗ₒ a ⊗ₒ b) (O ⊗ₒ (X ⊗ₒ a) ⊗ₒ Y ⊗ₒ b) :=
  (tAssoc ..).trans ((IsoA.refl _).tensor (tInterchange ..))

namespace Session

variable {O O' X Y X' Y' A B W a a' b b' : C}

variable (s : Session A B W) (g : Mor O O') (p : Jack .send X Y A) (q : Jack .take X' Y' B)

def wrap : Session (O ⊗ₒ X ⊗ₒ X') (O' ⊗ₒ Y ⊗ₒ Y') W where
  M := (O ⊗ₒ Y ⊗ₒ X') ⊗ₒ s.M
  start :=
    O ◁ₐ (p ▷ₐ X' ≫ₐ (tAssoc ..).hom ≫ₐ Y ◁ₐ (tBraid ..).hom ≫ₐ (tAssoc ..).inv) ≫ₐ
    (tAssoc ..).inv ≫ₐ _ ◁ₐ s.start ≫ₐ (tAssoc ..).inv
  finish :=
    (tAssoc ..).hom ≫ₐ _ ◁ₐ s.finish ≫ₐ (tAssoc ..).hom ≫ₐ
      g ⊗ₐ ((tAssoc ..).hom ≫ₐ Y ◁ₐ q)

lemma wrap_closed :
    (s.wrap g p q).closed = g ⊗ₐ Jack.attach s.closed p q := by
  dsimp only [closed,wrap,Jack.attach]
  strings

lemma wrap_touch (e : Jack .send a a' W) (t : Jack .take b b' W) :
    touch (s.wrap g p q).opened e t ≫ₐ (spliceShuffle ..).hom =
      (spliceShuffle ..).hom ≫ₐ g ⊗ₐ Jack.attach s.opened (p.pair e) (q.pair t) := by
  dsimp only [opened,Directed.opened,wrap,touch,spliceShuffle,
    Jack.attach,Jack.pair,Pole.join,Pole.other,tInterchange]
  strings

end Session

variable {I H : Type} {t : Timer I} {k : Kit C}
variable {L S : Label I} {A B W : I → C} {U V : Duo I C}

namespace XStep

abbrev left (x : XStep S W W U V) (r : ℝ) : Palm .send S W :=
  ⟨U.a,V.a,-r,x.emit⟩

abbrev right (x : XStep S W W U V) (r : ℝ) : Palm .take S W :=
  ⟨U.b,V.b,r,x.take⟩

variable {x : XStep S W W U V} {r : ℝ}

lemma Valid.left (h : x.Valid t k r) : (x.left r).Valid t k :=
  ⟨h.srcA,h.tgtA,h.rateA,h.free.mono fun _ d s => (d s).1⟩

lemma Valid.right (h : x.Valid t k r) : (x.right r).Valid t k :=
  ⟨h.srcB,h.tgtB,h.rateB,h.free.mono fun _ d s => (d s).2⟩

end XStep

abbrev selL (S L : Label I) : (S ×ₗ L).Arr L := fun _ => Prod.snd
abbrev selS (S L : Label I) : (S ×ₗ L).Arr S := fun _ => Prod.fst

/-- Append a palm placed at (u,c), charging time u and tint c. -/
abbrev widen {d : Pole} (p : Probe H d L A) (u : ℝ) (c : ℝ≥0) (e : Palm d S W) :=
  (p.pull (selL S L)).pair ((e.place u c).pull (selS S L))

namespace Beam

variable (m : Beam L A B W)

abbrev pull (r : S.Arr L) : Beam S A B W :=
  fun i l => m i (r i l)

lemma Tight.pull {m : Beam L A B W} {e} (h : m.Tight t k e) (r : S.Arr L) :
    (m.pull r).Tight t k e :=
  let ⟨_,_,b,p⟩ := h
  ⟨_,_,b,p.mono fun _ y _ => y _⟩

abbrev folded : Payload L A B :=
  fun i l => (m i l).closed

abbrev spread : Payload L (wires A W) (wires B W) :=
  fun i l => (m i l).opened

variable (o : Offer C H L) (p : Probe H .send L A) (q : Probe H .take L B)

abbrev packet :=
  o.pair (Probe.attach m.folded p q)

def wrap : Beam L (m.packet o p q).src.obj (m.packet o p q).tgt.obj W :=
  fun i l => (m i l).wrap (o.run i l) (p.run i l) (q.run i l)

lemma wrap_closed :
    (m.wrap o p q).closed = (m.packet o p q).total :=
  funext fun _ => finsum_congr fun _ => Session.wrap_closed ..

abbrev wide (u : ℝ) (c : ℝ≥0) (x : XStep S W W U V) (r : ℝ) :=
  (o.pull (selL S L)).pair (Probe.attach (m.pull (selL S L)).spread
    (widen p u c (x.left r)) (widen q u c (x.right r)))

lemma wide_bill (u : ℝ) (c : ℝ≥0) (x : XStep S W W U V) (r : ℝ) :
    (m.wide o p q u c x r).bill = (m.packet o p q).bill := by
  change o.bill + ((p.bill + u * -r) + (q.bill + u*r)) = o.bill + (p.bill + q.bill)
  ring

lemma wrap_flare (u : ℝ) (c : ℝ≥0) (x : XStep S W W U V) (r : ℝ) (i) :
    (m.wrap o p q).flare x i ≫ₐ
      (spliceShuffle (o.tgt.obj i) (p.tgt.obj i) (q.tgt.obj i)
        (V.a.obj i) (V.b.obj i)).hom =
    (spliceShuffle (o.src.obj i) (p.src.obj i) (q.src.obj i)
      (U.a.obj i) (U.b.obj i)).hom ≫ₐ (m.wide o p q u c x r).total i := by
  rw [flare,Offer.total,finsum_prod,Mor.finsum_seq,Mor.seq_finsum]
  refine finsum_congr fun s => ?_
  rw [Mor.finsum_seq,Mor.seq_finsum]
  exact finsum_congr fun l => (m i l).wrap_touch _ _ _ (x.emit i s) (x.take i s)

variable {m o p q}

lemma Tight.wrap (h : m.Tight t k 0) (oc : o.Legal t k)
    (pc : p.Legal t k) (qc : q.Legal t k) :
    (m.wrap o p q).Tight t k (m.packet o p q).src.energy := by
  obtain ⟨f,r,b,h⟩ := h
  let D := o.src.pair (p.tgt.pair q.src)
  have v : D.Valid t k := oc.src.pair (pc.tgt.pair qc.src)
  have e : Rate t (D.energy - (m.packet o p q).src.energy) p.rate := by
    change Rate t ((o.src.energy + (p.tgt.energy + q.src.energy)) -
      (o.src.energy + (p.src.energy + q.src.energy))) _
    rw [add_sub_add_left_eq_sub, add_sub_add_right_eq_sub]
    exact pc.rate
  have bound := (Size.expBound v.healthy.sized).mul b
  rw [add_zero] at bound
  refine ⟨_,_,bound.by_rate e,h.mono ?_⟩
  intro i hi l
  change k.rank (D.obj i ⊗ₒ (m i l).M) ≤ k.rank (D.obj i) * f i
  rw [k.rank_tensor]
  exact mul_le_mul_of_nonneg_left (hi l) (k.rank_nonneg _)

variable [QLinear C] [Zero H] {w : World I C H} {z : ℝ}

/-- If there is no win through a particular expansion, the corresponding
flare is invisible by the Link shuffle. -/
private lemma of_no_win {N : Label I} {d : Offer C H N} {A B : Rack I C H}
    {f : Arr A.obj B.obj}
    (a : Link w A d.src) (b : Link w B d.tgt)
    (sq : ∀ i, f i ≫ₐ b.map i = a.map i ≫ₐ d.total i)
    (bal : A.energy = B.energy) (v : d.Legal w.t w.k) (no : ¬ d.Win w z) :
    Shut w A B f (z-d.bill) := by
  have e : d.Balance := a.balance.symm.trans (bal.trans b.balance)
  have s : Shut w d.src d.tgt d.total (z-d.bill) :=
    ⟨v.safe e, le_of_not_gt fun p => no ⟨e,p⟩⟩
  apply ((s.pre a).post b.symm).eq
  refine .of_forall fun i => ?_
  rw [← sq, Mor.seq_assoc]
  change f i ≫ₐ (b.iso i).hom ≫ₐ (b.iso i).inv = _
  rw [IsoA.hom_inv,Mor.seq_aid]

private def shuffle {O X Y a b : Rack I C H} (ho : w.Valid O)
    (hx : w.Valid X) (hy : w.Valid Y) (ha : w.Valid a) (hb : w.Valid b) :
    Link w ((O.pair (X.pair Y)).pair (a.pair b))
      (O.pair ((X.pair a).pair (Y.pair b))) :=
  (Link.assoc ho (hx.pair hy) (ha.pair hb)).trans
    ((Link.refl ho).tensor (Link.interchange hx hy ha hb))

/-- Separation in context. -/
lemma separate
    (du : HasDuels w.t w.k w.b.obs) (wp : PortBounds w.t w.k W)
    (s : Modest w.t L) (tight : m.Tight w.t w.k 0)
    (tf : m.folded.Temp w.t w.k) (ts : m.spread.Temp w.t w.k)
    (oc : o.Legal w.t w.k) (pc : p.Legal w.t w.k) (qc : q.Legal w.t w.k)
    (h : (m.packet o p q).Win w z) (u : ℝ) (c : ℝ≥0) {ε} (pos : 0 < ε) :
    ∃ S, Small w.t S ε ∧ ∃ (U V : Duo I C) (x : XStep S W W U V) (r : ℝ),
      x.Valid w.t w.k r ∧ (m.wide o p q u c x r).Win w z := by
  let d := m.packet o p q
  have spark : Spark w d.src d.tgt (m.wrap o p q).closed (z-d.bill) := by
    rw [wrap_closed]
    exact ⟨(oc.pair (Probe.legal_attach tf pc qc)).safe h.balance,h.pos⟩
  by_contra no
  apply not_dim du wp s (tight.wrap oc pc qc) spark c pos
  intro S small U V r x v
  have nw : ¬ (m.wide o p q u c x r).Win w z :=
    fun t => no ⟨S,small,U,V,x,r,v,t⟩
  let a := shuffle (w := w) oc.src pc.src qc.src
    (Rack.valid_vert v.srcA c) (Rack.valid_vert v.srcB c)
  let b := shuffle (w := w) oc.tgt pc.tgt qc.tgt
    (Rack.valid_vert v.tgtA c) (Rack.valid_vert v.tgtB c)
  have wide : (m.wide o p q u c x r).Legal w.t w.k :=
    (oc.pull (selL S L)).pair (Probe.legal_attach (ts.pull (selL S L))
      ((pc.pull _).pair ((v.left.legal u c).pull (selS S L)))
      ((qc.pull _).pair ((v.right.legal u c).pull (selS S L))))
  have bal : d.src.energy + U.energy = d.tgt.energy + V.energy :=
    congrArg₂ (· + ·) h.balance v.balance
  have k := of_no_win a b (m.wrap_flare o p q u c x r) bal wide nw
  rw [wide_bill] at k
  exact k

end Beam

end Duel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
