module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Face
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Sleeve
public import OAI.NumberTheory.Langlands.StepSum
import OAI.NumberTheory.Langlands.Sq.SqProdPi

/-!
# Packet paper

We issue a packed letter from a masked ambient matrix, through K addresses.
This letter is admitted by the ink; it also has a version on the packet Mount,
after the canonical K framing. Each Readout computes this letter on the
canvas, legwise.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply PIT

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {r : S.Record} {T : Tray}
variable {X Y Z : K} {g h k : Grade}

variable {v : x.View} {P Q : Pattern K} {c : Canvas K}

open Coat

/-- Operating camera. -/
structure Camera (x : Costume E S) (r : S.Record) (T : Tray) where
  jacket : x.Jacket r T
  pen : jacket.coat.Ink x.B.A
  still : Still x pen.toMedium
  store : pen.Adder

abbrev tiles (E : Costumer K) (T : Tray) (P : Pattern K) (y : P.idx) :=
  face E T (P.term y)

abbrev pocket (E : Costumer K) (T : Tray) (P : Pattern K) :=
  bipro (tiles E T P)

namespace Camera
variable (a : Camera x r T)

abbrev ink := a.pen.toMedium

variable (p : Ticket x P) (q : Ticket x Q)
abbrev packet (v : x.View) := a.store.packet (x.eye v) p.pkt

abbrev stage := a.store.sum P.idx fun y => (p.tile T y).aux
abbrev stageMap (x : Costume E S) (T : Tray) (P : Pattern K) :=
  x.wire.toAF.mapBipro (P.bipro (sky E T))

/-- From K-assets to mount. -/
abbrev gate : IsoA (x.wire (pocket E T P)) (a.stage p).obj :=
  (stageMap x T P).viaIso _ fun y => (p.tile T y).iso.symm

lemma gate_in (y) :
    x.wire.map (bipro.incl (tiles E T P) y) ≫ₐ (a.gate p).hom =
      (p.tile T y).iso.inv ≫ₐ (a.stage p).incl y :=
  BiproData.viaIso_incl (stageMap x T P) (a.stage p) _ y

lemma gate_out (y) :
    (a.gate p).hom ≫ₐ (a.stage p).proj y =
      x.wire.map (bipro.proj (tiles E T P) y) ≫ₐ (p.tile T y).iso.inv :=
  BiproData.viaIso_proj (stageMap x T P) (a.stage p) _ y

lemma out_gate (y) :
    (a.gate p).inv ≫ₐ x.wire.map (bipro.proj (tiles E T P) y) =
      (a.stage p).proj y ≫ₐ (p.tile T y).iso.hom := by
  have e := congrArg (fun f => (a.gate p).inv ≫ₐ f ≫ₐ (p.tile T y).iso.hom) (a.gate_out p y)
  simp [Mor.seq_assoc] at e
  exact e.symm


lemma ok_sum {ι : Type} [Fintype ι] {X Y} (f : ι → x.B.Arr X Y) (h : ∀ i, a.ink.ok (f i)) :
    a.ink.ok (∑ i, f i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact a.ink.zero
  | @insert i s no ih => rw [Finset.sum_insert no]; exact a.ink.add (h i) ih

set_option backward.isDefEq.respectTransparency.types false in
lemma open_gate : lit x a.ink (a.gate p) := by
  let b := stageMap x T P
  constructor
  · have h : admits x a.ink ((aid b.obj) ≫ₐ (a.gate p).hom) := by
      erw [← b.total, Mor.sum_seq, admits, x.B.F.map_sum]
      apply ok_sum
      intro y
      erw [Mor.seq_assoc, a.gate_in]
      exact Tab.admit_seq (a.still.map _) (Tab.admit_seq
        ((p.tile T y).clear a.still).2 (a.store.incl ..))
    rwa [Mor.aid_seq] at h
  · have h : admits x a.ink ((a.gate p).inv ≫ₐ (aid b.obj)) := by
      erw [← b.total, Mor.seq_sum, admits, x.B.F.map_sum]
      apply ok_sum
      intro y
      erw [← Mor.seq_assoc, a.out_gate]
      exact Tab.admit_seq (Tab.admit_seq (a.store.proj ..)
        ((p.tile T y).clear a.still).1) (a.still.map _)
    erw [Mor.seq_aid] at h
    exact h

abbrev plank (m : p.belt q T) :
    x.B.Arr (a.stage p).obj (a.stage q).obj :=
  ∑ y, ∑ z, x.B.F.map ((a.stage p).proj y) ≫ₐ
    Ent.eval (m.at y z) ≫ₐ x.B.F.map ((a.stage q).incl z)


section
variable (v)
abbrev bead (y) := a.jacket.coat.plate (x.eye v) (p.tab y).aux (P.term y).g

lemma proj (y) :
    (a.packet p v).q.Square (a.bead v p y).q
      ((x.eye v).eval.map ((a.stage p).proj y))
      ((x.eye v).eval.map (p.pkt.proj _ y)) :=
  bundle_proj ((x.eye v).eval.mapBipro (a.stage p)) (p.pkt.sum (x.gear r) (x.eye v).eval) (fun t => (a.bead v p t).q) y

lemma incl (y) :
    (a.bead v p y).q.Square (a.packet p v).q
      ((x.eye v).eval.map ((a.stage p).incl y))
      ((x.eye v).eval.map (p.pkt.incl _ y)) :=
  bundle_incl ((x.eye v).eval.mapBipro (a.stage p)) (p.pkt.sum (x.gear r) (x.eye v).eval) (fun t => (a.bead v p t).q) y


omit [Tensor K] in
private lemma squares {C D : Ac} [Abel D] (F : AF C D) {A B X Y}
    {i : Sq (F A) (F B)} {j : Sq (F X) (F Y)}
    {ι : Type} [Fintype ι] {u : ι → Mor A X} {w : ι → Mor B Y}
    (h : ∀ t, i.Square j (F.map (u t)) (F.map (w t))) :
    i.Square j (F.map (∑ t, u t)) (F.map (∑ t, w t)) := by
  rw [F.map_sum, F.map_sum]; exact Sq.square_sum _ h

lemma plank_fit (m : p.belt q T) (f : p.line q r) (h : Masks a.jacket a.ink p q f m) :
    a.ink.ok (a.plank p q m) ∧
    (a.packet p v).Fits (a.packet q v) (a.plank p q m) ((x.eye v).map f.eval) := by
  constructor
  · exact ok_sum a _ fun y => ok_sum a _ fun z =>
      a.ink.seq (a.store.proj ..) (a.ink.seq (a.pen.act (h y z).2 _) (a.store.incl ..))
  erw [plank, Mount.Fits, Mat.eval]
  unfold Bench.Eye.map
  refine squares (x.eye v).view (fun y => squares (x.eye v).view (fun z => ?_))
  erw [AF.map_seq, AF.map_seq,
    (x.eye v).view.map_seq (x.B.F.map (p.pkt.proj (x.gear r) y)),
    (x.eye v).view.map_seq (Ent.eval (f.at y z))]
  exact (a.proj v p y).seq (((h y z).1.square (x.eye v)
    (add_sub_cancel (p.pkt.term y).g (q.pkt.term z).g)).seq (a.incl v q z))

end

set_option backward.isDefEq.respectTransparency.types false in
lemma plank_cell (m : p.belt q T) (y z) :
    x.B.F.map ((a.stage p).incl y) ≫ₐ a.plank p q m ≫ₐ x.B.F.map ((a.stage q).proj z) =
      Ent.eval (m.at y z) := by
  rw [plank]
  simp only [Mor.sum_seq, Mor.seq_sum]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single z]
    · simp only [Mor.seq_assoc]
      erw [← AF.map_seq, (a.stage q).diag, AF.map_aid, Mor.seq_aid,
        ← Mor.seq_assoc, ← AF.map_seq, (a.stage p).diag, AF.map_aid, Mor.aid_seq]
    · intro b _ ne
      simp only [Mor.seq_assoc]
      erw [← AF.map_seq, (a.stage q).off ne, AF.map_zero, Mor.seq_zero, Mor.seq_zero, Mor.seq_zero]
    · simp
  · intro b _ ne
    apply Finset.sum_eq_zero
    intro _ _
    simp only [Mor.seq_assoc]
    erw [← Mor.seq_assoc, ← AF.map_seq, (a.stage p).off ne.symm]
    simp
  · simp

/-- Letter on the pocket Room. -/
abbrev packed (m : p.belt q T) : x.Msg (pocket E T P) (pocket E T Q) :=
  x.B.F.map (a.gate p).hom ≫ₐ a.plank p q m ≫ₐ x.B.F.map (a.gate q).inv

lemma packed_cell (m : p.belt q T) (y z) :
    (letter x).map (bipro.incl _ y) ≫ₐ a.packed p q m ≫ₐ (letter x).map (bipro.proj _ z) =
      (p.tile T y).peel (q.tile T z) (Ent.eval (m.at y z)) := by
  change x.B.F.map _ ≫ₐ (_ ≫ₐ _ ≫ₐ _) ≫ₐ x.B.F.map _ = _
  simp only [Mor.seq_assoc]
  erw [← Mor.seq_assoc, ← x.B.F.map_seq, a.gate_in, x.B.F.map_seq,
    ← x.B.F.map_seq (a.gate q).inv, a.out_gate,
    x.B.F.map_seq ((a.stage q).proj z), Mor.seq_assoc]
  erw [raₐ% plank_cell _ _ _ m y z]

lemma packed_ok (m : p.belt q T) (h : a.ink.ok (a.plank p q m)) :
    a.ink.ok (a.packed p q m) :=
  a.ink.seq (a.open_gate p).1 (a.ink.seq h (a.open_gate q).2)

variable (i : Image v a.ink c)

lemma print_cell (m : p.belt q T) (h : a.ink.ok (a.plank p q m)) (y z) :
    c.see.map (bipro.incl _ y) ≫ₐ i.print (a.packed p q m) ≫ₐ
      c.see.map (bipro.proj _ z) = p.showAt q i m y z := by
  rw [← i.pass (bipro.incl _ y), ← i.pass (bipro.proj _ z)]
  erw [← i.seq (a.packed_ok p q m h) (a.still.map _),
    ← i.seq (a.still.map _) (a.ink.seq (a.packed_ok p q m h) (a.still.map _)), packed_cell]

abbrev place (v : x.View) :
    IsoA ((live x v).see (pocket E T P)) ((x.eye v).eval (a.packet p v).wire) :=
  (x.eye v).eval.iso (a.gate p)

abbrev aisle :
    IsoA (c.see (pocket E T P)) (i.film.v (a.packet p v).wire) :=
  (i.seat _).trans
    (i.film.iso (i := x.B.F.iso (a.gate p)) (a.open_gate p))

lemma wash (u : (tags x v).pred (pocket E T P)) :
    i.film.wash _ ((a.place p v).hom.push u) =
      (a.aisle p i).hom.push (i.σ.sp u) := by
  rw [aisle, IsoA.trans_hom, Mor.seq_push, ← i.wash]
  exact (i.film.iso_push (i := x.B.F.iso (a.gate p)) (a.open_gate p) u).symm

lemma aisle_plank (m : p.belt q T) (h : a.ink.ok (a.plank p q m)) :
    (a.aisle p i).hom ≫ₐ i.film.sp (a.plank p q m) ≫ₐ (a.aisle q i).inv =
      i.print (a.packed p q m) := by
  rw [Image.print, packed]
  erw [i.film.seq (a.open_gate p).1 (a.ink.seq h (a.open_gate q).2),
    i.film.seq h (a.open_gate q).2]
  rw [aisle, aisle, IsoA.trans_hom, IsoA.trans_inv]
  simp only [Mor.seq_assoc]
  rfl

end Camera
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
