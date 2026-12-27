module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Spot.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ferry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works.Inverted


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

section
variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {D : AddSubmonoid (Cut T)} {X Y : T ⥤ C} {a b c : T}
variable {f : Sat X Y a}

lemma SharedCat.Sat.InvertedBy.mer {g : Sat Y X b} (h : f.InvertedBy g) (l : Mer.Fee D a) (r : Mer.Fee D b) :
    (Mer.ofSat D f).comp (Mer.ofSat D g) = .id D X := by
  rw [← Mer.ofSat_comp]
  rw [h.left]
  exact Mer.ofSat_relax _ _ ((l.add r).sub .zero).1

end

lemma SharedCat.Sat.InvertedBy.descend {T C : Type*} [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Category* C] [Abelian C] {X Y : T ⥤ C} {ps qs a b}
    {f : Sat (QSlot X ps) (QSlot Y ps) a} {g : Sat (QSlot Y ps) (QSlot X ps) b}
    (e : f.InvertedBy g) (i : QSlot.Restr X ps qs) (j : QSlot.Restr Y ps qs) :
    (f.descend i j).InvertedBy (g.descend j i) :=
  ⟨e.nonneg, by rw [← Sat.descend_comp,e.left,Sat.descend_relax,Sat.descend_id],
    by rw [← Sat.descend_comp,e.right,Sat.descend_relax,Sat.descend_id]⟩

namespace P4.WX.Step.Binds

variable {C : Context} {W V : WX C} {s : W.Step V}
variable {x : W.α → Wrd W.I} {y : V.α → Wrd V.I}
variable {ps : List (Cut W.T)} {qs : List (Cut V.T)}

lemma nilPair (w : s.Binds x ps y qs) : s.Binds x [] y [] :=
  ⟨.nil w.src.valid _,.nil w.tgt.valid _,w.sync.w,.nil⟩

end P4.WX.Step.Binds

namespace P6.Translate

set_option maxHeartbeats 30000
open Divide

namespace Setup

variable (X : Setup)

abbrev headWord : WW Unit := 1 * WW.atom (.plus X.source.V) ()

abbrev bedWord : WW Unit :=
  WW.atom tplus () * WW.atom (.plus X.target.V) ()

def pinFork : X.headWord.coeff ≅ X.bedWord.coeff :=
  Coeff.unitTensorIso _ ≪≫ X.iso ≪≫ Coeff.tensorComm _ _

end Setup

namespace Spot

variable {X : Stage} (A : Spot X) {I J : Type} (b : Bgt I)

/-- Fuse V (+ spectator) into Tate × H at a common pivot. -/
abbrev fork (i) : WOp (A.left b i) (A.split b i) :=
  (WAtom.coeff _ _ X.pinFork.hom.matrix).op

lemma forkWorks : (X.W b).station.Works .glob 0 (A.fork b) :=
  Station.Basic.geo (S := (X.W b).station) X.headWord X.bedWord A.pivot (.const _ A.q) X.pinFork.hom.geo
    ((A.atTag false).valid b) (A.split_valid b)

abbrev unfork (i) : WOp (A.split b i) (A.left b i) :=
  (WAtom.coeff _ _ X.pinFork.inv.matrix).op

lemma unforkWorks : (X.W b).station.Works .glob 0 (A.unfork b) :=
  Station.Basic.geo (S := (X.W b).station) X.bedWord X.headWord A.pivot (.const _ A.q) X.pinFork.inv.geo
    (A.split_valid b) ((A.atTag false).valid b)

abbrev baseFork : Sat
    (WX.Paint.origin (X.W b) (A.left b) [])
    (WX.Paint.origin (X.W b) (A.split b) []) 0 :=
  (X.W b).station.eval [] 0 (A.fork b)

abbrev baseUnfork : Sat
    (WX.Paint.origin (X.W b) (A.split b) [])
    (WX.Paint.origin (X.W b) (A.left b) []) 0 :=
  (X.W b).station.eval [] 0 (A.unfork b)

lemma inverted : (A.baseFork b).InvertedBy (A.baseUnfork b) := by
  refine (A.forkWorks b).invertedBy (A.unforkWorks b) (by simp)
    (fun i p l _ => ?_) (fun i p l _ => ?_) <;>
  simp [fork,unfork] <;> erw [← Matrix.castInt_mul]
  · erw [Coeff.iso_inv_mul_hom, Matrix.castInt_one]
  · erw [Coeff.iso_hom_mul_inv, Matrix.castInt_one]

abbrev fuse (ps : List (Cut (X.W b).T)) :=
  (A.baseFork b).descend ((Press.nil (ps := ps)).restrict _) (Press.nil.restrict _)

abbrev unfuse (ps : List (Cut (X.W b).T)) :=
  (A.baseUnfork b).descend ((Press.nil (ps := ps)).restrict _) (Press.nil.restrict _)

lemma fuse_inverted (ps) : (A.fuse b ps).InvertedBy (A.unfuse b ps) :=
  (A.inverted b).descend ..

lemma fuse_descend {ps qs}
    (i : QSlot.Restr ((X.W b).XG (.clear _) (A.left b)) ps qs)
    (j : QSlot.Restr ((X.W b).XG (.clear _) (A.split b)) ps qs) :
    (A.fuse b ps).descend i j = A.fuse b qs :=
  Sat.descend_descend ..

variable {b} {c : Bgt J} {r : J → I}
variable {p : Spend b} {q : Spend c}

lemma coast_meets (h : b.Change c r) :
    Coast.Meets (X.hop h) (A.coast b) (A.coast c) :=
  ⟨rfl,rfl,rfl,X.hop_mark h,A.melody_step h true⟩

lemma binding (h : b.Change c r) (i : Bool) :
    (X.hop h).Binds ((A.atTag i).score b) (A.cuts b) ((A.atTag i).score c) (A.cuts c) :=
  ⟨(A.atTag i).blank b,(A.atTag i).blank c,(A.atTag i).matchesTray h⟩

lemma splitBinding (h : b.Change c r) :
    (X.hop h).Binds (A.split b) (A.cuts b) (A.split c) (A.cuts c) :=
  ⟨A.cuts_blank (A.split_valid b), A.cuts_blank (A.split_valid c),
    (A.coast_meets h).wordX,.of_eq (A.cuts_pull h)⟩

lemma unforkMatch (h : b.Change c r) :
    (X.hop h).Matches [] [] (A.unfork b) (A.unfork c) :=
  .of_works (A.unforkWorks b) (A.unforkWorks c) (fun _ => rfl) (fun _ _ _ _ => HEq.rfl)

abbrev forkLit (p : Spend b) :=
  (p.rail.paint X.zone).push (A.fuse b (A.cuts b))

abbrev forkDark (p : Spend b) :=
  (p.rail.paint X.zone).push (A.unfuse b (A.cuts b))

lemma light_dark (p : Spend b) : (A.forkLit p).InvertedBy (A.forkDark p) :=
  Dab.sat_inverted _ _ (A.fuse_inverted ..)

abbrev spine (h : p.Change q r) :=
  (A.splitBinding h.budget).txn (h.pass.along X.zone)

lemma darkRel (h : p.Change q r) :
    (A.spine h).Rel ((A.atTag false).softTxn h) (A.forkDark p) (A.forkDark q) := by
  rw [forkDark,forkDark,unfuse,unfuse,WX.Paint.push_descend,WX.Paint.push_descend]
  refine WX.Step.Binds.descend (w := (A.splitBinding h.budget).nilPair)
    (v := (A.binding h.budget false).nilPair) (a := h.pass.along X.zone) ?_
    (A.splitBinding h.budget) (A.binding h.budget false) ..
  exact (h.pass.along X.zone).rel ((A.unforkMatch h.budget).rel
    (A.unforkWorks b).has (A.unforkWorks c).has _ _ (map_zero _).ge)

lemma coast_press (b : Bgt I) : Press (A.coast b).rim (A.cuts b) := by
  rw [cuts_eq]
  exact .head

/-- A price and a transfer, via the beacon prescription. -/
structure Tune (A : Spot X) (p : Spend b) where
  tariff : Tariff
  ferry : (A.coast b).Ferry p.rail (A.price tariff p)

namespace Tune

variable {A} (t : A.Tune p)

abbrev fee := A.fee t.tariff p

lemma pureFee : t.fee ∈ (X.W b).punct := A.fee_punct ..

abbrev arrive : Sat
    ((p.rail.paint X.zone).slot (A.split b) (A.cuts b))
    ((A.atTag true).pm p) t.fee.val :=
  t.ferry.there.descend ((A.coast_press b).restrict _) ((A.coast_press b).restrict _)

abbrev leave : Sat ((A.atTag true).pm p)
    ((p.rail.paint X.zone).slot (A.split b) (A.cuts b)) 0 :=
  t.ferry.back.descend ((A.coast_press b).restrict _) ((A.coast_press b).restrict _)

abbrev up : (A.atTag false).Op (A.atTag true) p t.fee.val :=
  ((A.forkLit p).comp t.arrive).relax (zero_add _).le

abbrev down : (A.atTag true).Op (A.atTag false) p 0 :=
  (t.leave.comp (A.forkDark p)).relax (add_zero _).le

lemma both : t.up.InvertedBy t.down :=
  ((A.light_dark p).comp (t.ferry.inverted.descend ((A.coast_press b).restrict _)
    ((A.coast_press b).restrict _))).relax ..

variable (h : p.Change q r) (g : A.Tune q)

lemma leaveRel :
    ((A.atTag true).softTxn h).Rel (A.spine h) t.leave g.leave :=
  WX.Step.Binds.descend
    ((A.coast_meets h.budget).back_ferry h.pass t.ferry g.ferry)
    (A.binding h.budget true) (A.splitBinding h.budget)
    ((A.coast_press b).restrict _) ((A.coast_press b).restrict _)
    ((A.coast_press c).restrict _) ((A.coast_press c).restrict _)

lemma downRel :
    ((A.atTag true).softTxn h).Rel ((A.atTag false).softTxn h) t.down g.down :=
  ((t.leaveRel h g).comp (A.darkRel h)).relax _ _ (Txn.fee_iff.mpr (map_zero _).ge)

abbrev liftUp : (A.atTag false).Plan (A.atTag true) p := .ofSat _ t.up
abbrev liftDown : (A.atTag true).Plan (A.atTag false) p := .ofSat _ t.down

lemma bound : Mer.Fee (X.W b).punct t.fee.val := .of_mem t.pureFee

lemma l : t.liftUp.comp t.liftDown = .id _ _ := t.both.mer t.bound .zero
lemma r' : t.liftDown.comp t.liftUp = .id _ _ := t.both.symm.mer .zero t.bound

lemma liftUp_eq :
    t.liftUp = (Mer.ofSat _ (A.forkLit p)).comp
      ((Mer.ofSat _ t.ferry.there).descend
        ((A.coast_press b).restrict _) ((A.coast_press b).restrict _)) := by
  rw [Mer.descend_ofSat,← Mer.ofSat_comp]
  exact Mer.ofSat_congr _ (zero_add _)

end Tune

/-! ## Reconstruction -/

structure Program (A : Spot X) where
  t : Tariff
  bid : Bid A t
  offers : Offers X.C t

namespace Program

variable {A} (k : Program A)

def tune (p : Spend b) : A.Tune p where
  tariff := k.t
  ferry := Coast.Gauge.ferry p.rail (A.obtainGauge k.t p k.offers).some

def blueprint : Blueprint (A.atTag true) (A.atTag false) where
  L := k.bid.L
  one_le := k.bid.one_le
  exactOp p := (k.tune p).down
  changes h := (k.tune _).downRel h (k.tune _)
  free S := fun H => k.bid.free S H
  reverse p := (k.tune p).liftUp
  both p := ⟨(k.tune p).r', (k.tune p).l⟩
  returns S := fun H => (k.bid.afford S H).cast (k.tune _).up

end Program

lemma hasTune {t : Tariff} (o : Offers X.C t) :
    ∃ x : A.Tune Trial.p, Opens x.liftUp :=
  let ⟨b⟩ := A.bid t
  let k : Program A := ⟨_,b,o⟩
  ⟨k.tune _,k.blueprint.isomorphism⟩

end Spot
end P6.Translate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
