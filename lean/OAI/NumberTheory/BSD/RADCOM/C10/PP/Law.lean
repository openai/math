module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Term

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (s : Kit)

namespace PP

structure Laws (I : Type) [Fintype I] : Prop where
  represented {P : Pins I} {Y} (U : Term s P Y) : Represented s Y U.eval
  atom {P : Pins I} {c : Ctx P} {B : Atom I} (clean : B.Clean)
    {A} (j : c.toDesk.Joint c.incl.anc B A) :
    (Term.atom s P B).eval c = s.atom c.shade A
  demote {P R Q : Pins I} {t : PinSplit P R Q} {α c d} (j : t.Pair α c d)
    {Y} (U : Term s Q Y) :
    (U.demote t α).eval c = U.eval d
  promote {P R Q : Pins I} {t : PinSplit P R Q} {α c d} (j : t.Pair α c d)
    {Y} (U : Term s P (s.plate R (pinTint α) * Y)) :
    (t.promote α U).eval d = U.eval c ⊓ (d.core s * Y.full)
  install {P R Q : Pins I} {t : PinSplit P R Q} {α c d} (j : t.Pair α c d)
    {Y} (U : Term s P Y) :
    (U.lift t.left).eval d ≤ (s.plate R (pinTint α)).full * U.eval c
  product {P : Pins I} {a : Desk} {c d : Ctx P} (j : Desk.Sum a c.toDesk d.toDesk)
    (h : c.incl.trans j.right.toPinEmb = d.incl) {Y} (U : Term s P Y) :
    U.eval d = a.core s * U.eval c

structure RankLaws (I : Type) [Fintype I] : Prop where
  /-- Realization exists; not specific to this kit. -/
  exists_ctx {P : Pins I} {X} (h : P.Legal X) : ∃ c : Ctx P, c.Weighs X
  core_pos {P : Pins I} {c : Ctx P} {X} (w : c.Weighs X) : 0 < len (c.core s)
  rank {P : Pins I} {Y} (U : Term s P Y) {c : Ctx P} {X}
    (w : c.Weighs X) (h : P.Legal X) :
    len (U.eval c) = len (c.core s) * U.rk X
  anti {P : Pins I} {Y} (U : Term s P Y) :
    AntitoneOn U.rk {X | P.Legal X}

end PP

class Kit.PPLaw : Prop where
  laws (I : Type) [Fintype I] : PP.Laws s I

class Kit.PPRank : Prop where
  laws (I : Type) [Fintype I] : PP.RankLaws s I

variable {I : Type} [Fintype I] {P R Q : Pins I}
variable {s} {Y : s.N.Ob}

section

variable [s.PPLaw]

theorem Term.represented (U : Term s P Y) : PP.Represented s Y U.eval :=
  (Kit.PPLaw.laws I).represented U

theorem Term.equivariant (U : Term s P Y) {c c' : Ctx P} (e : c.Iso c') :
    U.eval c' = (e.retag s * Y.id).map (U.eval c) :=
  U.represented.equivariant e

variable (s) in
theorem Term.eval_atom {c : Ctx P} {B : Atom I} (clean : B.Clean)
    {A} (j : c.toDesk.Joint c.incl.anc B A) :
    (Term.atom s P B).eval c = s.atom c.shade A :=
  (Kit.PPLaw.laws I).atom clean j

namespace PinSplit.Pair

variable {t : PinSplit P R Q} {α : R.J ↪ ℕ} {c : Ctx P} {d : Ctx Q}

theorem eval_demote (j : t.Pair α c d) (U : Term s Q Y) :
    (U.demote t α).eval c = U.eval d :=
  (Kit.PPLaw.laws I).demote j U

theorem eval_promote (j : t.Pair α c d) (U : Term s P (s.plate R (pinTint α) * Y)) :
    (t.promote α U).eval d = U.eval c ⊓ (d.core s * Y.full) :=
  (Kit.PPLaw.laws I).promote j U

theorem eval_lift_le (j : t.Pair α c d) (U : Term s P Y) :
    (U.lift t.left).eval d ≤ (s.plate R (pinTint α)).full * U.eval c :=
  (Kit.PPLaw.laws I).install j U

end PinSplit.Pair

/-- For a context placed in the right summand: evaluation tensors by the left core. -/
theorem Desk.Sum.eval_right {a : Desk} {c d : Ctx P} (j : Desk.Sum a c.toDesk d.toDesk)
    (h : c.incl.trans j.right.toPinEmb = d.incl) (U : Term s P Y) :
    U.eval d = a.core s * U.eval c :=
  (Kit.PPLaw.laws I).product j h U

end

variable [s.PPRank] {c : Ctx P} {X : HMat I}

variable (s) in
include s in
theorem Pins.Legal.exists_ctx (h : P.Legal X) : ∃ c : Ctx P, c.Weighs X :=
  (Kit.PPRank.laws (s := s) I).exists_ctx h

variable (s) in
theorem Ctx.Weighs.pos_core (w : c.Weighs X) : 0 < len (c.core s) :=
  (Kit.PPRank.laws I).core_pos w

theorem Ctx.Weighs.len_eval (w : c.Weighs X) (h : P.Legal X) (U : Term s P Y) :
    len (U.eval c) = len (c.core s) * U.rk X :=
  (Kit.PPRank.laws I).rank U w h

theorem Term.antitoneOn_rk (U : Term s P Y) : AntitoneOn U.rk {X | P.Legal X} :=
  (Kit.PPRank.laws I).anti U

end OAI.NumberTheory.BSD.RADCOM.C10
