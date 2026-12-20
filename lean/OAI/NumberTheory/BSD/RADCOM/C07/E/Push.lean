module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Ready
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Rotation
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Ops

/-!
# Profile kernel calculus along strong maps and tensoring (signature)

Kernel identification on generic slots and tapes. Invariance of charges
and heights (even infinite) implies invariance of tests; thus the
separation hypothesis is preserved.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} [EvalTheory]
  (F : PhaseRF W S G)

structure PushLaw {V : Coh} [V.Here] (f : W.Strong V) [f.Here] : Prop where
  slotKer (B w P) :
    (F.push f).slotKer B w P = f.g.cut (F.slotKer B w P)
  ker (w P) :
    (F.push f).ker w P = f.g.cut (F.ker w P)
  charge (B w P) : (F.push f).charge B w P = F.charge B w P
  h (w P) : (F.push f).h w P = F.h w P
  regular (P) : (F.push f).Regular P ↔ F.Regular P
  test (P) : (F.push f).Test P ↔ F.Test P
  separates : (F.push f).Separates ↔ F.Separates
  seeded {R} : F.Seeded R → (F.push f).Seeded (R.push f)
  prefull {R} : F.Prefull R → (F.push f).Prefull (R.push f)
  ready {R} : F.Ready R → (F.push f).Ready (R.push f)

structure RightLaw (A : W.C.Ob) : Prop where
  slotKer (B w P) :
    (F.right A).slotKer B w P = F.slotKer B w P * (W.η.ob A).full
  ker (w P) :
    (F.right A).ker w P = F.ker w P * (W.η.ob A).full
  charge (B w P) : (F.right A).charge B w P = F.charge B w P
  h (w P) : (F.right A).h w P = F.h w P
  regular (P) : (F.right A).Regular P ↔ F.Regular P
  test (P) : (F.right A).Test P ↔ F.Test P
  separates : (F.right A).Separates ↔ F.Separates
  seeded {R} : F.Seeded R → (F.right A).Seeded R
  prefull {R} : F.Prefull R → (F.right A).Prefull R
  ready {R} : F.Ready R → (F.right A).Ready R

class PushThm : Prop where
  push {W V : Coh} [W.Here] [V.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
    (h : F.Valid) (f : W.Strong V) [f.Here] : F.PushLaw f
  right {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
    (h : F.Valid) {A} (ha : W.Neutral A) (hp : 0 < W.r A) : F.RightLaw A

variable [PushThm] {F} {R : Rotation (W.evalBase S) G} {V : Coh} [V.Here]

theorem Valid.pushLaw (h : F.Valid) (f : W.Strong V) [f.Here] : F.PushLaw f :=
  PushThm.push h f

theorem Valid.rightLaw (h : F.Valid) {A} (ha : W.Neutral A) (hp : 0 < W.r A) :
    F.RightLaw A :=
  PushThm.right h ha hp

theorem Seeded.push (h : F.Seeded R) (f : W.Strong V) [f.Here] :
    (F.push f).Seeded (R.push f) :=
  (h.pushLaw f).seeded h

theorem Seeded.right (h : F.Seeded R) {A} (ha : W.Neutral A) (hp : 0 < W.r A) :
    (F.right A).Seeded R :=
  (h.rightLaw ha hp).seeded h

theorem Prefull.push (h : F.Prefull R) (f : W.Strong V) [f.Here] :
    (F.push f).Prefull (R.push f) :=
  (h.pushLaw f).prefull h

theorem Prefull.right (h : F.Prefull R) {A} (ha : W.Neutral A) (hp : 0 < W.r A) :
    (F.right A).Prefull R :=
  (h.rightLaw ha hp).prefull h

theorem Ready.push (h : F.Ready R) (f : W.Strong V) [f.Here] :
    (F.push f).Ready (R.push f) :=
  (h.pushLaw f).ready h

theorem Ready.right (h : F.Ready R) {A} (ha : W.Neutral A) (hp : 0 < W.r A) :
    (F.right A).Ready R :=
  (h.rightLaw ha hp).ready h

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
