module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Adds
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomLaw
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Functor

/-!
# Joint identities of cuts

By atom law and tensor bookkeeping.

* `Desk.Joint.same`: joint cut well-defined; in particular can reduce
  to canonical joints (`Desk.Joint.canonical`).
* `Desk.Adds.core_eq`: after installation, core = joint with installed
  pins.
* `Desk.Adds.atom_withPins`: test atoms after installation read as
  atoms with more pins.
* Pair specializations.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

theorem Desk.core_eq (d : Desk) (s : Kit) [s.AtomLaw] :
    d.core s = s.atom d.shade d.atom :=
  inf_eq_left.mpr (s.atom_le ..)

private theorem same_aux (s : Kit) [s.AtomLaw] {I J : Type} [Fintype I] [Fintype J]
    {A : Atom I} {B : Atom J} {f : I ↪ J} {e : AtomEmb f A B} {t : I ↪ ℕ} {t' : J ↪ ℕ}
    (hc : ∀ i, t' (f i) = t i) (hf : Function.Surjective f) (he : e.Full) (hp : e.Preserving) :
    s.atom t' B = s.atom t A := by
  have hm : s.boardMap t t' e = (s.board t A).id := by
    change s.boardRetag t (f.trans t') A (e.spr.trans B.tint) (e.ind.trans B.ink) = _
    rw [show f.trans t' = t from Function.Embedding.ext hc,
      show e.spr.trans B.tint = A.tint from Function.Embedding.ext hp.tint,
      show e.ind.trans B.ink = A.ink from Function.Embedding.ext hp.ink, s.boardRetag_self]
  rw [s.atom_iso t t' hf he, hm, Ob.map_id, inf_eq_left.mpr (s.atom_le t A)]

namespace Desk

variable (s : Kit) [s.AtomLaw] {I : Type} {d : Desk}

variable [Finite I] {f : I ↪ d.I}

namespace Joint

variable {B : Atom I} {A A' : Atom d.I} (j : d.Joint f B A)
include j

theorem same (j' : d.Joint f B A') :
    s.atom d.shade A = s.atom d.shade A' :=
  same_aux s (fun _ => rfl) Function.surjective_id (j'.full_iso j) (j'.preserving_iso j)

theorem canonical :
    s.atom d.shade A = s.atom d.shade (d.combine f B) :=
  j.same s (d.joint _ _ j.sep)

end Joint

namespace Adds

variable {R : Pins I} {α : R.J ↪ ℕ} {d' : Desk} (k : d.Adds d' f R α)
include k

theorem core_eq_joint {A} (j : d.Joint f (R.atom (pinTint α)) A) :
    d'.core s = s.atom d.shade A := by
  rw [d'.core_eq]
  exact same_aux s k.shade_eq k.anc_surj (k.full_jointIso j) (k.preserving_jointIso j)

theorem core_eq :
    d'.core s = s.atom d.shade (d.combine f (R.atom (pinTint α))) :=
  k.core_eq_joint s k.joint

variable {B : Atom I} {g : I ↪ d'.I}

theorem atom_withPins_joint (hg : f.trans k.anc = g) {A A'}
    (j' : d'.Joint g B A') (j : d.Joint f (B.withPins R (pinTint α)) A) :
    s.atom d'.shade A' = s.atom d.shade A :=
  same_aux s k.shade_eq k.anc_surj
    (k.full_jointIsoWith j' hg j) (k.preserving_jointIsoWith j' hg j)

theorem atom_withPins (hg : f.trans k.anc = g) (hs : Sep (pinTint d'.paint) B.tint) :
    s.atom d'.shade (d'.combine g B) =
      s.atom d.shade (d.combine f (B.withPins R (pinTint α))) :=
  k.atom_withPins_joint s hg (d'.joint _ _ hs) (d.joint _ _ (k.sep_withPins hs))

end Adds
end Desk

namespace PinSplit.Pair

variable (s : Kit) [s.AtomLaw] {I : Type} [Finite I] {P R Q : Pins I}
    {t : PinSplit P R Q} {α : R.J ↪ ℕ} {c : Ctx P} {d : Ctx Q} (k : t.Pair α c d)
include k

theorem core_eq :
    d.core s = s.atom c.shade (c.combine c.incl.anc (R.atom (pinTint α))) :=
  k.adds.core_eq s

theorem atom_withPins {B : Atom I} (hs : Sep (pinTint d.paint) B.tint) :
    s.atom d.shade (d.combine d.incl.anc B) =
      s.atom c.shade (c.combine c.incl.anc (B.withPins R (pinTint α))) :=
  k.adds.atom_withPins s k.incl_anc hs

end PinSplit.Pair
end OAI.NumberTheory.BSD.RADCOM.C10
