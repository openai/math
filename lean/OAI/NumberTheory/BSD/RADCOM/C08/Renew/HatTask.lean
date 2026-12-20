module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Input
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.GammaDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Event
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.InduceDefs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.CapDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Renew

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} [EvalTheory]

namespace PhaseRF
variable (F : PhaseRF W S G) (R : Rotation (W.evalBase S) G)

/-- Sections on tape of width `w`. -/
abbrev Γ (w : ℝ) (A X) := (F.kernel w).Γ R.rotor A X

/-- The image on this slot, by evaluation from sections. -/
def evaluated (B : Box) (P : Profile G) (w : ℝ) : Hat W :=
  fun A X => (W.η.arr (F.prEval B P w * A.id)).map (F.Γ R w A X)

/-- Pull the evaluated cut at width `v` back by radix. -/
def approximant (B : Box) (P : Profile G) (w : ℝ) (A : W.C.Ob) (X : W.G.Cut) (v : ℝ) :=
  (W.η.arr ((F.prSlot B P).rad S.exists_mem.choose w v * A.id)).comap
    (F.evaluated R B P v A X)

/-- Generic limit of the evaluations on the slot. -/
def hat (B : Box) (P : Profile G) (w : ℝ) : Hat W :=
  fun A X =>
    have : Nonempty W.G.Cut := ⟨⊥⟩
    limUnder atTop (F.approximant R B P w A X)

abbrev boxHat (B : Box) : ℝ → Hat W := F.hat R B B.profile

/-- A test profile in a box. -/
structure Mark (B : Box) (P : Profile G) : Prop extends F.Test P where
  le : P ≤ B.profile

structure HatLaw : Prop where
  indu {B P} : F.Mark B P → ∀ w,
    Induces R.rotor.action (F.PS B P w) F.fam.ρ P (F.hat R B P w)
  eval {B P} (h : F.Mark B P) (w) {C X} (hc : R.rotor.action.Code C X) :
    F.evaluated R B P w C X ≤ F.hat R B P w C X
  len_evaluated {B P} (h : F.Mark B P) (w) {C X} (hc : R.rotor.action.Code C X) :
    len (F.evaluated R B P w C X) =
      F.fam.ρ * (W.cap C X (max w 0) - W.cap C X (max w 0 - P.mass))
  stable {B P} (h : F.Mark B P) {C X} (hc : R.rotor.action.Code C X) :
    ((F.prSlot B P).right C).Stable S (fun w => F.hat R B P w C X)
  exit {B P} (h : F.Mark B P) (w) {C X} (hc : R.rotor.action.Code C X) :
    (F.prExit B P w * C.id).map (W.sat (F.fam.S B w * C) (F.boxHat R B w C X)) =
      W.sat (F.PS B P w * C) (F.hat R B P w C X)
  res {B A : Box} (h : A ≤ B) (w) {C X} (hc : R.rotor.action.Code C X) :
    (W.η.arr (F.fam.res B A w * C.id)).map (F.boxHat R B w C X) = F.boxHat R A w C X
  cross {p : Nat.Primes} (hp : p ∈ S) {d : ℝ} (hd : 0 ≤ d)
    {B A : Box} (ha : Box.Cross p d B A) (w) {C X} (hc : R.rotor.action.Code C X) :
    ((F.fam.right C).cross p d B A w).map
      ((W.place p).spec d (F.fam.S B w * C) (F.boxHat R B w C X)) =
      (W.place p).spec d (F.fam.S A w * C) (F.boxHat R A w C X)
  hom {F' : PhaseRF W S G} (hr' : F'.Ready R) {f} (hf : F.IsHom F' f)
    (B : Box) (w) {C X} (hc : R.rotor.action.Code C X) :
    (W.η.arr (f (.slot B w) * C.id)).map (F.boxHat R B w C X) ≤ F'.boxHat R B w C X
  tight {B x} (h : F.Stable B x) (w) {C X} (hc : R.rotor.action.Code C X) :
    W.deg (F.fam.S B w * C) (x w * (W.η.ob C).full ⊓ F.boxHat R B w C X) =
      len X * W.deg (F.fam.S B w) (x w) + W.deg C X * (F.fam.slot B).rate x

end PhaseRF

namespace Renew

class HatTheory : Prop where
  law [EvalTheory] {W : Coh} [W.Here] [W.Scaled] [W.TorComplete]
    {S : GoodSet} {G : QGroup} {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G} :
    F.Ready R → F.HatLaw R

end Renew

theorem PhaseRF.Ready.hats [HatTheory] [W.Scaled] [W.TorComplete]
    {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
    (h : F.Ready R) : F.HatLaw R :=
  HatTheory.law h

end OAI.NumberTheory.BSD.RADCOM
