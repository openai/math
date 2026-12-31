module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Stitch

/-!
# Audition over year angles

This is the high-level test for an arc on **either** end independently.
One end, one cap and each old year at a time. No mention of internal
timing. It survives any added frame (Era Act, then Lens) by pullback.

A `Trial` says stock cuts lift by `ink`. At each allowed reading,
they wash as follows.

* The legacy stock, seen e.g. through an old junction at months,
  is represented faithfully by `scan`.
* The stock is read on fixed cuts by first quoting to the legacy one.
* At an end test the old cuts are also realized by the actual reply on
  legacy cuts and ordinary constant-specialization across that cabin
  (`steam`).

Import `OAI.NumberTheory.Langlands.ArithmeticShtukas.Reception` too for the `rxValid`/`hatch`
syntax.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open LatticeModifications Filter Display WireSys Diagonal
variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
variable {d : Place.Actual B p} {t : Timbral d}
variable {S : Store.{0}} {J : ChartBook S} {M : PackOn J B.N}
variable {G : WireSys B.N} {A : Stock B.N.op S}
variable (r : Receiver t M) (g : Console M.op G.op A)
variable {I Θ : Type} (U : UFrame I)
variable (n : I → Mark p) (f : ∀ i, Hatch t G (n i).a)
variable (age : I → Θ)
variable {L : WireSys B.N.op} (inc : L.Emb A.sys) (res : A.sys.Spec L)

abbrev Reply (d : Place.Actual B p) (L : WireSys B.N.op) (m : Mark p) :=
  ∀ {X}, L.pred X → (shields d.toPodium m.w).pred X

def Trial (ans : ∀ i, Reply d L (n i)) : Prop :=
  ∃ s : ∀ i, Response d A.sys (n i),
    Audit r g U n f age inc (inc.spec.comp res) s ∧
    ∀ i {X} (x : L.pred X), (s i).say (inc x) = ans i x

namespace Trial
variable {r g U n f age inc res} {ans : ∀ i, Reply d L (n i)}
variable (h : Trial r g U n f age inc res ans)
include h

theorem pull {I' : Type} {V : UFrame I'} {e : I' → I} (he : Tendsto e V.f U.f) :
    Trial r g V (n ∘ e) (fun i => f (e i)) (age ∘ e) inc res (fun i => ans (e i)) := by
  obtain ⟨s,hs,ha⟩ := h
  exact ⟨fun i => s (e i), hs.pull he, fun i {_} x => ha (e i) x⟩

variable (c : I → Cabin) (b : ∀ i, Arm t.slots (n i).a (c i).V)
variable (hb : ∀ᶠ i in U.f, (n i).Allows (b i))
variable {O : WireSys B.N.op} {pick : O.Junction (fun _ : Θ => L)}
include hb

theorem scan_valid [RankQuotients.{0}]
    {T : UFrame Θ} (hpick : pick.Valid T) (he : Tendsto age U.f T.f) :
    (r.scan g U n f age inc c b pick).Valid U :=
  h.choose_spec.1.scan_valid c b hb hpick he

theorem quote {X} {x : O.pred X} {z : A.sys.pred X}
    (hz : pick.rel x (fun _ => res.sp z)) :
    (r.scan g U n f age inc c b pick).rel x
      (fun i => (wash r.valid _ _ (b i)).sp ((r.ink g _ (f i) (c i)).sp z)) := by
  simp only [wash_ink]
  exact h.choose_spec.1.quote_rel c b hb hz z rfl

theorem ep (ep : ∀ i, Endpoint (b i)) {X} {x : O.pred X} {z} (hz : pick.rel x z) :
    (r.scan g U n f age inc c b pick).rel x
      (fun i => steam r.valid _ _ (b i) (ans i (z (age i)))) := by
  obtain ⟨s,hs,ha⟩ := h
  simp only [← ha, steam_say]
  exact hs.ep_rel c b hb ep hz

end Trial

variable (c : I → Cabin) (b : ∀ i, Arm t.slots (n i).a (c i).V)

theorem Receiver.scan_ink
    {O : WireSys B.N.op} {pick : O.Junction (fun _ : Θ => L)}
    {X} {x : O.pred X} {z} (hz : pick.rel x z) :
    (r.scan g U n f age inc c b pick).rel x
      (fun i => (wash r.valid _ _ (b i)).sp
        ((r.ink g _ (f i) (c i)).sp (inc (z (age i))))) := by
  simp only [wash_ink]
  exact Receiver.scan_rel c b hz

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
