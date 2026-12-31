module

public import OAI.NumberTheory.Langlands.Cloud.Flares
public import OAI.NumberTheory.Langlands.EmberPull
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Stream

/-!
Project the incidence and cylinder operations along
D-to-EP specialization. All carriers an aperture uses are over
the EP loft. They need not be costumer wires.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flares
noncomputable section
open scoped Ac
open LatticeModifications Place Display Yard Cloud Dust

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes}

variable (m : Actual B p) (c : Cabin) (w : Height)

abbrev loft := (epLens m c).A

abbrev static := (loft m c).N

/-- Lens armor. -/
abbrev loftArmor :=
  letI := (epLens m c).qLinear
  (loft m c).armor

abbrev loftStation :=
  letI := (epLens m c).qLinear
  (loft m c).armorPullback w

variable {m} (t : Timbral m) (v : t.Valid) (a : Band (chart p))

abbrev pitStation :=
  letI := (t.root a c).minusQ
  (t.actor a c).op.armorPullback w

variable (z : a.Ends c.J)

def washRaw : (t.actor a c).op.Spree (loft m c) (AF.id _) :=
  (t.epProbe v a c z).readout

lemma whisk (Y : static m c) :
    (washRaw c t v a z).Whisk Y Y (fun _ => .refl _) :=
  (((v.valid a).holds c.V).ep_whisk z (Ac.Obj.unop Y)).op
    (((v.valid a).holds c.V).ep_scalar z)

abbrev wash (X : static m c) := (washRaw c t v a z).tintWash w X

def project : Pack Unit (pitStation c w t a) (loftStation m c w) where
  sp {X} s := wash c w t v a z X (s ())
  sends f _ _ h := (washRaw c t v a z).tint_inc f (h ())
  cyl {X} Y s := by
    let := (t.root a c).minusQ
    let := (epLens m c).qLinear
    refine Eq.trans ?_ (Spree.tint_cyl (F := TFun.id (static m c))
      (A := (t.actor a c).op) (B := loft m c) (s := washRaw c t v a z)
      (whisk c t v a z Y) (s ())).symm
    have eq {K C : Ac.{0}} [Tensor K] [Abel C] [Measured C] {F : AF K C}
        (p : Porthole F) {X} (Y) (u : Sb (F X)) :
        p.cyl Y u = (p.pull (TFun.id K)).cyl Y u := by
      change _ = (F.map (aid _)).push (p.cyl Y u)
      rw [F.map_aid, Mor.aid_push]
    exact eq (loftStation m c w) Y _

/-- The costumer spool is common to D and EP. -/
abbrev spool (m : Actual B p) (c : Cabin) : TFun B.N.op (static m c) :=
  (m.emb.seq (c.V.bconst m.A)).op

abbrev loftWire (m : Actual B p) (c : Cabin) : TFun B.N.op (loftArmor m c).B.N :=
  letI := (epLens m c).qLinear
  (spool m c).seq (loft m c).armorInner.incl

abbrev loftPort (m : Actual B p) (c : Cabin) (w : Height) :=
  ((loftArmor m c).port w).pull (loftWire m c)

abbrev pitPort :=
  ((t.root a c).armor.port w).pull (t.root a c).wire

def wirePack : Pack Unit (pitPort c w t a) (loftPort m c w) :=
  (project c w t v a z).below (spool m c)

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flares
