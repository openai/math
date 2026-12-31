module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film.Spectator.Spectacle
public import OAI.NumberTheory.Langlands.Cloud.Standing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Stream
public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.SocketPower

/-!
# Standing spectators for probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {t : Timbral m} {v : t.Valid} {a : Band (chart p)} {c : Cabin}
variable {L : Lens} (s : t.Probe v a c L)

namespace Probe

open CategoryTheory.Langlands

def Spectates (Z : (t.root a c).armor.B.N) : Prop :=
  Nonempty (s.readout.Standing Z)

variable {s} {Z : (t.root a c).armor.B.N} (b : s.readout.Standing Z)
variable {w : Height}

abbrev cross (w : Height) (X : (t.root a c).armor.B.N) :
    IsoA ((L.A.W.aperture w) (s.F X ⊗ₒ b.T)) ((s.film w).v (X ⊗ₒ Z)) :=
  (L.A.W.aperture w).iso (b.e.app X)

variable {X Y : (t.root a c).armor.B.N} {f : (t.root a c).armor.B.Arr X Y}

lemma sp_wr (hf : (t.medium v a c w).ok f) :
    (L.A.armor.eye w).active.wr ((s.film w).sp f) b.T ≫ₐ (cross b w Y).hom =
      (cross b w X).hom ≫ₐ (s.film w).sp ((t.root a c).armor.B.A.wr f Z) := by
  apply (cross b w X).inv_epic.cancel.mp
  rw [← Mor.seq_assoc _ (cross b w X).hom, IsoA.inv_hom, Mor.aid_seq]
  symm
  apply spot_eq
  erw [(t.actor a c).op.R.coeff_wr]
  exact (s.rel hf).wr (e := b.e) b.whisk

lemma wash_rcyl (w : Height) (q : Sb (((t.root a c).armor.eye w).eval X)) :
    (s.film w).wash _ (((t.root a c).armor.socket w).rcyl Z q) =
      (cross b w X).hom.push ((L.A.armorSocket w).rcyl b.T ((s.film w).wash X q)) :=
  letI := (t.root a c).minusQ
  b.tintWash_rcyl q

theorem Spectates.spectator [ActionRealization.{0}] (h : s.Spectates Z) (w : Height) :
    Nonempty ((s.film w).Spectator Z) := by
  obtain ⟨u,-,hu⟩ := (L.A.armorSocket w).exists_power (L.A.armorBacklit w)
  obtain ⟨b⟩ := h
  exact ⟨{
    F := u.T.right b.T
    scales := (congrArg (u.T.right b.T).Scales b.rank).mp (u.scales b.T)
    iso X := (u.move (s.F X) b.T).trans (cross b w X)
    natural hf := by
      erw [IsoA.trans_hom, IsoA.trans_hom, ← Mor.seq_assoc, u.wr_eq,
        Mor.seq_assoc, Mor.seq_assoc, sp_wr b hf]
      rfl
    wash {X} q := by
      erw [wash_rcyl b, IsoA.trans_hom, Mor.seq_push]
      exact congrArg _ (hu b.T (X := s.F X) ((s.film w).wash X q)).symm
  }⟩

end Probe

variable (t v a c)

@[instance_reducible]
def epStanding (z : a.Ends c.J) (Z : (t.actor a c).op.N) :
    (t.epProbe v a c z).readout.Standing Z :=
  ⟨Z, AI.refl (tRight Z), (((v.valid a).holds c.V).ep_whisk z (Ac.Obj.unop Z)).op
    (((v.valid a).holds c.V).ep_scalar z)⟩

@[instance_reducible]
def nativeStanding {K : t.Pad c} (x : t.Exposure a c K) (Z : (t.actor a c).op.N) :
    (t.nativeProbe v a c x).readout.Standing Z :=
  ⟨_, (x.comparison (Ac.Obj.unop Z)).symm.op,
    (((v.valid a).holds c.V).slot_whisk x (Ac.Obj.unop Z)).op
      (((v.valid a).holds c.V).slot_scalar x)⟩

variable (k : Cabin) (r : k.Reindex c)

@[instance_reducible]
def slotStanding {K : t.Pad k} (x : t.Exposure a k K) (Z : (t.actor a c).op.N) :
    (t.slotProbe v a c k r x).readout.Standing Z :=
  ((t.recoreEmb a c k r).standing Z).seq (t.nativeStanding v a k x _)

lemma epSpectates (z : a.Ends c.J) (Z) : (t.epProbe v a c z).Spectates Z :=
  ⟨t.epStanding v a c z Z⟩

lemma slotSpectates {K : t.Pad k} (x : t.Exposure a k K) (Z) :
    (t.slotProbe v a c k r x).Spectates Z :=
  ⟨t.slotStanding v a c k r x Z⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
