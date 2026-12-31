module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Playback
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Stringer.StringStudio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chit
import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws

/-! Activation: supply a BP Hailer at an addressed leaf -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}

open Gauss _root_.Filter

namespace Vesper
variable (v : Vesper l y)

def strike (i : Sigil) (s : (needle i).Leaf) :=
  ((needle i).peak^2 + v.price i s)/(needle i).peak

lemma strike_chance (i : Sigil) (s : (needle i).Leaf) :
    chance (v.strike i s) = v.target i s := by
  rw [chance_tail,target,Micro.leafTail_eq_normal]
  rfl

abbrev screen (a : Band (chart p)) := Cyc.roots (fun z : a.End => z.val.val)

end Vesper

lemma Gauss.Session.pull {ι Z Z' : Type} [Fintype ι] [DecidableEq ι]
    {bits : ℕ → Z → AinfC p} {T : Z → Traj p ι} (h : Session bits T) (q : Z' → Z) :
    Session (fun n => bits n ∘ q) (T ∘ q) :=
  ⟨h.root.pull _,fun _ _ => h.period ..,h.studio.pull _⟩

namespace Timbral
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} (t : Timbral d)
open EN Compression
variable [ShellAPI] [PlayedAPI] [SpliceAPI] [FiniteAPI] [ThermalNaturalAPI]
variable [ActAPI] [Digit.ShellAPI] [Fr.API p] [BT.AptAPI.{0}] [HaveTrajectory]

omit [Serre.Available] [Brew] [Blend] in
lemma chirp (good : d.vocal.Good) (hq : d.choir.Valid) (sw : SwapBound d.geo)
    (x : Host l y) (c : x.1.Deck) (i : Sigil) (b : x.Cell i) (s : (needle i).Leaf)
    (air : d.outpost.vox.OnAir S.chassis i.1.chip (needle i))
    (ok : x.1.Singing i.1.col) {j : x.2.J}
    (cl : ∀ z, (x.sound i b s j z).Clear) :
    Hailer d.vocal d.choir.model (Vesper.screen c.band)
      (debris (needle i)) (x.1.strike i s) _ (clip d x c i b s j) ∧
    ∀ z, rk (clip d x c i b s j z) = x.1.target i s := by
  have : Nonempty c.band.End := ⟨_, c.band.ae.exists.choose_spec⟩
  refine ⟨playback good air hq sw (fun z => cl (c.out z)) ?_ _, fun z =>
    (good.rankLaw ..).rk_leaf _ _ _ (air.taut (cl (c.out z)))⟩
  intro r
  have ord := l.kinematics.sorted (subset_closure ok.2) (S.chassis.variant _ s r)
  obtain ⟨T,hT,h⟩ := ((b j).path ⟨i.1.slot,by simp⟩).session _ ((b j).offset i.1) ord
    (S.chassis.summand _ s r) (S.chassis.shift _ s r)
  exact ⟨_,hT.pull c.out,fun z => h (c.out z)⟩

end Timbral
end OAI.NumberTheory.Langlands.ArithmeticShtukas
