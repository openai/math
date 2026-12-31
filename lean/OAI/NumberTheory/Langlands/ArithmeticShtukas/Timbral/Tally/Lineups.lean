module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally.Guarantee
public import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Wins

/-! Three sets of bids, D, raw EP, and guest EP. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally

open CategoryTheory.Langlands

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} {t : Timbral d}
open Filter _root_.Topology
open scoped Ac
open Capsule
open Ordinary

variable (a : t.Tally l y)

abbrev lineup (m : Cabin) : Set (a.Purse m) := a.entry m '' {b | a.Takes m b}

abbrev raw (z : a.Raw) : Set a.Note := (fun p => a.paper p z) '' {p | a.Listens p}

abbrev guestW (w : Venue l y) : Set (w.Pose a.Z) :=
  {p | (a.v.atVenue w).Allows a.w a.n p ∧ (a.moor → p.Moored a.n)}

abbrev guestBid (w : Venue l y) (u : w.Pose a.Z → ℝ)
    (p : w.Pose a.Z) : a.Note :=
  genTail a.H (u p) (d.outpost.vox.rect (a.v.atVenue w) a.w p)

abbrev guest (w : Venue l y) (u : w.Pose a.Z → ℝ) : Set a.Note :=
  a.guestBid w u '' a.guestW w

variable {a : t.Tally l y}

lemma pass_lineup {m} {r} {q} :
    Pass (a.lineup m) r q ↔ a.Guarantee m q r := pass_image

lemma pass_raw {z r q} : Pass (a.raw z) r q ↔ a.Check z q r := pass_image

namespace OK

variable {ε : ℝ} (s : a.OK ε)
include s

lemma raw_eq {z : a.Raw} {w : Venue l y} {u : w.Pose a.Z → ℝ}
    (hw : a.v.Guest z.val a.Z w)
    (hu : ∀ (p : a.Seat) (x : w.Pose a.Z), p.Models z x → u x = a.spot p) :
    a.raw z = a.guest w u := by
  have ok {p : a.Seat} {x : w.Pose a.Z} (h : p.Models z x) :
      a.Listens p ↔ x ∈ a.guestW w :=
    and_congr (h.allows _ _) (imp_congr_right fun _ => h.moored _)
  have eq {p : a.Seat} {x : w.Pose a.Z} (h : p.Models z x) :
      a.paper p z = a.guestBid w u x := by
    unfold paper guestBid
    rw [hu p x h,s.glitter.retag z w hw p x h]
  ext
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨x,h⟩ := p.exists_model z hw
    exact ⟨x,(ok h).mp hp,(eq h).symm⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨p,h⟩ := s.glitter.fle.extend s.glitter.tunes hw x
    exact ⟨p,(ok h).mpr hx,eq h⟩

end OK
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally
