module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Slipway
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Pad.Skid

/-!
# Lowering: fit and cast
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac

open Vista
private theorem drop_arrow [Wires.ExtensionKit.{0,0}]
    (A : Cloud) [QLinear A.C] {e d : Width} (h : d ≤ e)
    {X Y : A.bench.N} (f g : A.bench.Arr X Y)
    (a : (A.armor.eye e).map f = (A.armor.eye e).map g) :
    (A.armor.eye d).map f = (A.armor.eye d).map g := by
  apply A.broaden_faithful h
  apply (A.reduce_epic h X).cancel.mp
  rw [← A.reduce_natural, ← A.reduce_natural,a]
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Timbral Vista

namespace Rise

open High
variable (rd : x.RawD s r) (z : x.Pose v)

variable {k : x.Season}
variable {rd} {P Q : rd.gang} {f : MX (x.engine s r) P Q} {g : rd.Entry P Q}

lemma RawD.BoardsOften.lower (b : rd.BoardsOften v j U f g) (e : k.level ≤ j.level) :
    rd.BoardsOften v k U f g := by
  filter_upwards [b] with i hi
  constructor
  · exact Yard.Dye.ok.res hi.ok (e i)
  · exact Pad.square_desc (Vista.Lamps (x.shell t) j.level i)
      (Vista.Lamps _ k.level i) _ _
      (fun _ _ => drop_arrow _ (e i))
      (rd.quay_fits v j.level P i) (rd.quay_fits v j.level Q i)
      (rd.quay_fits v k.level P i) (rd.quay_fits v k.level Q i)
      hi.fits

namespace Pose

variable (e : k.level ≤ j.level)

variable (U rd) in
abbrev lower (P : rd.gang) :
    Mor (z.berth j U rd P)
      ((z.high U e).travels.ride (z.berth k U rd P)) :=
  (z.high U e).reduction (forward z.rawF (rd.quay P).wall)

theorem cast_lower (b : rd.BoardsOften v j U f g) :
    z.cast j U rd g ≫ₐ z.lower U rd e Q =
    z.lower U rd e P ≫ₐ (z.high U e).travels.ride.map (z.cast k U rd g) :=
  flush_natural (z.high U e) z.ray (rd.quay P).wall (rd.quay Q).wall g
    (fun i => ((z.probe i).film (j.level i)).sp (g i))
    (fun i => ((z.probe i).film (k.level i)).sp (g i))
    (b.mono fun i h => (z.probe i).rel h.ok)
    ((b.lower e).mono fun i h => (z.probe i).rel h.ok)

end Pose
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
