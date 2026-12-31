module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Shoal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Atoll.Sailing

/-!
# A polite shoal crossing an atoll
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter LatticeModifications
open scoped Ac

open Place Display Vista

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes} [QLinear B.N]
variable {m : Actual B p} {t : Timbral m}

def courtesy (v : t.Valid) (a : Band (chart p)) (c : Cabin) : t.Polite a c where
  picture _ _ q x := ((v.valid a).plays q).choose x.addr x.pad x.point x.thick x.thick.2
  raw s _ _ q := ((v.valid a).plays q).choose_spec s.r s.shot

namespace Shoal

open Pebbling
variable {I : Type} {U : UFrame I} {k : Cabin} {W : I → Width}
variable (b : Air t k U W)

abbrev atoll : Yard.Atoll I where
  U := U
  c := k
  A := t.pebbleSea
  w := W
  factor := b.factor
  nonneg := b.nonneg


def passage : Passage b where
  f := (atoll b).F
  exact := (atoll b).F_exact
  cost := (atoll b).F_elen
  bridge _ := .refl _
  natural X Y g := by
    erw [IsoA.refl_hom,IsoA.refl_hom,Mor.seq_aid,Mor.aid_seq]
    apply (atoll b).unfold_map
    exact .of_forall fun i => congrArg Mor.op
      (k.V.bedge_map (fun _ => t.pebbleSea) (W i) (Y i).unop (X i).unop (g i).unop).symm
  cut X p q h := by
    erw [IsoA.refl_hom,Mor.aid_push]
    exact (atoll b).unfold_sub (obj b X) p q (.of_forall h)

end Shoal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
