module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tint

/-!
# Cradle adders

Use biproducts on cabin coordinates. The actor's ambient addition,
after wiping to an EP film, will match literal addition coordinatewise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open scoped Ac
open LatticeModifications Coat

variable {I : Type} (U : UFrame I) (B : I → Cloud)
variable {ι : Type} [Fintype ι] (X : ι → (U.Spool B).op)

@[instance_reducible]
def cradle : BiproData X where
  obj := .op (U.feed B
    (fun i => (bipro (fun j => (U.pass B i).op (X j))).unop)
    (by
      obtain ⟨c,h⟩ := U.pass_bdd B (bipro X).unop
      exact ⟨c, h.mono fun i k => le_trans
        (B i |>.W.rank_iso (((U.pass B i).op.mapBipro (biproData X)).iso).unop).le k⟩))
  incl j := .op (U.feedMor B _ _ fun i =>
    (bipro.incl (fun j => (U.pass B i).op (X j)) j).unop)
  proj j := .op (U.feedMor B _ _ fun i =>
    (bipro.proj (fun j => (U.pass B i).op (X j)) j).unop)
  diag j := by
    exact congrArg Mor.op (U.spoolMor_ext B fun i => congrArg Mor.unop
      ((biproData (fun j => (U.pass B i).op (X j))).diag j))
  off {j k} e := by
    exact congrArg Mor.op (U.spoolMor_ext B fun i => congrArg Mor.unop
      ((biproData (fun j => (U.pass B i).op (X j))).off e))
  ext_out {Y f g} e := by
    change f.unop.op = g.unop.op
    apply congrArg Mor.op
    apply U.spoolMor_ext B
    intro i
    change ((U.pass B i).op.map f).unop = ((U.pass B i).op.map g).unop
    apply congrArg Mor.unop
    apply (biproData (fun j => (U.pass B i).op (X j))).ext_out
    intro j
    exact congrArg ((U.pass B i).op.map ·) (e j)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open scoped Ac
open LatticeModifications Coat Yard Display Place

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
variable {m : Actual B p} (t : Timbral m)

@[instance_reducible]
def stack (a : Band (chart p)) (c : Cabin) {ι : Type} [Fintype ι]
    (X : ι → (t.root a c).armor.B.N) : BiproData X :=
  letI := (t.root a c).minusQ
  (t.actor a c).op.armorInner.incl.mapBipro (cradle c.V _ X)

variable (v : t.Valid)
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S} (s : g.Shop)
variable (x : Host l y) {r : (t.script x).Record} {T : Supply.Tray}

@[instance_reducible]
def adder (w : ℝ) (j : (t.costume s x).Jacket r T) : (t.ink v s x w j).Adder where
  sum _ := t.stack _ _
  incl _ X i := t.inner v x.1.a x.2 w ((cradle x.2.V _ X).incl i)
  proj _ X i := t.inner v x.1.a x.2 w ((cradle x.2.V _ X).proj i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
