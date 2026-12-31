module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Return
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Stage
import OAI.NumberTheory.Langlands.LatticeModifications.TiePull

/-!
# Recording a rehousing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)


open Supply
variable (h : t.Valid) (x : Host l y) {b : Cabin} (j : b.Reindex x.2)

abbrev repost (k : (t.script x).Plan) : (t.script (x.swap b)).Plan :=
  fun _ => t.rehouse h x j (k _)

abbrev recore (k : (t.script x).Record) : (t.script (x.swap b)).Record :=
  ⟨k.tray, t.repost h x j k.plan, k.scale⟩

theorem repost_on {k : (t.script x).Plan} {w} (e : k.On w) : (t.repost h x j k).On w :=
  fun u hu =>
    (Ordinary.emb_role_tie (B.lib S) (t.rehouse h x j) u (k u) k).symm.trans
      (congrArg _ (e u hu))

theorem recore_id (k : (t.script x).Record) :
    t.recore h x (.id _) k = k :=
  Script.Record.ext rfl (funext fun _ => t.rehouse_id h x _) rfl

theorem recore_comp {c : Cabin} (n : c.Reindex b) (k : (t.script x).Record) :
    t.recore h x (j.comp n) k = t.recore h (x.swap b) n (t.recore h x j k) :=
  Script.Record.ext rfl (funext fun _ => t.rehouse_comp h x j n _) rfl

section
variable {I : Type} (x : I → Host l y)

abbrev rehouseAll (b : I → Cabin) := fun i => (x i).swap (b i)

variable {b : I → Cabin} (j : ∀ i, (b i).Reindex (x i).2)


abbrev recopy (k : (t.theme x).Records) : (t.theme (rehouseAll x b)).Records :=
  fun i => t.recore h (x i) (j i) (k i)

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

