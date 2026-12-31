module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Header

/-! Same Marker gauge across a D/Actual EP episode. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

open Filter
open scoped _root_.Topology Ac
open LatticeModifications Place Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m} {x : Rise l y I}
variable {f : Face} {d : Deck U} {r : x.Forms t} {e : Bool} {n : x.Pages m}

lemma Status.charge (h : x.Status t f d r) (k : x.PageOK m e d n) :
    ∀ᶠ i in (x.burst U).f, ∀ v : Marker, v.word ⊆ (r.tray i.1).kit.tokens →
      (n.scale i).unit v = (r.scale i.1).unit v := by
  filter_upwards [k.ok.scale, (x.cabin.fstBurst U).tendsto.eventually h.ok.scale] with i a b v hv
  rw [← h.toArea.tray i] at a
  rw [h.tray] at hv
  exact Finset.prod_congr rfl (fun _ ht => (a _ (hv ht)).trans (b _ (hv ht)).symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
