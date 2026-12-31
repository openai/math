module

public import OAI.NumberTheory.Langlands.Dome

/-!
# The packet quay: wires and legal fits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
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
namespace RawD

variable (rd : x.RawD s r) (v : t.Valid)

abbrev pk (_ : x.RawD s r) (i : I) := Pkt (x.shell t i).bench.N PIT.Grade

abbrev pier {i} (p : rd.pk i) : (x.shell t i).bench.N :=
  (t.stack (x.dBand i) x.cabin (fun j : p.idx =>
      (p.term j).aux ⊗ₒ (rd.jD i).coat.B.v (p.term j).g)).obj

abbrev quay (P : ∀ i, rd.pk i) : Depot (x.shell t) where
  wall i := rd.pier (P i)
  wire i := (P i).val ((x.engine s r).R i)
  slot _ := packetPad _ _ _

abbrev pigment (i : I) (W : Width) :=
  t.ink v s (x.host i) W.val (rd.jD i)

/-- The annual ambient pivot Sq. -/
abbrev frame {i} (W : Width) (p : rd.pk i) :
    Sq (((x.shell t i).armor.eye W).eval (rd.pier p))
       (((x.shell t i).armor.eye W).eval (p.val ((x.engine s r).R i))) :=
  ((t.adder v s (x.host i) W.val (rd.jD i)).packet _ p).q


variable {i : I}

abbrev mat (p q : rd.pk i) := Mat ((x.engine s r).R i) ((x.shell t i).bench.A) p q
abbrev entry (p q : rd.pk i) := (x.shell t i).bench.Arr (rd.pier p) (rd.pier q)

/-- One-year legal lift to the pier. -/
structure Boards (W : Width) {p q : rd.pk i} (f : rd.mat p q)
    (g : rd.entry p q) : Prop where
  ok : (rd.pigment v i W).ok g
  fits : (rd.frame v W p).Square (rd.frame v W q)
    (((x.shell t i).armor.eye W).map g)
    (((x.shell t i).armor.eye W).map f.eval)

abbrev gang := ∀ i, rd.pk i
abbrev Entry (P Q : rd.gang) := ∀ i, rd.entry (P i) (Q i)

def BoardsOften (j : x.Season) (U : UFrame I) {P Q : rd.gang}
    (f : MX (x.engine s r) P Q) (g : rd.Entry P Q) : Prop :=
  ∀ᶠ i in U.f, rd.Boards v (j.level i) (f i ()) (g i)

lemma quay_fits (W : I → Width) (P : rd.gang) (i) :
    ((rd.quay P).here (W := W) i).Fits (rd.frame v (W i) (P i)) :=
  packetPad_fits (t.adder v s (x.host i) (W i).val (rd.jD i))
    ((x.shell t i).armor.eye (W i)) (P i)

lemma boards {P Q : rd.gang} (f : MX (x.engine s r) P Q)
    (h : (rd.guard v j.L).OK U f) : ∃ g, rd.BoardsOften v j U f g := by
  have : ∀ᶠ i in U.f, ∃ g, rd.Boards v (j.level i) (f i ()) g := by
    filter_upwards [h] with i hi
    obtain ⟨g, g1, g2⟩ :=
      ((rd.storage v j.L) i).visible_eval (j.eyes t i) (hi ())
    exact ⟨g,g1,g2⟩
  have hn : ∀ i, Nonempty (rd.entry (P i) (Q i)) := fun _ => ⟨0⟩
  refine ⟨fun i => Classical.epsilon (rd.Boards v (j.level i) (f i ())), ?_⟩
  exact this.mono fun _ hi => Classical.epsilon_spec hi

end RawD
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
