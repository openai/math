module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Funds
import OAI.NumberTheory.Langlands.LatticeModifications.Guilloche.Family
import OAI.NumberTheory.Langlands.LatticeModifications.Guilloche.Null

/-!
# Motion on the null part of a column

Complements Melody on the blot (preimage of the signed piece,
along column quotient). Here: kernel of that quotient.
All for movement on viewer cuts.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Dust Emission Couture WireSys Filter

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y : WireSys B.N}

/-- Kernel of the column quotient. -/
abbrev backing (h : Hallway M g) (z : Look M Y) (r : (B.script S Y).Record) (A : Tokens) :=
  (z.y.port z.v).tag (((z.y.a.eye z.v).eval.map
    ((h.shop.chart z.y r).col (r.tray.cell A)).down).ker)

variable {h : Hallway M g}

private lemma priced {z : Look M Y} (key : h.Keyed z)
    (r : (B.script S Y).Record) (hr : r.Sound) {A : Tokens} (ha : A ⊆ r.tray.kit.tokens) :
    backing h z r A = (Guilloche.slip g z.y z.v r A).nil :=
  let c := r.tray.cell A
  Guilloche.nulls key.key z.v r c.G (fun _ : Bits c.G => c.A)
    hr (fun _ => (hr.names.fits ha).sub)

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable [Serre.Available.{0}] [Reamp.{0}]
variable {d : RankDress X.op M} {b : U.Branch V}
  {w : J → Look M Y} {p : Route I J X Y}

lemma Funded.backed [RankQuotients.{0}] {k} (f : Funded h d b w p k) {v v' s G m n r}
    (a : k.Air v v' s G m n r)
    (l : h.Keyed (h.look d)) (t : ∀ j, h.Keyed (w j)) :
    ∀ᶠ i in U.f, ∀ A, A ⊆ (m i).tray.kit.tokens →
      (pipe h d b w p i).rel (backing h (h.look d) (m i) A)
        (fun j => backing h (w j) { n j with tray := (m i).tray } A) := by
  obtain ⟨rfl,e⟩ := f
  filter_upwards [solvent e a] with i q A ha
  obtain ⟨ok,-,cash,-⟩ := Guilloche.angle h d w (p i) q.1 q.2.1
  rw [priced l (m i) q.2.1.sound ha]
  refine ok.congr (cash A ha).nil ?_
  filter_upwards [q.2.1.reaches] with j z
  exact (priced (t j) _ (by rw [z.2]; exact z.1) ha).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
