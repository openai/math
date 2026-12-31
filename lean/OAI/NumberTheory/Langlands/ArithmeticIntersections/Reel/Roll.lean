module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Along
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Zoom

/-!
# Rolling literal diagrams

Literal payloads travel through arithmetic passages. There are bridges on all blocks, such
that all the literal bounded matrix actions are transported *as bounded local arrows*. Also
the controlled imprints are transported (on their canonical fixed windows), so in
particular the prescription of harmonic generator families lifts.

Here the transport relation for arrows is the one computed from the passage
(`PlaceBridge.LMaps`, i.e. a bounded limit by the action on finite windows). In particular
this convention applies in the case of a single strong map, by taking singleton index.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Arith

variable {I : Type} {U : UFrame I} [GoodModelAPI]

namespace ReelCase

variable {R : I → Arith} {S : Arith} {p : ℕ} [Fact p.Prime]
  {d : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}

def Tack (br : PlaceBridge d v w) (f : ∀ i, ReelCase p (v i)) (g : ReelCase p w)
    (q : ∀ a X, Bridge d (fun i => (f i).bundle a X) (g.bundle a X)) : Prop :=
  letI : ∀ i, (v i).Central := fun i => (f i).central
  letI := g.central
  ∀ (a : PosReal) {X Y} {M : Ink X Y (QpBar p)}, M.Small →
    br.LMaps (q a X) (q a Y) (fun i => ((f i).shelf a).map M) ((g.shelf a).map M)

/-- On the same bridges, retain arrows and imprints. -/
def Roll (br : PlaceBridge d v w) (f : ∀ i, ReelCase p (v i)) (g : ReelCase p w) : Prop :=
  ∃ q, Tack br f g q ∧ ∀ a X, Spools br f g a X (q a X)

theorem Roll.along {br : PlaceBridge d v w} {f : ∀ i, ReelCase p (v i)} {g : ReelCase p w}
    (h : Roll br f g) : Along br f g :=
  let ⟨q, _, k⟩ := h
  fun a X => ⟨q a X, k a X⟩

end ReelCase

class RollingAPI : Prop where
  carry [GoodModelAPI] {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    [∀ i, (R i).Full] [S.Full] {p : ℕ} [Fact (Nat.Prime p)]
    {d : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
    {f : ∀ i, ReelCase p (v i)} (br : PlaceBridge d v w)
    (hf : ∀ i, (f i).Valid) :
    ∃ g : ReelCase p w, g.Valid ∧ ReelCase.Roll br f g

namespace Archive

variable {A : I → Base} {B : Base}

def Roll (r : Base.Relay U A B) (a : ∀ i, Archive (A i)) (b : Archive B) : Prop :=
  ∀ p, ReelCase.Roll (r.prime p) (fun i => a i p) (b p)

theorem Roll.along {r : Base.Relay U A B} {a : ∀ i, Archive (A i)} {b : Archive B}
    (h : Roll r a b) : Along r a b :=
  fun p => (h p).along

theorem exists_roll [RollingAPI] [∀ i, (A i).R.Full] [B.R.Full]
    {a : ∀ i, Archive (A i)}
    (r : Base.Relay U A B) (ha : ∀ i, (a i).Valid) :
    ∃ b : Archive B, b.Valid ∧ Roll r a b := by
  choose g hg kg using fun p =>
    RollingAPI.carry (f := fun i => a i p) (r.prime p) (fun i => ha i p)
  exact ⟨g, hg, kg⟩

end Archive
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
