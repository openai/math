module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Itinerary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.References
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SolutionDefs
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Equation

/-!
Reading a moved object: keep moved references.
Folded pricing via the same end route.
-/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


/-- Fold on the salary trajectory. -/
def takeFold (g : Config F) (b : Take) : Fold g.d.Leg :=
  g.d.highFold (turns g b.1 ∘ (loose g).pack)

/-- References after lag substitution. -/
def refAfter (g : Config F) (p₀ : Nat.Primes) (r : g.d.Leg → ℝ) (b : Take) :=
  r + (takeFold g b).lag p₀

variable [Serre.Available.{0}]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {p₀ : Nat.Primes}

variable {G : GGov g L} {D : Depot L} {Q : Service g.setup L p₀}
variable {p : Spark g} {c : Multiplier}
variable {j i : G.Pad mainU}
variable {board : dplus G D p j ⟶ (salon G D (fullSpark p) i).C}
variable {engine : (Fin g.n → ZF K g.ι) → Engine G}
variable {exposure : Exposure Q G c}
variable {fee : Fees Q D p c}
variable {move : (Fin g.n → ZF K g.ι) → (dplus G D p j ⟶ dplus G D p j)}
variable {salary : (salon G D (fullSpark p) i).C.Obj → ℂ}

variable (fee) in
/-- Value at still, expressed in units of references brought in. -/
def refFee (r : g.d.Leg → ℝ) : Fees Q D p c :=
  fun b X => capIn g p₀ (takeFold g b) (refAfter g p₀ r b) (fee b X)

lemma refFee_zero : refFee fee 0 = fee := by
  funext b X
  rw [refFee, refAfter, capIn_restored, Config.amp_zero, Complex.ofReal_one, one_mul]

lemma Quote.ref {X z} (r : g.d.Leg → ℝ)
    (h : Quote (Q.film.collection D takes p.face p.face (terrain Q p) (width c)) fee X z) :
    Quote _ (refFee fee r) X (g.amp r * z) := by
  refine ⟨h.represented,fun x e => ((h.tendsto x e).const_mul _).congr ?_⟩
  intro b
  exact (capIn_restored ..).symm

lemma Itinerary.caption
    (h : Itinerary G D Q p c j i board engine exposure fee move salary) :
    ∃ f, Projects Q.film D (G.coupon _) Q.dials g.dimensions p.face
        (terrain Q p) (width c) exposure i f 1 ∧
      (∀ Y, Quote _ fee (f.h.obj Y) (salary Y)) ∧
      ∀ X z, Quote _ (refFee fee (direction g z))
        (f.h.obj (board.h.obj ((move z).h.obj X)))
        (reading (weight (fun z => z.1.toAdd))
          (fun X z => (move z).h.obj X) (fun X => salary (board.h.obj X)) X z) := by
  obtain ⟨f,a,u⟩ := h.reads.path
  refine ⟨f,a,u,fun X z => ?_⟩
  rw [reading, ← g.start_amp]
  exact (u _).ref (direction g z)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
