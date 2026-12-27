module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cross

/-!
# Grooves in the symbols
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate Polar
open scoped BSD.Common.Analytic

variable {D t : ℕ} [NeZero D]

namespace Family

variable {X : QP ℚ} {B : Scene (X.pt here)} {b : Book D t B}

/-- Geometry input for groove: each torus incidence condition is cut
out by a divisor; W via ratios of sections. -/
structure Grooved (fam : Family X b) where
  cut (v : Fin t → ℤ) (P : Tile D) : Cut X.space
  zeros : ∀ v P M (x : Plane t), 0 < x.1.im →
    ((cut v P).Zero (a := here) (b.ch M x) ↔ tracePt v P M x = 0)
  regular : ∀ v P, v ≠ 0 → (cut v P).Regular
  iso (v) (P) (k : Fin 2) :
    LineBundle.Iso
      (cut v (P-axis D k) * cut v (P+axis D k)).L
      (cut v P * cut v P).L
  iso_spec : ∀ v P k M (x : Plane t), 0 < x.1.im →
    let h := axis D k
    let w := tracePt v P M x
    ord (spot M h) w = 0 →
      let y : X.space.pt here := b.ch M x
      (iso v P k).app y ((cut v (P-h) * cut v (P+h)).s.app y) =
        fam.W k M x.1 w • (cut v P * cut v P).s.app y

/-- Positions indexing contributing cuts: positive/negative side, and
one of four steps. False side for numerator. -/
abbrev Seat := Bool × Fin 4

/-- One pair on one side. -/
abbrev duet {X : Sch ℚ} (c : Seat → Cut X) (k b : Bool) :=
  if k then c (b,2) * c (b,3) else c (b,0) * c (b,1)

/-- Presentation of edge units via ratios of sections on X. -/
structure Groove (fam : Family X b) (a : Token D t) where
  cut (j : Fin (t+1)) (s : Seat) : Cut X.space
  away : ∀ j s y, ¬(cut j s).Zero (fam.enter.pt here y)
  cross : ∀ f : Fin (t+1) → Seat, Cross (fun j => cut j (f j))
  reflect : ∀ j s, ∃ g, g*g=1 ∧ Swirl.sign g = -1 ∧
    ∀ x, (cut j s).Zero x → (fam.spin g).pt here x = x
  persist : ∀ j s g M (τ σ : ℂ) x, 0 < τ.im → 0 < σ.im →
    (cut j s).Zero ((fam.spin g).pt here (b.ch M (τ,x))) →
    (cut j s).Zero ((fam.spin g).pt here (b.ch M (σ,x)))
  iso (j) (k) : LineBundle.Iso (duet (cut j) k false).L (duet (cut j) k true).L
  spec : ∀ j y, ∃ f : Bool → ℂ,
    ufn (fam.unit a j) y = f false * f true ∧
    ∀ k, let x := fam.enter.pt here y
      (iso j k).app x ((duet (cut j) k false).s.app x) =
        f k • (duet (cut j) k true).s.app x

end Family

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
