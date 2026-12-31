module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Print

/-!
# Displaying a uniform family of paid stalls

To Exhibit a family of wide venues with seed pictures,
one can print each stall at a chosen sight, with
a fixed pattern (including graph) and witnesses that
tickets can be pulled back uniformly over the family.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications Lab Venue Teller Wall
open _root_.CategoryTheory DG Wedge

set_option backward.isDefEq.lazyProjDelta false

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ}

variable {G : Graph}

/-- The picture at a venue. -/
abbrev snap (V : Venue (orthant σ)) (x : G.Rep V.C.Obj) : Picture G where
  C := V.C
  gen := x

/-- Certificate that a fixed family of patterns and graph
reps is read off a stall's Print. Single constructor to use where
the patterns are definitionally equal. -/
inductive Booth.Shown (X : Booth Q) {A : Ac.{0}} :
    (H : Graph) → (Q.dir.desk.Script → Pattern H A σ) → Sight A →
      H.Rep X.bare.C.Obj → Prop
  | here (t : X.Print A) (sharp : t.Sharp) :
      Shown X _ (fun s => t.pattern s) t.sight (X.scene.gen .direct)

variable {I : Type*}

/-- A wide venue family with stalls and sightings at some Ac. -/
structure Display (Q : Counter S σ) (V : I → Venue (orthant σ)) where
  suite (i : I) : Stall Q (V i)
  salon : Ac.{0}
  v (i : I) : Sight salon

namespace Display
variable {V : I → Venue (orthant σ)}
variable (D : Display Q V) (x : ∀ i, G.Rep (V i).C.Obj)


structure TrueAt (n : ℕ) : Prop where
  certified (i) : (D.suite i).Certified n
  advert : ∃ (H : Graph) (p : Q.dir.desk.Script → Pattern H D.salon σ),
    ∃ y : ∀ i, H.Rep (D.suite i).bare.C.Obj,
      (∀ i, (D.suite i).toBooth.Shown H p (D.v i) (y i)) ∧
      ∀ a, ∃ b, ∀ i, (snap (D.suite i).bare (y i)).Sends (snap (V i) (x i))
        (D.suite i).discount b a

end Display
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
