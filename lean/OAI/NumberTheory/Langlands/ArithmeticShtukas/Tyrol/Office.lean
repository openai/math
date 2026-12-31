module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Showcase

/-!
# Booth office: login, look, and passbook

Law wraps the seller setup and the look of the booth paid
playbill to the passbook itself.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications Lab Venue Teller Wall PIT Collapse Chord
open _root_.CategoryTheory _root_.Filter DG

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ} {I : Type}

namespace Booth

variable (X : Booth Q)

abbrev till := X.passbook.till
abbrev home := X.till.home
abbrev look := X.paid.C ⟶ X.home.C

/-- Selling well. -/
structure Office (n : ℕ) (F : X.look) : Prop where
  bareReady : X.scene.Ready
  bareBench : X.bare.P.Bench n
  paidBench : X.paid.P.Bench n
  homeBench : X.home.P.Bench n
  valid : X.passbook.Valid .direct n
  ticket : X.scene.SoldAt .direct X.home Q.dir.old X.passbook.seed 1
  sold : X.scene.SoldAt .direct X.paid Q.dir.old X.seed 1
  passport : X.paid.Passport X.home (.id _) 1 F
  code : Nonempty (X.seed.post F.h ≅ X.passbook.seed)
  strong (d) : ∃ a, X.Strong d a
  backs (d a) : X.Strong d a → a.BacksMap (X.till.mark d) F
  cover : Q.footing.cone.tube ⊆ Q.cone.tube

end Booth

class OfficeLaw : Prop where
  active {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
    {Q : Counter S σ} {X : Booth Q} {n} :
    X.Valid n → ∃ F, X.Office n F

lemma Booth.Valid.office [OfficeLaw] {X : Booth Q} {n} (h : X.Valid n) :
    ∃ F, X.Office n F :=
  OfficeLaw.active h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
