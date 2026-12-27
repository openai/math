module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BeadRead

/-!
# Horizontal pair test for a bead
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open P2 Log SharedCat _root_.CategoryTheory CategoryTheory WX

variable {C : Context} (B : Bead C) (P : Pool C) (V : Primary)

abbrev cabin : WX C := (hub C).spot B.x

theorem cabin_bounded : B.cabin.b.Bounded := by
  let : Finite B.cabin.α := inferInstanceAs (Finite Unit)
  exact B.cabin.b.bounded_finite

abbrev cabin_layout (hd : Disjoint B.support P.supp) :=
  B.cabin.layout (fun _ => P) (fun _ => hd) B.cabin_bounded.light

abbrev cabin_word (w : Wrd Unit) (τ : ℕ := 1) :=
  B.cabin.beadVP B.cabin_bounded.light () B.toSpec w (.rat _) τ

/-- Pair test in a singleton window with exactly this bead; entries
are definitionally on the bead AQ gauges. -/
theorem pass (hd : Disjoint B.support P.supp) (τ : ℕ := 1) :
    ∃ e, (B.cabin_layout P hd).Pass V (B.cabin_word 1 τ) (B.cabin_word (plus V B.hi) τ)
      (fun _ p u => (B.jetD V p τ).row u) e := by
  let h := B.cabin.beadWard () B.toSpec τ B.cabin_bounded
  let m := B.cabin.bead_tagged B.cabin_bounded.light () B.toSpec τ
  let d : B.cabin.T := LegTwist.base B.cabin.ref
  let r w := B.cabin.aqBeadRep () B.toSpec B.cabin_bounded.light w τ
  have cx w := (B.cabin.beadBox_captures B.cabin_bounded.light () B.toSpec w τ
    B.cabin.loose_rat).sound.conc
  have eq : h.cue V d (r 1) (r (plus V B.hi)) = fun _ p u => (B.jetD V p τ).row u := by
    funext i p u
    exact congrArg (fun z => z.row u) (B.cabin.read_bead B.cabin_bounded () B.toSpec V τ i p)
  have k := h.pass m V d (r 1) (r (plus V B.hi)) (cx 1) (cx (plus V B.hi)) (fun _ => P)
    (fun _ => hd)
  rw [eq] at k
  exact k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
