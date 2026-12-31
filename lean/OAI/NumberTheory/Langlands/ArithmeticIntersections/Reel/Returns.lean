module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Carrying
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Returns
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC

/-!
# Returning the literal marking

* From a preserving arithmetic map and imprint level agreement (`Across`),
  EC-return to the prescribed marking.
* For exhaustion by compatible self-maps one can set any small index filter.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Arith Cardinal Archive

/-- EC-return relays preserving a prescribed archive.
The home relay gives flexibility for use in simultaneous assembly.
Statements at imprint level (`Along`), sufficient for lift of markings. -/
class ReturningAPI : Prop where
  fromExtension {B C : Base} {κ} (h : B.R.EC κ) [C.R.Full]
      (ht : C.R.Trimmed) (hs : C.R.SizeLE κ)
      {b : Archive B} {c : Archive C}
      {m : Map B.R C.R} {p : B.Preserves C m} (hm : m.Strong)
      (across : Across p b c) :
    ∃ (I : Type) (U : UFrame I) (r : Base.Relay U (fun _ => C) B),
      Subsingleton I ∧ Along r (fun _ => c) b
  back {B : Base} {κ} (h : B.R.EC κ) (b : Archive B)
      {I : Type} (U : UFrame I) [U.CI] (small : #I ≤ 𝔠) :
    ∃ r : Base.Home B U, r.p.T.IsDense ∧ Along r (fun _ => b) b

namespace Archive

variable [ReturningAPI] [PaintAPI] [LMS.RevalueAPI.{0}]
  {B C : Base} {κ : Cardinal.{0}}
  {b : Archive B} {c : Archive C}

theorem Across.returns [C.R.Full]
    {m : Map B.R C.R} {p : B.Preserves C m} (across : Across p b c)
    (hb : b.Valid) (hc : c.Valid) (h : B.R.EC κ) (ht : C.R.Trimmed)
    (hs : C.R.SizeLE κ) (hm : m.Strong) :
    Marking.Returns c.marking b.marking := by
  have := h.full
  obtain ⟨I, U, r, hs, k⟩ := ReturningAPI.fromExtension h ht hs hm across
  exact ⟨I, U, r, hs, k.lifts (fun _ => hc) hb⟩

theorem Valid.home (hb : b.Valid) (h : B.R.EC κ)
    {I : Type} (U : UFrame I) [U.CI] (small : #I ≤ 𝔠) :
    ∃ r : Base.Home B U, r.p.T.IsDense ∧
      Marking.Lifts r (fun _ => b.marking) b.marking := by
  have := h.full
  obtain ⟨r, hr, k⟩ := ReturningAPI.back h b U small
  exact ⟨r, hr, k.lifts (fun _ => hb) hb⟩

theorem Valid.exhausts (hb : b.Valid) (h : B.R.EC κ) :
    Marking.Exhausts b.marking := by
  obtain ⟨r, _, k⟩ := hb.home h UFrame.omega (by
    rw [mk_nat]
    exact aleph0_lt_continuum.le)
  exact ⟨_, r, UFrame.omega_le_atTop, k⟩

end Archive
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
