module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Splice

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Link.Transfer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Tower.PearlFrame
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Scene.Intrinsic
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Quay.Plant

/-!
Ambient recovery for two frames with the indicated hypotheses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {G H : Ground} {F : Frame k G.Z} {F' : Frame l H.Z}
variable {p : F.site.Sh ⥤ C} {q : F'.site.Sh ⥤ C}
variable {S : Tower p} {T : Tower q} {e : Retag k l}

/-- The unary cospan for ambient + leg: as in calibration,
realized tests with labels to the leg (cargo). -/
abbrev Link.splice [IsSite F.site] [IsSite F'.site]
    [p.IsEquivalence] [q.IsEquivalence] [AllMoves F] [AllMoves F']
    (w : Link p q) {a b} (y : leg p a ≅ leg q b) :
    Splice w.e (w.reading y).toUnaryWitness where
  hub := _
  L := (w.left y).load 1
  R := (w.right b).load 1
  patch := across_patch
  eqn := across_eqn
  jointly g := ⟨_,(w.left y).square1 g,(w.fluent y).one g⟩

variable [Quay F] [Quay F']

/-- For any two ambient equivalences, there is a link: realize the tests and
match the affine embeddings up to field relabeling. See `Scene.Intrinsic` for affine
recognition, uniqueness of this matching and ring statement. -/
theorem hasLink (p : F.site.Sh ⥤ C) (q : F'.site.Sh ⥤ C)
    [p.IsEquivalence] [q.IsEquivalence]
    [Limits.HasBinaryProducts C]
    [IsAlgClosed k] [CharZero k] [IsAlgClosed l] [CharZero l] :
    Nonempty (Link p q) := by
  obtain ⟨s⟩ := hasTower (Quay.floor F) p
  obtain ⟨t⟩ := hasTower (Quay.floor F') q
  obtain ⟨e,⟨σ⟩⟩ := s.compare t.toScene
  exact ⟨⟨s,t,e,σ⟩⟩

namespace Link
variable (w : Link p q)

/-- All unisons for this pair of presentations. -/
abbrev Span := Unison w.σ (Quay.plant F) (Quay.plant F')

/-- In particular the span of all matches works. -/
theorem exists_exact : ∃ u : w.Span, u.Exact :=
  Duet.unison ..

variable {w}

abbrev Aligned (u : w.Span) := Deck.Alignment u.L u.R

/-- The unary quotient recovers the upstairs presentation and group,
via identification of universal deck torsors. -/
theorem align (U : (Quay.deck F).UniversalDiscrete) (U' : (Quay.deck F').UniversalDiscrete)
    (u : w.Span) : Nonempty (Aligned u) :=
  Deck.hasAlignment u.L u.R U U'

/-- How a Y comparison realizes a torsor identification, on matched labels. -/
abbrev realizes {u : w.Span} (A : Aligned u) :=
  Pearl.Plays w.s.pearl w.t.pearl A

/-- The ambiguity in aligning deck torsors acts by inverse translation
on Y (hence likewise on the curve by ambiguity_quotient). -/
theorem align_ambiguity (U : (Quay.deck F).UniversalDiscrete)
    {u : w.Span} (A B : Aligned u) {y y' : leg p false ≅ leg q false}
    (hy : realizes A y) (hy' : realizes B y') :
    ∃! c : H.Z, (∀ g, B.motion g = c⁻¹ * A.motion g * c) ∧
      (∀ X x, B.dial X x = A.dial X x * c) ∧
      y.hom ≫ action q false c⁻¹ = y'.hom := by
  obtain ⟨c,⟨hm,hd⟩,uniq⟩ := Deck.alignment_unique U A B
  refine ⟨c,⟨hm,hd,?_⟩,fun _ h => uniq _ ⟨h.1,h.2.1⟩⟩
  apply Pearl.plays_ext w.s.pearl A
  intro X g h hh
  rw [← Category.assoc,hy X g h hh,Category.assoc,Pearl.turn,inv_inv]
  refine (hy' X _ _ (fun x => ?_)).symm
  rw [hm,hd,mul_assoc,mul_assoc,mul_inv_cancel_left,← mul_assoc,hh]

variable [p.IsEquivalence] [q.IsEquivalence] [AllMoves F] [AllMoves F']

variable [G.Places] [H.Places] [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]
variable [F.TubeLaw] [F'.TubeLaw]
variable {M : Marks G.Pt (F.oneStage false)} {M' : Marks H.Pt (F'.oneStage false)}
variable {N : Marks G.Z (F.twoStage false)} {N' : Marks H.Z (F'.twoStage false)}
variable [HaveCalibration]

/-- Each torsor comparison is realized by a compatible identification of
Y, descending to the curve, equivariant for the same motion.
See also separates, ambiguity and transfer for uniqueness, inner ambiguity
and time/topology. -/
theorem recover (h : Calibrates M N) (h' : Calibrates M' N')
    {u : w.Span} (A : Aligned u) :
    ∃ y : leg p false ≅ leg q false, ∃ v : leg p true ≅ leg q true,
      realizes A y ∧ quotient p ≫ v.hom = y.hom ≫ quotient q ∧
      Carries y A.motion ∧ Carries v A.motion := by
  obtain ⟨y,hy,_⟩ := Pearl.plays_iso w.s.pearl w.t.pearl A
  obtain ⟨v,hv,_⟩ := w.separates h h' y
  have e : Carries y A.motion := Pearl.plays_eqv _ _ _ hy
  exact ⟨y,v,hy,hv,e,(carries_iff ..).2
    ((motion_quotient hv).trans ((carries_iff ..).1 e))⟩

end Link
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
