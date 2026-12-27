module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LiftFile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Adjoint

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RigidMorphism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry

namespace LiftFile

variable {A : GS ℚ} {P : Biext A A} {G : GS ℤ}
local notation "a" => algebraMap ℤ ℚ
variable {L : Biext G G} {φ : G.bc (algebraMap ℤ ℚ) ⟶ A} [IsIso φ]

/-- Extending the comparison with the generic biextension. -/
private lemma generic
    (F : (L.bc a).Morphism P φ φ) (p : Nat.Primes) (b : ℤ →+* ℚ_[p]) :
    ∃ (ψ : G.bc b ⟶ A.bc (adic p))
      (U : (L.bc b).Morphism (P.bc (adic p)) ψ ψ),
      IsIso ψ ∧ ∀ h : (L.obj (.id ℤ)).E,
        U.app (.id _) (L.map b rfl h) =
          P.map (adic p) rfl (F.app (.id ℚ) (L.map a rfl h)) := by
  rw [Subsingleton.elim b ((adic p).comp a)]
  refine ⟨φ.bc (adic p), F.bc (adic p), ?_, fun h => ?_⟩
  · exact (GS.baseChange (adic p)).map_isIso φ
  · rw [← F.naturality]
    exact congrArg (F.app (adic p)) (L.map_map a rfl (adic p) rfl h).symm

variable [G.IsSmooth] [G.GeomConnected] [G.Separated] [G.FiniteType]

theorem from_int [A.IsAV]
    (hsym : P.IsAdjoint P.flip (𝟙 A) (𝟙 A))
    (F : (L.bc a).Morphism P φ φ) (y : A.pts ℚ) (Y : G.pts ℤ)
    (he : φ.app (.id ℚ) (G.map a rfl Y) = y)
    (h : (L.obj (.id ℤ)).E)
    (hf : (L.obj (.id ℤ)).fst h = Y) (hs : (L.obj (.id ℤ)).snd h = Y) :
    ∃ C : LiftFile A 1, C.Covers P (fun _ => y) 1 ∧
      ∀ q, IsProper (G.bc (algebraMap ℤ (LocalInt ℚ_[q.val]))).scheme.hom → C.Good q := by
  let seats : (L.obj (.id ℤ)).Seat 1 := ⟨fun _ => Y,fun _ _ => h,fun _ _ => hf,fun _ _ => hs⟩
  let marks : (P.obj (.id ℚ)).Seat 1 :=
    (L.atSeat seats a).image (F.grid (.id ℚ))
  obtain ⟨swap⟩ := Biext.morphism_id_iff.mpr hsym
  let b (p : Nat.Primes) := algebraMap ℤ (LocalInt ℚ_[p])
  choose ψ U hU using fun p => generic F p ((frac p).comp (b p))

  let sheet (p) : Sheet P p := {
    G := ⟨G.bc (b p), ψ p⟩
    iso := (hU p).1
    smooth := inferInstanceAs (G.bc _).IsSmooth
    ft := inferInstanceAs (G.bc _).FiniteType
    separated := inferInstanceAs (G.bc _).Separated
    usable := Or.inr (inferInstanceAs (((G.bc _).bc _).GeomConnected))
    L := L.bc (b p)
    matchLine := U p }
  let C : LiftFile A 1 := {
    M := P
    swap := swap
    marks := marks
    symmetric := fun i j => swap.diag _ ((marks.fst i j).trans (marks.snd i j).symm)
    sheet := sheet
    integral := fun p => L.atSeat seats (b p)
    match_lift := fun p _ _ =>
      (congrArg ((U p).app (.id _)) (L.map_map (b p) rfl (frac p) rfl h)).trans
        ((hU p).2 h) }
  refine ⟨C,⟨funext fun _ => he,?_⟩, fun q hq => ⟨hq,?_⟩⟩
  · rw [one_smul]
    exact ⟨.refl P⟩
  · have : IsProper ((G.bc (b q)).bc (reduce q)).scheme.hom :=
      MorphismProperty.of_isPullback (P := @IsProper)
        ((G.bc (b q)).space.isPullback_bc (reduce q)) hq
    exact ((G.bc (b q)).bc (reduce q)).isAV_of_proper

end LiftFile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
