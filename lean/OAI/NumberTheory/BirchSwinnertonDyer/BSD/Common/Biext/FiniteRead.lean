module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Packed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MarkDivision.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochSemi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LangPoints
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SchematicImage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Stable

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open FrameGrid Function

namespace Biext

variable {R k L : Type} [CommRing R] [Field k] [Finite k] [Field L]
    {G : GS R} {r : ℕ} (P : Biext G G) (M : (P.obj (.id R)).Seat r)
    (f : R →+* k) (j : k →+* L)

abbrev geometric := P.atSeat M (j.comp f)

/-- Frobenius at a finite field, on the markings over an extension. -/
abbrev frobSeat : (P.geometric M f j).Arrow (P.geometric M f j) :=
  P.stepSeat M (qfrob j) (by rw [← RingHom.comp_assoc,qfrob_comp])

lemma frob_fixed (x : (P.geometric M f j).J) :
    (P.frobSeat M f j).points x = x ↔
    ∃ y : (P.atSeat M f).J, (P.stepSeat M j rfl).points y = x := by
  exact ((P.bloch M.y).bc f).frob_fixed_iff j x

lemma gen_iff [(G.bc f).IsAV] [IsAlgClosed L] (n : ℕ) [NeZero (n : L)] :
    (P.atSeat M f).Generates n ↔ Surjective ((P.frobSeat M f j).motion n) := by
  let B := (P.bloch M.y).bc f
  have : B.IsSmooth := GS.IsSmooth.of_iso (P.blochBC _ f)
  have : B.FiniteType := GS.FiniteType.of_iso (P.blochBC _ f)
  have : B.GeomConnected := GS.GeomConnected.of_iso (P.blochBC _ f)
  have : B.Separated := B.separated_field

  let a : (P.atSeat M f).Arrow (P.geometric M f j) := P.stepSeat M j rfl
  have hi : Injective a.points := B.map_injective_ff (f := .id k) (ff_field j) rfl
  symm
  exact MarkDivision.delta_surjective_iff (P.frobSeat M f j).points_u
    (B.surjective_nsmul j n) (B.surjective_lang j) a.points hi
    (P.frob_fixed M f j) (P.atSeat M f).u a.points_u

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
