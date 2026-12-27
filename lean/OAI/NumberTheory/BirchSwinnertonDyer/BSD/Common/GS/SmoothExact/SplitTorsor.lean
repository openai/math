module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineMod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TorusDescent

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace GS.SmoothExact
open CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S]
  {T G H : GS R} {i : T ⟶ G} {p : G ⟶ H}

/-- For a split-torus torsor, lifting points over rings of trivial Picard. -/
theorem surjective_of_free (h : SmoothExact i p) (split : T.Split)
    (f : R →+* S) (free : ∀ L : LineMod S, Nonempty L.Frame) :
    Function.Surjective (p.app f) := by
  have : Subsingleton (CommRing.Pic S) :=
    CommRing.Pic.subsingleton_iff.mpr fun M _ _ inst =>
      Module.Invertible.free_iff_linearEquiv.mpr ⟨(free ⟨M,inst⟩).some.coord⟩
  exact h.fpqc.surjective_of_split f (split.bc f)

theorem surjective_of_split [IsLocalRing S] (h : SmoothExact i p) (split : T.Split)
    (f : R →+* S) : Function.Surjective (p.app f) :=
  h.surjective_of_free split f (fun _ => inferInstance)

end GS.SmoothExact
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
