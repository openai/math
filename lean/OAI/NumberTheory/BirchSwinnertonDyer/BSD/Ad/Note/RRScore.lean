module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Note.KernelScore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Play
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Pair

/-! # Scalar analytic results

Start with an acyclic line bundle on the surface, so that prescribing
principal parts determines a meromorphic section. In local frames its
nonnegative Laurent modes depend linearly on the prescribed negative
modes. The resulting matrix supplies the scalar graph in
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Note.Score`.
Its entries persist under insertion of new holes,
and simple poles at auxiliary points supply the echo columns.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Note

theorem score : Score := by
  exact ⟨RR.score_slides, RR.score_plays, RR.score_pairs, RR.score_post⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Note
