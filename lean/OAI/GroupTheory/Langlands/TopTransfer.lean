module

public import OAI.GroupTheory.Langlands.WeilTransfer
public import OAI.GroupTheory.Langlands.TopAb

import OAI.RepresentationTheory.Langlands.CosetSection.CosetContinuity

/-! Transfer for topological groups. -/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands

open RepresentationTheory.Langlands

open Topology

variable {G H A : Type*} [Group G] [Group H] [CommGroup A]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace A]
    [IsTopologicalGroup G] [ContinuousMul A]

theorem continuous_ver (f : H →* G) (χ : H →* A) (hf : IsOpenEmbedding f)
    (hχ : Continuous χ) : Continuous (ver f χ) := by
  by_cases h : f.range.FiniteIndex
  · let s : CosetSection f := default
    let := Fintype.ofFinite (G ⧸ f.range)
    refine Continuous.congr ?_ (fun g => (ver_eq_prod f χ hf.injective s g).symm)
    exact continuous_finsetProd _ fun i _ => hχ.comp (s.continuous_cocycle hf i)
  · rw [ver_of_not f χ (fun hh => h hh.2)]
    exact continuous_const

variable [IsTopologicalGroup H]

open scoped Classical in
/-- Transfer on topological abelianizations (default trivial outside open
embeddings with finite index). -/
def TopAb.transfer (f : H →ₜ* G) : TopAb G →ₜ* TopAb H :=
  if hf : IsOpenEmbedding f then
    TopAb.lift ⟨_, continuous_ver f.toMonoidHom (TopAb.mk H).toMonoidHom hf (TopAb.mk H).continuous⟩
  else 1

theorem TopAb.transfer_mk (f : H →ₜ* G) (hf : IsOpenEmbedding f) (g : G) :
    transfer f (mk G g) = ver f.toMonoidHom (mk H).toMonoidHom g := by
  rw [transfer, dite_eq_left hf, lift_mk]
  rfl

end OAI.GroupTheory.Langlands
