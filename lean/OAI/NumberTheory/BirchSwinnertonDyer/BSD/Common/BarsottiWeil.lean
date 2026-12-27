module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochSemi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualExistsImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {K : Type} [Field K] {ι : Type} [Finite ι]

theorem AV.exists_bloch (A : AV K) {G : GS K}
    {i : GS.splitTorus K ι ⟶ G} {p : G ⟶ A.toGS} (h : GS.SmoothExact i p) :
    ∃ q : ι → A.dual.pts K, ∃ e : G ≅ A.bloch q,
      i ≫ e.hom = A.blochIncl q ∧ e.hom ≫ A.blochProj q = p := by
  exact Biext.of_point_surjective (P := A.poincare)
     ((A.prod A).rigid_eval (.of (0 : (A.prod A).pts K))) h.fpqc
     (fun _ hp => A.poincare_complete.surj hp)

theorem GS.exists_iso_bloch (G : GS K) [h : G.IsSplitSemiAV] :
    ∃ (A : AV K) (n : ℕ) (q : Fin n → A.dual.pts K), Nonempty (G ≅ A.bloch q) := by
  obtain ⟨T,A,i,p,t,u⟩ := h.exists_split_extension
  obtain ⟨n,⟨e⟩⟩ := t.split
  have s : GS.SmoothExact (e.inv ≫ i) p :=
    { injective := fun a => (u.injective a).comp (GS.isoPt e.symm a).injective
      exact := fun a x => by
        rw [u.exact a x]
        constructor
        · rintro ⟨z,rfl⟩
          obtain ⟨y,rfl⟩ := (GS.isoPt e.symm a).surjective z
          exact ⟨y,rfl⟩
        · rintro ⟨y,rfl⟩; exact ⟨_,rfl⟩
      smooth := u.smooth
      surjective := u.surjective }
  obtain ⟨q,z,-⟩ := A.exists_bloch s
  exact ⟨A,n,q,⟨z⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
