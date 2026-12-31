module

public import OAI.NumberTheory.Langlands.DG.Enh

/-! # Relative lifting principle for diagrams -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

variable {K L : Shape} {A B : DGCat.{0}}

/-- A strict lift exists once we have a lift and a *compatible pair* of isomorphisms. -/
def Strict.RLP (p : Strict A B) : Prop :=
  ∀ {K L : Shape} (r : K.Hom L), r.Mono →
  ∀ (a : Diag K A) (b : Diag L B) (w : (p.post K).obj a = (r.pull B).obj b)
    (u : Diag L A) (i : (r.pull A).obj u ≅ a) (j : (p.post L).obj u ≅ b),
    (p.post K).h.map i.hom ≫ eqToHom w =
      eqToHom (congrArg (fun f => Strict.obj f u) (p.post_pull r)) ≫ (r.pull B).h.map j.hom →
    ∃ v : Diag L A, (r.pull A).obj v = a ∧ (p.post L).obj v = b


end OAI.NumberTheory.Langlands.DG
