module

public import OAI.NumberTheory.Langlands.DG.Whisk
public import OAI.NumberTheory.Langlands.DG.IsLax

/-!
# Lax pullbacks for enhanced functors

Like Hub for a single span, but edge need not be an isomorphism.
For the kernel criterion see IsLax.kernel_zero (DG.CommaKernel).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

variable {A B C : DGCat.{0}}

structure Lax (F : Enh A C) (G : Enh B C) where
  cat : DGCat.{0}
  [stable : Stable cat]
  p : Enh cat A
  q : Enh cat B
  glue (X) : F.ob (p.ob X) ⟶ G.ob (q.ob X)
  root : IsLax F.h G.h p.h q.h glue
  link (K : Shape) (X : Diag K cat) : F.comp (p.comp X) ⟶ G.comp (q.comp X)
  post (K) : IsLax (F.post K).h (G.post K).h (p.post K).h (q.post K).h (link K)
  vertex (K X j) : atV (link K X) j = glue (X.ob j)
  pull {K L : Shape} (r : K.Hom L) (X : Diag L cat) :
    Aligned (link K ((r.pull _).obj X)) ((r.pull _).h.map (link L X))

attribute [instance] Lax.stable

lemma Lax.pre {F : Enh A C} {G : Enh B C} (H : Lax F G)
    {R : DGCat.{0}} {K : Shape} (u : Diag K R) (X : Enh R H.cat) :
    Aligned (H.link K (X.comp u)) (preMap u (H.link _ X)) :=
  (H.pull u.barMap X).trans (preMap_aligned ..).symm

class LaxLaw : Prop where
  lax {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C] (F : Enh A C) (G : Enh B C) :
    Nonempty (Lax F G)

end OAI.NumberTheory.Langlands.DG
