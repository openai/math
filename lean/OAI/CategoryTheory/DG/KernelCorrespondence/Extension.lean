import OAI.CategoryTheory.BigradedDG.Morita.Adjunction
import OAI.CategoryTheory.DG.KernelCorrespondence.Basic
import OAI.CategoryTheory.DG.SegalKernel.BaseChange

/-!
Extension along a change of model corresponds to extension of diagram kernels.
-/

/-! The extension across a link is matched with the extension of kernels. -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory hiding Arrow
open Category

namespace BigradedDG.Morita.RightAdjoint

open DG DG.GrassmannH

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {f : I → J} {G : QuasiFunctor A B f} (d : RightAdjoint G)
  {R S : Morita.Bimodule A C} {T U : Morita.Bimodule B C}

lemma mateLeft_post (v : DerivedHom (d.bimodule ⊚ S) T) (g : DerivedHom T U) :
    d.mateLeft (v ≫ g) = d.mateLeft v ≫ DerivedHom.prepend G.bimodule g := by
  rw [mateLeft_eq, DerivedHom.prepend_comp, mateLeft_eq, assoc]

lemma mateLeft_pre (g : DerivedHom R S) (v : DerivedHom (d.bimodule ⊚ S) T) :
    d.mateLeft (DerivedHom.prepend d.bimodule g ≫ v) = g ≫ d.mateLeft v := by
  apply d.mateLeft.symm.injective
  rw [Equiv.symm_apply_apply, mateLeft_symm_eq, DerivedHom.prepend_comp, assoc,
    ← mateLeft_symm_eq, Equiv.symm_apply_apply]

variable {i : I} {k : K}

lemma sp_mateLeft (v : DerivedHom (d.bimodule ⊚ S) T) (x : S.grassmannH i k) :
    DerivedHom.mapGrassmannH (d.mateLeft v) x =
      G.grassmannMark i ⋈ₕ DerivedHom.mapGrassmannH v (pure (d.generator i) ⋈ₕ x) := by
  rw [QuasiFunctor.grassmannMark_barPairing, barPair, post_pure_left _ (d.generator_gr i)]
  exact Grassmann.ext fun s => d.mateLeft_h v (Grassmann.coeff s x)

lemma sp_mateLeft_iff (u : DerivedHom S (G.bimodule ⊚ T)) (x : S.grassmannH i k)
    (x' : T.grassmannH (f i) k) :
    DerivedHom.mapGrassmannH (d.mateLeft.symm u) (pure (d.generator i) ⋈ₕ x) = x' ↔
      DerivedHom.mapGrassmannH u x = G.grassmannMark i ⋈ₕ x' := by
  rw [← (G.grassmannMark_pull T i k).1.eq_iff, ← d.sp_mateLeft, Equiv.apply_symm_apply]

end BigradedDG.Morita.RightAdjoint

namespace DG

variable {I I' V V' : Type} {D : BigradedDG.Morita.IndexedCategory I}
  {D' : BigradedDG.Morita.IndexedCategory I'}
  {e : V → ℤ} {e' : V' → ℤ} {A : AlgebraDiagram V DG.DGCat} {A' : AlgebraDiagram V' DG.DGCat}
  {X Y : ModuleDiagram A} {X' Y' : ModuleDiagram A'}
  {j : V → V'} {c : AlgebraDiagram.Map j A A'}
  {x : ModuleDiagram.Map c X X'} {y : ModuleDiagram.Map c Y Y'}
  {P Q : SegalKernel Y X} {P' Q' : SegalKernel Y' X'}

namespace KernelCorrespondence.BaseChange

variable {a : KernelCorrespondence D e X Y} {a' : KernelCorrespondence D' e' X' Y'}
  {M N : BigradedDG.Morita.LeftModule D} {M' N' : BigradedDG.Morita.LeftModule D'}
  {k : I → I'} {G : BigradedDG.Morita.QuasiFunctor D D' k}
  (l : KernelCorrespondence.BaseChange a a' G.bimodule x y) (d : BigradedDG.Morita.RightAdjoint G)
  (s : a.Corresponds M P) (s' : a'.Corresponds M' P')

/-- Across corresponds to maps out of the extension. -/
def adjointHomEquiv :
    DerivedHom (d.bimodule ⊚ M) M' ≃ SegalKernel.MapOver y x P P' :=
  d.mateLeft.trans (l.homEquiv s s')

lemma adjointHomEquiv_post (t' : a'.Corresponds N' Q')
    (v : DerivedHom (d.bimodule ⊚ M) M') (g : DerivedHom M' N') :
    l.adjointHomEquiv d s t' (v ≫ g) =
      SegalKernel.post (l.adjointHomEquiv d s s' v) (s'.homEquiv t' g) := by
  unfold adjointHomEquiv
  rw [Equiv.trans_apply, d.mateLeft_post]
  exact l.post s s' t' _ g

lemma adjointHomEquiv_pre (t : a.Corresponds N Q)
    (f : DerivedHom M N) (v : DerivedHom (d.bimodule ⊚ N) M') :
    l.adjointHomEquiv d s s' (DerivedHom.prepend d.bimodule f ≫ v) =
      SegalKernel.pre (s.homEquiv t f) (l.adjointHomEquiv d t s' v) := by
  unfold adjointHomEquiv
  rw [Equiv.trans_apply, d.mateLeft_pre]
  exact l.pre s s' t f _

private lemma bij_iff (t' : a'.Corresponds N' Q') (v : DerivedHom (d.bimodule ⊚ M) M') :
    Function.Bijective (fun g : DerivedHom M' N' => v ≫ g) ↔
      Function.Bijective (fun g : P' ⟶ Q' => SegalKernel.post (l.adjointHomEquiv d s s' v) g) := by
  rw [← Function.Bijective.of_comp_iff' (l.adjointHomEquiv d s t').bijective,
    ← Function.Bijective.of_comp_iff _ (s'.homEquiv t').bijective]
  simp only [Function.comp_def, adjointHomEquiv_post l d s s' t']

lemma adjointHomEquiv_iso (v : DerivedHom (d.bimodule ⊚ M) M') :
    IsIso v ↔ SegalKernel.Corepresents (l.adjointHomEquiv d s s' v) := by
  rw [isIso_iff_coyoneda_map_bijective]
  constructor
  · intro h R
    exact (bij_iff l d s s' (a'.moduleOfKernelIso R) v).mp (h (.of _))
  · intro h R
    exact (bij_iff l d s s' (a'.kernelIso R.obj) v).mpr (h _)

lemma isIso_mateLeft (u : DerivedHom M (G.bimodule ⊚ M'))
    (h : SegalKernel.Corepresents (l.homEquiv s s' u)) :
    IsIso (d.mateLeft.symm u) := by
  rw [adjointHomEquiv_iso l d s s', adjointHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact h

variable (up : a'.Corresponds (d.bimodule ⊚ M) P')

def unitCell : SegalKernel.MapOver y x P P' :=
  l.adjointHomEquiv d s up (𝟙 _)

lemma unitCell_corepresents :
    SegalKernel.Corepresents (l.unitCell d s up) :=
  (adjointHomEquiv_iso l d s up _).mp (by infer_instance)

lemma unitCell_natural (t : a.Corresponds N Q) (vp : a'.Corresponds (d.bimodule ⊚ N) Q')
    (f : DerivedHom M N) :
    SegalKernel.post (l.unitCell d s up) (up.homEquiv vp (DerivedHom.prepend d.bimodule f)) =
      SegalKernel.pre (s.homEquiv t f) (l.unitCell d t vp) := by
  unfold unitCell
  rw [← adjointHomEquiv_post, ← adjointHomEquiv_pre, id_comp, comp_id]

end KernelCorrespondence.BaseChange

namespace SegalKernel.Corepresents

variable {p : MapOver y x P P'} {q : MapOver y x Q Q'}
  (hp : Corepresents p) (hq : Corepresents q)

include hp in
lemma iso {t : MapOver y x P Q'} (ht : Corepresents t) :
    ∃ e : P' ≅ Q', post p e.hom = t := by
  obtain ⟨f, hf : post p _ = _⟩ := (hp Q').2 t
  obtain ⟨g, hg : post t _ = _⟩ := (ht P').2 p
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · refine (hp P').1 ?_
    dsimp only
    rw [post_comp, hf, hg, post_id]
  · refine (ht Q').1 ?_
    dsimp only
    rw [post_comp, hg, hf, post_id]

include hp hq in
lemma bimoduleAt_evalTransfer
    {R' S' : SegalKernel Y' X'} {r : MapOver y x P R'} {s : MapOver y x Q S'}
    (hr : Corepresents r) (hs : Corepresents s)
    (f : P ⟶ Q) {g : P' ⟶ Q'} {k : R' ⟶ S'}
    (hg : post p g = pre f q) (hk : post r k = pre f s)
    (z : VertexString V') :
    IsIso (mapBimodule g z) → IsIso (mapBimodule k z) := by
  obtain ⟨i, hi⟩ := hp.iso hr
  obtain ⟨m, hm⟩ := hq.iso hs
  have sq : i.hom ≫ k = g ≫ m.hom := by
    refine (hp S').1 ?_
    dsimp only
    rw [post_comp, hi, hk, post_comp, hg, exchange, hm]
  unfold mapBimodule
  rw [← isIso_comp_left_iff ((evalBimodule Y' X' z).map i.hom) ((evalBimodule Y' X' z).map k),
    ← Functor.map_comp, sq, Functor.map_comp, isIso_comp_right_iff]
  exact id

end SegalKernel.Corepresents

end DG

namespace DG

variable {V : Type} {A : AlgebraDiagram V DG.DGCat} {X Y X' Y' : ModuleDiagram A}
  {x : ModuleDiagram.Hom X X'} {y : ModuleDiagram.Hom Y Y'}
  {P Q : SegalKernel Y X} {P' Q' : SegalKernel Y' X'}

namespace SegalKernel.Corepresents

/-- Extending preserves frame isos. -/
lemma bimoduleAt
    (hx : X.Segal) (hy : Y.Segal) (hx' : X'.Segal) (hy' : Y'.Segal)
    {p : MapOver y x P P'} {q : MapOver y x Q Q'}
    (hp : Corepresents p) (hq : Corepresents q)
    (f : P ⟶ Q) {g : P' ⟶ Q'} (hg : post p g = pre f q)
    (z : VertexString V) (h : IsIso (mapBimodule f z)) :
    IsIso (mapBimodule g z) :=
  bimoduleAt_evalTransfer
    (extensionUnit_corepresents hy hx hy' hx' y x P)
    (extensionUnit_corepresents hy hx hy' hx' y x Q) hp hq f
    (SegalKernel.post_nat (extensionUnit hy hx hy' hx' y x) f) hg z
    (extend_bimoduleAt_iso hy hx hy' hx' y x f z h)

end SegalKernel.Corepresents

namespace KernelCorrespondence.BaseChange

variable {I I' : Type} {D : BigradedDG.Morita.IndexedCategory I}
  {D' : BigradedDG.Morita.IndexedCategory I'} {e e' : V → ℤ}
  {a : KernelCorrespondence D e X Y} {a' : KernelCorrespondence D' e' X' Y'}
  {M N : BigradedDG.Morita.LeftModule D} {k : I → I'} {G : BigradedDG.Morita.QuasiFunctor D D' k}

/-- Locality for frames carries through exchanges. -/
lemma isIso_eval_prepend
    (l : KernelCorrespondence.BaseChange a a' G.bimodule x y) (d : BigradedDG.Morita.RightAdjoint G)
    (hx : X.Segal) (hy : Y.Segal) (hx' : X'.Segal) (hy' : Y'.Segal)
    (s : a.Corresponds M P) (t : a.Corresponds N Q)
    (s' : a'.Corresponds (d.bimodule ⊚ M) P') (t' : a'.Corresponds (d.bimodule ⊚ N) Q')
    (f : DerivedHom M N) (z : VertexString V) :
    IsIso (SegalKernel.mapBimodule (s.homEquiv t f) z) →
      IsIso (SegalKernel.mapBimodule (s'.homEquiv t' (DerivedHom.prepend d.bimodule f)) z) :=
  SegalKernel.Corepresents.bimoduleAt hx hy hx' hy'
    (l.unitCell_corepresents d s s') (l.unitCell_corepresents d t t')
    (s.homEquiv t f) (l.unitCell_natural d s s' t t' f) z

end KernelCorrespondence.BaseChange
end DG

end

end OAI.CategoryTheory
