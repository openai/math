module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cotangent
public import OAI.NumberTheory.Langlands.AG.PaneSES
public import OAI.NumberTheory.Langlands.AG.EQC.BShort
public import OAI.NumberTheory.Langlands.AG.EQCPic

/-!
# Expand a cotangent coefficient into an endomorphism

This is the input for slope control: any coefficient nonzero at a point
also appears through a nonzero endomorphism of the whole panel bundle,
with the same twist.
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.EQC

open CategoryTheory.Limits
open scoped TensorProduct

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {A : CommAlgCat.{0} k} {x : X A}

variable {M V N L : EQC G}

local notation "ev" => (QC.ev x)

lemma exists_expand {i : M ⟶ V} {p : V ⟶ N} (h : BShort i p)
    {Q : EQC G} (e : Q ≅ (dual ⟨M, h.left⟩).tensor N)
    (hl : L.val.IsBundle) (q : Q ⟶ L) (hq : q.hom.appL x ≠ 0) :
    ∃ g : V ⟶ V.tensor L, g.hom.appL x ≠ 0 := by
  let E : Bund G := ⟨M, h.left⟩
  let a : N.tensor (dual E) ≅ Q := tensorComm .. ≪≫ e.symm
  let b : M.tensor L ≅ homObj E.dual L :=
    tensorIso (bidualIso E) (.refl _) ≪≫ dualTensorIso E.dual L
  let c : N ⟶ homObj E.dual L := curry E.dual (a.hom ≫ q)
  refine ⟨p ≫ c ≫ b.inv ≫ tensorHom i (𝟙 L), fun z => ?_⟩
  let F := forget G ⋙ ev
  let d := tensorHom i (𝟙 L)
  have : Epi (F.map p) := (h.hom.ev x).epi_g
  have : Mono (F.map d) := ((h.tensor hl).hom.ev x).mono_f
  have cc : F.map c = 0 := by
    rw [← cancel_epi (F.map p), ← cancel_mono (F.map b.inv ≫ F.map d)]
    rw [Category.assoc, comp_zero, zero_comp]
    exact ModuleCat.hom_ext z
  have z' : F.map (a.hom ≫ q) = 0 := by
    have u : (a.hom ≫ q).hom.appL x = 0 := by
      apply TensorProduct.ext
      ext u v
      change QC.happ (c.hom.appL x u) v = 0
      have : c.hom.appL x = 0 := congrArg ModuleCat.Hom.hom cc
      rw [this]
      rfl
    exact ModuleCat.hom_ext u
  apply hq
  have : F.map q = 0 := by
    rw [← cancel_epi (F.map a.hom), ← F.map_comp, z', comp_zero]
  exact congrArg ModuleCat.Hom.hom this

end OAI.NumberTheory.Langlands.AG.EQC

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG

lemma expand_cotangent {R : Roster} (S : Shape R) (j : S.Panel)
    {X : Space R.k} {G : GD X} {f} (u : GD.Map G (S.gd 1) f)
    {A} {x : X A} {L : ELine G}
    (q : (EQC.pull u).obj (S.cotangent j).eqc ⟶ L.sheaf) (hq : q.hom.appL x ≠ 0) :
    let V := (EQC.pull u).obj (S.activePane j).dst.eqc
    ∃ g : V ⟶ V.tensor L.sheaf, g.hom.appL x ≠ 0 :=
  let P := S.activePane j
  have h : EQC.BShort P.highDst P.dstLow := P.dst_bshort
  EQC.exists_expand (h.pull u) ((EQC.pull u).mapIso (S.cotangentIso j)) L.isLine.isBundle q hq

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
