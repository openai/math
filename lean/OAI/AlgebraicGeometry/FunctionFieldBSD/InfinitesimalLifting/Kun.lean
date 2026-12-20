module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.OCoh
public import OAI.NumberTheory.Transcendence.Geo.Cx.Kunneth
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Global
import OAI.NumberTheory.Transcendence.Geo.Betti.Kunneth
import OAI.NumberTheory.Transcendence.Geo.QC.CohBC
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
import OAI.NumberTheory.Transcendence.Geo.Topos.ProductShape
import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen

/-! # Künneth for structure sheaf cohomology

Mayer–Vietoris induction in the first factor, as for Betti in
OAI.NumberTheory.Transcendence.Geo.Betti.Kunneth. The case of an affine first factor
is the flat base change theorem.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory Limits Function
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme

variable {k : Type} [Field k] {X Y Z : Scheme.{0}}

abbrev OKunneth (f : X ⟶ Sp k) (g : Y ⟶ Sp k) (h : Z ⟶ Sp k)
    (p : Z ⟶ X) (q : Z ⟶ Y) : Prop :=
  letI := f.osc
  letI := g.osc
  letI := h.osc
  (ocross p q).Kunneth k

namespace OKunneth

variable {f : X ⟶ Sp k} {g : Y ⟶ Sp k} {h : Z ⟶ Sp k}
  {p : Z ⟶ X} {q : Z ⟶ Y}

private lemma affine_left [IsAffine X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (pb : IsPullback p q f g) (w : p ≫ f = h) :
    OKunneth f g h p q := by
  let := f.osc
  let := g.osc
  let := h.osc
  have pair := ocross_bilinear w (pb.w.symm.trans w)
  have van : ∀ i, i ≠ 0 → Subsingleton (X.org.H i) :=
    fun _ hi => X.𝒪.vb_self.fp.qc.acyclic.subsingleton hi
  apply (Cx.Pairing.kunneth_iff_concentrated_left pair van).mpr
  intro i j e
  obtain rfl : i = j := by simpa using e
  let := f.spSections.toAlgebra
  let a : X.𝒪.Sections ≃ₗ[k] X.OH 0 := X.𝒪.self.hZeroLinear f.spSections
  let := (p ≫ X.toSpSections).osc
  have pb' : IsPullback q (p ≫ X.toSpSections) g (Sp.map f.spSections) := by
    have iso : IsPullback X.toSpSections f (Sp.map f.spSections) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, f.factor_toSpSections]⟩
    simpa using (pb.paste_horiz iso).flip
  have bc : IsBC (algebraMap k X.𝒪.Sections) (q.pullO i) :=
    (QC.flatBC pb' (by exact (inferInstance : Module.Flat k X.𝒪.Sections))).module
      q.map𝒪.toMod Y.𝒪.vb_self.fp.qc q.map𝒪.isBC_toMod _
  let b := TensorProduct.congr a (LinearEquiv.refl k (Y.OH i))
  apply (Bijective.of_comp_iff _ b.bijective).mp
  convert bc.equiv.bijective using 1
  funext z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [Function.comp_apply,map_add] at hx hy ⊢
    rw [hx,hy]
  | tmul x y =>
    rw [Function.comp_apply,bc.equiv_tmul]
    unfold b
    rw [TensorProduct.congr_tmul,LinearEquiv.refl_apply,Cx.Pairing.kunnethPiece_tmul,
        ocross_H]
    rw [show a x = X.𝒪.self.hZero x from rfl,p.pullO_hZero]
    rw [← ModSh.scalar_cup (p ≫ X.toSpSections).spSections x]
    rw [Hom.comp_spSections,toSpSections_spSections,RingHom.comp_id]

private lemma data_bijective (i : X ⟶ Y) [IsOpenImmersion i] (x) (n) :
    Bijective (i.oarrow.dataMap x n) := by
  have := TopSite.LocalSlice.assemblyStep.{0,0}
  refine TopSite.LocalSlice.dataMap _ i.isOpenEmbedding.isLocalHomeomorph
    (fun z m => ?_) x n
  have b : Bijective (i.map𝒪.toMod.arrow.app z) := i.bijective_mapOs z
  exact ⟨Cx.single.map_f_injective _ _ _ b.1, Cx.single.map_f_surjective _ _ _ b.2⟩

private lemma cart_sup (U V : X.Opens) :
    Cx.IsCart
      (X.homOfLE (le_sup_left (a := U) (b := V))).opull
      (X.homOfLE le_sup_right).opull
      (X.homOfLE inf_le_left).opull (X.homOfLE inf_le_right).opull := by
  let i := X.homOfLE (le_sup_left (a := U) (b := V))
  let j := X.homOfLE (le_sup_right (a := U) (b := V))
  let a := X.homOfLE (inf_le_left (a := U) (b := V))
  let b := X.homOfLE (inf_le_right (a := U) (b := V))
  have sq : a ≫ i = b ≫ j := by simp [a,b,i,j]
  have e : Excises a b i j := by
    refine ⟨fun x => congrArg (fun f => f x) sq, i.isOpenEmbedding.injective, b.isOpenEmbedding.injective, ?_, ?_⟩
    · rintro ⟨x,hx⟩ ⟨y,hy⟩ h
      obtain rfl : x = y := by simpa [i,j] using congrArg Subtype.val h
      refine ⟨⟨x,hx,hy⟩,?_,?_⟩ <;> apply Subtype.ext <;> simp [a,b]
    · rintro ⟨x,hx⟩ h
      have hv := Or.resolve_left hx (fun hu => h ⟨⟨x,hu⟩,by apply Subtype.ext; simp [i]⟩)
      have hj : j ⟨x,hv⟩ = ⟨x,hx⟩ := by apply Subtype.ext; simp [j]
      exact ⟨⟨x,hv⟩,hj, fun _ h => j.isOpenEmbedding.injective (h.trans hj.symm)⟩
  have comm : a.oarrow.comp i.oarrow = b.oarrow.comp j.oarrow := by
    rw [← Hom.oarrow_comp, ← Hom.oarrow_comp, sq]
  exact .of_shortExact (CxSh.Arrow.shortExact_rg comm e (data_bijective i)
    (fun x _ => data_bijective j x) (data_bijective b))

private lemma linear_res (f : X ⟶ Sp k) {U V : X.Opens} (l : U ≤ V) :
    letI := (V.ι ≫ f).osc
    letI := (U.ι ≫ f).osc
    (X.homOfLE l).opull.Linear k :=
  Hom.opull_linear (by simp)

private lemma maps_res (p : Z ⟶ X) (q : Z ⟶ Y) {U V : X.Opens} (l : U ≤ V) :
    (ocross (p ∣_ V) ((p ⁻¹ᵁ V).ι ≫ q)).Maps
      (ocross (p ∣_ U) ((p ⁻¹ᵁ U).ι ≫ q)) (X.homOfLE l).opull (.id _)
      (Z.homOfLE (p.preimage_mono l)).opull :=
  ocross_maps_left (by rw [← cancel_mono V.ι]; simp) (by simp)

private abbrev On (f : X ⟶ Sp k) (g : Y ⟶ Sp k) (h : Z ⟶ Sp k)
    (p : Z ⟶ X) (q : Z ⟶ Y) (U : X.Opens) : Prop :=
  OKunneth (U.ι ≫ f) g ((p ⁻¹ᵁ U).ι ≫ h) (p ∣_ U) ((p ⁻¹ᵁ U).ι ≫ q)

variable (pb : IsPullback p q f g) (w : p ≫ f = h)

include w in
private lemma fac (U : X.Opens) :
    p ∣_ U ≫ U.ι ≫ f = (p ⁻¹ᵁ U).ι ≫ h := by simp [w]

include pb w

private lemma sup (U V : X.Opens)
    (a : On f g h p q U) (b : On f g h p q V) (c : On f g h p q (U ⊓ V)) :
    On f g h p q (U ⊔ V) := by
  let (W : X.Opens) := (W.ι ≫ f).osc
  let (W : Z.Opens) := (W.ι ≫ h).osc
  let := g.osc
  have u : ((p ⁻¹ᵁ (U ⊔ V)).ι ≫ q) ≫ g = _ :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pb.w.symm.trans w))
  exact (cart_sup U V).kunnethLeft (cart_sup (p ⁻¹ᵁ U) (p ⁻¹ᵁ V)) (fun _ => inferInstance)
    (ocross_bilinear (fac w (U ⊔ V)) u) a b c
    (maps_res _ _ _) (maps_res _ _ _) (maps_res _ _ _) (maps_res _ _ _)
    (linear_res f _) (linear_res f _) (linear_res f _) (linear_res f _)
    (linear_res h _) (linear_res h _)

theorem qcqs [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y] :
    OKunneth f g h p q := by
  have kun : On f g h p q ⊤ := QC.mv_binary _ isCompact_univ isQuasiSeparated_univ
    (fun U _ hu => by
      have : IsAffine U := hu
      exact affine_left ((isPullback_morphismRestrict _ _).paste_vert pb) (fac w U))
    (sup pb w)
  let U : X.Opens := ⊤
  let := f.osc
  let := g.osc
  let := h.osc
  let := (U.ι ≫ f).osc
  let := ((p ⁻¹ᵁ U).ι ≫ h).osc
  have : IsIso U.ι := (inferInstance : IsIso X.topIso.hom)
  have : IsIso (p ⁻¹ᵁ U).ι := (inferInstance : IsIso Z.topIso.hom)
  have m := ocross_maps_left (morphismRestrict_ι p U).symm (q := q) rfl
  exact (m.kunneth_iff (ocross_bilinear w (pb.w.symm.trans w)) kun.bilinear
    (Hom.opull_linear rfl) Cx.Hom.linear_id U.ι.opull_qiso Cx.Hom.qiso_id
    (p ⁻¹ᵁ U).ι.opull_qiso).mpr kun

end OKunneth

end AlgebraicGeometry.Scheme
