module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Recognize
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Reader.ReadProbe

/-!
If a category is given Glass satisfying Probe, then the intrinsic class
Recognized of objects of the category is exactly the essential image
of Glass's functor from affines.

Take any silent f : X → Y and envelopes a,b. The induced affine
arrow i must be iso: take roof over parameter P of Probe; choose
one pointed branch with further refinement U. A map X×P → Q to
the pointed projective of Probe then also tells us Y×U → Q, by
invertible lifting after restricting on the branch. Since a,b
are envelopes we may reinterpret this as a map on maps into
tensor products of algebras, so Reader applies and i is iso.

Conversely a itself is silent: it suffices to test on pointed
branches of "peel" roofs, which are themselves affine; by
projectivity all Buttons retract from such, thus it suffices to
check Orth with parameters and targets both affine, as given.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function Limits Opposite

variable {C : Type 2} [Category.{1} C] {X Y X' Y' Z : C}

namespace Orth
variable {f : X ⟶ Y}

lemma iso (f : X ⟶ Y) [IsIso f] (Z : C) : Orth f Z := by
  constructor
  · exact fun _ _ h => (cancel_epi f).mp h
  · exact fun g => ⟨inv f ≫ g, IsIso.hom_inv_id_assoc ..⟩

lemma comp_iff {g : Y ⟶ Y'} (h : Orth g Z) : Orth (f ≫ g) Z ↔ Orth f Z := by
  unfold Orth
  simp_rw [Category.assoc]
  exact Bijective.of_comp_iff (f ≫ ·) h

lemma comp {g : Y ⟶ Y'} (h : Orth f Z) (k : Orth g Z) : Orth (f ≫ g) Z :=
  k.comp_iff.mpr h

lemma retract (h : Orth f Z) (i : X' ⟶ Z) (r : Z ⟶ X') (hr : i ≫ r = 𝟙 _) : Orth f X' := by
  constructor
  · intro a b e
    change f ≫ a = f ≫ b at e
    have h' : a ≫ i = b ≫ i := h.1 (by simpa using congrArg (· ≫ i) e)
    simpa [hr] using congrArg (· ≫ r) h'
  · intro a
    obtain ⟨b,hb⟩ := h.2 (a ≫ i)
    refine ⟨b ≫ r, ?_⟩
    change f ≫ b = _ at hb
    simpa [hr] using congrArg (· ≫ r) hb

end Orth

lemma Tight.iso (h : Tight X) (e : X ≅ Y) : Tight Y := by
  intro r
  let r' : Roof X := ⟨r.I,r.obj,(fun i => r.p i ≫ e.inv), fun {_ _ _} h =>
    (cancel_epi e.inv).mp (r.ext fun i => by simpa using h i)⟩
  obtain ⟨s,hs⟩ := h r'
  refine ⟨s,fun {_ _ _} hu => (cancel_epi e.hom).mp (hs fun i hi => ?_)⟩
  simpa [r'] using hu i hi

variable {k : Type} [Field k]
variable [HasBinaryProducts C]

lemma Recognized.iso (h : Recognized X) (e : X ≅ Y) : Recognized Y :=
  ⟨h.1.iso e, fun f hf => (h.2 f hf).retract _ _ e.inv_hom_id⟩

namespace Glass
variable {F : Aff k ⥤ C} (h : Glass F)
include h

lemma orth_button {f : X ⟶ Y} (ho : ∀ Q, Orth f (F.obj Q)) (hb : Button Z) : Orth f Z := by
  obtain ⟨r,ha⟩ := h.peel Z
  obtain ⟨i,u,hu⟩ := hb.2 r (𝟙 _)
  obtain ⟨Q,⟨e⟩⟩ := ha i (fun A => (hb.1 A).map (· ≫ u))
  exact ((ho Q).retract _ _ e.inv_hom_id).retract _ _ hu

variable {S T : Aff k} {a : X ⟶ F.obj S} {b : Y ⟶ F.obj T}

lemma silent (ha : Envelope F a) (hx : Tight X) : Silent a := by
  refine ⟨hx, h.tight _, fun P => ?_⟩
  obtain ⟨r,hp⟩ := h.peel P

  refine ⟨r, fun i hi Z hb => h.orth_button (fun Q => ?_) hb⟩
  obtain ⟨T,⟨e⟩⟩ := hp i hi
  simpa using ((Orth.iso (Limits.prod.map (𝟙 X) e.inv) _).comp (ha.prod T Q)).comp
    (Orth.iso (Limits.prod.map (𝟙 _) e.hom) _)

lemma affine_of_recognized (hX : Recognized X) : F.essImage X := by
  obtain ⟨S,a,ha⟩ := h.envelope X hX.1
  obtain ⟨u,hu⟩ := (hX.2 _ (h.silent ha hX.1)).2 (𝟙 X)
  change a ≫ u = _ at hu
  refine ⟨S,⟨u,a,(ha.plain S).1 ?_,hu⟩⟩
  dsimp only
  rw [← Category.assoc,hu,Category.id_comp,Category.comp_id]

open scoped TensorProduct
open Classical

def box (A P : Aff k) : F.obj A ⨯ F.obj P ≅ F.obj (Box.prod A P) :=
  (@asIso _ _ _ _ _ (h.prod A P)).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma box_nat {A P B U} (i : A ⟶ B) (j : P ⟶ U) :
    (h.box A P).hom ≫ F.map (Box.map i j) =
      Limits.prod.map (F.map i) (F.map j) ≫ (h.box B U).hom := by
  have h₁ : Box.map i j ≫ Box.fst = Box.fst ≫ i := by
    apply Quiver.Hom.unop_inj
    ext x
    change Algebra.TensorProduct.map _ _ (_ ⊗ₜ[k] 1) = _
    rw [Algebra.TensorProduct.map_tmul,map_one]
    rfl
  have h₂ : Box.map i j ≫ Box.snd = Box.snd ≫ j := by
    apply Quiver.Hom.unop_inj
    ext x
    change Algebra.TensorProduct.map _ _ (1 ⊗ₜ[k] _) = _
    rw [Algebra.TensorProduct.map_tmul,map_one]
    rfl
  unfold box; simp only [Iso.symm_hom]; rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq]
  dsimp
  apply Limits.prod.hom_ext <;>
    simp only [Category.assoc, Limits.prod.lift_fst, Limits.prod.lift_snd,
      Limits.prod.map_fst, Limits.prod.map_snd, Limits.prod.lift_fst_assoc,
      Limits.prod.lift_snd_assoc, ← F.map_comp, h₁, h₂]

def send (a : X ⟶ F.obj S) {P Q : Aff k}
    (m : Q.unop →ₐ[k] (S.unop ⊗[k] P.unop)) : X ⨯ F.obj P ⟶ F.obj Q :=
  Limits.prod.map a (𝟙 _) ≫ (h.box S P).hom ≫ F.map (CommAlgCat.ofHom m).op

lemma send_bijective (ha : Envelope F a) (P Q) :
    Bijective (h.send a (P := P) (Q := Q)) := by
  let i : (Q.unop →ₐ[k] (S.unop ⊗[k] P.unop)) → (Box.prod S P ⟶ Q) :=
    fun m => (CommAlgCat.ofHom m).op
  have hi : Bijective i :=
    Function.bijective_iff_has_inverse.mpr ⟨coeff, fun _ => rfl, fun _ => rfl⟩
  exact Function.Bijective.comp (ha.prod P Q)
    (Function.Bijective.comp (Orth.iso (h.box S P).hom _) (h.ff.comp hi))

variable {Q P U : Aff k}

lemma natural {f : X ⟶ Y} {i : S ⟶ T} (he : f ≫ b = a ≫ F.map i)
    (j : U ⟶ P) (m : Q.unop →ₐ[k] (T.unop ⊗[k] P.unop)) :
    h.send a ((Algebra.TensorProduct.map (coeff i) (coeff j)).comp m) =
      Limits.prod.map f (F.map j) ≫ h.send b m := by
  unfold send
  rw [show ((CommAlgCat.ofHom ((Algebra.TensorProduct.map (coeff i) (coeff j)).comp m)).op :
    Box.prod S U ⟶ Q) = Box.map i j ≫ (CommAlgCat.ofHom m).op from rfl]
  rw [F.map_comp, ← Category.assoc (h.box ..).hom, box_nat]
  simp [he]

lemma nat_left {f : X ⟶ Y} {i : S ⟶ T} (he : f ≫ b = a ≫ F.map i)
    (m : Q.unop →ₐ[k] (T.unop ⊗[k] P.unop)) :
    h.send a ((Algebra.TensorProduct.map (coeff i) (.id k P.unop)).comp m) =
      Limits.prod.map f (𝟙 _) ≫ h.send b m := by
  rw [← F.map_id]
  exact h.natural he (𝟙 P) m

lemma nat_right (a : X ⟶ F.obj S) (j : U ⟶ P) (m : Q.unop →ₐ[k] (S.unop ⊗[k] P.unop)) :
    h.send a ((Algebra.TensorProduct.map (.id k S.unop) (coeff j)).comp m) =
      Limits.prod.map (𝟙 _) (F.map j) ≫ h.send a m :=
  h.natural (i := 𝟙 S) (by simp) j m

lemma bijective (hp : Probe k) {f : X ⟶ Y} (hf : Silent f)
    (ha : Envelope F a) (hb : Envelope F b) {i : S ⟶ T}
    (he : f ≫ b = a ≫ F.map i) :
    Bijective (coeff i) := by
  obtain ⟨Q,P,hQ,hr,hP,_,_,hne,hm⟩ := hp
  obtain ⟨r,hg⟩ := hf.2.2 (F.obj P)
  obtain ⟨l,hl,U,j,hj,v,hv⟩ := h.refineRoof P hP r
  have ho := hg l hl _ (h.button Q hQ hr)

  -- lift the map along f after changing parameter from P to the roof test
  choose g hg' using fun (m : Q.unop →ₐ[k] (S.unop ⊗[k] P.unop)) =>
    ho.2 (Limits.prod.map (𝟙 X) (r.p l) ≫ h.send a m)
  dsimp only at hg'

  -- further change parameter to U; this gives the reader's return diagonal
  choose t ht using fun m =>
    (h.send_bijective hb U Q).surjective (Limits.prod.map (𝟙 Y) v ≫ g m)

  refine Reader.bijective hm hne _ _ hj t (fun m => ?_) (fun m => ?_)
  · let m' := (Algebra.TensorProduct.map (coeff i) (.id k P.unop)).comp m
    have hz : g m' = Limits.prod.map (𝟙 Y) (r.p l) ≫ h.send b m := by
      apply ho.1
      dsimp only [m']
      rw [hg',h.nat_left he]
      simp
    apply (h.send_bijective hb U Q).injective
    rw [ht,hz,h.nat_right]
    simp [hv]
  · apply (h.send_bijective ha U Q).injective
    rw [h.nat_left he,h.nat_right,ht]
    calc
      _ = Limits.prod.map (𝟙 _) v ≫ Limits.prod.map f (𝟙 _) ≫ g m := by simp
      _ = _ := by rw [hg']; simp [hv]

lemma recognized (hp : Probe k) (P) : Recognized (F.obj P) := by
  refine ⟨h.tight _, ?_⟩
  intro X Y f hf
  obtain ⟨S,a,ha⟩ := h.envelope X hf.1
  obtain ⟨T,b,hb⟩ := h.envelope Y hf.2.1
  obtain ⟨u,hu⟩ := (ha.plain T).2 (f ≫ b)
  obtain ⟨i,rfl⟩ := h.ff.2 u
  have : IsIso i.unop := (CommAlgCat.isoMk (AlgEquiv.ofBijective (coeff i)
    (h.bijective hp hf ha hb hu.symm))).isIso_hom
  have : IsIso i := inferInstanceAs (IsIso i.unop.op)
  apply (hb.plain P).comp_iff.mp
  change a ≫ F.map i = _ at hu
  rw [← hu]
  exact (ha.plain P).comp (.iso ..)

theorem see (hp : Probe k) (X : C) : F.essImage X ↔ Recognized X :=
  ⟨fun ⟨_,⟨e⟩⟩ => (h.recognized hp _).iso e, h.affine_of_recognized⟩

end Glass
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
