module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LatForm
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Index
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Small


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}} [P.Saturated]

open scoped ZeroObject

namespace IsForm

open ComposableArrows

omit [P.Saturated] in
private lemma mono₁ {X Y : ComposableArrows P.RAb 1} (f : X ⟶ Y)
    (h : Mono (f.app 0)) (h' : Mono (f.app 1)) : Mono f :=
  (NatTrans.mono_iff_mono_app f).mpr (by
    rintro ⟨_ | _ | _, h⟩
    · exact ‹Mono (f.app 0)›
    · exact h'
    · omega)

omit [P.Saturated] in
private lemma epi₁ {X Y : ComposableArrows P.RAb 1} (f : X ⟶ Y)
    (h : Epi (f.app 0)) (h' : Epi (f.app 1)) : Epi f :=
  (NatTrans.epi_iff_epi_app f).mpr (by
    rintro ⟨_ | _ | _, h⟩
    · exact ‹Epi (f.app 0)›
    · exact h'
    · omega)

variable {A B C D E F : P.RAb}

/-- A componentwise kernel belongs to the forms. -/
lemma of_kernel_pair (x : A ⟶ B) {y : C ⟶ D} {z : E ⟶ F}
    (hy : IsForm y) (hz : IsForm z)
    (a : A ⟶ C) (b : B ⟶ D) (c : C ⟶ E) (d : D ⟶ F) [Mono a] [Mono b]
    (w : x ≫ b = a ≫ y) (w' : y ≫ d = c ≫ z)
    (e : ExactPair a c) (e' : ExactPair b d) : IsForm x := by
  let f : mk₁ x ⟶ mk₁ y := homMk₁ a b w
  let g : mk₁ y ⟶ mk₁ z := homMk₁ c d w'
  have : Mono f := mono₁ f (show Mono a by infer_instance) (show Mono b by infer_instance)
  have ex : ExactPair f g := .of_app (by
    rintro ⟨_ | _ | _, h⟩
    · exact e
    · exact e'
    · omega)
  exact (formProp P).prop_of_isLimit_kernelFork ex.isKernel hy hz

lemma of_factorization {x : A ⟶ B} (y : C ⟶ D) {z : E ⟶ F}
    (hx : IsForm x) (hz : IsForm z)
    (a : A ⟶ C) (b : B ⟶ D) (c : C ⟶ E) (d : D ⟶ F)
    [Epi a] [Epi b] [Mono c] [Mono d]
    (w : x ≫ b = a ≫ y) (w' : y ≫ d = c ≫ z) : IsForm y := by
  let f : mk₁ x ⟶ mk₁ y := homMk₁ a b w
  let g : mk₁ y ⟶ mk₁ z := homMk₁ c d w'
  have : Mono g := mono₁ g (show Mono c by infer_instance) (show Mono d by infer_instance)
  have : Epi f := epi₁ f (show Epi a by infer_instance) (show Epi b by infer_instance)
  have ex : ExactPair g (cokernel.π (f ≫ g)) :=
    (exactPair_epi_comp_iff f).mp (.cokernel (f ≫ g))
  exact (formProp P).prop_of_isLimit_kernelFork ex.isKernel hz
    ((formProp P).prop_cokernel _ hx hz)

/-- A componentwise cokernel belongs to the forms. -/
lemma of_cokernel_pair {x : A ⟶ B} {y : C ⟶ D} (z : E ⟶ F)
    (hx : IsForm x) (hy : IsForm y)
    (a : A ⟶ C) (b : B ⟶ D) (c : C ⟶ E) (d : D ⟶ F) [Epi c] [Epi d]
    (w : x ≫ b = a ≫ y) (w' : y ≫ d = c ≫ z)
    (e : ExactPair a c) (e' : ExactPair b d) : IsForm z := by
  let f : mk₁ x ⟶ mk₁ y := homMk₁ a b w
  let g : mk₁ y ⟶ mk₁ z := homMk₁ c d w'
  have : Epi g := epi₁ g (show Epi c by infer_instance) (show Epi d by infer_instance)
  have ex : ExactPair f g := .of_app (by
    rintro ⟨_ | _ | _, h⟩
    · exact e
    · exact e'
    · omega)
  exact (formProp P).prop_of_isColimit_cokernelCofork ex.isCokernel hx hy

-- A finite sheaf as a form with zero target.
omit [P.Saturated] in
lemma finite {X : P.RAb} (h : LCFinite X) : IsForm (0 : X ⟶ 0) := by
  exact LCFinite.isForm h

lemma of_mono_finite {y : C ⟶ D} (hy : IsForm y) (a : A ⟶ C) [Mono a]
    (h : LCFinite (cokernel a)) : IsForm (a ≫ y) :=
  of_kernel_pair _ hy (finite h) a (𝟙 D) (cokernel.π a) 0
    (Category.comp_id _) (by simp)
    (.cokernel _) ⟨by simp, (ShortComplex.exact_iff_epi _ rfl).mpr
      (show Epi (𝟙 D) by infer_instance)⟩

end IsForm

omit [P.Saturated] in
lemma entropy_coker {A B : P.RAb} (f : A ⟶ B) :
    (cokernel f).entropy = h ⊤ (Part.image ⊤ f) := by
  have e : imageSubobject f = kernelSubobject (cokernel.π f) :=
    (ShortComplex.exact_iff_image_eq_kernel _).mp (ExactPair.cokernel f).exact
  rw [← Subobject.part_image, e, Subobject.part_kernel, ← h_image, Part.image_top]
  rfl

namespace Lat.Hom

variable {X Y : Lat P} (f : X ⟶ Y)

section
omit [P.Saturated]
lemma image_left :
    Part.image ⊤ f.left = (Y.L.preimage f.arch.hom).preimage X.incl := by
  refine le_antisymm ((Part.image_le_iff_le_preimage ..).mpr ?_) ?_
  · exact fun {_} z _ => (f.exists_left_iff _).mp ⟨z, rfl⟩
  · intro U x hx
    obtain ⟨z, rfl⟩ := (f.exists_left_iff _).mpr hx
    exact Part.mem_image _ (Part.top_apply _)

lemma entropy_coker_left : (cokernel f.left).entropy = f.denom := by
  rw [entropy_coker, image_left, ← h_image]
  rfl

lemma finite_coker_left : LCFinite (cokernel f.left) :=
  show _ ≠ ⊤ by rw [entropy_coker_left]; exact denom_ne_top _

lemma generic_coker_left : IsZero (Frac.obj none (cokernel f.left)) := by
  rw [IsZero.iff_id_eq_zero]
  have loc := Frac.isLocal_obj none (cokernel f.left)
  apply Frac.hom_ext loc
  rw [Category.comp_id, comp_zero, ← cancel_epi (cokernel.π f.left), comp_zero]
  let g := cokernel.π f.left ≫ Frac.ι none _
  have eg : f.left ≫ g = 0 := by simp [g]
  ext U x
  change g x = 0
  apply (Frac.obj none (cokernel f.left)).sheaf.sep
  refine (QL_iff.mp (show Y.QL (f.arch.hom (X.incl x)) from f.rational.maps (incl_mem x))).mono ?_
  rintro V a ⟨n, hn, h⟩
  have : IsIso (n • 𝟙 (Frac.obj none (cokernel f.left))) :=
    (Frac.isLocal_none_iff _).mp loc n hn
  obtain ⟨z, hz⟩ := (f.exists_left_iff (n • X.disc.res a x)).mpr (by simpa using h)
  apply injective (n • 𝟙 (Frac.obj none (cokernel f.left)))
  simp only [PreAb.Hom.natural]
  simpa [hz] using congr_apply eg z

lemma isIso_generic_left : IsIso ((Frac.functor none).map f.left) := by
  have ex := (ExactPair.cokernel f.left).map (Frac.functor none)
  have : Epi ((Frac.functor none).map f.left) :=
    (ex.sc.exact_iff_epi (f.generic_coker_left.eq_of_tgt ..)).mp ex.exact
  exact isIso_of_mono_of_epi _

end

/-- Graph lattice: same real object as `X`, lattice restricted to the
domain of integrality of `f`. -/
@[instance_reducible]
def domLat : Lat P where
  arch := X.arch
  disc := f.Dom
  incl := f.left ≫ X.incl
  isLatticeMap := ⟨X.isForm.of_mono_finite _ f.finite_coker_left, inferInstance⟩

@[simp] lemma domLat_arch : f.domLat.arch = X.arch := rfl
@[simp] lemma domLat_disc : f.domLat.disc = f.Dom := rfl
@[simp] lemma domLat_incl : f.domLat.incl = f.left ≫ X.incl := rfl

def domLeft : f.domLat ⟶ X := ofDisc _ _ (𝟙 X.arch) f.left (by simp)
def domRight : f.domLat ⟶ Y := ofDisc _ _ f.arch f.right (by simp)

@[simp] lemma integral_domLeft : f.domLeft.Integral := integral_ofDisc ..
@[simp] lemma integral_domRight : f.domRight.Integral := integral_ofDisc ..

@[simp] lemma domLeft_arch : f.domLeft.arch = 𝟙 X.arch := rfl
@[simp] lemma domRight_arch : f.domRight.arch = f.arch := rfl

@[simp] lemma domLeft_disc : f.domLeft.disc f.integral_domLeft = f.left := ofDisc_disc ..
@[simp] lemma domRight_disc : f.domRight.disc f.integral_domRight = f.right := ofDisc_disc ..

@[reassoc] lemma domLeft_comp : f.domLeft ≫ f = f.domRight := by
  apply hom_ext; simp

open QForm

lemma isIso_domLeft_homQ : IsIso (Form.homQ (f.domLeft.form f.integral_domLeft)) := by
  simp only [QForm.isIso_iff, genericMap_homQ, form_srcMap, domLeft_disc]
  exact f.isIso_generic_left

lemma exists_homQ : ∃ g : X.toQ ⟶ Y.toQ, archMap g = f.arch.hom := by
  have := f.isIso_domLeft_homQ
  refine ⟨inv (Form.homQ (f.domLeft.form f.integral_domLeft)) ≫
    Form.homQ (f.domRight.form f.integral_domRight), ?_⟩
  simp only [archMap_comp, archMap_inv, archMap_homQ, form_tgtMap, domLeft_arch,
    Ban.id_hom, domRight_arch]
  change inv (𝟙 X.arch.obj) ≫ f.arch.hom = f.arch.hom
  simp

end Lat.Hom

namespace Lat

open QForm

variable (X Y : Lat P)

omit [P.Saturated] in
/-- Bounding the denominator via an integral roof. -/
lemma D_bound (f : X.arch ⟶ Y.arch) {L : Form P} (s : L ⟶ X.form)
    (g : L ⟶ Y.form) (e : Form.tgtMap s ≫ f.hom = Form.tgtMap g) :
    D X Y f ≤ (cokernel (Form.srcMap s)).entropy := by
  rw [entropy_coker, D, Lat.L, h_image]
  apply h_mono le_rfl
  rw [Part.image_le_iff_le_preimage]
  have he : Form.srcMap s ≫ X.incl ≫ f.hom = Form.srcMap g ≫ Y.incl := by
    erw [← Form.comm_assoc, e, Form.comm]; rfl
  intro U x _
  change Y.L ((Form.srcMap s ≫ X.incl ≫ f.hom) x)
  rw [he]
  exact incl_mem _

lemma rational_of_homQ (f : X.arch ⟶ Y.arch) (g : X.toQ ⟶ Y.toQ)
    (e : archMap g = f.hom) : Rational X Y f where
  ne_top := by
    obtain ⟨L, s, k, hs, hk⟩ := Form.exists_roof (L := X.form) (M := Y.form) g
    have he := congrArg archMap hk
    erw [archMap_comp, archMap_homQ, archMap_homQ, e] at he
    refine ne_top_of_le_ne_top ?_ (D_bound X Y f s k he)
    exact (Form.epi_tgtMap_iff s).mp (by rw [← archMap_homQ]; infer_instance)
  maps := by
    rw [Lat.L, Part.image_le_iff_le_preimage]
    have he : X.incl ≫ f.hom = Frac.ι none _ ≫ genericMap g ≫ Y.toArch := by
      erw [toArch_naturality, ι_toArch_assoc, e]
    intro U x _
    change Y.QL ((X.incl ≫ f.hom) x)
    rw [he]
    exact toArch_mem _

end Lat

/-- Given the displayed squares
```
 A --e-> I   -> C
 x       y      z
 B --p-> J --i->D,
```
where only the composite in the top row is specified, the missing
arrow is automatic; in particular `I` models the image lattice in `J`. -/
lemma IsLatticeMap.of_image {A B I J C D : P.RAb}
    {x : A ⟶ B} (y : I ⟶ J) {z : C ⟶ D}
    (hx : IsForm x) (hz : IsLatticeMap z)
    (e : A ⟶ I) (g : A ⟶ C) (p : B ⟶ J) (i : J ⟶ D)
    [Mono y] [Epi e] [Epi p] [Mono i]
    (w : x ≫ p = e ≫ y)
    (w' : x ≫ p ≫ i = g ≫ z) :
    IsLatticeMap y := by
  have := hz.mono
  have sq : CommSq g e z (y ≫ i) := ⟨by rw [← w', ← Category.assoc, w, Category.assoc]⟩
  have := (strongEpi_of_epi e).llp z
  have : Mono sq.lift := mono_of_mono_fac sq.fac_right
  exact ⟨IsForm.of_factorization y hx hz.isForm e p sq.lift i w sq.fac_right.symm, inferInstance⟩

lemma Lat.ImageImpl.isLatticeMap {X Y : Lat P} (f : X ⟶ Y)
    {T : Ban ℝ P} (p : X.arch ⟶ T) (i : T ⟶ Y.arch)
    [Epi p.hom] [Mono i.hom] (h : p ≫ i = f.arch) :
    IsLatticeMap (image.ι (f.left ≫ X.incl ≫ p.hom)) :=
  IsLatticeMap.of_image _
    (show IsForm (f.left ≫ X.incl) from f.domLat.isForm)
    Y.isLatticeMap
    (factorThruImage _) f.right p.hom i.hom
    (by rw [image.fac, Category.assoc])
    (by rw [Category.assoc, ← Ban.comp_hom, h, f.right_incl])

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
