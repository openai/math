module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake.Quotient.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.piComplex.PiParts


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

open SharedCat

section

variable {I : Type} {X Y : I → ModuleCat.{0} ℤ} {A B : ModuleCat.{0} ℤ}
  (p : Parts X A) (r : Parts Y B)

lemma in_range (f : A ⟶ B) (g : ∀ i, X i ⟶ Y i)
    (h : ∀ i, f ≫ r.π i = p.π i ≫ g i) (y : B) :
    (∃ x, f x = y) ↔ ∀ i, ∃ z, g i z = r.π i y := by
  constructor
  · rintro ⟨x,rfl⟩ i
    rw [← ConcreteCategory.comp_apply, h]
    exact ⟨p.π i x,rfl⟩
  · intro hy
    choose z hz using hy
    -- use ℤ probes

    let η {M : ModuleCat.{0} ℤ} (x : M) : ModuleCat.of ℤ ℤ ⟶ M :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ x)
    have η1 {M : ModuleCat.{0} ℤ} (x : M) : η x (1 : ℤ) = x := @one_smul _ _ _ M.isModule.toMulAction _
    let x := p.lift (fun i ↦ η (z i))
    have hx : x ≫ f = η y := by
      apply r.π_ext
      intro i
      rw [Category.assoc, h, ← Category.assoc, p.lift_π]
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change g i (η _ (1 : ℤ)) = r.π i (η _ (1 : ℤ))
      rw [η1, η1, hz]
    exact ⟨x (1 : ℤ), by rw [← ConcreteCategory.comp_apply, hx, η1]⟩

lemma exact_iff {C : ModuleCat.{0} ℤ} {f : A ⟶ B} {g : B ⟶ C}
    (h : ExactPair f g) (y : B) :
    (∃ x, f x = y) ↔ g y = 0 := by
  refine ⟨?_, (ShortComplex.moduleCat_exact_iff _).mp h.exact y⟩
  rintro ⟨x,rfl⟩
  rw [← ConcreteCategory.comp_apply, h.zero]
  rfl

end

open CochainComplex.mappingFiber Common Raw

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {E : Type 1} [LargeCategory E] {r : Ref K} {X : E ⥤ FRep (GalS K S)}

namespace Ticket
variable (t : Ticket r X)

abbrev globe := t.M.obj.homogeneous
abbrev allLoc := t.M.obj.ambientLocal r
abbrev loc : t.globe ⟶ t.allLoc := t.M.obj.ambientLocMap r

abbrev places : Parts (t.zone) (loop t.allLoc) :=
  (piComplex.parts _).map (loops _)

end Ticket

/-- Data and hypotheses for forming an arithmetic Selmer complex. -/
structure Reservoir (t : Ticket r X) where
  atPlace : SPlace K S → CochainComplex (ModuleCat.{0} ℤ) ℤ
  inc (v) : atPlace v ⟶ t.zone v
  sum : CochainComplex (ModuleCat.{0} ℤ) ℤ
  parts : Parts atPlace sum
  leg : sum ⟶ t.M.obj.ambientCompact r
  leg_eq (v) : parts.ι v ≫ leg = inc v ≫ t.places.ι v ≫ ι t.loc
  sub (v) : Mono (inc v)
  full (v) : Epi (homologyMap (inc v) 1)
  inj (v) : Mono (homologyMap (inc v) 2)
  top (v) : imageSubobject (homologyMap (inc v) 2) = t.bin v
  tail (v) : IsZero ((atPlace v).homology 3)

namespace Reservoir
variable {t : Ticket r X} (R : Reservoir t)

abbrev splice : R.sum ⟶ loop t.allLoc := R.parts.diag t.places R.inc

lemma leg_formula : R.leg = R.splice ≫ ι t.loc := by
  apply R.parts.ι_ext
  intro v
  rw [splice, ← Category.assoc, Parts.ι_diag, Category.assoc, leg_eq]

instance : Mono R.splice :=
  (R.parts.mono_iff_of_π t.places _ R.inc (R.parts.diag_π _ _)).mpr R.sub

lemma place_square (j : ℤ) (v : SPlace K S) :
    homologyMap R.splice j ≫ (t.places.homology j).π v =
      (R.parts.homology j).π v ≫ homologyMap (R.inc v) j :=
  homologyMap_square (R.parts.diag_π ..) _

lemma full_splice : Epi (homologyMap R.splice 1) :=
  ((R.parts.homology 1).epi_iff_of_π _ _ _ (R.place_square 1)).mpr R.full

lemma inj_splice : Mono (homologyMap R.splice 2) :=
  ((R.parts.homology 2).mono_iff_of_π _ _ _ (R.place_square 2)).mpr R.inj

lemma tail_sum : IsZero (R.sum.homology 3) :=
  (R.parts.homology 3).isZero_iff.mpr R.tail

/- Thus the local quotient has H⁰ = 0, H¹ the predicted quotient
(express the latter as a short exact sequence via loops). -/

lemma loc_vanish : IsZero ((cokernel (Quotient.src R.splice)).homology 0) :=
  Quotient.loc_vanish _ R.full_splice R.inj_splice

lemma loc_h1 : IsSES (homologyMap R.splice 2)
    (homologyMap (loopMap (Quotient.q R.splice)) 2) :=
  ⟨(Quotient.loc_ses R.splice).exact₂ _, R.inj_splice, Quotient.cover _ R.tail_sum⟩

lemma bin_iff (y : (loop t.allLoc).homology 2) :
    (∃ x, homologyMap R.splice 2 x = y) ↔
    ∀ v, contains (t.bin v) ((t.places.homology 2).π v y) := by
  rw [in_range _ _ _ _ (R.place_square 2)]
  exact forall_congr' fun v ↦ by rw [← R.top, contains_image]

lemma bin_loc (x : t.globe.homology 1) :
    (∃ z, homologyMap R.splice 2 z = (homologyMap t.loc 1 ≫ loopH _ 1 2 rfl) x) ↔
      t.M.obj.h1Equiv (t.sky x) ∈ t.cond.sel := by
  rw [R.bin_iff, t.cond.mem_sel]
  apply forall_congr'
  intro v
  rw [t.contains_bin, ← t.sky_loc, ← ConcreteCategory.comp_apply]
  have h : (homologyMap t.loc 1 ≫ loopH _ 1 2 rfl) ≫ (t.places.homology 2).π v =
      homologyMap (t.M.obj.ambientLocAt r v) 1 ≫ loopH _ 1 2 rfl := by
    change (_ ≫ loopH _ _ _ _) ≫ homologyMap (loopMap (piComplex.π _ v)) _ = _
    rw [Category.assoc, ← loopH_natural, ← Category.assoc, ← homologyMap_comp]
    erw [piComplex.lift_π]
  rw [h]

/-- Selmer complex. -/
abbrev complex := Quotient.sel t.loc R.leg

lemma zero : R.leg ≫ π t.loc = 0 := Quotient.zero _ R.leg_formula

abbrev proj : R.complex.homology 1 ⟶ t.globe.homology 1 :=
  homologyMap (Quotient.see R.zero) 1

lemma mono : Mono R.proj :=
  Quotient.mono _ R.leg_formula R.zero R.full_splice R.inj_splice

lemma proj_image (x : t.globe.homology 1) :
    (∃ z, R.proj z = x) ↔ t.M.obj.h1Equiv (t.sky x) ∈ t.cond.sel := by
  rw [exact_iff (Quotient.exact _ R.leg_formula _), ← R.bin_loc,
    exact_iff ((Quotient.loc_ses R.splice).exact₂ _)]
  rfl

/-- From H¹ to the Selmer group (as cocycles). -/
def recover : R.complex.homology 1 ⟶ t.cond.selObj :=
  Selmer.Condition.fromAdd <|
    (t.M.obj.h1Equiv.toLinearMap.comp (R.proj ≫ t.sky).hom).toAddMonoidHom.codRestrict
      t.cond.sel (fun x ↦ (R.proj_image _).mp ⟨x,rfl⟩)

lemma recover_val (x : R.complex.homology 1) :
    (R.recover x).val = t.M.obj.h1Equiv (t.sky (R.proj x)) := rfl

@[reassoc] lemma recover_incl : R.recover ≫ t.cond.incl = R.proj ≫ t.sky := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact t.M.obj.h1Equiv.injective (t.cond.incl_class (R.recover x))

instance : IsIso R.recover := by
  have : Mono R.proj := R.mono
  have : Mono R.recover := mono_of_mono_fac R.recover_incl
  have : Epi R.recover := (ModuleCat.epi_iff_surjective _).mpr fun y ↦ by
    obtain ⟨x,h⟩ := (ModuleCat.epi_iff_surjective t.sky).mp inferInstance (t.cond.incl y)
    obtain ⟨z,hz⟩ := (R.proj_image x).mpr (by rw [h, t.cond.incl_class]; exact y.property)
    exact ⟨z,Subtype.ext (by rw [R.recover_val, hz, h, t.cond.incl_class])⟩
  exact isIso_of_mono_of_epi _

variable {t' : Ticket r X} (R' : Reservoir t') (u : t ⟶ t') (v : R.sum ⟶ R'.sum)
  (h : v ≫ R'.leg = R.leg ≫ (X.map u.base).hom.ambientCompact r)

abbrev take : R.complex ⟶ R'.complex :=
  (map _ _ _ _ h)⟦(1:ℤ)⟧'

lemma proj_comm :
    homologyMap (R.take R' u v h) 1 ≫ R'.proj =
      R.proj ≫ homologyMap (X.map u.base).hom.homogeneous 1 :=
  homologyMap_square (Quotient.natural _ _ _ _ _ h (map_π ..)) _

lemma recover_comm :
    homologyMap (R.take R' u v h) 1 ≫ R'.recover =
      R.recover ≫ u.resp.push := by
  rw [← cancel_mono t'.cond.incl, Category.assoc, recover_incl,
    ← Category.assoc, proj_comm, Category.assoc, Ticket.sky_natural,
    Category.assoc, u.resp.natural, recover_incl_assoc]

end Reservoir
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake
