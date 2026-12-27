module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Volumes.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Models
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Index
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties

/-!
# Standalone realizations and product formula, from the adelic theory
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Volumes

open _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ENNReal

open BSDSpec.Volumes hiding Place
open BSDSpec.Volumes renaming Place → Slot
open Vol (Form QForm)

attribute [local irreducible] Adic.Hat Frac.functor

variable {P : Probe.{0}} [P.Saturated]

/-- Matching the place conventions. -/
def place : Slot ≃ Place ℚ where
  toFun
    | none => .infinite default
    | some p => .finite p
  invFun
    | .infinite _ => none
    | .finite p => some p
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by
    rintro (_|v)
    · rfl
    · exact congrArg Place.infinite (Subsingleton.elim _ _)

/-- Actual category, functors and natural maps in the specification. -/
abbrev context (S : P.Stone) : Context (haar S) where
  arch := arch S
  adic := adic S
  A := Form P
  N := Form.null P
  Q := QForm P
  rat := Form.rat P
  d := Form.srcFunctor P
  G := QForm.genericFunctor P
  M := Form.completionFunctor P
  B v := QForm.realizeFunctor P (place v)
  rank := QForm.rank
  origin v L := QForm.origin (place v) L.toQ
  σ v := {
    app := QForm.toRealize (place v)
    naturality _ _ := QForm.toRealize_naturality _
  }
  η := {
    app L := Frac.ι none L.src
    naturality _ _ f := by
      change _ = _ ≫ QForm.genericMap (Form.homQ f)
      rw [QForm.genericMap_homQ]
      exact (Frac.ι_map ..).symm
  }
  u := {
    app := Form.hom
    naturality _ _ f := by
      change _ = _ ≫ QForm.archMap (Form.homQ f)
      rw [QForm.archMap_homQ]
      exact (Form.comm f).symm
  }
  i p := {
    app L := Adic.ι p L.src
    naturality _ _ f := (Adic.Hat.ι_map p (Form.srcMap f)).symm
  }
  j p := {
    app L := Frac.ι (some p.val) (L.completion p)
    naturality _ _ f := by
      change _ = _ ≫ QForm.adicMap p (Form.homQ f)
      rw [QForm.adicMap_homQ]
      exact (Frac.ι_map ..).symm
  }

variable {S : P.Stone} {X : (context S).Q}

abbrev model : Model (context S) X ≃ QForm.Model X where
  toFun m := ⟨m.form,m.e⟩
  invFun m := ⟨m.form,m.e⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma μ_eq (v : Slot) (m : Model (context S) X) : μ v m = QForm.μ (place v) (model m) := by
  rw [μ, haar_logDet]
  rfl

lemma primary (U : (display S).Δ) (p : Nat.Primes) (h : Vol.LCFinite U) :
    let W : Subobject U := Vol.primaryGroup p U
    Primary p W ∧ entropy (W : (display S).Δ) ≠ ⊤ ∧
    entropy (W : (display S).Δ) = Probe.RAb.entropy (Adic.Hat p U) := by
  intro W; rw [entropy_eq]
  exact ⟨Vol.primary_lub p, h.primary p⟩

lemma lc_realize (v : Slot) (X : (context S).Q) : LC (((context S).B v).obj X) :=
  lc.mpr (QForm.lc_realize (place v) X)

private lemma realizes {v : Slot} {Y}
    (e : ((context S).B v).obj X ≅ Y) :
    (context S).OfRank v Y ((context S).rank X) := by
  rcases v with _|p
  · obtain ⟨h, k⟩ := (arch S).iso e (finiteBan.mpr (QForm.finite_arch X))
    exact ⟨h, k.symm.trans arch_dim⟩
  · obtain ⟨h, k⟩ := (adic S p).iso e (pban.mpr (QForm.pban p X))
    exact ⟨h, k.symm.trans (adic_dim.trans (QForm.pdim_adic p X))⟩

private lemma rank_image (v : Slot) {Y} (f : X ⟶ Y) :
    (context S).OfRank v (image (((context S).B v).map f)) ((context S).rank (image f)) := by
  let B := QForm.realizeFunctor P (place v)
  have := strongEpi_of_epi (B.map (factorThruImage f))
  exact realizes (image.isoStrongEpiMono (B.map (factorThruImage f)) (B.map (image.ι f))
    (show _ = B.map f by rw [← Functor.map_comp, image.fac]))

private lemma lc_cokernel (v : Slot) {Y} (f : X ⟶ Y) :
    LC (cokernel (((context S).B v).map f)) :=
  (haar S).lc_iso (PreservesCokernel.iso (QForm.realizeFunctor P (place v)) f)
    (lc_realize v (cokernel f))

private lemma exactF {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F] : ExactF F :=
  ⟨‹_›,‹_›⟩

private lemma null (L : (context S).A) :
    (context S).N L ↔ IsZero ((context S).target.obj L) ∧ Torsion ((context S).d.obj L) := by
  have e := QForm.isZero_iff (Form.toQ L)
  exact (Form.null_iff L).trans
    ⟨fun h => ⟨(QForm.archFunctor P).map_isZero (e.mpr h), Vol.torsion_iff.mpr h⟩,
      fun k => Vol.torsion_iff.mp k.2⟩

private lemma separated (L : Form P) (h : Mono L.hom) (p : Nat.Primes) :
    Adic.Separated p L.src :=
  Vol.Lat.separated p ⟨L.src, ⟨L.tgt, L.isForm.tgt.banach⟩, L.hom, L.isForm, h⟩

variable (S)

theorem realizations : Realizations (context S) where
  form L := (isForm _).mpr (Form.isForm L)
  all_forms f h := ⟨Form.of f ((isForm f).mp h), Iso.refl _, Iso.refl _, by
    change 𝟙 _ ≫ f = f ≫ 𝟙 _; simp⟩
  square {L M} a b w := by
    let f : L ⟶ M := Form.homMk a b w.symm
    exact ⟨f, rfl, QForm.archMap_homQ f⟩
  d_faithful := inferInstanceAs (Form.srcFunctor P).Faithful
  d_exact := exactF (Form.srcFunctor P)
  null := null
  serre := inferInstanceAs (Form.null P).IsSerreClass
  localization := inferInstanceAs ((Form.rat P).IsLocalization (Form.null P).isoModSerre)
  rat_exact := exactF (Form.rat P)
  models X := ⟨model.symm (QForm.standard (QForm.model X))⟩
  generic _ := (hull_ud _).mpr (Frac.hull_ι _ _)
  G_faithful := inferInstanceAs (QForm.genericFunctor P).Faithful
  G_exact := exactF (QForm.genericFunctor P)
  M_exact p := exactF (Form.completionFunctor P p)
  M_compact p L := pcompact.mpr (Form.pc_completion p L)
  M_reductions p L n := ⟨(Adic.Hat.redIso p (Form.src L) n).symm, Adic.Red.mk_map ..⟩
  finite_place p _ := (hull_p p _).mpr (Frac.hull_ι _ _)
  comparison_arch L := QForm.ι_toArch (Form.toQ L)
  comparison_adic p L := QForm.ι_toAdic p (Form.toQ L)
  exact v := exactF (QForm.realizeFunctor P (place v))
  realizes _ _ := realizes (Iso.refl _)
  realized_image v _ _ f := rank_image v f
  closed v _ _ f b g := ((haar S).closed_image _ b g).mpr (lc_cokernel v f)
  comparison_kernel v L := QForm.comparison_kernel (Form.toQ L) (place v)
  injective v L h X := by
    have := QForm.mono_toRealize (L := L) (place v) h
    exact fun f g => QForm.realizeMap_injective (Y := Form.toQ L) (place v)
  detects_mono v L h Y f := by
    have := QForm.mono_toRealize (L := L) (place v) h
    exact fun (_ : Mono (QForm.realizeMap (place v) f)) =>
      QForm.mono_of_mono_realize (X := Form.toQ L) (place v) f
  index L h m hm := by
    rw [entropy_eq]
    exact Vol.IsLatticeMap.entropy_cokernel_nat ⟨Form.isForm L, h⟩ m (by omega)
  separated L h p := Vol.separated_glb (separated L h p)
  ud X h := by
    obtain ⟨m, k⟩ := QForm.exists_ud (X := X) h
    exact ⟨model.symm m, k.1, ud.mpr k.2⟩
  ud_identifies X m h := by
    have k : (model m).UD := ⟨h.1, ud.mp h.2⟩
    rw [entropy_eq]; exact ⟨k.finite,k.isIso⟩
  full_zero X Y h := QForm.genericMap_surjective (X := X) (Y := Y) h
  onto_zero Y h k := by
    rw [entropy_eq] at k
    exact QForm.exists_rank_zero Y k (ud.mp h)

private lemma model_chart (Y : QForm P) (p : Nat.Primes) :
    Vol.PChart p (image.ι (Frac.ι (some p.val) (Y.completion p))) := by
  have h := Y.chart p
  have := strongEpi_of_epi (Y.completionπLat p)
  have := h.mono
  let e := image.isoStrongEpiMono _ _ (Y.π_chartι p)
  rw [← image.isoStrongEpiMono_inv_comp_mono _ _ (Y.π_chartι p)]
  exact ⟨h.pc.iso e, h.hull.pre e.inv (by infer_instance), by infer_instance⟩

open Probe.RAb hiding entropy in
private lemma adic_origin (p : Nat.Primes) (L : (context S).A) :
    ∃ W : Subobject ((context S).T L), Primary p W ∧ entropy (W : (display S).Δ) ≠ ⊤ ∧
      translate (haar S).vol ((context S).origin (some p) L)
        (push (((context S).j p).app L) (whole _)) = -(entropy (W : (display S).Δ) : EReal) := by
  obtain ⟨h,k,d⟩ := primary ((context S).T L) p (Form.kernel_finite L)
  refine ⟨_, h, k, ?_⟩
  rw [whole_eq, push_eq, translate_eq]
  let Y := Form.toQ L
  change Vol.volAt (QForm.origin (.finite p) Y)
    (Part.image ⊤ (Frac.ι (some p.val) (Y.completion p))) = _
  rw [← Y.π_chartι p, Part.image_comp, Part.image_top, (Y.chart p).finiteVol.volAt_eq,
    Y.origin_chart p, add_sub_cancel]
  rw [EReal.coe_neg, ← EReal.coe_ennreal_toReal k, d]
  rfl

variable {S} {X : (context S).Q}

lemma changeOf_eq (v : Slot) {Y} (f : X ⟶ Y) (x : Model (context S) X) (y : Model (context S) Y) :
    changeOf v f x y = Vol.logDet (QForm.realizeMap (place v) f) +
      QForm.μ (place v) (model y) - QForm.μ (place v) (model x) := by
  rw [changeOf, haar_logDet, μ_eq, μ_eq]
  rfl

private lemma μ_standard (v : Slot) (L : (context S).A) :
    μ v (standard (context S) L) = QForm.origin (place v) (Form.toQ L) := by
  rw [μ_eq]
  exact QForm.μ_standard _

theorem product (S : P.Stone) : ProductFormula (context S) where
  toRealizations := realizations S
  arch_origin L := real_origin (f := (context S).u.app L) (Form.isForm L)
  chart p L := chart.mpr (model_chart (Form.toQ L) p)
  adic_origin := adic_origin S
  product f g s x y z := by
    simp only [discrepancy, μ_eq, haar_defect]
    have h := place.hasSum_iff.mpr
      (QForm.product (ses_iff.mp s) (model x) (model y) (model z))
    exact h
  integral v _ _ _ f g s := by
    rw [discrepancy, haar_defect, μ_standard, μ_standard, μ_standard]
    exact QForm.haar_integral (place v) (ses_iff.mp s)
  iso f h x y := by
    simp_rw [changeOf_eq]
    have k := place.hasSum_iff.mpr (QForm.product_iso f (model x) (model y))
    exact k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Volumes
