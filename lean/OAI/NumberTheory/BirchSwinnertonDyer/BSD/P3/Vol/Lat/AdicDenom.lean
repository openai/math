module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Adic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCFinite.Primary
import Mathlib.CategoryTheory.Abelian.CommSq


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat
open Filter Topology

namespace Lat

variable {P : Probe.{u}}

private lemma postmono {C : Type*} [Category* C] {A B D F G : C}
    (i : F ⟶ G) [Mono i] {a : A ⟶ B} {b : A ⟶ D} {c : B ⟶ F} {d : D ⟶ F} :
    IsPullback a b c d ↔ IsPullback a b (c ≫ i) (d ≫ i) := by
  have h : IsPullback (𝟙 _) c (c ≫ i) i :=
    .of_horiz_isIso_mono ⟨Category.id_comp _⟩
  exact ⟨fun e => by simpa using e.paste_horiz h,
    fun e => .of_right (by rw [Category.comp_id]; exact e)
      (by rw [← cancel_mono i,Category.assoc,Category.assoc,e.w]) h⟩

attribute [local irreducible] Adic.Hat Frac.functor

variable [P.Saturated] {X Y : Lat P}

namespace Hom

open Form QForm

variable (f : X ⟶ Y)

abbrev sForm := f.domLeft.form f.integral_domLeft
abbrev gForm := f.domRight.form f.integral_domRight

/-- Enlarged target lattice as-form. -/
def enlarge : Form P := pushout f.sForm f.gForm

def enlargeL : X.form ⟶ f.enlarge := pushout.inl ..
def enlargeR : Y.form ⟶ f.enlarge := pushout.inr ..

lemma enlarge_push : IsPushout f.sForm f.gForm f.enlargeL f.enlargeR :=
  IsPushout.of_hasPushout ..

instance : IsIso (homQ f.enlargeR) :=
  (f.enlarge_push.map (rat P)).isIso_inr_of_isIso f.isIso_domLeft_homQ

lemma q_enlargeL :
    f.toQ ≫ homQ f.enlargeR = homQ f.enlargeL := by
  rw [← cancel_epi f.domLeft.toQ, ← Category.assoc, ← comp_toQ, domLeft_comp]
  simpa using (f.enlarge_push.map (rat P)).w.symm

instance : IsIso (tgtMap f.enlargeR) := by
  rw [← archMap_homQ]
  infer_instance

/-- Inside the real target. -/
def embedded : f.enlarge.src ⟶ Y.arch.obj :=
  f.enlarge.hom ≫ inv (tgtMap f.enlargeR)

@[reassoc] lemma enlargeR_embedded : srcMap f.enlargeR ≫ f.embedded = Y.incl := by
  rw [embedded,← comm_assoc,IsIso.hom_inv_id,Category.comp_id]
  rfl

@[reassoc] lemma enlargeL_embedded :
    srcMap f.enlargeL ≫ f.embedded = X.incl ≫ f.arch.hom := by
  rw [embedded,← comm_assoc]
  have e := congrArg archMap f.q_enlargeL
  rw [archMap_comp,archMap_homQ,archMap_homQ,archMap_toQ] at e
  rw [← e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rfl

lemma enlarge_push_disc :
    IsPushout f.left f.right (srcMap f.enlargeL) (srcMap f.enlargeR) := by
  simpa using f.enlarge_push.map (srcFunctor P)

instance : Mono f.embedded :=
  f.enlarge_push_disc.flip.mono_of_isPullback_of_mono f.isPullback.flip f.embedded
    f.enlargeR_embedded f.enlargeL_embedded

instance : Mono f.enlarge.hom := mono_of_mono_fac (show _ = f.embedded from rfl)

lemma enlarge_pull : IsPullback f.sForm f.gForm f.enlargeL f.enlargeR := by
  apply IsPullback.of_map (srcFunctor P) f.enlarge_push.w
  apply (postmono f.embedded).mpr
  simpa [f.enlargeL_embedded,f.enlargeR_embedded] using f.isPullback

omit [P.Saturated] in
private lemma push_img {A B D F : P.RAb} {a : A ⟶ B} {b : A ⟶ D}
    {c : B ⟶ F} {d : D ⟶ F} (h : IsPushout a b c d) :
    Part.image ⊤ c + Part.image ⊤ d = ⊤ := by
  obtain ⟨C,q,hq,u,v,e⟩ := h.hom_eq_add_up_to_refinements (𝟙 F)
  apply eq_top_iff.mpr
  nth_rw 1 [← Part.image_top q]
  rw [Category.comp_id] at e
  rw [e,Part.image_le_iff_le_preimage]
  intro U x _
  exact Part.mem_add (Part.mem_image _ (Part.top_apply (u x)))
    (Part.mem_image _ (Part.top_apply (v x)))

@[instance_reducible] def enlarged : Lat P where
  arch := Y.arch
  disc := f.enlarge.src
  incl := f.embedded
  isLatticeMap := ⟨IsForm.of_factorization _ f.enlarge.isForm f.enlarge.isForm
    (𝟙 _) (inv (tgtMap f.enlargeR)) (𝟙 _) (tgtMap f.enlargeR)
    (by rw [Category.id_comp]; rfl) (by simp [embedded]), inferInstance⟩

lemma enlarged_L :
    f.enlarged.L = Y.L + X.L.image f.arch.hom := by
  change Part.image ⊤ f.embedded = Part.image ⊤ Y.incl + (Part.image ⊤ X.incl).image f.arch.hom
  rw [← push_img f.enlarge_push_disc.flip, Part.image_add, ← Part.image_comp,
    ← Part.image_comp, enlargeR_embedded, enlargeL_embedded, Part.image_comp]

variable (p : Nat.Primes)

def embeddedAdic : f.enlarge.completion p ⟶ Y.adic p :=
  Frac.ι _ _ ≫ inv (adicMap p (homQ f.enlargeR))

instance : Mono (f.embeddedAdic p) :=
  inferInstanceAs (Mono (f.enlarged.unitι p ≫ _))

@[reassoc] lemma enlargeR_embeddedAdic :
    (completionFunctor P p).map f.enlargeR ≫ f.embeddedAdic p = Y.unitι p := by
  erw [embeddedAdic, ← Frac.ι_map_assoc, completionFunctor_map, ← adicMap_homQ,
    IsIso.hom_inv_id, Category.comp_id]
  rfl

@[reassoc] lemma enlargeL_embeddedAdic :
    (completionFunctor P p).map f.enlargeL ≫ f.embeddedAdic p = X.unitι p ≫ f.adic p := by
  erw [embeddedAdic, ← Frac.ι_map_assoc, completionFunctor_map, ← adicMap_homQ,
    ← q_enlargeL, adicMap_comp, Category.assoc, IsIso.hom_inv_id,Category.comp_id]
  rfl

lemma adic_isPullback :
    IsPullback (Adic.Hat.map p f.left) (Adic.Hat.map p f.right)
      (X.unitι p ≫ f.adic p) (Y.unitι p) := by
  have h := (postmono (f.embeddedAdic p)).mp
    (f.enlarge_pull.map (completionFunctor P p))
  rw [enlargeL_embeddedAdic,enlargeR_embeddedAdic] at h
  simpa using h

end Hom

variable (p : Nat.Primes)

/-- The chart, as an internal subset. -/
def unitPart (X : Lat P) := Part.image ⊤ (X.unitι p)

namespace Hom

variable (f : X ⟶ Y)

/-- Adic denominator. -/
def adicDenom : ℝ≥0∞ := h ((X.unitPart p).image (f.adic p)) (Y.unitPart p)

lemma adicDenom_eq : f.adicDenom p =
    (cokernel (Adic.Hat.map p f.left)).entropy := by
  rw [adicDenom,unitPart,unitPart,entropy_coker,← Part.image_comp,h_image]
  congr 1
  have h := f.adic_isPullback p
  apply le_antisymm
  · intro U x hx
    rw [Part.preimage_apply,Part.image_apply_of_mono] at hx
    obtain ⟨y,-,hy⟩ := hx
    obtain ⟨z,rfl,-⟩ := pullback_exists h x y hy.symm
    exact Part.mem_image _ (Part.top_apply z)
  · rw [← Part.image_le_iff_le_preimage,← Part.image_comp,h.w,Part.image_comp]
    exact Part.image_mono _ le_top

lemma adicDenom_hat :
    f.adicDenom p = (Adic.Hat p (cokernel f.left)).entropy := by
  rw [adicDenom_eq]
  let g : X.form ⟶ f.finite_coker_left.form :=
    Form.homMk (cokernel.π f.left) 0 (by simp)
  have h : IsSES f.sForm g := by
    rw [← isSES_map_iff (Form.srcFunctor P)]
    simpa [g] using (IsSES.cokernel f.left)
  have h' : IsSES (Adic.Hat.map p f.left) ((Form.completionFunctor P p).map g) := by
    simpa using h.map (Form.completionFunctor P p)
  have := h'.epi
  exact entropy_iso ((cokernelIsCokernel _).coconePointUniqueUpToIso h'.isCokernel)

lemma denom_eq : f.denom = ∑' p, f.adicDenom p := by
  rw [← entropy_coker_left,f.finite_coker_left.entropy_eq,
    entropy_eq_zero.mpr f.generic_coker_left,zero_add]
  exact tsum_congr (fun p => (f.adicDenom_hat p).symm)

lemma adicDenom_le : f.adicDenom p ≤ f.denom := by
  rw [denom_eq]
  exact ENNReal.le_tsum (f := fun q => f.adicDenom q) p

lemma integral_iff_unit : f.Integral ↔
    ∀ p, X.unitPart p ≤ (Y.unitPart p).preimage (f.adic p) := by
  rw [integral_iff_denom,denom_eq,ENNReal.tsum_eq_zero]
  simp [adicDenom,h_eq_zero,Part.image_le_iff_le_preimage]

lemma integral_iff_factors : f.Integral ↔
    ∀ p, ∃ g, X.unitι p ≫ f.adic p = g ≫ Y.unitι p := by
  refine ⟨fun h p => ⟨_,unitι_adic p f h⟩,fun h => integral_iff_unit _ |>.mpr (fun p => ?_)⟩
  obtain ⟨g,hg⟩ := h p
  rw [unitPart,← Part.image_le_iff_le_preimage,← Part.image_comp,hg,Part.image_comp]
  exact Part.image_mono _ le_top

end Hom

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
