module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.QC.Push
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom

/-!
# Affine pushforward and exactness

See also `Map.IsPush.qc`, `Map.IsPush.fp`, `QC.pushMod`, `FP.pushMod`.
-/

@[expose] public section

open CategoryTheory _root_.AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {A B C : X.Mod}

lemma QC.fwd (h : A.QC) (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] :
    (A.fwd f).QC := h.pushMod f

lemma FP.fwd (h : A.FP) (f : X ⟶ Y) [IsFinite f] [IsLocallyNoetherian Y] :
    (A.fwd f).FP := h.pushMod f

lemma exact_sec_iff {U : X.Opens} (hU : IsAffineOpen U) (i : A.Hom B) (p : B.Hom C)
    (ha : A.QC) (hb : B.QC) (hc : C.QC) :
    Exact (i.sec U) (p.sec U) ↔ ∀ x ∈ U, Exact (i x) (p x) :=
  (i.homRegOn _).exact_sec_iff (p.homRegOn _) hU.affineData
    (ha.secModels hU) (hb.secModels hU) (hc.secModels hU)

lemma Map.isPush_iff_app_affine {f : X ⟶ Y} {D : Y.Mod} {u : Map f.map𝒪 D A} :
    u.IsPush ↔ ∀ V : Y.Opens, IsAffineOpen V → Bijective (u.app V) := by
  refine ⟨fun h V _ => h.bijective_app V, fun h => isPush_of_basis ?_⟩
  intro y U hy
  obtain ⟨V,hV,hy,hVU⟩ := exists_isAffineOpen_mem_and_subset hy
  exact ⟨V,hVU,hy,h V hV⟩

namespace Map.IsPush

variable {f : X ⟶ Y} [IsAffineHom f] {A' B' C' : Y.Mod}
  {a : Map f.map𝒪 A' A} {b : Map f.map𝒪 B' B} {c : Map f.map𝒪 C' C}
  (ha : a.IsPush) (hb : b.IsPush) (hc : c.IsPush)
  (hA : A.QC) (hB : B.QC) (hC : C.QC)
  {i : A.Hom B} {p : B.Hom C} {i' : A'.Hom B'} {p' : B'.Hom C'}
  (hi : ∀ x s, b x (i' (f x) s) = i x (a x s))
  (hp : ∀ x s, c x (p' (f x) s) = p x (b x s))

include ha hb hA hB hi

include hc hC hp in
lemma exact_iff :
    (∀ y, Exact (i' y) (p' y)) ↔ ∀ x, Exact (i x) (p x) := by
  have localStep (V : Y.Opens) (hV : IsAffineOpen V) :
      (∀ y ∈ V, Exact (i' y) (p' y)) ↔ (∀ x ∈ f ⁻¹ᵁ V, Exact (i x) (p x)) := by
    have hU := IsAffineHom.isAffine_preimage (f := f) V hV
    rw [← exact_sec_iff hV _ _ (ha.qc hA) (hb.qc hB) (hc.qc hC),
        ← exact_sec_iff hU _ _ hA hB hC]
    exact AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective
      (i'.sec V).toAddMonoidHom (p'.sec V).toAddMonoidHom
      (i.sec _).toAddMonoidHom (p.sec _).toAddMonoidHom
      (a.app V).toAddMonoidHom (b.app V).toAddMonoidHom (c.app V).toAddMonoidHom
      (by ext s x hx; exact (hi x _).symm) (by ext s x hx; exact (hp x _).symm)
      (ha.bijective_app V).surjective (hb.bijective_app V) (hc.bijective_app V).injective
  constructor
  · intro h x
    obtain ⟨V,hV,hx,_⟩ := exists_affine (x := f x) Filter.univ_mem
    exact (localStep V hV).mp (fun y _ => h y) x hx
  · intro h y
    obtain ⟨V,hV,hy,_⟩ := exists_affine (x := y) Filter.univ_mem
    exact (localStep V hV).mpr (fun x _ => h x) y hy

lemma injective_iff :
    (∀ y, Injective (i' y)) ↔ ∀ x, Injective (i x) :=
  (forall_congr' fun y => (LinearMap.exact_zero_iff_injective _ (i' y)).symm).trans <|
  (ha.exact_iff ha hb hA hA hB (i := 0) (i' := 0) (fun x _ => map_zero (a x)) hi).trans <|
  forall_congr' fun x => LinearMap.exact_zero_iff_injective _ (i x)

lemma surjective_iff :
    (∀ y, Surjective (i' y)) ↔ ∀ x, Surjective (i x) :=
  (forall_congr' fun y => (LinearMap.exact_zero_iff_surjective _ (i' y)).symm).trans <|
  (ha.exact_iff hb hb hA hB hB (p := 0) (p' := 0) hi (fun x _ => map_zero (b x))).trans <|
  forall_congr' fun x => LinearMap.exact_zero_iff_surjective _ (i x)

include hc hC hp in
lemma shortExact_iff : ShortExact i' p' ↔ ShortExact i p := by
  have he := ha.exact_iff hb hc hA hB hC hi hp
  have hi := ha.injective_iff hb hA hB hi
  have hs := hb.surjective_iff hc hB hC hp
  exact ⟨fun h => ⟨hi.mp h.inj,he.mp h.exact,hs.mp h.surj⟩,
    fun h => ⟨hi.mpr h.inj,he.mpr h.exact,hs.mpr h.surj⟩⟩

end Map.IsPush

lemma ShortExact.fwd {i : A.Hom B} {p : B.Hom C} (h : ShortExact i p)
    (f : X ⟶ Y) [IsAffineHom f] (hA : A.QC) (hB : B.QC) (hC : C.QC) :
    ShortExact (i.fwd f) (p.fwd f) :=
  ((A.isPush_counit f).shortExact_iff (B.isPush_counit f) (C.isPush_counit f)
    hA hB hC (i.counit_fwd f) (p.counit_fwd f)).mpr h

end OAI.NumberTheory.Transcendence.ModSh
