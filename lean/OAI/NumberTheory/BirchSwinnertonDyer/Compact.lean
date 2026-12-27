module

public import OAI.NumberTheory.BirchSwinnertonDyer.Fubini
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Preadditive.LeftExact


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


variable {X Y Z : P.RAb} {B : Gauge X}
variable [P.Saturated]

/-! ## Compactness = finite total log volume -/

namespace LCCompact

theorem vol_ne_top (hX : LCCompact X) (A : X.Part) : vol A ≠ ⊤ := by
  obtain ⟨_, h, h'⟩ := hX
  exact vol_ne_top_mono le_top (vol_ne_top_of_h (h.ball_ne_top _) h')

theorem finiteVol (hX : LCCompact X) : FiniteVol (⊤ : X.Part) :=
  ⟨vol_top_ne_bot,hX.vol_ne_top _⟩

theorem probability_norm (hX : LCCompact X) : volAt (probability X) (⊤ : X.Part) = 0 :=
  zero_volAt _ hX.finiteVol

theorem h_ne_top (hX : LCCompact X) {S : X.Part} (hS : vol S ≠ ⊥) (A : X.Part) :
    h A S ≠ ⊤ :=
  hX.lc.h_ne_top hS (hX.vol_ne_top _)

theorem vol_image_ne_top (hX : LCCompact X) (hY : LC Y) (f : X ⟶ Y) (A : X.Part) :
    vol (A.image f) ≠ ⊤ := by
  refine vol_ne_top_of_h (hY.isLC.ball_ne_top 1) ?_
  rw [h_image]
  exact hX.h_ne_top (hY.vol_preimage_ne_bot f (hY.isLC.finiteVol zero_lt_one).ne_bot) A

theorem logDet (hX : LCCompact X) (f : X ⟶ Y) [IsIso f] :
    logDet f = probability X - probability Y := by
  have h := hX.lc.volR_image f hX.finiteVol
  rw [Part.image_top] at h
  unfold probability
  linarith

end LCCompact

theorem LC.compact_iff (hX : LC X) : LCCompact X ↔ vol (⊤ : X.Part) ≠ ⊤ := by
  refine ⟨fun h => h.vol_ne_top _, fun hv =>
    ⟨_, hX.isLC, hX.h_ne_top (hX.isLC.finiteVol zero_lt_one).ne_bot ?_⟩⟩
  exact vol_ne_top_mono le_top hv

theorem LC.compact_iff' (hX : LC X) : LCCompact X ↔ FiniteVol (⊤ : X.Part) :=
  ⟨LCCompact.finiteVol,fun h => hX.compact_iff.mpr h.ne_top⟩

/-! ## Discreteness = positive volume of the zero subgroup -/

namespace LCDiscrete

theorem vol_ne_bot (hX : LCDiscrete X) (A : X.Part) : vol A ≠ ⊥ :=
  vol_ne_bot_mono bot_le (hX.lc.positive_iff.mp hX.2)

theorem finiteVol (hX : LCDiscrete X) : FiniteVol (⊥ : X.Part) :=
  ⟨hX.vol_ne_bot _, vol_bot_ne_top⟩

theorem counting_norm (hX : LCDiscrete X) : volAt (counting X) (⊥ : X.Part) = 0 :=
  zero_volAt _ hX.finiteVol

theorem count (hX : LCDiscrete X) (A : X.Part) : volAt (counting X) A = ↑(h A 0) := by
  have hs : A - ⊥ = A := by change A + -⊥ = A; simp
  change _ = (h A ⊥ : EReal)
  apply le_antisymm
  · simpa only [hX.counting_norm, add_zero] using
      volAt_le (counting X) (A := A) (.inl (hX.vol_ne_bot ⊥))
  · simpa only [hX.counting_norm, add_zero, hs] using
      hX.lc.pad_sub_volAt (counting X) A ⊥

theorem finiteVol_iff (hX : LCDiscrete X) (A : X.Part) :
    FiniteVol A ↔ h A 0 ≠ ⊤ := by
  change EFin (vol A) ↔ _
  rw [← EFin.enn, ← hX.count, volAt, EFin.plus]
  simp

theorem logDet (hX : LCDiscrete X) (f : X ⟶ Y) [IsIso f] :
    logDet f = counting X - counting Y := by
  have h := hX.lc.volR_image f hX.finiteVol
  rw [Part.image_bot] at h
  unfold counting
  linarith

theorem closed_part (hX : LCDiscrete X) (hB : B.IsLC) (A : X.Part) : B.Closed A := by
  apply h_eq_zero.mp
  apply bot_unique
  apply ge_of_tendsto (hB.tendsto_zero (hX.vol_ne_bot 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine (h_mono_left (B.cl_le A ht) A).trans ?_
  simpa using h_add_add_le A (B.ball t) A 0

theorem closed (hX : LCDiscrete X) (S : Subobject X) : LCClosed S :=
  (hX.lc.isLC.isClosed_iff _).mp (hX.closed_part hX.lc.isLC S.part)

theorem finite (hX : LCDiscrete X) (h : LCCompact X) : LCFinite X :=
  (hX.finiteVol_iff _).mp h.finiteVol

end LCDiscrete

theorem lcFinite_iff : LCFinite X ↔ LCDiscrete X ∧ LCCompact X :=
  ⟨fun h => ⟨h.discrete,h.compact⟩, fun h => h.1.finite h.2⟩

theorem LC.discrete_iff (hX : LC X) : LCDiscrete X ↔ vol (⊥ : X.Part) ≠ ⊥ :=
  ⟨fun h => h.vol_ne_bot _, fun h => ⟨hX,hX.positive_iff.mpr h⟩⟩

theorem LC.discrete_iff' (hX : LC X) : LCDiscrete X ↔ FiniteVol (⊥ : X.Part) :=
  ⟨LCDiscrete.finiteVol,fun h => hX.discrete_iff.mpr h.ne_bot⟩

theorem LCFinite.vol (hX : LCFinite X) (A : X.Part) : FiniteVol A :=
  ⟨hX.discrete.vol_ne_bot _, hX.compact.vol_ne_top _⟩

theorem LCFinite.counting_sub (hX : LCFinite X) :
    counting X - probability X = X.entropy.toReal := by
  have h := hX.discrete.count ⊤
  rw [volAt, ← (hX.vol ⊤).coe_volR, ← EReal.coe_add] at h
  have e := congrArg EReal.toReal h
  rw [EReal.toReal_coe, EReal.toReal_coe_ennreal] at e
  rw [probability, sub_neg_eq_add, add_comm]
  exact e

/-! ## Short exact sequences -/

variable {f : X ⟶ Y} {g : Y ⟶ Z}

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ObjectProperty.SES.compact
    (s : LC.SES f g) : LCCompact Y ↔ LCCompact X ∧ LCCompact Z := by
  rw [s.mid.compact_iff', s.left.compact_iff', s.right.compact_iff', and_comm]
  change EFin _ ↔ EFin _ ∧ EFin _
  rw [s.vol_top]
  simp

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ObjectProperty.SES.probability_defect
    (s : LC.SES f g) (hY : LCCompact Y) :
    defect f g = probability X + probability Z - probability Y := by
  obtain ⟨hX,hZ⟩ := s.compact.mp hY
  have e := s.vol_top
  rw [← hY.finiteVol.coe_volR, ← hX.finiteVol.coe_volR, ← hZ.finiteVol.coe_volR,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at e
  unfold probability
  linarith

theorem LCCompact.extension (hX : LCCompact X) (hZ : LCCompact Z)
    (hY : LC Y) (s : IsSES f g) : LCCompact Y :=
  (hY.ses hZ.lc s).compact.mpr ⟨hX,hZ⟩


theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ObjectProperty.SES.discrete
    (s : LC.SES f g) : LCDiscrete Y ↔ LCDiscrete X ∧ LCDiscrete Z := by
  rw [s.mid.discrete_iff', s.left.discrete_iff', s.right.discrete_iff', and_comm]
  change EFin _ ↔ EFin _ ∧ EFin _
  rw [s.vol_bot]
  simp

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ObjectProperty.SES.counting_defect
    (s : LC.SES f g) (hY : LCDiscrete Y) :
    defect f g = counting X + counting Z - counting Y := by
  obtain ⟨hX,hZ⟩ := s.discrete.mp hY
  have e := s.vol_bot
  rw [← hY.finiteVol.coe_volR, ← hX.finiteVol.coe_volR, ← hZ.finiteVol.coe_volR,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at e
  unfold counting
  linarith

theorem LCDiscrete.extension (hX : LCDiscrete X) (hZ : LCDiscrete Z)
    (hY : LC Y) (s : IsSES f g) : LCDiscrete Y :=
  (hY.ses hZ.lc s).discrete.mpr ⟨hX,hZ⟩

namespace LCCompact

theorem of_mono (hY : LCCompact Y) (f : X ⟶ Y) [Mono f]
    (hc : LCClosed (Subobject.mk f)) : LCCompact X :=
  ((hY.lc.ses_cokernel f hc).compact.mp hY).1

theorem of_epi (hX : LCCompact X) (hY : LC Y) (f : X ⟶ Y) [Epi f] : LCCompact Y :=
  ((hX.lc.ses_kernel hY f).compact.mp hX).2

theorem iso (hX : LCCompact X) (e : X ≅ Y) : LCCompact Y :=
  hX.of_epi (hX.lc.iso e) e.hom

theorem kernel (hX : LCCompact X) (hY : LC Y) (f : X ⟶ Y) : LCCompact (kernel f) :=
  hX.of_mono _ (hX.lc.closed_kernel hY f)

theorem sub (hX : LCCompact X) (S : Subobject X) (hc : LCClosed S) :
    LCCompact (S : P.RAb) := ((hX.lc.ses_sub S hc).compact.mp hX).1

theorem quot (hX : LCCompact X) (S : Subobject X) (hc : LCClosed S) :
    LCCompact (cokernel S.arrow) := hX.of_epi hc (cokernel.π _)

theorem image (hX : LCCompact X) (hY : LC Y) (f : X ⟶ Y) : LCCompact (image f) := by
  refine hX.of_epi ?_ (factorThruImage f)
  rw [hX.lc.quotient_iff (factorThruImage f)]
  have hc := hX.lc.closed_kernel hY (factorThruImage f ≫ image.ι f)
  rwa [kernelSubobject_comp_mono] at hc

end LCCompact

theorem LCCompact.imageSub (hX : LCCompact X) (hY : LC Y) (f : X ⟶ Y) :
    LCCompact (imageSubobject f : P.RAb) :=
  (hX.image hY f).iso (imageSubobjectIso f).symm

namespace LCDiscrete

theorem of_mono (hY : LCDiscrete Y) (f : X ⟶ Y) [Mono f] : LCDiscrete X :=
  ((hY.lc.ses_cokernel f (hY.closed _)).discrete.mp hY).1

theorem of_epi (hX : LCDiscrete X) (f : X ⟶ Y) [Epi f] : LCDiscrete Y :=
  have hY := (hX.lc.quotient_iff f).mpr (hX.closed _)
  ((hX.lc.ses_kernel hY f).discrete.mp hX).2

theorem iso (hX : LCDiscrete X) (e : X ≅ Y) : LCDiscrete Y := hX.of_epi e.hom

theorem sub (hX : LCDiscrete X) (S : Subobject X) : LCDiscrete (S : P.RAb) :=
  hX.of_mono S.arrow

theorem image (hX : LCDiscrete X) (f : X ⟶ Y) : LCDiscrete (image f) :=
  hX.of_epi (factorThruImage f)

theorem imageSub (hX : LCDiscrete X) (f : X ⟶ Y) :
    LCDiscrete (imageSubobject f : P.RAb) :=
  (hX.image f).iso (imageSubobjectIso f).symm

theorem limit_inf {S : Subobject X} (hS : LCDiscrete (S : P.RAb))
    (hB : B.IsLC) (hc : LCClosed S) :
    Tendsto (fun r => h (S.part ⊓ B.ball r) 0) (𝓝[>] 0) (𝓝 0) := by
  have hi := hB.subgroup S ((hB.isClosed_iff S).mpr hc)
  refine (hi.tendsto_zero (hS.vol_ne_bot 0)).congr' (Eventually.of_forall fun r => ?_)
  change h ((B.ball r).preimage S.arrow) 0 = _
  rw [← h_image_zero _ S.arrow, Part.image_preimage]
  rfl

theorem limit_image (hY : LCDiscrete Y) (hB : B.IsLC) (f : Y ⟶ X)
    (hc : LCClosed (imageSubobject f)) :
    Tendsto (fun r => h (((⊤ : Y.Part).image f) ⊓ B.ball r) 0) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Subobject.part_image] using (hY.imageSub f).limit_inf hB hc

end LCDiscrete

/-! ## Relative finite subgroup length -/

omit [P.Saturated] in
theorem entropy_between {S T : Subobject X} (hST : S ≤ T) :
    (cokernel (S.ofLE T hST)).entropy = h T.part S.part := by
  let i := S.ofLE T hST
  rw [entropy, ← h_preimage_of_epi _ _ (cokernel.π i), Part.preimage_top]
  change h ⊤ ((⊥ : (cokernel i).Part).preimage _) = _
  rw [← Subobject.part_kernel, ker_coker, Subobject.part_image,
    ← h_image_of_mono _ _ T.arrow, ← Part.image_comp]
  unfold i
  rw [Subobject.ofLE_arrow]
  rfl

theorem LC.vol_between (hX : LC X) {S T : Subobject X} (hST : S ≤ T)
    (h : vol S.part ≠ ⊥ ∨ LCFinite (cokernel (S.ofLE T hST))) :
    vol T.part = vol S.part + (cokernel (S.ofLE T hST)).entropy := by
  unfold LCFinite at h
  rw [entropy_between hST] at h ⊢
  rw [add_comm]
  apply le_antisymm (vol_le h)
  exact (hX.pad_sub T.part S.part).trans
    (vol_mono ((Part.sub_mono le_rfl (Subobject.part_mono hST)).trans
      T.isGroup_part.sub_self.le))

theorem LC.finite_between (hX : LC X) {S T : Subobject X} (hST : S ≤ T)
    (hS : vol S.part ≠ ⊥) (hT : vol T.part ≠ ⊤) :
    LCFinite (cokernel (S.ofLE T hST)) := by
  have hf : EFin (vol T.part) :=
    ⟨vol_ne_bot_mono (Subobject.part_mono hST) hS, hT⟩
  rw [hX.vol_between hST (.inl hS), EFin.plus, EFin.enn] at hf
  exact hf.2

/-! ## Categorical closure properties -/

open scoped ZeroObject

namespace LCCompact

omit [P.Saturated] in
theorem of_isZero (hz : IsZero X) : LCCompact X := (LCFinite.of_isZero hz).compact

instance : (LCCompact (P := P)).ContainsZero :=
  ⟨0, isZero_zero _, of_isZero (isZero_zero _)⟩

instance : (LCCompact (P := P)).IsClosedUnderIsomorphisms where
  of_iso e h := h.iso e

theorem biprod (hX : LCCompact X) (hY : LCCompact Y) : LCCompact (X ⊞ Y) :=
  (LC.ses_inl hX.lc hY.lc).compact.mpr ⟨hX,hY⟩

theorem prod (hX : LCCompact X) (hY : LCCompact Y) : LCCompact (X.prod Y) :=
  (hX.biprod hY).iso
    ((BinaryBiproduct.isLimit X Y).conePointUniqueUpToIso (RAb.prodIsLimit X Y))

instance : (LCCompact (P := P)).IsClosedUnderBinaryProducts :=
  LCCompact.closed_of_biprod biprod

end LCCompact


namespace LCDiscrete

omit [P.Saturated] in
theorem of_isZero (hz : IsZero X) : LCDiscrete X := (LCFinite.of_isZero hz).discrete

instance : (LCDiscrete (P := P)).ContainsZero :=
  ⟨0, isZero_zero _, of_isZero (isZero_zero _)⟩

instance : (LCDiscrete (P := P)).IsClosedUnderSubobjects where
  prop_of_mono f _ h := h.of_mono f

instance : (LCDiscrete (P := P)).IsClosedUnderQuotients where
  prop_of_epi f _ h := h.of_epi f

theorem biprod (hX : LCDiscrete X) (hY : LCDiscrete Y) : LCDiscrete (X ⊞ Y) :=
  (LC.ses_inl hX.lc hY.lc).discrete.mpr ⟨hX,hY⟩

theorem prod (hX : LCDiscrete X) (hY : LCDiscrete Y) : LCDiscrete (X.prod Y) :=
  (hX.biprod hY).iso
    ((BinaryBiproduct.isLimit X Y).conePointUniqueUpToIso (RAb.prodIsLimit X Y))

instance : (LCDiscrete (P := P)).IsClosedUnderBinaryProducts :=
  LCDiscrete.closed_of_biprod biprod

end LCDiscrete

instance : (LC (P := P)).IsClosedUnderFiniteProducts := .mk'
instance : (LCDiscrete (P := P)).IsClosedUnderFiniteProducts := .mk'
instance : (LCCompact (P := P)).IsClosedUnderFiniteProducts := .mk'

namespace LCFinite

variable (P)
omit [P.Saturated]

instance : (LCFinite (P := P)).ContainsZero :=
  ⟨0, isZero_zero _, of_isZero (isZero_zero _)⟩

instance : (LCFinite (P := P)).IsClosedUnderSubobjects where
  prop_of_mono f _ h := h.of_mono f

instance : (LCFinite (P := P)).IsClosedUnderQuotients where
  prop_of_epi f _ h := h.of_epi f

instance : (LCFinite (P := P)).IsClosedUnderExtensions where
  prop_X₂_of_shortExact s h₁ h₃ := by
    change _ ≠ _
    rw [entropy_exact s]
    exact ENNReal.add_ne_top.mpr ⟨h₁,h₃⟩

instance : (LCFinite (P := P)).IsClosedUnderBinaryProducts := by
  refine LCFinite.closed_of_biprod (fun {X Y} hX hY => ?_)
  exact LCFinite.prop_X₂_of_shortExact
    (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact hX hY

instance : (LCFinite (P := P)).IsClosedUnderFiniteProducts := .mk'

end LCFinite

example : Abelian (LCDiscrete (P := P)).FullSubcategory := inferInstance

instance : PreservesFiniteLimits (LCDiscrete (P := P)).ι :=
  have := (LCDiscrete (P := P)).preservesKernels_ι
  Functor.preservesFiniteLimits_of_preservesKernels _

instance : PreservesFiniteColimits (LCDiscrete (P := P)).ι :=
  have := (LCDiscrete (P := P)).preservesCokernels_ι
  Functor.preservesFiniteColimits_of_preservesCokernels _

example : Abelian (LCFinite (P := P)).FullSubcategory := inferInstance

instance : PreservesFiniteLimits (LCFinite (P := P)).ι :=
  have := (LCFinite (P := P)).preservesKernels_ι
  Functor.preservesFiniteLimits_of_preservesKernels _

instance : PreservesFiniteColimits (LCFinite (P := P)).ι :=
  have := (LCFinite (P := P)).preservesCokernels_ι
  Functor.preservesFiniteColimits_of_preservesCokernels _

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
