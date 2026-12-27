module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GaugeQuotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Products
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Small
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ObjectProperty.SES
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.ObjectProperty.Kernels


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


variable {X Y Z : P.RAb} {B : Gauge X} {C : Gauge Y}

/-! ### Products and isomorphisms -/

namespace Gauge.IsLC

theorem prod (hB : B.IsLC) (hC : C.IsLC) : (B.prod C).IsLC := by
  intro s hs ε hε
  filter_upwards [eventually_ge_atTop (0:ℝ), hB _ hs _ (half_pos hε),
    hC _ hs _ (half_pos hε)] with t ht hb hc
  have e := h_prod (B.ball t) (B.ball s) (C.ball t) (C.ball s)
  refine e.trans_le ((add_le_add hb hc).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, add_halves]

end Gauge.IsLC

theorem Gauge.isClosed_iso (C : Gauge Y) (f : X ⟶ Y) [IsIso f] :
    C.IsClosed (Subobject.mk f) := by
  rw [Subobject.mk_eq_top_of_isIso]
  exact C.isClosed_top

namespace LC

theorem prod (hX : LC X) (hY : LC Y) : LC (X.prod Y) :=
  (hX.isLC.prod hY.isLC).lc

theorem of_iso (hY : LC Y) (f : X ⟶ Y) [IsIso f] : LC X :=
  (hY.isLC.induced f (hY.gauge.isClosed_iso f)).lc

theorem iso (hX : LC X) (e : X ≅ Y) : LC Y := hX.of_iso e.inv

theorem biprod (hX : LC X) (hY : LC Y) : LC (X ⊞ Y) :=
  (hX.prod hY).iso
    ((RAb.prodIsLimit X Y).conePointUniqueUpToIso (BinaryBiproduct.isLimit X Y))

theorem of_isZero (hz : IsZero X) : LC X := (LCFinite.of_isZero hz).lc

open scoped ZeroObject in
instance : (LC (P := P)).ContainsZero :=
  ⟨0, isZero_zero _, of_isZero (isZero_zero _)⟩

instance : (LC (P := P)).IsClosedUnderIsomorphisms where
  of_iso e h := h.iso e

instance : (LC (P := P)).IsClosedUnderBinaryProducts :=
  LC.closed_of_biprod biprod

end LC

variable [P.Saturated]

/-! ### Automatic continuity and boundedness -/

namespace Gauge.IsLC

theorem continuous (hB : B.IsLC) (hC : C.IsLC) (f : X ⟶ Y) :
    B.Cont C.toBalls f := by
  intro t ht
  simp only [h_image]
  exact hB.tendsto_zero ((hC.positive ht).preimage f).ne_bot

theorem bounded (hB : B.IsLC) (D : Balls Y) (f : X ⟶ Y) (r : ℝ) :
    Tendsto (fun t => h ((B.ball r).image f) (D.ball t)) atTop (𝓝 0) := by
  simp only [h_image]
  apply hB.exhaustion (fun _ _ h => Part.preimage_mono f (D.ball_mono h))
  rw [← Part.preimage_iSup, D.exhaust, Part.preimage_top]

theorem h_image_ball (hB : B.IsLC) (hC : C.IsLC) (f : X ⟶ Y)
    (r : ℝ) {t : ℝ} (ht : 0 < t) :
    h ((B.ball r).image f) (C.ball t) ≠ ⊤ := by
  rw [h_image]
  exact hB.h_ball_pos ((hC.positive ht).preimage f).ne_bot r

theorem vol_image_ball_ne_top (hB : B.IsLC) (hY : LC Y) (f : X ⟶ Y) (r : ℝ) :
    vol ((B.ball r).image f) ≠ ⊤ :=
  vol_ne_top_of_h (hY.isLC.ball_ne_top 1) (hB.h_image_ball hY.isLC f r zero_lt_one)

end Gauge.IsLC

theorem LC.vol_preimage_ne_bot (hY : LC Y) (f : X ⟶ Y) {S : Y.Part}
    (hS : vol S ≠ ⊥) : vol (S.preimage f) ≠ ⊥ :=
  ((hY.positive_iff.mpr hS).preimage f).ne_bot

omit [P.Saturated] in
theorem CostPositive.of_preimage {f : X ⟶ Y} [Epi f] {A : Y.Part}
    (hA : CostPositive (A.preimage f)) : CostPositive A := by
  intro U y
  have : ((⊤ : X.Part).image f).has y := by rw [Part.image_top]; trivial
  obtain ⟨V, a, ⟨x,-,he⟩, ha⟩ :=
    ((Part.image_apply ..).mp this).small (by simp : (0:ℝ≥0∞) < ⊤)
  refine ne_top_of_le_ne_top ?_ (A.cost_le_res y a)
  rw [← he, ← Part.cost_preimage]
  exact ENNReal.add_ne_top.mpr ⟨ha.ne,hA x⟩

omit [P.Saturated] in
theorem CostPositive.image (f : X ⟶ Y) [Epi f] {A : X.Part}
    (hA : CostPositive A) : CostPositive (A.image f) :=
  .of_preimage (hA.mono (Part.image_le_iff_le_preimage.mp le_rfl))

theorem LC.vol_image_ne_bot (hX : LC X) (f : X ⟶ Y) [Epi f] {A : X.Part}
    (hA : vol A ≠ ⊥) : vol (A.image f) ≠ ⊥ :=
  ((hX.positive_iff.mpr hA).image f).ne_bot

/-! ### Intrinsic closedness -/

section
omit [P.Saturated]

theorem ker_coker (f : X ⟶ Y) :
    kernelSubobject (cokernel.π f) = imageSubobject f :=
  ((ShortComplex.exact_iff_image_eq_kernel _).mp (ShortComplex.exact_cokernel f)).symm

theorem ker_coker_sub (S : Subobject X) :
    kernelSubobject (cokernel.π S.arrow) = S := by
  rw [ker_coker, imageSubobject_mono, Subobject.mk_arrow]

end

namespace Gauge.IsLC

theorem isClosed_kernel (hB : B.IsLC) (hY : LC Y) (f : X ⟶ Y) :
    B.IsClosed (kernelSubobject f) :=
  (hB.continuous hY.isLC f).isClosed_kernel

theorem quotient_iff (hB : B.IsLC) (q : X ⟶ Y) [Epi q] :
    LC Y ↔ B.IsClosed (kernelSubobject q) :=
  ⟨fun hY => hB.isClosed_kernel hY q, fun h => (hB.quotient q h).lc⟩

theorem isClosed_iff (hB : B.IsLC) (S : Subobject X) :
    B.IsClosed S ↔ LCClosed S := by
  rw [LCClosed, hB.quotient_iff (cokernel.π _), ker_coker_sub]

theorem cl_indep (hB : B.IsLC) {B' : Gauge X} (hB' : B'.IsLC) (A : X.Part) :
    B.cl A = B'.cl A := by
  have h {B B' : Gauge X} (hB : B.IsLC) (hB' : B'.IsLC) : B.cl A ≤ B'.cl A := by
    simpa using (hB.continuous hB' (𝟙 X)).image_cl A
  exact le_antisymm (h hB hB') (h hB' hB)

theorem closed_iff (hB : B.IsLC) {B' : Gauge X} (hB' : B'.IsLC) (A : X.Part) :
    B.Closed A ↔ B'.Closed A := by
  rw [Balls.Closed, Balls.Closed, hB.cl_indep hB']

theorem closed_image_iff (hB : B.IsLC) (hC : C.IsLC) (i : X ⟶ Y) [Mono i]
    (hi : LCClosed (Subobject.mk i)) (A : X.Part) :
    C.Closed (A.image i) ↔ B.Closed A := by
  have hi' := (hC.isClosed_iff _).mpr hi
  rw [hB.closed_iff (hC.induced i hi')]
  exact (Balls.closed_induced_iff hi' A).symm

theorem closed_preimage_iff (hB : B.IsLC) (hC : C.IsLC) (q : X ⟶ Y) [Epi q] (A : Y.Part) :
    B.Closed (A.preimage q) ↔ C.Closed A := by
  have hq := hB.isClosed_kernel hC.lc q
  rw [hC.closed_iff (hB.quotient q hq)]
  exact (Balls.closed_quotient_iff _ q hq A).symm

end Gauge.IsLC

namespace LC

theorem quotient_iff (hX : LC X) (q : X ⟶ Y) [Epi q] :
    LC Y ↔ LCClosed (kernelSubobject q) := by
  rw [hX.isLC.quotient_iff q, hX.isLC.isClosed_iff]

theorem closed_image_iff (hY : LC Y) (f : X ⟶ Y) :
    LCClosed (imageSubobject f) ↔ LC (cokernel f) := by
  rw [hY.quotient_iff (cokernel.π _), ker_coker]

theorem closed_mk_iff (hY : LC Y) (i : X ⟶ Y) [Mono i] :
    LCClosed (Subobject.mk i) ↔ LC (cokernel i) := by
  rw [← hY.closed_image_iff, imageSubobject_mono]

theorem closed_kernel (hX : LC X) (hY : LC Y) (f : X ⟶ Y) :
    LCClosed (kernelSubobject f) :=
  (hX.isLC.isClosed_iff _).mp (hX.isLC.isClosed_kernel hY f)

theorem of_mono (hY : LC Y) (i : X ⟶ Y) [Mono i] (hi : LCClosed (Subobject.mk i)) : LC X :=
  (hY.isLC.induced i ((hY.isLC.isClosed_iff _).mpr hi)).lc

theorem sub (hX : LC X) (S : Subobject X) (hS : LCClosed S) : LC (S : P.RAb) :=
  (hX.isLC.subgroup S ((hX.isLC.isClosed_iff _).mpr hS)).lc

theorem kernel (hX : LC X) (hY : LC Y) (f : X ⟶ Y) : LC (kernel f) :=
  hX.of_mono _ (hX.closed_kernel hY f)

instance : (LC (P := P)).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f,s,hs,hX,hY⟩
    exact (kernel hX hY f).iso ((limit.isLimit _).conePointUniqueUpToIso hs)

theorem image (hY : LC Y) (f : X ⟶ Y) (hf : LCClosed (imageSubobject f)) :
    LC (image f) :=
  hY.of_mono _ hf

theorem closed_top (hX : LC X) : LCClosed (⊤ : Subobject X) :=
  (hX.isLC.isClosed_iff _).mp hX.gauge.isClosed_top

theorem closed_bot (hX : LC X) : LCClosed (⊥ : Subobject X) :=
  (hX.isLC.isClosed_iff _).mp hX.gauge.isClosed_bot

theorem closed_inf (hX : LC X) {S T : Subobject X} (hS : LCClosed S) (hT : LCClosed T) :
    LCClosed (S ⊓ T) := by
  rw [← hX.isLC.isClosed_iff] at hS hT ⊢
  exact hS.inf hT

theorem closed_iInf (hX : LC X) {ι : Sort*} {S : ι → Subobject X} (hS : ∀ i, LCClosed (S i)) :
    LCClosed (⨅ i, S i) :=
  (hX.isLC.isClosed_iff _).mp (.iInf fun i => (hX.isLC.isClosed_iff _).mpr (hS i))

theorem closed_push_iff (hY : LC Y) (i : X ⟶ Y) [Mono i] (hi : LCClosed (Subobject.mk i))
    (S : Subobject X) : LCClosed (S.push i) ↔ LCClosed S := by
  have hX := hY.of_mono i hi
  rw [← hX.isLC.isClosed_iff, ← hY.isLC.isClosed_iff, Balls.IsClosed,
    Subobject.part_push, hX.isLC.closed_image_iff hY.isLC i hi]
  rfl

theorem closed_pull_iff (hX : LC X) (hY : LC Y) (q : X ⟶ Y) [Epi q] (S : Subobject Y) :
    LCClosed (S.pull q) ↔ LCClosed S := by
  rw [← hX.isLC.isClosed_iff, ← hY.isLC.isClosed_iff, Balls.IsClosed,
    Subobject.part_pull, hX.isLC.closed_preimage_iff hY.isLC]
  rfl

theorem closed_pull (hX : LC X) (f : X ⟶ Y) (S : Subobject Y) (hS : LCClosed S) :
    LCClosed (S.pull f) := by
  have e : S.pull f = kernelSubobject (f ≫ cokernel.π S.arrow) := by
    apply Subobject.part_injective
    rw [Subobject.part_pull, Subobject.part_kernel, Part.preimage_comp,
      ← Subobject.part_kernel, ker_coker_sub]
  rw [e]
  exact hX.closed_kernel hS _

theorem closed_image_comp_iff (hZ : LC Z) (f : X ⟶ Y) (i : Y ⟶ Z) [Mono i]
    (hi : LCClosed (Subobject.mk i)) :
    LCClosed (imageSubobject (f ≫ i)) ↔ LCClosed (imageSubobject f) := by
  have e : imageSubobject (f ≫ i) = (imageSubobject f).push i := by
    apply Subobject.part_injective
    rw [Subobject.part_push, Subobject.part_image, Subobject.part_image, Part.image_comp]
  rw [e, hZ.closed_push_iff i hi]

end LC

/-! ### Strict short sequences -/

omit [P.Saturated] in
theorem image_exact {f : X ⟶ Y} {g : Y ⟶ Z} (h : ExactPair f g) :
    imageSubobject f = kernelSubobject g :=
  (ShortComplex.exact_iff_image_eq_kernel _).mp h.exact

namespace LC

theorem closed_of_exact (hY : LC Y) (hZ : LC Z) {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : ExactPair f g) : LCClosed (imageSubobject f) := by
  rw [image_exact h]
  exact hY.closed_kernel hZ g

theorem closed_mk_of_exact (hY : LC Y) (hZ : LC Z) {f : X ⟶ Y} [Mono f] {g : Y ⟶ Z}
    (h : ExactPair f g) : LCClosed (Subobject.mk f) := by
  rw [← imageSubobject_mono]
  exact hY.closed_of_exact hZ h

theorem of_exact (hY : LC Y) (hZ : LC Z) {f : X ⟶ Y} [Mono f] {g : Y ⟶ Z}
    (h : ExactPair f g) : LC X :=
  hY.of_mono f (hY.closed_mk_of_exact hZ h)

theorem ses (hY : LC Y) (hZ : LC Z) {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsSES f g) : LC.SES f g := by
  have := h.mono
  exact ⟨hY.of_exact hZ h.toExactPair,hY,hZ,h.zero,h.shortExact⟩

theorem ses_kernel (hX : LC X) (hY : LC Y) (q : X ⟶ Y) [Epi q] :
    LC.SES (kernel.ι q) q := hX.ses hY (.kernel q)

theorem ses_cokernel (hY : LC Y) (i : X ⟶ Y) [Mono i] (hi : LCClosed (Subobject.mk i)) :
    LC.SES i (cokernel.π i) :=
  hY.ses ((hY.closed_mk_iff i).mp hi) (.cokernel i)

theorem ses_sub (hX : LC X) (S : Subobject X) (hS : LCClosed S) :
    LC.SES S.arrow (cokernel.π S.arrow) := hX.ses hS (.cokernel _)

end LC

theorem IsLCForm.image_closed {f : X ⟶ Y} (hf : IsLCForm f) :
    LCClosed (imageSubobject f) :=
  (hf.tgt.closed_image_iff f).mpr hf.coker.lc

theorem IsForm.image_closed {f : X ⟶ Y} (hf : IsForm f) :
    LCClosed (imageSubobject f) := hf.isLCForm.image_closed

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ObjectProperty.SES.closed {f : X ⟶ Y} [Mono f] {g : Y ⟶ Z}
    (h : LC.SES f g) : LCClosed (Subobject.mk f) :=
  h.mid.closed_mk_of_exact h.right h.exact.pair

theorem Gauge.IsLC.closed_of_ses (hB : B.IsLC) {f : Y ⟶ X} [Mono f] {g : X ⟶ Z}
    (h : LC.SES f g) : B.IsClosed (Subobject.mk f) :=
  (hB.isClosed_iff _).mpr h.closed

theorem Gauge.IsLC.finiteVol_image_ball (hB : B.IsLC) (hY : LC Y)
    (q : X ⟶ Y) [Epi q] {r : ℝ} (hr : 0 < r) : FiniteVol ((B.ball r).image q) :=
  (hB.quotient q (hB.isClosed_kernel hY q)).finiteVol hr

theorem Gauge.IsLC.finiteVol_preimage_ball (hB : B.IsLC) (i : Y ⟶ X) [Mono i]
    (hi : LCClosed (Subobject.mk i)) {r : ℝ} (hr : 0 < r) :
    FiniteVol ((B.ball r).preimage i) :=
  (hB.induced i ((hB.isClosed_iff _).mpr hi)).finiteVol hr

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
