module

public import OAI.NumberTheory.BSD.C07.Profile.Raw
import OAI.NumberTheory.BSD.Prob.Label.Stage

/-!
# Functoriality of masks

* Changing the angle naming (`Masks.map`). An intertwining angle change
  gives `Masks.Raw.map`. A homeomorphism transfers the separator property.
  Kernels transform by pullback (`Profile.remap`).
* Morphisms respecting masks (`Masks.Respects`) carry slot and tape
  kernels into kernels; with injectivity on slots, the preimage of a kernel
  is exactly a kernel.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj MeasureTheory

namespace OAI.NumberTheory.BSD
open AC

variable {G H K : PhaseGroup}

theorem Z.continuous_remap {f : G → H} (hf : Continuous f) :
    Continuous (Z.remap f) :=
  Z.continuous_mk Z.continuous_t (hf.comp Z.continuous_g)

namespace Profile

/-- Pullback along a map of the angles. -/
def remap (P : Profile H) (f : G → H) (hf : Measurable f) : Profile G where
  toFun := P ∘ Z.remap f
  nonneg _ := P.nonneg _
  bounded := ⟨_, fun _ => P.le_height _⟩
  measurable := P.measurable.comp (Z.measurable_remap hf)
  compact := HasCompactSupport.of_support_subset_isCompact
    (Z.isCompact_preimage_t (P.compact.image Z.continuous_t))
    (fun z hz => ⟨Z.remap f z, subset_tsupport P hz, rfl⟩)

@[simp] theorem remap_apply (P : Profile H) (f : G → H) (hf : Measurable f) (z : Z G) :
    (P.remap f hf) z = P (Z.remap f z) := rfl

theorem remap_mono {P Q : Profile H} (h : P ≤ Q) (f : G → H) (hf : Measurable f) :
    P.remap f hf ≤ Q.remap f hf := fun _ => h _

theorem remap_cut (P : Profile H) (f : G → H) (hf : Measurable f) {F : Set (Z H)}
    (hF : MeasurableSet F) :
    (P.cut F).remap f hf = (P.remap f hf).cut (Z.remap f ⁻¹' F) := by
  ext z
  rw [remap_apply, cut_apply _ _ hF, cut_apply _ _ (Z.measurable_remap hf hF)]
  rfl

theorem remap_leftInverse {f : G → H} {g : H → G} (h : Function.LeftInverse g f)
    (hf : Measurable f) (hg : Measurable g) (P : Profile G) :
    (P.remap g hg).remap f hf = P := by
  ext z
  have hz : Z.remap g (Z.remap f z) = z := Z.ext rfl (h z.g)
  rw [remap_apply, remap_apply, hz]

theorem Lsc.remap {P : Profile H} (h : P.Lsc) {f : G → H} (hf : Continuous f) :
    (P.remap f hf.measurable).Lsc :=
  LowerSemicontinuous.comp (g := Z.remap f) h (Z.continuous_remap hf)

end Profile

theorem Box.remap_profile (B : Box) (f : G → H) (hf : Measurable f) :
    (B.profile H).remap f hf = B.profile G := by
  ext z
  rw [Profile.remap_apply, Box.profile_apply, Box.profile_apply]
  rfl

namespace LayerLaw

@[simp] theorem map_id (L : LayerLaw G) :
    L.map id measurable_id = L :=
  LayerLaw.ext Measure.map_id

theorem map_map (L : LayerLaw G) {f : G → H} {g : H → K} (hf : Measurable f)
    (hg : Measurable g) :
    (L.map f hf).map g hg = L.map (g ∘ f) (hg.comp hf) :=
  LayerLaw.ext (Measure.map_map ((Z.measurable_remap hg).prodMap measurable_id)
    ((Z.measurable_remap hf).prodMap measurable_id))

end LayerLaw

namespace Masks

variable {A : AC} {pr : Set Nat.Primes} {x y z : RDiag A pr}
variable (M : Masks x G)

/-! ## Changing the phase labels -/

section map

variable (f : G → H) (hf : Measurable f)

theorem law_map : (M.map f hf).law = M.law.map f hf := rfl

theorem label_map (B : Box) (w : ℝ) :
    (M.map f hf).label B w = (M.label B w).map (Z.remap f) := rfl

theorem part_map (B : Box) (w : ℝ) {F : Set (Z H)} (hF : MeasurableSet F) :
    (M.map f hf).part B w F = M.part B w (Z.remap f ⁻¹' F) :=
  Label.ev_map _ (Z.measurable_remap hf) hF

theorem mask_map (B : Box) (w : ℝ) {F : Set (Z H)} (hF : MeasurableSet F) :
    (M.map f hf).mask B w F = M.mask B w (Z.remap f ⁻¹' F) :=
  congrArg Cell.no (Label.cell_map _ (Z.measurable_remap hf) hF)

@[simp] theorem map_id : M.map id measurable_id = M :=
  Masks.ext M.law.map_id (funext fun _ => funext fun _ => Label.map_id _)

theorem map_map {f : G → H} {g : H → K} (hf : Measurable f) (hg : Measurable g) :
    (M.map f hf).map g hg = M.map (g ∘ f) (hg.comp hf) :=
  Masks.ext (M.law.map_map hf hg) (funext fun _ => funext fun _ =>
    Label.map_map _ (Z.measurable_remap hg) (Z.measurable_remap hf))

theorem slotKer_map (B : Box) (w : ℝ) (P : Profile H) :
    (M.map f hf).slotKer B w P = M.slotKer B w (P.remap f hf) := by
  unfold slotKer
  refine iInf_congr fun C => iInf_congr fun _ => iInf_congr fun _ => ?_
  rw [mask_map _ _ _ _ _ (measurableSet_testSet C P)]
  rfl

theorem slotCost_map (B : Box) (w : ℝ) (P : Profile H) :
    (M.map f hf).slotCost B w P = M.slotCost B w (P.remap f hf) := by
  unfold slotCost
  rw [slotKer_map]

theorem slotGood_map (B : Box) (P : Profile H) :
    (M.map f hf).SlotGood B P ↔ M.SlotGood B (P.remap f hf) := by
  simp only [SlotGood, slotKer_map]

theorem tapeKer_map (w : ℝ) (P : Profile H) :
    (M.map f hf).tapeKer w P = M.tapeKer w (P.remap f hf) := by
  simp only [tapeKer, slotKer_map]

theorem isActual_map [A.Tensor] (v : A.Place) (d w : ℝ) (P : Profile H) (X) :
    (M.map f hf).IsActual v d w P X ↔ M.IsActual v d w (P.remap f hf) X := by
  simp only [IsActual, slotKer_map]

theorem actualKer_map [A.Tensor] (v : A.Place) (d w : ℝ) (P : Profile H) :
    (M.map f hf).actualKer v d w P = M.actualKer v d w (P.remap f hf) := by
  simp only [actualKer, isActual_map]

end map

section
variable {M} [A.Tensor] {V : PlaceEnv A pr} {R : Rot V G} {S : Rot V H}

theorem Base.map (h : M.Base V) (f : G → H) (hf : Measurable f) :
    (M.map f hf).Base V where
  pre := h.pre
  res hle w := (h.res hle w).map (Z.measurable_remap hf)
  srad B p _ _ hle := (h.srad B p hle).map (Z.measurable_remap hf)
  len_part B w F hF := by
    rw [part_map _ _ _ _ _ hF, law_map, LayerLaw.map_project_box, Measure.real,
      Measure.map_apply (Z.measurable_remap hf) hF]
    exact h.len_part B w _ (Z.measurable_remap hf hF)

theorem Special.map (h : M.Special V) (f : G → H) (hf : Measurable f) :
    (M.map f hf).Special V where
  toBase := h.toBase.map f hf
  split_spec p B w d F hF := by
    rw [part_map _ _ _ _ _ hF, mask_map _ _ _ _ _ hF]
    exact h.split_spec p B w d _ (Z.measurable_remap hf hF)

theorem Raw.map (h : M.Raw R) (f : G → H) (hf : Measurable f)
    (hr : ∀ p e (g : G), f (g * R.h p e) = f g * S.h p e) :
    (M.map f hf).Raw S where
  toSpecial := h.toSpecial.map f hf
  align p i d B C hc w e F hF := by
    have hh (g : G) (n : ℤ) : f (g * R.h p e ^ n) = f g * S.h p e ^ n := by
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [zpow_add, zpow_add, zpow_one, zpow_one, ← mul_assoc, hr, ih, mul_assoc]
      | pred n ih =>
        apply mul_right_cancel (b := S.h p e)
        rw [← hr, mul_assoc, zpow_sub, zpow_one, inv_mul_cancel_right, ih, mul_assoc, zpow_sub,
          zpow_one, inv_mul_cancel_right]
    have eq : Z.remap f ⁻¹' ((· * S.α p e ^ i) ⁻¹' F) =
        (· * R.α p e ^ i) ⁻¹' (Z.remap f ⁻¹' F) := by
      ext z
      simp only [Set.mem_preimage]
      have he : Z.remap f z * S.α p e ^ i = Z.remap f (z * R.α p e ^ i) := by
        ext <;> simp [hh]
      rw [he]
    unfold specMask
    rw [mask_map _ _ _ _ _ ((measurable_id'.mul_const _) hF), mask_map _ _ _ _ _ hF, eq]
    exact h.align p hc w e (Z.measurable_remap hf hF)

end

theorem Sep.map_homeo {M : Masks x G} (h : M.Sep) (e : G ≃ₜ H) :
    (M.map e e.continuous.measurable).Sep := by
  intro F U hF hU hFU I
  obtain ⟨C, hC⟩ := h _ _ (e.isCompact_preimage.mpr hF) (hU.preimage e.continuous)
    (Set.preimage_mono hFU) I
  refine ⟨C, fun B he => ?_⟩
  obtain ⟨P, hFP, hPU, hc, hg, hp⟩ := hC B he
  let hem := e.symm.continuous.measurable
  have eq (D : Set H) (hD : MeasurableSet D) :
      (B.profile H).cut (Z.g ⁻¹' D) =
        ((B.profile G).cut (Z.g ⁻¹' (e ⁻¹' D))).remap e.symm hem := by
    rw [Profile.remap_cut _ _ _ (Z.continuous_g.measurable (e.continuous.measurable hD)),
      B.remap_profile]
    congr 1
    ext z
    simp
  refine ⟨P.remap e.symm hem, ?_, ?_, hc.remap e.symm.continuous, ?_⟩
  · rw [eq F hF.measurableSet]
    exact Profile.remap_mono hFP _ _
  · rw [eq U hU.measurableSet]
    exact Profile.remap_mono hPU _ _
  · rw [slotGood_map, slotCost_map, Profile.remap_leftInverse e.symm_apply_apply]
    exact ⟨hg, hp⟩

/-! ## Morphisms -/

theorem respects_id : M.Respects M x.id :=
  fun _ _ => Label.intertwines_id _

namespace Respects

variable {M} {N : Masks y G} {O : Masks z G} {a : x ⟶ᴰ y} {b : y ⟶ᴰ z}

theorem comp (hb : N.Respects O b) (ha : M.Respects N a) :
    M.Respects O (b ∘ᴰ a) :=
  fun B w => (hb B w).comp (ha B w)

theorem iso_symm {e : x ≅ᴰ y} (h : M.Respects N e.hom) :
    N.Respects M e.symm.hom :=
  fun B w => Label.Intertwines.iso_symm (e := (e.slot B w).fiber) (h B w)

theorem map (h : M.Respects N a) (f : G → H) (hf : Measurable f) :
    (M.map f hf).Respects (N.map f hf) a :=
  fun B w => (h B w).map (Z.measurable_remap hf)

variable (h : M.Respects N a)
include h

theorem map_part_le (B : Box) (w : ℝ) (F : Set (Z G)) :
    (a.slot B w).fiber.map (M.part B w F) ≤ N.part B w F :=
  (h B w).ev F

theorem map_mask_le (B : Box) (w : ℝ) (F : Set (Z G)) :
    (a.slot B w).fiber.map (M.mask B w F) ≤ N.mask B w F :=
  ((h B w).cell F).2

omit h in
private theorem comap_slotKer_eq (B : Box) (w : ℝ) (P : Profile G) :
    (a.slot B w).fiber.comap (N.slotKer B w P) =
      ⨅ (C : Box) (hle : C ≤ B) (_ : C.h < B.h),
        (x.res hle w).fiber.comap ((a.slot C w).fiber.comap (N.mask C w (testSet C P))) := by
  simp only [slotKer, Hom.comap_iInf]
  refine iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => ?_
  rw [← Hom.comp_comap, ← Bundle.Hom.comp_fiber, ← a.natural_res,
      Bundle.Hom.comp_fiber, Hom.comp_comap]

omit h in
private theorem comap_tapeKer_eq (w : ℝ) (P : Profile G) :
    (a.tape w).fiber.comap (N.tapeKer w P) =
      ⨅ B : Box, (x.eval B w).fiber.comap ((a.slot B w).fiber.comap (N.slotKer B w P)) := by
  rw [tapeKer, Hom.comap_iInf]
  refine iInf_congr fun _ => ?_
  rw [← Hom.comp_comap, ← Bundle.Hom.comp_fiber, ← a.natural_eval,
      Bundle.Hom.comp_fiber, Hom.comp_comap]

theorem map_slotKer_le (B : Box) (w : ℝ) (P : Profile G) :
    (a.slot B w).fiber.map (M.slotKer B w P) ≤ N.slotKer B w P := by
  rw [Hom.gc, comap_slotKer_eq, slotKer]
  exact iInf_mono fun C => iInf_mono fun hle => iInf_mono fun _ =>
    (x.res hle w).fiber.comap_mono ((Hom.gc _ _ _).mp (h.map_mask_le C w _))

theorem map_tapeKer_le (w : ℝ) (P : Profile G) :
    (a.tape w).fiber.map (M.tapeKer w P) ≤ N.tapeKer w P := by
  rw [Hom.gc, comap_tapeKer_eq, tapeKer]
  exact iInf_mono fun B => (x.eval B w).fiber.comap_mono ((Hom.gc _ _ _).mp (h.map_slotKer_le B w P))

theorem comap_slotKer (B : Box) {w : ℝ} (ha : ∀ B, Function.Injective (a.slot B w).fiber)
    (P : Profile G) :
    (a.slot B w).fiber.comap (N.slotKer B w P) = M.slotKer B w P := by
  rw [comap_slotKer_eq, slotKer]
  refine iInf_congr fun C => iInf_congr fun _ => iInf_congr fun _ => ?_
  have he : (a.slot C w).fiber.comap (N.mask C w (testSet C P)) = M.mask C w (testSet C P) :=
    (((h C w).push_mono (ha C)).no _).symm
  rw [he]

theorem comap_tapeKer {w : ℝ} (ha : ∀ B, Function.Injective (a.slot B w).fiber)
    (P : Profile G) :
    (a.tape w).fiber.comap (N.tapeKer w P) = M.tapeKer w P := by
  rw [comap_tapeKer_eq, tapeKer]
  exact iInf_congr fun B => by rw [h.comap_slotKer B ha]

end Respects
end Masks
end OAI.NumberTheory.BSD
