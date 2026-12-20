module

public import OAI.NumberTheory.BSD.C14.Dual.Sat
public import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Dual cuts and strict arrows

Integral isomorphisms preserve rationality and fee. Strict arrows identify
rational cuts above the dual kernel and rational cuts below the dual image,
preserving fee offsets. Dual-clear cuts are closed under lattice operations
and (between neutral bundles) arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Bundle
open HeckeWeil.AR ShaFiniteness Stage Obj OrderDual Function
open scoped HeckeWeil.AR.DualLen

variable {A : AC} {B D : A.Bundle} {X : B.DCut} {Y : D.DCut}

namespace Hom

variable (f : B ⟶ᵦ D)

theorem dgood_dmap_iff_of_dker_le (hk : f.fiber.dker ≤ Y) :
    B.DGood (f.fiber.dmap Y) ↔ D.DGood Y :=
  ⟨fun h => by
    simpa only [Obj.Hom.dcomap_dmap, sup_eq_right.mpr hk] using h.dcomap f,
   fun h => h.dmap f⟩

theorem dgood_dcomap_iff_of_le_drange (hk : X ≤ f.fiber.drange) :
    D.DGood (f.fiber.dcomap X) ↔ B.DGood X :=
  f.good_map_iff_of_ker_le hk

theorem dgood_dmap_iff (hf : Surjective f.fiber) :
    B.DGood (f.fiber.dmap Y) ↔ D.DGood Y :=
  f.good_comap_iff hf

theorem dgood_dcomap_iff (hf : Injective f.fiber) :
    D.DGood (f.fiber.dcomap X) ↔ B.DGood X :=
  f.good_map_iff hf

theorem fee_dmap_of_strict (hs : f.IsStrict) (hy : D.DGood Y) :
    B.fee (f.fiber.dmap Y) = D.fee (f.fiber.dker ⊔ Y) - D.fee f.fiber.dker := by
  simp only [fee, Obj.Hom.ofDual_dmap, ofDual_sup, Obj.Hom.ofDual_dker]
  rw [hs.mass_eq, f.price_comap_of_strict hs hy.good]
  abel

theorem fee_dcomap_of_strict (hs : f.IsStrict) (hx : B.DGood X) :
    D.fee (f.fiber.dcomap X) = D.fee f.fiber.dker + B.fee (f.fiber.drange ⊓ X) := by
  rw [← Obj.Hom.dmap_dcomap, f.fee_dmap_of_strict hs (hx.dcomap f)]
  rw [sup_eq_right.mpr (f.fiber.dker_le_dcomap X)]; abel

theorem fee_dmap (hf : Surjective f.obj) (hy : D.DGood Y) :
    B.fee (f.fiber.dmap Y) = D.fee Y := by
  rw [f.fee_dmap_of_strict (f.isStrict_of_surjective hf) hy,
    Obj.Hom.dker_eq_bot.mpr (Obj.Hom.injective_dapply.mpr (f.surjective_fiber hf)),
    fee_bot, bot_sup_eq, sub_zero]

theorem fee_dcomap (hs : f.IsStrict) (hf : Injective f.obj) (X : B.DCut) :
    D.fee (f.fiber.dcomap X) = D.fee f.fiber.dker + B.fee X := by
  simp only [fee, Obj.Hom.ofDual_dcomap, Obj.Hom.ofDual_dker, f.price_map hs hf]
  rw [hs.mass_eq, Obj.Hom.ker_eq_bot.mpr (f.injective_iff.mpr hf), price_bot]
  abel

end Hom

namespace Iso

variable (e : B ≅ᵦ D)

@[simp] theorem dgood_dmap (Y : D.DCut) : B.DGood (e.fiber.hom.dmap Y) ↔ D.DGood Y :=
  e.good_comap _

@[simp] theorem dgood_dcomap (X : B.DCut) : D.DGood (e.fiber.hom.dcomap X) ↔ B.DGood X :=
  e.good_map _

@[simp] theorem fee_dmap (Y : D.DCut) : B.fee (e.fiber.hom.dmap Y) = D.fee Y := by
  rw [fee, e.mass_eq, Obj.Hom.ofDual_dmap, e.price_comap]; rfl

@[simp] theorem fee_dcomap (X : B.DCut) : D.fee (e.fiber.hom.dcomap X) = B.fee X := by
  rw [fee, ← e.mass_eq, Obj.Hom.ofDual_dcomap, e.price_map]; rfl

@[simp] theorem cost_dmap (Y : D.DCut) : B.cost (e.fiber.hom.dmap Y) = D.cost Y := by
  classical
  rw [cost, cost, fee_dmap]
  exact if_congr (e.dgood_dmap Y) rfl rfl

@[simp] theorem cost_dcomap (X : B.DCut) : D.cost (e.fiber.hom.dcomap X) = B.cost X := by
  classical
  rw [cost, cost, fee_dcomap]
  exact if_congr (e.dgood_dcomap X) rfl rfl

end Iso

/-! ### Subquotients

Keep primal names (`B.quot` at a primal cut gives the sub-bundle
in the dual orientation, `B.sub` the quotient bundle).
-/

section
variable (B)

theorem DGood.mass_quot {B : A.Bundle} {X : B.DCut} (hx : B.DGood X) :
    (B.quot (ofDual X) hx).mass = B.fee X :=
  B.mass_quot ..

theorem DGood.rank_quot {B : A.Bundle} {X : B.DCut} (hx : B.DGood X) :
    (B.quot (ofDual X) hx).rank = len X :=
  B.rank_quot ..

variable {U : B.Cut} (hu : B.Good U)

theorem fee_proj_dmap {Z : U.quot.DCut} (hz : (B.quot U hu).DGood Z) :
    B.fee (U.proj.dmap Z) = (B.quot U hu).fee Z :=
  (B.proj U hu).fee_dmap (B.sat U).proj_surjective hz

theorem fee_proj_dcomap (hx : B.DGood X) :
    (B.quot U hu).fee (U.proj.dcomap X) = B.fee (toDual U ⊓ X) := by
  have hz : (B.quot U hu).DGood (U.proj.dcomap X) := hx.dcomap (B.proj U hu)
  rw [← B.fee_proj_dmap hu hz, Obj.Hom.dmap_dcomap, Obj.Cut.drange_proj]

theorem fee_incl_dcomap (Z : U.sub.DCut) :
    B.fee (U.incl.dcomap Z) = B.fee (toDual U) + (B.sub U hu).fee Z := by
  rw [← Obj.Cut.dker_incl]
  exact (B.incl U hu).fee_dcomap (B.isStrict_incl hu) (B.sat U).incl_injective Z

theorem fee_incl_dmap (X : B.DCut) :
    (B.sub U hu).fee (U.incl.dmap X) = B.fee (toDual U ⊔ X) - B.fee (toDual U) := by
  rw [← Obj.Cut.dker_incl, ← Obj.Hom.dcomap_dmap,
    B.fee_incl_dcomap hu, Obj.Cut.dker_incl]
  abel

end

/-! ### Diamond inequality -/

namespace Hom

variable (f : B ⟶ᵦ D)

set_option backward.isDefEq.respectTransparency false in
/-- Sorting rebate across an integral arrow. -/
theorem fee_diamond (hy : D.DGood Y) (hx : B.DGood X) :
    D.fee (Y ⊓ f.fiber.dcomap X) + B.fee (X ⊔ f.fiber.dmap Y) ≤
      D.fee Y + B.fee X := by
  have h := (D.proj (ofDual Y) hy ∘ᵦ f).price_le _ hx.good
  rw [comp_fiber, proj_fiber, Obj.Hom.ker_comp, Obj.Cut.ker_proj, Obj.Hom.comp_map,
    D.price_proj_map _ (hx.good.map f)] at h
  simp only [fee, ofDual_inf, ofDual_sup, Obj.Hom.ofDual_dcomap, Obj.Hom.ofDual_dmap]
  cash only [h]

theorem cost_diamond (Y : D.DCut) (X : B.DCut) :
    D.cost (Y ⊓ f.fiber.dcomap X) + B.cost (X ⊔ f.fiber.dmap Y) ≤
      D.cost Y + B.cost X := by
  by_cases hy : D.DGood Y
  · by_cases hx : B.DGood X
    · rw [hy.cost_eq, hx.cost_eq, (hy.inf (hx.dcomap f)).cost_eq,
        (hx.sup (hy.dmap f)).cost_eq, ← WithTop.coe_add, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (f.fee_diamond hy hx)
    · simp [(B.cost_eq_top X).mpr hx]
  · simp [(D.cost_eq_top Y).mpr hy]


theorem fee_add_dmap_le (hy : D.DGood Y) :
    D.fee (Y ⊓ f.fiber.dker) + B.fee (f.fiber.dmap Y) ≤ D.fee Y := by
  simpa using f.fee_diamond hy B.dgood_bot

theorem cost_add_dmap_le (Y : D.DCut) :
    D.cost (Y ⊓ f.fiber.dker) + B.cost (f.fiber.dmap Y) ≤ D.cost Y := by
  simpa using f.cost_diamond Y ⊥

theorem fee_dmap_le (hf : Surjective f.fiber) (hy : D.DGood Y) :
    B.fee (f.fiber.dmap Y) ≤ D.fee Y := by
  simpa [Obj.Hom.dker_eq_bot.mpr (Obj.Hom.injective_dapply.mpr hf)] using
    f.fee_add_dmap_le hy

theorem fee_dmap_le_of_neutral (hD : D.Neutral) (hy : D.DGood Y) :
    B.fee (f.fiber.dmap Y) ≤ D.fee Y :=
  (le_add_of_nonneg_left (hD.fee_nonneg (hy.inf f.dgood_dker))).trans
    (f.fee_add_dmap_le hy)

theorem fee_dker_add_drange :
    D.fee f.fiber.dker + B.fee f.fiber.drange ≤ D.mass := by
  simpa using f.fee_add_dmap_le D.dgood_top

theorem isStrict_iff_fee :
    f.IsStrict ↔ D.fee f.fiber.dker + B.fee f.fiber.drange = D.mass := by
  rw [f.isStrict_iff, fee, fee, Obj.Hom.ofDual_dker, Obj.Hom.ofDual_drange]
  constructor <;> intro h <;> cash only [h]

end Hom

/-! ### Neutrality -/

theorem Neutral.dclear_bot (h : B.Neutral) : B.DClear ⊥ := h.clear_top
theorem Neutral.dclear_top (h : B.Neutral) : B.DClear ⊤ := h.clear_bot

theorem isClosed_dclear (B : A.Bundle) : IsClosed {X | B.DClear X} :=
  B.isClosed_clear

namespace DClear

theorem inf {Z : B.DCut} (hx : B.DClear X) (hz : B.DClear Z) :
    B.DClear (X ⊓ Z) := hx.clear.sup hz.clear

theorem sup {Z : B.DCut} (hx : B.DClear X) (hz : B.DClear Z) :
    B.DClear (X ⊔ Z) := hx.clear.inf hz.clear

theorem dmap (hx : B.DClear X) (f : D ⟶ᵦ B) (hd : D.Neutral) :
    D.DClear (f.fiber.dmap X) :=
  hx.clear.comap f hd

theorem dcomap (hx : B.DClear X) (f : B ⟶ᵦ D) (hd : D.Neutral) :
    D.DClear (f.fiber.dcomap X) :=
  hx.clear.map f hd

end DClear

theorem Hom.dclear_dker (f : B ⟶ᵦ D) (hb : B.Neutral) (hd : D.Neutral) :
    D.DClear f.fiber.dker :=
  f.clear_range hb hd

theorem Hom.dclear_drange (f : B ⟶ᵦ D) (hb : B.Neutral) (hd : D.Neutral) :
    B.DClear f.fiber.drange :=
  f.clear_ker hb hd

@[simp] theorem Iso.dclear_dmap (e : B ≅ᵦ D) (Y : D.DCut) :
    B.DClear (e.fiber.hom.dmap Y) ↔ D.DClear Y := by
  simp [DClear, Clear, e.neutral_iff]

@[simp] theorem Iso.dclear_dcomap (e : B ≅ᵦ D) (X : B.DCut) :
    D.DClear (e.fiber.hom.dcomap X) ↔ B.DClear X := by
  simp [DClear, Clear, e.neutral_iff]

end OAI.NumberTheory.BSD.AC.Bundle
