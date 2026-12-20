module

public import OAI.NumberTheory.BSD.C03.Sat

/-!
# Strict bundle arrows

A map is strict if its image is saturated (`Bundle.Hom.IsStrict`).
Rank and degree comparisons for images, inverse images and intervals.

-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

namespace Bundle
variable {A : AC} {B D E : A.Bundle}

namespace Hom

variable {X : B.Cut} {Y : D.Cut}

/-! ## Saturation -/

variable (f : B ⟶ᵦ D)

theorem isStrict_of_surjective (h : Surjective f.obj) : f.IsStrict :=
  TF.quot_range_of_surjective h

theorem isStrict_of_exact {g : D ⟶ᵦ E} (h : f.obj.Exact g.obj) : f.IsStrict :=
  E.free.quot_range h

@[simp] theorem id_isStrict (B : A.Bundle) : B.id.IsStrict :=
  B.id.isStrict_of_surjective surjective_id

@[simp] theorem zero_isStrict : (0 : B ⟶ᵦ D).IsStrict := by
  rw [IsStrict, zero_obj, Obj.Hom.range_zero]
  exact D.free.quot_bot

theorem sat_range_iff :
    D.sat f.fiber.range = f.obj.range ↔ f.IsStrict := by
  rw [← f.generic_range, D.sat_generic_iff]
  rfl

theorem surjective_iff :
    Surjective f.obj ↔ f.IsStrict ∧ Surjective f.fiber := by
  refine ⟨fun h => ⟨f.isStrict_of_surjective h, f.surjective_fiber h⟩,
          fun ⟨hs,hf⟩ => ?_⟩
  rw [← Obj.Hom.range_eq_top, ← f.sat_range_iff.mpr hs,
      Obj.Hom.range_eq_top.mpr hf, sat_top]

theorem bijective_iff :
    Bijective f.obj ↔ f.IsStrict ∧ Bijective f.fiber := by
  rw [Bijective, Bijective, f.surjective_iff, f.injective_iff, and_left_comm]

theorem exact_iff (g : D ⟶ᵦ E) :
    f.obj.Exact g.obj ↔ f.IsStrict ∧ f.fiber.Exact g.fiber := by
  constructor
  · intro he
    refine ⟨f.isStrict_of_exact he, ?_⟩
    rw [Obj.Hom.Exact, ← f.generic_range, ← g.generic_ker, he.range]
  · rintro ⟨hs,he⟩
    rw [Obj.Hom.Exact, ← f.sat_range_iff.mpr hs, he.range, sat_ker]

theorem short_iff (g : D ⟶ᵦ E) :
    f.obj.Short g.obj ↔ f.IsStrict ∧ g.IsStrict ∧ f.fiber.Short g.fiber := by
  rw [Obj.Hom.Short, Obj.Hom.Short, f.injective_iff,
      f.exact_iff, g.surjective_iff]
  exact ⟨fun ⟨a,⟨b,c⟩,d,e⟩ => ⟨b,d,a,c,e⟩,
         fun ⟨b,d,a,c,e⟩ => ⟨a,⟨b,c⟩,d,e⟩⟩

theorem short_fiber {g : D ⟶ᵦ E} (h : f.obj.Short g.obj) :
    f.fiber.Short g.fiber := ((f.short_iff g).mp h).2.2

theorem good_map_iff_of_ker_le (hk : f.fiber.ker ≤ X) :
    D.Good (f.fiber.map X) ↔ B.Good X :=
  ⟨fun h => by simpa only [Obj.Hom.comap_map, sup_eq_right.mpr hk] using h.comap f,
   fun h => h.map f⟩

namespace IsStrict
variable {f} {g : D ⟶ᵦ E}

theorem free_quot_range (h : f.IsStrict) : TF f.obj.range.quot := h

theorem sat_range (h : f.IsStrict) : D.sat f.fiber.range = f.obj.range :=
  f.sat_range_iff.mpr h

theorem surjective (h : f.IsStrict) (hf : Surjective f.fiber) :
    Surjective f.obj := f.surjective_iff.mpr ⟨h,hf⟩

theorem range_le (h : f.IsStrict) (g : E ⟶ᵦ D) :
    g.obj.range ≤ f.obj.range ↔ g.fiber.range ≤ f.fiber.range := by
  rw [← f.generic_range, ← g.generic_range, D.generic_le_iff h]

theorem comp_ker_le (hg : g.IsStrict) (hf : f.IsStrict)
    (hk : g.fiber.ker ≤ f.fiber.range) : (g ∘ᵦ f).IsStrict := by
  rw [IsStrict, comp_obj, Obj.Hom.range_comp]
  apply hf.free_quot_range.quot_map _ hg
  rw [← D.generic_le_iff hf, g.generic_ker, f.generic_range]
  exact hk

theorem comp_mono (hg : g.IsStrict) (hf : f.IsStrict)
    (hi : Injective g.obj) : (g ∘ᵦ f).IsStrict :=
  hg.comp_ker_le hf <| (Obj.Hom.ker_eq_bot.mpr (g.injective_iff.mpr hi)).trans_le bot_le

theorem of_comp_mono (h : (g ∘ᵦ f).IsStrict) (hi : Injective g.obj) : f.IsStrict := by
  have hc := h.free_quot_range.quot_comap g.obj
  rw [comp_obj, Obj.Hom.range_comp, Obj.Hom.comap_map_of_injective hi] at hc
  exact hc

theorem sat_map_of_ker_le (h : f.IsStrict) (hk : f.fiber.ker ≤ X) :
    D.sat (f.fiber.map X) = f.obj.map (B.sat X) := by
  by_cases hX : B.Good X
  · refine D.sat_eq ((B.free_quot_sat X).quot_map f.obj h ?_) ?_
    · rwa [B.le_sat_iff hX, f.generic_ker]
    · rw [f.generic_map, hX.generic_sat]
  · rw [B.sat_of_not_good hX,
        D.sat_of_not_good ((f.good_map_iff_of_ker_le hk).not.mpr hX), Obj.Hom.map_bot]

end IsStrict

theorem sat_map (h : f.IsStrict) (hi : Injective f.obj) (X : B.Cut) :
    D.sat (f.fiber.map X) = f.obj.map (B.sat X) :=
  h.sat_map_of_ker_le <| (Obj.Hom.ker_eq_bot.mpr (f.injective_iff.mpr hi)).trans_le bot_le

theorem isStrict_comp_of_surjective (h : Surjective f.obj) (g : D ⟶ᵦ E) :
    (g ∘ᵦ f).IsStrict ↔ g.IsStrict := by
  rw [IsStrict, IsStrict, comp_obj, Obj.Hom.range_comp,
      Obj.Hom.range_eq_top.mpr h, Obj.Hom.map_top]

theorem isStrict_of_leftInverse (g : D ⟶ᵦ B) (h : g ∘ᵦ f = B.id) : f.IsStrict := by
  apply f.isStrict_of_exact (g := f ∘ᵦ g - D.id)
  rw [Obj.Hom.exact_iff]
  intro y
  change _ ↔ (f.obj (g.obj y) - y = 0)
  rw [sub_eq_zero]
  constructor
  · rintro ⟨x,rfl⟩
    exact congrArg f.obj (congrArg (fun u => u.obj x) h)
  · exact fun e => ⟨_,e⟩

/-! ## Degree and image -/

theorem price_ker : B.price f.fiber.ker = A.dlen f.obj.ker := by rw [price_def, sat_ker]

theorem mass_eq : B.mass = B.price f.fiber.ker + A.dlen f.obj.range := by
  rw [price_ker, add_comm, A.dlen_range_add_ker]
  rfl

theorem price_excess :
    B.price f.fiber.ker + D.price f.fiber.range - B.mass =
      A.degree (f.obj.range.interval (D.sat f.fiber.range)) := by
  rw [f.mass_eq, add_sub_add_left_eq_sub]
  exact D.price_sub_dlen f.generic_range

theorem mass_le_price :
    B.mass ≤ B.price f.fiber.ker + D.price f.fiber.range := by
  rw [f.mass_eq, ← f.generic_range]
  gcongr
  exact D.dlen_le_price _

theorem mass_le_deg : ↑B.mass ≤ B.deg f.fiber.ker + D.deg f.fiber.range := by
  rw [f.good_ker.deg_eq, f.good_range.deg_eq, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact f.mass_le_price

theorem isStrict_iff_le :
    f.IsStrict ↔ B.price f.fiber.ker + D.price f.fiber.range ≤ B.mass := by
  rw [f.mass_eq, ← f.generic_range]
  simpa using (show f.IsStrict ↔ _ from D.saturated_iff)

theorem isStrict_iff :
    f.IsStrict ↔ B.mass = B.price f.fiber.ker + D.price f.fiber.range := by
  rw [f.isStrict_iff_le, le_antisymm_iff]
  exact ⟨fun h => ⟨f.mass_le_price,h⟩, And.right⟩

theorem IsStrict.mass_eq {f : B ⟶ᵦ D} (h : f.IsStrict) :
    B.mass = B.price f.fiber.ker + D.price f.fiber.range :=
  f.isStrict_iff.mp h

theorem isStrict_iff_deg :
    f.IsStrict ↔ ↑B.mass = B.deg f.fiber.ker + D.deg f.fiber.range := by
  rw [f.isStrict_iff, f.good_ker.deg_eq, f.good_range.deg_eq,
      ← WithBot.coe_add, WithBot.coe_eq_coe]

theorem price_range (h : f.IsStrict) :
    D.price f.fiber.range = B.mass - B.price f.fiber.ker := by rw [h.mass_eq]; abel

theorem price_eq (X : B.Cut) (hX : B.Good X) :
    B.price X = B.price (X ⊓ f.fiber.ker) + A.dlen (f.obj.map (B.sat X)) := by
  rw [price_def, price_def, B.sat_inf hX f.good_ker, sat_ker,
      add_comm, A.dlen_rank]

theorem price_le (X : B.Cut) (hX : B.Good X) :
    B.price X ≤ B.price (X ⊓ f.fiber.ker) + D.price (f.fiber.map X) := by
  rw [f.price_eq X hX]
  gcongr
  simpa only [f.generic_map, hX.generic_sat] using D.dlen_le_price (f.obj.map (B.sat X))

theorem deg_le (X : B.Cut) :
    B.deg X ≤ B.deg (X ⊓ f.fiber.ker) + D.deg (f.fiber.map X) := by
  by_cases h : B.Good X
  · rw [h.deg_eq, (h.inf f.good_ker).deg_eq, (h.map f).deg_eq, ← WithBot.coe_add,
        WithBot.coe_le_coe]
    exact f.price_le X h
  · rw [B.deg_of_not_good h]
    exact bot_le

theorem sat_map_iff (hX : B.Good X) :
    D.sat (f.fiber.map X) = f.obj.map (B.sat X) ↔
    B.price X = B.price (X ⊓ f.fiber.ker) + D.price (f.fiber.map X) := by
  rw [f.price_eq X hX, add_right_inj, D.price_def]
  have he : len (f.obj.map (B.sat X)) = len (D.sat (f.fiber.map X)) := by
    rw [← D.len_generic, f.generic_map, hX.generic_sat, (hX.map f).len_sat]
  exact ⟨fun e => congrArg A.dlen e.symm, fun h =>
    (A.eq_of_dlen (f.map_sat_le hX) he h.ge).symm⟩

theorem deg_le_map (hk : X ⊓ f.fiber.ker = ⊥) : B.deg X ≤ D.deg (f.fiber.map X) := by
  simpa [hk] using f.deg_le X

theorem price_le_map (hk : X ⊓ f.fiber.ker = ⊥) (hX : B.Good X) :
    B.price X ≤ D.price (f.fiber.map X) := by
  simpa [hk] using f.price_le X hX

theorem deg_le_map_of_injective (hi : Injective f.fiber) (X : B.Cut) :
    B.deg X ≤ D.deg (f.fiber.map X) :=
  f.deg_le_map (by rw [Obj.Hom.ker_eq_bot.mpr hi, inf_bot_eq])

theorem price_le_map_of_injective (hi : Injective f.fiber) (X : B.Cut) :
    B.price X ≤ D.price (f.fiber.map X) := by
  by_cases hX : B.Good X
  · exact f.price_le_map (by rw [Obj.Hom.ker_eq_bot.mpr hi, inf_bot_eq]) hX
  · rw [B.price_of_not_good hX, D.price_of_not_good ((f.good_map_iff hi).not.mpr hX)]

theorem good_comap_iff_inf_range :
    B.Good (f.fiber.comap Y) ↔ D.Good (f.fiber.range ⊓ Y) := by
  rw [← Obj.Hom.map_comap, f.good_map_iff_of_ker_le (f.fiber.ker_le_comap Y)]

theorem price_split_of_ker_le (h : f.IsStrict) (hk : f.fiber.ker ≤ X) (hX : B.Good X) :
    B.price X = B.price f.fiber.ker + D.price (f.fiber.map X) := by
  rw [(f.sat_map_iff hX).mp (h.sat_map_of_ker_le hk), inf_eq_right.mpr hk]

theorem deg_split_of_ker_le (h : f.IsStrict) (hk : f.fiber.ker ≤ X) :
    B.deg X = B.deg f.fiber.ker + D.deg (f.fiber.map X) := by
  by_cases hX : B.Good X
  · rw [hX.deg_eq, f.good_ker.deg_eq, (hX.map f).deg_eq, ← WithBot.coe_add,
        f.price_split_of_ker_le h hk hX]
  · rw [B.deg_of_not_good hX,
        D.deg_of_not_good ((f.good_map_iff_of_ker_le hk).not.mpr hX)]
    simp

theorem price_map (h : f.IsStrict) (hi : Injective f.obj) (X : B.Cut) :
    D.price (f.fiber.map X) = B.price X := by
  have hi' := f.injective_iff.mpr hi
  by_cases hX : B.Good X
  · rw [(f.sat_map_iff hX).mp (f.sat_map h hi X),
        Obj.Hom.ker_eq_bot.mpr hi', inf_bot_eq, price_bot, zero_add]
  · rw [B.price_of_not_good hX, D.price_of_not_good ((f.good_map_iff hi').not.mpr hX)]

theorem deg_map (h : f.IsStrict) (hi : Injective f.obj) (X : B.Cut) :
    D.deg (f.fiber.map X) = B.deg X := by
  have hk := Obj.Hom.ker_eq_bot.mpr (f.injective_iff.mpr hi)
  rw [f.deg_split_of_ker_le h (hk.trans_le (bot_le (a := X))), hk, deg_bot, zero_add]

theorem deg_comap_of_strict (h : f.IsStrict) (Y : D.Cut) :
    B.deg (f.fiber.comap Y) = B.deg f.fiber.ker + D.deg (f.fiber.range ⊓ Y) := by
  rw [f.deg_split_of_ker_le h (f.fiber.ker_le_comap Y), Obj.Hom.map_comap]

theorem price_comap_of_strict (h : f.IsStrict) (hY : D.Good Y) :
    B.price (f.fiber.comap Y) = B.price f.fiber.ker + D.price (f.fiber.range ⊓ Y) := by
  rw [f.price_split_of_ker_le h (f.fiber.ker_le_comap Y) (hY.comap f), Obj.Hom.map_comap]

theorem deg_comap (hf : Surjective f.obj) (Y : D.Cut) :
    B.deg (f.fiber.comap Y) = B.deg f.fiber.ker + D.deg Y := by
  rw [f.deg_comap_of_strict (f.isStrict_of_surjective hf),
      Obj.Hom.range_eq_top.mpr (f.surjective_fiber hf), top_inf_eq]

theorem price_comap (hf : Surjective f.obj) (hY : D.Good Y) :
    B.price (f.fiber.comap Y) = B.price f.fiber.ker + D.price Y := by
  rw [f.price_comap_of_strict (f.isStrict_of_surjective hf) hY,
      Obj.Hom.range_eq_top.mpr (f.surjective_fiber hf), top_inf_eq]

theorem price_split (g : D ⟶ᵦ E) (h : f.obj.LExact g.obj) (hY : D.Good Y) :
    D.price Y ≤ B.price (f.fiber.comap Y) + E.price (g.fiber.map Y) := by
  obtain ⟨hs,he⟩ := (f.exact_iff g).mp h.exact
  rw [← f.price_map hs h.injective, Obj.Hom.map_comap, he.range, inf_comm]
  exact g.price_le Y hY

theorem deg_split (g : D ⟶ᵦ E) (h : f.obj.LExact g.obj) (Y : D.Cut) :
    D.deg Y ≤ B.deg (f.fiber.comap Y) + E.deg (g.fiber.map Y) := by
  obtain ⟨hs,he⟩ := (f.exact_iff g).mp h.exact
  rw [← f.deg_map hs h.injective, Obj.Hom.map_comap, he.range, inf_comm]
  exact g.deg_le Y

end Hom

/-! ## Isomorphisms -/

namespace Iso

variable (e : B ≅ᵦ D)

@[simp] theorem isStrict : e.hom.IsStrict :=
  e.hom.isStrict_of_surjective e.obj.bijective.2

@[simp] theorem isStrict_comp (f : D ⟶ᵦ E) :
    (f ∘ᵦ e.hom).IsStrict ↔ f.IsStrict :=
  e.hom.isStrict_comp_of_surjective e.obj.bijective.2 f

@[simp] theorem isStrict_comp_left (f : E ⟶ᵦ B) :
    (e.hom ∘ᵦ f).IsStrict ↔ f.IsStrict :=
  ⟨fun h => h.of_comp_mono e.obj.bijective.1,
   fun h => e.isStrict.comp_mono h e.obj.bijective.1⟩

@[simp] theorem good_map (X : B.Cut) :
    D.Good (e.fiber.hom.map X) ↔ B.Good X :=
  e.hom.good_map_iff e.fiber.bijective.1

@[simp] theorem good_comap (Y : D.Cut) :
    B.Good (e.fiber.hom.comap Y) ↔ D.Good Y :=
  e.hom.good_comap_iff e.fiber.bijective.2

@[simp] theorem sat_map (X : B.Cut) :
    D.sat (e.fiber.hom.map X) = e.obj.hom.map (B.sat X) :=
  e.hom.sat_map e.isStrict e.obj.bijective.1 X

@[simp] theorem sat_comap (Y : D.Cut) :
    B.sat (e.fiber.hom.comap Y) = e.obj.hom.comap (D.sat Y) := by
  by_cases h : D.Good Y
  · exact e.hom.sat_comap h
  · rw [D.sat_of_not_good h, B.sat_of_not_good ((e.good_comap Y).not.mpr h),
        Obj.Hom.comap_bot, Obj.Iso.ker_hom]

@[simp] theorem price_map (X : B.Cut) :
    D.price (e.fiber.hom.map X) = B.price X :=
  e.hom.price_map e.isStrict e.obj.bijective.1 X

@[simp] theorem deg_map (X : B.Cut) :
    D.deg (e.fiber.hom.map X) = B.deg X :=
  e.hom.deg_map e.isStrict e.obj.bijective.1 X

@[simp] theorem price_comap (Y : D.Cut) :
    B.price (e.fiber.hom.comap Y) = D.price Y := by
  rw [← e.price_map, Obj.Hom.map_comap_of_surjective e.fiber.bijective.2]

@[simp] theorem deg_comap (Y : D.Cut) :
    B.deg (e.fiber.hom.comap Y) = D.deg Y := by
  rw [← e.deg_map, Obj.Hom.map_comap_of_surjective e.fiber.bijective.2]

theorem generic_map (U : B.obj.Cut) :
    D.generic (e.obj.hom.map U) = e.fiber.hom.map (B.generic U) :=
  e.hom.generic_map U

theorem generic_comap (U : D.obj.Cut) :
    B.generic (e.obj.hom.comap U) = e.fiber.hom.comap (D.generic U) :=
  e.hom.generic_comap U

end Iso

/-! ## Subobjects and quotients -/

section

variable (B) {X : B.Cut} (hX : B.Good X)

theorem isStrict_rawIncl {U : B.obj.Cut} (hUX : B.generic U = X) :
    (B.rawIncl U X hUX).IsStrict ↔ TF U.quot := by
  rw [Hom.IsStrict, rawIncl_obj, Obj.Cut.range_incl]

@[simp] theorem isStrict_incl : (B.incl X hX).IsStrict :=
  (B.isStrict_rawIncl _).mpr (B.free_quot_sat _)

@[simp] theorem isStrict_proj : (B.proj X hX).IsStrict :=
  (B.proj X hX).isStrict_of_surjective (B.sat X).proj_surjective

theorem good_incl_map (Y : X.sub.Cut) :
    B.Good (X.incl.map Y) ↔ (B.sub X hX).Good Y :=
  (B.incl X hX).good_map_iff X.incl_injective

theorem good_incl_comap (Y : B.Cut) :
    (B.sub X hX).Good (X.incl.comap Y) ↔ B.Good (X ⊓ Y) := by
  rw [← B.good_incl_map hX, Obj.Hom.map_comap, Obj.Cut.range_incl]

theorem good_proj_comap (Y : X.quot.Cut) :
    B.Good (X.proj.comap Y) ↔ (B.quot X hX).Good Y :=
  (B.proj X hX).good_comap_iff X.proj_surjective

theorem good_proj_map (Y : B.Cut) :
    (B.quot X hX).Good (X.proj.map Y) ↔ B.Good (X ⊔ Y) := by
  rw [← B.good_proj_comap hX, Obj.Hom.comap_map, Obj.Cut.ker_proj]

theorem sat_incl_map (Y : X.sub.Cut) :
    B.sat (X.incl.map Y) = (B.sat X).incl.map ((B.sub X hX).sat Y) :=
  (B.incl X hX).sat_map (B.isStrict_incl hX) (B.sat X).incl_injective Y

theorem sat_sub (Y : X.sub.Cut) :
    (B.sub X hX).sat Y = (B.sat X).incl.comap (B.sat (X.incl.map Y)) := by
  rw [B.sat_incl_map hX, Obj.Hom.comap_map_of_injective (B.sat X).incl_injective]

theorem sat_incl_comap {Y : B.Cut} (hY : B.Good Y) :
    (B.sub X hX).sat (X.incl.comap Y) = (B.sat X).incl.comap (B.sat Y) :=
  (B.incl X hX).sat_comap hY

theorem sat_proj_comap {Y : X.quot.Cut} (hY : (B.quot X hX).Good Y) :
    B.sat (X.proj.comap Y) = (B.sat X).proj.comap ((B.quot X hX).sat Y) :=
  (B.proj X hX).sat_comap hY

theorem sat_proj_map {Y : B.Cut} (h : X ≤ Y) :
    (B.quot X hX).sat (X.proj.map Y) = (B.sat X).proj.map (B.sat Y) :=
  (B.isStrict_proj hX).sat_map_of_ker_le (by simpa using h)

theorem sat_quot (Y : X.quot.Cut) :
    (B.quot X hX).sat Y = (B.sat X).proj.map (B.sat (X.proj.comap Y)) := by
  rw [← B.sat_proj_map hX (X.ker_proj.ge.trans (X.proj.ker_le_comap Y)),
      Obj.Hom.map_comap_of_surjective X.proj_surjective]

theorem price_incl_map (Y : X.sub.Cut) :
    B.price (X.incl.map Y) = (B.sub X hX).price Y :=
  (B.incl X hX).price_map (B.isStrict_incl hX) (B.sat X).incl_injective Y

theorem deg_incl_map (Y : X.sub.Cut) :
    B.deg (X.incl.map Y) = (B.sub X hX).deg Y :=
  (B.incl X hX).deg_map (B.isStrict_incl hX) (B.sat X).incl_injective Y

theorem price_incl_comap (Y : B.Cut) :
    (B.sub X hX).price (X.incl.comap Y) = B.price (X ⊓ Y) := by
  rw [← price_incl_map, Obj.Hom.map_comap, Obj.Cut.range_incl]

theorem deg_incl_comap (Y : B.Cut) :
    (B.sub X hX).deg (X.incl.comap Y) = B.deg (X ⊓ Y) := by
  rw [← deg_incl_map, Obj.Hom.map_comap, Obj.Cut.range_incl]

theorem price_proj_comap {Y : X.quot.Cut} (hY : (B.quot X hX).Good Y) :
    B.price (X.proj.comap Y) = B.price X + (B.quot X hX).price Y := by
  have e := (B.proj X hX).price_comap (B.sat X).proj_surjective hY
  rwa [proj_fiber, Obj.Cut.ker_proj] at e

theorem deg_proj_comap (Y : X.quot.Cut) :
    B.deg (X.proj.comap Y) = B.deg X + (B.quot X hX).deg Y := by
  have e := (B.proj X hX).deg_comap (B.sat X).proj_surjective Y
  rwa [proj_fiber, Obj.Cut.ker_proj] at e

theorem price_proj_map {Y : B.Cut} (hY : B.Good Y) :
    (B.quot X hX).price (X.proj.map Y) = B.price (X ⊔ Y) - B.price X := by
  have hy : (B.quot X hX).Good (X.proj.map Y) := hY.map (B.proj X hX)
  rw [eq_sub_iff_add_eq, add_comm, ← B.price_proj_comap hX hy,
      Obj.Hom.comap_map, Obj.Cut.ker_proj]

theorem deg_add_deg_proj_map (Y : B.Cut) :
    B.deg X + (B.quot X hX).deg (X.proj.map Y) = B.deg (X ⊔ Y) := by
  rw [← deg_proj_comap, Obj.Hom.comap_map, Obj.Cut.ker_proj]

end

end Bundle
/-! ## Biproducts -/

namespace Bundle
variable {A : AC}

section prod

variable (B D : A.Bundle)

theorem inl_short : (B.inl D).obj.Short (B.snd D).obj := by
  rw [inl_obj, snd_obj]
  refine ⟨inl_injective, ?_, fun x => ⟨(0,x),rfl⟩⟩
  rw [Obj.Hom.exact_iff]
  intro p
  exact ⟨by rintro ⟨x,rfl⟩; rfl, fun h => ⟨p.1, Prod.ext rfl h.symm⟩⟩

theorem inr_short : (B.inr D).obj.Short (B.fst D).obj := by
  rw [inr_obj, fst_obj]
  refine ⟨inr_injective, ?_, fun x => ⟨(x,0),rfl⟩⟩
  rw [Obj.Hom.exact_iff]
  intro p
  exact ⟨by rintro ⟨x,rfl⟩; rfl, fun h => ⟨p.2, Prod.ext h.symm rfl⟩⟩

@[simp] theorem isStrict_inl : (B.inl D).IsStrict :=
  (B.inl D).isStrict_of_exact (B.inl_short D).exact

@[simp] theorem isStrict_inr : (B.inr D).IsStrict :=
  (B.inr D).isStrict_of_exact (B.inr_short D).exact

@[simp] theorem isStrict_fst : (B.fst D).IsStrict :=
  (B.fst D).isStrict_of_surjective (B.inr_short D).surjective

@[simp] theorem isStrict_snd : (B.snd D).IsStrict :=
  (B.snd D).isStrict_of_surjective (B.inl_short D).surjective

theorem generic_prod (U : B.obj.Cut) (V : D.obj.Cut) :
    (B ×ᵦ D).generic (U.prod V) = (B.generic U).prod (D.generic V) := by
  have he : U.prod V = (B.fst D).obj.comap U ⊓ (B.snd D).obj.comap V :=
    Obj.Cut.ext fun _ => Iff.rfl
  rw [he, generic_inf, (B.fst D).generic_comap, (B.snd D).generic_comap]
  exact Obj.Cut.ext fun _ => Iff.rfl

variable {X : B.Cut} {Y : D.Cut}

@[simp] theorem good_prod :
    (B ×ᵦ D).Good (X.prod Y) ↔ B.Good X ∧ D.Good Y := by
  constructor
  · intro h
    exact ⟨by simpa using h.map (B.fst D), by simpa using h.map (B.snd D)⟩
  · rintro ⟨hx,hy⟩
    rw [← hx.generic_sat, ← hy.generic_sat, ← generic_prod]
    exact (B ×ᵦ D).good_generic _

theorem sat_prod (hx : B.Good X) (hy : D.Good Y) :
    (B ×ᵦ D).sat (X.prod Y) = (B.sat X).prod (D.sat Y) :=
  (B ×ᵦ D).sat_eq ((B.free_quot_sat _).quot_prod (D.free_quot_sat _))
    (by rw [generic_prod, hx.generic_sat, hy.generic_sat])

theorem price_prod (hx : B.Good X) (hy : D.Good Y) :
    (B ×ᵦ D).price (X.prod Y) = B.price X + D.price Y := by
  rw [price_def, B.sat_prod D hx hy]
  exact A.dlen_prod _ _

@[simp] theorem deg_prod (X : B.Cut) (Y : D.Cut) :
    (B ×ᵦ D).deg (X.prod Y) = B.deg X + D.deg Y := by
  by_cases h : (B ×ᵦ D).Good (X.prod Y)
  · obtain ⟨hx,hy⟩ := (B.good_prod D).mp h
    rw [h.deg_eq, hx.deg_eq, hy.deg_eq, B.price_prod D hx hy, WithBot.coe_add]
  · rw [(B ×ᵦ D).deg_of_not_good h]
    rw [good_prod, not_and_or] at h
    rcases h with hx|hy
    · simp [B.deg_of_not_good hx]
    · simp [D.deg_of_not_good hy]

theorem deg_split_left (Z : (B ×ᵦ D).Cut) :
    (B ×ᵦ D).deg Z ≤
      B.deg ((B.fiber.inl D.fiber).comap Z) + D.deg ((B.fiber.snd D.fiber).map Z) :=
  (B.inl D).deg_split (B.snd D) (B.inl_short D).lexact Z

theorem deg_split_right (Z : (B ×ᵦ D).Cut) :
    (B ×ᵦ D).deg Z ≤
      D.deg ((B.fiber.inr D.fiber).comap Z) + B.deg ((B.fiber.fst D.fiber).map Z) :=
  (B.inr D).deg_split (B.fst D) (B.inr_short D).lexact Z

variable {B D}

theorem Good.prod (hx : B.Good X) (hy : D.Good Y) : (B ×ᵦ D).Good (X.prod Y) :=
  (B.good_prod D).mpr ⟨hx,hy⟩

end prod

section pi
variable {ι : Type} (B : ι → A.Bundle)

section
variable [Finite ι] {X : ∀ i, (B i).Cut}

theorem surjective_eval (i : ι) : Surjective (eval B i).obj := by
  classical
  refine fun x => ⟨(single B i).obj x, ?_⟩
  exact congrArg (fun u => u.obj x) (eval_single B i)

theorem injective_single [DecidableEq ι] (i : ι) : Injective (single B i).obj :=
  LeftInverse.injective (g := (eval B i).obj)
    (fun x => congrArg (fun u => u.obj x) (eval_single B i))

@[simp] theorem isStrict_eval (i : ι) : (eval B i).IsStrict :=
  (eval B i).isStrict_of_surjective (surjective_eval B i)

@[simp] theorem isStrict_single [DecidableEq ι] (i : ι) : (single B i).IsStrict :=
  (single B i).isStrict_of_leftInverse (eval B i) (eval_single B i)

theorem generic_pi (U : ∀ i, (B i).obj.Cut) :
    (pi B).generic (Obj.Cut.pi U) = Obj.Cut.pi (fun i => (B i).generic (U i)) := by
  have hm (i) : (eval B i).fiber.map ((pi B).generic (Obj.Cut.pi U)) =
      (B i).generic (U i) := by
    rw [← (eval B i).generic_map, eval_obj, Obj.Cut.eval_map_pi]
  apply eq_of_len_eq
  · exact fun _ hx => Obj.Cut.mem_pi.mpr fun i =>
      hm i ▸ (eval B i).fiber.map_mem hx
  · let := Fintype.ofFinite ι
    rw [len_generic, Obj.Cut.len_pi, Obj.Cut.len_pi]
    simp

private theorem generic_pi_sat (h : ∀ i, (B i).Good (X i)) :
    (pi B).generic (Obj.Cut.pi fun i => (B i).sat (X i)) = Obj.Cut.pi X := by
  rw [generic_pi]
  exact congrArg Obj.Cut.pi (funext fun i => (h i).generic_sat)

@[simp] theorem good_pi :
    (pi B).Good (Obj.Cut.pi X) ↔ ∀ i, (B i).Good (X i) :=
  ⟨fun h i => by simpa using h.map (eval B i),
   fun h => (pi B).good_iff.mpr ⟨_, generic_pi_sat B h⟩⟩

theorem sat_pi (h : ∀ i, (B i).Good (X i)) :
    (pi B).sat (Obj.Cut.pi X) = Obj.Cut.pi (fun i => (B i).sat (X i)) :=
  (pi B).sat_eq (TF.quot_pi fun i => (B i).free_quot_sat _) (generic_pi_sat B h)

end

variable [Fintype ι] {X : ∀ i, (B i).Cut}

theorem price_pi (h : ∀ i, (B i).Good (X i)) :
    (pi B).price (Obj.Cut.pi X) = ∑ i, (B i).price (X i) := by
  rw [price_def, sat_pi B h]
  exact A.dlen_pi _

theorem deg_pi (X : ∀ i, (B i).Cut) :
    (pi B).deg (Obj.Cut.pi X) = ∑ i, (B i).deg (X i) := by
  by_cases h : (pi B).Good (Obj.Cut.pi X)
  · have hx := (good_pi B).mp h
    rw [h.deg_eq, price_pi B hx]
    let c : ℝ →+ WithBot ℝ := ⟨⟨_, WithBot.coe_zero⟩, WithBot.coe_add⟩
    change c _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (hx i).deg_eq.symm
  · rw [(pi B).deg_of_not_good h]
    rw [good_pi] at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    classical
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), (B i).deg_of_not_good hi]
    simp

end pi

end Bundle
end OAI.NumberTheory.BSD.AC
