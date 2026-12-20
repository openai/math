module
public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.C03.Strict
public import OAI.NumberTheory.BSD.Prob.Crop.Basic

/-!
# Slope restrictions in subbundles and quotients

A strict mono or epi identifies a bundle degree with the restriction
of another to an interval (`Degree.Crops`). Thus all the slope data
is compatible.
-/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD

section
variable {T : Stage} [T.Full] {X Y : T.Obj} {f : X ⟶ₒ Y}

private theorem folio_map (hf : Injective f) : Folio f.map where
  le_iff {_ _} := by rw [f.gc _ _, Hom.comap_map_of_injective hf]
  surj _ hi := by
    rw [Hom.map_top] at hi
    exact ⟨f.comap _, (f.map_comap _).trans (inf_eq_right.mpr hi)⟩
  len_eq _ := by rw [Hom.map_bot, len_bot, sub_zero, Hom.len_map_of_injective hf]

private theorem folio_comap (hf : Surjective f) : Folio f.comap where
  le_iff {_ _} := by rw [← f.gc _ _, Hom.map_comap_of_surjective hf]
  surj lo _ := ⟨f.map _, (f.comap_map _).trans (sup_eq_right.mpr lo)⟩
  len_eq x := by
    rw [sub_eq_iff_eq_add, ← f.rank (f.comap x), Hom.map_comap_of_surjective hf,
      inf_eq_right.mpr (f.ker_le_comap x)]
    rfl

end

namespace AC.Bundle
variable {A : AC} {B C : A.Bundle}

theorem Hom.crops_map (f : B ⟶ᵦ C) (h : f.IsStrict) (hi : Injective f.obj) :
    C.D.Crops f.fiber.map B.D 0 where
  toFolio := folio_map (f.injective_iff.mpr hi)
  reg_iff := f.good_map_iff (f.injective_iff.mpr hi)
  d_eq _ := by
    rw [Obj.Hom.map_bot, C.D.d_bot, d_D, d_D, f.price_map h hi, zero_mul, add_zero, sub_zero]

theorem Hom.crops_comap (f : B ⟶ᵦ C) (h : Surjective f.obj) :
    B.D.Crops f.fiber.comap C.D 0 where
  toFolio := folio_comap (f.surjective_fiber h)
  reg_iff := f.good_comap_iff (f.surjective_fiber h)
  d_eq hx := by
    rw [Obj.Hom.comap_bot, d_D, d_D, f.price_comap h hx, add_sub_cancel_left, zero_mul, add_zero]

theorem Iso.crops_map (e : B ≅ᵦ C) : C.D.Crops e.fiber.hom.map B.D 0 :=
  e.hom.crops_map e.isStrict e.obj.bijective.1

variable (B) {X : B.Cut}

theorem crops_sub (hx : B.Good X) :
    B.D.Crops X.incl.map (B.sub X hx).D 0 :=
  (B.incl X hx).crops_map (B.isStrict_incl hx) (B.sat X).incl_injective

theorem crops_quot (hx : B.Good X) :
    B.D.Crops X.proj.comap (B.quot X hx).D 0 :=
  (B.proj X hx).crops_comap (B.sat X).proj_surjective

theorem call_sub (hx : B.Good X) :
    (B.sub X hx).call = B.D.callOn X := by
  funext s
  simpa using! (B.crops_sub hx).call s

theorem put_sub (hx : B.Good X) :
    (B.sub X hx).put = B.D.putOn X := by
  funext s
  simpa using! (B.crops_sub hx).put s

theorem law_sub (hx : B.Good X) :
    (B.sub X hx).law = B.D.lawOn X :=
  (B.sub X hx).D.lawBetween_congr (B.call_sub hx)

theorem map_strict_sub (hx : B.Good X) (s : ℝ) :
    X.incl.map ((B.sub X hx).strict s) = B.D.strictOn X s := by
  simpa using! (B.crops_sub hx).strictBetween B.closed_D (B.sub X hx).D.reg_bot le_top s

theorem map_weak_sub (hx : B.Good X) (s : ℝ) :
    X.incl.map ((B.sub X hx).weak s) = B.D.weakOn X s := by
  simpa using! (B.crops_sub hx).weakBetween B.closed_D (B.sub X hx).D.reg_bot le_top s

theorem call_quot (hx : B.Good X) :
    (B.quot X hx).call = B.D.callBetween X ⊤ := by
  funext s
  simpa using! (B.crops_quot hx).call s

theorem put_quot (hx : B.Good X) :
    (B.quot X hx).put = B.D.putBetween X ⊤ := by
  funext s
  simpa using! (B.crops_quot hx).put s

theorem law_quot (hx : B.Good X) :
    (B.quot X hx).law = B.D.lawBetween X ⊤ :=
  (B.quot X hx).D.lawBetween_congr (B.call_quot hx)

theorem comap_strict_quot (hx : B.Good X) (s : ℝ) :
    X.proj.comap ((B.quot X hx).strict s) = B.D.strictBetween X ⊤ s := by
  simpa using! (B.crops_quot hx).strictBetween B.closed_D (B.quot X hx).D.reg_bot le_top s

theorem comap_weak_quot (hx : B.Good X) (s : ℝ) :
    X.proj.comap ((B.quot X hx).weak s) = B.D.weakBetween X ⊤ s := by
  simpa using! (B.crops_quot hx).weakBetween B.closed_D (B.quot X hx).D.reg_bot le_top s

end AC.Bundle
end OAI.NumberTheory.BSD
