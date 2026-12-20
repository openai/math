module

public import OAI.NumberTheory.BSD.Central.Arith.Sector
public import OAI.NumberTheory.BSD.C03.Place.Local

/-!
# Comparing places

Negative shift inequalities pass to ideal inclusions across the category,
yielding canonical projection of reductions.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} {v x y : A.BarePlace} {X Y : A.C.Obj} {s t : ℝ}

namespace Each

variable (h : v.Each x)
include h

theorem tw_integral (ht : t ≤ 0) (B : A.Bundle) :
    (v.tw t B).Integral (x.tw t B) B.fiber.id := by
  apply (Bundle.form_integral _ _ _).mp
  change (v.tw t B).form ≤ (x.tw t B).form
  rw [form_tw, form_tw]
  exact h ht B.form

theorem range_enter_le (ht : t ≤ 0) (B : A.Bundle) :
    (v.enter ht B.obj).range ≤ (x.enter ht B.obj).range := by
  have he : v.enterHom ht B = x.enterHom ht B ∘ᵦ (h.tw_integral ht B).lift :=
    Bundle.Hom.ext_fiber rfl
  intro a ha
  obtain ⟨b, hb⟩ := Hom.mem_range.mp ha
  change (v.enterHom ht B).obj b = a at hb
  rw [he] at hb
  exact Hom.mem_range.mpr ⟨_, hb⟩

theorem ideal_le (t : ℝ) (X : A.C.Obj) : v.ideal t X ≤ x.ideal t X := by
  obtain ⟨Y, hY, f, hf⟩ := A.exists_cover X
  rw [← v.map_ideal t hf, ← x.map_ideal t hf]
  exact f.gc.monotone_l (h.range_enter_le _ (.mkObj A Y hY))

theorem killed (hX : x.Killed t X) : v.Killed t X :=
  bot_unique ((h.ideal_le t X).trans hX.ideal_eq_bot.le)

theorem isLocal (hX : x.IsLocal X) : v.IsLocal X := by
  obtain ⟨_, ht⟩ := hX
  exact (h.killed ht).isLocal

theorem down_comp_proj (t : ℝ) (X : A.C.Obj) :
    v.down x t X ∘ₒ v.proj t X = x.proj t X :=
  v.down_of_exists x ⟨_, (h.killed (x.killed_red t X)).desc_comp_proj (x.proj t X)⟩

theorem down_proj (t : ℝ) (X : A.C.Obj) (a : X) :
    v.down x t X (v.proj t X a) = x.proj t X a :=
  DFunLike.congr_fun (h.down_comp_proj t X) a

theorem down_surjective (t : ℝ) (X : A.C.Obj) : Surjective (v.down x t X) := by
  intro a
  obtain ⟨b, rfl⟩ := x.proj_surjective t X a
  exact ⟨_, h.down_proj t X b⟩

theorem down_natural (t : ℝ) (f : X ⟶ₒ Y) :
    v.down x t Y ∘ₒ (v.red t).map f = (x.red t).map f ∘ₒ v.down x t X := by
  ext a
  obtain ⟨a, rfl⟩ := v.proj_surjective t X a
  simp only [Hom.comp_apply, red_map_proj, h.down_proj]

theorem down_shorter (hst : s ≤ t) (X : A.C.Obj) :
    v.down x s X ∘ₒ v.shorter hst X = x.shorter hst X ∘ₒ v.down x t X := by
  ext a
  obtain ⟨a, rfl⟩ := v.proj_surjective t X a
  simp only [Hom.comp_apply, shorter_proj, h.down_proj]

theorem down_sp (t : ℝ) (B : A.Bundle) (U : B.Cut) :
    (v.down x t B.obj).map (v.sp t B U) = x.sp t B U := by
  rw [sp_eq, sp_eq, ← Hom.comp_map, h.down_comp_proj]

theorem down_comp (k : x.Each y) (t : ℝ) (X : A.C.Obj) :
    x.down y t X ∘ₒ v.down x t X = v.down y t X := by
  ext a
  obtain ⟨a, rfl⟩ := v.proj_surjective t X a
  rw [Hom.comp_apply, h.down_proj, k.down_proj, (h.trans k).down_proj]

theorem ker_down (t : ℝ) (X : A.C.Obj) :
    (v.down x t X).ker = x.ideal t ((v.red t).obj X) := by
  rw [← Hom.map_comap_of_surjective (v.proj_surjective t X) (v.down x t X).ker,
    ← Hom.ker_comp, h.down_comp_proj, ker_proj, x.map_ideal t (v.proj_surjective t X)]

end Each

@[simp] theorem down_self (v : A.BarePlace) (t : ℝ) (X : A.C.Obj) :
    v.down v t X = ((v.red t).obj X).id := by
  ext a
  obtain ⟨a, rfl⟩ := v.proj_surjective t X a
  exact (Each.refl v).down_proj t X a

end OAI.NumberTheory.BSD.AC.BarePlace
