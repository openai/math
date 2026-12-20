module

public import OAI.NumberTheory.BSD.C03.Place.Bare
public import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Reduction: basic properties

Locality here is a predicate on the arithmetic category itself.
All assertions are additive.
-/

noncomputable section
public section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function
namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} (v : A.BarePlace) {s t : ℝ} {X Y : A.C.Obj}

private theorem range_enter_congr {u w : ℝ} (e : u = w) (hu hw) (X) :
    (v.enter (t := u) hu X).range = (v.enter (t := w) hw X).range := by
  subst e
  rfl

theorem ideal_eq (ht : 0 ≤ t) (X : A.C.Obj) :
    v.ideal t X = (v.enter (neg_nonpos.mpr ht) X).range := by
  apply range_enter_congr
  simp only [max_eq_left ht]

theorem ideal_nonpos (ht : t ≤ 0) (X : A.C.Obj) :
    v.ideal t X = v.ideal 0 X := by
  apply range_enter_congr
  simp only [max_eq_right ht, max_self]

theorem map_ideal (t : ℝ) {f : X ⟶ₒ Y} (hf : Surjective f) :
    f.map (v.ideal t X) = v.ideal t Y := by
  unfold ideal
  rw [← Hom.range_comp, ← enter_natural, Hom.range_comp,
    Hom.range_eq_top.mpr ((v.SH _).map_surjective hf), Hom.map_top]

namespace Killed
variable {v}

theorem ideal_eq_bot (h : v.Killed t X) : v.ideal t X = ⊥ := h

theorem mono (h : v.Killed s X) (hst : s ≤ t) : v.Killed t X :=
  bot_unique ((v.ideal_anti X hst).trans h.ideal_eq_bot.le)

theorem ideal_le_ker (h : v.Killed t Y) (f : X ⟶ₒ Y) : v.ideal t X ≤ f.ker := by
  rw [← Hom.comap_bot, ← f.gc]
  exact (v.map_ideal_le t f).trans h.ideal_eq_bot.le

theorem of_injective (h : v.Killed t Y) (f : X ⟶ₒ Y) (hf : Injective f) :
    v.Killed t X :=
  bot_unique ((h.ideal_le_ker f).trans (Hom.ker_eq_bot.mpr hf).le)

theorem of_surjective (h : v.Killed t X) (f : X ⟶ₒ Y) (hf : Surjective f) :
    v.Killed t Y := by
  rw [Killed, ← v.map_ideal t hf, h.ideal_eq_bot, Hom.map_bot]

theorem iso (h : v.Killed t X) (e : X ≅ₒ Y) : v.Killed t Y :=
  h.of_surjective e.hom e.surjective

theorem sub (h : v.Killed t X) (U : X.Cut) : v.Killed t U.sub :=
  h.of_injective U.incl U.incl_injective

theorem quot (h : v.Killed t X) (U : X.Cut) : v.Killed t U.quot :=
  h.of_surjective U.proj U.proj_surjective

theorem prod (h : v.Killed t X) (h' : v.Killed t Y) : v.Killed t (X ×ₒ Y) :=
  bot_unique fun _ hx => Cut.mem_bot.mpr <| Prod.ext
    (h.ideal_le_ker (fst X Y) hx) (h'.ideal_le_ker (snd X Y) hx)

theorem pi {ι : Type} [Finite ι] {Z : ι → A.C.Obj} (h : ∀ i, v.Killed t (Z i)) :
    v.Killed t (A.C.pi Z) :=
  bot_unique fun _ hx => Cut.mem_bot.mpr (funext fun i => (h i).ideal_le_ker (eval Z i) hx)

theorem isLocal (h : v.Killed t X) : v.IsLocal X := ⟨t, h⟩

end Killed

theorem killed_of_subsingleton (t : ℝ) (X : A.C.Obj) [Subsingleton X] : v.Killed t X :=
  bot_unique fun _ _ => Cut.mem_bot.mpr (Subsingleton.elim _ _)

theorem isLocal_of_subsingleton (X : A.C.Obj) [Subsingleton X] : v.IsLocal X :=
  (v.killed_of_subsingleton 0 X).isLocal

namespace IsLocal
variable {v}

theorem exists_pos (h : v.IsLocal X) : ∃ t > 0, v.Killed t X := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := exists_gt (max 0 s)
  exact ⟨t, lt_of_le_of_lt (le_max_left ..) ht, hs.mono ((le_max_right ..).trans ht.le)⟩

theorem of_injective (h : v.IsLocal Y) (f : X ⟶ₒ Y) (hf : Injective f) : v.IsLocal X := by
  obtain ⟨_, ht⟩ := h
  exact (ht.of_injective f hf).isLocal

theorem of_surjective (h : v.IsLocal X) (f : X ⟶ₒ Y) (hf : Surjective f) : v.IsLocal Y := by
  obtain ⟨_, ht⟩ := h
  exact (ht.of_surjective f hf).isLocal

theorem iso (h : v.IsLocal X) (e : X ≅ₒ Y) : v.IsLocal Y :=
  h.of_surjective e.hom e.surjective

theorem sub (h : v.IsLocal X) (U : X.Cut) : v.IsLocal U.sub :=
  h.of_injective U.incl U.incl_injective

theorem quot (h : v.IsLocal X) (U : X.Cut) : v.IsLocal U.quot :=
  h.of_surjective U.proj U.proj_surjective

theorem prod (h : v.IsLocal X) (h' : v.IsLocal Y) : v.IsLocal (X ×ₒ Y) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := h'
  exact ((hs.mono (le_max_left s t)).prod (ht.mono (le_max_right s t))).isLocal

theorem finite {ι : Sort*} [Finite ι] {Z : ι → A.C.Obj} (h : ∀ i, v.IsLocal (Z i)) :
    ∃ t : ℝ, ∀ i, v.Killed t (Z i) := by
  choose t ht using h
  obtain ⟨b, hb⟩ := (Set.finite_range t).bddAbove
  exact ⟨b, fun i => (ht i).mono (hb (Set.mem_range_self i))⟩

theorem pi {ι : Type} [Finite ι] {Z : ι → A.C.Obj} (h : ∀ i, v.IsLocal (Z i)) :
    v.IsLocal (A.C.pi Z) := by
  obtain ⟨_, ht⟩ := finite h
  exact (Killed.pi ht).isLocal

end IsLocal

theorem killed_red (t : ℝ) (X : A.C.Obj) : v.Killed t ((v.red t).obj X) := by
  rw [Killed, ← v.map_ideal t (v.proj_surjective t X), ← le_bot_iff, Hom.gc]
  simp

theorem isLocal_red (t : ℝ) (X : A.C.Obj) : v.IsLocal ((v.red t).obj X) :=
  (v.killed_red t X).isLocal

theorem killed_R (t : ℝ) (B : A.Bundle) : v.Killed t (v.R t B) := v.killed_red t _

theorem isLocal_R (t : ℝ) (B : A.Bundle) : v.IsLocal (v.R t B) := v.isLocal_red t _

theorem killed_iff_injective_proj : v.Killed t X ↔ Injective (v.proj t X) := by
  rw [Killed, ← Hom.ker_eq_bot, ker_proj]

theorem proj_eq_zero (x : X) : v.proj t X x = 0 ↔ x ∈ v.ideal t X := by
  rw [← Hom.mem_ker, ker_proj]

namespace Killed
variable {v}

theorem proj_bijective (h : v.Killed t X) : Bijective (v.proj t X) :=
  ⟨v.killed_iff_injective_proj.mp h, v.proj_surjective t X⟩

/-- Projection as an isomorphism. -/
@[expose] def projIso (h : v.Killed t X) : X ≅ₒ (v.red t).obj X := ⟨_, h.proj_bijective⟩

@[simp] theorem projIso_hom (h : v.Killed t X) : h.projIso.hom = v.proj t X := rfl
@[simp] theorem projIso_apply (h : v.Killed t X) (x : X) : h.projIso x = v.proj t X x := rfl

/-- Factor through reduction when target is killed. -/
@[expose] def desc (h : v.Killed t Y) (f : X ⟶ₒ Y) : (v.red t).obj X ⟶ₒ Y :=
  f.descend _ (h.ideal_le_ker f)

@[simp] theorem desc_proj (h : v.Killed t Y) (f : X ⟶ₒ Y) (x : X) :
    h.desc f (v.proj t X x) = f x := rfl

theorem desc_comp_proj (h : v.Killed t Y) (f : X ⟶ₒ Y) :
    h.desc f ∘ₒ v.proj t X = f := rfl

theorem exists_cover (h : v.Killed t Y) : ∃ (B : A.Bundle) (f : v.R t B ⟶ₒ Y), Surjective f := by
  obtain ⟨X, hX, f, hf⟩ := A.exists_cover Y
  refine ⟨.mkObj A X hX, h.desc f, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨_, h.desc_proj f x⟩

end Killed

/-- Image of a cut. -/
theorem red_cut (t : ℝ) (U : X.Cut) : (v.red t).cut U = (v.proj t X).map U := by
  change ((v.red t).map U.incl).range = _
  simpa [Hom.range_comp, Hom.range_eq_top.mpr (v.proj_surjective t U.sub)]
    using congrArg Hom.range (v.red_map_comp_proj t U.incl)

instance (t : ℝ) : (v.red t).RExact where
  map_rexact {X Y Z} {f g} h := by
    refine ⟨?_, fun z => ?_⟩
    · refine le_antisymm (Hom.range_le_ker.mpr ?_) ?_
      · rw [← AddFun.map_comp, h.exact.comp_zero, AddFun.map_zero]
      · intro y hy
        obtain ⟨y,rfl⟩ := v.proj_surjective t _ y
        rw [Hom.mem_ker, red_map_proj, proj_eq_zero, ← v.map_ideal t h.surjective] at hy
        obtain ⟨z,hz,he⟩ := Hom.mem_map.mp hy
        have h' : g (y - z) = 0 := by rw [map_sub, he, sub_self]
        obtain ⟨x,hx⟩ := h.exact.exists_eq h'
        refine Hom.mem_range.mpr ⟨v.proj t X x, ?_⟩
        rw [red_map_proj, hx, map_sub, (v.proj_eq_zero z).mpr hz, sub_zero]
    · obtain ⟨z,rfl⟩ := v.proj_surjective t _ z
      obtain ⟨y,rfl⟩ := h.surjective z
      exact ⟨_, v.red_map_proj t g y⟩

theorem shorter_surjective (h : s ≤ t) (X : A.C.Obj) : Surjective (v.shorter h X) := by
  intro x
  obtain ⟨x,rfl⟩ := v.proj_surjective s X x
  exact ⟨_, v.shorter_proj h X x⟩

theorem shorter_comp_proj (h : s ≤ t) (X : A.C.Obj) :
    v.shorter h X ∘ₒ v.proj t X = v.proj s X := rfl

@[simp] theorem shorter_refl (t : ℝ) (X : A.C.Obj) :
    v.shorter (le_refl t) X = ((v.red t).obj X).id :=
  (Hom.cancel_right (v.proj_surjective t X)).mp rfl

theorem shorter_comp {r : ℝ} (hr : r ≤ s) (hs : s ≤ t) (X : A.C.Obj) :
    v.shorter hr X ∘ₒ v.shorter hs X = v.shorter (hr.trans hs) X :=
  (Hom.cancel_right (v.proj_surjective t X)).mp rfl

/-- The suffix itself realizes reduction. -/
@[simp] theorem ker_shorter (h : s ≤ t) (X : A.C.Obj) :
    (v.shorter h X).ker = v.ideal s ((v.red t).obj X) := by
  rw [← Hom.map_comap_of_surjective (v.proj_surjective t X) (v.shorter h X).ker,
    ← Hom.ker_comp, shorter_comp_proj, ker_proj, v.map_ideal s (v.proj_surjective t X)]

def shorterIso (h : s ≤ t) (X : A.C.Obj) :
    (v.red s).obj ((v.red t).obj X) ≅ₒ (v.red s).obj X :=
  (v.shorter h X).quotIso (v.shorter_surjective h X) (v.ker_shorter h X)

@[simp] theorem shorterIso_proj (h : s ≤ t) (X : A.C.Obj) (x) :
    v.shorterIso h X (v.proj s _ x) = v.shorter h X x :=
  Hom.quotIso_proj (v.shorter h X) _ _ x

theorem shorterIso_symm_hom (h : s ≤ t) (X : A.C.Obj) :
    (v.shorterIso h X).symm.hom = (v.red s).map (v.proj t X) := by
  ext x
  obtain ⟨x,rfl⟩ := v.proj_surjective _ _ x
  apply (v.shorterIso h X).injective
  simp

end OAI.NumberTheory.BSD.AC.BarePlace
