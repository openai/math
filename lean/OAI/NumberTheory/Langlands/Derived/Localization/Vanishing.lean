module

public import OAI.NumberTheory.Langlands.Derived.Localization
import OAI.NumberTheory.Langlands.Derived.Cells

/-! Negative vanishing by effaceability. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Derived

open CategoryTheory Limits
open scoped Ac ZeroObject

variable {A : Ac.{0}} {C D : TriCat.{0}}

namespace Localization

variable [Abel A] {i : A ⥤ C} [i.Additive] {F : C ⥤ D} [F.Additive]
variable (L : Localization i F)
include L

omit [F.Additive] in
private lemma step {Y Z : C} (s : C.susp Y Z) (e : Eff i Z)
    (h : ∀ X (f : i.obj X ⟶ Y), F.map f = 0) (X) (f : i.obj X ⟶ Z) :
    F.map f = 0 := by
  obtain ⟨U, p, hp, v⟩ := e X f
  obtain ⟨K, u, k⟩ := ker hp
  obtain ⟨W, b, q, t, hq, hiso⟩ := L.ses k
  obtain ⟨_, r⟩ := t.rot (C.shift_one (i.obj K))
  rw [← hq, Category.assoc] at v
  obtain ⟨g, hg⟩ := r.desc v
  have h0 : F.map g = 0 := by
    obtain ⟨_, _, t₃⟩ := C.fiber g
    obtain ⟨_, t₂⟩ := t₃.rot' s
    obtain ⟨_, t₁⟩ := t₂.rot' (C.shift_one (i.obj K))
    exact ((L.exact t₁).shift_zero (L.exact t₂) (L.exact t₃)).mp (h K _)
  rw [← cancel_epi (F.map q), comp_zero, ← Functor.map_comp, ← hg, Functor.map_comp, h0,
    comp_zero]

private lemma vanish (Y : C)
    (e : ∀ n ≤ 0, Eff i (C.shift Y n)) (X) (f : i.obj X ⟶ Y) :
    F.map f = 0 := by
  obtain ⟨m, hm⟩ := L.low Y
  have H (n : ℤ) : n ≤ 0 → ∀ X (g : i.obj X ⟶ C.shift Y n), F.map g = 0 := by
    refine Int.inductionOn' (motive := fun n => n ≤ 0 →
      ∀ X (g : i.obj X ⟶ C.shift Y n), F.map g = 0) n m ?_ ?_ ?_
    · intro _ X g; rw [hm m le_rfl X g, Functor.map_zero]
    · intro n _ ih hn
      exact L.step (C.susp_shift Y n) (e _ hn) (ih (by omega))
    · intro n hn _ _ X g; rw [hm _ (by omega) X g, Functor.map_zero]
  specialize H 0 le_rfl
  rw [C.shift_zero] at H
  exact H X f

/-- A right-orthogonality criterion in the quotient. -/
theorem orth_of_eff {Y : C} (e : ∀ n ≤ 0, Eff i (C.shift Y n)) :
    Orth (i ⋙ F) (F.obj Y) := by
  change ∀ X (f : F.obj (i.obj X) ⟶ F.obj Y), f = 0
  intro X f
  obtain ⟨Z, s, g, hiso, hf⟩ := L.cospan f
  rw [← cancel_mono (F.map s), zero_comp, hf]
  obtain ⟨T, u, t⟩ := C.cone s
  have h0 := (L.exact t).iso₁_iff.mp hiso
  refine L.vanish Z (fun n hn => Eff.ext (t.ext.shift n) (e n hn) ?_) X g
  exact L.eff (L.isZero_iff.mp h0) n

lemma neg (X) {n : ℤ} (hn : n < 0) :
    Orth (i ⋙ F) (D.shift ((i ⋙ F).obj X) n) := by
  have h : Orth (i ⋙ F) (F.obj (C.shift (i.obj X) n)) := by
    apply L.orth_of_eff
    intro m hm
    exact (L.orth X (by omega : n + m ≠ 0)).eff.iso (C.shift_add _ _ _).some
  change ∀ Y (f : F.obj (i.obj Y) ⟶ D.shift (F.obj (i.obj X)) n), f = 0
  intro Y f
  exact (cancel_mono (L.exact.shift (i.obj X) n).some.inv).mp ((h Y _).trans (zero_comp ..).symm)

end Localization

end OAI.NumberTheory.Langlands.Derived
