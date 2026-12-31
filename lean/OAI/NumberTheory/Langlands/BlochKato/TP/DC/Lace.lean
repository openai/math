module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DCBasic

/-!
# Interlacing two injections

A commutative square of injections that induces an isomorphism on
cokernels. Elementary diagram-chasing consequences for sections.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.DC

open Function

variable {R : Type} [Ring R]
variable {X Y X' Y' : DC R}

/--
```
 X ---f--→ Y
 ↓ v       ↓ w
 X'---g--→ Y'
```
Bicartesian square with horizontal injections.
-/
structure Lace (f : X ⟶d Y) (g : X' ⟶d Y') (v : X ⟶d X') (w : Y ⟶d Y') : Prop where
  top : Injective f.f
  bot : Injective g.f
  comm (x : X) : w.f (f.f x) = g.f (v.f x)
  lift {y : Y} {x' : X'} : w.f y = g.f x' → ∃ x, f.f x = y
  fill (y' : Y') : ∃ y x', w.f y - g.f x' = y'

namespace Lace

variable {f : X ⟶d Y} {g : X' ⟶d Y'} {v : X ⟶d X'} {w : Y ⟶d Y'}
  (h : Lace f g v w) {i : ℤ}
include h

theorem range (y : Y) :
    y ∈ LinearMap.range f.f ↔ w.f y ∈ LinearMap.range g.f := by
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨_, (h.comm x).symm⟩
  · rintro ⟨x', e⟩; exact h.lift e.symm

theorem pull {y : Y} {x' : X'} (e : w.f y = g.f x') :
    ∃ x, f.f x = y ∧ v.f x = x' := by
  obtain ⟨x, rfl⟩ := h.lift e
  exact ⟨_, rfl, h.bot ((h.comm _).symm.trans e)⟩

theorem pull_cycles {y : Y.cycles i} {x' : X'.cycles i}
    (e : w.cycles i y = g.cycles i x') :
    ∃ x, f.cycles i x = y ∧ v.cycles i x = x' := by
  obtain ⟨x, hx, hvx⟩ := h.pull (congrArg Subtype.val e)
  have hx' : x ∈ X.cycles i := by
    constructor <;> apply h.top
    · rw [← f.p_f, hx]; exact y.property.1
    · rw [← f.d_f, hx, map_zero]; exact y.property.2
  exact ⟨⟨x, hx'⟩, Subtype.ext hx, Subtype.ext hvx⟩

theorem range_cycles (y : Y.cycles i) :
    y ∈ LinearMap.range (f.cycles i) ↔ w.cycles i y ∈ LinearMap.range (g.cycles i) := by
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨v.cycles i x, Subtype.ext (h.comm x.val).symm⟩
  · rintro ⟨x', e⟩; exact (h.pull_cycles e.symm).imp fun _ ↦ And.left

theorem fill_cycles (hv : X.Van (i + 1)) (y' : Y'.cycles i) :
    ∃ y x', w.cycles i y - g.cycles i x' = y' := by
  obtain ⟨y, x', e⟩ := h.fill y'
  have e₁ := congrArg Y'.d e
  rw [map_sub, w.d_f, g.d_f, (mem_cycles.mp y'.property).2, sub_eq_zero] at e₁
  obtain ⟨x, hf, he⟩ := h.pull e₁
  have dx : X.d x = 0 := h.top (by rw [← f.d_f, hf, Y.dd, map_zero])
  obtain ⟨z, dz⟩ := (X.cls_eq_zero_p _ dx).mp (hv.elim _ _)
  have a : Y.p i (y - f.f z) ∈ Y.cycles i := by
    refine mem_cycles.mpr ⟨Y.pp_self .., ?_⟩
    rw [Y.dp, map_sub, f.d_f, dz, map_sub, ← f.p_f, hf, Y.pp_self, sub_self]
  have b : X'.p i (x'-v.f z) ∈ X'.cycles i := by
    refine mem_cycles.mpr ⟨X'.pp_self .., ?_⟩
    rw [X'.dp, map_sub, v.d_f, dz, map_sub, ← v.p_f, he, X'.pp_self, sub_self]
  refine ⟨⟨_, a⟩, ⟨_, b⟩, Subtype.ext ?_⟩
  change w.f (Y.p i (y - f.f z)) - g.f (X'.p i (x' - v.f z)) = _
  rw [← w.p_f, ← g.p_f, ← map_sub, map_sub w.f, map_sub g.f, h.comm,
    sub_sub_sub_cancel_right, e]
  exact y'.property.1

theorem trans {X'' Y'' : DC R} {g' : X'' ⟶d Y''} {v' : X' ⟶d X''} {w' : Y' ⟶d Y''}
    (h' : Lace g g' v' w') :
    Lace f g' (v'.comp v) (w'.comp w) where
  top := h.top
  bot := h'.bot
  comm x := by simp [h.comm, h'.comm]
  lift e := (h.range _).mpr (h'.lift e)
  fill y'' := by
    obtain ⟨y', x'', rfl⟩ := h'.fill y''
    obtain ⟨y, x', rfl⟩ := h.fill y'
    exact ⟨y, v'.f x'+x'', by rw [map_add, map_sub, h'.comm, sub_sub]; rfl⟩

theorem comp {Z Z' : DC R} {f' : Y ⟶d Z} {g' : Y' ⟶d Z'} {w' : Z ⟶d Z'}
    (h' : Lace f' g' w w') :
    Lace (f'.comp f) (g'.comp g) v w' where
  top := h'.top.comp h.top
  bot := h'.bot.comp h.bot
  comm x := by simp [h.comm, h'.comm]
  lift e := by
    obtain ⟨y, rfl, hy⟩ := h'.pull e
    obtain ⟨x, rfl⟩ := h.lift hy
    exact ⟨x, rfl⟩
  fill z' := by
    obtain ⟨z, y', e⟩ := h'.fill z'
    obtain ⟨y, x', e'⟩ := h.fill (-y')
    refine ⟨z + f'.f y, x', ?_⟩
    rw [map_add, h'.comm, Hom.comp_f, LinearMap.comp_apply, add_sub_assoc,
      ← map_sub, e', map_neg, ← sub_eq_add_neg, e]

omit h in
theorem of_bij (hf : Injective f.f) (hv : Bijective v.f) (hw : Bijective w.f)
    (he : ∀ x, w.f (f.f x) = g.f (v.f x)) : Lace f g v w where
  top := hf
  comm := he
  bot := by
    intro x y e
    obtain ⟨x, rfl⟩ := hv.surjective x
    obtain ⟨y, rfl⟩ := hv.surjective y
    rw [← he, ← he] at e
    exact congrArg _ (hf (hw.injective e))
  lift {y x'} e := by
    obtain ⟨x, rfl⟩ := hv.surjective x'
    exact ⟨x, hw.injective ((he x).trans e.symm)⟩
  fill y' := by
    obtain ⟨y, rfl⟩ := hw.surjective y'
    exact ⟨y, 0, by simp⟩

end Lace

end OAI.NumberTheory.Langlands.BlochKato.TP.DC
