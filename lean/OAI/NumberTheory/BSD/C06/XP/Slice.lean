module

public import OAI.NumberTheory.BSD.C06.LexCut.XP.Defs
public import OAI.NumberTheory.BSD.C06.Decor.Fixed
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Slicing an external product family

If an idempotent natural transformation is compatible with an XP
structure, the fixed (image) families inherit that XP structure, with
both inclusions and projections giving XP morphisms.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.LexMod.XP₂

variable {S₁ S₂ T : LexChart} {C : Stage}

private theorem retract_inj {A A' : C.Obj} {i : A' ⟶ₒ A} {r : A ⟶ₒ A'}
    (h : r ∘ₒ i = A'.id) : Function.Injective i :=
  Function.LeftInverse.injective (g := r) fun x => DFunLike.congr_fun h x

private theorem retract_range {A A' B B' : C.Obj}
    {i : A' ⟶ₒ A} {r : A ⟶ₒ A'} {j : B' ⟶ₒ B} {s : B ⟶ₒ B'} {e : A ≅ₒ B}
    (hi : r ∘ₒ i = A'.id) (hj : s ∘ₒ j = B'.id)
    (he : e.hom ∘ₒ i ∘ₒ r = (j ∘ₒ s) ∘ₒ e.hom) :
    e.hom.map i.range = j.range := by
  have hr : r.range = ⊤ := Hom.range_eq_top.mpr fun x => ⟨i x, DFunLike.congr_fun hi x⟩
  have hs : s.range = ⊤ := Hom.range_eq_top.mpr fun x => ⟨j x, DFunLike.congr_fun hj x⟩
  rw [Obj.Hom.assoc] at he
  simpa only [Obj.Hom.range_comp, hr, hs, Obj.Iso.range_hom, Obj.Hom.map_top]
    using congrArg Obj.Hom.range he

variable [C.Tensor] {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X}
variable {F F' : LexMod S₁ C} {G G' : LexMod S₂ C} {H H' : LexMod T C}
variable (x : XP₂ p q F G H)

/-- Descend a binary external product through compatible retracts. -/
theorem exists_retract
    {i : F'.Hom F} {j : G'.Hom G} {k : H'.Hom H}
    {r : F.Hom F'} {s : G.Hom G'} {t : H.Hom H'}
    (hi : r.comp i = F'.id) (hj : s.comp j = G'.id) (hk : t.comp k = H'.id)
    (hm : x.IsMap x (i.comp r) (j.comp s) (k.comp t)) :
    ∃ y : XP₂ p q F' G' H', y.IsMap x i j k ∧ x.IsMap y r s t := by
  have h₁ U V :
      r.app U ⊗ₕ s.app V ∘ₒ i.app U ⊗ₕ j.app V = (F'.obj U ⊗ₒ G'.obj V).id := by
    rw [← Obj.Hom.tens_comp, ← LexMod.Hom.comp_app, ← LexMod.Hom.comp_app, hi, hj]
    exact id_tens_id ..
  have h₂ W : t.app W ∘ₒ k.app W = (H'.obj W).id := congrArg (·.app W) hk
  have h₃ U V :
      (x.iso U V).hom ∘ₒ k.on _ ∘ₒ t.on _ =
        (i.app U ⊗ₕ j.app V ∘ₒ r.app U ⊗ₕ s.app V) ∘ₒ (x.iso U V).hom := by
    rw [← Obj.Hom.tens_comp]
    exact hm U V
  obtain ⟨y, hy⟩ := x.exists_restrict i j k
    (fun _ _ => retract_inj (h₂ _))
    (fun U V => retract_inj (h₁ U V))
    (fun U V => by rw [← Obj.Hom.range_tens]; exact retract_range (h₂ _) (h₁ U V) (h₃ U V))
  refine ⟨y, hy, fun U V => ?_⟩
  apply (Obj.Hom.cancel_left (retract_inj (h₁ U V))).mp
  rw [← Obj.Hom.assoc, ← hy U V, Obj.Hom.assoc, h₃, Obj.Hom.assoc]

variable {f : F.Hom F} {g : G.Hom G} {h : H.Hom H}

theorem exists_slice (hf : f.Idem) (hg : g.Idem) (hh : h.Idem) (hm : x.IsMap x f g h) :
    ∃ y : XP₂ p q f.slice g.slice h.slice,
      y.IsMap x f.sliceIncl g.sliceIncl h.sliceIncl ∧
      x.IsMap y hf.sliceProj hg.sliceProj hh.sliceProj := by
  apply x.exists_retract hf.sliceProj_sliceIncl hg.sliceProj_sliceIncl
    hh.sliceProj_sliceIncl
  simpa only [Hom.Idem.sliceIncl_sliceProj] using hm

def slice (hf : f.Idem) (hg : g.Idem) (hh : h.Idem) (hm : x.IsMap x f g h) :
    XP₂ p q f.slice g.slice h.slice :=
  (x.exists_slice hf hg hh hm).choose

theorem isMap_sliceIncl (hf : f.Idem) (hg : g.Idem) (hh : h.Idem) (hm : x.IsMap x f g h) :
    (x.slice hf hg hh hm).IsMap x f.sliceIncl g.sliceIncl h.sliceIncl :=
  (x.exists_slice hf hg hh hm).choose_spec.1

theorem isMap_sliceProj (hf : f.Idem) (hg : g.Idem) (hh : h.Idem) (hm : x.IsMap x f g h) :
    x.IsMap (x.slice hf hg hh hm) hf.sliceProj hg.sliceProj hh.sliceProj :=
  (x.exists_slice hf hg hh hm).choose_spec.2

end OAI.NumberTheory.BSD.LexMod.XP₂
