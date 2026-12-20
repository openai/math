module

public import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
public import OAI.NumberTheory.BSD.Cat.ScaleDefs

/-!
## Cylinder cuts in a not-necessarily-flat tensor category

These are the core pencil column checks used when taking a Lex cut
cylinder in a reduced product. All that is needed of the second factor
is a length behaves well condition at values on the site.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function
namespace OAI.NumberTheory.BSD.LexMod.CylAux

variable {C : Stage} [C.Tensor]
variable {A B X Y Z : C.Obj}


/-- A spectator whose tensor always scales volume. We use the convention
putting the spectator on the right in cylinders. -/
def Proper (X : C.Obj) : Prop := X.tensRight.Scales X.vol

lemma Proper.vol (hX : Proper X) (A : C.Obj) :
    (A ⊗ₒ X).vol = A.vol * X.vol :=
  (hX.vol_obj A).trans (mul_comm ..)

lemma proper_iso (e : X ≅ₒ Y) (h : Proper Y) : Proper X := by
  refine ⟨X.vol_nonneg, fun A ↦ ?_⟩
  rw [tensRight_obj, ((Iso.refl A).tens e).vol_eq, e.vol_eq]
  exact h.vol_obj A

lemma Proper.len (hX : Proper X) (U : A.Cut) :
    len (U ⊗ₛ (⊤ : X.Cut)) = len U * X.vol := by
  rw [← tensRight_cut]
  exact (AddFun.Scales.len_cut hX U).trans (mul_comm ..)

variable [C.Strict]

/-- Preserving the column pullback when tensoring with a proper spectator. -/
theorem pull_left (f g : A ⟶ₒ B) (V : B.Cut) (hx : Proper X) :
    (f ⊗ₕ X.id).comap (V ⊗ₛ ⊤) ⊓ (g ⊗ₕ X.id).comap (V ⊗ₛ ⊤) =
      (f.comap V ⊓ g.comap V) ⊗ₛ ⊤ := by
  have : X.tensRight.Scaling := AddFun.Scales.scaling hx
  have := X.tensRight.exact_of_scaling
  rw [← tensRight_cut, ← tensRight_cut, X.tensRight.cut_inf,
    X.tensRight.cut_comap, X.tensRight.cut_comap]
  rfl

omit [C.Tensor] in
private lemma mono_of_vol {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} (h : f.RExact g)
    (v : Y.vol = X.vol + Z.vol) : Injective f := by
  have r := g.rank ⊤
  rw [Hom.map_top, Hom.range_eq_top.mpr h.surjective, top_inf_eq, ← h.exact.range] at r
  change Z.vol + len f.range = Y.vol at r
  rw [v, add_comm X.vol] at r
  have s := f.rank ⊤
  rw [Hom.map_top, add_left_cancel r, top_inf_eq] at s
  refine Hom.ker_eq_bot.mp (eq_of_len_eq bot_le ?_).symm
  rw [Cut.len_bot]
  exact add_left_cancel ((add_zero _).trans s.symm)

private lemma col_mono (A : C.Obj) (hx : Proper X) (hy : Proper Y) (hz : Proper Z)
    {f g : X ⟶ₒ Y} {i : Y ×ₒ Y ⟶ₒ Z} (h : (f.prod g).Short i) :
    Injective ((A.id ⊗ₕ f).prod (A.id ⊗ₕ g)) := by
  have inj : Injective (A.id ⊗ₕ f.prod g) := by
    apply mono_of_vol (h.rexact.id_tens A)
    rw [hx.vol, hz.vol, ← mul_add, ← h.vol, vol_prod, mul_add]
    exact (A.tensLeft.prodIso Y Y).vol_eq.trans (by rw [vol_prod, tensLeft_obj, hy.vol])
  suffices (A.tensLeft.prodIso Y Y).hom ∘ₒ (A.id ⊗ₕ f.prod g) =
      (A.id ⊗ₕ f).prod (A.id ⊗ₕ g) by
    rw [← this]
    exact (A.tensLeft.prodIso Y Y).injective.comp inj
  apply Hom.ext
  intro z
  change ((A.id ⊗ₕ fst Y Y) ((A.id ⊗ₕ f.prod g) z),
    (A.id ⊗ₕ snd Y Y) ((A.id ⊗ₕ f.prod g) z)) = _
  rw [Hom.tens_tens_apply, Hom.tens_tens_apply]
  rfl

/-- A pencil column on the proper spectator side has the pullback
property for the cylinder of *any* cut on the left. -/
theorem pull_right (hx : Proper X) (hy : Proper Y) (hz : Proper Z)
    {f g : X ⟶ₒ Y} {i : Y ×ₒ Y ⟶ₒ Z} (h : (f.prod g).Short i) (U : A.Cut) :
    (A.id ⊗ₕ f).comap (U ⊗ₛ ⊤) ⊓ (A.id ⊗ₕ g).comap (U ⊗ₛ ⊤) =
      U ⊗ₛ ⊤ := by
  rw [← U.ker_proj_tens_id, ← U.ker_proj_tens_id, ← Hom.ker_comp, ← Hom.ker_comp]
  have eq (f : X ⟶ₒ Y) : (U.proj ⊗ₕ Y.id) ∘ₒ (A.id ⊗ₕ f) =
      (U.quot.id ⊗ₕ f) ∘ₒ (U.proj ⊗ₕ X.id) := by
    rw [Hom.tens_comp_tens, Hom.tens_comp_tens]
    rfl
  rw [eq f, eq g]
  have inj := col_mono U.quot hx hy hz h
  ext x
  let y := (U.proj ⊗ₕ X.id) x
  change ((U.quot.id ⊗ₕ f) y = 0 ∧ (U.quot.id ⊗ₕ g) y = 0) ↔ y = 0
  constructor
  · intro h
    rw [← inj.eq_iff, map_zero]
    exact Prod.ext h.1 h.2
  · intro h
    simp only [h, map_zero, and_self]

end OAI.NumberTheory.BSD.LexMod.CylAux
