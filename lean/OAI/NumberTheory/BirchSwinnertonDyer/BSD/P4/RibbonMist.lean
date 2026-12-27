module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Near
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.CapturesG.Lifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical.Vanish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Reflection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sound

/-!
# Testing critical vanishing with exponentially small rank errors

We can ignore such errors (`WX.Mist`) in arbitrary windows **when testing** e.g.
whether a slot restriction becomes an isomorphism: the represented result follows by
applying the same proof in the echo window. Similarly we can test for a left inverse
on critical cokernels; here we package the criterion using absolute exactness.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat _root_.CategoryTheory CategoryTheory Limits Log

namespace Critical

/-- Reflects membership in the image under composition with `f`. -/
@[expose] def Backward {C : Type*} [Category* C] [Abelian C]
    {A B X Y : C} (i : A ⟶ X) (j : B ⟶ Y) (f : X ⟶ Y) : Prop :=
  ∀ ⦃S : C⦄ (x : S ⟶ X), InImage j (x ≫ f) → InImage i x

/-- Left inverse mod a subimage, killing the target subimage. -/
@[expose] def Reclaims {C : Type*} [Category* C] [Preadditive C]
    {A B X Y : C} (i : A ⟶ X) (j : B ⟶ Y) (f : X ⟶ Y) : Prop :=
  ∃ v : Y ⟶ X, j ≫ v = 0 ∧ ∃ w, f ≫ v - 𝟙 X = w ≫ i

namespace Backward
open Preadditive

private lemma exact {C : Type*} [Category* C] [Abelian C]
    {A B X Y : C} {i : A ⟶ X} {j : B ⟶ Y} {f : X ⟶ Y}
    (h : Backward i j f) (q : Y ⟶ Y) (r : Y ⟶ B)
    (e : q + r ≫ j = 𝟙 _) (z : i ≫ f ≫ q = 0) :
    ExactPair i (f ≫ q) := by
  refine ⟨z, ?_⟩
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  apply h (kernel.ι (f ≫ q)) _ _ (cokernel.condition i)
  apply InImage.of_factor (kernel.ι (f ≫ q) ≫ f ≫ r)
  simp only [Category.assoc]
  rw [← show _ = r ≫ j from (eq_sub_iff_add_eq'.mpr e).symm,
    comp_sub, comp_sub, kernel.condition, Category.comp_id, sub_zero]

lemma iso {C : Type*} [Category* C] [Abelian C]
    {A B X Y A' B' X' Y' : C} {i : A ⟶ X} {j : B ⟶ Y} {f : X ⟶ Y}
    {i' : A' ⟶ X'} {j' : B' ⟶ Y'} {f' : X' ⟶ Y'}
    (h : Backward i j f) (a : A ≅ A') (b : B ≅ B') (u : X ≅ X') (v : Y ≅ Y')
    (ei : i ≫ u.hom = a.hom ≫ i') (ej : j ≫ v.hom = b.hom ≫ j')
    (ef : f ≫ v.hom = u.hom ≫ f') :
    Backward i' j' f' := by
  intro S x hx
  have w := hx.forward b.inv v.inv (by
    rw [← cancel_mono v.hom, Category.assoc, Category.assoc, ej]; simp)
  have ex : (x ≫ u.inv) ≫ f = (x ≫ f') ≫ v.inv := by
    rw [← cancel_mono v.hom, Category.assoc, ef]; simp
  rw [← ex] at w
  simpa using (h _ w).forward _ _ ei

variable {P Q : Type*} [Category* P] [Category* Q] [Preadditive P] [Preadditive Q]
variable {A B X Y : P} {i : A ⟶ X} {j : B ⟶ Y} {f : X ⟶ Y}

/-- Descent from exactness after echo; the absolute witness is the required left inverse
modulo the obliging subimages. -/
lemma reclaims (F : P ⥤ Q) [F.Additive] [F.Faithful] (hF : ReflectsGInv F)
    (h : Backward ((reps Q).map (F.map i)) ((reps Q).map (F.map j))
      ((reps Q).map (F.map f)))
    (hj : IsSplitMono j) (g : A ⟶ B) (e : i ≫ f = g ≫ j) :
    Reclaims i j f := by
  let r := retraction j
  let q := 𝟙 Y - r ≫ j
  have z : j ≫ q = 0 := by simp [q, r, comp_sub]
  have E : AbsExact i (f ≫ q) := by
    apply AbsExact.of_map F hF
    apply absExact_of_reps
    rw [F.map_comp, (reps Q).map_comp]
    apply h.exact _ ((reps Q).map (F.map r))
    · simp [q]
    · rw [← Category.assoc, ← (reps Q).map_comp, ← (reps Q).map_comp,
        ← F.map_comp, ← F.map_comp,e,Category.assoc,z,comp_zero,F.map_zero,Functor.map_zero]
  obtain ⟨w,v,ev⟩ := E.weak
  refine ⟨q ≫ v, by rw [← Category.assoc,z,zero_comp], -w, ?_⟩
  rw [ev, Category.assoc, sub_add_eq_sub_sub_swap, sub_self, zero_sub, neg_comp]

end Backward


lemma Reclaims.map {P Q : Type*} [Category* P] [Category* Q]
    [Preadditive P] [Preadditive Q] {A B X Y : P} {i : A ⟶ X} {j : B ⟶ Y} {f : X ⟶ Y}
    (F : P ⥤ Q) [F.Additive] (h : Reclaims i j f) :
    Reclaims (F.map i) (F.map j) (F.map f) := by
  obtain ⟨v,hv,w,h⟩ := h
  refine ⟨F.map v, by rw [← F.map_comp,hv,F.map_zero], F.map w, ?_⟩
  simpa using congrArg F.map h

end Critical

open Critical

namespace WX

variable {C : Context} (W : WX C)

/-- An error rate lenient enough to ignore exponentially small errors. -/
structure Mist where
  rate : ErrorRate W.α
  le : ErrorRate.near W.b.u ≤ rate

namespace Mist

variable {W} (m : W.Mist)

abbrev Q := C.R.rankA.Q (L := C.R.plot) (b := W.b)
  (S := fun i => C.R.palette.live (W.support i)) m.rate

/-- Change of coefficients ignoring exponential errors. -/
abbrev change := Obj.change m.Q


/-- Discard a represented packet of very small rank. -/
theorem tiny {x : W.Box} {A : W.α → Dress C} (c : x.Captures A)
    (h : ∀ i, C.R.rankA.mat (A i).raw.proj ≤ Real.exp (-W.b.u i)) :
    IsZero (m.change.obj x.sec) := by
  have z : IsZero (m.Q.obj c.vp) := by
    rw [IsZero.iff_id_eq_zero, ← m.Q.map_id]
    refine (C.R.rankA.map_eq_zero_iff ..).mpr ?_
    apply m.le
    refine ⟨1, zero_le_one, fun i => ?_⟩
    rw [one_mul]
    exact ENNReal.ofReal_le_ofReal (h i)
  exact ((reps _).map_isZero z).of_iso (c.rep.change m.Q).iso

end Mist

/-- Echo window. -/
abbrev mistEcho := W.pull Prod.fst W.b.bump

instance [Nonempty W.α] : Nonempty W.mistEcho.α := inferInstanceAs (Nonempty (W.α × ℕ))

abbrev mistReturn : W.mistEcho.Mist := ⟨W.b.error, W.b.near_bump_le_error⟩

abbrev mistStep : W.Step W.mistEcho := W.pullStep _ _ ⟨W.b.le_bump, by
  apply (Bound.Lin.refl _).of_le
  intro i
  rw [W.b.bump_u_eq,Budget.comp_u,abs_of_pos (W.b.u_pos _)]
  have : 0 ≤ W.b.radius i := mul_nonneg (zero_le_one.trans (le_max_left ..)) (Nat.cast_nonneg _)
  exact (le_add_of_nonneg_right this).trans (le_abs_self _)⟩

/-- Echo functor/composite. -/
abbrev listens := W.mistStep.pull ⋙ W.mistReturn.Q

private abbrev mistSupport := fun i => C.R.palette.live (W.support i)

private theorem listens_faithful : W.listens.Faithful :=
  inferInstanceAs ((C.R.rankA.echo (L := C.R.plot) (S := W.mistSupport) W.b).Faithful)

private theorem listens_ginv : ReflectsGInv W.listens :=
  Complete.reflectsGInv C.R.complete_plot (S := W.mistSupport) (fun _ => C.R.palette_closed _) W.b

namespace Box.CapturesG
variable {W} {x : W.Box} {y : W.mistEcho.Box} {A : W.α → Dress C}

/-- The representation after repetition. -/
def repeated (c : x.Captures A) (d : y.Captures (fun i => A (W.mistStep.r i)))
    (e : W.mistStep.MatchBox x y) :
    RepBy (W.mistReturn.change.obj y.sec) (W.listens.obj c.vp) :=
  (d.rep.post (c.stepIso W.mistStep e d.sound.blank).symm).change W.mistReturn.Q


variable {x' : W.Box} {y' : W.mistEcho.Box} {A' : W.α → Dress C}
    {c : x.Captures A} {d : y.Captures (fun i => A (W.mistStep.r i))}
    {c' : x'.Captures A'} {d' : y'.Captures (fun i => A' (W.mistStep.r i))}
    {f : y.sec ⟶ y'.sec}

theorem repeated_rel (a : c.vp ⟶ c'.vp)
    (e : W.mistStep.MatchBox x y) (e' : W.mistStep.MatchBox x' y')
    (l : d.Lifts d' f (fun i => a.raw (W.mistStep.r i))) :
    (c.repeated d e).Rel (c'.repeated d' e') (W.mistReturn.change.map f) (W.listens.map a) := by
  let i := c.stepIso W.mistStep e d.sound.blank
  let j := c'.stepIso W.mistStep e' d'.sound.blank
  suffices (d.rep.post i.symm).Rel (d'.rep.post j.symm) f (W.mistStep.pull.map a) from
    this.change W.mistReturn.Q
  have w : i.hom ≫ l.hom = W.mistStep.pull.map a ≫ j.hom := by
    apply VP.Hom.ext
    intro t
    unfold i j
    rw [VP.Hom.raw_comp, VP.Hom.raw_comp,step_raw,step_raw]
    erw [Category.id_comp, Category.comp_id]
    rfl
  have r := (RepBy.Rel.symm (e := Iso.refl _) (d.rep.rel_post i.symm)).comp
    (l.rel.comp (d'.rep.rel_post j.symm))
  erw [Iso.refl_inv,Category.id_comp,Category.comp_id,← Category.assoc,w,
    Category.assoc, j.hom_inv_id,Category.comp_id] at r
  exact r

theorem reflect_iso (a : c.vp ⟶ c'.vp)
    (e : W.mistStep.MatchBox x y) (e' : W.mistStep.MatchBox x' y')
    (l : d.Lifts d' f (fun i => a.raw (W.mistStep.r i)))
    (iso : IsIso (W.mistReturn.change.map f)) : IsIso a := by
  have := W.listens_faithful
  have := W.listens_ginv.reflectsIsomorphisms
  have : IsIso (W.listens.map a) := by
    rw [← (repeated_rel a e e' l).send]
    infer_instance
  exact isIso_of_reflects_iso a W.listens

end Box.CapturesG

theorem reflect_reclaims {A B X Y : W.vp}
    (i : A ⟶ X) (j : B ⟶ Y) (f : X ⟶ Y)
    {A' B' X' Y' : Obj _} {i' : A' ⟶ X'} {j' : B' ⟶ Y'} {f' : X' ⟶ Y'}
    {a : RepBy A' (W.listens.obj A)} {b : RepBy B' (W.listens.obj B)}
    {x : RepBy X' (W.listens.obj X)} {y : RepBy Y' (W.listens.obj Y)}
    (hi : a.Rel x i' (W.listens.map i))
    (hj : b.Rel y j' (W.listens.map j))
    (hf : x.Rel y f' (W.listens.map f))
    (h : Backward i' j' f')
    (hs : IsSplitMono j)
    (g : A ⟶ B) (e : i ≫ f = g ≫ j) :
    Reclaims i j f := by
  have := W.listens_faithful
  exact Backward.reclaims W.listens W.listens_ginv
    (h.iso _ _ _ _ hi.hom hj.hom hf.hom) hs g e

end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
