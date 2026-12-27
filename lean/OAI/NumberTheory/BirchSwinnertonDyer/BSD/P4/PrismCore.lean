module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Atlantic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lambda
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Shrink.Epic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Focus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.StepTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.OnePlace

/-!
# Integral arithmetic sectors: characterization

Specify the sector projectors on all ribbons simultaneously, by means of
naturality under spoke shrinks, clipping invertibility, and locality
conditions. The requirements determine the action uniquely. This will
be useful e.g. for transferring quantitative bounds without any
dependence on a particular construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Depth Log Time

namespace SectorProj

variable {C : Type*} [Category* C] [Preadditive C]
  {D : Type*} [Category* D] [Preadditive D]
  {ι : Type*} {I : Finset ι} {X : C}

lemma ext {P Q : SectorProj I X}
    (h : ∀ s, P.cut s = Q.cut s) : P = Q := by
  rcases P with ⟨⟨p, _, _, _⟩, _⟩
  rcases Q with ⟨⟨q, _, _, _⟩, _⟩
  have e : p = q := funext h
  subst e; rfl

variable (P : SectorProj I X) (F : C ⥤ D) [F.Additive]

abbrev image : SectorProj I (F.obj X) where
  cut s := F.map (P.cut s)
  empty := by rw [P.empty, F.map_zero]
  inter hs ht := by rw [P.inter hs ht, F.map_comp]
  compl hs := by rw [P.compl hs, F.map_sub]
  univ := by rw [P.univ, F.map_id]

lemma image_cut (s) : (P.image F).cut s = F.map (P.cut s) := rfl

variable {P} {u : Set (ι → ℝ)}

lemma image_supported (h : P.SupportedOn u) : (P.image F).SupportedOn u := by
  intro s hs hd
  rw [image_cut, h hs hd, F.map_zero]

lemma Tight.image (h : P.Tight) : (P.image F).Tight := by
  obtain ⟨_, e, hu⟩ := h
  exact ⟨_, e, image_supported _ hu⟩

lemma free_of_image [F.Faithful] (h : (P.image F).Free) : P.Free := by
  intro Y i hi j hj ne a f k
  apply F.map_injective
  rw [F.map_zero]
  refine h hi hj ne a _ (fun ε pos => ?_)
  rw [image_cut, ← F.map_comp, k _ pos]

end SectorProj

namespace Ribbon
variable {C : Context} {X Y Z : Ribbon}

abbrev Ocean (C : Context) := Atlantic (.infinite ()) Place.sizeR C.tame (Raw.pack C.R.A)

lemma singleTame (hx : X.Valid C) :
    Wide.Frame.Tame C.tame Place.sizeR (0 : Unit → ℝ) (fun _ => X.frame C) :=
  (Ctrl.const _ hx).frame_tame

/-- All Laurent systems of this ribbon. -/
abbrev Valid.atl (hx : X.Valid C) : Ocean C :=
  ⟨X.wide C, X.frame C, singleTame hx⟩

variable (hx : X.Valid C) (hy : Y.Valid C) (hz : Z.Valid C)

lemma Restrict.lifts (g : X.Restrict Y) : hx.atl.Lifts hy.atl (res C X Y) :=
  .of_one (restrict_tame (.const _ hx) (.const _ hy) (fun _ => g)) (g.fits hx hy)

/-- Restriction for a shrink, on Laurent systems. -/
abbrev Valid.trim (g : X.Shrink Y) : hx.atl ⟶ hy.atl :=
  Atlantic.ofSmooth _ _ _ (g.restrict.lifts hx hy)

namespace Valid

@[simp] lemma trim_refl : hx.trim hx (.refl X) = 𝟙 _ := by
  simp [trim, res_self hx]
  exact Atlantic.ofSmooth_id _

@[reassoc] lemma trim_comp (f : X.Shrink Y) (g : Y.Shrink Z) :
    hx.trim hy f ≫ hy.trim hz g = hx.trim hz (f.trans g) := by
  simp [trim, Atlantic.ofSmooth_comp, (f.restrict.link hx hy).comp (g.restrict.link hy hz)]

lemma focus_stays (h : X.Valid C) (I t ε) : (X.focus I t ε).Valid C :=
  Good.focus h I t ε

end Valid
end Ribbon

namespace Rays

open Ribbon

abbrev Times := Set (ℝ → ℝ)

abbrev atFinite {C : Context} {A B : Ocean C} (f : A ⟶ B) (p : Nat.Primes) :=
  f.finiteMap (.finite p) (by simp)

abbrev atPlace (C : Context) (v : Place ℚ) : Ocean C ⥤ RCat C.tame .L :=
  Atlantic.localFunctor v

/-- Characterizing properties of an arithmetic sector action. -/
structure Prism (C : Context) where
  proj {X : Ribbon} (hx : X.Valid C) : SectorProj X.star.face hx.atl
  back {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C) {s : Times} :
    X.Clip Y s → (hy.atl ⟶ hx.atl)
  junk {X : Ribbon} (hx : X.Valid C) {s} :
    ¬ IsSector X.star.face s → (proj hx).cut s = 0
  supported {X : Ribbon} (hx : X.Valid C) : (proj hx).SupportedOn X.times
  local_free {X : Ribbon} (hx : X.Valid C) (v : Place ℚ) :
    ((proj hx).image (atPlace C v)).Free
  strict {X : Ribbon} (hx : X.Valid C) {p} (hp : X.ShortAt p) (s) :
    (atFinite ((proj hx).cut s) p).Fits 1
  natural {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C)
    (g : X.Shrink Y) {s} (hs : IsSector X.star.face s) :
    (proj hx).cut s ≫ hx.trim hy g = hx.trim hy g ≫ (proj hy).cut s
  back_strict {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C)
    {s} (g : X.Clip Y s) {p} (hp : X.ShortAt p) :
    (atFinite (back hx hy g) p).Fits 1
  forward {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C)
    {s} (g : X.Clip Y s) :
    hx.trim hy g.toShrink ≫ back hx hy g = (proj hx).cut s
  backward {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C)
    {s} (g : X.Clip Y s) :
    back hx hy g ≫ hx.trim hy g.toShrink = (proj hy).cut s
  backed {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C)
    {s} (g : X.Clip Y s) :
    back hx hy g ≫ (proj hx).cut s = back hx hy g

namespace Prism

variable {C : Context} {X Y : Ribbon} (P Q : Prism C)
  (hx : X.Valid C) (hy : Y.Valid C) {s : Times}

lemma free : (P.proj hx).Free :=
  SectorProj.free_of_image _ (P.local_free hx (.infinite ()))

lemma tight : (P.proj hx).Tight :=
  SectorProj.tight_ribbon (P.supported hx) hx.arithmetic

lemma backed' (g : X.Clip Y s) :
    (P.proj hy).cut s ≫ P.back hx hy g = P.back hx hy g := by
  rw [← P.backward hx hy g, Category.assoc, P.forward, P.backed]

lemma cut_trim_of_times (g : X.Shrink Y) (hs : IsSector X.star.face s)
    (e : Y.times ⊆ s) :
    (P.proj hx).cut s ≫ hx.trim hy g = hx.trim hy g := by
  rw [P.natural hx hy g hs, (P.supported hy).cover (g.face ▸ hs) e, (P.proj hy).univ,
    Category.comp_id]

lemma proj_eq : P.proj hx = Q.proj hx := by
  have loc : (P.proj hx).Local (Q.proj hx) X.star.face (𝟙 hx.atl) := by
    intro t ε pos
    refine ⟨ε / 4, by positivity, ?_⟩
    let hv := hx.focus_stays X.star.face t ε
    let g := X.clip_focus X.star.face t ε
    rw [Category.id_comp, ← Q.forward hx hv g, ← Category.assoc,
      P.cut_trim_of_times _ _ _ .ball (X.times_focus t Finset.Subset.rfl pos)]
  apply SectorProj.ext; intro s
  by_cases hs : IsSector X.star.face s
  · simpa using SectorProj.locality _ _ (Q.tight hx) (@Q.free _ _ hx _)
      Finset.Subset.rfl Finset.Subset.rfl loc hs
  · rw [P.junk _ hs, Q.junk _ hs]

lemma back_eq (g : X.Clip Y s) :
    P.back hx hy g = Q.back hx hy g := by
  rw [← P.backed, P.proj_eq Q, ← Q.forward hx hy g, ← Category.assoc, P.backward,
    P.proj_eq Q, Q.backed']

instance : Subsingleton (Prism C) where
  allEq P Q := by
    have a : @P.proj = @Q.proj := by funext; exact P.proj_eq Q _
    have b : @P.back = @Q.back := by funext; exact P.back_eq Q _ _ _
    cases P; cases Q
    simp only at a b
    subst a b
    rfl

end Prism
end Rays
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
