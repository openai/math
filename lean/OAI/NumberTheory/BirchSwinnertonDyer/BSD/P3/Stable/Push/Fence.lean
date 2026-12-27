module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Push.Tide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Depth.Loss
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Slopes

/-!
# A single guard pays for any receiver with that arm
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

open Common P4 Raw Formal _root_.HomologicalComplex HomologicalComplex
open scoped Formal.Lengths

namespace Push

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S)) (v : Place ℚ)

open Subobject

section
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B)

private lemma pulled [F.PreservesEpimorphisms] {X Y : A} (j : X ⟶ Y)
    {U : B} (k : F.obj X ⟶ U) [Mono k] (f : U ⟶ F.obj Y) [Mono f]
    (h : k ≫ f = F.map j) :
    mk k = pull f (fmap F (imageSubobject j)) := by
  rw [fmap_image, ← h, image_comp, pull_push_of_mono, imageSubobject_mono k]

variable [PreservesFiniteLimits F]

private lemma pass {X Y Z : A} {U V W : B}
    (f : X ⟶ Y) (g : X ⟶ Z) (u : U ⟶ V) (v : U ⟶ W)
    {i : U ⟶ F.obj X} {j : V ⟶ F.obj Y} {k : W ⟶ F.obj Z}
    {x y z a b c}
    (hu : u ≫ j = i ≫ F.map f)
    (hv : v ≫ k = i ≫ F.map g)
    (a' : a = pull i (fmap F x))
    (b' : b = pull j (fmap F y))
    (c' : c = pull k (fmap F z))
    (h : pull f y ⊓ pull g z ≤ x) :
    pull u b ⊓ pull v c ≤ a := by
  rw [a', b', c', ← pull_comp, ← pull_comp, hu, hv,
    pull_comp, pull_comp, ← fmap_pull, ← fmap_pull, ← pull_inf, ← fmap_inf]
  exact pull_mono _ (fmap_mono _ h)

end

private lemma real_jet (a : Sky C S) (d : ℝ) :
    J D M v a d =
      pull ((β D M v).app a) (fmap (guests C) ((band D M v a).depth d)) := by
  let f : (slots D M v .b).obj a ⟶ (guests C).obj (band D M v a).L := (β D M v).app a
  have : Mono f := inferInstanceAs (Mono ((β D M v).app a))
  exact pulled (guests C) ((band D M v a).jetι d) (jet D M v a d) f (jet_β D M v a d)

private lemma β_natural {a b : Sky C S} (f : a ⟶ b) (rt : a.val.root = b.val.root) :
    (slots D M v .b).map f ≫ (β D M v).app b =
      (β D M v).app a ≫ (guests C).map (((D.shift D a.val b.val M.ab).localMap v).mapL) := by
  erw [← actual_same D M v f rt]
  exact (β D M v).naturality f

private lemma detect (c : BinaryCut ℝ G) (h : c.Within (hub C S).Valid)
    {g} (f : Ribbon.Fenced (D.ribbon c.parent) (D.ribbon c.left)
      (D.ribbon c.right) (D.ribbon c.meet) c.i g) (d : ℝ) :
    (tide D M v).Detects c h (d + g v) d := by
  have w := h.mono (broaden v)
  obtain ⟨r⟩ := D.crossing f w.parent.sound w.left.sound w.right.sound w.meet.sound M.ab
  have e : d ≤ (Wide.Fee.shift g v).edge (d + g v) := by
    simp [Wide.Toll.edge]
  let a : Sky C S := ⟨_, h.parent⟩
  let x : Sky C S := ⟨_, h.left⟩
  let y : Sky C S := ⟨_, h.right⟩
  exact pass (guests C) _ _ _ _
    (β_natural D M v (homOfLE c.toLeft : a ⟶ x) rfl)
    (β_natural D M v (homOfLE c.toRight : a ⟶ y) rfl)
    (real_jet D M v a d) (real_jet D M v x _) (real_jet D M v y _)
    (r.detect v (le_add_of_nonneg_right (f.nonneg v)) e)

lemma loss : (tide D M v).Loss (budget M v) (hub C S) where
  hab := (Domain.long _).habitat
  cover _ _ f _ _ h := cover D M v f h
  detects snip a i leaf d := by
    have w := snip.within (Domain.long _).habitat a.property leaf
    obtain ⟨g,f,_⟩ := Waiver.fenced D _ (w.mono (broaden v))
    refine ⟨d+g v, fun b l eq h =>
      detect D M v _ h ⟨Waiver.forking D _ (h.mono (broaden v)), ?_⟩ d⟩
    -- Only the edited arm matters for this field.
    have veil (z : Veil) : (z.star b.val i).spoke i = (z.star a.val i).spoke i := by
      simp [Veil.star,Aster.spoke,eq]
    have e : b.val.spoke i = a.val.spoke i := eq
    change Spoke.Fence (b.val.spoke i) ((snip.l.star b.val i).spoke i)
      ((snip.r.star b.val i).spoke i) g
    rw [veil, veil, e]
    exact f.fence

end Push
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
