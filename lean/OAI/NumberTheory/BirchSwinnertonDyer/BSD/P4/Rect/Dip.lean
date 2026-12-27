module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.View.Clip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Ink

/-!
# Wet quiver rules and clipping
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rect

variable {p : Cfg} {M : Type}

abbrev onAxes (u : Set ℝ) (i : Ink p M) : Prop :=
  (i.face : Set ℝ) ⊆ u

lemma onAxes_down (u : Set ℝ) ⦃i j : Ink p M⦄ (f : i ⟶ j) :
    onAxes u j → onAxes u i :=
  fun h => (Finset.coe_subset.mpr (Ink.face_mono f)).trans h

namespace Wet

variable {r r' : Rate p}
  {C : Type*} [Category* C] [HasZeroMorphisms C]
  {X Y : Inks p M C}

lemma quotient (h : Wet X r) (e : X ⟶ Y) (he : ∀ i, Epi (e.app i)) :
    Wet Y r := by
  have ep : ∀ c i, Epi ((e.pigment c).app i) := fun _ _ => he _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m i j f
    rw [← cancel_epi ((e.pigment .main).app i), ← View.Hom.naturality_assoc,
      ← e.nat_inMark, ← e.nat_inMark_assoc, ← View.Hom.naturality, reassoc_of% h.in_sq m f]

  · intro m i j f
    rw [← cancel_epi ((e.pigment (.extension m)).app i), ← View.Hom.naturality_assoc,
      ← e.nat_outMark, ← e.nat_outMark_assoc, ← View.Hom.naturality,
      reassoc_of% h.out_sq m f]
  · intro i
    rw [IsZero.iff_id_eq_zero, ← cancel_epi ((e.pigment .unit).app (.eye i))]
    exact (h.unit_eye i).eq_of_src ..
  · intro m x v l l' hl
    rw [← cancel_epi (e.app .base), ← e.nat_stroke_assoc,
      ← View.Hom.nat_scroll, ← e.nat_stroke, reassoc_of% h.trunc m x v hl]
  · intro m x d a ha nn v l
    rw [← cancel_epi (e.app .base), ← e.nat_stroke_assoc,
      ← e.nat_outMark_assoc, ← View.Hom.nat_scroll, ← e.nat_up_assoc,
      ← View.Hom.nat_expand, reassoc_of% h.shade m x d a ha nn v l]
  · intro m x y lt s hs v i j k l a b
    rw [← cancel_epi (e.app .base), ← e.nat_stroke_assoc, ← e.nat_stroke_assoc,
      ← View.Hom.nat_scroll, ← View.Hom.nat_scroll, reassoc_of% h.level m x y lt hs a b]

lemma of_faithful {D : Type*} [Category* D] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.Faithful]
    (h : Wet (X.post F) r) : Wet X r where
  in_sq m _ _ f := F.map_injective (by simpa using! h.in_sq m f)
  out_sq m _ _ f := F.map_injective (by simpa using! h.out_sq m f)
  unit_eye i := (IsZero.iff_id_eq_zero _).mpr (F.map_injective ((h.unit_eye i).eq_of_src ..))
  trunc m x v _ _ hl := F.map_injective (by simpa using! h.trunc m x v hl)
  shade m x d a ha nn v l := F.map_injective (by simpa using! h.shade m x d a ha nn v l)
  level m x y lt _ hs _ _ _ _ _ a b := F.map_injective (by simpa using! h.level m x y lt hs a b)

structure Similar (r' r : Rate p) (u : Set ℝ) : Prop where
  high : ∀ s d a, (s.val.face : Set ℝ) ⊆ u → r'.High s d a → r.High s d a
  cost : ∀ {s t v i j k l}, (t.val.face : Set ℝ) ⊆ u →
    r'.Cost s t v i j k l → r.Cost s t v i j k l


lemma Similar.refl (r : Rate p) (u : Set ℝ) : Similar r r u :=
  ⟨fun _ _ _ _ => id, fun _ => id⟩

lemma change_rate (h : Wet X r) {u} (w : Similar r' r u)
    (off : ∀ i, ¬ onAxes u i → IsZero (X.obj i)) :
    Wet X r' := { h with
    shade := by
      intro m x d a ha nn v l
      by_cases e : ((p.single x).val.face : Set ℝ) ⊆ u
      · exact h.shade m x d a (w.high _ _ _ e ha) nn v l
      · exact (off (.hue .unit (.band (p.single x) v _ _)) e).eq_of_tgt _ _
    level := by
      intro m x y lt s hs v i j k l a b
      by_cases e : (s.val.face : Set ℝ) ⊆ u
      · exact h.level m x y lt hs (w.cost e a) (w.cost e b)
      · exact (off (.hue (.extension m) (.band s v k l)) e).eq_of_tgt _ _ }

variable {R : Type*} [Ring R] {s : Subring R}
    {L : Inks p M (Log.Raw R)} {u : Set ℝ}

lemma within (h : Wet L r) (o : L.OverOn (onAxes u) s)
    (w : Similar r' r u) : Wet o.within r' :=
  change_rate
    (of_faithful (Log.RawOver.forget s) (h.quotient (L.toClip (onAxes u) (onAxes_down _))
      (fun _ => epi_of_epi_fac (View.ajar_shut _ _))))
    w o.within_zero

end Wet

/-! ## Building such quivers -/

structure Tin (p : Cfg) (M : Type) (C : Type*) [Category* C] where
  base : C
  hue : Color M → Raw p C
  includeMark (m : M) : hue .main ⟶ hue (.extension m)
  project (m : M) : hue (.extension m) ⟶ hue .unit
  up (x d a) : base ⟶ (hue .unit).high (p.single x) d a
  stroke (m x v l) : base ⟶ (hue (.extension m)).band (p.single x) v 0 l

namespace Tin

variable {C : Type*} [Category* C] (T : Tin p M C)

@[instance_reducible]
def ink : Inks p M C where
  obj
    | .base => T.base
    | .hue c i => (T.hue c).obj i
  map
    | .pigment c f => (T.hue c).map f
    | .inMark m i => (T.includeMark m).app i
    | .outMark m i => (T.project m).app i
    | .up x d a => T.up x d a
    | .stroke m x v l => T.stroke m x v l


lemma pigment (c) : T.ink.pigment c = T.hue c := rfl
lemma inMark (m i) : T.ink.inMark m i = (T.includeMark m).app i := rfl

lemma outMark (m i) : T.ink.outMark m i = (T.project m).app i := rfl

lemma overOn {R : Type*} [Ring R] {s : Subring R} {u : Set ℝ} (X : Tin p M (Log.Raw R))
    (base : X.base.over s)
    (hue : ∀ c, (X.hue c).OverOn (fun i => (i.face : Set ℝ) ⊆ u) s)
    (inc : ∀ m i, (i.face : Set ℝ) ⊆ u → ((X.includeMark m).app i).over s)
    (proj : ∀ m i, (i.face : Set ℝ) ⊆ u → ((X.project m).app i).over s)
    (up : ∀ x d a, ((p.single x).val.face : Set ℝ) ⊆ u → (X.up x d a).over s)
    (stroke : ∀ m x v l, ((p.single x).val.face : Set ℝ) ⊆ u → (X.stroke m x v l).over s) :
    X.ink.OverOn (onAxes u) s where
  obj := by
    rintro (_|⟨c, i⟩) h
    · exact base
    · exact (hue c).obj h
  map f hi hj := by
    cases f with
    | pigment c g => exact (hue c).map g hi hj
    | inMark m i => exact inc m i hj
    | outMark m i => exact proj m i hj
    | up x d a => exact up x d a hj
    | stroke m x v l => exact stroke m x v l hj

end Tin
end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
