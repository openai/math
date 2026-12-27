module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver

/-!
# Clipping raw quivers to supported vertices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P4.Rect.View

open Log
open scoped ZeroObject Classical

variable {R : Type*} [Ring R] {s t : Subring R}
    {I J : Type} [Quiver.{0} I] [Quiver.{0} J]

section Shutter

variable (p q : Prop) (X Y : Raw R)

/-- Keep an object if a condition holds; otherwise zero. -/
@[instance_reducible]
def shutter : Raw R := if p then X else 0

lemma shutter_open (hp : p) : shutter p X = X := _root_.ite_eq_left hp

lemma shutter_closed (hp : ¬p) : IsZero (shutter p X) := by
  simpa [shutter, hp] using isZero_zero (Raw R)

def shut : X ⟶ shutter p X :=
  if hp : p then eqToHom (shutter_open p X hp).symm else 0

def ajar : shutter p X ⟶ X :=
  if hp : p then eqToHom (shutter_open p X hp) else 0

@[reassoc (attr := simp)]
lemma ajar_shut : ajar p X ≫ shut p X = 𝟙 _ := by
  by_cases hp : p
  · simp [ajar, shut, hp]
  · exact (shutter_closed p X hp).eq_of_src _ _

@[reassoc]
lemma shut_ajar (hp : p) : shut p X ≫ ajar p X = 𝟙 _ := by
  simp [ajar, shut, hp]

lemma eqToHom_over (h : X = Y) (hX : X.over s) :
    Proj.Hom.over (eqToHom h) s := by
  subst h; exact hX

lemma shut_over (h : p → X.over s) : (shut p X).over s := by
  unfold shut
  split
  · exact eqToHom_over _ _ _ (h ‹p›)
  · exact .zero

lemma ajar_over (h : p → X.over s) : (ajar p X).over s := by
  unfold ajar
  split
  · apply eqToHom_over
    rw [shutter_open _ _ ‹p›]
    exact h ‹p›
  · exact .zero

lemma shutter_over (h : p → X.over s) : (shutter p X).over s := by
  show Proj.Hom.over (𝟙 (shutter p X)) s
  rw [← ajar_shut]; exact (ajar_over p X h).comp (shut_over p X h)

lemma shutter_over_map (f : X ⟶ Y)
    (hx : p → X.over s) (hy : q → Y.over s)
    (hf : p → q → f.over s) :
    (ajar p X ≫ f ≫ shut q Y).over s := by
  by_cases hp : p; swap
  · rw [(shutter_closed _ _ hp).eq_of_src (ajar p X ≫ f ≫ shut q Y) 0]
    exact .zero
  by_cases hq : q; swap
  · rw [(shutter_closed _ _ hq).eq_of_tgt (ajar p X ≫ f ≫ shut q Y) 0]
    exact .zero
  exact (ajar_over p X hx).comp ((hf hp hq).comp (shut_over q Y hy))

end Shutter

variable (X : View I (Raw R)) (P : I → Prop)

/-- Clip a quiver: zero objects away from selected vertices. -/
@[instance_reducible]
def clip : View I (Raw R) where
  obj i := shutter (P i) (X.obj i)
  map f := ajar _ _ ≫ X.map f ≫ shut _ _

lemma clip_map {i j} (f : i ⟶ j) :
    (X.clip P).map f = ajar _ _ ≫ X.map f ≫ shut _ _ := rfl

lemma clip_pre (u : J ⥤q I) :
    (X.clip P).pre u = (X.pre u).clip (fun j => P (u.obj j)) := rfl

def toClip (h : ∀ ⦃i j⦄ (_ : i ⟶ j), P j → P i) : X ⟶ X.clip P where
  app i := shut _ _
  naturality {i j} f := by
    by_cases hj : P j
    · rw [clip_map, shut_ajar_assoc _ _ (h f hj)]
    · exact (shutter_closed _ _ hj).eq_of_tgt ..

lemma isIso_toClip (h) (i) (hi : P i) : IsIso ((X.toClip P h).app i) :=
  ⟨ajar _ _, shut_ajar _ _ hi, ajar_shut ..⟩

/-- Support bound for a raw quiver at selected vertices. -/
structure OverOn (s : Subring R) : Prop where
  obj {i} (hi : P i) : (X.obj i).over s
  map {i j} (f : i ⟶ j) (hi : P i) (hj : P j) : (X.map f).over s

variable {X P}

namespace OverOn

variable (h : X.OverOn P s)
include h

lemma pre (u : J ⥤q I) :
    (X.pre u).OverOn (fun j => P (u.obj j)) s where
  obj hi := h.obj hi
  map f hi hj := h.map (u.map f) hi hj

lemma enlarge (hst : s ≤ t) : X.OverOn P t where
  obj hi i j := hst (h.obj hi i j)
  map f hi hj i j := hst (h.map f hi hj i j)

lemma fewer {Q : I → Prop} (w : ∀ i, Q i → P i) : X.OverOn Q s where
  obj hi := h.obj (w _ hi)
  map f hi hj := h.map f (w _ hi) (w _ hj)

lemma clip_obj (i) : ((X.clip P).obj i).over s := shutter_over _ _ h.obj
lemma clip_map {i j} (f : i ⟶ j) : ((X.clip P).map f).over s :=
  shutter_over_map _ _ _ _ _ h.obj h.obj (h.map f)

/-- Clip the quiver and view it over the smaller ring. -/
@[instance_reducible]
def within : View I (RawOver s) where
  obj i := RawOver.lift _ (h.clip_obj i)
  map f := RawOver.liftHom _ (h.clip_map f)

lemma forget_within : h.within.post (RawOver.forget _) = X.clip P := rfl

lemma within_pre (u : J ⥤q I) : (h.pre u).within = h.within.pre u := rfl

lemma enlarge_within (hst : s ≤ t) :
    (h.enlarge hst).within = h.within.post (RawOver.enlarge hst) := rfl

lemma within_zero (i) (hi : ¬ P i) : IsZero (h.within.obj i) := by
  rw [IsZero.iff_id_eq_zero]
  exact Proj.Hom.raw_ext ((shutter_closed _ _ hi).eq_of_src ..)

/-- Enter the clipped lift at a retained vertex. -/
def enter {i} (hi : P i) :
    RawOver.lift _ (h.obj hi) ≅ h.within.obj i where
  hom := RawOver.liftHom _ (shut_over _ _ h.obj)
  inv := RawOver.liftHom _ (ajar_over _ _ h.obj)
  hom_inv_id := Proj.Hom.raw_ext (shut_ajar _ _ hi)
  inv_hom_id := Proj.Hom.raw_ext (ajar_shut ..)

/-- A quiver arrow as an arrow over the ring of support. -/
def lifted {i j} (f : i ⟶ j) (hi : P i) (hj : P j) :
    RawOver.lift _ (h.obj hi) ⟶ RawOver.lift _ (h.obj hj) :=
  RawOver.liftHom _ (h.map f hi hj)

lemma within_map_eq {i j} (f : i ⟶ j) (hi : P i) (hj : P j) :
    h.within.map f = (h.enter hi).inv ≫ h.lifted f hi hj ≫ (h.enter hj).hom := rfl

@[reassoc]
lemma enter_nat {i j} (f : i ⟶ j) (hi : P i) (hj : P j) :
    h.lifted f hi hj ≫ (h.enter hj).hom = (h.enter hi).hom ≫ h.within.map f := by
  rw [within_map_eq h f hi hj, Iso.hom_inv_id_assoc]

variable {Q : I → Prop} (w : ∀ i, Q i → P i)

def trim (i) : h.within.obj i ⟶ (h.fewer w).within.obj i :=
  RawOver.liftHom _ ((ajar_over _ _ h.obj).comp (shut_over _ _ (h.fewer w).obj))

lemma trim_eq {i} (hi : Q i) :
    h.trim w i = (h.enter (w i hi)).inv ≫ ((h.fewer w).enter hi).hom := rfl

@[reassoc]
lemma trim_nat {i j} (f : i ⟶ j) (q : Q j → Q i) :
    h.within.map f ≫ h.trim w j =
      h.trim w i ≫ (h.fewer w).within.map f := by
  by_cases hj : Q j
  · rw [within_map_eq _ _ (w i (q hj)) (w j hj), trim_eq _ w hj,
      trim_eq _ w (q hj), within_map_eq _ _ (q hj) hj]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  · exact ((h.fewer w).within_zero j hj).eq_of_tgt _ _

/-- Restrict to a smaller downset of vertices. -/
def narrow (q : ∀ ⦃i j⦄ (_ : i ⟶ j), Q j → Q i) :
    h.within ⟶ (h.fewer w).within :=
  ⟨h.trim w, fun f => h.trim_nat w f (q f)⟩

lemma narrow_iso (q) (i) (hi : Q i) : IsIso ((h.narrow w q).app i) := by
  change IsIso (h.trim w i)
  rw [trim_eq _ w hi]
  infer_instance

end OverOn

end BSD.P4.Rect.View

end OAI.NumberTheory.BirchSwinnertonDyer
