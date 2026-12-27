module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Down
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum.BinSum
public import OAI.NumberTheory.BirchSwinnertonDyer.HomologicalComplex.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# The fiber in shifted grading
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex mappingFiber

lemma im_le {A B : C} {f : A ⟶ B} {U : Subobject B} :
    imageSubobject f ≤ U ↔ f ≫ U.proj = 0 := by rw [← image_le_kernel_iff, ← pull_bot, pull_proj_bot]

variable {X Y : CochainComplex C ℤ} (f : X ⟶ Y)

/-- Fibers, with our fixed grading. -/
abbrev flask := mappingFiber (down.map f)

namespace flask

@[instance_reducible]
def raw (i j : ℤ) (h : j + 1 = i) :
    BinSum (X.X (i + 1)) (Y.X (j + 1)) where
  pt := (flask f).X i
  fst := fst (down.map f) i
  snd := snd (down.map f) i j h
  inl := inl (down.map f) i
  inr := inr (down.map f) i j h
  inl_fst := inl_fst (down.map f) i
  inl_snd := inl_snd (down.map f) i j h
  inr_fst := inr_fst (down.map f) i j h
  inr_snd := inr_snd (down.map f) i j h
  total := total (down.map f) i j h

@[instance_reducible]
def raw' (i j : ℤ) (h : j + 1 = i) :
    BinSum (X.X (i + 1)) (Y.X i) :=
  (raw f i j h).changeLegs (.refl _) (eqToIso (congrArg Y.X h))

@[instance_reducible]
def split (i : ℤ) : BinSum (X.X (i + 1)) (Y.X i) := raw' f i (i - 1) (by simp)

lemma fst_split (i) : (split f i).fst = fst (down.map f) i :=
  comp_id (fst (down.map f) i)

lemma snd_' (i j : ℤ) (h : j + 1 = i) : (split f i).snd = (raw' f i j h).snd := by
  have : j = i - 1 := by omega
  subst j
  rfl

lemma snd_split (i) : (split f (i + 1)).snd = snd (down.map f) (i + 1) i rfl := by
  rw [snd_' f _ i rfl]
  exact comp_id _

lemma next_fst (i) : (flask f).d i (i + 1) ≫ (split f (i + 1)).fst =
    (split f i).fst ≫ X.d (i + 1) (i + 1 + 1) := by rw [fst_split, fst_split]; exact d_fst ..

lemma next_snd (i) : (flask f).d i (i + 1) ≫ (split f (i + 1)).snd =
    (split f i).fst ≫ f.f (i + 1) - (split f i).snd ≫ Y.d i (i + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp⟩
  rw [fst_split, snd_split, snd_split]
  exact d_snd _ _ _ _ rfl rfl

lemma next (i) : (flask f).d i (i + 1) =
    (split f i).mat (split f (i + 1)) (X.d (i + 1) (i + 1 + 1)) 0 (f.f (i + 1)) (-Y.d i (i + 1)) := by
  apply (split _ _).hom_ext
  · rw [next_fst, BinSum.mat_fst, BinSum.desc, comp_zero, add_zero]
  · rw [next_snd, BinSum.mat_snd, BinSum.desc, comp_neg, sub_eq_add_neg]

section
variable {X' Y' : CochainComplex C ℤ} (g : X' ⟶ Y')
  (a : X ⟶ X') (b : Y ⟶ Y') (w : a ≫ g = f ≫ b)

def send (e : a ≫ g = f ≫ b) : flask f ⟶ flask g :=
  mappingFiber.map _ _ (down.map a) (down.map b) (by rw [← Functor.map_comp, e, Functor.map_comp])

lemma send_f (i) : (send f g a b w).f i =
    (split f i).map (split g i) (a.f (i + 1)) (b.f i) := by
  apply (split g i).hom_ext
  · rw [BinSum.map_fst, fst_split, fst_split]
    exact mappingFiber.map_f_fst ..
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp⟩
    rw [BinSum.map_snd, snd_split, snd_split]
    exact mappingFiber.map_f_snd ..
end

section collar
variable (M : ∀ i, Subobject (Y.X i))

abbrev waste : CochainComplex C ℤ where
  X i := (M i).quot
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp ..

abbrev stain (i) := (split f i).snd ≫ (M i).proj

/-- Test membership by recording (y', y) modulo M. -/
def discard : flask f ⟶ flask (𝟙 (waste M)) :=
  CochainComplex.ofHom
    (fun i => (split (𝟙 (waste M)) i).lift ((flask f).d i (i + 1) ≫ stain f M (i + 1)) (stain f M i)) (by
      intro i
      apply (split (𝟙 (waste M)) _).hom_ext
      · simp [next_fst]
      · simp [next_snd])

lemma discard_eq (i) : (discard f M).f i =
    (split (𝟙 (waste M)) i).lift ((flask f).d i (i + 1) ≫ stain f M (i + 1)) (stain f M i) := rfl

def collar (i) : Subobject ((flask f).X i) :=
  kernelSubobject ((discard f M).f i)

lemma collar_sub : (flask f).IsSub (collar f M) := by
  unfold collar
  simpa [pull_bot] using (IsSub.bot.pull (discard f M))

lemma cast_L (i) : (split f i).inl ≫ (discard f M).f i =
    (f.f (i + 1) ≫ (M (i + 1)).proj) ≫ (split (𝟙 (waste M)) i).inl := by
  apply (split (𝟙 (waste M)) i).hom_ext
  · rw [discard_eq, assoc, BinSum.lift_fst, assoc, (split (𝟙 (waste M)) i).inl_fst, comp_id,
      stain, ← assoc (flask f |>.d _ _), next_snd]
    simp
  · simp [discard_eq, stain]

/-- Reduction to one cut. -/
lemma collar_qi (h : ∀ i, Epi (f.f i ≫ (M i).proj)) : QuasiIso (collar_sub f M).ι := by
  have ep (i) : Epi ((discard f M).f i) := by
    let t := split (𝟙 (waste M)) i
    apply epi_of_cancel_zero
    intro _ g e
    have e₁ : t.inl ≫ g = 0 := by
      rw [← cancel_epi (f.f (i + 1) ≫ (M (i + 1)).proj), comp_zero, ← assoc, ← cast_L, assoc, e, comp_zero]
    have eq := congrArg (· ≫ g) t.total
    rw [add_comp, id_comp, assoc, e₁, comp_zero, zero_add, assoc] at eq
    rw [← eq, ← assoc, discard_eq, BinSum.lift_snd] at e
    have ei : t.inr ≫ g = 0 := by
      rw [← cancel_epi (stain f M i), e, comp_zero]
    rw [← eq, ei, comp_zero]
  have ses : IsSES (collar_sub f M).ι (discard f M) := by
    refine .of_f fun i => ?_
    change IsSES (kernelSubobject _).arrow _
    exact (IsSES.kernel _).of_iso (kernelSubobjectIso _).symm (.refl _) (.refl _)
      (by simp) (by simp)
  exact ses.quasiIso_f_iff.mpr (acyclic_id _)

lemma image_collar {G : C} (i) (z : G ⟶ (flask f).X i) :
    imageSubobject z ≤ collar f M i ↔
      imageSubobject (z ≫ (split f i).snd) ≤ M i ∧
      imageSubobject (z ≫ (flask f).d i (i + 1) ≫ (split f (i + 1)).snd) ≤ M (i + 1) := by
  rw [collar, image_le_kernel_iff]
  let t := split (𝟙 (waste M)) i
  rw [show z ≫ (discard f M).f i = 0 ↔ ((z ≫ (discard f M).f i) ≫ t.snd = 0 ∧ (z ≫ (discard f M).f i) ≫ t.fst = 0) from
      ⟨by intro h; simp [h], fun h => t.hom_ext ((zero_comp ..).trans h.2.symm).symm
        ((zero_comp ..).trans h.1.symm).symm⟩]
  simp only [discard_eq, t, stain, assoc, BinSum.lift_fst, BinSum.lift_snd, im_le]

end collar
end flask

/-! ## Sheared lattices -/

section
variable {A B Z : C} (s : BinSum A B)
  (H : Z ⟶ A) (j : Z ⟶ B) (U : Subobject A)

/-- Split sum after shearing by a graph. -/
def tilt : Subobject s.pt := U.push s.inl ⊔ imageSubobject (s.lift H j)

namespace tilt

lemma inl : MapsTo s.inl U (tilt s H j U) := le_sup_left

lemma roof : imageSubobject (s.lift H j) ≤ tilt s H j U := le_sup_right

lemma mono : Monotone (tilt s H j) :=
  fun _ _ h => sup_le_sup (push_mono _ h) le_rfl

lemma snd : (tilt s H j U).push s.snd = imageSubobject j := by
  rw [tilt, push_sup, ← push_comp, ← image_comp]; simp

variable [Mono j]

section
variable (t : BinSum (U : C) Z)

def join : t.pt ⟶ s.pt := t.desc (U.arrow ≫ s.inl) (s.lift H j)

omit [Mono j] in
lemma join_snd : join s H j U t ≫ s.snd = t.snd ≫ j := by
  apply t.hom_ext' <;> simp [join]

instance : Mono (join s H j U t) := mono_of_cancel_zero _ (by
  intro X a h
  have e : a ≫ t.snd = 0 := by
    rw [← cancel_mono j, assoc, ← join_snd s H, ← assoc, h, zero_comp, zero_comp]
  apply t.hom_ext _ (by rw [e, zero_comp])
  unfold join BinSum.desc at h
  rw [comp_add, ← assoc a t.snd, e, zero_comp, add_zero, ← assoc] at h
  rw [← cancel_mono (U.arrow ≫ s.inl), h, zero_comp, zero_comp])

omit [Mono j] in
lemma range_join : imageSubobject (join s H j U t) = tilt s H j U := by
  rw [← push_top, ← t.subobj_top, BinSum.subobj, push_sup]
  simp only [join, ← image_comp, BinSum.inl_desc, BinSum.inr_desc, push_top]
  rfl

def iso : t.pt ≅ (tilt s H j U : C) :=
  (isoOfEqMk _ (join s H j U t) (by rw [← imageSubobject_mono, range_join])).symm

lemma hom_arrow : (iso s H j U t).hom ≫ (tilt s H j U).arrow = join s H j U t := by simp [iso]
end

@[instance_reducible]
def duo : BinSum (U : C) Z :=
  (BinSum.std _ _).changePt (iso s H j U (BinSum.std _ _))

lemma left : (duo s H j U).inl ≫ (tilt s H j U).arrow = U.arrow ≫ s.inl := by
  unfold duo
  simp [BinSum.changePt, hom_arrow]
  exact BinSum.inl_desc ..

lemma right : (duo s H j U).inr ≫ (tilt s H j U).arrow = s.lift H j := by
  unfold duo
  simp [BinSum.changePt, hom_arrow]
  exact BinSum.inr_desc ..

lemma duo_arrow : (tilt s H j U).arrow = join s H j U (duo s H j U) := by
  apply (duo s H j U).hom_ext' <;> simp [left, right, join]

end tilt
end

namespace flask

variable (M : ∀ i, Subobject (Y.X i))

lemma pull_collar (i) :
    (collar f M i).pull (split f i).inl =
      (M (i + 1)).pull (f.f (i + 1)) := by
  rw [collar, ← pull_bot, ← pull_comp, cast_L, pull_comp, pull_bot, kernel_eq_bot_iff.mpr inferInstance,
    pull_comp, pull_proj_bot]

/-- A matching section writes the collar as a tilt. -/
lemma collar_eq (i) {Z : C} (H : Z ⟶ X.X (i + 1)) (j : Z ⟶ Y.X i) [Mono j]
    (hj : imageSubobject j = M i)
    (matchup : imageSubobject (H ≫ f.f (i + 1) - j ≫ Y.d i (i + 1)) ≤ M (i + 1)) :
    collar f M i = tilt (split f i) H j ((M (i + 1)).pull (f.f (i + 1))) := by
  let s := split f i
  let B := collar f M i
  let z := s.lift H j
  have hz : imageSubobject z ≤ B := by
    rw [show B = _ from rfl, image_collar, next_snd]
    simpa only [z, s, comp_sub, BinSum.lift_snd, BinSum.lift_snd_assoc, BinSum.lift_fst_assoc, hj, le_refl, true_and]
  rw [← pull_collar, tilt]
  refine le_antisymm ?_ (sup_le (push_le_iff_le_pull.mpr le_rfl) hz)
  have im : imageSubobject B.arrow = B := by rw [imageSubobject_mono, mk_arrow]
  have e : imageSubobject (B.arrow ≫ s.snd) ≤ imageSubobject j := by
    rw [hj]; exact ((image_collar ..).mp im.le).1
  rw [imageSubobject_mono j, image_le_iff, mk_factors_iff] at e
  obtain ⟨a, ha⟩ := e
  change (B : C) ⟶ Z at a
  change a ≫ j = _ at ha
  let w := B.arrow - a ≫ z
  have wz : w ≫ s.snd = 0 := by simp [w, z, ha]
  have wle : imageSubobject w ≤ imageSubobject s.inl ⊓ B := by
    refine le_inf ?_ ?_
    · have e : w = (w ≫ s.fst) ≫ s.inl := s.hom_ext (by simp) (by simp [wz])
      rw [e]; exact imageSubobject_comp_le ..
    · rw [im_le]
      simp only [w, sub_comp, im_le.mp im.le, assoc, im_le.mp hz, comp_zero, sub_self]
  rw [push_pull]
  refine im.ge.trans ?_
  rw [show B.arrow = w + a ≫ z from (sub_add_cancel ..).symm, ← push_top]
  refine (push_add_le ..).trans ?_
  rw [push_top, push_top]
  exact sup_le_sup wle (imageSubobject_comp_le ..)

end flask
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
