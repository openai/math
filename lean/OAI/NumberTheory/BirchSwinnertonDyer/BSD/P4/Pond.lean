module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cut

/-! # Arithmetic star pond -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



open P3.Stars Wide Shore

namespace Context

variable (C : Context)
variable {a b : C.Coast} {s : Set (ℝ → ℝ)}

lemma rock_via (h : a ≤ b) : (C.rock a).Via (C.rock b) :=
  ⟨C.rock_star h,C.rock_base⟩

lemma rock_shrink (h : a.Shrink b) : (C.rock a).Shrink (C.rock b) :=
  ⟨h.face,h.center,rfl,rfl,rfl,fun _ hi _ => h.wind ((C.rock a).mem_leaves.mp hi)⟩

lemma rock_clip (h : a.Clip b s) : (C.rock a).Clip (C.rock b) s :=
  ⟨C.rock_shrink h.toShrink,h.sector,
   fun t ht i hi _ => h.plateau t ht.2 i ((C.rock a).mem_leaves.mp hi)⟩


lemma rock_times (a : C.Coast) : (C.rock a).times = a.times := by
  ext t
  exact ⟨fun h i hi => (h i hi).choose_spec,fun h i hi => ⟨1,h i hi⟩⟩

/-- Pond labels. -/
abbrev oars : Paddle C.R.b → Window := Paddle.w

/-- Meromorphic star system with branch removals. -/
@[instance_reducible]
def pond (Y : Primary) : Pond C.stars.Valid C.oars (Shore C.R) where
  obj a := (C.buoy Y a).toShore
  arr {a b} h := (C.rock_valid a).ferry (C.rock_valid b) (C.rock_via h) Y
  cut a := (C.rock_valid a).cut Y
  inv {a b} _ h := (C.rock_valid a).unclipShip (C.rock_valid b) Y (C.rock_clip h)
  remove m _ _ _ _ h := (C.cRemove Y m h).carry

variable (Y : Primary)

/-- At fixed center use the Calm transition. -/
lemma pond_arr_fixed (h : a ≤ b) (e : a.center = b.center) :
    (C.pond Y).arr h = (C.cArr Y h e).carry :=
  (C.rock_valid a).ferry_steer (C.rock_valid b) (C.rock_steer h e) Y

lemma pond_remove (m : Paddle C.R.b) {j r} (h : a.Cover b j r m.w) :
    (C.pond Y).remove m h = (C.cRemove Y m h).carry := rfl

lemma pond_crest (h : a.Shrink b) :
    ((C.pond Y).arr h.le).Crest :=
  (C.rock_shrink h).crest _ _ Y


lemma pond_laws : (C.pond Y).Laws where
  arr_refl a := (C.rock_valid a).ferry_refl Y
  arr_trans h k := ((C.rock_valid _).ferry_ferry _ _ (C.rock_via h) (C.rock_via k) Y).symm
  cut_empty a := ((C.rock_valid a).rays Y).empty
  cut_univ a := ((C.rock_valid a).rays Y).univ
  cut_inter {a} _ _ := ((C.rock_valid a).rays Y).inter
  cut_compl {a} _ hs := by
    have e := ((C.rock_valid a).rays Y).compl hs
    rw [((C.rock_valid a).rays Y).univ] at e
    exact e
  support {a} _ hs d := (C.rock_valid a).rays_support Y hs ((C.rock_times a).symm ▸ d)
  arr_cut h _ hs := (C.rock_valid _).ferry_cut _ Y (C.rock_via h) hs
  arr_inv h := (C.rock_valid _).ferry_unclip _ Y (C.rock_clip h)
  inv_arr h := (C.rock_valid _).unclip_ferry _ Y (C.rock_clip h)
  section_remove m _ _ _ _ h := by
    rw [C.pond_arr_fixed Y _ h.center.symm,C.pond_remove,
      ← Calm.comp_carry,C.section_cRemove,Calm.id_carry]
    rfl
  remove_arr m _ _ _ _ _ _ h k f g :=
    (C.rock_ride m h k).prune_ferry (C.rock_via g) (C.rock_via f) Y
  remove_cut m _ _ _ _ h _ hs :=
    (C.rock_run m h).prune_cut Y hs
  remove_comm m n _ _ _ _ _ _ _ _ h h' f f' := by
    simp only [pond_remove,← Calm.comp_carry]
    rw [C.cRemove_comm _ Y _ f h' h f' rfl rfl]

lemma pond_epic : (C.pond Y).Epic :=
  fun _ _ h => (C.pond_crest Y h).epi

lemma pond_cut_junk (h : ¬ IsSector a.face s) : (C.pond Y).cut a s = 0 :=
  (C.rock_valid a).cut_junk Y h

lemma pond_arr_reaches (h : a ≤ b) {q r}
    (k : a.val.CanSwitch b.val q r ∨ Y.obj.KTrivial) :
    ((C.pond Y).arr h).Reaches q r :=
  (C.rock_valid a).reaches_ferry _ _ (k.imp (Aster.canSwitch_uniform _ _).mpr id)

lemma pond_cut_reaches (a : C.Coast) (s q) :
    ((C.pond Y).cut a s).Reaches q q :=
  (C.rock_valid a).reaches_cut Y s q

lemma pond_inv_reaches (h : a.Clip b s) (q) :
    ((C.pond Y).inv h).Reaches q q :=
  (C.rock_valid a).reaches_unclip _ Y (C.rock_clip h) q

variable {Y} {Z : Primary}

@[instance_reducible]
def pondCoeff (f : Y ⟶ Z) : C.pond Y ⟶ C.pond Z where
  app a := (C.cCoeff f a).carry
  naturality {a b} e := by
    cases e with
    | arr h =>
        exact (C.rock_valid a).ferry_coeff _ (C.rock_via h) f
    | cut s hs => exact ((C.rock_valid _).coeff_cut f hs).symm
    | inv s h => exact ((C.rock_valid _).coeff_unclip _ f (C.rock_clip h)).symm
    | remove m j r h =>
        rw [Pond.step,Pond.step,C.pond_remove,C.pond_remove,
          ← Calm.comp_carry, ← Calm.comp_carry,C.cRemove_coeff]

lemma pondCoeff_app (f : Y ⟶ Z) (a) :
    (C.pondCoeff f).app a = (C.cCoeff f a).carry := rfl

@[instance_reducible]
def ponds : Primary ⥤ Pond C.stars.Valid C.oars (Shore C.R) where
  obj := C.pond
  map := C.pondCoeff
  map_id Y := Pond.hom_ext fun a =>
    ((C.rock_valid a).anchorage ⋙ Calm.carry C.R).map_id Y
  map_comp f g := Pond.hom_ext fun a =>
    ((C.rock_valid a).anchorage ⋙ Calm.carry C.R).map_comp f g

lemma pondCoeff_add (f g : Y ⟶ Z) (a) :
    (C.pondCoeff (f+g)).app a =
      (C.pondCoeff f).app a + (C.pondCoeff g).app a :=
  ((C.rock_valid a).anchorage ⋙ Calm.carry C.R).map_add ..

end Context


/-! ### Idempotence on the Betti template -/

/-- Return to associated template. -/
abbrev Primary.shadow (Y : Primary) : Primary := .template Y.obj

lemma Primary.shadow_shadow (Y : Primary) : Y.shadow.shadow = Y.shadow := rfl

namespace Ribbon.Valid

open Depth

variable {C : Context} {X Y : Ribbon} {A B : Primary}
variable (hx : X.Valid C) (hy : Y.Valid C)

lemma shadow_B (A : Primary) : (hx.shore A.shadow).B = (hx.shore A).B := rfl

lemma shadow_beta_zero (A : Primary) : (hx.shore A.shadow).beta 0 = 𝟙 (hx.shore A).B :=
  byLiteral (show (hx.shore A.shadow).betaLA 0 = 𝟙 (hx.shore A).port.B.LA from by
    change Band.Hom.laurent (bres C (X.betti A.obj) (X.betti A.obj))
      (hx.shore A).basis.coords (hx.shore A).basis.coords = _
    rw [bres_self (hx.tag _), Band.Hom.laurent_id]
    rfl)

lemma shadow_ferry (h : X.Via Y) (A : Primary) :
    (hx.ferry hy h A.shadow).betti = (hx.ferry hy h A).betti := rfl

lemma shadow_coeff (f : A ⟶ B) :
    (hx.coeff (glassCoeff f)).carry.betti = (hx.coeff f).carry.betti := by
  rw [carry_coeff_betti,carry_coeff_betti]; rfl

lemma shadow_cut (A : Primary) (s) :
    (hx.cut A.shadow s).betti = (hx.cut A s).betti := rfl

lemma shadow_unclip (A : Primary) {s} (h : X.Clip Y s) :
    (hx.unclipShip hy A.shadow h).betti = (hx.unclipShip hy A h).betti := rfl

end Ribbon.Valid

lemma Branch.Run.shadow_prune {C : Context} {X Y : Ribbon} {b : Branch}
    (h : b.Run C X Y) (A : Primary) :
    (h.prune A.shadow).carry.betti = (h.prune A).carry.betti := by
  rw [h.carry_prune_betti,h.carry_prune_betti]; rfl

namespace Context

variable (C : Context) (Y : Primary)
variable {a b : C.Coast}

/-- Shadow template: same Betti operations. -/
lemma shadow_step (e : Pond.Step C.stars.Valid C.oars a b) :
    ((C.pond Y.shadow).step e).betti = ((C.pond Y).step e).betti := by
  cases e with
  | arr h => exact (C.rock_valid a).shadow_ferry _ (C.rock_via h) Y
  | cut s _ => exact (C.rock_valid _).shadow_cut ..
  | inv s h => exact (C.rock_valid _).shadow_unclip _ Y (C.rock_clip h)
  | remove m _ _ h => exact (C.rock_run m h).shadow_prune Y

lemma shadow_reaches (e : Pond.Step C.stars.Valid C.oars a b) (q) :
    ((C.pond Y.shadow).step e).Reaches q q := by
  cases e with
  | arr h => exact C.pond_arr_reaches _ h (.inr Y.obj.kTrivial_template)
  | cut s _ => exact C.pond_cut_reaches ..
  | inv s h => exact C.pond_inv_reaches ..
  | remove m _ _ h => exact (C.cRemove _ m h).reaches q


lemma shadow_beta_zero (a : C.Coast) :
    ((C.pond Y.shadow).obj a).beta 0 = 𝟙 ((C.pond Y).obj a).B :=
  (C.rock_valid a).shadow_beta_zero Y

lemma betti_step (e : Pond.Step C.stars.Valid C.oars a b) :
    ((C.pond Y).step e).betti =
      (C.shadow_reaches Y e 0).rep.localMap Shore.arch := by
  have h := (C.shadow_reaches Y e 0).beta
  rw [shadow_beta_zero, shadow_beta_zero] at h
  -- Explicit trans to avoid dependent rewrite
  rw [← C.shadow_step]
  exact (Category.id_comp _).symm.trans (h.trans (Category.comp_id _))

end Context
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
