module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.UpPre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Preadditive

/-!
# Sheafified ultraproduct
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped ENNReal NNReal

namespace BSD.Probe.RAb

open Up

universe u
variable {P : Probe.{u}} {F : Ultrafilter ℕ} {w : ℕ → ℝ≥0}
  {U V : (P.upScale F w).C}

/-- Literal ultraproduct, before sheafification. -/
abbrev ultra (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0) (X : ℕ → P.RAb) :
    (P.upScale F w).PreAb :=
  PreAb.ultra F w (fun n => (X n).toPreAb)

theorem ultra_reduced (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0) (X : ℕ → P.RAb) :
    (ultra F w X).Reduced :=
  PreAb.ultra_reduced (Eventually.of_forall fun n => (X n).reduced)

def star (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0) (X : ℕ → P.RAb) :
    (P.upScale F w).RAb :=
  (ultra F w X).assoc (ultra_reduced F w X)

def starUnit (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0) (X : ℕ → P.RAb) :
    PreAb.Hom (ultra F w X) (star F w X).toPreAb :=
  (ultra F w X).assocUnit _

theorem locIso_starUnit (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0) (X : ℕ → P.RAb) :
    PreAb.LocIso (starUnit F w X) :=
  PreAb.locIso_assocUnit _ _


/-- A sequence gives a section of the sheafified ultraproduct. -/
def pack (X : ℕ → P.RAb) (U : (P.upScale F w).C) (x : ∀ n, X n (U n)) :
    star F w X U :=
  starUnit F w X (PreAb.pack _ U x)

variable {X Y Z : ℕ → P.RAb}

@[simp] theorem starUnit_pack (x : ∀ n, X n (U n)) :
    starUnit F w X (PreAb.pack _ U x) = pack X U x := rfl

theorem pack_congr {x y : ∀ n, X n (U n)} (h : ∀ᶠ n in F, x n = y n) :
    pack X U x = pack X U y :=
  congrArg ((starUnit F w X).app (U := U)) (PreAb.pack_eq.mpr h)

theorem res_pack (X : ℕ → P.RAb) (f : V ⟶ U) (x : ∀ n, X n (U n)) :
    (star F w X).res f (pack X U x) = pack X V (fun n => (X n).res (run f n) (x n)) := by
  unfold pack
  rw [PreAb.Hom.natural,PreAb.res_pack]

@[simp] theorem res_pack_arrow (X : ℕ → P.RAb) (f : ∀ n, V n ⟶ U n) (x : ∀ n, X n (U n)) :
    (star F w X).res (arrow f) (pack X U x) = pack X V (fun n => (X n).res (f n) (x n)) := by
  unfold pack
  rw [PreAb.Hom.natural,PreAb.res_pack_arrow]

def packAdd (X : ℕ → P.RAb) (U : (P.upScale F w).C) :
    (∀ n, X n (U n)) →+ star F w X U :=
  ((starUnit F w X).appAdd U).comp (PreAb.packAdd _ _)

@[simp] theorem packAdd_apply (x : ∀ n, X n (U n)) : packAdd X U x = pack X U x := rfl

@[simp] theorem pack_zero : pack X U (fun _ => 0) = 0 := map_zero (packAdd X U)

@[simp] theorem pack_add (X : ℕ → P.RAb) (U : (P.upScale F w).C) (x y : ∀ n, X n (U n)) :
    pack X U (fun n => x n + y n) = pack X U x + pack X U y :=
  map_add (packAdd X U) x y

@[simp] theorem pack_neg (X : ℕ → P.RAb) (U : (P.upScale F w).C) (x : ∀ n, X n (U n)) :
    pack X U (fun n => -x n) = -pack X U x :=
  map_neg (packAdd X U) x

@[simp] theorem pack_sub (X : ℕ → P.RAb) (U : (P.upScale F w).C) (x y : ∀ n, X n (U n)) :
    pack X U (fun n => x n - y n) = pack X U x - pack X U y :=
  map_sub (packAdd X U) x y



theorem loc_pack (x : star F w X U) :
    Loc (fun {V} f => ∃ y, pack X V y = (star F w X).res f x) := by
  apply ((locIso_starUnit F w X).surj x).mono
  rintro V f ⟨z,hz⟩
  obtain ⟨y,rfl⟩ := PreAb.pack_surj z
  exact ⟨y,hz⟩

theorem pack_eq {x y : ∀ n, X n (U n)} :
    pack X U x = pack X U y ↔
      Loc (fun f => ∀ᶠ n in F, (X n).res (run f n) (x n) = (X n).res (run f n) (y n)) := by
  constructor
  · intro e
    unfold pack at e
    simpa [PreAb.res_pack] using (locIso_starUnit F w X).inj e
  · exact fun h => (star F w X).sheaf.sep (h.mono fun _ e => by
      rw [res_pack,res_pack]; exact pack_congr e)

theorem pack_eq_zero {x : ∀ n, X n (U n)} :
    pack X U x = 0 ↔
      Loc (fun f => ∀ᶠ n in F, (X n).res (run f n) (x n) = 0) := by
  simpa using (pack_eq (x := x) (y := fun _ => 0))

section

variable {T : (P.upScale F w).RAb}

theorem star_ext {f g : star F w X ⟶ T}
    (h : ∀ U x, f (pack X U x) = g (pack X U x)) : f = g := by
  apply (locIso_starUnit F w X).surj.ext T.sheaf
  intro U z
  obtain ⟨x,rfl⟩ := PreAb.pack_surj z
  exact h U x

def starDesc (f : PreAb.Hom (ultra F w X) T.toPreAb) :
    star F w X ⟶ T :=
  (locIso_starUnit F w X).desc T.sheaf f

@[simp] theorem starDesc_starUnit (f : PreAb.Hom (ultra F w X) T.toPreAb) (x : ultra F w X U) :
    starDesc f (starUnit F w X x) = f x :=
  PreAb.LocIso.desc_apply ..

theorem starDesc_pack (f : PreAb.Hom (ultra F w X) T.toPreAb) (x : ∀ n, X n (U n)) :
    starDesc f (pack X U x) = f (PreAb.pack _ U x) :=
  starDesc_starUnit ..


/-- Give a morphism by a rule on represented sections. -/
def packLift
    (φ : ∀ U, (∀ n, X n (U n)) → T U)
    (congr : ∀ U x y, (∀ᶠ n in F, x n = y n) → φ U x = φ U y)
    (res : ∀ {U V : (P.upScale F w).C} (f : ∀ n, V n ⟶ U n) x,
      T.res (arrow f) (φ U x) = φ V (fun n => (X n).res (f n) (x n)))
    (add : ∀ U x y, φ U (fun n => x n + y n) = φ U x + φ U y) :
    star F w X ⟶ T :=
  starDesc (PreAb.packLift φ congr res add)

@[simp] theorem packLift_pack
    (φ : ∀ U, (∀ n, X n (U n)) → T U) (c) (r) (a) (x : ∀ n, X n (U n)) :
    packLift φ c r a (pack X U x) = φ U x := by
  simp [packLift,starDesc_pack]

end

def starMap (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0) (f : ∀ n, X n ⟶ Y n) :
    star F w X ⟶ star F w Y :=
  starDesc ((starUnit F w Y).comp (PreAb.ultraMap F w f))

@[simp] theorem starMap_unit (f : ∀ n, X n ⟶ Y n) (x : ultra F w X U) :
    starMap F w f (starUnit F w X x) = starUnit F w Y (PreAb.ultraMap F w f x) :=
  starDesc_starUnit ..

@[simp] theorem starMap_pack (f : ∀ n, X n ⟶ Y n) (x : ∀ n, X n (U n)) :
    starMap F w f (pack X U x) = pack Y U (fun n => f n (x n)) := by
  simp [starMap,starDesc_pack]

variable (F w)

theorem starMap_congr {f g : ∀ n, X n ⟶ Y n}
    (e : ∀ᶠ n in F, f n = g n) : starMap F w f = starMap F w g := by
  apply star_ext
  intro U x
  rw [starMap_pack,starMap_pack]
  apply pack_congr
  filter_upwards [e] with n h
  rw [h]

@[simp] theorem starMap_id (X : ℕ → P.RAb) :
    starMap F w (fun n => 𝟙 (X n)) = 𝟙 _ := by
  apply star_ext; simp

theorem starMap_comp (f : ∀ n, X n ⟶ Y n) (g : ∀ n, Y n ⟶ Z n) :
    starMap F w (fun n => f n ≫ g n) = starMap F w f ≫ starMap F w g := by
  apply star_ext; simp

@[simp] theorem starMap_zero :
    starMap F w (fun n => (0 : X n ⟶ Y n)) = 0 := by
  apply star_ext; simp

@[simp] theorem starMap_add (f g : ∀ n, X n ⟶ Y n) :
    starMap F w (fun n => f n + g n) = starMap F w f + starMap F w g := by
  apply star_ext; simp

@[simp] theorem starMap_neg (f : ∀ n, X n ⟶ Y n) :
    starMap F w (fun n => -f n) = -starMap F w f := by
  apply star_ext; simp

@[simp] theorem starMap_sub (f g : ∀ n, X n ⟶ Y n) :
    starMap F w (fun n => f n - g n) = starMap F w f - starMap F w g := by
  apply star_ext; simp

end BSD.Probe.RAb

end OAI.NumberTheory.BirchSwinnertonDyer
