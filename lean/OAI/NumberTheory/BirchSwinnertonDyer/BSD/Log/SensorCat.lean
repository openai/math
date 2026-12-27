module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Sensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ErrorRate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Serre.Strict.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Pi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-!
# Sensor-family quotients

We send errors of small length to zero by passing to the Serre
quotient. For a rank measured by these sensors, this realizes the
near-rank category faithfully in an abelian category (see
`SensorNear`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat Serre
open scoped ENNReal

namespace BSD.Log

variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
    {I J K : Type}

namespace SensorPi

abbrev eval (i : I) (d : D) : SensorPi C I ⥤ C d :=
  Pi.eval (fun z => C z.2) (i,d)

/-- Reindex. -/
@[instance_reducible]
def pull (s : J → I) : SensorPi C I ⥤ SensorPi C J where
  obj X z := X (s z.1, z.2)
  map f z := f (s z.1, z.2)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (s : J → I) : (pull (C := C) s).Additive where
  map_add := rfl

instance (s : J → I) : PreservesFiniteLimits (pull (C := C) s) :=
  inferInstanceAs (PreservesFiniteLimits
    (Pi.comap (fun z => C z.2) (fun z : J × D => (s z.1, z.2))))
instance (s : J → I) : PreservesFiniteColimits (pull (C := C) s) :=
  inferInstanceAs (PreservesFiniteColimits
    (Pi.comap (fun z => C z.2) (fun z : J × D => (s z.1, z.2))))

end SensorPi

namespace SizeSystem

variable (E : SizeSystem C) (ρ : ErrorRate I) {X Y : SensorPi C I}

/-- Supremum of sensor lengths. -/
def mass (X : SensorPi C I) (i : I) : ℝ≥0∞ :=
  ⨆ d, E.len d (X (i,d))

lemma len_le (X : SensorPi C I) (i : I) (d : D) :
    E.len d (X (i,d)) ≤ E.mass X i :=
  le_iSup (fun d => E.len d (X (i,d))) d

/-- Supremum of sensor rank lengths. -/
def rankMass (f : X ⟶ Y) (i : I) : ℝ≥0∞ :=
  ⨆ d, (E.len d).rk (f (i,d))

def small : ObjectProperty (SensorPi C I) :=
  fun X => ρ.Small (E.mass X)

open scoped ZeroObject in
instance : (E.small ρ).IsSerreClass where
  exists_zero := by
    have hz := isZero_zero (SensorPi C I)
    refine ⟨_, hz, ρ.zero.of_le (fun i => iSup_le (fun d => ?_))⟩
    exact le_of_eq ((E.len d).len_of_isZero ((SensorPi.eval i d).map_isZero hz))
  prop_of_mono := by
    intro X Y f hf h
    refine ErrorRate.Small.of_le h (fun i => iSup_mono (fun d => ?_))
    have z := (E.len d).len_le_of_mono ((SensorPi.eval i d).map f)
    exact z
  prop_of_epi := by
    intro X Y f hf h
    refine ErrorRate.Small.of_le h (fun i => iSup_mono (fun d => ?_))
    have z := (E.len d).len_le_of_epi ((SensorPi.eval i d).map f)
    exact z
  prop_X₂_of_shortExact h h₁ h₃ :=
    (ErrorRate.Small.add h₁ h₃).of_le (fun i => iSup_le fun d =>
      le_trans ((E.len d).len_shortExact (h.map_of_exact (SensorPi.eval i d))).le
        (add_le_add (E.len_le ..) (E.len_le ..)))

lemma mass_image (f : X ⟶ Y) : E.mass (Abelian.image f) = E.rankMass f := by
  funext i
  unfold mass rankMass
  refine iSup_congr (fun d => ?_)
  rw [Len.rk_eq_len_image]
  exact (E.len d).len_iso (Abelian.PreservesImage.iso (SensorPi.eval i d) f ≪≫ Abelian.imageIsoImage _)

/-- Quotient category. -/
abbrev Cat := Strict.Cat (E.small ρ)

abbrev Q : SensorPi C I ⥤ E.Cat ρ := Strict.Q (E.small ρ)

lemma isZero_iff (X : SensorPi C I) :
    IsZero ((E.Q ρ).obj X) ↔ ρ.Small (E.mass X) :=
  Strict.isZero_iff _ _

lemma map_zero_iff (f : X ⟶ Y) :
    (E.Q ρ).map f = 0 ↔ ρ.Small (E.rankMass f) := by
  rw [← E.mass_image f]
  exact Strict.map_zero_iff (E.small ρ) _

section pull

variable {ρ} (s : J → I) {τ} (h : ρ.pull s ≤ τ)

include h

lemma small_pull (X : SensorPi C I) (hX : E.small ρ X) :
    E.small τ ((SensorPi.pull s).obj X) :=
  ErrorRate.Small.reindex hX s h

/-- Reindexing. -/
@[instance_reducible]
def pull : E.Cat ρ ⥤ E.Cat τ :=
  Strict.desc _ _ (SensorPi.pull s) (E.small_pull s h)

instance : PreservesFiniteLimits (E.pull s h) := by unfold pull; infer_instance
instance : PreservesFiniteColimits (E.pull s h) := by unfold pull; infer_instance
instance : (E.pull s h).Additive := by unfold pull; infer_instance

lemma pull_obj (X : SensorPi C I) :
    (E.pull s h).obj ((E.Q ρ).obj X) = (E.Q τ).obj ((SensorPi.pull s).obj X) := rfl

lemma pull_map (f : X ⟶ Y) :
    (E.pull s h).map ((E.Q ρ).map f) = (E.Q τ).map ((SensorPi.pull s).map f) :=
  Strict.desc_map _ _ _ (E.small_pull s h) f

lemma Q_pull : E.Q ρ ⋙ E.pull s h = SensorPi.pull s ⋙ E.Q τ :=
  Strict.fac _ _ _ (E.small_pull s h)

lemma pull_pull (t : K → J) {σ} (k : τ.pull t ≤ σ)
    (l : ρ.pull (fun i => s (t i)) ≤ σ) :
    E.pull s h ⋙ E.pull t k = E.pull (fun i => s (t i)) l := by
  apply Strict.ext
  change E.Q ρ ⋙ _ = E.Q ρ ⋙ _
  rw [← Functor.assoc, E.Q_pull s h, Functor.assoc, E.Q_pull t k, E.Q_pull _ l]
  rfl

lemma pull_pull_map (t : K → J) {σ} (k : τ.pull t ≤ σ)
    (l : ρ.pull (fun i => s (t i)) ≤ σ)
    {A B : E.Cat ρ} (f : A ⟶ B) :
    (E.pull t k).map ((E.pull s h).map f) =
      (E.pull (fun i => s (t i)) l).map f := by
  have e := Functor.congr_hom (E.pull_pull s h t k l) f
  change (E.pull t k).map ((E.pull s h).map f) =
    𝟙 _ ≫ (E.pull (fun i => s (t i)) l).map f ≫ 𝟙 _ at e
  rw [Category.comp_id, Category.id_comp] at e
  exact e

end pull

lemma pull_id :
    E.pull (fun i => i) (ErrorRate.pull_id (ρ := ρ)).le = 𝟭 _ := by
  apply Strict.ext
  change E.Q ρ ⋙ _ = E.Q ρ ⋙ _
  rw [E.Q_pull _ ErrorRate.pull_id.le]
  rfl

lemma pull_id_map {A B : E.Cat ρ} (f : A ⟶ B) :
    (E.pull (fun i => i) ErrorRate.pull_id.le).map f = f := by
  have e := Functor.congr_hom (E.pull_id ρ) f
  change _ = 𝟙 _ ≫ f ≫ 𝟙 _ at e
  rw [Category.comp_id, Category.id_comp] at e
  exact e

end SizeSystem

namespace SensorSystem

variable {R : Type*} [Ring R] (F : SensorSystem R C)
    {L : Plot R} {b : Budget I} {S : I → Subring R}

/-- Evaluate jointly. -/
@[instance_reducible]
def sense : VP L b S ⥤ SensorPi C I where
  obj X z := (F.eval z.2).obj (X.raw z.1)
  map f z := (F.eval z.2).map (f.raw z.1)
  map_id _ := funext (fun z => (F.eval z.2).map_id _)
  map_comp _ _ := funext (fun z => (F.eval z.2).map_comp _ _)

instance : (F.sense (L := L) (b := b) (S := S)).Additive where
  map_add := funext (fun z => (F.eval z.2).map_add)

@[simp] lemma sense_obj (X : VP L b S) (z : I × D) :
    F.sense.obj X z = (F.eval z.2).obj (X.raw z.1) := rfl

@[simp] lemma sense_map {X Y : VP L b S} (f : X ⟶ Y) (z : I × D) :
    F.sense.map f z = (F.eval z.2).map (f.raw z.1) := rfl

lemma sense_pull (s : J → I) {c} (le : (b.comp s).Le c)
    {T : J → Subring R} (h : ∀ j, S (s j) ≤ T j) :
    VP.pull (L := L) s le h ⋙ F.sense = F.sense ⋙ SensorPi.pull s := rfl

variable (ρ : ErrorRate I)

/-- Evaluate jointly modulo small errors. -/
@[instance_reducible]
def QSense : VP L b S ⥤ F.Cat ρ :=
  { F.sense (L := L) (b := b) (S := S) ⋙ F.Q ρ with
    obj := fun X => (F.Q ρ).obj (F.sense.obj X) }

instance : (F.QSense (L := L) (b := b) (S := S) ρ).Additive :=
  inferInstanceAs (F.sense ⋙ F.Q ρ).Additive

lemma QSense_obj (X : VP L b S) :
    (F.QSense ρ).obj X = (F.Q ρ).obj (F.sense.obj X) := rfl

lemma QSense_map {X Y : VP L b S} (f : X ⟶ Y) :
    (F.QSense ρ).map f = (F.Q ρ).map (F.sense.map f) := rfl

end SensorSystem

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
