module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Retinue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Flare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Beacon

/-!
# Rolling on coasts, harbors and hubs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits Category
open P2 Shore Rope Splice

namespace Calm
variable {R : Realization} {p : Nat.Primes}

abbrev spinning (R : Realization) (p : Nat.Primes) :=
  carry R ⋙ waves R p (.finite p)
abbrev swollen (R : Realization) (p : Nat.Primes) :=
  carry R ⋙ reefswell R p p

lemma Fits.grit {X Y : Calm R} {f : X ⟶ Y} {a : Caps} (h : Fits f a)
    (ha : a (.finite p) = 0) (r d : ℝ) (m : ℕᵒᵖ) :
    Subobject.MapsTo (((spinning R p).map f).app m)
      (X.shingle p (.finite p) r d m) (Y.shingle p (.finite p) r d m) :=
  (f.reaches r).shingle p (h.carry_allows (by rw [ha, sub_zero])) m

variable {I : Type} [Fintype I] (X : I → Calm R)

abbrev squad : Retinue X (fleet X) :=
  ⟨ι X, π X, total X⟩

private lemma squad_desc {D : Type*} [Category* D] [Preadditive D]
    (F : Calm R ⥤ D) [F.Additive] (y : ∀ i, F.obj (X i) ⟶ F.obj (X i)) :
    ((squad X).image F).Desc y := by
  apply Retinue.desc_diagonal
  · intro i j ne
    change F.map (ι X i) ≫ F.map (π X j) = _
    rw [← F.map_comp, ι_π_ne X ne, F.map_zero]
  · intro i
    change (F.map (ι X i) ≫ F.map (π X i)) ≫ _ = _
    rw [← F.map_comp, ι_π_self, F.map_id, id_comp]

variable (m : ∀ i, (X i).Mobile p)

lemma fleet_tumbles {z : ℕ} (t : ∀ i, (m i).roll.height = z) :
    ((squad X).image (spinning R p)).Tumbles (fun i => (m i).roll)
      ((fleet X).shingle p (.finite p)) z where
  tall := t
  desc _ := squad_desc _ _ _
  back _ := squad_desc _ _ _
  fits _ _ _ := ⟨fun i => (fits_ι X i).grit rfl .., fun i => (fits_π X i).grit rfl ..⟩

def procession (m : ∀ i, (X i).Mobile p) {z : ℕ} (t : ∀ i, (m i).roll.height = z) : (fleet X).Mobile p where
  buoyant := buoyant_fleet p (fun i => (m i).buoyant)
  roll := (fleet_tumbles X m t).carried

lemma fleet_plays {z : ℕ} (t : ∀ i, (m i).roll.height = z) (β : ℝ) :
    ((squad X).image (swollen R p)).Plays (fun i => (m i).slot β)
      ((procession X m t).slot β) :=
  (fleet_tumbles X m t).plays (fun i => (m i).buoyant.beach_shoal p)
    ((procession X m t).buoyant.beach_shoal p) _

end Calm

namespace Basin

variable (B : Basin) (D : Design) (Y : Primary) (n : ℤ)

abbrev squad : Retinue (fun i : Center n => B.spur D Y 0 i) (B.hub D Y n) :=
  ⟨_, _, B.take_total D Y n⟩

section
variable {C : Type*} [Category* C] [Preadditive C]
    (F : Calm B.R ⥤ C) [F.Additive]

/-- The source of a leaf insertion also rolls, and the insertion
intertwines the given turn with an automorphism there. -/
def Brought (y : ∀ i : Center n,
    F.obj (B.spur D Y 0 i) ⟶ F.obj (B.spur D Y 0 i)) : Prop :=
  ∀ (i : Center n) (a : Petal) (j : ℕ) (h : a.Add (.cell n i) j),
    ∃ z : F.obj (B.skiff D Y a) ⟶ F.obj (B.skiff D Y a), IsIso z ∧
      z ≫ F.map (B.insertLeaf D Y h) = F.map (B.insertLeaf D Y h) ≫ y i

namespace Brought
variable {B D Y n F}
    {y : ∀ i : Center n, F.obj (B.spur D Y 0 i) ⟶ F.obj (B.spur D Y 0 i)}
    (hy : B.Brought D Y n F y)
include hy

omit [Preadditive C] [F.Additive] in
lemma back (iso : ∀ i, IsIso (y i)) :
    B.Brought D Y n F (fun i => inv (y i)) := by
  intro i a j h
  obtain ⟨z,hz,e⟩ := hy i a j h
  refine ⟨inv z, inferInstance, ?_⟩
  rw [← cancel_epi z, IsIso.hom_inv_id_assoc, ← assoc, e, assoc, IsIso.hom_inv_id, comp_id]

lemma desc : ((B.squad D Y n).image F).Desc y := by
  apply Retinue.desc_diagonal
  · intro i j ne
    change F.map (B.give D Y i) ≫ F.map (B.take D Y j) = _
    rw [← F.map_comp, B.give_take_ne D Y ne, F.map_zero]
  · intro i
    change (F.map (B.give D Y i) ≫ F.map (B.take D Y i)) ≫ y i ≫ F.map (B.give D Y i) = _
    rw [← F.map_comp, give_take, weight, Wheel.map_weight]
    refine ((B.wheel D Y (.infinite ())).map F).weight_post _ (fun j hj => ?_)
    change F.map (B.insertLeaf D Y (Petal.add hj)) ≫ y i ≫ F.map (B.give D Y i) = _
    obtain ⟨z,_,e⟩ := hy i _ _ (Petal.add hj)
    erw [← assoc, ← e, assoc, ← F.map_comp, B.insert_give, F.map_zero, comp_zero]

end Brought
end

variable {p : Nat.Primes}

/-- Insertion-compatibility on the precursors. -/
structure Wake (m : ∀ i : Center n, (B.spur D Y 0 i).Mobile p) : Prop where
  tall (i) : (m i).roll.height = Y.height
  brings (k) : B.Brought D Y n (Calm.spinning _ p) (fun i => (m i).roll.x k)

namespace Wake
variable {B D Y n} {m : ∀ i : Center n, (B.spur D Y 0 i).Mobile p} (h : B.Wake D Y n m)
include h

lemma tumbles :
    ((B.squad D Y n).image (Calm.spinning _ p)).Tumbles (fun i => (m i).roll)
      ((B.hub D Y n).shingle p (.finite p)) Y.height where
  tall := h.tall
  desc k := (h.brings k).desc
  back k := ((h.brings k).back (fun i => inferInstanceAs (IsIso ((m i).roll.x k)))).desc
  fits _ _ _ := ⟨fun i => (B.fits_give D Y i).grit rfl ..,
    fun i => (B.fits_take D Y i).grit (by simp [Design.bill]) ..⟩

def spiral (h : B.Wake D Y n m) (b : B.Lights Y p) :
    (B.hub D Y n).Mobile p where
  buoyant := b.hub D n
  roll := h.tumbles.carried

lemma roll_give (b : B.Lights Y p) (i : Center n) (k : ℕ) :
    (m i).roll.x k ≫ (Calm.spinning _ p).map (B.give D Y i) =
      (Calm.spinning _ p).map (B.give D Y i) ≫ (h.spiral b).roll.x k :=
  h.tumbles.desc k i

lemma plays (b : B.Lights Y p) (β : ℝ) :
    ((B.squad D Y n).image (Calm.swollen _ p)).Plays (fun i => (m i).slot β)
      ((h.spiral b).slot β) :=
  h.tumbles.plays (fun i => (m i).buoyant.beach_shoal p)
    ((b.hub D n).beach_shoal p) _

end Wake

/-! ## Detecting depth on the first diagonal -/

open Subobject
variable (p) (i : Center 1)

private lemma passes {C : Type*} [Category* C] [Abelian C]
    {X Y A : C} {S : Subobject X} {T : Subobject Y} (w : A ⟶ X)
    (f : X ⟶ Y) (g : Y ⟶ X) (e : f ≫ g = 𝟙 _) (h : MapsTo f S T) (k : MapsTo g T S) :
    T.Factors (w ≫ f) ↔ S.Factors w := by
  rw [← image_le_iff, ← image_le_iff]
  constructor
  · intro he
    rw [← comp_id w, ← e, ← assoc, image_comp]
    exact (push_mono g he).trans k
  · intro he
    rw [image_comp]
    exact (push_mono f he).trans h

lemma give_factors {A : B.R.sat.RAb}
    (w : A ⟶ (B.spur D Y 0 i).spraybank p p) (r d : ℝ) :
    ((B.hub D Y 1).beach p p r d).Factors
        (w ≫ (Calm.swollen _ p).map (B.give D Y i)) ↔
      ((B.spur D Y 0 i).beach p p r d).Factors w := by
  refine passes _ _ ((Calm.swollen _ p).map (B.take D Y i)) ?_ ?_ ?_
  · erw [← Functor.map_comp, take, give_haul_one]
    exact (Calm.swollen _ p).map_id _
  · exact ((B.give D Y i).reaches r).beach p p ((B.fits_give D Y i).carry_allows (by simp))
  · exact ((B.take D Y i).reaches r).beach p p ((B.take_free D Y i).carry_allows (by simp))

end Basin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
