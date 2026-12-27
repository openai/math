module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinCanvas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pier

/-! # Endpoint lanes + spotlight objects -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


open Rope Wide

namespace Design

/-- Paying at infinity; for taking quotients we also use place 2. -/
abbrev pay := Calm.near (⟨2,Nat.prime_two⟩ : Nat.Primes)

@[simp] lemma pay_false : pay false = .infinite () := rfl
@[simp] lemma pay_true : pay true = .finite (⟨2,Nat.prime_two⟩ : Nat.Primes) := rfl

end Design

namespace Basin
open Design (pay)
variable (B : Basin) (D : Design) (Y : Primary)

/-- Individual endpoint cell, arbitrary tier. -/
abbrev spur (k : ℕ) {n : ℤ} (i : Center n) : Calm B.R :=
  B.buoy Y (B.land (D.P.cell k n i))

/-- Sum of all centers, arbitrary tier. -/
abbrev harbor (k : ℕ) (n : ℤ) : Calm B.R :=
  Calm.fleet (B.spur D Y k (n := n))

/-- Endpoint quotient recipe, tier zero center i. -/
@[instance_reducible]
def reef {n} (i : Center n) : Calm.Reef (B.spur D Y 0 i) where
  p := ⟨2,Nat.prime_two⟩
  s e := D.rate (pay e) n
  nonneg _ := D.rate_nonneg _ _
  J e := B.weight D Y (pay e) (.cell n i)
  fits _ := B.fits_weight D Y _ n i
  comp _ _ := B.weight_weight D Y _ _ _
  complex := B.luff D Y (.cell n i)
  low := B.luff_low D Y _
  roll := {
    x := Calm.ι (B.wool D Y (.cell n i)) (Petal.cell n i).crown
    y := Calm.π (B.wool D Y (.cell n i)) (Petal.cell n i).crown
    d := B.wind D Y (.cell n i)
    xy := Calm.ι_π_self _ _
    xd := B.wind_crown D Y _
    dd := B.wind_sq D Y _ }
  fits_x := Calm.fits_ι _ _
  fits_y := Calm.fits_π _ _
  fits_d := B.wind_fits D Y _
  lift e := B.sailback D Y (.cell n i) (pay e)
  fits_lift e := B.sailback_fits D Y (pay e) i
  tail _ := B.wind_tail D Y _ _
  resolve _ := B.wind_resolve D Y _ _

/-- Lane summand. -/
abbrev quay {n} (i : Center n) : Calm B.R :=
  (B.reef D Y i).quay

/-- Lane: sum over all centers of whole smooth residuals. -/
abbrev hub (n : ℤ) : Calm B.R :=
  Calm.fleet (B.quay D Y (n := n))

variable {n : ℤ}

/-- Untaxed arrow into a lane. -/
def give (i : Center n) : B.spur D Y 0 i ⟶ B.hub D Y n :=
  (B.reef D Y i).give ≫ Calm.ι (B.quay D Y) i

/-- Return arrow taxed at designated place. -/
def haul (i : Center n) (e : Bool) : B.hub D Y n ⟶ B.spur D Y 0 i :=
  Calm.π (B.quay D Y) i ≫ (B.reef D Y i).take e

/-- Return arrow taxed only at infinity. -/
abbrev take (i : Center n) := B.haul D Y i false

lemma fits_give (i : Center n) : Calm.Fits (B.give D Y i) 0 := by
  have h := (B.reef D Y i).fits_give.comp (Calm.fits_ι (B.quay D Y) i)
  rwa [zero_add] at h

lemma fits_haul (i : Center n) (e : Bool) :
    Calm.Fits (B.haul D Y i e) (D.bill (pay e) n) := by
  have h := (Calm.fits_π (B.quay D Y) i).comp ((B.reef D Y i).fits_take e)
  rw [zero_add] at h
  exact h

lemma fits_take (i : Center n) : Calm.Fits (B.take D Y i) (D.bill (.infinite ()) n) :=
  B.fits_haul D Y i false


@[reassoc] theorem give_haul (i : Center n) (e : Bool) :
    B.give D Y i ≫ B.haul D Y i e =
      B.weight D Y (pay e) (.cell n i) := by
  rw [give,haul,Category.assoc,Calm.ι_π_self_assoc,Calm.Reef.give_take]; rfl

@[reassoc] theorem give_take (i : Center n) :
    B.give D Y i ≫ B.take D Y i =
      B.weight D Y (.infinite ()) (.cell n i) :=
  B.give_haul D Y i false

@[reassoc] theorem give_haul_ne {i j : Center n} (e : Bool) (h : i ≠ j) :
    B.give D Y i ≫ B.haul D Y j e = 0 := by
  rw [give,haul,Category.assoc,Calm.ι_π_ne_assoc _ h]
  simp

@[reassoc] theorem give_take_ne {i j : Center n} (h : i ≠ j) :
    B.give D Y i ≫ B.take D Y j = 0 :=
  B.give_haul_ne D Y false h

theorem haul_total (n) (e : Bool) :
    ∑ i : Center n, B.haul D Y i e ≫ B.give D Y i = 𝟙 _ := by
  simp only [haul,give,Category.assoc,Calm.Reef.take_give_assoc]
  exact Calm.total _

theorem take_total (n) :
    ∑ i : Center n, B.take D Y i ≫ B.give D Y i = 𝟙 _ :=
  B.haul_total D Y _ false

@[reassoc] lemma weight_give (i : Center n) (v) :
    B.weight D Y v (.cell n i) ≫ B.give D Y i = B.give D Y i := by
  have g : B.weight D Y (.infinite ()) (.cell n i) ≫ B.give D Y i = B.give D Y i :=
    (B.reef D Y i).J_give_assoc false _
  rw [← g,weight_weight_assoc]

@[reassoc] theorem insert_give {a : Petal} {i : Center n} {j}
    (h : a.Add (.cell n i) j) :
    B.insertLeaf D Y h ≫ B.give D Y i = 0 := by
  rw [← B.weight_give D Y i (.infinite ()),insert_weight_assoc]
  simp

open CategoryTheory.Limits

theorem hub_zero (n : ℤ) (h : n ≤ 0) : IsZero (B.hub D Y n) := by
  let _ := Center.isEmpty n h
  rw [IsZero.iff_id_eq_zero, ← B.take_total]
  simp

@[reassoc] theorem give_haul_one (i : Center 1) (e : Bool) :
    B.give D Y i ≫ B.haul D Y i e = 𝟙 _ := by
  rw [give_haul,weight_one]

@[reassoc] theorem haul_give_one (i : Center 1) (e : Bool) :
    B.haul D Y i e ≫ B.give D Y i = 𝟙 _ := by
  rw [← B.haul_total D Y 1 e, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  exact fun _ _ h => (h (Subsingleton.elim _ _)).elim

instance (i : Center 1) : IsIso (B.give D Y i) :=
  ⟨_,B.give_haul_one D Y i false,B.haul_give_one D Y i false⟩
theorem take_free (i : Center 1) : Calm.Fits (B.take D Y i) 0 := by
  have h := B.fits_take D Y i
  simpa [Design.bill,Design.rate] using h

theorem hub_ext {Z : Calm B.R} {f g : B.hub D Y n ⟶ Z}
    (h : ∀ i, B.give D Y i ≫ f = B.give D Y i ≫ g) :
    f = g := by
  rw [← Category.id_comp f,← Category.id_comp g,← B.take_total]
  simp [Preadditive.sum_comp,h]

variable {Y} {Z W : Primary}

/-- Coefficient on one center. -/
abbrev spurCoeff (f : Y ⟶ Z) (k) (i : Center n) :
    B.spur D Y k i ⟶ B.spur D Z k i :=
  B.cCoeff f _

def quayCoeff (f : Y ⟶ Z) (i : Center n) :
    B.quay D Y i ⟶ B.quay D Z i :=
  (B.reef D Y i).map (B.reef D Z i) (B.spurCoeff D f 0 i)

/-- Coefficient on the lane. -/
def hubCoeff (f : Y ⟶ Z) (n) : B.hub D Y n ⟶ B.hub D Z n :=
  Calm.diag (B.quayCoeff D f)

theorem reef_coeff (f : Y ⟶ Z) (i : Center n) (e) :
    (B.reef D Y i).J e ≫ B.spurCoeff D f 0 i =
      B.spurCoeff D f 0 i ≫ (B.reef D Z i).J e :=
  B.weight_coeff D _ f (.cell n i)

lemma fits_quayCoeff (f : Y ⟶ Z) (i : Center n) :
    Calm.Fits (B.quayCoeff D f i) 0 :=
  (B.reef D Y i).fits_map _ (B.reef_coeff D f i false) (B.fits_cCoeff f _)

lemma fits_hubCoeff (f : Y ⟶ Z) (n) : Calm.Fits (B.hubCoeff D f n) 0 :=
  Calm.fits_diag _ (fun i => B.fits_quayCoeff D f i)

@[reassoc] theorem give_coeff (f : Y ⟶ Z) (i : Center n) :
    B.give D Y i ≫ B.hubCoeff D f n =
      B.spurCoeff D f 0 i ≫ B.give D Z i := by
  rw [give,give,hubCoeff,Category.assoc,Calm.ι_diag]
  exact (B.reef D Y i).give_map_assoc _ (B.reef_coeff D f i false) _

@[reassoc] theorem coeff_haul (f : Y ⟶ Z) (i : Center n) (e : Bool) :
    B.hubCoeff D f n ≫ B.haul D Z i e =
      B.haul D Y i e ≫ B.spurCoeff D f 0 i := by
  rw [haul,haul,hubCoeff,Calm.diag_π_assoc,Category.assoc]
  exact congrArg (_ ≫ ·) ((B.reef D Y i).map_take _ (B.reef_coeff D f i e))

@[reassoc] theorem coeff_take (f : Y ⟶ Z) (i : Center n) :
    B.hubCoeff D f n ≫ B.take D Z i =
      B.take D Y i ≫ B.spurCoeff D f 0 i :=
  B.coeff_haul D f i false

lemma spurCoeff_id (Y : Primary) (k) (i : Center n) :
    B.spurCoeff D (𝟙 Y) k i = 𝟙 _ :=
  (B.rock_valid _).coeff_id _

lemma spurCoeff_comp (f : Y ⟶ Z) (g : Z ⟶ W) (k) (i : Center n) :
    B.spurCoeff D (f ≫ g) k i = B.spurCoeff D f k i ≫ B.spurCoeff D g k i :=
  (B.rock_valid _).coeff_comp ..

lemma spurCoeff_add (f g : Y ⟶ Z) (k) (i : Center n) :
    B.spurCoeff D (f+g) k i = B.spurCoeff D f k i + B.spurCoeff D g k i :=
  (B.rock_valid _).coeff_add ..

lemma hubCoeff_id (Y : Primary) (n) : B.hubCoeff D (𝟙 Y) n = 𝟙 _ := by
  apply hub_ext
  intro i; rw [give_coeff,spurCoeff_id,Category.id_comp,Category.comp_id]

lemma hubCoeff_comp (f : Y ⟶ Z) (g : Z ⟶ W) (n) :
    B.hubCoeff D (f ≫ g) n = B.hubCoeff D f n ≫ B.hubCoeff D g n := by
  apply hub_ext
  intro i; rw [give_coeff,give_coeff_assoc,give_coeff,spurCoeff_comp,Category.assoc]

lemma hubCoeff_add (f g : Y ⟶ Z) (n) :
    B.hubCoeff D (f+g) n = B.hubCoeff D f n + B.hubCoeff D g n := by
  apply hub_ext
  intro i
  rw [Preadditive.comp_add,give_coeff,give_coeff,give_coeff,spurCoeff_add,Preadditive.add_comp]

@[instance_reducible] def hubs (n : ℤ) : Primary ⥤ Calm B.R where
  obj Y := B.hub D Y n
  map f := B.hubCoeff D f n
  map_id Y := B.hubCoeff_id D Y n
  map_comp f g := B.hubCoeff_comp D f g n

instance (n : ℤ) : (B.hubs D n).Additive where
  map_add := B.hubCoeff_add D _ _ n

/-- The shore lane for the reference design. -/
abbrev lane (Y : Primary) (n : ℤ) : Shore B.R :=
  (B.hub D₀ Y n).toShore

/-- The harbor for the reference design, for spotting. -/
abbrev pier (Y : Primary) (k : ℕ) (n : ℤ) : Shore B.R :=
  (B.harbor D₀ Y k n).toShore

end Basin

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
