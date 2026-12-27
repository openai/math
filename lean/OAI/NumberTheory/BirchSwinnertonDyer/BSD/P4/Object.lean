module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TidePush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lambda
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict

/-! # Meromorphic systems -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open P2 Log Wide

/-- The wide system at every cutoff, with ordinary gauges.
Arrows of `Shore` go beyond Wide arrows: they can involve a
change of cutoff depending on source cutoff; meromorphic
calculus including (not smooth) chamber cuts will therefore
go through Laurent expansions.

All poles and log cutoffs in physical coordinates.
-/
structure Shore (R : Realization) extends XTide (V := Place ℚ) (.infinite ()) (Raw R.A) where
  tame : XTide.Tame R.W.tameA Place.sizeR
    (0 : Unit → ℝ) (fun _ => toXTide)
  regular : (toTide.push (Raw.baseChange R.W.aAQ)).Regular

namespace Shore

abbrev rat (R : Realization) : Raw R.A ⥤ Raw R.W.AQ :=
  Raw.baseChange R.W.aAQ

variable {R : Realization} (X : Shore R)

abbrev rational : Tide (Place ℚ) (Raw R.W.AQ) :=
  X.toTide.push (rat R)

/-- Rational band at any cutoff. -/
abbrev bandAt (q : ℝ) (p : Nat.Primes) : Band (Raw R.W.AQ) :=
  ((X.X q).band (.finite p)).push (rat R) ((X.toTide.canPush _ _).band _)

/-- The reference rational band. Arrows there by cutoff comparison. -/
abbrev band (p : Nat.Primes) :=
  X.bandAt 0 p

def climb {q r : ℝ} (p : Nat.Primes) (h : q ≤ r) :
    X.bandAt q p ⟶ X.bandAt r p :=
  (X.rational.inc h).localMap _

variable (p : Nat.Primes) {q r t : ℝ}

lemma climb_strict (h : q ≤ r) :
    (X.climb p h).StrictIso where
  fits := X.rational.fits h _
  app := X.regular h _

instance climb_iso (h : q ≤ r) :
    IsIso (X.climb p h) :=
  (X.climb_strict p h).isIso

@[simp] lemma climb_refl (q : ℝ) : X.climb p (le_refl q) = 𝟙 _ := by
  rw [climb, Tide.inc_refl]; rfl

@[reassoc (attr := simp)] lemma climb_climb (h : q ≤ r) (k : r ≤ t) :
    X.climb p h ≫ X.climb p k = X.climb p (h.trans k) := by
  rw [climb, climb, ← Hom.localMap_comp, Tide.inc_inc]; rfl

def slide (q r : ℝ) : X.bandAt q p ⟶ X.bandAt r p :=
  X.climb p (le_max_left q r) ≫ inv (X.climb p (le_max_right q r))

lemma slide_strict (q r : ℝ) :
    (X.slide p q r).StrictIso :=
  (X.climb_strict p _).comp (X.climb_strict p _).inv_strict

@[reassoc] lemma slide_climb (a : q ≤ t) (b : r ≤ t) :
    X.slide p q r ≫ X.climb p b = X.climb p a := by
  rw [slide, Category.assoc, ← climb_climb _ _ (le_max_right q r) (max_le a b)]
  rw [IsIso.inv_hom_id_assoc, climb_climb]

lemma slide_of_le (h : q ≤ r) : X.slide p q r = X.climb p h := by
  simpa using X.slide_climb p h le_rfl

@[simp] lemma slide_refl (q : ℝ) : X.slide p q q = 𝟙 _ :=
  (X.slide_of_le p le_rfl).trans (X.climb_refl p q)

@[reassoc (attr := simp)]
lemma slide_slide (q r t : ℝ) :
    X.slide p q r ≫ X.slide p r t = X.slide p q t := by
  let u := max q (max r t)
  have a : q ≤ u := le_max_left ..

  have b : r ≤ u := le_max_of_le_right (le_max_left ..)
  have c : t ≤ u := le_max_of_le_right (le_max_right ..)
  rw [← cancel_mono (X.climb p c), Category.assoc, slide_climb _ _ b,
    slide_climb _ _ a, slide_climb _ _ a]


theorem slide_col (q r k : ℝ) :
    (X.slide p q r).Allows k k :=
  (X.slide_strict p q r).fits.refl k

abbrev floorBand (q : ℝ) (p : Nat.Primes) : Band (Raw R.A) :=
  (X.X q).band (.finite p)

lemma can (q : ℝ) : (X.floorBand q p).CanPush (rat R) :=
  (X.toTide.canPush _ _).band _

variable (Y Z : Shore R)

/-- Read an integral finite band arrow at the rational reference cutoff. -/
def readBand (m : X.floorBand q p ⟶ Y.floorBand r p) : X.band p ⟶ Y.band p :=
  X.slide p 0 q ≫ m.push (rat R) (X.can p q) (Y.can p r) ≫ Y.slide p r 0

lemma readBand_zero :
    X.readBand p Y (0 : X.floorBand q p ⟶ Y.floorBand r p) = 0 := by
  simp [readBand]

lemma readBand_add (m n : X.floorBand q p ⟶ Y.floorBand r p) :
    X.readBand p Y (m+n) = X.readBand p Y m + X.readBand p Y n := by
  rw [readBand,Band.Hom.push_add,Preadditive.add_comp,Preadditive.comp_add]; rfl

lemma readBand_inc (h : q ≤ r) :
    X.readBand p X ((X.inc h).localMap (.finite p)) = 𝟙 _ := by
  change X.slide p 0 q ≫ X.climb p h ≫ X.slide p r 0 = _
  rw [← slide_of_le, slide_slide, slide_slide, slide_refl]

lemma readBand_id (q) :
    X.readBand p X (𝟙 (X.floorBand q p)) = 𝟙 _ := by
  rw [readBand,Band.Hom.push_id,Category.id_comp,slide_slide,slide_refl]


@[reassoc]
lemma readBand_comp (m : X.floorBand q p ⟶ Y.floorBand r p)
    (n : Y.floorBand r p ⟶ Z.floorBand t p) :
    X.readBand p Z (m ≫ n) = X.readBand p Y m ≫ Y.readBand p Z n := by
  rw [readBand,Band.Hom.push_comp _ _ (Y.can p r),readBand,readBand]
  simp

@[reassoc]
lemma readBand_naturality (m : X.floorBand q p ⟶ Y.floorBand r p) :
    X.slide p q 0 ≫ X.readBand p Y m =
      m.push (rat R) (X.can p q) (Y.can p r) ≫ Y.slide p r 0 := by
  simp [readBand]

theorem readBand_allows {m : X.floorBand q p ⟶ Y.floorBand r p} (k l : ℝ) :
    (X.readBand p Y m).Allows k l ↔ m.Allows k l := by
  refine ⟨fun h => ?_, fun h => (X.slide_col ..).comp
    ((h.push _ _ _).comp (Y.slide_col ..))⟩
  have e := ((X.slide_col p q 0 k).comp h).comp (Y.slide_col p 0 r l)
  rw [readBand_naturality, Category.assoc, slide_slide, slide_refl, Category.comp_id] at e
  have : (rat R).Faithful := Raw.faithful_baseChange _ R.W.aAQ_injective
  obtain ⟨_,a⟩ := m.low k
  obtain ⟨_,b⟩ := m.high l
  rw [← m.app_eq_zero a b]
  apply (rat R).map_injective
  rw [(rat R).map_zero, ← Band.Hom.push_app _ (X.can p q) (Y.can p r)]
  exact Band.Hom.app_zero_of _ _ _ e

lemma tame_frame (q) :
    Frame.Tame R.W.tameA Place.sizeR (0 : Unit → ℝ) (fun _ => X.frame q) :=
  X.tame.frame (.const ..)

lemma tame_inc (h : q ≤ r) :
    MapTame R.W.tameA Place.sizeR (0 : Unit → ℝ) (fun _ => X.inc h) :=
  X.tame.inc (.const ..) (.const ..) (fun _ => h)

lemma tame_basis :
    Band.Frame.Tame R.W.tameA (0 : Unit → ℝ) (fun _ => X.basis) :=
  X.tame.basis

lemma tame_beta (q) :
    Band.MapTame R.W.tameA (0 : Unit → ℝ) (fun _ => X.port.beta q) :=
  X.tame.beta (.const ..)


/-- Ordinary tame families of Shores. -/
abbrev Tame {I : Type} (u : I → ℝ) (X : I → Shore R) :=
  XTide.Tame R.W.tameA Place.sizeR u (fun i => (X i).toXTide)

abbrev Width {I : Type} (b : I → ℝ) (X : I → Shore R) :=
  XTide.Width b (fun i => (X i).toXTide)

end Shore


theorem Shore.extend_eq (R : Realization) :
    R.W.extend = Shore.rat R ⋙ Raw.baseChange R.W.aqΛ := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
