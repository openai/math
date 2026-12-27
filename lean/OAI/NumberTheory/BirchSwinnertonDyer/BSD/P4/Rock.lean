module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Design
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BasinNominal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondWheel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondBase

/-! # Calm objects on valid stars -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound


open P3.Stars Wide

namespace Context
variable (C : Context)

/-- Uncolored valid stars in this context. -/
abbrev Coast := Slice.Test C.stars.Valid

/-- Their Ribbon. -/
abbrev rock (a : C.Coast) : Ribbon := C.nominal a.1

lemma rock_valid (a : C.Coast) : (C.rock a).Valid C :=
  C.valid_nominal a.property

/-- The calm object associated to a star. -/
abbrev buoy (Y : Primary) (a : C.Coast) : Calm C.R :=
  (C.rock_valid a).calm Y

variable {a b c d : C.Coast}

lemma rock_base : (C.rock a).base ≤ (C.rock b).base := le_rfl

lemma rock_star (h : a ≤ b) : (C.rock a).star ≤ (C.rock b).star :=
  (Aster.uniform_le ..).mpr h

lemma rock_steer (h : a ≤ b) (e : a.center = b.center) :
    (C.rock a).Steer (C.rock b) :=
  ⟨C.rock_star h,C.rock_base,e⟩

variable (m : Paddle C.R.b) {j r : ℝ}

lemma rock_applies (h : a.Cover b j r m.w) :
    (m.branch j r).Applies (C.rock b) (C.rock a) :=
  h.applies 1

lemma rock_run (h : a.Cover b j r m.w) :
    (m.branch j r).Run C (C.rock b) (C.rock a) :=
  (C.rock_applies m h).run (C.rock_valid b) (C.rock_valid a)

lemma rock_ride (h : a.Cover b j r m.w) (g : c.Cover d j r m.w) :
    (m.branch j r).Ride C (C.rock b) (C.rock a) (C.rock d) (C.rock c) :=
  ⟨C.rock_run m h,C.rock_run m g,rfl,rfl⟩

/-- The pole charge of a removal. -/
abbrev fare (a b : C.Coast) (j r : ℝ) : Pole (Place ℚ) :=
  (m.branch j r).float (C.rock b) (C.rock a)

variable {Y Z : Primary}

/-- Calm coefficient arrow. -/
def cCoeff (f : Y ⟶ Z) (a : C.Coast) :
    C.buoy Y a ⟶ C.buoy Z a :=
  (C.rock_valid a).coeff f

lemma fits_cCoeff (f : Y ⟶ Z) (a : C.Coast) : Calm.Fits (C.cCoeff f a) 0 :=
  (C.rock_valid a).fits_coeff f

/-- Calm arr, at fixed center. -/
def cArr (Y : Primary) (h : a ≤ b) (e : a.center = b.center) :
    C.buoy Y a ⟶ C.buoy Y b :=
  (C.rock_valid a).steer (C.rock_valid b) (C.rock_steer h e) Y

/-- Calm branch removal. -/
def cRemove (Y : Primary) (m : Paddle C.R.b) (h : a.Cover b j r m.w) :
    C.buoy Y b ⟶ C.buoy Y a :=
  (C.rock_run m h).prune Y
lemma cArr_coeff (f : Y ⟶ Z) (h : a ≤ b) (e : a.center = b.center) :
    C.cArr Y h e ≫ C.cCoeff f b = C.cCoeff f a ≫ C.cArr Z h e :=
  (C.rock_valid a).steer_coeff (C.rock_valid b) (C.rock_steer h e) f

lemma cRemove_coeff (f : Y ⟶ Z) (h : a.Cover b j r m.w) :
    C.cRemove Y m h ≫ C.cCoeff f a = C.cCoeff f b ≫ C.cRemove Z m h :=
  (C.rock_run m h).prune_coeff f

variable (Y)

lemma fits_cArr (h : a ≤ b) (e : a.center = b.center) : Calm.Fits (C.cArr Y h e) 0 :=
  (C.rock_valid a).fits_steer (C.rock_valid b) (C.rock_steer h e) Y

lemma fits_cRemove (h : a.Cover b j r m.w) :
    Calm.Fits (C.cRemove Y m h) (C.fare m a b j r) :=
  (C.rock_run m h).fits_prune Y

lemma cArr_id (a : C.Coast) :
    C.cArr Y (le_refl a) rfl = 𝟙 _ :=
  (C.rock_valid a).steer_refl Y

@[reassoc] lemma cArr_cArr (h : a ≤ b) (g : b ≤ c) (e₁ : a.center = b.center)
    (e₂ : b.center = c.center) :
    C.cArr Y h e₁ ≫ C.cArr Y g e₂ = C.cArr Y (h.trans g) (e₁.trans e₂) :=
  (C.rock_valid a).steer_steer (C.rock_valid b) (C.rock_valid c)
    (C.rock_steer h e₁) (C.rock_steer g e₂) Y

@[reassoc] lemma section_cRemove (h : a.Cover b j r m.w) :
    C.cArr Y h.le h.center.symm ≫ C.cRemove Y m h = 𝟙 _ :=
  (C.rock_applies m h).steer_prune (C.rock_valid b) (C.rock_valid a) Y

@[reassoc] lemma cRemove_cArr {s} (h : a.Cover b j r m.w) (g : c.Cover d j s m.w) (e : r = s)
    (u : a ≤ c) (v : b ≤ d) (eu : a.center = c.center) (ev : b.center = d.center) :
    C.cRemove Y m h ≫ C.cArr Y u eu = C.cArr Y v ev ≫ C.cRemove Y m g := by
  subst s
  exact (C.rock_ride m h g).prune_steer (C.rock_steer v ev) (C.rock_steer u eu) Y

@[reassoc] lemma cRemove_comm {k r' s s'} (n : Paddle C.R.b)
    (ab : a.Cover b j r m.w) (bd : b.Cover d k s n.w)
    (ac : a.Cover c k s' n.w) (cd : c.Cover d j r' m.w) (e : r = r') (f : s = s') :
    C.cRemove Y n bd ≫ C.cRemove Y m ab = C.cRemove Y m cd ≫ C.cRemove Y n ac := by
  subst r'
  subst s'
  exact Branch.prune_comm (C.rock_run n bd) (C.rock_run m ab)
    (C.rock_run m cd) (C.rock_run n ac) Y

end Context

open Rope
namespace Basin

variable (B : Basin) (D : Design) (Y : Primary) (v : Place ℚ)

abbrev land {P : Config} (t : Test P) : B.Coast :=
  t.rename (B.toStars _)

/-- Endpoint test in situ. -/
abbrev dot (a : Petal) : B.Coast :=
  B.land (a.dot D.P)

/-- Endpoint star (in Calm). -/
abbrev skiff (a : Petal) : Calm B.R :=
  B.buoy Y (B.dot D a)

variable {a b : Petal} {i : ℕ}

lemma cover (h : a.Add b i) :
    (B.dot D a).Cover (B.dot D b) (B.axis i) (B.axis a.center) (D.oar B v).w :=
  (h.cover rfl).rename (B.toStars _)

lemma graft (h : a.Add b i) : (B.dot D a).Graft (B.dot D b) (B.axis i) :=
  (h.graft D.P).rename (B.toStars _)

def insertLeaf (h : a.Add b i) : B.skiff D Y a ⟶ B.skiff D Y b :=
  B.cArr Y (B.graft D h).le (B.graft D h).center.symm

def deleteLeaf (h : a.Add b i) : B.skiff D Y b ⟶ B.skiff D Y a :=
  B.cRemove Y (D.oar B v) (B.cover D v h)

/-- Calm endpoint cube with choice of place. -/
@[instance_reducible] def wheel : Wheel (Calm B.R) where
  obj := B.skiff D Y
  ins := B.insertLeaf D Y
  del := B.deleteLeaf D Y v

theorem wheel_laws : (B.wheel D Y v).Laws where
  section_del ab := B.section_cRemove _ Y (B.cover D v ab)
  ins_comm ab bd ac cd := by
    dsimp only [wheel,insertLeaf]
    rw [B.cArr_cArr,B.cArr_cArr]
  del_comm ab bd ac cd := B.cRemove_comm _ Y _
    (B.cover D v ab) (B.cover D v bd) (B.cover D v ac) (B.cover D v cd)
    (congrArg _ ac.center.symm) (congrArg _ ab.center)

  mix_comm ab bd ac cd :=
    B.cRemove_cArr _ Y (B.cover D v ab) (B.cover D v cd) (congrArg _ ac.center.symm)
      (B.graft D ac).le (B.graft D bd).le (B.graft D ac).center.symm (B.graft D bd).center.symm

/-- Endpoint projectors. -/
def weight (a : Petal) : B.skiff D Y a ⟶ B.skiff D Y a :=
  (B.wheel D Y v).weight a

@[reassoc] theorem insert_weight (h : a.Add b i) :
    B.insertLeaf D Y h ≫ B.weight D Y v b = 0 :=
  (B.wheel_laws D Y v).ins_weight h

@[reassoc] theorem weight_weight (w : Place ℚ) (a) :
    B.weight D Y v a ≫ B.weight D Y w a = B.weight D Y w a :=
  (B.wheel D Y v).weight_post _ fun _ hi => B.insert_weight D Y w (Petal.add hi)

theorem weight_one (k : Center 1) : B.weight D Y v (.cell 1 k) = 𝟙 _ :=
  (B.wheel D Y v).weight_one k

variable {Y} {Z : Primary}

@[reassoc] theorem weight_coeff (f : Y ⟶ Z) (a) :
    B.weight D Y v a ≫ B.cCoeff f (B.dot D a) =
      B.cCoeff f (B.dot D a) ≫ B.weight D Z v a :=
  (B.wheel D Y v).weight_natural (B.wheel D Z v)
    (fun b => B.cCoeff f (B.dot D b))
    (fun h => B.cArr_coeff f (B.graft D h).le (B.graft D h).center.symm)
    (fun h => B.cRemove_coeff _ f (B.cover D v h)) a

end Basin

namespace Design
variable (D : Design) (v : Place ℚ)

/-- Cost per endpoint leaf at the designated place. -/
def chip : ℝ :=
  Spoke.lock (fun _ => D.P.window 0) ((D.P.window 0).mass - b₀) v b₀

lemma chip_nonneg : 0 ≤ D.chip v :=
  Spoke.lock_nonneg _ _ _ b₀_pos.le

def rate (n : ℤ) : ℝ := (↑(n.toNat - 1) : ℝ) * D.chip v

lemma rate_nonneg (n : ℤ) : 0 ≤ D.rate v n :=
  mul_nonneg (Nat.cast_nonneg _) (D.chip_nonneg v)

/-- Weight and line-take fee in lane n. -/
def bill (n : ℤ) : Pole (Place ℚ) :=
  Finsupp.single v (D.rate v n)

lemma bill_nonneg (n : ℤ) : 0 ≤ D.bill v n :=
  Finsupp.single_nonneg.mpr (D.rate_nonneg v n)

end Design

namespace Basin
variable (B : Basin) (D : Design) (Y : Primary) (v : Place ℚ) {a b : Petal} {i : ℕ}

/-- Precise fee calculation for attachment to the center. -/
lemma fare_leaf (a b : Petal) (i : ℕ) :
    B.fare (D.oar B v) (B.dot D a) (B.dot D b) (B.axis i) (B.axis a.center) =
      Finsupp.single v (D.chip v) := by
  unfold Context.fare Branch.float Branch.cost
  rw [ite_eq_left (by rfl), Branch.lock, Branch.gap, Branch.pin, Context.rock, Context.rock,
    Context.width_nominal, Context.width_nominal, abs_of_pos B.R.b_pos]
  rw [Design.chip, ← B.width, Window.mass, ← Spoke.mass_const (D.P.window 0)]
  rfl
lemma fits_insert (h : a.Add b i) : Calm.Fits (B.insertLeaf D Y h) 0 :=
  B.fits_cArr Y (B.graft D h).le (B.graft D h).center.symm

lemma fits_delete (h : a.Add b i) :
    Calm.Fits (B.deleteLeaf D Y v h) (Finsupp.single v (D.chip v)) := by
  rw [← B.fare_leaf D v a b i]
  exact B.fits_cRemove _ Y (B.cover D v h)

lemma fits_tap (a : Petal) (i : ℕ) :
    Calm.Fits ((B.wheel D Y v).tap a i) (Finsupp.single v (D.chip v)) := by
  unfold Wheel.tap
  split
  next h =>
    have e := (B.fits_delete D Y v (Petal.add h)).comp (B.fits_insert D Y (Petal.add h))
    rw [add_zero] at e
    exact e
  · exact (Calm.Fits.id _).mono (Finsupp.single_nonneg.mpr (D.chip_nonneg _))
lemma fits_factor (a : Petal) (i : ℕ) :
    Calm.Fits (𝟙 _ - (B.wheel D Y v).tap a i) (Finsupp.single v (D.chip v)) := by
  rw [sub_eq_add_neg]
  exact ((Calm.Fits.id _).mono
    (Finsupp.single_nonneg.mpr (D.chip_nonneg _))).add (B.fits_tap D Y v a i).neg

lemma fits_spool (a : Petal) (l : List ℕ) :
    Calm.Fits ((B.wheel D Y v).spool a l)
      (Finsupp.single v (l.length * D.chip v)) := by
  induction l with
  | nil => simpa using (Calm.Fits.id ((B.wheel D Y v).obj a))
  | cons i l ih =>
    rw [Wheel.spool_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      Finsupp.single_add]
    exact ih.comp (B.fits_factor D Y v a i)

theorem fits_weight (n) (k : Center n) :
    Calm.Fits (B.weight D Y v (.cell n k)) (D.bill v n) := by
  have e := B.fits_spool D Y v (.cell n k) (Petal.cell n k).leaves.toList
  rw [Finset.length_toList,Petal.leaves_cell_card] at e
  exact e

end Basin

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
