module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Nets

/-!
# The finite prefix diagram

A sufficiently delayed operator respecting port projection induces
a map between two finite prefix sequences, at the precision of interest.
The left vertical (on sections) can be chosen independently of the
prefix cut. This file constructs the diagram and its components on
bands.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Panel

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I J : Type} {T : Profile I}

open P4 Wide Laurent
variable {V : Type} {h : V → ℝ} {s : Sea T h}
  {X : Sounding C s} {x : Caps s} {p j : Cut T}
variable {X' : Sounding C s} {y : Caps s} {p' : Cut T}
  {M : Buoy X} {M' : Buoy X'}

/-- Label for propagating operators, scalar level and safe
starting cut. -/
structure Weather (T : Profile I) where
  ℓ : I → Label
  w : I → ℝ
  base : Cut T
  margin (i) : Margin (T.t i) (w i) (base i) (ℓ i)
  bound : ExpLin T (fun i => Real.exp (ℓ i).b)

namespace Weather
variable (W : Weather T)

lemma safe (hj : W.base ≤ j) (i) : Margin (T.t i) (W.w i) (j i) (W.ℓ i) :=
  (W.margin i).mono (Int.cast_le.mpr (hj i))

theorem nonneg : 0 ≤ W.base :=
  fun i => by change 0 ≤ _; exact_mod_cast (W.margin i).pos.le

/-- Pole allowance for propagation. -/
def Room (i : I) (p p' : ℤ) : Prop :=
  W.base i ≤ p ∧ 2 * Real.exp (W.ℓ i).b * p ≤ p'

def Open (p p' : Cut T) : Prop := ∀ i, W.Room i (p i) (p' i)

def Swings (x y : Caps s) : Prop :=
  ∀ i v, W.Room i (x.pick i v) (y.pick i v)

variable {W}

lemma Room.le {i} {a b} (r : W.Room i a b) : a ≤ b := by
  refine Int.cast_le (R := ℝ) |>.mp (le_trans ?_ r.2)
  have : 2 ≤ Real.exp (W.ℓ i).b := by
    rw [← Real.log_le_iff_le_exp zero_lt_two]
    exact (W.margin i).delay.trans (W.ℓ i).ab
  exact le_mul_of_one_le_left
    ((W.margin i).pos.le.trans (Int.cast_le.mpr r.1)) (by linarith)

lemma Room.deep {i a b} (r : W.Room i a b) {x y : ℤ} (hx : -a ≤ x) (hy : ¬ -b ≤ y) :
    Deep (T.t i) (W.w i) (W.ℓ i) x y := by
  have hy' : (y : ℝ) ≤ -(b : ℝ) := by exact_mod_cast (lt_of_not_ge hy).le
  exact (W.margin i).bottom (Int.cast_le.mpr r.1) (by exact_mod_cast hx) (by linarith [r.2])

lemma Swings.visible' (e : W.Swings x y) (hj : W.base ≤ j) : y.Visible j := by
  intro i v
  have pos : 0 ≤ W.base i := W.nonneg i
  linarith [(e i v).1,(e i v).le,hj i]

end Weather

variable {W : Weather T}

/-- Local operators compatible with the port operator, all uniformly
controlled at one delaying label. -/
structure Swell (W : Weather T) (M : Buoy X) (M' : Buoy X') where
  port : M.Y ⟶ M'.Y
  spots : M.areas ⟶ M'.areas
  square (v : s.Channel) :
    chooseMap v spots ≫ M'.project v = M.project v ≫ port
  port_pw : PWt T W.ℓ W.w port.mat
  spots_pw : common W.ℓ W.w spots
  joint : Common spots

namespace Swell
variable (U : Swell W M M')

abbrev spot (v : s.Channel) : M.area v ⟶ M'.area v :=
  chooseMap v U.spots

theorem spot_pw (v) : PWt T W.ℓ W.w (U.spot v).mat :=
  U.spots_pw.reindex (fun i => ⟨i,v i⟩)

def full : M.L ⟶ M'.L :=
  diag s.small.natCard U.joint

theorem full_pw : PWt T W.ℓ W.w U.full.mat :=
  diag_weight _ U.port_pw.regular _ U.spots_pw

@[reassoc] theorem full_proj :
    U.full ≫ M'.proj = M.proj ≫ U.port := by
  refine diag_comm _ _ s.nonempty (fun v => ?_)
  rw [← Category.assoc _ M.proj]
  exact U.square v

@[reassoc] theorem full_tap (v) :
    U.full ≫ M'.tap v = M.tap v ≫ U.spot v :=
  diag_tap ..

/-- The clipped band operator, in band coordinates. -/
def band (v : s.Channel) (p p' j : Cut T) : X.B v (-p) j ⟶ X'.B v (-p') j :=
  M.raw v (-p) j ≫ U.spot v ≫ M'.take v (-p') j

@[reassoc] theorem wire_full (v) :
    M.wire v ≫ U.full = U.spot v ≫ M'.wire v :=
  wire_diag ..

/-! ## The finite prefix diagram -/

def middle (x y : Caps s) (j : Cut T) : M.L ⟶ M'.L :=
  M.win x j ≫ U.full ≫ M'.win y j

def right (j : Cut T) : M.Y ⟶ M'.Y :=
  M.face j ≫ U.port ≫ M'.face j

@[reassoc] theorem middle_win (x y j) :
    U.middle x y j ≫ M'.win y j = U.middle x y j := by
  rw [middle,Category.assoc,Category.assoc,M'.win_win]

/-- Left vertical. -/
def lift (hx : X.High x) (hy : X'.High y) : X.E x ⟶ X'.E y :=
  M.expand hx ≫ U.full ≫ (M'.net hy).r

open Buoy
lemma right_red (hj : W.base ≤ j) :
    (U.right j).red = U.port.red ≫ (M'.face j).red := by
  rw [right,red_comp,red_comp,face,face,pref_pref U.port_pw (W.safe hj)]

private lemma bottom (e : W.Swings x y) (j) :
    (M.win x j).red ≫ U.full.red ≫ (M'.canvas y).red =
    (M.win x j).red ≫ U.full.red := by
  rw [win_eq]
  apply masked_image U.full_pw
  rintro i ⟨v,b⟩ ⟨w,a⟩ ha ne hb
  have : v = w := diag_support _ _ ne
  subst w
  exact (e i v).deep ha.1 hb

@[reassoc] theorem right_square (e : W.Swings x y) (hj : W.base ≤ j)
    (h' : M'.Past j) :
    (U.middle x y j).red ≫ (M'.cross y j).red =
    (M.cross x j).red ≫ (U.right j).red := by
  rw [← red_comp,middle,Category.assoc,Category.assoc,win_cross,M'.cross_eq h',cross,
    U.right_red hj]
  simp only [red_comp,Category.assoc]
  rw [reassoc_of% U.bottom e j, face,face,pref_pref U.port_pw (W.safe hj)]
  simp only [← red_comp,full_proj_assoc]

/-- The lift is at every eligible j the one obtained from
the truncated sequence's splitting. -/
theorem lift_red (hx : X.High x) (hy : X'.High y)
    (hj : W.base ≤ j) (h' : M'.Past j) :
    (U.lift hx hy).red =
    (M.R hx j).red ≫ (U.middle x y j).red ≫ (M'.net hy).r.red := by
  rw [← red_comp, ← red_comp,middle,Category.assoc,Category.assoc,
    R_win_assoc,Net.win_r _ h',lift,R,Category.assoc,← (M'.net hy).pref_r h']
  simp only [red_comp]
  rw [pref_pref_assoc U.full_pw (W.safe hj)]

theorem left_square (e : W.Swings x y) (hx : X.High x) (hy : X'.High y)
    (hj : W.base ≤ j) (h : M.Past j) (h' : M'.Past j) :
    (U.lift hx hy).red ≫ (M'.R hy j).red =
    (M.R hx j).red ≫ (U.middle x y j).red := by
  have t := (M.R hx j).red ≫= (U.middle x y j).red ≫=
    congrArg Hom.red ((M'.net hy).total h' (e.visible' hj))
  rw [red_add,red_comp,red_comp,Preadditive.comp_add,Preadditive.comp_add,
    U.right_square_assoc e hj h', ← Category.assoc _ (M.cross _ _).red,
    ← red_comp _ (M.cross _ _),M.R_cross hx h,red_zero,Limits.zero_comp,add_zero] at t
  rw [U.lift_red hx hy hj h',Category.assoc,Category.assoc,t,
    ← red_comp,middle_win]

/-! Components -/
section
variable (v : s.Channel) (hp : ∀ i, x.pick i (v i) = p i)
  (hp' : ∀ i, y.pick i (v i) = p' i)
include hp hp'

@[reassoc] theorem each_middle (j) :
    M.each v p j ≫ U.middle x y j =
    U.band v p p' j ≫ M'.each v p' j := by
  rw [middle,M.each_win_assoc v hp,each,Category.assoc,wire_full_assoc,
    M'.wire_win v hp',band,Category.assoc,Category.assoc]

@[reassoc] theorem middle_hit (j) :
    U.middle x y j ≫ M'.hit v p' j =
    M.hit v p j ≫ U.band v p p' j := by
  rw [middle,Category.assoc,Category.assoc,M'.win_hit v hp',hit,full_tap_assoc,
    M.win_tap_assoc v hp,band]

theorem read (e : W.Swings x y) (hx : X.High x) (hy : X'.High y)
    (hj : W.base ≤ j) (h : M.Past j) (h' : M'.Past j) :
    (U.lift hx hy).red ≫ (X'.read v (k := -p') j hy (by simp [hp'])).red =
    (X.read v (k := -p) j hx (by simp [hp])).red ≫ (U.band v p p' j).red := by
  rw [← M'.R_hit hy v hp',red_comp, ← Category.assoc,U.left_square e hx hy hj h h']
  simp only [← red_comp,Category.assoc,U.middle_hit v hp hp',M.R_hit_assoc hx v hp]

theorem boundary (e : W.Swings x y) (hj : W.base ≤ j) (h' : M'.Past j) :
    (U.band v p p' j).red ≫ (M'.boundary v p' j).red =
    (M.boundary v p j).red ≫ (U.right j).red := by
  rw [← red_comp, ← M'.each_cross v hp',← U.each_middle_assoc v hp hp',red_comp,red_comp,
    U.right_square e hj h']
  simp only [← red_comp,M.each_cross_assoc v hp]
end
end Swell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
