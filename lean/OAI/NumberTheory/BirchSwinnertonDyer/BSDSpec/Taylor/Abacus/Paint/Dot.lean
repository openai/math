module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Paint.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.TaylorEffective

/-!
# Point computation
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Paint
open FP
open scoped Classical

-- A flag and two coordinates. Anything faulty can stand for the identity.
abbrev Dot := Prop × Ink × Ink
def blank : Dot := (False, [], [])

section
variable (d : Stamp) (w : Coeffs)

local infixl:65 " +: " => add d
local infixl:65 " -: " => sub d
local infixl:70 " *: " => mul d

def onCurve (x y : Ink) : Prop :=
  same d
    (y *: y +: rat d w.1 *: x *: y +: rat d w.2.2.1 *: y)
    (x *: x *: x +: rat d w.2.1 *: (x *: x) +: rat d w.2.2.2.1 *: x +: rat d w.2.2.2.2)

def flipY (x y : Ink) :=
  rat d 0 -: y -: rat d w.1 *: x -: rat d w.2.2.1

def secant (x y u v : Ink) :=
  if same d x u then
    if same d y (flipY d w u v) then rat d 0 else
      (rat d 3 *: (x *: x) +: rat d 2 *: rat d w.2.1 *: x +: rat d w.2.2.2.1 -: rat d w.1 *: y) *:
        inv d (y -: flipY d w x y)
  else (y -: v) *: inv d (x -: u)

def sx (x u s : Ink) :=
  s *: s +: rat d w.1 *: s -: rat d w.2.1 -: x -: u
def sy (x u y s : Ink) :=
  let z := sx d w x u s
  flipY d w z (s *: (z -: x) +: y)

def lit (a : Dot) := a.1 ∧ onCurve d w a.2.1 a.2.2

def alike (a b : Dot) : Prop :=
  (¬ lit d w a ∧ ¬ lit d w b) ∨
    lit d w a ∧ lit d w b ∧ same d a.2.1 b.2.1 ∧ same d a.2.2 b.2.2

def rational (a : Dot) : Prop :=
  ¬ lit d w a ∨ (home d a.2.1 ∧ home d a.2.2)

def hit (x y u v : Ink) : Dot :=
  if same d x u ∧ same d y (flipY d w u v) then blank else
    let s := secant d w x y u v
    (True, sx d w x u s, sy d w x u y s)

def plus (a b : Dot) :=
  if ¬ lit d w a then b
  else if ¬ lit d w b then a
  else hit d w a.2.1 a.2.2 b.2.1 b.2.2

end

section
variable {α : Type} [Code α]
variable {d : α → Stamp}
variable {w : α → Coeffs}
variable {x y u v s : α → Ink}
variable {a b : α → Dot}

@[fun_prop] lemma r_onCurve (hd : R d) (hw : R w) (hx : R x) (hy : R y) :
    R (fun i => onCurve (d i) (w i) (x i) (y i)) := by
  unfold onCurve
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_flipY (hd : R d) (hw : R w) (hx : R x) (hy : R y) :
    R (fun i => flipY (d i) (w i) (x i) (y i)) := by
  unfold flipY
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_secant (hd : R d) (hw : R w) (hx : R x) (hy : R y) (hu : R u) (hv : R v) :
    R (fun i => secant (d i) (w i) (x i) (y i) (u i) (v i)) := by
  unfold secant
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_sx (hd : R d) (hw : R w) (hx : R x) (hu : R u) (hs : R s) :
    R (fun i => sx (d i) (w i) (x i) (u i) (s i)) := by
  unfold sx
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_sy (hd : R d) (hw : R w) (hx : R x) (hu : R u) (hy : R y) (hs : R s) :
    R (fun i => sy (d i) (w i) (x i) (u i) (y i) (s i)) := by
  unfold sy
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_lit (hd : R d) (hw : R w) (ha : R a) :
    R (fun i => lit (d i) (w i) (a i)) := by
  unfold lit
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_alike (hd : R d) (hw : R w) (ha : R a) (hb : R b) :
    R (fun i => alike (d i) (w i) (a i) (b i)) := by
  unfold alike
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_rational (hd : R d) (hw : R w) (ha : R a) :
    R (fun i => rational (d i) (w i) (a i)) := by
  unfold rational
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_hit (hd : R d) (hw : R w) (hx : R x) (hy : R y) (hu : R u) (hv : R v) :
    R (fun i => hit (d i) (w i) (x i) (y i) (u i) (v i)) := by
  unfold hit
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_plus (hd : R d) (hw : R w) (ha : R a) (hb : R b) :
    R (fun i => plus (d i) (w i) (a i) (b i)) := by
  unfold plus
  with_reducible_and_instances fun_prop

end

open Elliptic WeierstrassCurve Affine
abbrev cubic (w : Coeffs) := ((equation w).baseChange Bar).toAffine
abbrev Geo (w : Coeffs) := (cubic w).Point

namespace Palette

variable {d : Stamp} (p : Palette d) (w : Coeffs)

lemma curve_iff (x y) :
    onCurve d w x y ↔ (cubic w).Equation (p.val x) (p.val y) := by
  simp only [onCurve,p.same_iff,p.val_add,p.val_mul,p.val_rat,equation_iff,
    pow_succ,pow_zero,one_mul]
  rfl

lemma val_flip (x y) :
    p.val (flipY d w x y) = (cubic w).negY (p.val x) (p.val y) := by
  simp only [flipY,p.val_mul,p.val_sub,p.val_rat,map_zero,zero_sub]
  rfl

lemma val_secant (x y u v) :
    p.val (secant d w x y u v) =
      (cubic w).slope (p.val x) (p.val u) (p.val y) (p.val v) := by
  simp only [secant,Affine.slope,p.same_iff,apply_ite p.val,p.val_mul,p.val_sub,p.val_rat,
    p.val_add,p.val_flip,p.val_inv,map_zero,map_ofNat,pow_two,div_eq_mul_inv]
  rfl

lemma val_sx (x u s) :
    p.val (sx d w x u s) = (cubic w).addX (p.val x) (p.val u) (p.val s) := by
  simp only [sx,p.val_mul,p.val_rat,p.val_add,p.val_sub,addX,pow_two]
  rfl

lemma val_sy (x u y s) :
    p.val (sy d w x u y s) = (cubic w).addY (p.val x) (p.val u) (p.val y) (p.val s) := by
  simp only [sy,p.val_mul,p.val_add,p.val_sub,p.val_flip,p.val_sx]
  rfl

variable [(equation w).IsElliptic]

def read (a : Dot) : Geo w :=
  if h : lit d w a then
    .some (p.val a.2.1) (p.val a.2.2)
      (by
        have : WeierstrassCurve.IsElliptic (cubic w) :=
          inferInstanceAs ((equation w).map (algebraMap ℚ Bar)).IsElliptic
        exact equation_iff_nonsingular.mp ((p.curve_iff ..).mp h.2))
  else 0

lemma read_some (x y) {u v} (h : (cubic w).Nonsingular u v)
    (hx : p.val x = u) (hy : p.val y = v) :
    p.read w (True,x,y) = .some u v h := by
  subst u v
  have l : lit d w (True,x,y) := ⟨trivial,(p.curve_iff ..).mpr h.1⟩
  rw [read,_root_.dite_eq_left l]

lemma read_blank : p.read w blank = 0 := by simp [read,lit,blank]

lemma alike_iff (a b) : alike d w a b ↔ p.read w a = p.read w b := by
  by_cases l : lit d w a <;> by_cases k : lit d w b <;>
    simp [read, alike, l, k, p.same_iff, Point.zero_def]

lemma read_plus (a b) :
    p.read w (plus d w a b) = p.read w a + p.read w b := by
  by_cases ha : ¬ lit d w a
  · rw [plus,_root_.ite_eq_left ha, read.eq_def p w a,_root_.dite_eq_right ha,zero_add]
  by_cases hb : ¬ lit d w b
  · rw [plus,_root_.ite_eq_right ha,_root_.ite_eq_left hb, read.eq_def p w b,_root_.dite_eq_right hb,add_zero]
  rw [plus,_root_.ite_eq_right ha,_root_.ite_eq_right hb, read.eq_def p w a,_root_.dite_eq_left (not_not.mp ha),
    read.eq_def p w b,_root_.dite_eq_left (not_not.mp hb)]
  simp only [hit,p.same_iff,p.val_flip]
  split
  next h => rw [p.read_blank,Point.add_of_Y_eq h.1 h.2]
  next h =>
    rw [Point.add_some h]
    apply read_some
    · rw [p.val_sx,p.val_secant]
    · rw [p.val_sy,p.val_secant]

end Palette

def embed (w : Coeffs) : MW (equation w) →+ Geo w :=
  Point.baseChange (W' := (equation w).toAffine) ℚ Bar

lemma injective (w : Coeffs) : Function.Injective (embed w) :=
  Point.map_injective _

variable (w : Coeffs)

lemma some_range {x y} (h : (cubic w).Nonsingular x y) :
    (.some x y h : Geo w) ∈ Set.range (embed w) ↔
      x ∈ Set.range (algebraMap ℚ Bar) ∧ y ∈ Set.range (algebraMap ℚ Bar) := by
  constructor
  · rintro ⟨(_|⟨u,v,e⟩), he⟩
    · contradiction
    · exact ⟨⟨u,(Point.some.inj he).1⟩,⟨v,(Point.some.inj he).2⟩⟩
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    have n := ((equation w).toAffine.map_nonsingular
      (algebraMap ℚ Bar).injective u v).mp h
    exact ⟨.some u v n,rfl⟩

variable [(equation w).IsElliptic]

lemma Palette.rational_iff {d : Stamp} (p : Palette d) (a) :
    rational d w a ↔ p.read w a ∈ Set.range (embed w) := by
  unfold rational read
  split
  next h => simp only [some_range,h,not_true_eq_false,false_or,p.home_iff]
  next h => exact iff_of_true (Or.inl h) ⟨0,map_zero _⟩

lemma coverDots (s : Set (Geo w)) (hs : s.Finite) :
    ∃ d, ∃ p : Palette d, s ⊆ Set.range (p.read w) := by
  let f : Geo w → Bar × Bar := fun
    | .zero => (0,0)
    | .some x y _ => (x,y)
  obtain ⟨d,p,h⟩ := cover _
    ((hs.image (Prod.fst ∘ f)).union (hs.image (Prod.snd ∘ f)))
  refine ⟨d,p,?_⟩
  rintro (_|⟨x,y,e⟩) hm
  · exact ⟨blank,p.read_blank w⟩
  · obtain ⟨x',hx⟩ := h (show x ∈ _ from Or.inl ⟨_,hm,rfl⟩)
    obtain ⟨y',hy⟩ := h (show y ∈ _ from Or.inr ⟨_,hm,rfl⟩)
    exact ⟨_,p.read_some _ _ _ e hx hy⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Paint
