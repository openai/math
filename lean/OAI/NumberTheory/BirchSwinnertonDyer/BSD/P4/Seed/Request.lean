module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Plate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic

/-!
# Window parameters for integral seeds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open P3.Odd Log BSD.Bound

/-- A physical request for a seed map, with width in the indicated range
(as a ratio to the physical cutoff `a`). The archimedean band runs from
`lo` to `hi`. The map lives on axis `x`, and can also use a spare axis `y`. -/
structure Request (β B : ℝ) where
  x : ℝ
  y : ℝ
  bg : Backdrop
  a : ℝ
  lo : ℝ
  hi : ℝ
  ne : x ≠ y
  pos : 0 < a
  dmin : β * a ≤ bg.mass - lo
  dmax : bg.mass - lo ≤ B * a
  detect : bg.mass + β * a ≤ hi

namespace Request

variable {β B : ℝ} (r : Request β B)

abbrev mass := r.bg.mass
abbrev cut := r.mass + β * r.a

lemma le_mass (h : 0 ≤ β) : r.lo ≤ r.mass :=
  sub_nonneg.mp ((mul_nonneg h r.pos.le).trans r.dmin)

lemma mass_le (h : 0 ≤ β) : r.mass ≤ r.cut :=
  le_add_of_nonneg_right (mul_nonneg h r.pos.le)

lemma le (h : 0 ≤ β) : r.lo ≤ r.hi :=
  (r.le_mass h).trans ((r.mass_le h).trans r.detect)

/-- Universal size parameter. -/
def key : ℝ :=
  max (max (ell r.a) (ell r.a⁻¹))
    (max (ell r.bg.size) (max (ell r.lo) (ell r.hi)))

lemma a_key : ell r.a ≤ r.key :=
  le_sup_of_le_left (le_sup_of_le_left (le_rfl))

lemma exp_a : ExpLin (@key β B) (fun r => r.a) :=
  (Lin.refl _).of_le' fun r => (abs_of_nonneg (ell_nonneg _)).le.trans r.a_key

lemma inv_key : ell r.a⁻¹ ≤ r.key :=
  le_sup_of_le_left (le_sup_of_le_right (le_rfl))

lemma exp_inv : ExpLin (@key β B) (fun r => r.a⁻¹) :=
  (Lin.refl _).of_le' fun r => (abs_of_nonneg (ell_nonneg _)).le.trans r.inv_key

lemma size_key : ell r.bg.size ≤ r.key :=
  le_sup_of_le_right (le_sup_of_le_left (le_rfl))

lemma exp_size : ExpLin (@key β B) (fun r => r.bg.size) :=
  (Lin.refl _).of_le' fun r => (abs_of_nonneg (ell_nonneg _)).le.trans r.size_key

lemma lo_key : ell r.lo ≤ r.key :=
  le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_left (le_rfl)))

lemma exp_lo : ExpLin (@key β B) (fun r => r.lo) :=
  (Lin.refl _).of_le' fun r => (abs_of_nonneg (ell_nonneg _)).le.trans r.lo_key

lemma hi_key : ell r.hi ≤ r.key :=
  le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_rfl)))

lemma exp_hi : ExpLin (@key β B) (fun r => r.hi) :=
  (Lin.refl _).of_le' fun r => (abs_of_nonneg (ell_nonneg _)).le.trans r.hi_key

lemma exp_mass : ExpLin (@key β B) mass :=
  exp_size.of_le' fun r => r.bg.abs_mass_le

lemma exp_cut : ExpLin (@key β B) cut :=
  exp_mass.add ((ExpLin.const _ β).mul exp_a)

lemma key_nonneg : 0 ≤ r.key := (ell_nonneg _).trans r.a_key

lemma budget {I : Type} {b : Budget I} (s : I → Request β B)
    (hb : b.Light)
    (ha : Moderate b.u (fun i => (s i).a))
    (hi : Moderate b.u (fun i => (s i).a⁻¹))
    (hd : Moderate b.u (fun i => (s i).bg.size))
    (hl : Moderate b.u (fun i => (s i).lo))
    (hh : Moderate b.u (fun i => (s i).hi)) :
    ((Budget.basic key).comp s).Le b :=
  (Budget.Le.of_same_scale (b := ((Budget.basic key).comp s)) (b' := .basic b.u)
      ((ha.ell.max hi.ell).max (hd.ell.max (hl.ell.max hh.ell))) rfl).trans
    hb.basic_linLe.le

/-- Change width bounds. -/
def relax {β' B' : ℝ} (h : β' ≤ β) (h' : B ≤ B') : Request β' B' where
  __ := r
  dmin := (mul_le_mul_of_nonneg_right h r.pos.le).trans r.dmin
  dmax := r.dmax.trans (mul_le_mul_of_nonneg_right h' r.pos.le)
  detect := (add_le_add (le_refl r.mass) (mul_le_mul_of_nonneg_right h r.pos.le)).trans
    r.detect

end Request

open _root_.CategoryTheory CategoryTheory Limits P2

variable (R : Realization) [R.World]

namespace Request

variable {β B : ℝ}

abbrev arch (r : Request β B) (m : BSD.Shape) :=
  R.archL r.x m r.lo r.hi

abbrev head (r : Request β B) (m : BSD.Shape) : r.arch R m ⟶ R.archL r.x m r.lo r.mass :=
  R.cropL r.x m r.lo r.hi r.lo r.mass

abbrev tail (r : Request β B) (m : BSD.Shape) : R.archL r.x m r.cut r.hi ⟶ r.arch R m :=
  R.cropL r.x m r.cut r.hi r.lo r.hi

abbrev live (r : Request β B) := R.live {r.x,r.y}

abbrev V (r : Request β B) (P : Primary) (p : Nat.Primes) (n : ℕ) :
    Subobject ((R.eye p n).obj (r.arch R P.obj.ι)) :=
  R.sheet r.x P r.bg r.a r.lo r.hi p n

end Request

variable (P : Primary)

/-- Integral seeds. -/
structure Pack (β B : ℝ) where
  map (r : Request β B) : r.arch R P.obj.ι ⟶ r.arch R P.obj.ι
  supp (r) : (map r).over (r.live R)
  idem (r) : map r ≫ map r = map r
  pre (r) : map r ≫ r.head R _ = r.head R _
  tail (r : Request β B) : r.tail R _ ≫ map r = 0
  range (r) (p : Nat.Primes) (n : ℕ) :
    imageSubobject ((R.eye p n).map (map r)) = r.V R P p n
  uniform : R.plot.Good (.basic Request.key) (fun r => (map r).matrix)

def Has : Prop :=
  ∃ β, 2 ≤ β ∧ ∀ B, Nonempty (Pack R P β B)

variable {R P}

lemma Pack.good {β B : ℝ} (s : Pack R P β B)
    {I : Type} {b : Budget I} (r : I → Request β B) (hb : b.Light)
    (ha : Moderate b.u (fun i => (r i).a))
    (hi : Moderate b.u (fun i => (r i).a⁻¹))
    (hd : Moderate b.u (fun i => (r i).bg.size))
    (hl : Moderate b.u (fun i => (r i).lo))
    (hh : Moderate b.u (fun i => (r i).hi)) :
    R.plot.Good b (fun i => (s.map (r i)).matrix) :=
  s.uniform.reindex r (Request.budget r hb ha hi hd hl hh)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
