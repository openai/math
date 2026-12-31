module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCarrierRem
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import Mathlib.Analysis.RCLike.Lemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthCarrierRemAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize

/-!
# Rational acceleration on the bounded locus

On the bounded locus for scaled jets, denominator, numerator and
(with denominator lower bound) acceleration are bounded and Lipschitz,
also in Band estimates. Use the Einstein PolyRel infrastructure.
For temporal base inputs, derive denominator lower bound from temporalSize.

Used in Beam.Acc, Purify.Source.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open ER ER.Raw ER.Rem

variable {K : Scale}

/-! ## Bounded-locus estimates -/

namespace View

variable {d : View K (X 4)} {x a : ℝ}
variable {R : Type} [RCLike R]
variable {j : ℋ (X 4 → Inp R)}

lemma band_rec {u : ℋ (X 4 → R)} (hu : d.bare.Band 0 x 0 u)
    (hl : ∀ y : ℋ (X 4), d.has y → K.Lo 0 (u y)) :
    d.bare.Band 0 x 0 (fun y => (u y)⁻¹) := by
  suffices d.bare.Band 0 (max x 0) 0 (fun y => (u y)⁻¹) by
    simpa only [Band, max_assoc, max_self] using this
  refine Band.of_sym fun y hy => ?_
  simpa only [bare, weigh, one_mul, Real.rpow_zero, inv_one] using
    (hu.floor.bare_sym (le_max_right ..) y hy).inv (hl y hy).dom (hl y hy).ne_zero

/-! Joint estimate on two bounded field inputs and their weighted difference. -/

section Pair
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure PairBd (d : View K (X 4)) (x a : ℝ) (f g : ℋ (X 4 → F)) : Prop where
  l : d.bare.Band 0 x 0 f
  r : d.bare.Band 0 x 0 g
  sub : d.Band 0 x a (f - g)

namespace PairBd

lemma refl (a : ℝ) {z : ℋ (X 4 → F)} (h : d.bare.Band 0 x 0 z) :
    PairBd d x a z z :=
  ⟨h, h, .congr .zero (Ev.all (sub_self z).symm)⟩

lemma pi {ι : Type} [Fintype ι] {z z' : ℋ (X 4 → ι → F)}
    (h : ∀ i, PairBd d x a (fun y => z y i) (fun y => z' y i)) :
    PairBd d x a z z' :=
  ⟨.pi (fun i => (h i).l), .pi (fun i => (h i).r), .pi (fun i => (h i).sub)⟩

lemma proj {ι : Type} [Fintype ι] {z z' : ℋ (X 4 → ι → F)}
    (h : PairBd d x a z z') (i : ι) :
    PairBd d x a (fun y => z y i) (fun y => z' y i) :=
  ⟨h.l.eval i, h.r.eval i, h.sub.eval i⟩

variable {u u' v v' : ℋ (X 4 → R)}

lemma mul (hu : PairBd d x a u u') (hv : PairBd d x a v v') :
    PairBd d x a (fun y => u y * v y) (fun y => u' y * v' y) := by
  refine ⟨(hu.l.mul_right hv.l).grow (by rw [zero_add]),
          (hu.r.mul_right hv.r).grow (by rw [zero_add]), ?_⟩
  refine Band.congr (.add ((hu.sub.mul_right hv.l).grow (by rw [add_zero]))
    ((hv.sub.mul_left hu.r).grow (by rw [zero_add]))) ?_
  evt []
  funext y
  simp only [Pi.sub_apply, sub_mul, mul_sub, sub_add_sub_cancel]

lemma inv (hu : PairBd d x a u u')
    (hl : ∀ y : ℋ (X 4), d.has y → K.Lo 0 (u y))
    (hr : ∀ y : ℋ (X 4), d.has y → K.Lo 0 (u' y)) :
    PairBd d x a (fun y => (u y)⁻¹) (fun y => (u' y)⁻¹) := by
  have l := band_rec hu.l hl
  have r := band_rec hu.r hr
  refine ⟨l, r, ?_⟩
  refine (((hu.sub.neg.mul_left l).mul_right r).grow (by rw [zero_add, add_zero])).germ ?_
  intro y hy
  evt [(hl y hy).ne_zero, (hr y hy).ne_zero, hu.l.uc y hy 0 le_top,
      hu.r.uc y hy 0 le_top] with hl' hr' ul ur
  filter_upwards [ul.continuousAt.eventually_ne hl', ur.continuousAt.eventually_ne hr']
    with t ht ht'
  rw [Pi.sub_apply, neg_sub, Pi.sub_apply, inv_sub_inv' ht ht']

-- For PolyRel, encode the two fields by one function; ignore grading
-- and the second ring argument.

abbrev Both := Bool × Cur × X 4

def both {Z : Type} (f g : ℋ (X 4 → Z)) : Both → Z
  | (false, i, y) => @f i y
  | (true, i, y) => @g i y

def rel (R : Type) [RCLike R] (d : View K (X 4)) (x a : ℝ) :
    PolyRel Both R R where
  rel _ f _ := PairBd d x a
    (fun [i : Cur] y => f (false, i, y)) (fun [i : Cur] y => f (true, i, y))
  zero _ := refl a .zero
  rat _ := refl a (.restrict (.const (K.const_bd _)) bare_sub_all)
  add h k := ⟨h.l.add k.l, h.r.add k.r,
    (h.sub.add k.sub).congr (Ev.all (add_sub_add_comm ..).symm)⟩
  mul := mul

lemma den {k : ℋ (X 4 → Inp R)}
    (h : PairBd d x a (fun y => (j y).g) (fun y => (k y).g)) :
    PairBd d x a (fun y => (j y).den) (fun y => (k y).den) := by
  let L := rel R d x a
  let g := both (fun y => (j y).g) (fun y => (k y).g)
  exact mul (det.polyrel L g 0 h.proj) (adj.polyrel L g 0 h.proj _)

lemma num {k : ℋ (X 4 → Inp R)} (h : PairBd d x a j k) :
    PairBd d x a (fun y => (j y).num) (fun y => (k y).num) :=
  .pi (Inp.num.polyrel (rel R d x a) 0 (both j k) 0 h.proj)

lemma acc {k : ℋ (X 4 → Inp R)} (h : PairBd d x a j k)
    (hl : ∀ y : ℋ (X 4), d.has y → K.Lo 0 (j y).den)
    (hr : ∀ y : ℋ (X 4), d.has y → K.Lo 0 (k y).den) :
    PairBd d x a (fun y => (j y).acc) (fun y => (k y).acc) := by
  have hden := den (j := j) (k := k) (.pi (fun i => h.proj (.g i)))
  exact .pi (fun i => (hden.inv hl hr).mul (h.num.proj i))

end PairBd
end Pair

public theorem den_band (hj : d.bare.Band 0 x 0 (fun y => (j y).g)) :
    d.bare.Band 0 x 0 (fun y => (j y).den) :=
  ((PairBd.refl 0 hj).den (j := j) (k := j)).l

public theorem den_sub_band {k : ℋ (X 4 → Inp R)}
    (hj : d.bare.Band 0 x 0 (fun y => (j y).g)) (hk : d.bare.Band 0 x 0 (fun y => (k y).g))
    (h : d.Band 0 x a (fun y => (j y).g - (k y).g)) :
    d.Band 0 x a (fun y => (j y).den - (k y).den) :=
  (PairBd.den (j := j) (k := k) ⟨hj, hk, h⟩).sub

public theorem den_inv_band (hj : d.bare.Band 0 x 0 (fun y => (j y).g))
    (hl : ∀ y : ℋ (X 4), d.has y → K.Lo 0 (j y).den) :
    d.bare.Band 0 x 0 (fun y => (j y).den⁻¹) :=
  band_rec (den_band hj) hl

public theorem acc_band (hj : d.bare.Band 0 x 0 j)
    (hl : ∀ y : ℋ (X 4), d.has y → K.Lo 0 (j y).den) :
    d.bare.Band 0 x 0 (fun y => (j y).acc) :=
  ((PairBd.refl 0 hj).acc hl hl).l

public theorem acc_sub_band {k : ℋ (X 4 → Inp R)}
    (hj : d.bare.Band 0 x 0 j) (hk : d.bare.Band 0 x 0 k)
    (h : d.Band 0 x a (j - k))
    (hl : ∀ y : ℋ (X 4), d.has y → K.Lo 0 (j y).den)
    (hr : ∀ y : ℋ (X 4), d.has y → K.Lo 0 (k y).den) :
    d.Band 0 x a (fun y => (j y).acc - (k y).acc) :=
  (PairBd.acc ⟨hj, hk, h⟩ hl hr).sub

end View

/-! ## Denominator conditions -/

namespace Scale
open scoped Dominance

variable {R : Type} [RCLike R]

/-- A power-gain perturbation of the metric preserves the denominator unit
condition; also returns same gain on the denominator perturbation. -/
public theorem den_perturb {j k : ℋ (Inp R)} {a : ℝ}
    (h : K.Bd 0 j.g) (hl : K.Mag 0 j.den)
    (ha : a < 0) (hk : K.Bd a (k.g - j.g)) :
    K.Mag 0 k.den ∧ K.Bd a (k.den - j.den) := by
  have hk' : K.Bd 0 k.g :=
    ((hk.mono ha.le).add h).congr (Ev.all (sub_add_cancel ..))
  have hh := View.den_sub_band (d := .all K _) (x := 0)
    (j := fun _ => k) (k := fun _ => j) (.const hk') (.const h) (.const hk)
  have hn : ¬ K.Lo 0 (k.den - j.den) :=
    fun hz => ha.not_ge (hz.le (hh.bd.all_val 0))
  exact ⟨(hl.add hn).congr (Ev.all (add_sub_cancel ..)), hh.bd.all_val 0⟩

lemma den_eq (j : Inp ℝ) (hj : det j.g ≠ 0) :
    j.den = det j.g * (det j.g * unpack (invTen j.g) 0 0) := by
  rw [Inp.den, adj_eq (invTen_isInv hj)]
  rfl

lemma size_bd {g : ℋ (Mat 4)} (ht : Ev (Temporal g)) (h : K.Bd 0 (temporalSize g)) :
    K.Bd 0 g ∧ K.Bd 0 g.inv ∧ K.Bd 0 g.lapse := by
  have pos := ht.mono fun h => h.lapse_pos
  unfold temporalSize at h
  refine ⟨?_, ?_, ?_⟩ <;> dominance! only [h, pos]

/-- For temporal inputs of subpower temporalSize the denominator
is a subpower unit, by determinant and lapse bounds. -/
lemma den_mag_temporal {j : ℋ (Inp ℝ)}
    (ht : Ev (Temporal (unpack j.g)))
    (h : K.Bd 0 (temporalSize (unpack j.g))) :
    K.Mag 0 j.den := by
  obtain ⟨hg, hu, hL⟩ := size_bd ht h
  have hn : Ev (det j.g ≠ 0) := ht.mono fun h => h.lorentz.det
  have hd : K.Mag 0 (det j.g) := ⟨hg.det₀, hu.det_lo hn⟩
  have ha : K.Mag 0 ((Mat.inv (unpack j.g)) 0 0) := by
    refine ⟨(hu.coord 0).coord 0, ?_⟩
    have neg : Ev (0 < -(Mat.inv (unpack j.g) 0 0)) := by
      evt [ht]
      exact neg_pos.mpr ht.inv_zero_neg
    unfold Mat.lapse at hL
    dominance! only [hL, neg]
  have hm := hd.mul (hd.mul ha)
  rw [add_zero, add_zero] at hm
  refine hm.congr ?_
  evt [hn]
  rw [den_eq j hn, invTen_unpack]

/-- On a uniformly temporal metric field, the denominator is a unit
(irrespective of settings). -/
public theorem den_mag_base {g : ℋ TenF} (ht : Ev (∀ x, Temporal (tensor g x)))
    (hC : ∃ C, Ev (∀ x, temporalSize (tensor g x) ≤ C))
    (s : ℋ Frozen) (x : ℋ (X 4)) :
    K.Mag 0 (s.input g x).den :=
  den_mag_temporal (ht.mono fun h => h x)
    (Scale.Bd.zero_iff.mpr (.of_temporalSize_le (hC.choose_spec.mono fun h => h x)))

end Scale

namespace ER.Inp

public theorem real_inverse {j : Inp ℝ} (h : j.den ≠ 0) :
    IsInv j.g j.u ∧ unpack j.u 0 0 * j.r = 1 := by
  have hd : det j.g ≠ 0 := left_ne_zero_of_mul h
  rw [Scale.den_eq _ hd] at h
  exact ⟨invTen_isInv hd,
    mul_inv_cancel₀ (right_ne_zero_of_mul (right_ne_zero_of_mul h))⟩

public theorem real_acc_of_den {j : Inp ℝ} (h : j.den ≠ 0) :
    j.acc = j.F j.u j.r := by
  obtain ⟨hu, hr⟩ := Inp.real_inverse h
  exact j.acc_eq_F h hu hr

end ER.Inp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
