module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Frozen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Hardy

/-!
# Capping a vertical axis in band and age

Avoid taking an ambient subobject. Retain the whole ambient,
clamp frequencies outside the band into it, and make age
prefixes stop at our cap and omit everything outside the band.
This gives an axis system meeting the same axioms.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter ArithmeticIntersections.Toric

open ArithmeticIntersections Audit MDS

section
variable {C : Ac} [Abel C] {X : C}

structure Truncate (b : BaseGeo X) where
  i : Strip
  band : i ≤ b.freq
  wide : i.lo < i.hi
  H : ℝ
  nn : 0 ≤ H

namespace Truncate
variable {b : BaseGeo X} (r : Truncate b)

/-- Native age uncharging at upper frequency and capping. -/
def native (u : ℝ) := min (u/r.i.hi) r.H

lemma pos : 0 < r.i.hi := b.pos_hi r.band

lemma time_mono : Monotone r.native :=
  fun _ _ k => min_le_min (div_le_div_of_nonneg_right k r.pos.le) le_rfl

lemma time_nn {u} (h : 0 ≤ u) : 0 ≤ r.native u :=
  le_min (div_nonneg h r.pos.le) r.nn

lemma time_zero : r.native 0 = 0 := by simp [native,r.nn]

lemma span {v u} (h : v ≤ u) : r.native u - r.native v ≤ (u-v)/r.i.hi := by
  rw [native,native]
  rcases le_total (v/r.i.hi) r.H with l|l
  · rw [min_eq_left l,sub_div]
    exact sub_le_sub_right (min_le_left ..) _
  · rw [min_eq_right l]
    exact (sub_nonpos.mpr (min_le_right ..)).trans (div_nonneg (sub_nonneg.mpr h) r.pos.le)

lemma native_charge {u} (h : u ≤ r.H) : r.native (r.i.hi*u) = u := by
  rw [native,mul_div_cancel_left₀ _ r.pos.ne',min_eq_left h]

lemma charge_le (u) : r.i.hi * r.native u ≤ u :=
  (le_div_iff₀' r.pos).mp (min_le_left ..)

def endpoint (x : ℝ) :=
  if x ≤ r.i.lo then b.freq.lo else if r.i.hi ≤ x then b.freq.hi else x

lemma monotone : Monotone r.endpoint := by
  intro x y k
  unfold endpoint
  split_ifs <;> linarith [r.band.1,r.band.2,b.freq.ok]

def geo : BaseGeo X where
  age u := b.box r.i (r.native u)
  mono _ _ k := b.box_mono le_rfl (r.time_mono k)
  freq := r.i
  positive := b.positive.trans_le r.band.1
  band := {
    pre := b.band.pre ∘ r.endpoint
    mono := b.band.mono.comp r.monotone
    bot := by simp [endpoint]
    top := by
      change b.band.pre (r.endpoint r.i.hi) = ⊤
      rw [endpoint, ite_eq_right r.wide.not_ge, ite_eq_left le_rfl, b.band.top]
  }
  keeps _ _ := b.keeps_box ..

lemma pre (x) {U} (sub : U ≤ (b.band.bin r.i).lit) :
    U ⊓ (r.geo.band.pre x).lit = U ⊓ (b.band.pre x).lit ∧
    U ⊓ (r.geo.band.pre x).dim = U ⊓ (b.band.pre x).dim := by
  change U ⊓ (b.band.pre (r.endpoint x)).lit = _ ∧ U ⊓ (b.band.pre (r.endpoint x)).dim = _
  unfold endpoint
  split_ifs with l h
  · have lo : U ≤ (b.band.pre x).dim :=
      (sub.trans inf_le_right).trans (b.band.mono l).2
    have e : Disjoint U (b.band.pre x).lit := (b.band.pre x).split.disjoint.symm.mono_left lo
    simp [e.eq_bot,lo]

  · have hi : U ≤ (b.band.pre x).lit :=
      (sub.trans inf_le_left).trans (b.band.mono h).1
    have e : Disjoint U (b.band.pre x).dim := (b.band.pre x).split.disjoint.mono_left hi
    simp [e.eq_bot,hi]
  · exact ⟨rfl,rfl⟩

lemma room {j} (hj : j ≤ r.i) (u) :
    r.geo.room j u = b.room j (b.L*r.native u) := by
  let U := r.geo.age u
  have sub : U ≤ (b.band.bin r.i).lit := inf_le_right
  rw [BaseGeo.room,Line.bin_lit,←inf_assoc,(r.pre _ sub).1,
    (r.pre _ (inf_le_left.trans sub)).2, inf_assoc, ←Line.bin_lit]
  change b.age _ ⊓ (b.band.bin r.i).lit ⊓ (b.band.bin j).lit = _
  rw [inf_assoc,inf_eq_right.mpr (b.band.bin_mono hj).1]
  rfl

variable [Measured C] [LengthComplete C] {a : MDS X}

lemma fit (k : a.Fit b) : a.Fit r.geo where
  age _ := k.box ..
  band _ := k.band _

lemma ray {j} (hj : j ≤ r.i) (u P y) :
    a.ray r.geo j u P y = a.ray b j (b.L*r.native u) P y := by
  rw [MDS.ray,r.room hj]
  rfl

end Truncate
end

namespace Truncate
variable {B : Base} [Arith.Coherent B.R] {A : B.R.Bundle}
  {b : BaseGeo A.gen} (r : Truncate b) {a : MDS A.gen} {F : LField}

lemma firm (k : Firm A a b F) : Firm A a r.geo F where
  pkt := k.pkt
  age _ := (k.age _).inf (k.bin _)
  bin j := k.bin ⟨_,_, r.monotone j.ok⟩
  quoted hj hu hy := by
    simp only [r.ray hj]
    exact k.quoted (hj.trans r.band) (mul_nonneg b.pos.le (r.time_nn hu)) hy

lemma slab {v : FinPlace F} {π} (k : Slab A a b v π) : Slab A a r.geo v π where
  clear := k.clear
  zero := by simp [geo,BaseGeo.box,r.time_zero,k.zero]
  nonneg := k.nonneg
  fee := k.fee
  through := by
    intro P Q o p c j u t hj ht tu l d y y' ld low
    rw [r.room hj,r.ray hj]
    have hj' := hj.trans r.band
    refine k.through o p c hj' (mul_nonneg b.pos.le (r.time_nn ht))
      (mul_le_mul_of_nonneg_left (r.time_mono tu) b.pos.le) ld ?_
    rw [←mul_sub,mul_div_cancel_left₀ _ b.pos.ne']
    exact low.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (r.span tu) k.nonneg))
      (b.positive.le.trans hj'.1))


lemma hardy (k : Hardy A a b) : Hardy A a r.geo where
  fit := r.fit k.fit
  field := k.field.mono fun _ g => ⟨r.firm g.1, g.2.mono fun _ e => e.imp fun _ => r.slab⟩

end Truncate

lemma MDS.Hardy.zero {B : Base} [Arith.Coherent B.R] {A : B.R.Bundle}
    {b : BaseGeo A.gen} {a : MDS A.gen} (k : Hardy A a b) : b.age 0 = ⊥ := by
  obtain ⟨_,_,g⟩ := k.field.exists
  obtain ⟨_,_,h⟩ := g.exists
  exact h.zero

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
