module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Crop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ReadsPull.PullGood
public import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.LMS.AggregateRestrictSlot

import OAI.NumberTheory.Langlands.BTMetric

/-!
# Caps evaluated via shear
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate
open Arith Jensen

variable {R : Arith} [R.Complete] [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}]
  {X : Row R.B} (c : First.Crop X) {v : R.Place} (e : v.Eval)

omit [LMS.RevalueAPI] in
theorem cropReads : Place.ReadsPull (A := c.row) (B := X) c.i (v.pull c.sat) :=
  ⟨v.continuous_pull c.sat, v.pull_grow c.sat⟩

def cropPull (x : e.system X) : e.system c.row :=
  ((cropReads c).exists_slot_hom e.hom e.denseRange_hom x).choose

theorem cropPull_slot (x : e.system X) :
    LMS.RestrictSlot (c.row.bdl_same X)
      (.symm (.shear (c.row.bdl_same X) c.i)) x (cropPull c e x) :=
  ((cropReads c).exists_slot_hom e.hom e.denseRange_hom x).choose_spec

def cropCap (x : e.system X) (t : ℝ) : e.system c.out :=
  e.system.mul (shift 0 t ⊓ cropPull c e x) 0

theorem cropCap_cont : Continuous (fun z : e.system X × ℝ => cropCap c e z.1 z.2) := by
  have h := (LMS.RestrictSlot.lipschitz (cropPull_slot c e)).continuous
  exact (e.system.continuous_mul ..).comp
    ((BTMetric.lipschitz_inf.continuous.comp
      ((BTMetric.continuous_shift.comp (continuous_const.prodMk continuous_snd)).prodMk
        (h.comp continuous_fst))).prodMk continuous_const)

theorem cropCap_signed
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    {U : Set (BLine K)} {g} {y : K → e.system X} {t : K → ℝ}
    (hy : SignedOn e.system U g .neg y) (ht : BLine.HarmOn U t) :
    SignedOn e.system U g .neg (fun z => cropCap c e (y z) (t z)) := by
  have h : SignedOn e.system U g .neg (fun z =>
      e.system.sum (c.row.bdl_same X) (shift 0 (t z) ⊓ cropPull c e (y z)) (y z)) := by
    simp only [fun z => cropPull_slot c e (y z) (shift 0 (t z))]
    have s := ((SignedOn.const 0).shift ht).sum (c.row.bdl_same X) hy
    exact s.inf (s.act _)
  exact h.of_sum.1.mul (SignedOn.const (0 : e.system c.tensor))

variable [LMS.HaveSections.{0,0}] {x : v.system X}

theorem cap_good (hx : v.sections.Good x) (t) :
    v.sections.Good (c.cap v x t) :=
  (((cropReads c).good hx).mul (v.sections.good_zero c.tensor)).inf
    ((v.sections.good_zero _).shift t)

theorem cap_rep (hx : v.sections.Good x) (t) :
    v.sections.rep (c.cap v x t) e = cropCap c e (v.sections.rep x e) t := by
  have hg := (cropReads c).good hx
  have gz := v.sections.good_zero c.tensor
  have hs := v.sections.good_zero c.out
  have pull := v.sections.rep_slot_exact hx hg e ((cropReads c).slot x) (cropPull_slot c e _)
  rw [First.Crop.cap, First.Crop.localize, (hg.mul gz).rep_inf (hs.shift t),
    hg.rep_mul gz, hs.rep_shift, pull, v.sections.rep_zero_exact,
    v.sections.rep_zero_exact, cropCap, LMS.mul_inf_left, LMS.shift_mul, inf_comm]
  simp

end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
