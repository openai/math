module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Embed
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-!
# Length and grading

Length is additive over the grading slices; grading along a chain preserves it.
Likewise any additive charge. The concrete realization of abstract grading
is a unit-scale embedding.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Fil
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set

variable {C : Sheet} {γ : Type} [Finite γ] {f : C.Fil γ} {U V : C.Cut}

namespace Valid
variable (hf : f.Valid) (q : C.Charge)
include hf

theorem charge_pull (i : γ) (V : C.Cut) :
    q (f.pull i V) - q (f.lo i) = q ((f.stack.pr i).map V) :=
  sub_eq_iff_eq_add.mpr ((hf.cell i).charge_pull q (hf.proj_le V i))

theorem charge_split [Fintype γ] (hv : f.stack.Split V) :
    q V = ∑ i, (q (f.pull i V) - q (f.lo i)) := by
  simp only [hf.charge_pull]
  exact (congrArg q hv.box_eq.symm).trans (f.stack.charge_box q (f.proj_le V))

theorem charge_push (i : γ) (U : C.Cut) :
    q ((f.cell i).push U) = q (U ⊓ f.hi i) - q (U ⊓ f.lo i) := by
  rw [← (hf.cell i).push_inf_hi U, (hf.cell i).charge_push q inf_le_right,
      Charge.gap, inf_assoc, inf_eq_right.mpr (f.lo_le_hi i)]

theorem charge_cut_sum [Fintype γ] (U : C.Cut) :
    q (f.cut U) = ∑ i, (q (U ⊓ f.hi i) - q (U ⊓ f.lo i)) := by
  rw [cut, Stack.charge_box _ q (hf.push_le U)]
  simp only [hf.charge_push]

variable [C.Length]

theorem len_pull (i : γ) (V : C.Cut) :
    len (f.pull i V) - len (f.lo i) = len ((f.stack.pr i).map V) :=
  hf.charge_pull (Length.charge C) i V

theorem len_split [Fintype γ] (hv : f.stack.Split V) :
    len V = ∑ i, (len (f.pull i V) - len (f.lo i)) :=
  hf.charge_split (Length.charge C) hv

theorem len_split_sub [Fintype γ] (hu : f.stack.Split U) (hv : f.stack.Split V) :
    len V - len U = ∑ i, (len (f.pull i V) - len (f.pull i U)) := by
  rw [hf.len_split hu, hf.len_split hv, ← Finset.sum_sub_distrib]
  simp only [sub_sub_sub_cancel_right]

theorem len_push (i : γ) (U : C.Cut) :
    len ((f.cell i).push U) = len (U ⊓ f.hi i) - len (U ⊓ f.lo i) :=
  hf.charge_push (Length.charge C) i U

theorem len_cut_sum [Fintype γ] (U : C.Cut) :
    len (f.cut U) = ∑ i, (len (U ⊓ f.hi i) - len (U ⊓ f.lo i)) :=
  hf.charge_cut_sum (Length.charge C) U

end Valid

namespace Chain
variable [LinearOrder γ] (hf : f.Chain) (q : C.Charge)
include hf

theorem charge_cut' (U : C.Cut) : q (f.cut U) = q (U ⊓ f.base.full) := by
  let := Fintype.ofFinite γ
  rw [hf.charge_cut_sum]
  simpa only [inf_bot_eq, Charge.zero, sub_zero] using hf.telesc (q <| U ⊓ ·)

theorem charge_cut (hu : U ≤ f.base.full) : q (f.cut U) = q U := by
  rw [hf.charge_cut', inf_eq_left.mpr hu]

theorem charge_gr : q.obj f.gr = q.obj f.base := by
  rw [Charge.obj, Charge.obj, ← hf.cut_full, hf.charge_cut q le_rfl]

variable [C.Length]

theorem len_cut (hu : U ≤ f.base.full) : len (f.cut U) = len U :=
  hf.charge_cut (Length.charge C) hu

theorem len_gr : len f.gr.full = len f.base.full := hf.charge_gr (Length.charge C)

theorem rk_gr : f.gr.rk = f.base.rk := hf.len_gr

variable [C.Complete]

theorem len_embed (W : hf.fchain.Gr) : len (hf.embed W) = len W := by
  let : Fintype γ := hf.fchain.finite
  change len (hf.embed W).val = _
  rw [hf.len_split (hf.split_embed W), WProd.len_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf.pull_embed]
  exact (one_mul _).symm

theorem embed_embed : Embed 1 hf.embed where
  nonneg := zero_le_one
  top := hf.embed_top
  mono := hf.embed_mono
  len_eq W := by rw [hf.len_embed, one_mul]
  inf := hf.embed_inf

theorem len_pullGr (hv : f.stack.Split V) : len (hf.pullGr V) = len V := by
  rw [← hf.len_embed]
  change len (hf.embed _).val = len V
  rw [hf.embed_pullGr_of_split hv]

end Chain

@[expose] def cutIic (f : C.Fil γ) (U : Iic f.base.full) : Iic f.gr.full :=
  ⟨f.cut U, f.cut_le _⟩

theorem Chain.grade_cutIic [LinearOrder γ] [C.Length] [C.Complete] (hf : f.Chain) :
    Grade 1 f.cutIic where
  nonneg := zero_le_one
  top := Subtype.ext hf.cut_full
  mono _ _ h := f.cut_mono h
  len_eq U := (hf.len_cut U.property).trans (one_mul _).symm

end OAI.NumberTheory.BSD.RADCOM.Sheet.Fil
