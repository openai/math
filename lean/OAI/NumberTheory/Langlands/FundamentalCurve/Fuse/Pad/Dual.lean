module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Exhaust
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.OpenBar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
# Swap warp through dual profile
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {A B : Tape P L} {D E : Box L}

open Jet

namespace Pad

variable [Ambient R] (ha : Pad A)
include ha
variable (hb : Pad B)
include hb
local notation:max "Sh" => sheet A B
local notation:max "Q₀" => Q A B D
local notation:max "ep" => q A B D
local notation:max "J" => wall A B D
local notation:max "r₀" => m B D


omit hb in
private lemma ker_open (hu : 0 ≤ u) (D : Box L) :
    (jetSource (tag A)).ker u (D.openBar .univ) = (A.evG D u).ker := by
  rw [← ha.ker hu]
  exact (ha.setup.label.kernel_laws ha.valid hu).of_ae_eq (D.openBar_ae_eq .univ)

omit ha hb in
private lemma dual_le (h : DualLe D E) :
    (D.openBar (G := Unit) .univ).dual ≤ E.profile := by
  suffices ∀ x : TimeGroup Unit, (D.openBar .univ).dual x⁻¹ ≤ E.profile x⁻¹ from
    fun x => inv_inv x ▸ this (x⁻¹)
  intro x
  rw [Profile.dual_apply_inv, Box.coe_openBar, Box.interiorBar, Set.indicator]
  split
  · rename_i hx
    obtain ⟨⟨hl,hu⟩,_⟩ := hx
    have hi : (x⁻¹).1.toAdd ∈ E.band.region :=
      ⟨h.lo.trans_lt (neg_lt_neg hu),(neg_lt_neg hl).le.trans h.hi⟩
    rw [Box.profile_apply,ite_eq_left hi,mul_comm]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.le) D.pos.le).trans h.age
  · rw [mul_zero]
    exact E.profile.nonneg _


lemma swap_warp [KernelAPI] (h : DualLe D E) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (tBraid ..).hom.push (warp B A E v u) ≤ warp A B D u v := by
  have eq := (hb.setup.good.pair ha.setup.good).diagonal_dual hv hu (D.openBar_lsc .univ isOpen_univ)
  unfold KernelSource.diagonal at eq
  rw [hb.ker_open hv] at eq
  unfold warp
  rw [Mor.push_le_iff,eq,← Mor.seq_pull,tSymmetry,Mor.aid_pull,← ha.ker hu E]
  exact hb.sections.sections_mono hv (ha.sections.core_ker hu _) (ha.sections.core_ker hu _)
    ((ha.setup.label.kernel_laws ha.valid hu).anti (dual_le h))

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
