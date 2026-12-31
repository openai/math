module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Page
import OAI.NumberTheory.Langlands.Digit.DABasic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Slot coordinates after base change.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit BLine

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p

open TensorProduct

namespace Rack

open ArithmeticGeometry.Langlands

variable (R : Rack p) {S : Type} [CommRing S] [Algebra (AinfC p) S]

def slotProj (i : R.index) : DA p R.label →ₗ[A] DA p (R.slot i) :=
  DA.map p (Pi.evalAddMonoidHom _ i)

def slotIncl (i : R.index) : DA p (R.slot i) →ₗ[A] DA p R.label :=
  DA.map p (AddMonoidHom.single _ i)

lemma resolution [Fintype R.index] (x : DA p R.label) :
    ∑ i, R.slotIncl i (R.slotProj i x) = x := by
  apply DA.inc_injective
  simp_rw [map_sum, slotIncl, slotProj, ← DA.loc_inc]
  exact DA.loc_sum_single _

lemma tensor_resolution [Fintype R.index] (x : S ⊗[A] DA p R.label) :
    ∑ i, (R.slotIncl i).baseChange S ((R.slotProj i).baseChange S x) = x := by
  induction x with
  | add _ _ ih jk => simp only [map_add, Finset.sum_add_distrib, ih, jk]
  | tmul => simp_rw [LinearMap.baseChange_tmul, ← tmul_sum, resolution]

abbrev stool (d : R.index → ℝ) : Submodule A (DA p R.label) :=
  (R.box d).comap (inc p _)

variable (d : R.index → ℝ) (q : R.index → ℚ)
variable (hq : ∀ i, 0 ≤ q i) (hd : ∀ i, d i = q i * logP p)
include hq hd

lemma mem_stool (x : DA p R.label) :
    x ∈ R.stool d ↔ ∀ i, ∃ y, boxBracket p (q i) • y = R.slotProj i x := by
  rw [stool, Submodule.mem_comap, box, mem_dPi]
  apply forall_congr'
  intro i
  rw [DA.loc_inc, hd, shift_q]
  exact DA.inc_mem_qshift p (hq i) _

lemma incl_stool (i : R.index) (x : DA p (R.slot i)) :
    R.slotIncl i (boxBracket p (q i) • x) ∈ R.stool d := by
  rw [stool, Submodule.mem_comap, box, slotIncl, ← DA.loc_inc]
  apply single_mem_dPi
  rw [hd, shift_q, DA.inc_mem_qshift p (hq i)]
  exact ⟨_,rfl⟩

lemma mk_iff (x : S ⊗[A] DA p R.label) :
    (R.stool d).mkQ.baseChange S x = 0 ↔
    ∀ i, ∃ y, boxBracket p (q i) • y = (R.slotProj i).baseChange S x := by
  let := Fintype.ofFinite R.index
  constructor
  · intro hx i
    have ex : Function.Exact ((R.stool d).subtype.baseChange S) ((R.stool d).mkQ.baseChange S) :=
      lTensor_exact S (LinearMap.exact_iff.mpr (by simp)) (R.stool d).mkQ_surjective
    obtain ⟨y,rfl⟩ := (ex x).mp hx
    clear hx
    induction y with
    | add _ _ ih jk =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,hv⟩ := jk
      exact ⟨u+v, by rw [smul_add, hu, hv, map_add, map_add]⟩
    | tmul b m =>
      obtain ⟨u,hu⟩ := (R.mem_stool d q hq hd _).mp m.property i
      refine ⟨b ⊗ₜ[A] u, ?_⟩
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← tmul_smul, hu]
      rfl
  · intro hx
    rw [← R.tensor_resolution x, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨u,hu⟩ := hx i
    rw [← hu]
    clear hu
    induction u with
    | add _ _ ih jk => rw [smul_add, map_add, map_add, ih, jk, add_zero]
    | tmul b m =>
      rw [← tmul_smul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      have h : (R.stool d).mkQ (R.slotIncl i (boxBracket p (q i) • m)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (R.incl_stool d q hq hd i m)
      rw [h, tmul_zero]
