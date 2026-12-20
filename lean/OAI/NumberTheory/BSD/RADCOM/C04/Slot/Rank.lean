module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Total

/-!
# Ranks and tape radix embedding
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

open Ob Arr

variable {W : Coh} {P : GoodSet}

theorem mult_nonneg (X : W.C.Radial) : 0 ≤ X.mult :=
  W.r_nonneg _

theorem ρ_nonneg (F : W.C.RF) : 0 ≤ F.ρ :=
  F.tape.mult_nonneg

@[simp] theorem mult_zero : (0 : W.C.Radial).mult = 0 :=
  W.r_zero

@[simp] theorem ρ_zero : (0 : W.C.RF).ρ = 0 :=
  mult_zero

private theorem table_eq_zero {C : Sheet} {N} {X : C.Table N} (hx : X.Valid)
    (h : ∀ i, X.obj i = 0) : X = 0 := by
  refine ext_obj h (fun e ↦ ?_)
  apply Arr.ext ((hx.src e).trans (h _)) ((hx.tgt e).trans (h _))
  intro x
  have aux (f : C.Arr) (hf : f.tgt = 0) : f x = 0 := by
    simpa [hf] using f.apply_mem x
  rw [aux _ ((hx.tgt e).trans (h _)), aux _ rfl]

namespace IsTape

variable {X : W.C.Radial} (h : X.IsTape P)
include h

theorem obj_full_nonpos {w : ℝ} (hw : w ≤ 0) : (X.obj w).full = ⊥ :=
  (h.bundle w).full_eq_bot (by rw [Coh.Tor, h.rank, max_eq_right hw, mul_zero])

theorem obj_nonpos [W.Strict] {w : ℝ} (hw : w ≤ 0) : X.obj w = 0 :=
  StrictZero.eq_zero _ (h.obj_full_nonpos hw)

theorem mult_eq_zero_iff [W.Strict] : X.mult = 0 ↔ X = 0 :=
  ⟨fun e ↦ table_eq_zero h.valid fun i ↦
    (h.bundle i).eq_zero (by rw [Coh.Tor, h.rank, e, zero_mul]),
   fun e ↦ by rw [e, mult_zero]⟩

theorem retract_rad {p : Nat.Primes} (hp : p ∈ P) {u v : ℝ} (hu : u ≤ v) :
    ∃ g, (g :ₒ X.obj v ⟶ X.obj u) ∧ g ⊚ X.rad p u v = (X.obj u).id := by
  rcases le_total u 0 with hu' | hu'
  · refine ⟨(X.obj v).zero (X.obj u), by wt, ?_⟩
    apply Arr.ext (by wt) (by wt)
    intro x
    rw [zero_comp]
    have := (X.obj u).id_mem x
    rwa [h.obj_full_nonpos hu', Cut.mem_bot, eq_comm] at this
  · obtain ⟨q,hq,ne⟩ := P.exists_mem_ne p
    obtain ⟨z,hz,rfl⟩ : ∃ z ≥ 0, v = u+z :=
      ⟨v-u, sub_nonneg.mpr hu, by ring⟩
    let a := X.rad p u (u+z)
    let b := X.rad q z (u+z)
    have iso : (a.copair b).Iso := h.two hp hq ne.symm hu' hz
    refine ⟨(X.obj u).fst (X.obj z) ⊚ (a.copair b).inv, ?_, ?_⟩
    · unfold a b; wt
    · have e : a.copair b ⊚ (X.obj u).inl (X.obj z) = X.rad p u (u+z) :=
        copair_inl (h.valid.rad ..).src (h.valid.rad ..).src
      rw [← e, comp_assoc, ← comp_assoc (a.copair b).inv, iso.inv_comp,
        id_comp (by unfold a b; wt), fst_inl]

theorem mono_rad {p : Nat.Primes} (hp : p ∈ P) {u v : ℝ} (hu : u ≤ v) :
    (X.rad p u v).Mono := by
  obtain ⟨g,_,e⟩ := h.retract_rad hp hu
  exact mono_of_left_inv (g := g) (by rw [e, (h.valid.rad ..).src])

theorem mono_arr_rad {D : Sheet} (φ : W.C.Map D) [φ.Total]
    {p : Nat.Primes} (hp : p ∈ P) {u v : ℝ} (hu : u ≤ v) :
    (φ.arr (X.rad p u v)).Mono := by
  obtain ⟨g,hg,e⟩ := h.retract_rad hp hu
  apply mono_of_left_inv (g := φ.arr g)
  rwₒ [← φ.arr_comp, e, φ.arr_id, φ.src_arr, (h.valid.rad ..).src]

end IsTape

variable {F : W.C.RF}

namespace BaseRF
variable [W.Here] (h : F.BaseRF P)
include h

theorem ρ_eq_zero_iff : F.ρ = 0 ↔ F = 0 :=
  ⟨fun e ↦ table_eq_zero h.valid fun i ↦
    (h.bundle i).eq_zero (by rw [Coh.Tor, h.rank, e, zero_mul]),
   fun e ↦ by rw [e, ρ_zero]⟩

theorem S_zero {B : Box} (hB : B.h = 0) (w : ℝ) : F.S B w = 0 :=
  (h.bundle_S B w).eq_zero (by rw [Coh.Tor, h.rank_S, Box.mass, hB, zero_mul, mul_zero])

theorem bundle_slots {ι : Type*} [Finite ι] (A : ι → Box) (w : ℝ) :
    W.Bundle (F.slots A w).total :=
  (W.bundle_stack_iff _).mpr fun _ ↦ h.bundle_S _ _

theorem rank_slots {ι : Type*} [Fintype ι] (A : ι → Box) (w : ℝ) :
    W.r (F.slots A w).total = F.ρ * ∑ i, (A i).mass := by
  rw [W.r_stack, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ h.rank_S _ _

end BaseRF

theorem Bound.mono {K K' : ℝ} (h : F.Bound K) (hle : K ≤ K') : F.Bound K' := by
  intro B w
  exact (h B w).trans (mul_le_mul_of_nonneg_left
    (by gcongr; exact B.allowance_nonneg)
    (mul_nonneg F.ρ_nonneg B.vol_nonneg))

theorem WeakRF.bound_pos [W.Here] (h : F.WeakRF P) : ∃ K > 0, F.Bound K :=
  let ⟨K,hK⟩ := h.bound
  ⟨max K 1, zero_lt_one.trans_le (le_max_right ..), hK.mono (le_max_left ..)⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
