module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Premium

/-!
Safety valves for imposing penalties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Run

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {m n : ℕ} (x : Run r t a c m n)

def valve (i : I) (d : Plane × ℝ) : Offer c.s p N L :=
  Offer.step c.frame (a.site d.1) (x.G i) (t.degree i * d.2) (step m)

private lemma affine (i d) :
    Offer.affine a (power c.frame (step m) (x.G i))
      ((step m : ℝ) * t.degree i)⁻¹ d = x.valve i d := by
  refine Offer.ext rfl ?_ rfl
  simp only [valve,Offer.step_score,div_inv_eq_mul]
  ring

/-- Safety-valve offers. -/
def relief (top low : I → ℝ) : I × Option W → Offer c.s p N L
  | (i,none) => x.valve i (0, top i)
  | (i,some w) => x.valve i (r.w w, low i)

variable [IncrementAPI]
variable {top low : I → ℝ} {φ : I → ℕ → ℝ} {B : I → ℝ}
variable (res : r.Reserve t top low) (mono : ∀ i, Monotone (φ i))
variable (loss : r.Loss t a c top low m φ B)
include res mono loss

private lemma penalty_one {K : Kit c.s p N L} (h : K.Good)
    (hs : Set.range (x.relief top low) ⊆ K.stock) {T} (ht : Stamp.Legal T K.osc)
    (i : I) :
    bill c (K.add {x.special i}) T ≤
      (⨆ k, bill c K ((x.chip φ (.inl i) k).pair T)).shift (B i) := by
  let b := ((step m : ℝ) * t.degree i)⁻¹
  have hb : 0 < b :=
    inv_pos.mpr (mul_pos (by exact_mod_cast (show 0 < step m from fine_pos _))
      (Nat.cast_pos.mpr (x.ht.pos i)))
  have hp := IncrementAPI.penalty (c := c) (P := 1) (K := K)
    a (power c.frame (step m) (x.G i)) hb (0,top i)
    (fun w => (r.w w, low i)) (r.point, r.h i)
    (fun _ => res.lt i) (res.head_lt i)
    (by dsimp only [b]; rw [x.affine]; exact .of_mem h (hs ⟨(i,none),rfl⟩))
    (fun w => by dsimp only [b]; rw [x.affine]; exact .of_mem h (hs ⟨(i,some w),rfl⟩))
    ht (mono i) (B i) (loss i)
  have hv : x.valve i (r.point, r.h i) = x.special i := rfl
  simp only [b,x.affine,hv,total_one_bg] at hp
  refine hp.trans (Probe.shift_mono (iSup_le fun k => le_iSup_of_le (k,0) ?_) le_rfl)
  rw [x.chip_special]

private lemma item (i : I) :
    Invoice.Item False c (x.base.add (Set.range (x.relief top low))) {x.special i}
      (x.chip φ (.inl i)) (B i) where
  legal := Kit.legal_singleton.mpr (x.special_legal _ (Set.mem_range_self i))
  stamp _ := x.legal_chip φ _ _
  bound h _ ht := Invoice.inexact_of (penalty_one x res mono loss h
    (Set.subset_union_right.trans Set.subset_union_left) ht i)


variable [Process] [Helpers]

lemma penalty {b : ℝ} (hc : Charge c 1 x.base (Set.range (x.relief top low)) b) :
    bill c x.kit .one ≤ (x.premium φ).shift (↑(b + ∑ i, B i)) := by
  have h := (Invoice.bound hc.target (item x res mono loss)).1
  rw [Set.iUnion_singleton_eq_range, Kit.add_add, Set.union_comm,
      ← Kit.add_add,x.base_special] at h
  refine bill_add.trans (h.trans ?_)
  rw [EReal.coe_add, ← Probe.shift_shift]
  refine Probe.shift_mono (iSup_le fun g => ?_) le_rfl
  have hh := hc.local_bound (T := x.hats φ g) (x.legal_hats φ g)
  simp only [total_one_bg] at hh
  exact hh.trans (Probe.shift_mono (le_iSup (fun k => bill c x.base (x.hats φ k)) g) le_rfl)

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
