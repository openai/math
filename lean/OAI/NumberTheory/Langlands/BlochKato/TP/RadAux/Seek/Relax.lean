module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Sound
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.StripSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relaxing a cone towards a nominal budget
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace RadAux.Seek

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

variable {X : Shape B S} (h : X.Sound E)
variable {I : Band} {J : Band}

variable {a b : U} {s : S} {t u : ℝ}

def box (X : Shape B S) (a b : U) (s : S) (I : Band) (t : ℝ) :=
  X.strip I a (t • (b-a)⁺) s (-(t • s⁺))

omit [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S] in
theorem zero : box X a b s I 0 = X.cone I a s := by
  rw [box, zero_smul, zero_smul, neg_zero, Shape.strip_zero]

include h

theorem mono (hi : I ≤ J) (ht : t ≤ u) :
    box X a b s I t ≤ box X a b s J u :=
  h.family_mono hi (fun _ _ => add_le_add le_rfl (smul_le_smul_of_nonneg_right ht
    (posPart_nonneg _))) (fun _ _ => add_le_add le_rfl (neg_le_neg
    (smul_le_smul_of_nonneg_right ht (posPart_nonneg _))))

theorem closed {x : R} (hx : ∀ ε : ℝ, 0 < ε → x ∈ box X a b s I ε) :
    x ∈ X.cone I a s := by
  rw [← Shape.strip_zero]
  apply strip_closed h _ _ _ _ (posPart_nonneg (b-a)) (posPart_nonneg s)
  simpa only [zero_add, zero_sub, box]

theorem low (hi : I ≤ J) (ht : I.hi ≤ t) :
    B.ray I b ≤ box X a b s J t := by
  have c : X.cone I b 0 = B.ray I b := h.cone_nonpos le_rfl ..
  rw [← c]
  refine h.family_mono hi ?_ ?_
  · intro r hr
    rw [add_comm, ← sub_le_iff_le_add, ← smul_sub]
    exact (smul_le_smul_of_nonneg_left (le_posPart _) (I.lo_nonneg.trans hr.1)).trans
      (smul_le_smul_of_nonneg_right (hr.2.trans ht) (posPart_nonneg _))
  · intro r hr
    rw [smul_zero, ← sub_eq_add_neg, sub_nonpos]
    exact (smul_le_smul_of_nonneg_left (le_posPart _) (I.lo_nonneg.trans hr.1)).trans
      (smul_le_smul_of_nonneg_right (hr.2.trans ht) (posPart_nonneg _))

variable {x y : R}

theorem slice (hx : x ∈ box X a b s I t) (J : Band) :
    B.slice J x ∈ box X a b s J t :=
  h.slice_mem_family _ hx

theorem mul (hx : x ∈ box X a b s I t) (hy : y ∈ box X a b s J u)
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    x*y ∈ box X a b s (I+J) (t+u) := by
  rw [box, add_smul, add_smul, neg_add]
  exact h.mul_mem_strip
    (.inr (neg_nonpos.mpr (smul_nonneg ht (posPart_nonneg _))))
    (.inr (neg_nonpos.mpr (smul_nonneg hu (posPart_nonneg _)))) hx hy

theorem middle_square (hx : x ∈ box X a b s .unit t)
    (hy : y ∈ box X a b s .unit u) (hu : 0 ≤ u) (hut : u ≤ t)
    (he : B.slice .unit (x*x) = x)
    (hz : x-y ∈ B.part I) (hi : I+I ≤ Band.unit) :
    (x-y)^2 ∈ box X a b s (I+I) (t+u) := by
  have e : B.slice (I+I) (x*x) = B.slice (I+I) x := by
    rw [← B.slice_slice_left hi, he]
  rw [sq, ← B.mem_part.mp (B.mul_mem_part hz hz),
    show (x-y)*(x-y) = x*x - x*y - x*y + y*y by ring,
    map_add, map_sub, map_sub, e]
  have ht := hu.trans hut
  have r := slice h (mul h hx hy ht hu) (I+I)
  exact add_mem (sub_mem (sub_mem
      (mono h le_rfl (le_add_of_nonneg_right hu) (slice h hx _)) r) r)
    (slice h (mul h (mono h le_rfl hut hy) hy ht hu) _)

end RadAux.Seek
end OAI.NumberTheory.Langlands.BlochKato.TP
