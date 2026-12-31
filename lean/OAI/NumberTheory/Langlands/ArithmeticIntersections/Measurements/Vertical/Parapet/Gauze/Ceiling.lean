module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Strict
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Postage

/-!
Sliding within a support ceiling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open Oscillator OC Literal Filter
open scoped NNRat
variable {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]
variable [Finite L] [Finite L']


open Assembly Model _root_.MeasureTheory
open scoped RealInnerProductSpace

variable {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {X Y Z : Raw p Ls}
variable {z ℓ q : Plane} {c b d R : ℝ}

def Ceiling (M : Model D.rawData) (a : Apt N) (w : World D) (X : Raw p Ls) (ℓ : Plane) (c : ℝ) :
    Prop :=
  ∀ᶠ q in field, level a (M.val w 0 X) q ≠ ⊤ → ⟪ℓ,q⟫ ≤ c

variable [Engine] [Nontrivial N] [Good M]

lemma Ceiling.extend (h : Ceiling M a w X ℓ c) (hx : w.Compact X)
    (hv : w ≤ v) : Ceiling M a v X ℓ c := by
  rw [Ceiling, ← Good.map_val hv (hx.live 0)]
  exact h.mono fun q k l => k (ne_top_of_le_ne_top l (level_map ..))

lemma coarse_posted (hx : w.Compact X) (h : Posted M a w X (eval (z,b))) :
    Coarse w (a.site z) X b :=
  coarse_read (hx.live 0).here.isOpen ((posted_read_iff hx _).mp h)

lemma Coarse.posted (h : Coarse w (a.site z) X b) (hx : w.Compact X)
    {f : Price} (hf : Posted M a w X (eval f)) (k : b < f.2) :
    Posted M a w X (eval (z,b)) :=
  (posted_read_iff hx _).mpr
    (strict (f := (z,b)) ((posted_read_iff hx _).mp hf) k h).read

lemma Coarse.low (M : Model D.rawData) [Good M]
    (h : Coarse w (a.site z) X b) (hx : w.Compact X) :
    ∃ d < b, Posted M a w X (eval (z,d)) := by
  obtain ⟨s,g⟩ := exists_grade (M.val w 0 X)
  have k : Posted M a w X (eval (0,s)) := fun q => by
    simpa [eval] using level_base g a q
  obtain ⟨d,e⟩ := exists_lt (min b s)
  rw [lt_min_iff] at e
  exact ⟨d,e.1,(h.mono e.1.le).posted hx k e.2⟩


lemma Coarse.shift (h : Coarse w (a.site z) X b) (hx : w.Compact X)
    (k : Ceiling M a w X ℓ c) {t : ℝ} (ht : 0 ≤ t) :
    Coarse w (a.site (z+t • ℓ)) X (b-t*c) := by
  obtain ⟨d,_,j⟩ := h.low M hx
  rw [sub_eq_add_neg]
  refine h.slide (s := d) fun r hr => coarse_posted (M := M) hx fun q =>
    field_bound (Cell.mem_top q) (Rate.affine _).cont.continuousAt ?_
  filter_upwards [k] with q i _
  by_cases e : level a (M.val w 0 X) q = ⊤
  · rw [e]; exact le_top
  refine le_trans (WithTop.coe_le_coe.mpr ?_) (j q)
  simp only [eval,inner_add_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (i e) ht) hr]

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
