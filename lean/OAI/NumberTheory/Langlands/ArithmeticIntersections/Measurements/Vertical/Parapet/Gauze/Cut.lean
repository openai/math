module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Ceiling

/-!
Compact cut representatives after free extension.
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

structure Cut (M : Model D.rawData) (a : Apt N) (w : World D) (C : Cell Plane)
    (X Y : Raw p Ls) : Prop where
  hx : w.Compact X
  hy : w.Compact Y
  eq : M.val w 0 Y = (M.cuts w 0 a).proj C (M.val w 0 X)

namespace Cut

variable {C E : Cell Plane}

lemma on (h : Cut M a w C X Y) : (M.cuts w 0 a).On C (M.val w 0 Y) :=
  h.eq.symm ▸ CellCuts.on_proj ..

lemma trans (h : Cut M a w C X Y) (i : Cut M a w E Y Z) (e : E ≤ C) :
    Cut M a w E X Z where
  hx := h.hx
  hy := i.hy
  eq := by rw [i.eq,h.eq,CellCuts.proj_proj,inf_of_le_left e]

variable [Engine] [Nontrivial N] [Good M]

lemma extend (h : Cut M a w C X Y) (hv : w ≤ v) : Cut M a v C X Y where
  hx := h.hx.extend hv
  hy := h.hy.extend hv
  eq := by rw [← Good.map_val hv (h.hx.live _),← Good.map_val hv (h.hy.live _),
    h.eq,Good.map_cuts]

lemma choice (M : Model D.rawData) [Good M] (a : Apt N)
    (hx : w.Compact X) (hc : C.CompactVert) :
    ∃ v, w.Free v ∧ ∃ Y, Cut M a v C X Y := by
  obtain ⟨_,g⟩ := exists_grade ((M.cuts w 0 a).proj C (M.val w 0 X))
  obtain ⟨_,hr,le⟩ := exists_stripe hc
  obtain ⟨v,h,Y,⟨hi,lo⟩,e⟩ := stripe_poss g (by linarith) ((CellCuts.on_proj ..).mono le)
  rw [Good.map_cuts,Good.map_val h.le (hx.live _)] at e
  exact ⟨_,h,Y,hx.extend h.le,⟨_,_,_,_,hi.1,lo.1⟩,e.symm⟩

lemma rides {r : Ribbon} (h : Cut M a w r.cell X Y) : ∃ s, Rides w Y r s :=
  (exists_grade _).imp fun _ => rides_of_on h.hy h.on

lemma le_level (h : Cut M a w C X Y) (q) :
    level a (M.val w 0 X) q ≤ level a (M.val w 0 Y) q := by
  rw [h.eq]; exact level_proj_le ..

lemma level_eq (h : Cut M a w C X Y) (hq : q ∈ C) :
    level a (M.val w 0 Y) q = level a (M.val w 0 X) q := by
  rw [h.eq, level_proj hq]

lemma le_rem (h : Cut M a w C X Y) (q) :
    level a (M.val w 0 X) q ≤ level a (M.val w 0 (X-Y)) q := by
  rw [val_sub (h.hx.live _) (h.hy.live _),sub_eq_add_neg]
  exact (le_min le_rfl (by rw [level_neg]; exact h.le_level q)).trans (level_add ..)

lemma rem_inside (h : Cut M a w C X Y) (hq : q ∈ C) :
    level a (M.val w 0 (X-Y)) q = ⊤ := by
  rw [val_sub (h.hx.live _) (h.hy.live _),← level_proj hq,
    map_sub,h.eq,CellCuts.proj_proj,inf_idem,sub_self,level_zero]

lemma ceiling (h : Cut M a w C X Y) (k : ∀ q ∈ C, ⟪ℓ,q⟫ ≤ c) :
    Ceiling M a w Y ℓ c :=
  (on_iff.mp h.on).mono fun q j e => k q (by_contra fun h => e (j h))

end Cut

lemma level_free' [Engine] [Nontrivial N] [Good M]
    (hx : w.Compact X) (hv : w.Free v) (q) :
    level a (M.val v 0 X) q = level a (M.val w 0 X) q := by
  rw [← Good.map_val hv.le (hx.live _)]
  exact level_free hv ..

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
