module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Takes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Square

/-!
Coarse reading value and central limit.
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
variable {x : Book N} {C : Cell Plane}
open Topology

def value (w : World D) (x : Book N) (X : Raw p Ls) : EReal :=
  ⨆ (b : ℝ) (_ : Coarse w x X b), (b : EReal)

def cutValue (M : Model D.rawData) (a : Apt N) (w : World D) (X : Raw p Ls)
    (z : Plane) (C : Cell Plane) : EReal :=
  ⨆ (b : ℝ) (_ : Takes M a w X z C b), (b : EReal)

/-- The value at the germ of the origin. -/
def cusp (M : Model D.rawData) (a : Apt N) (w : World D) (X : Raw p Ls)
    (z : Plane) : EReal :=
  ⨆ r, cutValue M a w X z (box r)

lemma Coarse.le_value (h : Coarse w x X b) : ↑b ≤ value w x X :=
  le_iSup₂_of_le b h le_rfl

lemma Takes.le_value (h : Takes M a w X z C b) : ↑b ≤ cutValue M a w X z C :=
  le_iSup₂_of_le b h le_rfl

lemma Takes.le_cusp {r} (h : Takes M a w X z (box r) b) : ↑b ≤ cusp M a w X z :=
  le_iSup_of_le r h.le_value

variable [Engine]

lemma le_value_iff : ↑b ≤ value w x X ↔ Coarse w x X b := by
  refine ⟨fun h => coarse_of_lt fun d e => ?_,Coarse.le_value⟩
  obtain ⟨_,k⟩ := lt_iSup_iff.mp ((EReal.coe_lt_coe_iff.mpr e).trans_le h)
  obtain ⟨g,k⟩ := lt_iSup_iff.mp k
  exact g.mono (EReal.coe_le_coe_iff.mp k.le)

variable [Bose.SlabAPI] [Nontrivial N] [Good M]

lemma cutValue_eq (hx : w.Compact X) (hv : w.Free v) (k : Cut M a v C X Y) (z) :
    cutValue M a w X z C = value v (a.site z) Y := by
  unfold cutValue value
  simp_rw [takes_iff hx hv k]

lemma cutValue_box (M : Model D.rawData) [Good M] (a : Apt N)
    (w : World D) (X : Raw p Ls) (z : Plane) :
    Antitone (fun r => cutValue M a w X z (box r)) :=
  fun _ _ e => iSup₂_le fun _ h => (h.mono_cut (box_mono e) (box_band _)).le_value

theorem cusp_limit (M : Model D.rawData) [Good M] (a : Apt N)
    (w : World D) (X : Raw p Ls) (z : Plane) :
    Tendsto (fun r => cutValue M a w X z (box r)) atBot (𝓝 (cusp M a w X z)) :=
  tendsto_atBot_iSup (cutValue_box ..)

omit [Bose.SlabAPI] in
lemma Takes.shift (h : Takes M a w X z C b) {y : Plane}
    (k : ∀ q ∈ C, ⟪y-z,q⟫ ≤ d) :
    Takes M a w X y C (b-d) := by
  obtain ⟨_,hv,_,j,h⟩ := h
  have l := h.shift j.hy (j.ceiling k) zero_le_one
  simpa using (show Takes M a w X (z + (1:ℝ) • (y-z)) C (b-1*d) from ⟨_,hv,_,j,l⟩)

lemma cusp_le (z y : Plane) : cusp M a w X z ≤ cusp M a w X y := by
  refine iSup_le fun r => iSup₂_le fun b h => ?_
  by_contra! e
  obtain ⟨d,l,k⟩ := EReal.exists_between_coe_real e
  obtain ⟨s,j,m⟩ := box_refine r (y-z) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp k))
  have i := ((h.mono_cut (box_mono j) (box_band s)).shift m).le_cusp
  rw [sub_sub_cancel] at i
  exact l.not_ge i

lemma cusp_eq (z y : Plane) : cusp M a w X z = cusp M a w X y :=
  le_antisymm (cusp_le ..) (cusp_le ..)


end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
