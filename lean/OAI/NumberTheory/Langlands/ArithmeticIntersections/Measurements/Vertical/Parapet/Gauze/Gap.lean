module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Boost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCut

/-!
Coarse forces off-origin profile prices.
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

def Clear (M : Model D.rawData) (a : Apt N) (w : World D) (X : Raw p Ls) (z : Plane)
    (b : ℝ) : Prop :=
  ∀ q : Plane, q ≠ 0 → ↑(eval (z,b) q) ≤ level a (M.val w 0 X) q

lemma Clear.mono (h : Clear M a w X z b) (e : d ≤ b) : Clear M a w X z d :=
  fun q n => (WithTop.coe_le_coe.mpr (add_le_add le_rfl e)).trans (h q n)

variable [Engine] [Nontrivial N] [Good M]

lemma Clear.extend (h : Clear M a w X z b) (hx : w.Compact X)
    (hv : w ≤ v) : Clear M a v X z b := by
  intro q n
  rw [← Good.map_val hv (hx.live _)]
  exact (h q n).trans (level_map ..)

lemma clear_of_ae (h : Stock a (M.val w 0 X) ⊤ (eval (z,b))) :
    Clear M a w X z b := by
  intro q n
  obtain ⟨C,k,l⟩ := Cell.exists_mem_subset (isOpen_ne_fun continuous_id
    continuous_const |>.mem_nhds n)
  exact field_bound k (Rate.affine _).cont.continuousAt
    (field_iff.mpr ⟨h.subset le_top, fun f => (l f rfl).elim⟩)

lemma ceiling_vertical (hx : w.Compact X) :
    ∀ᶠ R in atTop, Ceiling M a w X Complex.I R ∧ Ceiling M a w X (-Complex.I) R := by
  obtain ⟨_,s,t,l,r⟩ := hx.at_time 0
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop t,eventually_ge_atTop (-s)]
    with R hp ht hs
  constructor
  · refine (on_iff.mp (Good.on_right (M := M) (r.mono le_rfl ht) a hp.ne')).mono fun q f k => ?_
    exact le_of_lt (show ⟪Complex.I,q⟫ < R from (by_contra fun e => k (f e)))
  · refine (on_iff.mp (Good.on_left (M := M) (l.mono le_rfl (neg_le.mp hs)) a
      (neg_ne_zero.mpr hp.ne'))).mono fun q f k => ?_
    rw [← neg_neg R]
    exact le_of_lt (show ⟪-Complex.I,q⟫ < - -R from (by_contra fun e => k (f e)))


omit [Engine] in
private lemma rib (vert : ℓ = Complex.I ∨ ℓ = -Complex.I)
    (hc : 0 < c) (sep : c < R) :
    ∃ r : Ribbon, ∀ q, q ∈ r.cell ↔ c < ⟪ℓ,q⟫ ∧ ⟪ℓ,q⟫ < R := by
  rcases vert with rfl|rfl
  · exact ⟨⟨c,R,sep,.inl hc⟩,fun q => by simp [Ribbon.mem]⟩
  · exact ⟨⟨-R,-c,neg_lt_neg sep,.inr (neg_lt_zero.mpr hc)⟩,fun q => by
      rw [inner_neg_left,Ribbon.mem]
      simp
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith⟩

variable [Bose.SlabAPI]

private lemma cut_price (h : Coarse w (a.site z) X b) (hx : w.Compact X)
    (vert : ℓ = Complex.I ∨ ℓ = -Complex.I) (hq : 0 < ⟪ℓ,q⟫) :
    ↑(eval (z,b) q) ≤ level a (M.val w 0 X) q := by
  obtain ⟨c,hc,cl⟩ := exists_between hq
  obtain ⟨R,lt,j⟩ := ((eventually_gt_atTop ⟪ℓ,q⟫).and
    (ceiling_vertical (M := M) (a := a) hx)).exists
  have cap : Ceiling M a w X ℓ R := vert.elim (fun e => e.symm ▸ j.1) (fun e => e.symm ▸ j.2)
  obtain ⟨s,hs⟩ := exists_gt R
  obtain ⟨r,eq⟩ := rib vert hc ((cl.trans lt).trans hs)
  obtain ⟨v,hv,Y,k⟩ := Cut.choice M a hx r.band
  obtain ⟨_,ry⟩ := k.rides
  rw [← level_free' hx hv,← k.level_eq ((eq q).mpr ⟨cl,lt.trans hs⟩)]
  obtain ⟨d,hd,bid⟩ := (h.extend hv.le).low M k.hx
  refine boost k.hx ry (cap.extend hx hv.le) ?_ (h.extend hv.le) hd
    (fun t => (bid t).trans (k.le_level t)) hc (cl.trans lt) (fun t e => ((eq t).mp e).1) q
  refine (cap.extend hx hv.le).mono fun t f g => ?_
  by_contra! l
  have m := f (ne_top_of_le_ne_top g (k.le_rem t))
  exact g (k.rem_inside ((eq t).mpr ⟨l,m.trans_lt hs⟩))

theorem Coarse.clear (h : Coarse w (a.site z) X b) (hx : w.Compact X) :
    Clear M a w X z b := by
  have vert : ∀ᵐ q ∂(volume : Measure Plane), ⟪Complex.I,q⟫ ≠ 0 := ae_iff.mpr (by
    simp only [ne_eq,not_not]; exact volume_inner_eq (.inl Complex.I_ne_zero))
  refine clear_of_ae (vert.mono fun q k _ => ?_)
  rcases lt_or_gt_of_ne k with i|i
  · exact cut_price h hx (.inr rfl) (by rw [inner_neg_left]; exact neg_pos.mpr i)
  · exact cut_price h hx (.inl rfl) i
end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
