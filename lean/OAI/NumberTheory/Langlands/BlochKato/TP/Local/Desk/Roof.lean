module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.May

/-! # Monicity -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable (D : Desk) (x : Q) {I : Band} {a c d : D.U} {u v : D.R}

theorem rmono (h : c ≤ d) : D.B.ribbon I a c ≤ D.B.ribbon I a d :=
  D.B.ribbon_mono le_rfl le_rfl h

theorem rinf (h : u ∈ D.B.ribbon I a c) (g : u ∈ D.B.ribbon I a d) :
    u ∈ D.B.ribbon I a (c ⊓ d) := by
  rw [D.B.ribbon_inf D.closed]
  exact ⟨h,g⟩

/-- One-sided upper bound on a ribbon. -/
def roof (I : Band) (a : D.U) (L : ℝ) : AddSubgroup D.R where
  carrier := {v | ∃ c, D.hi x c ≤ L ∧ v ∈ D.B.ribbon I a c}
  zero_mem' := ⟨L • D.top x,by simp,AddSubgroup.zero_mem _⟩
  add_mem' := by
    rintro v w ⟨c,hc,h⟩ ⟨d,hd,g⟩
    exact ⟨c ⊔ d,max_le hc hd,AddSubgroup.add_mem _
      (D.rmono le_sup_left h) (D.rmono le_sup_right g)⟩
  neg_mem' := by
    rintro v ⟨c,hc,h⟩
    exact ⟨c,hc,AddSubgroup.neg_mem _ h⟩

variable {D x} {p : Needle} {L M t : ℝ}

theorem roof_meet (hr : u ∈ D.roof x I a L) (hu : u ∈ D.B.ribbon I a c)
    (ht : L ≤ D.hi x c + t) :
    u ∈ D.B.ribbon I a (c + t • D.top x) := by
  obtain ⟨d,hd,hr⟩ := hr
  refine D.rmono (D.le_add_top inf_le_left ?_) (D.rinf hu hr)
  rw [D.hi_inf]
  exact (min_le_right ..).trans (hd.trans ht)

theorem roof_curb (ha : D.lo x a = 0)
    (hr : u ∈ D.roof x I a L) (hu : u ∈ D.curb x M) :
    ∃ c, D.hi x c ≤ L ∧ D.lo x c ≤ M ∧ u ∈ D.B.ribbon I a c := by
  obtain ⟨c,hc,hr⟩ := hr
  obtain ⟨d,hd,hr'⟩ := curb_to_ribbon ha hu (show u ∈ D.B.part I from hr.1)
  exact ⟨c ⊓ d, (D.hi_mono x inf_le_left).trans hc,
    (D.lo_mono x inf_le_right).trans hd,D.rinf hr hr'⟩

theorem Ok.roof (h : D.Ok v c) (hr : u ∈ D.roof x I a L) (hc : D.hi x c + L ≤ M) :
    v*u ∈ D.roof x I a M := by
  obtain ⟨d,hd,hr⟩ := hr
  exact ⟨_,(map_add ..).trans_le ((add_le_add le_rfl hd).trans hc), h.ribbon hr⟩

theorem spray_div (ht : 0 ≤ t)
    (hu : u ∈ D.roof p.x I a L) (hv : D.mon p t * u ∈ D.roof p.x I a M) :
    u ∈ D.roof p.x I a (M-t) := by
  -- Expand u via X^s. At high order use hv. At low order use hu.
  let s := max (L-M+2*t+1) 0
  have hs : L-M+2*t+1 ≤ s := le_max_left ..
  suffices 1 ∈ D.times (D.roof p.x I a (M-t)) u by
    simpa only [one_mul] using (show 1*u ∈ D.roof p.x I a (M-t) from this)
  apply D.spray_needle p (show 0 ≤ s from le_max_right ..) zero_lt_one
  intro r δ hr _ hrδ hδ w hw
  change D.mon p r * w * u ∈ D.roof p.x I a (M-t)
  rcases le_total t r with htr|hrt
  · obtain ⟨z,hz,e⟩ := D.mon_peel p ht htr
    rw [e,show D.mon p t * z * w * u = z*w*(D.mon p t*u) by ring]
    refine (hz.mul hw).roof hv ?_
    simp only [map_add,map_sub,map_smul,hi_rod,smul_eq_mul,hi_fleck]
    linarith only [hrδ]
  · refine ((D.mon_ok p hr).mul hw).roof hu ?_
    rw [add_sub_cancel,hi_fleck]
    linarith only [hs,hrt,hδ]

/-- Monicity: division shaves the full width t. -/
theorem may_roof (ha : D.lo p.x a = 0) (ht : 0 ≤ t)
    (h : v ∈ D.roof p.x I a M) (g : v ∈ D.may p t L) :
    ∃ u ∈ D.curb p.x L, u ∈ D.roof p.x I a (M-t) ∧ D.mon p t * u = v := by
  obtain ⟨c,_,hv⟩ := h
  obtain ⟨u,hu,hc,rfl⟩ := may_part ht g (show v ∈ D.B.part I from hv.1)
  obtain ⟨d,_,hr⟩ := curb_to_ribbon ha hc hu
  exact ⟨u,hc,spray_div ht ⟨d,le_rfl,hr⟩ ⟨c,by assumption,hv⟩,rfl⟩

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
