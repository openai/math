module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Steps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Needle
import Mathlib.Tactic.Module

/-! # Approximate Taylor splitting -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk} {p : Needle} {I : Band} {a c : D.U} {w s ε : ℝ}

theorem mem_times {u v : D.R} {L : AddSubgroup D.R} :
    u ∈ D.times L v ↔ u*v ∈ L := Iff.rfl

/-- Image by mon. -/
def divImage (D : Desk) (p : Needle) (s : ℝ) (L : AddSubgroup D.R) :=
  L.map (AddMonoidHom.mulLeft (D.mon p s))

theorem mem_divImage {v : D.R} {L : AddSubgroup D.R} :
    v ∈ D.divImage p s L ↔ ∃ u ∈ L, D.mon p s * u = v := Iff.rfl

/-- Cost of one whole spray contribution. -/
private theorem step_fee {l r δ t q : ℝ}
    (hl : l ≤ w) (hr : r+δ+t ≤ w+q) :
    D.fleck p l r δ + D.seg p.x (c-w • D.top p.x) l t ≤
      c + w • D.waste p + q • D.top p.x := by
  rw [fleck,seg,D.sh_eq]
  calc
    _ = c + l • D.waste p + (r+δ+t-w) • D.top p.x := by module
    _ ≤ _ := add_le_add
      (add_le_add le_rfl (smul_le_smul_of_nonneg_right hl (D.waste_nonneg p)))
      (smul_le_smul_of_nonneg_right (by linarith) (D.top_nonneg p.x))

/-- Subdivide x into segments. Expand at their left endpoints, putting
short contributions into the low group, and peeling off the desired
order from long contributions. -/
theorem taylor_step (hcuts : D.Cuts p.x I a) (hw : D.wid p.x c = w)
    (hs : 0 ≤ s) (hsw : s ≤ w) (hε : 0 < ε) :
    D.B.ribbon I a c ≤
      D.B.ribbon I a (c + w • D.waste p + (s-w+ε) • D.top p.x) ⊔
      D.divImage p s (D.B.ribbon I a (c + w • D.waste p - s • D.rod p)) := by
  apply hcuts.steps hw (hs.trans hsw) (half_pos hε)
  intro l t hl ht hlt hte v hv
  have hlw : l ≤ w := (le_add_of_nonneg_right ht).trans hlt
  rw [← one_mul v,← mem_times]
  refine D.spray_needle p hl (half_pos hε) (D.times _ v) ?_
  intro r δ hr _ hrδ hδε y hy
  rw [mem_times]
  rcases le_total r s with hrs|hsr
  · refine AddSubgroup.mem_sup_left (D.B.ribbon_mono le_rfl le_rfl ?_
      (((D.mon_ok p hr).mul hy).ribbon hv))
    rw [add_sub_cancel]
    exact step_fee hlw (by linarith)
  · obtain ⟨z,hz,e⟩ := D.mon_peel p hs hsr
    apply AddSubgroup.mem_sup_right
    apply mem_divImage.mpr
    refine ⟨(z*y)*v, D.B.ribbon_mono le_rfl le_rfl ?_ ((hz.mul hy).ribbon hv),
      by rw [e]; ring⟩
    rw [le_sub_iff_add_le,add_right_comm,add_right_comm ((r-s) • D.rod p),
      ← add_smul (r-s) s (D.rod p),sub_add_cancel,add_sub_cancel]
    simpa using step_fee (D := D) (p := p) (c := c) (q := 0) hlw
      (show r+δ+t ≤ w+0 by linarith)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
