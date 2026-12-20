module
public import OAI.NumberTheory.EllipticRank.Apex.Huge.Rows

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

theorem δ_pos : 0 < δ e := pow_pos e.eps_pos _

def F := e.s⁻¹ ^ 30

theorem F_pos : 0 < F e := pow_pos (inv_pos.mpr e.s_pos) _

theorem source_cone {p : Mom (I e)} :
    p ∈ (source e).cone ↔ 0 ≤ p none ∧ ∀ i, |p (some i)| ≤ p none * U e := by
  rw [Sector.cone_rect (c := 0) (w := fun _ => 2 * U e) rfl]
  simp [show p none * (2 * U e) / 2 = p none * U e by ring]

namespace Target

variable {e} {Z : Sector (I e)} (T : Target e Z)

/-- Common multiplier sector. At vertical `δ`, centered transversely at
destination center; `F` broad compared with source, narrow compared
with displacement. -/
def fuel : Sector (I e) :=
  Sector.ofRect (fun i => T.c i / δ e) (fun _ => 2 * F e / δ e)
    (fun _ => div_pos (mul_pos zero_lt_two (F_pos e)) (δ_pos e))

theorem fuel_cone {p : Mom (I e)} :
    p ∈ T.fuel.cone ↔ 0 ≤ p none ∧ ∀ i,
      |p (some i) - p none / δ e * T.c i| ≤ p none / δ e * F e := by
  rw [fuel,Sector.cone_rect (Sector.coe_ofRect ..)]
  simp [show ∀ a x d : ℝ, a * (x/d) = a/d*x by intros; ring,
    show p none / δ e * (2 * F e) / 2 = p none / δ e * F e by ring]

private theorem share {c f q x y b : ℝ} (hc : 10*f ≤ q*c) (hf : 1 ≤ f)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hx : |x| ≤ f) (hy : |y-b*c| ≤ b*f)
    (hz : |x+y-c| ≤ 1) :
    1-q ≤ b ∧ b ≤ 1+q := by
  have cf : f < c := by cash only [hc,hf,hq0,hq1]
  rw [abs_le] at hx hy hz
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < c+f by linarith)
    linarith [mul_nonneg hq0.le (show 0 ≤ f by linarith)]
  · apply le_of_mul_le_mul_right _ (show 0 < c-f by linarith)
    linarith [mul_le_mul_of_nonneg_right hq1 (show 0 ≤ f by linarith)]

/-- Range forced by just one far coordinate. -/
theorem range_problem :
    (problem e T.fuel Z).Range ((1-q e)*δ e) ((1+q e)*δ e) := by
  intro _ _ _ _ x hx y hy hz h
  obtain ⟨i,hi⟩ := T.far
  obtain ⟨hx0,hx⟩ := (source_cone e).mp hx
  obtain ⟨hy0,hy⟩ := T.fuel_cone.mp hy
  have g : |x (some i) + y (some i) - T.c i| ≤ T.w i / 2 := by
    simpa only [h,one_mul] using! ((Sector.cone_rect T.eq).mp hz).2 i
  have hx1 : x none ≤ 1 := h ▸ le_add_of_nonneg_right hy0
  rw [Set.mem_Icc, ← le_div_iff₀ (δ_pos e), ← div_le_iff₀ (δ_pos e)]
  refine share ?_ ?_ ?_ ?_ ?_ (hy i) (g.trans (by linarith only [(T.range i).2]))
  · lcash only [hi,ssmall e] unfold [F,q]
  · lcash only [ssmall e] unfold [F]
  · exact pow_pos e.s_pos _
  · lcash only [ssmall e] unfold [q]
  · exact (hx i).trans (by lcash only [hx1,ssmall e] unfold [U,F])

end Target
end Huge
end OAI.NumberTheory.EllipticRank.Apex
