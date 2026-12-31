module

public import OAI.ArithmeticGeometry.Langlands.Sen.CycloUpperAPI
import OAI.ArithmeticGeometry.Langlands.Sen.Break.CycloHeight
import OAI.NumberTheory.Langlands.Ram.Projection

/-! # Upper groups in the cyclotomic extension of ℚp -/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Sen

open NumberTheory.Langlands

namespace Break

open IntermediateField Ram

variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)

def emb (g : Gp p) : Emb p n := g.toAlgHom.comp (E p n).val

lemma route (r : ℝ) (hr : 0 ≤ r) (hn : ⌈r⌉₊ ≤ n+1) (g : Gp p) :
    (∃ h ∈ AbsGal.upper ℚ_[p] r, emb p n h = emb p n g) ↔
      ‖cycloQ ℚ_[p] p g - 1‖ ≤ ((p : ℝ)^⌈r⌉₊)⁻¹ := by
  have pr := height_le_pair (K := ℚ_[p]) (L := E p n) (E p n).val (emb p n g)
    (show 0 < r+1 by positivity)
  rw [add_sub_cancel_right] at pr
  rw [← zpow_natCast, ← zpow_neg, ← zeta_fix_iff]
  have tt : Takes (emb p n g) ⌈r⌉₊ ↔ g (zeta p ⌈r⌉₊) = zeta p ⌈r⌉₊ := by
    rw [Takes, ratio_pow, ← z_small p hn, eq_comm]
    rfl
  refine pr.symm.trans (Iff.trans ?_ tt)
  constructor
  · intro ht
    cases h : ⌈r⌉₊ with
    | zero => exact takes_zero _
    | succ j =>
        by_contra t
        have z := WithTop.coe_le_coe.mp (ht.trans (fail _ t))
        rw [← height_eq p n (by omega), (height_strictMono ..).le_iff_le,
          add_le_add_iff_right, ← Nat.ceil_le] at z
        omega
  · intro t
    apply le_trans _ (pass _ t)
    rw [WithTop.coe_le_coe, ← height_eq p n hn, (height_strictMono ..).le_iff_le]
    gcongr
    exact Nat.le_ceil _

lemma agree {g h : Gp p} (e : emb p n h = emb p n g) :
    dist (cycloQ ℚ_[p] p g) (cycloQ ℚ_[p] p h) ≤ ((p : ℝ)⁻¹)^(n+1) := by
  have t : g (zeta p (n+1)) = h (zeta p (n+1)) :=
    DFunLike.congr_fun e.symm (z p n)
  rw [zeta_apply p h, zeta_apply_iff, zpow_neg, zpow_natCast] at t
  rw [dist_eq_norm, inv_pow]
  exact t

lemma result (r : ℝ) (hr : 0 ≤ r) (x : ℚ_[p]) :
    (∃ g ∈ AbsGal.upper ℚ_[p] r, cycloQ ℚ_[p] p g = x) ↔
      ‖x‖ = 1 ∧ ‖x - 1‖ ≤ ((p : ℝ)^⌈r⌉₊)⁻¹ := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨norm_cycloQ p g, (route p _ r hr (Nat.le_succ _) g).mp ⟨g,hg,rfl⟩⟩
  · rintro ⟨hx,d⟩
    obtain ⟨g,rfl⟩ := (cycloQ_range ..).mpr hx
    have hc := (AbsGal.upper_isClosed ℚ_[p] r).isCompact.image (cycloQ ℚ_[p] p).continuous
    refine hc.isClosed.closure_eq.le (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    have hp := inv_lt_one_of_one_lt₀ (one_lt p)
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hε hp
    let n := ⌈r⌉₊ + m
    obtain ⟨h,hh,e⟩ := (route p n r hr (by unfold n; omega) g).mpr d
    exact ⟨_,⟨h,hh,rfl⟩,(agree p n e).trans_lt ((pow_le_pow_of_le_one
      (by positivity) hp.le (by unfold n; omega : m ≤ n+1)).trans_lt hm)⟩

end Break

public theorem cycloUpperAPI : CycloUpperAPI where
  mem p _ r x := by
    rcases le_total 0 r with hr|hr
    · exact Break.result p r hr x
    · rw [AbsGal.upper_of_nonpos _ hr, Nat.ceil_eq_zero.mpr hr]
      simpa using Break.result p 0 le_rfl x

end OAI.ArithmeticGeometry.Langlands.Sen
