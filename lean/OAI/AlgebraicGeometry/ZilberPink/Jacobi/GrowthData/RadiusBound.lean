module

public import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic
import OAI.NumberTheory.Transcendence.SemialgebraicVolume.ConvexTest.Heights
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier
import OAI.NumberTheory.Transcendence.Eff.QE

/-!
# Lower bound for a working radius

Keep a property on a neighborhood of (x,0), semialgebraic over ∅.
Get a polynomial radius using OAI.NumberTheory.Transcendence.SemialgebraicVolume.ConvexTest.nat_growth
as in their majorize.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData
open OAI.NumberTheory.Transcendence Geo Set _root_.Topology

lemma weigh {X Y : Type} [TopologicalSpace X] [NormedAddCommGroup Y]
    [SACoord X] [SAObject ∅ X] [SACoord Y] [SAObject ∅ Y]
    {P : X → Y → Prop} {b : X → ℝ}
    (sn : SA ∅ (fun y : Y => ‖y‖)) (sp : SA ∅ (fun p : X × Y => P p.1 p.2))
    (sb : SA ∅ b) (bpos : ∀ x, 2 ≤ b x) (cp : ∀ t, IsCompact {x | b x ≤ t})
    (near : ∀ x, {p : X × Y | P p.1 p.2} ∈ 𝓝 (x,0)) :
    ∃ N : ℕ, ∀ x y, ‖y‖ < (b x ^ N)⁻¹ → P x y := by
  let S (t : ℝ) := {z : ℝ | 1 ≤ z ∧ ∀ x y, b x ≤ t → ‖y‖ < z⁻¹ → P x y}
  let f t := sInf (S t)
  have ne t : (S t).Nonempty := by
    have incl : {x | b x ≤ t} ×ˢ {(0:Y)} ⊆ interior {p : X × Y | P p.1 p.2} := by
      rintro ⟨x,y⟩ ⟨-,rfl⟩
      exact mem_interior_iff_mem_nhds.mpr (near x)
    obtain ⟨_,U,-,o,i,j,k⟩ := generalized_tube_lemma (cp t)
      isCompact_singleton isOpen_interior incl
    obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds (j (mem_singleton _)))
    refine ⟨max 1 r⁻¹, le_max_left .., fun x y h e => ?_⟩
    have le : (max 1 r⁻¹)⁻¹ ≤ r := by
      simpa only [one_div, inv_inv] using (one_div_le_one_div_of_le (inv_pos.mpr pos)
        (le_max_right 1 r⁻¹))
    change (x,y) ∈ {p | P p.1 p.2}
    exact interior_subset (k (mk_mem_prod (i h) (sub (mem_ball_zero_iff.mpr (e.trans_le le)))))
  have bd t : BddBelow (S t) := ⟨1, fun _ h => h.1⟩
  have sf : SA ∅ f := by
    have ss : SA ∅ (fun t : ℝ × ℝ => t.2 ∈ S t.1) := by
      simp only [S, mem_ofPred_eq]
      sadef
    refine SA.of_iff (fun t z => (∀ v ∈ S t, z ≤ v) ∧
      ∀ w, (∀ v ∈ S t, w ≤ v) → w ≤ z) ?_ ?_
    · sadef
    · intro t z
      change f t = z ↔ IsGLB (S t) z
      exact ⟨by rintro rfl; exact isGLB_csInf (ne t) (bd t), (isGLB_csInf (ne t) (bd t)).unique⟩
  -- QE assembly invocation as in Zilber–Pink ReturnEstimates.Shelter
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  obtain ⟨N,hN⟩ := OAI.NumberTheory.Transcendence.SemialgebraicVolume.ConvexTest.nat_growth sf
  refine ⟨3*N+1, fun x y e => ?_⟩
  let n := ⌈b x⌉₊
  have p := bpos x
  have u : 2 + (n:ℝ) ≤ b x ^ 3 := by
    have : 4 ≤ b x ^ 2 := by nlinarith
    nlinarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ b x)]
  have h : f n < b x ^ (3*N+1) := calc
    _ < _ := (le_abs_self _).trans_lt (hN n)
    _ ≤ _ := by
      rw [pow_succ, pow_mul]
      nlinarith [pow_le_pow_left₀ (by positivity) u N,
        one_le_pow₀ (show (1:ℝ) ≤ 2 + (n:ℝ) by linarith) (n := N)]
  obtain ⟨z,⟨hz,h⟩,lt⟩ := exists_lt_of_csInf_lt (ne n) h
  exact h x y (Nat.le_ceil _) (e.trans_le (by gcongr))
