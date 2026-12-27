module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy.Prime
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Cone
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.After

/-! # Transfer to spectra -/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy

open Filter Real Moment Kernel
open Complex (I)

/-! ## Pair -/

private lemma pair_left (T U : Target) (z : ℂ) (h : T.m z ≠ U.m z) : z.re ≤ 0 := by
  by_cases he : T.m z = 0
  · rw [he] at h
    exact U.beacon.left z h.symm
  · exact T.beacon.left z he

private def pair (T U : Target) : Fin 2 → Target := ![T,U]

private def weights : Fin 2 → ℝ := ![1,-1]

private lemma rich_pair (T U : Target) (h : ¬ T.A.Isogenous U.A) :
    Rich (fun i j => dd (pair T U i) (pair T U j)) weights := by
  constructor
  · intro i; fin_cases i <;> simp [weights]
  · simp [mass, pair, weights, Fin.sum_univ_two]
    linarith [one_le_dd_sub T U h]

private lemma wire_pair (T U : Target) (Y : ℝ) (n : ℕ) :
    wire (pair T U) weights Y n =
      ((T.flux n : ℂ) - U.flux n) * Complex.exp (-I*Y*log n) := by
  simp [wire, pair, weights, Fin.sum_univ_two, sub_eq_add_neg]

private lemma segment (T U : Target) (h : ¬ T.A.Isogenous U.A) :
    ∃ c > 0, ∀ M : ℕ, ∀ᶠ R : ℝ in atTop, ∀ Y D L : ℝ,
      1 ≤ L → SegmentPrior (T.m - U.m) M Y R L →
      10^10 * ((M:ℝ)+1) * L ≤ log R * min R D →
      Signal (T.m - U.m) (box Y R D) (c * R * log R) (c * R) := by
  obtain ⟨c,hc,ap⟩ := appraise (pair T U)
    (fun i j => dd (pair T U i) (pair T U j)) (fun _ _ => paired_mass ..)
  refine ⟨c,hc,fun M => ?_⟩
  filter_upwards [ap, eventually_scale, eventually_ge_atTop 1000,
    depth_top.eventually (eventually_ge_atTop (10^8 * ((M:ℝ)+1))),
    (depth_top.const_mul_atTop hc).eventually (eventually_gt_atTop 1)]
    with R apR hs big hm hcR Y D L hL prior room
  have rp := hs.Rpos
  have dp := hs.dpos
  have lp := hs.Lpos
  let l := depth R
  refine signal (by positivity)
    (r := 10^10*d R (depth R)*depth R/R) (by positivity) (fun K hK => ?_)
  let Φ := Box.cone R l
  let A := total R l (6*l) Φ (wire (pair T U) weights Y)
  obtain ⟨col,dual⟩ := Box.cone_dual T U M Y L R D l (pair_left T U) prior hL hm
    le_rfl (by linarith only [big]) (by unfold l depth; linarith only [room]) _ hs.u_mem
    A (fun i j => by simp only [A, total_apply, wire_pair, terms]; rfl)
  have hlo (v : ℝ) (hv : |v| ≤ 1 / √R) : phi (R*v)/2 ≤ ‖Φ v‖ := by
    have hv' : ‖Φ v‖ = phi (R*v) := (Box.cone_spec hs.len big v).2.1 hv
    rw [← hv']
    exact half_le_self (norm_nonneg _)
  obtain ⟨ζ,hζ,_,P,kill,peek⟩ := apR _ (rich_pair T U h) Y (6*depth R) (by positivity)
    le_rfl Φ (fun v => (Box.cone_spec hs.len big v).1) hlo K hK col
  obtain ⟨f,test,z,lo⟩ := dual P ζ hζ.le
  rw [Fintype.card_fin] at test lo
  refine ⟨f,test,fun v hv => z v (kill v hv), ?_⟩
  have hi := peek.trans lo
  rw [show c*R*(10^10*d R (depth R)*depth R/R) = 10^10*c*d R (depth R)*depth R by field_simp]
  have hz : d R (depth R) * 1 < (d R (depth R) : ℝ) * (c*depth R) :=
    mul_lt_mul_of_pos_left hcR dp
  simp only [Pi.sub_apply]
  linarith only [hi, hz, dp]

private lemma strip (T U : Target) (h : ¬ T.A.Isogenous U.A) :
    ∃ c > 0, ∀ᶠ R : ℝ in atTop,
      Signal (T.m - U.m) (box (3*R) R (10^12 * log (log R) / log R))
        (c * R * log R) (c * R) := by
  obtain ⟨c,hc,hs⟩ := segment T U h
  refine ⟨c,hc,?_⟩
  filter_upwards [hs 3, Box.segmentLaw T U,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (10^12)] with R seg prior l2 big
  change 1 ≤ log (log R) at l2
  have lp : 0 < log R := log_pos (by linarith)
  have he : 10^12 * log (log R) / log R ≤ R := by
    rw [div_le_iff₀ lp]
    gcongr 1
    exact (log_le_sub_one_of_pos lp).trans (by linarith)
  refine seg _ _ (2 * log (log R)) (by linarith) prior ?_
  rw [min_eq_right he, show log R * (10^12 * log (log R) / log R) =
    10^12 * log (log R) by field_simp]
  norm_num
  linarith

public theorem main : Results where
  segment := segment
  strip := strip
  elliptic _ E hd h := by
    have := BSD.Common.EC.halfPlane
    refine window_of_match E hd (fun i j => ?_)
    have e : dd (E i) (E j) = if i = j then 1 else 0 := by
      split
      · subst j
        exact dd_self_curve _ (hd i)
      · exact dd_curve _ _ (hd i) (hd j) (h i j ‹_›)
    simp only [← e]
    exact paired_mass ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy
