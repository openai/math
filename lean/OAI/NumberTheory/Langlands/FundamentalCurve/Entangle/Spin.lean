module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Support
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Path
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seed

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle


variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma turn_pair (a : Route) {P : Finset ι} {i j : ι} (hi : i ∈ P) (hj : j ∉ P)
    {c s : ℝ} (h : c^2+s^2=1) :
    ∃ Q : Matrix ι ι ℝ, Frame Q ∧ turn Q (a.part P) =
      a.part P + ((2*c*s) • a.both (spike i) (spike j) -
        s^2 • (a.atV (spike i) - a.atV (spike j))) := by
  have hn : i ≠ j := by grind
  obtain ⟨Q,hQ,he,hp⟩ := frame_send (spike i) (c • spike i + s • spike j)
    (by simp [hn, Ne.symm hn]; linarith)
  have rest : turn Q (a.part (P.erase i)) = a.part (P.erase i) := by
    rw [Route.part,map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hki,hk⟩ := Finset.mem_erase.mp hk
    have hkj : k ≠ j := by grind
    rw [Route.turn_atV,hp _ (by simp [hki,hkj])]
  refine ⟨Q,hQ,?_⟩
  have split : a.part P = a.atV (spike i) + a.part (P.erase i) :=
    (Finset.add_sum_erase _ _ hi).symm
  rw [split,map_add,rest,Route.turn_atV,he,a.atV_add,a.atV_smul,a.atV_smul,
    a.both_smul1,a.both_smul2,show c^2 = 1-s^2 by linarith]
  module

variable {κ : Fin 2 → ℝ} {s t : SS ι} {X Z : ST ι}

/-- One interior pivot with rotationally invariant base. -/
structure Pivot (κ : Fin 2 → ℝ) (s : SS ι) (X : ST ι) (t : SS ι) : Prop extends
    Jet (tests _) s X t where
  pos b : 0 < κ b
  legal_s : Legal (tests _) s
  round : Round s
  legal_t : Legal (tests _) t
  corr_s : Correct κ s
  corr_t : Correct κ t
  inside : X ∈ interior (tests _)

namespace Pivot

lemma spin_pair (p : Pivot κ s X t) (a : Route) {P : Finset ι} {i j}
    (hi : i ∈ P) (hj : j ∉ P) {r : ℝ} (hr : 0 < r)
    (hz : Central Z) (hx : X = Z + r • a.part P) :
    κ a.blk * (t.g - s.g) X (a.atV (spike i) - a.atV (spike j)) ≤
      2*r * (t.h - s.h) (a.atV (spike i)) (a.atV (spike j)) := by
  set y := a.atV (spike i) - a.atV (spike j)
  set b := a.both (spike i) (spike j)
  set D := t.g - s.g
  have hX := interior_subset p.inside
  let q (z : ℝ) := (2*r*Real.sqrt (1-z^2)) • b
  have tq : Tendsto q (𝓝[>] 0) (𝓝 ((2*r) • b)) := by
    simpa [q] using (show Continuous q by unfold q; fun_prop).continuousAt (x:=0)
      |>.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have key z (h : z^2 ≤ 1) : s.r X ≤ s.r (X + z • (q z - z • (r • y))) := by
    obtain ⟨Q,hQ,he⟩ := turn_pair a hi hj (c:=Real.sqrt (1-z^2)) (s:=z)
      (by rw [Real.sq_sqrt (by linarith)]; ring)
    have eq : turn Q X = X + z • (q z - z • (r • y)) := by
      rw [hx,map_add,hz Q hQ,map_smul,he]
      unfold q b y
      module
    rw [←eq,p.round.r_turn hQ hX]
  have g : 2*D X (r • y) ≤ D ((2*r) • b) ((2*r) • b) := by
    refine p.toJet.spin tq ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)]
      with z ⟨hz,hz'⟩
    refine ⟨key _ (by nlinarith),?_⟩
    simpa [q,sub_eq_add_neg] using key (-z) (by nlinarith)
  rw [D.smul2,D.smul1,D.smul2] at g
  have eq : (t.h - s.h) (a.atV (spike i)) (a.atV (spike j)) =
      κ a.blk * D b b := by
    simp [Route.atV,b,Route.both,p.corr_t.h_probe,p.corr_s.h_probe,D,mul_sub]
  rw [eq]
  have hp := p.pos a.blk
  apply le_of_mul_le_mul_left _ (show 0 < 2*r by positivity)
  linear_combination κ a.blk * g

lemma spin_all [Nonempty ι] (p : Pivot κ s X t) (a : Route) {P : Finset ι}
    {r : ℝ} (hr : 0 < r) (hz : Central Z) (hx : X = Z + r • a.part P) :
    κ a.blk * ((t.g - s.g) X (a.part P) - P.card * (t.g - s.g) X (a.avg ι)) ≤
      2*r * (t.h - s.h) (a.part P) (a.avg ι) := by
  set D := t.g - s.g
  set H := t.h - s.h
  let v (i : ι) := a.atV (spike i)
  let lhs i j := κ a.blk * (D X (v i) - D X (v j))
  have key : (∑ i ∈ P, ∑ j ∈ Pᶜ, lhs i j) ≤
      ∑ i ∈ P, ∑ j, 2*r*H (v i) (v j) := by
    refine Finset.sum_le_sum fun i hi => le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ Pᶜ) (fun _ _ _ => mul_nonneg (by positivity)
        (sub_nonneg.mpr (p.h_le (a.atV_mem _) (a.atV_mem _)))))
    refine Finset.sum_le_sum fun j hj => ?_
    unfold lhs
    rw [← D.sub2]
    exact p.spin_pair a hi (Finset.mem_compl.mp hj) hr hz hx
  have z : (∑ i ∈ P, ∑ j ∈ P, lhs i j) = 0 := by
    simp [lhs, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← zero_add (∑ i ∈ P, ∑ j ∈ Pᶜ, lhs i j),← z,← Finset.sum_add_distrib] at key
  simp only [Finset.sum_add_sum_compl] at key
  simp only [lhs,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ] at key
  simp only [← D.sum2,← H.sum2,← H.sum1] at key
  rw [Route.avg,D.smul2,H.smul2]
  have hn : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  field_simp
  rw [mul_comm (D X _)]
  exact key

omit [DecidableEq ι] in
lemma h_bound (p : Pivot κ s X t) {Y} (hy : Y ∈ tests _) :
    (t.h - s.h) X Y ≤ (t.g - s.g) X Y - s.b X Y := by
  have h := p.legal_t.b_nonpos (tests_cone _) (interior_subset p.inside) hy p.exact
  simp only [State.b,Form.add_app,Form.sub_app,p.e_eq] at *
  linarith

end Pivot

omit [DecidableEq ι] in
lemma Correct.unmarked (h : Correct κ s) : Correct κ s.unmarked where
  h_eq := by
    have z := cross_smul κ s.g 0
    simpa using z.symm
  sees_e := h.sees_e
  sees_g _ _ := rfl

omit [DecidableEq ι] in
lemma Round.unmarked (h : Round s) : Round s.unmarked := by
  intro Q hQ
  have he := congrArg State.unmarked (h Q hQ)
  exact he

omit [DecidableEq ι] in
lemma Pivot.unmarked (p : Pivot κ s X t) : Pivot κ s.unmarked X t :=
  ⟨p.toJet.unmarked p.legal_s,p.pos,p.legal_s.unmarked,p.round.unmarked,p.legal_t,
    p.corr_s.unmarked,p.corr_t,p.inside⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
