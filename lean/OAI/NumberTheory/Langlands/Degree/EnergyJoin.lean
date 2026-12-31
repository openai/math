module

public import OAI.NumberTheory.Langlands.Degree.EnergyGuard

/-!
# Enlarging joins of regular cuts

A join inherits lower-side control via supermodularity; capping high slopes
by a small enlargement restores upper-side control.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ENNReal NNReal
open MeasureTheory Set

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L)

variable {x y z : L}

private theorem loss_sup (hx : D x ≠ ⊥) (hy : D y ≠ ⊥) (t) :
    (D.slice' (bot_le (a := x ⊔ y))).loss t ≤
      (D.slice' (bot_le (a := x))).loss t + (D.slice' (bot_le (a := y))).loss t := by
  obtain ⟨z,_,r,hz,e⟩ := D.loss_slice_attain bot_le D.bot_ne_bot
    (D.finite_sup_inf hx hy).1 t
  obtain ⟨hs,hi⟩ := D.finite_sup_inf hz hx
  have u := D.loss_slice_bound bot_le D.bot_ne_bot hx bot_le inf_le_right hi t
  have v := D.loss_slice_bound bot_le D.bot_ne_bot hy bot_le inf_le_right
    (D.finite_sup_inf hs hy).2 t
  have a := D.netR_super hz hx (-t)
  have b := D.netR_super hs hy (-t)
  rw [sup_assoc, sup_eq_right.mpr r] at b
  linarith

theorem lossBelow_sup (hx : D x ≠ ⊥) (hy : D y ≠ ⊥) :
    D.lossBelow (x ⊔ y) ≤ D.lossBelow x + D.lossBelow y := by
  unfold lossBelow lossEnergy
  rw [← mul_add, ← lintegral_add_left (loss_continuous _).measurable.ennreal_ofReal]
  exact mul_le_mul' le_rfl (lintegral_mono fun t =>
    (ENNReal.ofReal_le_ofReal (D.loss_sup hx hy t)).trans ENNReal.ofReal_add_le)

/-- Upper guard when slopes above are bounded. -/
theorem gainEnergy_lt_of_profit {a} (ha : D.profit a ≤ 0) : D.gainEnergy < ⊤ := by
  have tail : ∀ t > a, ENNReal.ofReal (D.profit t) = 0 :=
    fun _ ht => ENNReal.ofReal_of_nonpos ((D.profit_antitone ht.le).trans ha)
  unfold gainEnergy
  apply ENNReal.mul_lt_top (by simp)
  let b := max a 0
  have dis : Disjoint (Icc 0 b) (Ioi b) := Set.disjoint_left.mpr fun _ h => not_lt_of_ge h.2
  rw [← Icc_union_Ioi_eq_Ici (show 0 ≤ b from le_max_right ..),
    lintegral_union measurableSet_Ioi dis,
    setLIntegral_congr_fun measurableSet_Ioi
      (show EqOn (fun t => ENNReal.ofReal (D.profit t)) (fun _ => 0) (Ioi b) from fun t ht => tail t ((le_max_left ..).trans_lt ht)),
    lintegral_zero, add_zero]
  exact (D.profit_continuous.continuousOn.integrableOn_Icc).lintegral_lt_top

/-- Enlargement realizing a profit above `x`: it gains upper control,
while loss below does not increase. -/
theorem capAbove (hx : D x ≠ ⊥) {a : ℝ} (ha : 0 ≤ a) :
    ∃ y, x ≤ y ∧ D y ≠ ⊥ ∧
      a * (rk y - rk x) ≤ (D y).toReal - (D x).toReal ∧
      D.gainAbove y < ⊤ ∧ D.lossBelow y ≤ D.lossBelow x := by
  obtain ⟨y,l,_,hy,e⟩ := D.profit_slice_attain le_top hx D.top_ne_bot a
  have opt {w} (lw : x ≤ w) (hw : D w ≠ ⊥) : D.netR a w ≤ D.netR a y := by
    linarith [D.profit_slice_bound le_top hx D.top_ne_bot lw le_top hw a]
  refine ⟨y,l,hy,?_,?_,?_⟩
  · have p := opt le_rfl hx
    unfold netR at p
    linarith
  · apply gainEnergy_lt_of_profit _ (a := a)
    obtain ⟨z,ly,_,hz,g⟩ := D.profit_slice_attain le_top hy D.top_ne_bot a
    rw [g]; exact sub_nonpos.mpr (opt (l.trans ly) hz)
  · refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ici
      fun t (ht : 0 ≤ t) => ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨z,_,r,hz,g⟩ := D.loss_slice_attain bot_le D.bot_ne_bot hy t
    obtain ⟨hs,hi⟩ := D.finite_sup_inf hz hx
    have v : D.netR (-t) (z ⊔ x) ≤ D.netR (-t) y := by
      have p := opt le_sup_right hs
      unfold netR at p ⊢
      nlinarith [rk_mono (sup_le r l)]
    rw [g]
    exact le_trans (by linarith [D.netR_super hz hx (-t)])
      (D.loss_slice_bound bot_le D.bot_ne_bot hx bot_le inf_le_right hi t)

theorem enlarge_regular (d : D.hn.L2) (hx : D x ≠ ⊥) (l : D.lossBelow x < ⊤)
    {ε : ℝ} (he : 0 < ε) : ∃ y, x ≤ y ∧ D.Regular y ∧ rk y ≤ rk x + ε := by
  obtain ⟨c,hc⟩ := D.bounded
  obtain ⟨a,ha⟩ := exists_gt (max 0 ((c - (D x).toReal) / ε))
  rw [max_lt_iff,div_lt_iff₀ he] at ha
  obtain ⟨y,r,hy,g,h,b⟩ := D.capAbove hx ha.1.le
  refine ⟨y,r,D.regular_guard d hy h (b.trans_lt l),?_⟩
  apply sub_le_iff_le_add'.mp
  apply le_of_mul_le_mul_left _ ha.1
  have w : (D y).toReal ≤ c := by
    rw [← EReal.coe_le_coe_iff,D.coe_of_ne_bot hy]; exact hc _
  linarith [ha.2]

theorem join_regular (rx : D.Regular x) (ry : D.Regular y) {ε : ℝ} (he : 0 < ε) :
    ∃ z, D.Regular z ∧ x ≤ z ∧ y ≤ z ∧ rk z ≤ rk (x ⊔ y) + ε := by
  obtain ⟨z,l,r,b⟩ := D.enlarge_regular
    (D.energy_lt_top.mp (D.regular_finite_all rx))
    (D.finite_sup_inf rx.finite ry.finite).1
    ((D.lossBelow_sup rx.finite ry.finite).trans_lt
      (ENNReal.add_lt_top.mpr ⟨D.lossBelow_lt rx,D.lossBelow_lt ry⟩)) he
  exact ⟨z,r,le_sup_left.trans l,le_sup_right.trans l,b⟩

theorem energyFacts : D.EnergyFacts where
  energy_eq := D.energy_integral
  energy_eq_pair _ := D.energy_pair
  energy_smul := D.energy_smul
  add_flat := D.energy_add_flat
  sliceEnergy_univ := D.sliceEnergy_all
  sliceEnergy_trans := D.subdivide
  sliceEnergy_self := D.sliceEnergy_self
  slice_sliceEnergy h x y := D.sliceEnergy_nest h x y
  regular_bot := D.regular_bot_iff
  regular_top := D.regular_top_iff
  regular_slice_ft h x y :=
    ((D.sliceEnergy_lt_top h).mp (D.slice_finite_regular h x y)).2.2
  regular_slice := D.regular_on_slice
  regular_ge t h := D.regular_tight h (D.opt_hn_ge t).tight
  regular_gt t h := D.regular_tight h (D.opt_hn_gt t).tight
  regular_join_approx x y := D.join_regular x y
  gridEnergy_one := by rw [gridEnergy,Fin.sum_univ_one]; exact D.sliceEnergy_all
  gridEnergy_mono := D.gridEnergy_refinement
  grid_finite := D.grid_lt_iff

end Degree

end OAI.NumberTheory.Langlands
