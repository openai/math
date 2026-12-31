module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobTotal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass -- internal
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket -- internal
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace -- internal
import Mathlib.MeasureTheory.Group.Integral

-- internal

/-!
# Japanese brackets, lattice counting and summability

The brackets here use Euclidean length (`len`) rather than the sup
norm on `X d`. `br` is the standard bracket ⟨x⟩, `wt` its restriction to
the lattice and `brR` the scaled bracket (length after prepending one real).

* Comparison and Peetre inequalities.
* Lattice counts via boxes.
* Mass bounds uniform in the center and scale; `summable_wt` for a
  negative power beating the dimension.
* `positivity` extension for `br` and `wt`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped Real Topology

variable {d : ℕ}

@[simp] theorem lat_apply (k : Z d) (i : Fin d) : lat k i = k i := rfl

@[simp]
theorem lat_zero : lat (0 : Z d) = 0 := by
  ext; simp

theorem lat_add (k l : Z d) : lat (k+l) = lat k + lat l := by
  ext; simp

theorem lat_sub (k l : Z d) : lat (k-l) = lat k - lat l := by
  ext; simp

theorem norm_lat (k : Z d) : ‖lat k‖ = ‖k‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    simpa only [lat_apply, Int.norm_cast_real] using norm_le_pi_norm k i
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    simpa only [lat_apply, Int.norm_cast_real] using norm_le_pi_norm (lat k) i

section
variable (x y : X d) (r s : ℝ)

theorem brR_eq (r : ℝ) (x : X d) : brR r x = √(r^2 + len x ^ 2) := by
  rw [brR, len_sq_dot]

theorem brR_nonneg (r : ℝ) (x : X d) : 0 ≤ brR r x :=
  Real.sqrt_nonneg _

theorem abs_le_brR (r : ℝ) (x : X d) : |r| ≤ brR r x := by
  rw [brR_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem le_brR (r : ℝ) (x : X d) : r ≤ brR r x :=
  (le_abs_self r).trans (abs_le_brR r x)

theorem brR_pos {r : ℝ} (hr : 0 < r) (x : X d) : 0 < brR r x :=
  hr.trans_le (le_brR r x)

theorem len_le_brR (r : ℝ) (x : X d) : len x ≤ brR r x := by
  rw [brR_eq]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

theorem norm_le_brR (r : ℝ) (x : X d) : ‖x‖ ≤ brR r x :=
  (norm_le_len x).trans (len_le_brR r x)

theorem sq_brR (r : ℝ) (x : X d) : brR r x ^ 2 = r^2 + dotProduct x x := by
  rw [← len_sq_dot, brR_eq, Real.sq_sqrt (by positivity)]

@[simp]
theorem brR_zero : brR r (0 : X d) = |r| := by
  simp [brR, Real.sqrt_sq_eq_abs]

@[simp]
theorem brR_zero_left : brR 0 x = len x := by
  simp [brR_eq, Real.sqrt_sq_eq_abs]

theorem brR_mono {r s : ℝ} (h : |r| ≤ |s|) (x : X d) : brR r x ≤ brR s x := by
  rw [brR_eq, brR_eq]
  exact Real.sqrt_le_sqrt (by gcongr ?_ + _; exact sq_le_sq.mpr h)

theorem brR_cons (r : ℝ) (x : X d) : brR r x = len (X.cons r x) := by
  rw [brR_eq, ← X.len_sq_cons, Real.sqrt_sq (len_nonneg _)]

theorem brR_add (r s : ℝ) (x y : X d) : brR (r+s) (x+y) ≤ brR r x + brR s y := by
  rw [brR_cons, brR_cons, brR_cons, X.cons_add]
  exact len_add_le ..

theorem brR_add_le (r : ℝ) (x y : X d) : brR r (x+y) ≤ brR r x + len y := by
  simpa using brR_add r 0 x y

theorem brR_le (r : ℝ) (x : X d) : brR r x ≤ |r| + len x := by
  simpa using brR_add_le r 0 x

theorem brR_smul (a r : ℝ) (x : X d) : brR (a*r) (a • x) = |a| * brR r x := by
  rw [brR_cons, brR_cons, X.cons_smul, len_smul]

@[fun_prop]
theorem continuous_brR : Continuous (brR r : X d → ℝ) := by
  simp only [funext (brR_eq r)]
  fun_prop

theorem br_pos : 0 < br x :=
  brR_pos one_pos x

theorem br_nonneg : 0 ≤ br x :=
  (br_pos x).le

theorem len_le_br : len x ≤ br x :=
  len_le_brR 1 x

theorem norm_le_br : ‖x‖ ≤ br x :=
  norm_le_brR 1 x

theorem sq_br : br x ^ 2 = 1 + dotProduct x x := by
  rw [br, sq_brR, one_pow]

@[simp]
theorem br_zero : br (0 : X d) = 1 := by
  simp [br]

theorem br_add : br (x+y) ≤ br x + br y :=
  (brR_add_le 1 x y).trans (add_le_add le_rfl (len_le_br y))

theorem br_sub : br (x-y) ≤ br x + br y := by
  rw [sub_eq_add_neg, ← br_neg y]; exact br_add ..

theorem br_le : br x ≤ 1 + len x := by
  simpa [br] using brR_le 1 x

theorem br_le_norm : br x ≤ (d+1 : ℝ) * (1+‖x‖) := by
  have hd : √(d : ℝ) ≤ d+1 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h := len_le x
  rw [Fintype.card_fin] at h
  apply (br_le x).trans
  rw [mul_add, mul_one]
  exact add_le_add (by simp) (h.trans (by gcongr))

theorem br_smul_le (a : ℝ) (x : X d) : br (a • x) ≤ max 1 |a| * br x := by
  set c := max 1 |a|
  have h : 1 ≤ c := le_max_left ..
  have h' : |a| ≤ c := le_max_right ..
  calc
    _ ≤ brR (c*1) (c • x) := by
      rw [br, brR_eq, brR_eq, len_smul, len_smul, mul_one,
        abs_of_pos (one_pos.trans_le h)]
      have := len_nonneg x
      gcongr
    _ = _ := by rw [brR_smul, br, abs_of_pos (one_pos.trans_le h)]

theorem brR_of_smul (x : X d) {r : ℝ} (hr : 0 ≤ r) : brR r (r • x) = r * br x := by
  simpa [br, abs_of_nonneg hr] using brR_smul r 1 x

theorem brR_of_div {r : ℝ} (hr : 0 < r) (x : X d) : brR r x = r * br (r⁻¹ • x) := by
  rw [← brR_of_smul _ hr.le, smul_inv_smul₀ hr.ne']

@[fun_prop]
theorem continuous_br : Continuous (br : X d → ℝ) :=
  continuous_brR 1

theorem rpow_le_of_comparable {x y K : ℝ} (hx : 0 < x) (hy : 0 < y) (hK : 0 < K)
    (hxy : x ≤ K * y) (hyx : y ≤ K * x) (r : ℝ) :
    x ^ r ≤ K ^ |r| * y ^ r := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h, ← Real.mul_rpow hK.le hy.le]
    exact Real.rpow_le_rpow hx.le hxy h
  · rw [abs_of_nonpos h, Real.rpow_neg hK.le, le_inv_mul_iff₀ (by positivity),
      ← Real.mul_rpow hK.le hx.le]
    exact Real.rpow_le_rpow_of_nonpos hy hyx h

theorem br_shift : br x ^ s ≤ (2 * br (x-y)) ^ |s| * br y ^ s := by
  have key (x y : X d) : br x ≤ 2 * br (x-y) * br y := by
    rw [two_mul, add_mul]
    have t : br x ≤ br (x-y) + br y := by simpa using br_add (x-y) y
    exact t.trans <| add_le_add (le_mul_of_one_le_right (br_nonneg _) (one_le_br _))
      (le_mul_of_one_le_left (br_nonneg _) (one_le_br _))
  refine rpow_le_of_comparable (br_pos _) (br_pos _) (mul_pos zero_lt_two (br_pos _)) (key x y) ?_ _
  rw [← neg_sub y x, br_neg]; exact key y x

/-- Peetre inequality in a scaled bracket. -/
theorem brR_shift {r : ℝ} (hr : 0 < r) (x y : X d) (s : ℝ) :
    brR r x ^ s ≤ (2 * br (r⁻¹ • (x-y))) ^ |s| * brR r y ^ s := by
  rw [brR_of_div hr, brR_of_div hr, Real.mul_rpow hr.le (br_nonneg _),
    Real.mul_rpow hr.le (br_nonneg _), smul_sub, mul_left_comm _ (r^s)]
  exact mul_le_mul_of_nonneg_left (br_shift ..) (by positivity)

end

section
variable (k l : Z d)

theorem wt_pos : 0 < wt k :=
  br_pos _

theorem wt_nonneg : 0 ≤ wt k :=
  (wt_pos k).le

theorem norm_le_wt : ‖k‖ ≤ wt k := by
  rw [← norm_lat]; exact norm_le_br _

theorem abs_apply_le_wt (i : Fin d) : |(k i : ℝ)| ≤ wt k :=
  (norm_le_pi_norm (lat k) i).trans (norm_le_br _)

theorem wt_le_norm : wt k ≤ (d+1 : ℝ) * (1+‖k‖) := by
  simpa [wt, norm_lat] using br_le_norm (lat k)

theorem sq_wt : wt k ^ 2 = 1 + ∑ i, (k i : ℝ)^2 := by
  simp [wt, sq_br, dotProduct, ← sq]

@[simp]
theorem wt_zero : wt (0 : Z d) = 1 := by
  simp [wt]

theorem wt_add : wt (k+l) ≤ wt k + wt l := by
  rw [wt, lat_add]; exact br_add ..

theorem wt_sub : wt (k-l) ≤ wt k + wt l := by
  rw [wt, lat_sub]; exact br_sub ..

theorem wt_shift (s : ℝ) : wt k ^ s ≤ (2 * wt (k-l)) ^ |s| * wt l ^ s := by
  unfold wt; rw [lat_sub]; exact br_shift ..

theorem wt_mul (s : ℝ) : wt (k+l) ^ s ≤ 2 ^ |s| * wt k ^ |s| * wt l ^ s := by
  simpa [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (wt_nonneg k)] using wt_shift (k+l) l s
end

private def latBox (x r : X d) : Finset (Z d) :=
  Fintype.piFinset fun i => Finset.Icc ⌈x i - r i⌉ ⌊x i + r i⌋

private theorem mem_latBox {x r : X d} {k : Z d} (h : ∀ i, |lat k i - x i| ≤ r i) :
    k ∈ latBox x r := by
  unfold latBox
  refine Fintype.mem_piFinset.mpr fun i => ?_
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp (h i)
  exact ⟨sub_le_comm.mp h₂, sub_le_iff_le_add'.mp h₁⟩

theorem finite_lat (r : ℝ) (x : X d) : {k | ‖lat k - x‖ ≤ r}.Finite :=
  (latBox x (fun _ => r)).finite_toSet.subset
    fun _ h => mem_latBox (fun i => (norm_le_pi_norm _ i).trans h)

theorem finite_wt (r : ℝ) : {k : Z d | wt k ≤ r}.Finite := by
  refine (finite_lat r 0).subset fun k h => ?_
  rw [Set.mem_ofPred_eq, sub_zero]
  exact (norm_le_br _).trans h

theorem card_lat_rect (x r : X d) (hr : ∀ i, 0 ≤ r i) (t : Finset (Z d))
    (ht : ∀ k ∈ t, ∀ i, |lat k i - x i| ≤ r i) : (t.card : ℝ) ≤ ∏ i, (1 + 2 * r i) := by
  have sub : t ⊆ latBox x r := fun k hk => mem_latBox (ht k hk)
  apply (Nat.cast_le.mpr (Finset.card_le_card sub)).trans
  rw [latBox, Fintype.card_piFinset, Nat.cast_prod]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_eq_max, Int.cast_max]
  push_cast
  exact max_le (by linarith only [Int.le_ceil (x i-r i), Int.floor_le (x i+r i)])
    (by have := hr i; positivity)

theorem card_lat {r : ℝ} (hr : 0 ≤ r) (x : X d) (t : Finset (Z d))
    (ht : ∀ k ∈ t, ‖lat k - x‖ ≤ r) : (t.card : ℝ) ≤ (2*r+1)^d := by
  simpa [add_comm] using card_lat_rect x (fun _ => r) (fun _ => hr) t
    (fun k hk i => (norm_le_pi_norm _ i).trans (ht k hk))

private theorem card_lat' {r : ℝ} (hr : 1 ≤ r) (x : X d) (t : Finset (Z d))
    (ht : ∀ k ∈ t, ‖lat k - x‖ ≤ r) : (t.card : ℝ) ≤ (3*r)^d :=
  (card_lat (zero_le_one.trans hr) x t ht).trans (by gcongr; linarith only [hr])

theorem card_wt {r : ℝ} (hr : 0 ≤ r) (t : Finset (Z d)) (ht : ∀ k ∈ t, wt k ≤ r) :
    (t.card : ℝ) ≤ (3*r)^d := by
  rcases Finset.eq_empty_or_nonempty t with rfl | ⟨k, hk⟩
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  refine card_lat' ((one_le_wt k).trans (ht k hk)) 0 t fun l hl => ?_
  rw [sub_zero]
  exact (norm_le_br _).trans (ht _ hl)

theorem integrable_br {s : ℝ} (hs : s < -(d : ℝ)) :
    Integrable (fun x : X d => br x ^ s) := /-impl-/ by
  have hdim : (Module.finrank ℝ (X d) : ℝ) < -s := by
    rw [Module.finrank_fin_fun]
    simpa only [neg_neg] using neg_lt_neg hs
  refine (integrable_rpow_neg_one_add_norm_sq hdim).mono'
    (Continuous.aestronglyMeasurable (continuous_br.rpow_const fun x =>
      Or.inl (br_pos x).ne')) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (br_nonneg x) s), neg_neg, br, brR_eq, one_pow,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show 1/2*s = s/2 by ring]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr; exact norm_le_len x)
    (by linarith only [hs, Nat.cast_nonneg (α := ℝ) d])

theorem mass_br (d : ℕ) {s : ℝ} (hs : s < -(d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X d) {r : ℝ}, 0 < r →
      Mass volume (fun y => br (r⁻¹ • (y-x)) ^ s) (C*r^d) := /-impl-/ by
  let f : X d → ℝ := fun x => ‖br x ^ s‖
  refine ⟨max 1 (∫ x, f x), by positivity, fun x r hr =>
    ⟨((integrable_br hs).comp_smul (inv_ne_zero hr.ne')).comp_sub_right x, ?_⟩⟩
  change (∫ y, f (r⁻¹ • (y-x))) ≤ _
  rw [integral_sub_right_eq_self (fun z => f (r⁻¹ • z)) x,
    Measure.integral_comp_inv_smul_of_nonneg _ f hr.le, smul_eq_mul, mul_comm,
    Module.finrank_fin_fun]
  gcongr
  exact le_max_right ..

/-- Lattice mass of the shifted bracket. To bound the sum where that bracket
is at least `b`, peel off a shell from the minimum `q` to `a*q`. Choose `a`
so the remaining tail costs at most half our target bound. -/
theorem sumBd_brR (d : ℕ) {s : ℝ} (hs : s < -(d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X d) {r : ℝ}, 1 ≤ r →
      SumBd (fun k => brR r (lat k - x) ^ s) (C*r^(s+d)) := /-impl-/ by
  have e : s+d < 0 := by linarith
  obtain ⟨a, ha, decay⟩ : ∃ a : ℝ, 1 ≤ a ∧ a^(s+d) ≤ 1/2 := by
    have h := tendsto_rpow_neg_atTop (neg_pos.mpr e)
    rw [neg_neg] at h
    exact ((eventually_ge_atTop _).and (h.eventually (ge_mem_nhds (by norm_num)))).exists
  let C := (3*a)^d
  refine ⟨2*C, by positivity, fun x r hr => SumBd.of_nonneg
    (fun _ => Real.rpow_nonneg (brR_nonneg ..) _) (fun t => ?_)⟩
  let w (k) := brR r (lat k - x)
  suffices ∀ b : ℝ, 1 ≤ b → (∀ k ∈ t, b ≤ w k) → ∑ k ∈ t, w k ^ s ≤ 2*C*b^(s+d) from
    this r hr (fun _ _ => le_brR ..)
  induction t using Finset.strongInductionOn with | _ t ih =>
  intro b hb ht
  rcases Finset.eq_empty_or_nonempty t with rfl | h
  · rw [Finset.sum_empty]; positivity
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image t w h
  let q := w k
  have hq := hb.trans (ht k hk)
  have qp : 0 < q := one_pos.trans_le hq
  let P (l) := w l ≤ a*q
  rw [← Finset.sum_filter_add_sum_filter_not _ P]
  have hqa : q ≤ a*q := le_mul_of_one_le_left qp.le ha
  suffices _ ≤ C*q^(s+d) + C*q^(s+d) by
    refine this.trans ?_
    rw [← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (one_pos.trans_le hb) (ht k hk) e.le) (by positivity)
  apply add_le_add
  · -- Shell q ≤ w ≤ aq
    have card := card_lat' (hq.trans hqa) x (t.filter P) (fun _ hl =>
      (norm_le_brR r _).trans (Finset.mem_filter.mp hl).2)
    have hn : s ≤ 0 := hs.le.trans (neg_nonpos.mpr (Nat.cast_nonneg _))
    apply le_trans (Finset.sum_le_card_nsmul _ _ _ (fun l hl =>
      Real.rpow_le_rpow_of_nonpos qp (hmin l (Finset.mem_filter.mp hl).1) hn))
    rw [nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right card (by positivity))
    rw [Real.rpow_add qp, Real.rpow_natCast, ← mul_assoc 3, mul_pow]
    exact le_of_eq (by unfold C; ring)
  · -- Remaining tail
    apply le_trans (ih _ (Finset.filter_ssubset.mpr ⟨k, hk, not_not.mpr hqa⟩) _ (hq.trans hqa)
      (fun l hl => le_of_not_ge (Finset.mem_filter.mp hl).2))
    rw [Real.mul_rpow (by positivity) qp.le]
    calc
      _ ≤ 2*C * (1/2 * q^(s+d)) := by gcongr
      _ = _ := by ring

theorem sumBd_br (d : ℕ) {s : ℝ} (hs : s < -(d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X d) {r : ℝ}, 1 ≤ r →
      SumBd (fun k => br (r⁻¹ • (lat k - x)) ^ s) (C*r^d) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := sumBd_brR d hs
  refine ⟨C, hC, fun x r hr t => ?_⟩
  have hr' := one_pos.trans_le hr
  apply le_of_mul_le_mul_left _ (show 0 < r^s by positivity)
  rw [Finset.mul_sum, mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hr']
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (h x hr t)
  dsimp only
  rw [brR_of_div hr', Real.mul_rpow hr'.le (br_nonneg _), norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hr'.le s)]

theorem summable_wt {s : ℝ} (hs : s < -(d : ℝ)) :
    Summable (fun k : Z d => wt k ^ s) := /-impl-/ by
  obtain ⟨_, _, h⟩ := sumBd_br d hs
  simpa [wt] using (h 0 le_rfl).summable

end

open Mathlib.Meta.Positivity Lean Meta Qq

/-- Japanese bracket weights are positive. -/
@[positivity br _, wt _]
meta def evalWeight : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with | none => pure .none | some _ => do
    match u, α, e with
    | 0, ~q(ℝ), ~q(@br $d $x) =>
      assumeInstancesCommute
      return .positive q(br_pos $x)
    | 0, ~q(ℝ), ~q(@wt $d $k) =>
      assumeInstancesCommute
      return .positive q(wt_pos $k)
    | _, _, _ => throwError "not a weight"

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
