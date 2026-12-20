module

public import OAI.NumberTheory.BSD.C11.B.Ramp
public import OAI.NumberTheory.BSD.C11.B.Box
public import OAI.NumberTheory.BSD.C11.B.Safety
public import OAI.NumberTheory.BSD.C09.Quaternion.Schur
import OAI.NumberTheory.BSD.C05.Energy.Limit.FeePenalty
import OAI.NumberTheory.BSD.C11.B.BoundedEnergy
import OAI.NumberTheory.BSD.C11.B.CallBound
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Stability of vertical pressure

To control vertical pressure on boost perturbations of cylinder tests,
we combine convexity and EI. A uniform lower bound is used here for the
Euler across the two tests (`tail_bound`).
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Surge
open QHerm HeckeWeil.AR C10 Filter
open scoped RealInnerProductSpace Matrix.Norms.Frobenius Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Cylinder hypothesis independent of Euler forms. -/
public structure Cylinder {L M : Type*} [RankLat L] [RankLat M]
    (D : QDegree ι L) (E : QDegree (ι ⊕ κ) M) (f : BoundedLatticeHom L M) : Prop where
  len (U) : len (f U) = len U
  reg {U} : D.reg U → E.reg (f U)
  cut {U} (h : D.reg U) (x : QCol (ι ⊕ κ)) :
    (E.d (f U)).eval x = (D.d U).eval (x.submatrix Sum.inl id)
  press (Y : QHerm ι) (hy : 0 ≤ Y) (s : ℝ)
      (p : Penalty L) (hp : ∀ U ∈ p, D.reg U) :
    (E.scalar (Y.block 0 0) (block_zero_nonneg.mpr ⟨hy,le_rfl⟩)).pressure s (p.push f) =
      (D.scalar Y hy).pressure s p

omit [Fintype ι] [Fintype κ] in
public lemma rankOne_extend (x : QCol ι) :
    rankOne (Matrix.fromRows x (0 : QCol κ)) = (rankOne x).block 0 0 := by
  rw [← block_rankOne]
  simp

section
variable (y : ι → QCol ι) (m : ℕ)

lemma flat_block : flat m y = (pile y).block 0 0 := by
  classical
  unfold flat pile attach
  simp only [map_zero,rankOne_extend]
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext (i|i) (j|j) : 2 <;> simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,ih,← block_add]
    simp

lemma trace_tall : (tall m y).trace = 2 * (pile y).trace := by
  rw [tall,trace_pile,trace_pile,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tail,attach_add,add_zero,zero_add,norm_attach_sq,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul,
    ← mul_assoc, count_t,one_mul,two_mul]

end

namespace Ramp

/-- Input for vertical pressure stability. -/
public structure Climb (R : Ramp ι) (a : ℝ) (β : Set.Ioc (0:ℝ) 1) : Prop where
  cyl (m) : Cylinder R.low.D (R.up m).D (R.lift m)
  box (m) : BoxField a (R.up m).D (R.up m).W
  bonus (m) : (R.up m).D.BonusEI β (R.up m).e
  tail_bound (y : ι → QCol ι) :
    ∃ C, ∀ m, -C ≤ (R.up m).e (high m y) (pureTail m y)

namespace Climb

variable {R : Ramp ι} {a : ℝ} {β : Set.Ioc (0:ℝ) 1} (h : R.Climb a β)
  (m : ℕ) (y : ι → QCol ι)
include h

lemma total_eq : total (R.up m).L = total R.low.L := by simpa using (h.cyl m).len ⊤

public lemma value {U} (hu : R.low.D.reg U) :
    (R.dUp m y).d (R.lift m U) = (R.d y).d U := by
  simp [dUp,d,high,pile,QDegree.d_scalar,inner_sum,(h.cyl m).cut hu,plus]

lemma orth {U} (hu : R.low.D.reg U) :
    ⟪pureTail m y, (R.up m).D.d (R.lift m U)⟫ = 0 := by
  rw [real_inner_comm]
  simp [pureTail,pile,inner_sum,(h.cyl m).cut hu,tail]

variable (p : Penalty R.low.L)

abbrev charge (Z : QHerm (big m ι)) (hz : 0 ≤ Z) :=
  ((R.up m).D.scalar Z hz).fee (R.lift m ∘ p.target) p.weight

abbrev floor := (R.d y).fee p.target p.weight
abbrev deck := charge m p (flat m y) (flat_nonneg m y)
abbrev peak := charge m p (high m y) (high_nonneg m y)
abbrev ridge := charge m p (tall m y) (tall_nonneg m y)

lemma fin (Z : QHerm (big m ι)) (hz : 0 ≤ Z) : (charge m p Z hz).Finite :=
  (((h.box m).bounded_scalar Z hz).fee _ _).finite

lemma peak_ge (s : ℝ) : (floor y p).call s ≤ (peak m y p).call s := by
  apply Degree.call_le
  intro U hU
  apply le_trans _ ((peak m y p).le_call ((h.cyl m).reg hU) s)
  apply le_of_eq
  change _ = ((R.dUp m y).fee (R.lift m ∘ p.target) p.weight).d (R.lift m U) - _
  rw [floor, Degree.d_fee_eq (R.d y) _ _ hU,
    Degree.d_fee_eq _ _ _ ((h.cyl m).reg hU), h.value m y hU]
  simp only [Degree.receipt, Function.comp_apply, ← map_inf (R.lift m), (h.cyl m).len]

lemma same_top : (peak m y p).d ⊤ = (deck m y p).d ⊤ := by
  unfold peak deck charge
  rw [Degree.d_fee_eq _ _ _ (Degree.reg_top _),Degree.d_fee_eq _ _ _ (Degree.reg_top _)]
  simp [(h.box m).top]

variable (hp : ∀ U ∈ p, R.low.D.reg U)
include hp

lemma deck_eq : (deck m y p).call = (floor y p).call := by
  funext s
  have k := (h.cyl m).press (pile y) (pile_nonneg _) (p.mass - s) p hp
  simp only [Degree.pressure_push_eq_fee] at k
  simp only [Degree.pressure_eq_fee,sub_sub_cancel, ← flat_block] at k
  exact k

lemma energy :
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) ∧
      ∀ n, (peak n y p).energy - (deck n y p).energy ≤ g n := by
  obtain ⟨C,hC⟩ := h.tail_bound y
  let B := (a * (2 * (pile y).trace) + Degree.volumeFee p.weight)^2 * total R.low.L / 2
  refine ⟨fun n => t n * B + t n * (1 - t n) * C, ?_, ?_⟩
  · simpa using (t_tendsto.mul_const B).add ((t_tendsto.mul (t_tendsto.const_sub 1)).mul_const C)
  intro n
  have hb : (ridge n y p).energy ≤ B := by
    apply le_trans (((h.box n).bounded_scalar _ (tall_nonneg n y)).fee _ _).energy_le
    rw [trace_tall, h.total_eq]

  have ht := (t_pos n).le
  have ht' := (t_lt_one n).le
  have hs := mul_nonneg ht (sub_nonneg.mpr ht')
  have hu i := hp _ (p.target_mem i)
  have z := (h.bonus n).safety (high_nonneg n y)
    (smul_nonneg hs (pureTail_nonneg n y))
    (flat_nonneg _ _) (tall_nonneg _ _) ht ht' (balance n y)
    (u := R.lift n ∘ p.target) (fun i => (h.cyl n).reg (hu i))
    p.weight_nonneg
    (fun i => by rw [Function.comp_apply, real_inner_smul_left,h.orth n y (hu i), mul_zero])
  rw [map_smul, smul_eq_mul] at z
  change (peak n y p).energy + _ ≤
    _ * (deck n y p).energy + _ * (ridge n y p).energy at z
  have hd : 0 ≤ (deck n y p).energy := (h.fin ..).energy_nonneg
  beta_reduce
  cash only [z, mul_le_mul_of_nonneg_left (hC n) hs, mul_nonneg ht hd,
    mul_le_mul_of_nonneg_left hb ht]

lemma call (s : ℝ) :
    Tendsto (fun n => (peak n y p).call s) atTop (𝓝 ((floor y p).call s)) := by
  obtain ⟨g,c,hg⟩ := h.energy y p hp
  have c' : Tendsto (fun n => Real.sqrt (4 * (total R.low.L + 1) * g n)) atTop (𝓝 0) := by
    simpa using (c.const_mul (4 * (total R.low.L + 1))).sqrt
  refine tendsto_sub_nhds_zero_iff.mp (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds c' (fun n => sub_nonneg.mpr (h.peak_ge n y p s)) fun n => ?_)
  have k : (deck n y p).call ≤ (peak n y p).call := by
    rw [h.deck_eq _ _ _ hp]
    exact h.peak_ge n y p
  apply Real.le_sqrt_of_sq_le
  rw [← h.deck_eq n y p hp]
  apply le_trans ((h.fin ..).call_gap_le rfl (h.same_top ..) k s)
  rw [h.total_eq]
  have hv := total_nonneg R.low.L
  exact mul_le_mul_of_nonneg_left (hg n) (by positivity)

public lemma vert (s : ℝ) :
    Tendsto (fun n => (R.dUp n y).pressure s (p.push (R.lift n)))
      atTop (𝓝 ((R.d y).pressure s p)) := by
  simp only [Degree.pressure_push_eq_fee]
  rw [Degree.pressure_eq_fee]
  exact h.call y p hp _

end Climb
end Ramp
end OAI.NumberTheory.BSD.C11.Surge
