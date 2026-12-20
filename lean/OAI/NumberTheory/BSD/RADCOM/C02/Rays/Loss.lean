module
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Active
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Piece

/-!
# Admissible depth losses
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Fan MeasureTheory Witt Filter Topology Set
open Tape (limFilter)

/-- Depth errors acceptable on dial. -/
structure Loss (p : Nat.Primes) (e : ℕ → ℝ → ℝ) : Prop where
  ok : ∀ᶠ n in limFilter,
    IntegrableOn (e n) (dial p) dR ∧ ∀ r ∈ dial p, 0 ≤ e n r
  small : Tendsto (fun n => (∫ r in dial p, e n r ∂dR) / Tape.n n) limFilter (𝓝 0)

variable {p : Nat.Primes}

lemma Loss.zero : Loss p (fun _ _ => 0) where
  ok := .of_forall fun _ => ⟨integrable_zero .., fun _ _ => le_rfl⟩
  small := by simp

lemma Loss.add {e e'} (h : Loss p e) (h' : Loss p e') :
    Loss p (fun n r => e n r + e' n r) where
  ok := by
    filter_upwards [h.ok,h'.ok] with n h h'
    exact ⟨h.1.add h'.1, fun r hr => add_nonneg (h.2 _ hr) (h'.2 _ hr)⟩
  small := by
    rw [← add_zero (0:ℝ)]
    refine (h.small.add h'.small).congr' ?_
    filter_upwards [h.ok,h'.ok] with n h h'
    rw [integral_add h.1 h'.1, add_div]

lemma Loss.const {e : ℕ → ℝ} (hn : ∀ n, 0 ≤ e n)
    (h : Tendsto (fun n => e n / Tape.n n) limFilter (𝓝 0)) :
    Loss p (fun n _ => e n) where
  ok := .of_forall fun _ => ⟨integrableOn_const (dial_finite _).ne, fun _ _ => hn _⟩
  small := by
    simp only [setIntegral_const, smul_eq_mul, mul_div_assoc]
    simpa using h.const_mul (dR.real (dial p))

lemma Loss.sum {ι : Type*} {e : ι → ℕ → ℝ → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Loss p (e i)) : Loss p (fun n r => ∑ i ∈ s, e i n r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (p:=p)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

lemma dR_mesh (n : ℕ) (f : Mesh p n → ℝ) :
    Mesh.avg f = ∫ r in dial p, f (Mesh.snap p n r) ∂dR :=
  (setIntegral_dR _ measurableSet_Ico).symm

lemma int_mesh (n : ℕ) (f : Mesh p n → ℝ) :
    IntegrableOn (fun r => f (Mesh.snap p n r)) (dial p) dR :=
  (integrableOn_dR _ measurableSet_Ico).mpr (Mesh.integrable_step f)

def meshLoss (p : Nat.Primes) (t : ℝ) (n : ℕ) : ℝ :=
  t + p.val * |Tape.n n * t - nominal p t n|

lemma mesh_loss (p : Nat.Primes) {t} (ht : 0 ≤ t) :
    Loss p (fun n _ => meshLoss p t n) := by
  refine .const (fun n => by unfold meshLoss; positivity) ?_
  have h := ((tendsto_nominal p ht).const_sub t).abs.const_mul (p.val:ℝ)
  rw [sub_self, abs_zero, mul_zero] at h
  rw [← add_zero (0:ℝ)]
  refine ((Tape.tendsto_const_div_n t).add h).congr (fun n => ?_)
  rw [meshLoss, add_div, mul_div_assoc, ← abs_of_pos (Tape.n_pos_real n),
    ← abs_div, abs_of_pos (Tape.n_pos_real n), sub_div, mul_div_cancel_left₀ _ (Tape.n_pos_real n).ne']

lemma mesh_loss_spec {t} (ht : 0 ≤ t) (n : ℕ) {r} (hr : r ∈ dial p) :
    |Tape.n n * t * r - (Mesh.snap p n r).depth t| ≤ meshLoss p t n := by
  let m := Mesh.snap p n r
  refine (abs_sub_le _ (m.r * (Tape.n n * t)) _).trans (add_le_add ?_ ?_)
  · obtain ⟨lo,hi⟩ := Mesh.snap_mem n hr
    rw [mul_comm _ r, ← sub_mul, abs_of_nonneg
      (mul_nonneg (sub_nonneg.mpr lo) (mul_nonneg (by positivity) ht)),
      ← mul_assoc]
    apply mul_le_of_le_one_left ht
    rw [← le_div_iff₀ (Tape.n_pos_real n), sub_le_iff_le_add']
    exact hi.le
  · rw [Mesh.depth_eq, ← mul_sub, abs_mul, abs_of_pos (Mesh.r_pos _)]
    exact mul_le_mul_of_nonneg_right m.r_lt.le (abs_nonneg _)

end OAI.NumberTheory.BSD.RADCOM.Rays
