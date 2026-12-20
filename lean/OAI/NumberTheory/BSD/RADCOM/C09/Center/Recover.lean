module

public import OAI.NumberTheory.BSD.RADCOM.C09.Center.Centering
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Existence

/-!
# Recovery sequences

With a total order on vertices any matrix admits a centering sequence
with that order, using long wave windows on forward edges.
We keep zero edges zero, and use an absolute error tolerance
(to allow varying the target matrix).
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09
open Filter
open scoped Quaternion Topology

namespace Packet

private lemma exists_recover (x : ℍ) (n : ℕ) :
    ∃ p : Packet, p.q = x ∧ p.b = 8 * ‖x‖ ∧ p.δ ≤ 1 / (n+1 : ℝ) ∧
      p.comass ≤ 1 / (n+1 : ℝ) ∧ (x = 0 → p = 0) := by
  have h : 0 < 1 / (n+1 : ℝ) := by positivity
  by_cases hx : x = 0
  · subst x; exact ⟨0, by simp; positivity⟩
  obtain ⟨p,hq,hb,he,hm⟩ := exists_small x h
  exact ⟨p, hq, hb, he.le, hm.le, fun h => (hx h).elim⟩

/-- Forward packet with given mixed degree and small δ and comass. -/
def recover (x : ℍ) (n : ℕ) : Packet :=
  (exists_recover x n).choose

@[simp] lemma q_recover (x : ℍ) (n : ℕ) : (recover x n).q = x :=
  (exists_recover x n).choose_spec.1

@[simp] lemma b_recover (x : ℍ) (n : ℕ) : (recover x n).b = 8 * ‖x‖ :=
  (exists_recover x n).choose_spec.2.1

lemma δ_recover_le (x : ℍ) (n : ℕ) : (recover x n).δ ≤ 1 / (n+1 : ℝ) :=
  (exists_recover x n).choose_spec.2.2.1

lemma comass_recover_le (x : ℍ) (n : ℕ) : (recover x n).comass ≤ 1 / (n+1 : ℝ) :=
  (exists_recover x n).choose_spec.2.2.2.1

@[simp] lemma recover_zero (n : ℕ) : recover 0 n = 0 :=
  (exists_recover 0 n).choose_spec.2.2.2.2 rfl

lemma tendsto_δ_recover (x : ℍ) :
    Tendsto (fun n => (recover x n).δ) atTop (𝓝 0) :=
  squeeze_zero (fun _ => δ_nonneg _) (δ_recover_le x)
    tendsto_one_div_add_atTop_nhds_zero_nat

lemma tendsto_comass_recover (x : ℍ) :
    Tendsto (fun n => (recover x n).comass) atTop (𝓝 0) :=
  squeeze_zero (fun _ => comass_nonneg _) (comass_recover_le x)
    tendsto_one_div_add_atTop_nhds_zero_nat

end Packet

variable {ι : Type} {a : ℕ}

namespace Edges

/-- Recovery packets. Tied ranks have no packet on their edge. -/
def recover (r : ι → ℕ) (D : HMat ι) (n : ℕ) : Edges ι Packet where
  toFun i j :=
    if r i < r j then Packet.recover (D j i) n
    else if r j < r i then star (Packet.recover (D i j) n)
    else 0
  diag _ := by simp
  flip i j := by
    rcases lt_trichotomy (r i) (r j) with h|h|h
    · simp [h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, not_lt.mpr h.le]

variable {r : ι → ℕ}

lemma recover_forward (D : HMat ι) (n : ℕ) {i j} (h : r i < r j) :
    recover r D n i j = Packet.recover (D j i) n := ite_eq_left h

lemma recover_backward (D : HMat ι) (n : ℕ) {i j} (h : r j < r i) :
    recover r D n i j = star (Packet.recover (D i j) n) := by
  rw [← flip, recover_forward D n h]

lemma recover_tie (D : HMat ι) (n : ℕ) {i j} (h : r i = r j) :
    recover r D n i j = 0 := by simp [recover, h]

lemma recover_of_zero (r : ι → ℕ) {D : HMat ι} (n : ℕ) {i j} (h : D j i = 0) :
    recover r D n i j = 0 := by
  have h' : D i j = 0 := by rw [← D.star_apply, h, star_zero]
  simp [recover, h, h']

lemma q_recover (hr : r.Injective) (D : HMat ι) (n : ℕ) {i j} (hij : i ≠ j) :
    (recover r D n i j).q = D j i := by
  rcases lt_or_gt_of_ne (hr.ne hij) with h|h
  · simp [recover_forward D n h]
  · simp [recover_backward D n h, HMat.star_apply]

lemma δ_recover_le (r : ι → ℕ) (D : HMat ι) (n : ℕ) (i j : ι) :
    (recover r D n i j).δ ≤ 1 / (n+1 : ℝ) := by
  rcases lt_trichotomy (r i) (r j) with h|h|h
  · rw [recover_forward D n h]
    exact Packet.δ_recover_le ..
  · rw [recover_tie D n h, Packet.δ_zero]
    positivity
  · rw [recover_backward D n h, Packet.δ_star]
    exact Packet.δ_recover_le ..

lemma comass_recover_le (D : HMat ι) (n : ℕ) {i j} (h : r i ≤ r j) :
    (recover r D n i j).comass ≤ 1 / (n+1 : ℝ) := by
  rcases h.lt_or_eq with h|h
  · rw [recover_forward D n h]
    exact Packet.comass_recover_le ..
  · rw [recover_tie D n h, Packet.comass_zero]
    positivity

variable [Finite ι]

lemma tendsto_err_recover {α : Type*} {l : Filter α}
    (r : ι → ℕ) (D : α → HMat ι) {n : α → ℕ} (hn : Tendsto n l atTop) :
    Tendsto (fun x => (recover r (D x) (n x)).err r) l (𝓝 0) := by
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp hn
  rw [tendsto_err_iff]
  constructor
  · exact fun i j => squeeze_zero (fun _ => Packet.δ_nonneg _)
      (fun x => δ_recover_le r (D x) (n x) i j) ht
  · exact fun _ _ hij => squeeze_zero (fun _ => Packet.comass_nonneg _)
      (fun x => comass_recover_le (D x) (n x) hij) ht

lemma coeff_recover (ha : 0 < a) (hr : r.Injective) (D : HMat ι) (n : ℕ) :
    (recover r D n).coeff a (widths a D) = D := by
  apply HMat.ext_apply
  intro j i
  by_cases h : i = j
  · subst j; rw [coeff_diag, coe_widths_div ha]
  · rw [coeff_of_ne _ _ _ (Ne.symm h), q_recover hr D n h]

lemma centering_recover (ha : 0 < a) (hr : r.Injective) (D : HMat ι) :
    Centering a atTop r (recover r D) (fun _ => widths a D) D where
  err := tendsto_err_recover r (fun _ => D) tendsto_id
  coeff := by simp only [coeff_recover ha hr]; exact tendsto_const_nhds

end Edges
end OAI.NumberTheory.BSD.RADCOM.C09
