module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Bins
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Tactic

/-!
# Geometry of the regular bins

* Bin count and width bounds.
* Open sector characterization.
* Negative and positive input bins.
-/

public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

theorem count_pos : 0 < p.count := by
  rw [count_eq]
  exact Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) p.U_pos) p.wf_pos)

theorem mesh_pos : 0 < p.mesh :=
  div_pos (mul_pos (by norm_num) p.U_pos) (Nat.cast_pos.mpr p.count_pos)

theorem mesh_le : p.mesh ≤ p.wf := by
  rw [mesh, div_le_iff₀ (Nat.cast_pos.mpr p.count_pos), mul_comm p.wf,
    ← div_le_iff₀ p.wf_pos]
  rw [count_eq]
  exact Nat.le_ceil _

theorem card_bin : Fintype.card p.Bin = p.count + 3 := Fan.Bin.card

theorem card_bin_le : (Fintype.card p.Bin : ℝ) ≤ p.B ^ 381 := by
  rw [p.card_bin, count_eq]
  pulse_bound p

theorem wf_lt_g : p.wf < p.g := by pulse_bound p

theorem cut_zero : p.fan.cut 0 = -p.U := by simp [fan]

theorem cut_last : p.fan.cut (Fin.last _) = p.U := by
  change -p.U + p.mesh * (p.count : ℝ) = _
  rw [mesh, div_mul_cancel₀ _ (Nat.cast_pos.mpr p.count_pos).ne']
  ring

variable {p} {P : Plane}

namespace Bin

variable {i : p.Bin}

private theorem reg_iff : i.reg ↔ ∃ j, i = Fan.Bin.mid j := by
  cases i <;> simp [reg]
  exact ⟨_, rfl⟩

theorem reg.length (h : i.reg) : i.hi - i.lo = p.mesh := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp [hi, lo, fan]
  ring

theorem reg.lo_lt_hi (h : i.reg) : i.lo < i.hi :=
  sub_pos.mp <| h.length.symm ▸ p.mesh_pos

theorem reg.neg_U_le_lo (h : i.reg) : -p.U ≤ i.lo := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  rw [← cut_zero]
  exact p.fan.mono (Fin.zero_le _)

theorem reg.hi_le_U (h : i.reg) : i.hi ≤ p.U := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  rw [← cut_last]
  exact p.fan.mono (Fin.le_last _)

theorem reg.abs_le (h : i.reg) {t : ℝ} (ht : t ∈ i.I) : |t| ≤ p.U :=
  _root_.abs_le.mpr ⟨h.neg_U_le_lo.trans ht.1, ht.2.trans h.hi_le_U⟩

theorem reg.dist_le (h : i.reg) {t u : ℝ} (ht : t ∈ i.I) (hu : u ∈ i.I) :
    |t - u| ≤ p.wf := by
  refine le_trans ?_ p.mesh_le
  rw [← h.length, abs_sub_le_iff]
  exact ⟨sub_le_sub ht.2 hu.1, sub_le_sub hu.2 ht.1⟩

private theorem inner_x : ⟪p.fan.x, P⟫ = P 0 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

private theorem inner_y : ⟪p.fan.y, P⟫ = P 1 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

/-- For regular bins, the open sector is exactly the open interval of
slopes in the positive-horizontal half-plane. -/
theorem reg.sector_iff (h : i.reg) :
    P ∈ i.sector ↔ 0 < P 0 ∧ slope P ∈ Ioo i.lo i.hi := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y,
    slope, mem_Ioo, lo, hi]
  refine and_congr_right fun h => ?_
  rw [lt_div_iff₀ h, div_lt_iff₀ h]

theorem reg.sector (h : i.reg) (hP : P ∈ i.sector) :
    0 < P 0 ∧ slope P ∈ i.I :=
  (h.sector_iff.mp hP).imp_right fun h => ⟨h.1.le, h.2.le⟩

theorem reg.cover (h : i.reg) (hP : 0 < P 0) (hs : slope P ∈ i.I) :
    P ∈ p.fan.cover i := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp only [Fan.cover, mem_ofPred_eq, inner_x, inner_y]
  exact ⟨hP.le, (le_div_iff₀ hP).mp hs.1, (div_le_iff₀ hP).mp hs.2⟩

theorem reg_of_mem (h : P ∈ i.sector) (hs : 0 < P 0) (hb : |slope P| ≤ p.U) :
    i.reg := by
  cases i with
  | back =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x] at h
    exact (not_lt_of_ge hs.le h).elim
  | low =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y, cut_zero] at h
    exact (not_lt_of_ge ((le_div_iff₀ hs).mp (abs_le.mp hb).1) h.2).elim
  | mid => trivial
  | high =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y, cut_last] at h
    exact (not_lt_of_ge ((div_le_iff₀ hs).mp (abs_le.mp hb).2) h.2).elim

theorem acceptX (h : i.reg) {t : ℝ} (ht : t ∈ i.I) (ht' : t ≤ -(2 * p.g)) : i.AcceptX := by
  refine ⟨h, ?_⟩
  linarith only [ht.1, ht', h.length, p.mesh_le, p.wf_lt_g]

theorem acceptY (h : i.reg) {t : ℝ} (ht : t ∈ i.I) (ht' : 2 * p.g ≤ t) : i.AcceptY := by
  refine ⟨h, ?_⟩
  linarith only [ht.2, ht', h.length, p.mesh_le, p.wf_lt_g]

end Bin

/-- Every bounded slope is covered by a regular bin (closed interval;
coverage is not claimed for open sectors). -/
theorem exists_reg_bin (p : Params q) {t : ℝ} (h : |t| ≤ p.U) :
    ∃ i : p.Bin, i.reg ∧ t ∈ i.I := by
  by_contra! hall
  have step (j : Fin p.count) (hj : p.fan.cut j.castSucc ≤ t) : p.fan.cut j.succ < t :=
    lt_of_not_ge fun h' => hall (.mid j) trivial ⟨hj, h'⟩
  have all (j : Fin (p.count + 1)) : p.fan.cut j ≤ t := by
    induction j using Fin.induction with
    | zero => rw [cut_zero]; exact (abs_le.mp h).1
    | succ i hi => exact (step i hi).le
  let j : Fin p.count := ⟨p.count - 1, Nat.sub_lt p.count_pos (by decide)⟩
  have heq : j.succ = Fin.last _ := Fin.ext (Nat.sub_add_cancel p.count_pos)
  have := step j (all _)
  rw [heq, cut_last] at this
  exact not_lt_of_ge (abs_le.mp h).2 this

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
