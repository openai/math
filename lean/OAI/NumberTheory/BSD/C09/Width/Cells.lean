module

public import OAI.NumberTheory.BSD.C08.Diag.Cost
public import OAI.NumberTheory.BSD.C08.Diag.Profile

namespace OAI.NumberTheory.BSD

open Filter Topology Function

variable {G : PhaseGroup}

namespace Profile

/-- Early translates have support disjoint from any fixed profile. -/
public theorem disjoint_tr_early (P Q : Profile G) :
    ∃ b, ∀ x : Z G, x.t ≤ b → Disjoint P (Q.tr x) := by
  obtain ⟨a, ha⟩ := (P.compact.image Z.continuous_t).bddBelow
  obtain ⟨b, hb⟩ := (Q.compact.image Z.continuous_t).bddAbove
  refine ⟨a - b - 1, fun x hx R hP hQ z => ?_⟩
  change R z ≤ 0
  by_contra! hz
  have hp : P z ≠ 0 := (hz.trans_le (hP z)).ne'
  have hq : Q (z * x⁻¹) ≠ 0 := (hz.trans_le (hQ z)).ne'
  have h1 := ha ⟨_, subset_tsupport _ hp, rfl⟩
  have h2 := hb ⟨_, subset_tsupport _ hq, rfl⟩
  rw [Z.t_mul, Z.t_inv] at h2
  linarith only [h1, h2, hx]

theorem cells_tr_aux (P : Profile G) (n : ℕ) :
    ∃ z : Fin n → Z G, Pairwise (fun i j => Disjoint (P.tr (z i)) (P.tr (z j))) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    have : ∀ᶠ t in atBot, ∀ i, Disjoint (P.tr (z i)) (P.tr (Z.e t)) := by
      rw [eventually_all]
      intro i
      obtain ⟨b, hb⟩ := (P.tr (z i)).disjoint_tr_early P
      filter_upwards [eventually_le_atBot b] with t ht using hb _ (by simpa)
    obtain ⟨t, ht⟩ := this.exists
    refine ⟨Fin.cons (Z.e t) z, fun i j => ?_⟩
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp
    · intro _
      simpa using (ht _).symm
    · intro _
      simpa using ht _
    · simp only [Fin.cons_succ, Ne, Fin.succ_inj]
      exact fun h => hz h

end Profile

namespace Cost.Good

variable {C : Cost G} (hc : C.Good)

include hc

/-- A cell of any sufficiently small mass. The cell and each of the
smaller profiles induce a rectangle, so the same holds if both are
translated by the same element. -/
public theorem cell {ι : Type*} [Finite ι] (P Q : ι → Profile G)
    (h : ∀ i, (Q i).Inside (P i)) :
    ∃ δ > 0, ∀ w : ℝ, 0 ≤ w → w ≤ δ →
      ∃ F, C.Regular F ∧ F.mass = w ∧ ∀ i, (P i).Rect F (Q i) := by
  have hrect : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i (F : Profile G),
      F.Thin 1 ε → (P i).Rect F (Q i) := by
    rw [eventually_all]
    intro i
    obtain ⟨ε, he, hr⟩ := (h i).rect
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds he)] with t ht
    intro F hF
    simpa using hr (hF.mono ht.le)
  obtain ⟨ε, hε, hr⟩ := (eventually_mem_nhdsWithin.and hrect).exists
  obtain ⟨H, reg, thin, pos⟩ := hc.thin ε hε
  refine ⟨H.mass, pos, fun w hw hw' => ⟨(w / H.mass) • H, hc.regular_smul reg _, ?_, ?_⟩⟩
  · rw [Profile.mass_smul, max_eq_left (div_nonneg hw pos.le), div_mul_cancel₀ _ pos.ne']
  · intro i
    exact (hr i _ thin).mono le_rfl
      (fun z => mul_le_of_le_one_left (H.nonneg z)
        (max_le (by simpa [div_le_iff₀ pos]) zero_le_one))
      le_rfl

/-- Cells inducing all given smaller profiles (up to translation),
with disjoint support and given total mass. -/
public theorem cells {ι : Type*} [Finite ι] (P Q : ι → Profile G)
    (h : ∀ i, (Q i).Inside (P i)) (w : ℝ) (hw : 0 ≤ w) :
    ∃ (n : ℕ) (F : Fin n → Profile G) (z : Fin n → Z G),
      (∀ j, C.Regular (F j)) ∧
      (∀ j i, (P i).Rect (F j) ((Q i).tr (z j))) ∧
      (∑ j, (F j).mass) = w ∧ Pairwise (Disjoint on F) := by
  obtain ⟨δ, hδ, small⟩ := hc.cell P Q h
  obtain ⟨n, hn⟩ := exists_nat_gt (w / δ)
  have pos := lt_of_le_of_lt (div_nonneg hw hδ.le) hn
  have hle : w / n ≤ δ := by
    rw [div_le_iff₀ pos, mul_comm]
    exact (div_le_iff₀ hδ).mp hn.le
  obtain ⟨F, reg, mass, rect⟩ := small _ (div_nonneg hw pos.le) hle
  obtain ⟨z, hz⟩ := F.cells_tr_aux n
  refine ⟨n, fun j => F.tr (z j), z, fun _ => hc.regular_tr reg _,
    fun _ i => (rect i).tr _, ?_, hz⟩
  simp [mass, mul_div_cancel₀ _ pos.ne']

end Cost.Good
end OAI.NumberTheory.BSD
