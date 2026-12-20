module

public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Poly
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic
import OAI.NumberTheory.BSD.RADCOM.Region.Tangent
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.API
import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Block
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic

/-!
# Residual moment on a freed pair
-/

noncomputable section
open Filter MeasureTheory OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss Topology Set
open scoped ENNReal
open OAI.NumberTheory.BSD.RADCOM.HMat
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.C05.GridLaw

variable {k : Kinds} {p : Pairs} {n : ℕ} {M : ℕ → ℝ} {β : ℝ} {s : Finset ℕ} {C : HMat ℕ}
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X}
  {ν : Measure Y}
  {g : X → HMat ℕ} {h : Y → HMat ℕ}

variable {pool : Set ℕ}

theorem normalization [RegionTheory] {q : Finset ℕ} (hs : q ⊆ s) :
    (diagId s).capacity (diagId (s \ q)) (diagId s) = 1 := by
  have hc := isCost_self (diagId_nonneg (s \ q))
  have hd := isCost_zero (diagId_nonneg q)
  have h := hc.capacity_sum hd
    ((QMat.cols_diagId _).disjoint_rowSpace (QMat.cols_diagId _) Finset.sdiff_disjoint)
    (.refl _) (.refl _)
  rwa [← diagId_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hs, add_zero,
    hc.capacity_point rfl, capacity_zero_cost, relDelta_self hc.nonneg,
    relDelta_self hd.ref_nonneg, mul_one] at h

theorem pair_frame [RegionTheory] {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    ∃ U : QMat ℕ (Fin 2), (diagId s).IsTFrame (diagId (s \ {i,j})) U ∧
      U.EntriesIn qReal ∧
      ∀ A : HMat ℕ, A i j = 0 →
        poly (diagId s) (diagId (s \ {i,j})) U A = A.diagonal i * A.diagonal j := by
  let f : Fin 2 → ℕ := ![i,j]
  let U := (QMat.select f).adj
  have hu (A : HMat ℕ) (a b : Fin 2) : A.pull U a b = A (f a) (f b) := by simp [U]
  have he : (diagId s).pull U = 1 := by
    refine HMat.ext (QMat.ext fun a b ↦ ?_)
    rw [hu]
    fin_cases a <;> fin_cases b <;>
      simp [QMat.one_apply,f, QMat.diagId_apply, hi, hj, hne, Ne.symm hne]
  have hs : ({i,j} : Finset ℕ) ⊆ s := by grind
  refine ⟨U,⟨?_,by rw [he]; exact posDef_one,?_⟩,
    (QMat.entriesIn_select _ _).adj, fun A h ↦ ?_⟩
  · simp only [Nat.card_fin, mat_diagId, QMat.rank_diagId, Finset.card_sdiff_of_subset hs,
      Nat.sub_sub_self (Finset.card_le_card hs)]
    simp [hne]
  · refine QMat.ext fun a b ↦ ?_
    rw [QMat.mul_adj_select_apply]
    fin_cases b <;> simp [f,QMat.diagId_apply]
    exact fun _ h _ ↦ h
  · rw [poly, normalization hs, he, detP_one, div_one, one_mul, rd, Matrix.det_fin_two]
    simp only [Matrix.of_apply, hu]
    simp [f,h,HMat.diagonal]

public theorem Law.delta_limit_pair [RegionTheory]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : Law k p n β M μ ν g h) (hp : p.Valid k pool) (hs : p.axes n ⊆ s)
    (hc : (diagId s).IsCost C) (hn : 0 < n)
    (hC : C = diagId (s \ {p.axis false 0, p.axis true 0})) :
    Tendsto (fun t : ℝ ↦ delta μ ν g h (diagId s) C (t • diagId s)) atTop (𝓝 β) := by
  let a c := p.axis c 0
  have hk c : k (a c) = c := hp.kind_axis c 0
  have hm c : a c ∈ s := hs (p.axis_mem_axes c hn)
  have hne : a false ≠ a true := fun e ↦ by simpa [hk] using congrArg k e
  have ha c : Active k c (QMat.unitCol (a c)) := by
    refine ⟨?_, QMat.entriesIn_unitCol _ _⟩
    intro i j h
    simp [QMat.unitCol_apply] at h
    subst i; exact hk c
  have h1 c : avg ν (fun y ↦ (h y).diagonal (a c)) =
      avg μ (fun x ↦ (g x).diagonal (a c)) := by
    simpa only [Fin.prod_univ_one, quad_unitCol] using
      L.orth (fun _ : Fin 1 ↦ c) _ ⟨fun _ ↦ ha c, by simp; grind⟩
  have h2 := L.mixed _ _ (ha false) (ha true)
  have ep : p.pairing n (a false) (a true) = 1 := by
    simpa [a] using hp.pairing_apply_axis n hn (a true)
  simp [QMat.tr, finsum_eq_sum_of_fintype, ep, quad_unitCol] at h2
  obtain ⟨U,hf,he,hu⟩ := pair_frame (hm _) (hm _) hne
  rw [show diagId (s \ {a false, a true}) = C from hC.symm] at hf hu
  refine L.delta_limit_of_poly hs hc hf he β (fun t ↦ ?_)
  have e A (hA : k.Valid s true A) :
      poly (diagId s) C U (t • diagId s + A) =
      (t + A.diagonal (a false)) * (t + A.diagonal (a true)) := by
    rw [hu]
    · simp [diagonal_diagId, hm]
    · by_contra hh
      have := ((Kinds.Valid.diagId.real_smul t).add hA).width.color hh
      simp only [hk] at this
      contradiction
  simp only [fun y ↦ e _ ((L.step.valid y).mono hs), fun x ↦ e _ ((L.lane.valid x).mono hs),
    add_mul, mul_add, avg_add, avg_const, avg_const_mul, avg_mul_const, h1]
  linarith

end OAI.NumberTheory.BSD.RADCOM.C05.GridLaw
