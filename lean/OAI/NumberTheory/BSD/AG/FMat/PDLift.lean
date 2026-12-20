module

public import OAI.NumberTheory.BSD.AG.FMat.Order
public import OAI.NumberTheory.BSD.AG.FMat.PDOpen

import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Perturbing strict positive definiteness in a finite scope

Uses entrywise convergence in a fixed finite scope; no global topology needed.
-/

public section
namespace OAI.NumberTheory.BSD.FMat

open Filter Topology
open scoped Classical ComplexOrder

variable {m K : Type*} [RCLike K] {s t : Finset m}
  {A B : FMat m m K}

theorem PD.eventually {ι : Type*} {l : Filter ι} {f : ι → FMat m m K}
    (h : A.PD s) (hs : ∀ᶠ i in l, (f i).In s)
    (ha : ∀ᶠ i in l, star (f i) = f i)
    (ht : ∀ a ∈ s, ∀ b ∈ s, Tendsto (fun i => f i a b) l (𝓝 (A a b))) :
    ∀ᶠ i in l, (f i).PD s := by
  have hsl : Tendsto (fun i => (f i).slice s s) l (𝓝 (A.slice s s)) := by
    change Tendsto (fun i (a b : s) => f i a b) l (𝓝 (fun a b : s => A a b))
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ht i i.property j j.property
  filter_upwards [hs, ha, hsl.eventually h.slice.eventually] with i hi hi' hp
  exact ⟨hi, hp (congrArg (fun X : FMat m m K => X.slice s s) hi')⟩

theorem PD.perturb (h : A.PD s) (hs : B.In s) (ha : star B = B) :
    ∀ᶠ r : ℝ in 𝓝 0, (A + r • B).PD s := by
  apply h.eventually
  · exact Eventually.of_forall fun _ => h.supp.add (hs.smul _)
  · exact Eventually.of_forall fun _ => by simp [ha, h.star_eq]
  · intro i _ j _
    have hc : Continuous (fun r : ℝ => A i j + r • B i j) := by fun_prop
    simpa using hc.tendsto 0

theorem PD.eventually_add_big (h : B.PD s) (hs : A.In s) (ha : star A = A) :
    ∀ᶠ r : ℝ in atTop, (A + r • B).PD s := by
  filter_upwards [tendsto_inv_atTop_zero.eventually (h.perturb hs ha),
    eventually_gt_atTop (0 : ℝ)] with r hp hr
  simpa only [smul_add, smul_inv_smul₀ hr.ne', add_comm _ A] using hp.smul hr

theorem PD.eventually_le_smul (h : B.PD s) (hs : A.In s) (ha : star A = A) :
    ∀ᶠ r : ℝ in atTop, A ≤ r • B := by
  filter_upwards [h.eventually_add_big hs.neg (by rw [star_neg, ha])] with r hp
  rw [add_comm, ← sub_eq_add_neg] at hp
  exact sub_nonneg.mp hp.nonneg

theorem PD.exists_smul_proj_le (h : A.PD s) :
    ∃ ε : ℝ, 0 < ε ∧ ε • FMat.proj (R := K) s ≤ A := by
  obtain ⟨ε, hp, he⟩ :=
    (((h.perturb (In.proj (s := s)).neg
      (by rw [star_neg, star_proj])).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨ε, he, sub_nonneg.mp (by simpa only [smul_neg, sub_eq_add_neg] using hp.nonneg)⟩

theorem PD.of_smul_proj_le (hs : A.In s) {ε : ℝ} (he : 0 < ε)
    (hle : ε • FMat.proj (R := K) s ≤ A) : A.PD s :=
  (PD.proj.smul he).mono hs hle

/-- Fill a second diagonal block with a sufficiently large PD form.
Allows arbitrary cross-terms. -/
theorem pd_block_lift [DecidableEq m] (h : (A.restrict s s).PD s)
    (hst : s ⊆ t) (ht : A.In t) (ha : A.adj = A)
    (hb : B.PD (t \ s)) :
    ∀ᶠ r : ℝ in atTop, (A + r • B).PD t := by
  -- Scale second block to zero.
  let d (r : ℝ) (i : m) : K := if i ∈ s then 1 else (r : K)
  let D (r : ℝ) := diag t (d r)
  have hD (r) : (D r).In t := .diag
  have hDa (r) : (D r).adj = D r := by
    simp [D, d, apply_ite star]
  have hD0 : D 0 = proj s := by
    ext i j
    by_cases hi : i ∈ s
    · simp [D, d, diag_apply, proj_apply, hi, hst hi]
    · simp [D, d, diag_apply, proj_apply, hi]
  let f (r : ℝ) := D r * A * D r + B
  have h0 : (f 0).PD t := by
    simpa only [f, hD0, restrict, Finset.union_sdiff_of_subset hst] using h.add_union hb
  have hbt := hb.supp.mono Finset.sdiff_subset
  have hsmall : ∀ᶠ r in 𝓝 0, (f r).PD t := by
    apply h0.eventually
    · exact Eventually.of_forall fun r => (((hD r).mul ht).mul (hD r)).add hbt
    · exact Eventually.of_forall fun r => by
        simp [f, star_eq_adj, ha, hDa, hb.adj_eq, FMat.mul_assoc]
    · intro i hi j hj
      have hc (k : m) : Continuous (fun r => d r k) := by
        by_cases hk : k ∈ s <;> simp only [d, hk, ite_true, ite_false] <;> fun_prop
      have hc' : Continuous (fun r => f r i j) := by
        simp only [f, D, add_apply, mul_diag_apply, diag_mul_apply, hi, hj, ite_true]
        exact (((hc i).mul continuous_const).mul (hc j)).add continuous_const
      exact hc'.tendsto _
  obtain ⟨u, hp, hu⟩ := ((hsmall.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  have hu' : (u : K) ≠ 0 := by exact_mod_cast (show 0 < u from hu).ne'
  -- Undo scaling.
  have he : D u * D u⁻¹ = proj t := by
    ext i j
    simp only [D, diag_mul_apply, diag_apply, proj_apply]
    by_cases hi : i ∈ t
    · by_cases hij : i = j
      · subst j
        by_cases hs : i ∈ s <;> simp [hi, d, hs, hu']
      · simp [hi, hij]
    · simp [hi]
  have he' : D u⁻¹ * D u = proj t := by
    simpa only [adj_mul, hDa, adj_proj] using congrArg adj he
  have hDB (r : ℝ) : D r * B = r • B := by
    ext i j
    rw [smul_apply, Algebra.smul_def, diag_mul_apply]
    by_cases hi : i ∈ t \ s
    · obtain ⟨hit, his⟩ := Finset.mem_sdiff.mp hi
      rw [ite_eq_left hit]
      simp [d, his]
    · simp [hb.supp.1 hi]
  have hBD (r : ℝ) : B * D r = r • B := by
    simpa [hb.adj_eq, hDa] using congrArg adj (hDB r)
  have heq : (D u⁻¹).adj * f u * D u⁻¹ = A + (u⁻¹ * u⁻¹) • B := by
    dsimp only [f]
    rw [hDa, FMat.mul_add, FMat.add_mul]
    congr 1
    · rw [← FMat.mul_assoc, ← FMat.mul_assoc, he', ht.1.proj_mul,
        FMat.mul_assoc, he, ht.2.mul_proj]
    · rw [hDB, FMat.smul_mul, hBD, mul_smul]
  have hbig := hp.conj_of_left_inverse (hD _) he
  rw [heq] at hbig
  filter_upwards [eventually_ge_atTop (u⁻¹ * u⁻¹)] with r hr
  exact hbig.mono (ht.add (hbt.smul _)) (by
    gcongr
    rw [← sub_nonneg, ← sub_smul]
    exact (hb.psd.smul (sub_nonneg.mpr hr)).nonneg)

theorem PD.block_lift [DecidableEq m] (h : (A.restrict s s).PD s)
    (hst : s ⊆ t) (ht : A.In t) (ha : star A = A) :
    ∀ᶠ n : ℕ in atTop, (A + n • FMat.proj (t \ s)).PD t := by
  simpa only [Nat.cast_smul_eq_nsmul] using tendsto_natCast_atTop_atTop.eventually
    (pd_block_lift h hst ht ha PD.proj)

end OAI.NumberTheory.BSD.FMat
