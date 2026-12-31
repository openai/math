module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Nonexpansive projections and orthogonal bases. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

variable {K F L : Type} [NormedField K] [NormedField F] [NormedField L]

def Cartesian (F L : Type) [NormedField F] [NormedField L] [NormedAlgebra F L] : Prop :=
  ∃ f : L →ₗ[F] F, f 1 = 1 ∧ ∀ x, ‖f x‖ ≤ ‖x‖

/-- Orthogonality on a finite family. -/
def Orth (F : Type) [Field F] [Algebra F L] {ι : Type} [Fintype ι] (x : ι → L) : Prop :=
  (∀ i, x i ≠ 0) ∧ ∀ (a : ι → F) (i), ‖a i • x i‖ ≤ ‖∑ j, a j • x j‖

variable [NormedAlgebra F L]

section tower
variable [NormedAlgebra K F] [NormedAlgebra K L] [IsScalarTower K F L]

lemma Cartesian.trans (h : Cartesian K F) (h' : Cartesian F L) : Cartesian K L := by
  obtain ⟨f, fo, hf⟩ := h
  obtain ⟨g, go, hg⟩ := h'
  exact ⟨f.comp (g.restrictScalars K), (congrArg f go).trans fo, fun x ↦ (hf _).trans (hg x)⟩

lemma Cartesian.down (F) [NormedField F] [NormedAlgebra K F] [NormedAlgebra F L]
    [IsScalarTower K F L] (h : Cartesian K L) : Cartesian K F := by
  obtain ⟨f, fo, hf⟩ := h
  refine ⟨f.comp (IsScalarTower.toAlgHom K F L).toLinearMap, ?_, fun x ↦ ?_⟩
  · simp [fo]
  · exact (hf (algebraMap F L x)).trans (by simp)

end tower

lemma Cartesian.functional (h : Cartesian F L) {x : L} (hx : x ≠ 0) :
    ∃ f : L →ₗ[F] F, f x = 1 ∧ ∀ y, ‖f y • x‖ ≤ ‖y‖ := by
  obtain ⟨g, go, hg⟩ := h
  refine ⟨g.comp (LinearMap.mulLeft F x⁻¹), by simp [hx, go], fun y ↦ ?_⟩
  rw [norm_smul]
  apply (mul_le_mul_of_nonneg_right (hg (x⁻¹ * y)) (norm_nonneg x)).trans
  rw [norm_mul, norm_inv, mul_right_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]

variable {ι : Type} [Fintype ι]

lemma Orth.lin {k : Type} [Field k] [Algebra k L] {x : ι → L} (h : Orth k x) :
    LinearIndependent k x := by
  refine Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_
  simpa [ha, h.1] using h.2 a i

lemma Orth.basis [Nonempty ι] {x : ι → L} (h : Orth F x) (hc : finrank F L ≤ Fintype.card ι)
    [FiniteDimensional F L] : ∃ b : Basis ι F L, ⇑b = x := by
  have eq := le_antisymm h.lin.fintype_card_le_finrank hc
  exact ⟨Basis.mk h.lin (h.lin.span_eq_top_of_card_eq_finrank eq).ge, by simp⟩

lemma Orth.repr_bound {b : Basis ι F L} (h : Orth F b) (x : L) (i) :
    ‖(b.repr x i) • b i‖ ≤ ‖x‖ := by
  simpa using h.2 (b.repr x) i

lemma Orth.cartesian [Nonempty ι] {b : Basis ι F L} (h : Orth F b) : Cartesian F L := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨(b.coord i).comp (LinearMap.mulLeft F (b i)), by simp, fun x ↦ ?_⟩
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (h.1 i))
  have hx := h.repr_bound (b i * x) i
  rw [norm_smul, norm_mul, mul_comm ‖b i‖] at hx
  exact hx

section inequalities
open IsUltrametricDist
variable {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G]
  {x y z : G} {r : ℝ} {I : Type*} {s : Finset I} {f : I → G}

lemma nadd (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (norm_add_le_max _ _).trans (max_le hx hy)

lemma nadd' (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x + y‖ < r :=
  (norm_add_le_max _ _).trans_lt (max_lt hx hy)

lemma nsub (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  apply nadd hx
  rwa [norm_neg]

lemma nsub' (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x - y‖ < r := by
  rw [sub_eq_add_neg]
  apply nadd' hx
  rwa [norm_neg]

lemma ntri (a : ‖x - y‖ ≤ r) (b : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r := by
  simpa using nadd a b

lemma ntri' (a : ‖x - y‖ < r) (b : ‖y - z‖ < r) : ‖x - z‖ < r := by
  simpa using nadd' a b

lemma nclose (h : ‖x - y‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  rw [sub_eq_add_neg] at h
  simpa using (norm_eq_of_add_norm_lt_max (h.trans_le (le_max_left _ _))).symm

lemma nsum_le (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r :=
  norm_sum_le_of_forall_le_of_nonneg hr h

lemma nsum_lt (hr : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  obtain ⟨i, hi, a⟩ := exists_norm_finsetSum_le_of_nonempty hs f
  exact a.trans_lt (h i hi)

end inequalities

variable [IsUltrametricDist L]

lemma Orth.cons {n : ℕ} {v : Fin n → L} (hv : Orth F v)
    (x : L) (hx : x ≠ 0) (g : L →ₗ[F] F) (hg : g x = 1)
    (hn : ∀ z, ‖g z • x‖ ≤ ‖z‖) (hk : ∀ i, g (v i) = 0) :
    Orth F (Fin.cons x v) := by
  refine ⟨Fin.cases hx (fun i ↦ by simpa using hv.1 i), fun a i ↦ ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have h := hn (a 0 • x + ∑ i, a i.succ • v i)
  simp [map_sum, hg, hk] at h
  cases i using Fin.cases with
  | zero => exact h
  | succ i =>
    rw [Fin.cons_succ]
    refine (hv.2 (fun i ↦ a i.succ) i).trans ?_
    simpa using nsub le_rfl h

variable [FiniteDimensional F L]

lemma Cartesian.orth (h : Cartesian F L) (V : Submodule F L) (n : ℕ)
    (hn : n ≤ finrank F V) : ∃ v : Fin n → L, Orth F v ∧ ∀ i, v i ∈ V := by
  induction n generalizing V with
  | zero => exact ⟨0, ⟨fun i ↦ Fin.elim0 i, fun _ ↦ fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x, hxV, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V)
      (by rintro rfl; simp at hn)
    obtain ⟨g, hg, hb⟩ := h.functional hx
    have hs : n ≤ finrank F ↥(V ⊓ g.ker) := by
      have := V.finrank_sup_add_finrank_inf_eq g.ker
      have := (V ⊔ g.ker).finrank_le
      have := g.finrank_range_add_finrank_ker
      have hr := g.range.finrank_le
      rw [finrank_self] at hr
      omega
    obtain ⟨v, hv, hm⟩ := ih _ hs
    refine ⟨_, hv.cons x hx g hg hb (fun i ↦ (hm i).2), Fin.cases hxV ?_⟩
    intro i
    simpa using (hm i).1

lemma Cartesian.basis (h : Cartesian F L) :
    ∃ b : Basis (Fin (finrank F L)) F L, Orth F b := by
  have : Nonempty (Fin (finrank F L)) := ⟨⟨0, finrank_pos⟩⟩
  obtain ⟨v, hv, _⟩ := h.orth ⊤ (finrank F L) (by simp)
  obtain ⟨b, rfl⟩ := hv.basis (by simp)
  exact ⟨b, hv⟩

/-- The extension is immediate, in terms of leading terms. -/
def Immediate (K L : Type) [NormedField K] [NormedField L] [NormedAlgebra K L] : Prop :=
  ∀ x : L, x ≠ 0 → ∃ c : K, ‖x - algebraMap K L c‖ < ‖x‖

omit [IsUltrametricDist L] [FiniteDimensional F L] in
lemma Immediate.up [NormedAlgebra K L] [NormedAlgebra K F] [IsScalarTower K F L]
    (h : Immediate K L) : Immediate F L := by
  intro x hx
  obtain ⟨c, hc⟩ := h x hx
  rw [IsScalarTower.algebraMap_apply K F L] at hc
  exact ⟨_, hc⟩

omit [FiniteDimensional F L] in
lemma Immediate.eq_one (h : Immediate F L) (hc : Cartesian F L) : finrank F L = 1 := by
  obtain ⟨f, fo, hf⟩ := hc
  have fixed (c : F) : f (algebraMap F L c) = c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, fo, smul_eq_mul, mul_one]
  refine Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    ⟨(algebraMap F L).injective, fun x ↦ ⟨f x, ?_⟩⟩
  by_contra hx
  obtain ⟨c, hlt⟩ := h _ (sub_ne_zero.mpr hx)
  have he := nclose hlt
  have hb := (hf _).trans_lt hlt
  rw [map_sub, map_sub, fixed, fixed, sub_self, zero_sub, norm_neg, ← he] at hb
  simp at hb

end OAI.AlgebraicGeometry.Langlands.Stability
