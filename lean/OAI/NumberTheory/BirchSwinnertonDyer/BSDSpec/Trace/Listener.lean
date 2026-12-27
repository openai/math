module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rep
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Multiplicative Jordan calculus

Given `x` in a Zariski closed subgroup `M` and any multiplicative `φ : ℂ →* ℂ`,
construct `y` in `M` acting by `φ z` on each generalized `z`-eigenspace of `x` in
every regular representation. This has both "compact form" and "weight grading"
applications. It includes taking semisimple part (`φ = id`).

Use the algebra `B` of representative sequences, sums of generalized eigenvectors
for the shift. Write `T` for the character of `B` given as follows: on the generalized
`z`-eigenspace, multiply by `φ z` and evaluate at zero. Apply `T` to the sequence of
powers of `x`. This works uniformly across all regular functions.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Module

namespace Listener

abbrev Seq := ℕ → ℂ

def shift : End ℂ Seq where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev E := shift.maxGenEigenspace

def B : Submodule ℂ Seq := ⨆ z, E z

abbrev d (z : ℂ) : End ℂ Seq := shift - z • 1

variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma gen_induction {A : End ℂ V} {z : ℂ} {P : V → Prop}
    (zero : P 0) (succ : ∀ v ∈ A.maxGenEigenspace z, P (A v - z • v) → P v) :
    ∀ v ∈ A.maxGenEigenspace z, P v := by
  simp_rw [End.mem_maxGenEigenspace] at *
  rintro v ⟨k, hk⟩
  induction k generalizing v with
  | zero =>
    rw [pow_zero, End.one_apply] at hk
    exact hk.symm ▸ zero
  | succ k ih =>
    apply succ v ⟨_, hk⟩
    rw [pow_succ] at hk
    exact ih _ hk

variable {f g : Seq} {z : ℂ}

lemma mem_of_d (h : d z f ∈ E z) : f ∈ E z := by
  obtain ⟨k, hk⟩ := (shift.mem_maxGenEigenspace ..).mp h
  exact (shift.mem_maxGenEigenspace ..).mpr ⟨k + 1, by rw [pow_succ]; exact hk⟩

lemma d_mul (z w : ℂ) (f g : Seq) :
    d (z * w) (f * g) = d z f * shift g + z • (f * d w g) := by
  funext n
  change f (n + 1) * g (n + 1) - z * w * (f n * g n) =
    (f (n + 1) - z * f n) * g (n + 1) + z * (f n * (g (n + 1) - w * g n))
  ring

lemma mul_E (z w : ℂ) : ∀ f ∈ E z, ∀ g ∈ E w, f * g ∈ E (z * w) := by
  apply gen_induction
  · simp
  intro f _ ih
  apply gen_induction
  · simp
  intro g hg jh
  apply mem_of_d
  rw [d_mul]
  exact Submodule.add_mem _
    (ih _ (End.mapsTo_maxGenEigenspace_of_comm (Commute.refl shift) w hg))
    (Submodule.smul_mem _ _ jh)

/-- Extend the rule on the independent generalized eigenspaces. -/
def Reads (T : Seq →ₗ[ℂ] ℂ) (φ : ℂ →* ℂ) : Prop :=
  ∀ z, ∀ f ∈ E z, T f = φ z * f 0

lemma exists_reads (φ : ℂ →* ℂ) : ∃ T, Reads T φ := by
  classical
  let F (z : ℂ) : E z →ₗ[ℂ] ℂ :=
    φ z • ((LinearMap.proj 0).comp (E z).subtype)
  have hi : Function.Injective (DirectSum.coeLinearMap E) :=
    shift.independent_maxGenEigenspace.dfinsupp_lsum_injective
  obtain ⟨p, hp⟩ := (DirectSum.coeLinearMap E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨(DirectSum.toModule ℂ ℂ ℂ F).comp p, fun z f hf => ?_⟩
  have H := LinearMap.congr_fun hp (DirectSum.lof ℂ ℂ (fun z => E z) z ⟨f, hf⟩)
  rw [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply] at H
  change p f = _ at H
  rw [LinearMap.comp_apply, H, DirectSum.toModule_lof]
  rfl

def Goes (T : Seq →ₗ[ℂ] ℂ) (f : Seq) (a : ℂ) : Prop :=
  f ∈ B ∧ T f = a

variable {φ : ℂ →* ℂ} {T : Seq →ₗ[ℂ] ℂ}

lemma Goes.add {a b : ℂ} (hf : Goes T f a) (hg : Goes T g b) :
    Goes T (f + g) (a + b) :=
  ⟨B.add_mem hf.1 hg.1, by rw [map_add, hf.2, hg.2]⟩

lemma Reads.goes (h : Reads T φ) (hf : f ∈ E z) : Goes T f (φ z * f 0) :=
  ⟨le_iSup E z hf, h _ _ hf⟩

lemma Reads.const (h : Reads T φ) (a : ℂ) : Goes T (fun _ => a) a := by
  have ha : (fun _ => a) ∈ E 1 := by
    apply mem_of_d
    have e : d 1 (fun _ => a) = 0 := by
      funext n; exact show a - 1 * a = 0 by simp
    exact e.symm ▸ (E 1).zero_mem
  simpa only [map_one, one_mul] using h.goes ha

lemma Reads.zero (h : Reads T φ) : Goes T 0 0 := h.const 0

lemma Reads.mul_aux (h : Reads T φ) (hf : f ∈ B) (hg : g ∈ B) :
    Goes T (f * g) (T f * T g) := by
  refine Submodule.iSup_induction E (motive := fun f => Goes T (f * g) (T f * T g)) hf
    (fun z f hf => ?_) ?_ ?_
  · refine Submodule.iSup_induction E (motive := fun g => Goes T (f * g) (T f * T g)) hg
      (fun w g hg => ?_) ?_ ?_
    · rw [h z f hf, h w g hg, mul_mul_mul_comm, ← map_mul]
      exact h.goes (mul_E z w f hf g hg)
    · simpa only [map_zero, mul_zero] using h.zero
    · intro _ _ ih jh
      rw [map_add, mul_add, mul_add]
      exact ih.add jh
  · simpa only [map_zero, zero_mul] using h.zero
  · intro _ _ ih jh
    rw [map_add, add_mul, add_mul]
    exact ih.add jh

lemma Reads.mul (h : Reads T φ) {a b : ℂ} (hf : Goes T f a) (hg : Goes T g b) :
    Goes T (f * g) (a * b) := by
  rw [← hf.2, ← hg.2]
  exact h.mul_aux hf.1 hg.1

lemma Reads.sum (h : Reads T φ) {ι : Type} {f : ι → Seq} {a : ι → ℂ}
    (hf : ∀ i, Goes T (f i) (a i)) (s : Finset ι) :
    Goes T (fun k => ∑ i ∈ s, f i k) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact h.zero
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i).add ih

lemma coeff_E (A : End ℂ V) (e : Dual ℂ V) (z : ℂ) :
    ∀ v ∈ A.maxGenEigenspace z, (fun k => e ((A ^ k) v)) ∈ E z := by
  apply gen_induction
  · simp only [map_zero]
    exact (E z).zero_mem
  intro v _ ih
  apply mem_of_d
  have hd : d z (fun k => e ((A ^ k) v)) =
      fun k => e ((A ^ k) (A v - z • v)) := by
    funext k
    change e ((A ^ (k + 1)) v) - z • e ((A ^ k) v) = _
    rw [map_sub, map_smul, map_sub, map_smul, pow_succ, End.mul_apply]
  rw [hd]
  exact ih

lemma coeff_B [FiniteDimensional ℂ V] (A : End ℂ V) (e : Dual ℂ V) (v : V) :
    (fun k => e ((A ^ k) v)) ∈ B := by
  have hv : v ∈ ⨆ z : ℂ, A.maxGenEigenspace z :=
    A.iSup_maxGenEigenspace_eq_top.symm ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun v => (fun k => e ((A ^ k) v)) ∈ B)
    hv (fun z v hv => le_iSup E z (coeff_E A e z v hv)) ?_ ?_
  · simp only [map_zero]
    exact B.zero_mem
  · intro x y hx hy
    simp_rw [map_add]
    exact B.add_mem hx hy

variable {n : Type} [Fintype n] [DecidableEq n]

lemma entry_B (x : GL n ℂ) (i j : n) : (fun k => (x ^ k).val i j) ∈ B := by
  let A : End ℂ (n → ℂ) := Matrix.toLinAlgEquiv' x.val
  let e : Dual ℂ (n → ℂ) := LinearMap.proj i
  have he : (fun k : ℕ => (x ^ k).val i j) = fun k => e ((A ^ k) (Pi.single j 1)) := by
    funext k
    have ha : A ^ k = Matrix.toLin' (x ^ k).val :=
      (map_pow Matrix.toLinAlgEquiv' x.val k).symm
    rw [ha, Matrix.toLin'_apply]
    simp [e]
  rw [he]
  exact coeff_B A e _

def mat (T : Seq →ₗ[ℂ] ℂ) (x : GL n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => T (fun k => (x ^ k).val i j)

lemma goes_mat (T : Seq →ₗ[ℂ] ℂ) (x : GL n ℂ) (i j : n) :
    Goes T (fun k => (x ^ k).val i j) (mat T x i j) :=
  ⟨entry_B x i j, rfl⟩

lemma Reads.mat_mul_inv (h : Reads T φ) (x : GL n ℂ) :
    mat T x * mat T x⁻¹ = 1 := by
  ext i j
  have he : Goes T (fun k => ((x ^ k).val * (x⁻¹ ^ k).val) i j)
      ((mat T x * mat T x⁻¹) i j) :=
    h.sum (fun l => h.mul (goes_mat T x i l) (goes_mat T x⁻¹ l j)) _
  simp_rw [inv_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one] at he
  exact he.2.symm.trans (h.const _).2

lemma Reads.exists_y (h : Reads T φ) (x : GL n ℂ) :
    ∃ y : GL n ℂ, ∀ f ∈ regGL n, Goes T (fun k => f (x ^ k)) (f y) := by
  refine ⟨⟨mat T x, mat T x⁻¹, h.mat_mul_inv x,
    by simpa only [inv_inv] using h.mat_mul_inv x⁻¹⟩, fun f hf => ?_⟩
  induction hf using regAlong_induction with
  | entry i j => exact goes_mat T x i j
  | invEntry i j =>
    change Goes T (fun k => (x ^ k)⁻¹.val i j) _
    simp_rw [← inv_pow]
    exact goes_mat T x⁻¹ i j
  | const c => exact h.const c
  | add f g _ _ ih jh => exact ih.add jh
  | mul f g _ _ ih jh => exact h.mul ih jh

end Listener

variable {n : Type} [Fintype n] [DecidableEq n] {M : Subgroup (GL n ℂ)}

public lemma ZClosed.listener (hM : ZClosed (M : Set (GL n ℂ))) (x : M) (φ : ℂ →* ℂ) :
    ∃ y : M, ∀ V : Rho M, V.Regular → ∀ z,
      End.maxGenEigenspace (V.ρ x) z ≤ End.eigenspace (V.ρ y) (φ z) := by
  obtain ⟨T, hT⟩ := Listener.exists_reads φ
  obtain ⟨y', hy⟩ := hT.exists_y x.val
  have ym : y' ∈ M := by
    refine hM fun F hF h0 => ?_
    rw [← (hy F hF).2]
    have he : (fun k : ℕ => F (x.val ^ k)) = 0 :=
      funext fun k => h0 _ (M.pow_mem x.property k)
    rw [he, map_zero]
  let y : M := ⟨y', ym⟩
  refine ⟨y, fun V hV z v hv => ?_⟩
  rw [End.mem_eigenspace_iff]
  refine eval_apply_injective ℂ (LinearMap.ext fun e => ?_)
  change e (V.ρ y v) = e (φ z • v)
  obtain ⟨F, hF, he⟩ := mem_reg_iff.mp (hV v e)
  have hs : (fun k : ℕ => F (x.val ^ k)) = fun k => e (((V.ρ x) ^ k) v) := by
    funext k
    rw [← map_pow]
    exact he (x ^ k)
  have hFy : T (fun k => F (x.val ^ k)) = F y := (hy F hF).2
  rw [← he y, ← hFy, hs, hT z _ (Listener.coeff_E _ e z v hv)]
  rw [pow_zero, End.one_apply, map_smul, smul_eq_mul]

/-! ## Semisimple part -/

section
variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
variable {A B : End ℂ E} {τ : ℂ → ℂ}
variable {F : Type*} [AddCommGroup F] [Module ℂ F]

public lemma ext_maxGen (A : End ℂ E) {f g : E →ₗ[ℂ] F}
    (h : ∀ z, ∀ v ∈ A.maxGenEigenspace z, f v = g v) : f = g := by
  have h' : (⊤ : Submodule ℂ E) ≤ LinearMap.eqLocus f g := by
    rw [← A.iSup_maxGenEigenspace_eq_top]
    exact iSup_le fun z v hv => h z v hv
  exact LinearMap.ext fun v => h' (Submodule.mem_top (x := v))

public lemma iSup_eigenspace_of_maxGen_le
    (h : ∀ z, A.maxGenEigenspace z ≤ B.eigenspace (τ z)) :
    ⨆ w, B.eigenspace w = (⊤ : Submodule ℂ E) := by
  apply top_unique
  rw [← A.iSup_maxGenEigenspace_eq_top]
  exact iSup_le fun z => (h z).trans (le_iSup _ _)

public lemma commute_of_maxGen_le
    (h : ∀ z, A.maxGenEigenspace z ≤ B.eigenspace (τ z))
    {C : End ℂ E} (hc : Commute A C) : Commute B C := by
  refine ext_maxGen A fun z v hv => ?_
  rw [End.mul_apply, End.mul_apply,
    End.mem_eigenspace_iff.mp (h z (End.mapsTo_maxGenEigenspace_of_comm hc z hv)),
    End.mem_eigenspace_iff.mp (h z hv), map_smul]

public lemma roots_of_maxGen_le (h : ∀ z, A.maxGenEigenspace z ≤ B.eigenspace z) :
    B.charpoly.roots = A.charpoly.roots := by
  symm
  apply Multiset.eq_of_le_of_card_le
  · refine Multiset.le_iff_count.mpr fun z => ?_
    rw [Polynomial.count_roots, Polynomial.count_roots,
      ← LinearMap.finrank_maxGenEigenspace_eq, ← LinearMap.finrank_maxGenEigenspace_eq]
    exact Submodule.finrank_mono ((h z).trans (B.genEigenspace_le_maximal z 1))
  · rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree, LinearMap.charpoly_natDegree]
end

public section
variable {x y : GL n ℂ}

lemma jordan_iff : Jordan x y ↔ ∀ z,
    End.maxGenEigenspace (Matrix.toLin' x.val) z ≤ End.eigenspace (Matrix.toLin' y.val) z :=
  ⟨fun h z v hv => End.mem_eigenspace_iff.mpr (h z v hv),
    fun h z _ hv => End.mem_eigenspace_iff.mp (h z hv)⟩

lemma Jordan.eigen (h : Jordan x y) :
    ⨆ z, End.eigenspace (Matrix.toLin' y.val) z = ⊤ :=
  iSup_eigenspace_of_maxGen_le (τ := id) (jordan_iff.mp h)

lemma Jordan.roots_eq (h : Jordan x y) :
    y.val.charpoly.roots = x.val.charpoly.roots := by
  simpa only [Matrix.charpoly_toLin'] using roots_of_maxGen_le (jordan_iff.mp h)

lemma Jordan.unique (h : Jordan x y) {y' : GL n ℂ} (h' : Jordan x y') : y = y' :=
  Units.ext (Matrix.toLin'.injective
    (ext_maxGen (Matrix.toLin' x.val) fun z v hv => (h z v hv).trans (h' z v hv).symm))

lemma ZClosed.exists_jordan (hM : ZClosed (M : Set (GL n ℂ))) {x : GL n ℂ} (hx : x ∈ M) :
    ∃ y ∈ M, Jordan x y := by
  obtain ⟨y, hy⟩ := hM.listener ⟨x, hx⟩ (MonoidHom.id ℂ)
  exact ⟨y, y.property, jordan_iff.mpr (hy _ (Rho.regular_ofGL M))⟩

lemma Jordan.mem (h : Jordan x y) (hM : ZClosed (M : Set (GL n ℂ))) (hx : x ∈ M) :
    y ∈ M := by
  obtain ⟨_, hy, hy'⟩ := hM.exists_jordan hx
  rwa [h.unique hy']

lemma Jordan.rep {x y : M} (h : Jordan x.val y.val)
    (hM : ZClosed (M : Set (GL n ℂ))) {V : Rho M} (hV : V.Regular) :
    ∀ z, End.maxGenEigenspace (V.ρ x) z ≤ End.eigenspace (V.ρ y) z := by
  obtain ⟨y', hy'⟩ := hM.listener x (MonoidHom.id ℂ)
  have hj : Jordan x.val y'.val := jordan_iff.mpr (hy' _ (Rho.regular_ofGL M))
  rw [show y = y' from Subtype.ext (h.unique hj)]
  exact hy' V hV

lemma Jordan.rep_roots {x y : M} (h : Jordan x.val y.val)
    (hM : ZClosed (M : Set (GL n ℂ))) {V : Rho M} (hV : V.Regular) :
    V.roots y = V.roots x :=
  roots_of_maxGen_le (h.rep hM hV)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
