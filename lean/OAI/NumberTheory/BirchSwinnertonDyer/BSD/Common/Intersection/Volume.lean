module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.Linear
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.Standard
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Volume polynomial

Here `LinSys.vol` uses the *saturated* leading coefficient. That is,
for a linear system V on a finitely generated field extension of
transcendence degree d,
`vol V` is the stabilized value as T increases (by inclusion)
of the limit as n → ∞ of dim(T V^n) / n^d.

This stabilization deals e.g. with systems whose ratios generate
a proper subextension of finite index. `vol_formula` computes it
as a homogeneous polynomial on products, in divided power form,
by applying a multigraded Hilbert polynomial calculation with buffer.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.Common.Intersection

def trdim (K F : Type) [Field K] [Field F] [Algebra K F] : ℕ :=
  (Algebra.trdeg K F).toNat

variable {K F : Type} [Field K] [Field F] [Algebra K F]

open Cardinal IntermediateField

variable (K F) in
lemma trdeg_eq_trdim [Algebra.EssFiniteType K F] :
    Algebra.trdeg K F = trdim K F := by
  obtain ⟨s, hs⟩ := IntermediateField.fg_top K F
  have : Algebra.IsAlgebraic (Algebra.adjoin K (s : Set F)) F := by
    rw [← isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective topEquiv.surjective
  rw [trdim, cast_toNat_of_lt_aleph0]
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (s : Set F)).trans_lt (by simp)

namespace LinSys

instance : Nonempty (LinSys K F) := ⟨1⟩

lemma dim_le_mul (V W : LinSys K F) : V.dim ≤ (V * W).dim := by
  obtain ⟨a,ha,ne⟩ := W.exists_ne
  let x := Units.mk0 a ne
  rw [← dim_line_mul V x]
  apply dim_mono
  rw [line_mul_le]
  intro y hy
  rw [mul_comm _ y]
  exact Submodule.mul_mem_mul hy ha

def HasVol (V : LinSys K F) (x : ℚ) : Prop :=
  ∀ᶠ T : LinSys K F in atTop,
    Tendsto (fun n : ℕ => ((T * V ^ n).dim : ℚ)/(n:ℚ)^trdim K F) atTop (𝓝 x)

lemma HasVol.unique {V : LinSys K F} {x y : ℚ} (hx : V.HasVol x) (hy : V.HasVol y) :
    x = y := by
  obtain ⟨_,h₁,h₂⟩ := (hx.and hy).exists
  exact tendsto_nhds_unique h₁ h₂

lemma hasVol_of_buffer (V U : LinSys K F) (hU : U.Full) {x : ℚ}
    (h : ∀ᶠ z : ℕ in atTop, Tendsto
      (fun n : ℕ => ((U ^ z * V ^ n).dim : ℚ)/(n:ℚ)^trdim K F) atTop (𝓝 x)) :
    V.HasVol x := by
  obtain ⟨z,hz⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (U ^ z)] with T hT
  obtain ⟨m,a,ha⟩ := hU.cofinal T
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hz z le_rfl)
    (hz (m + z) (Nat.le_add_left ..)) ?_ ?_
  · intro n
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (dim_mono (mul_le_mul' hT le_rfl))) (by positivity)
  · intro n
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
    rw [← dim_line_mul (T * V ^ n) a, ← mul_assoc, pow_add, mul_right_comm (U ^ m)]
    exact (dim_mono (mul_le_mul' ha le_rfl)).trans (dim_le_mul _ _)

variable [Algebra.EssFiniteType K F]

private lemma hasVol_formula_full {ι : Type} [Fintype ι] (V : ι → LinSys K F)
    (h : (∏ i, V i).Full) :
    ∃ (C : Type) (_ : Fintype C) (k : C → ι → ℕ),
      (∀ c, ∑ i, k c i = trdim K F) ∧ (∀ c i, k c i < (V i).dim) ∧
      ∀ a : ι → ℕ,
        (∏ i, V i ^ a i).HasVol (∑ c, ∏ i, (a i:ℚ)^(k c i) / (k c i).factorial) := by
  let b (i) := Module.finBasis K (V i).space
  let y : (Σ i, Fin (V i).dim) → F := fun j => b j.1 j.2
  have hy (i) : (V i).space = Submodule.span K (Set.range fun j => y ⟨i,j⟩) := by
    change _ = Submodule.span _ (Set.range ((V i).space.subtype ∘ b i))
    rw [Set.range_comp, ← Submodule.map_span, (b i).span_eq,
      Submodule.map_top, Submodule.range_subtype]
  obtain ⟨C,_,k,tot,bound,hk⟩ := Standard.buffered y V hy (trdim K F) (trdeg_eq_trdim ..)
  refine ⟨C,inferInstance,k,tot,by simpa using bound,fun a => ?_⟩
  apply hasVol_of_buffer _ _ h
  simpa [pow_add, pow_mul', Finset.prod_mul_distrib, ← Finset.prod_pow] using hk a

private lemma hasVol_formula {ι : Type} [Fintype ι] (V : ι → LinSys K F) :
    ∃ (C : Type) (_ : Fintype C) (k : C → ι → ℕ),
      (∀ c, ∑ i, k c i = trdim K F) ∧ (∀ c i, k c i < (V i).dim) ∧
      ∀ a : ι → ℕ,
        (∏ i, V i ^ a i).HasVol (∑ c, ∏ i, (a i:ℚ)^(k c i) / (k c i).factorial) := by
  classical
  obtain ⟨U,hU⟩ := exists_full K F
  let W : Option ι → LinSys K F := fun i => i.elim U V
  obtain ⟨C,_,k,tot,bound,hk⟩ :=
    hasVol_formula_full W (by rw [Fintype.prod_option]; exact hU.mul_right _)
  let P c := k c none = 0
  refine ⟨Subtype P, inferInstance, fun c i => k c (some i), ?_, fun c i => bound c (some i),
    fun a => ?_⟩
  · rintro ⟨c,hc⟩
    have := tot c
    rwa [Fintype.sum_option, show _ = 0 from hc, zero_add] at this
  specialize hk (fun i => i.elim 0 a)
  simp only [Fintype.prod_option, W, Option.elim, pow_zero, one_mul, Nat.cast_zero] at hk
  rw [← Fintype.sum_subtype_add_sum_subtype P] at hk
  convert hk using 1
  symm
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · apply Finset.sum_congr rfl
    rintro ⟨c, (hc : k c none = 0)⟩ _
    simp [hc]
  · apply Finset.sum_eq_zero
    rintro ⟨c, (hc : k c none ≠ 0)⟩ _
    simp [zero_pow hc]

lemma exists_hasVol (V : LinSys K F) : ∃ x, V.HasVol x := by
  obtain ⟨_,_,_,_,_,h⟩ := hasVol_formula (fun _ : Unit => V)
  specialize h (fun _ => 1)
  simp only [pow_one, Finset.univ_unique, Finset.prod_singleton] at h
  exact ⟨_,h⟩

/-- Saturated leading coefficient. -/
@[no_expose] def vol (V : LinSys K F) : ℚ := (exists_hasVol V).choose

lemma hasVol (V : LinSys K F) : V.HasVol V.vol :=
  (exists_hasVol V).choose_spec

/-- Volume polynomial on products of linear systems. -/
theorem vol_formula {ι : Type} [Fintype ι] (V : ι → LinSys K F) :
    ∃ (C : Type) (_ : Fintype C) (k : C → ι → ℕ),
      (∀ c, ∑ i, k c i = trdim K F) ∧ (∀ c i, k c i < (V i).dim) ∧
      ∀ a : ι → ℕ,
        (∏ i, V i ^ a i).vol = ∑ c, ∏ i, (a i:ℚ)^(k c i) / (k c i).factorial := by
  obtain ⟨C,_,k,h,i,j⟩ := hasVol_formula V
  exact ⟨C,inferInstance,k,h,i, fun a => (hasVol _).unique (j a)⟩

lemma vol_pow (V : LinSys K F) (n : ℕ) :
    (V ^ n).vol = n ^ (trdim K F) * V.vol := by
  obtain ⟨C,_,k,h,_,p⟩ := vol_formula (fun _ : Unit => V)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  simp only [Finset.univ_unique, Finset.prod_singleton, h] at p
  have q := p (fun _ => 1)
  rw [pow_one] at q
  rw [q, p (fun _ => n), Finset.mul_sum]
  simp [div_eq_mul_inv]

lemma vol_mono : Monotone (vol : LinSys K F → ℚ) := by
  intro V W h
  obtain ⟨T,hV,hW⟩ := (V.hasVol.and W.hasVol).exists
  apply le_of_tendsto_of_tendsto' hV hW
  exact fun n => div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (dim_mono (mul_le_mul' le_rfl (pow_le_pow_left' h n)))) (by positivity)

@[simp]
lemma vol_line_mul (a : Fˣ) (V : LinSys K F) :
    (line K a * V).vol = V.vol := by
  obtain ⟨T,h,g⟩ := ((line K a * V).hasVol.and V.hasVol).exists
  apply tendsto_nhds_unique h
  refine g.congr fun n => ?_
  rw [mul_pow, mul_left_comm T, ← map_pow, dim_line_mul]

lemma le_vol (V : LinSys K F) {x : ℚ}
    (h : ∀ᶠ n : ℕ in atTop, x * n ^ trdim K F ≤ (V ^ n).dim) : x ≤ V.vol := by
  obtain ⟨T,g⟩ := V.hasVol.exists
  apply ge_of_tendsto g
  filter_upwards [eventually_gt_atTop 0, h] with n hn hl
  rw [le_div_iff₀ (by positivity), mul_comm T]
  exact hl.trans (Nat.cast_le.mpr (dim_le_mul _ _))

lemma vol_nonneg (V : LinSys K F) : 0 ≤ V.vol :=
  V.le_vol (Eventually.of_forall fun _ => by simp)

lemma vol_le_of_bound (V W T : LinSys K F)
    (h : ∀ᶠ n : ℕ in atTop, ∃ a : Fˣ, line K a * V ^ n ≤ T * W ^ n) : V.vol ≤ W.vol := by
  obtain ⟨S,g⟩ := V.hasVol.exists
  obtain ⟨U,f,hu⟩ := (W.hasVol.and (eventually_ge_atTop (S*T))).exists
  apply le_of_tendsto_of_tendsto g f
  filter_upwards [h] with n hn
  obtain ⟨a,ha⟩ := hn
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  rw [← dim_line_mul (S * V ^ n) a]
  apply dim_mono
  calc
    _ = S * (line K a * V ^ n) := mul_left_comm ..
    _ ≤ S * (T * W ^ n) := mul_le_mul' le_rfl ha
    _ ≤ U * W ^ n := by rw [← mul_assoc]; exact mul_le_mul' hu le_rfl

end LinSys
end BSD.Common.Intersection

end OAI.NumberTheory.BirchSwinnertonDyer
