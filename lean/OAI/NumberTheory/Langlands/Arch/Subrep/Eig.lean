module

public import OAI.NumberTheory.Langlands.Arch.Subrep.ArchIndAPI
import OAI.NumberTheory.Langlands.Arch.Subrep.Matrix
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import OAI.NumberTheory.Langlands.HilbRep.Basic

/-!
# A Lie algebra eigenfunctional
-/

noncomputable section

/-!
## Leading term of a family satisfying a scalar differential equation modulo fast terms
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

open Filter Topology Asymptotics

def growth (a t : ℝ) := Real.exp (a*t)

variable {a b : ℝ} {f : ℝ → ℂ}

lemma growth_le (hab : a ≤ b) : growth a =O[atTop] growth b := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [growth, one_mul, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right hab ht

/-- Exponential order strictly less than `b`. -/
def fast (b : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ∃ a < b, f =O[atTop] growth a}
  zero_mem' := ⟨b-1, by linarith, isBigO_zero _ _⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,hf⟩ ⟨v,hv,hg⟩
    exact ⟨max u v, max_lt hu hv,
      (hf.trans (growth_le (le_max_left _ _))).add
        (hg.trans (growth_le (le_max_right _ _)))⟩
  smul_mem' := by
    rintro c _ ⟨u,hu,hf⟩
    exact ⟨u,hu,hf.const_smul_left c⟩

lemma fast_O (hf : f ∈ fast b) : f =O[atTop] growth b := by
  obtain ⟨_,ha,h⟩ := hf
  exact h.trans (growth_le ha.le)

lemma growth_norm (a t) : ‖growth a t‖ = growth a t := by simp [growth]

lemma growth_pos (a t) : 0 < growth a t := Real.exp_pos _

lemma tendsto_growth (ha : a < 0) : Tendsto (growth a) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)

/-- Exponential shift of the fast subspace. -/
lemma fast_exp (hf : f ∈ fast b) (z : ℂ) :
    (fun t : ℝ ↦ Complex.exp (z*t) * f t) ∈ fast (b+z.re) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨c,hc⟩ := h.bound
  refine ⟨a+z.re, by linarith, isBigO_iff.mpr ⟨c, ?_⟩⟩
  filter_upwards [hc] with t ht
  rw [growth_norm] at ht
  rw [growth_norm, norm_mul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans_eq ?_
  simp [growth, add_mul, Real.exp_add]; ring

lemma fast_exp_iff (z : ℂ) :
    (fun t : ℝ ↦ Complex.exp (z*t) * f t) ∈ fast (b+z.re) ↔ f ∈ fast b := by
  refine ⟨fun h ↦ ?_, fun h ↦ fast_exp h z⟩
  have := fast_exp h (-z)
  simpa only [Complex.neg_re, add_neg_cancel_right, ← mul_assoc, ← Complex.exp_add,
    neg_mul, neg_add_cancel, Complex.exp_zero, one_mul] using this

variable {d : ℝ → ℂ}

lemma variation (hd : ∀ t, HasDerivAt f (d t) t) (ha : a ≠ 0) (h : d =O[atTop] growth a) :
    ∃ C ≥ 0, ∀ᶠ s in atTop, ∀ t ≥ s,
      ‖f t - f s‖ ≤ C / a * (growth a t - growth a s) := by
  obtain ⟨C,hC,h⟩ := h.exists_nonneg
  obtain ⟨r,hr⟩ := eventually_atTop.mp h.bound
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop r] with s hs t ht
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun x ↦ f x - f s) (B := fun x ↦ C / a * (growth a x - growth a s))
    (B' := fun x ↦ C * growth a x)
    (fun x _ ↦ ((hd x).sub_const _).continuousAt.continuousWithinAt)
    (fun x _ ↦ ((hd x).sub_const _).hasDerivWithinAt) (by simp) ?_ ?_
    (show t ∈ Set.Icc s t from ⟨ht,le_rfl⟩)
  · intro x
    convert! ((((hasDerivAt_id' x).const_mul a).exp).sub_const (growth a s)).const_mul _ using 1
    unfold growth
    field_simp
  · exact fun x hx ↦ by simpa only [growth_norm] using hr x (hs.trans hx.1)

lemma pos_growth (hd : ∀ t, HasDerivAt f (d t) t)
    (hb : 0 < b) (h : d ∈ fast b) : f ∈ fast b := by
  obtain ⟨u,hu,hh⟩ := h
  obtain ⟨a,ha,hab⟩ := exists_between (max_lt hu hb)
  rcases max_lt_iff.mp ha with ⟨hua,ha⟩
  obtain ⟨C,hC,h⟩ := variation hd ha.ne' (hh.trans (growth_le hua.le))
  obtain ⟨s,hs⟩ := h.exists
  refine ⟨a,hab,isBigO_iff.mpr ⟨C/a + ‖f s‖, ?_⟩⟩
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop 0] with t hst ht
  rw [growth_norm, add_mul]
  refine (norm_le_norm_sub_add (f t) (f s)).trans (add_le_add ((hs t hst).trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (sub_le_self _ (growth_pos _ _).le) (by positivity)
  · exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))

lemma nonpos_growth (hd : ∀ t, HasDerivAt f (d t) t)
    (hb : b ≤ 0) (h : d ∈ fast b) :
    ∃ y, Tendsto f atTop (𝓝 y) ∧ (y = 0 ↔ f ∈ fast b) := by
  obtain ⟨a,hab,h⟩ := h
  have ha := hab.trans_le hb
  obtain ⟨C,hC,h⟩ := variation hd ha.ne h
  have he : ∀ᶠ s in atTop, ∀ t ≥ s, ‖f t - f s‖ ≤ -(C/a)*growth a s := by
    filter_upwards [h] with s hs t ht
    refine (hs t ht).trans ?_
    rw [neg_mul, mul_sub]
    have := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonneg_of_nonpos hC ha.le) (growth_pos a t).le
    linarith
  have hc : CauchySeq f := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_
    have ht : Tendsto (fun s ↦ -(C/a)*growth a s) atTop (𝓝 0) := by
      simpa using (tendsto_growth ha).const_mul (-(C/a))
    obtain ⟨s,hs,hs'⟩ := (he.and (ht.eventually (gt_mem_nhds hε))).exists
    exact ⟨s, fun t hst ↦ by rw [dist_eq_norm]; exact (hs t hst).trans_lt hs'⟩
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y,hy,?_,?_⟩
  · rintro rfl
    refine ⟨a,hab,isBigO_iff.mpr ⟨-(C/a), ?_⟩⟩
    filter_upwards [he] with s hs
    have ht := le_of_tendsto ((hy.sub_const (f s)).norm)
      ((eventually_ge_atTop s).mono hs)
    simpa only [growth_norm, zero_sub, norm_neg] using ht
  · rintro ⟨u,hu,hf⟩
    exact tendsto_nhds_unique hy (hf.trans_tendsto (tendsto_growth (hu.trans_le hb)))

variable {V : Type} [AddCommGroup V] [Module ℂ V] [UniformSpace V]
  (F : ℝ → V →L[ℂ] ℂ)

def shortSpace (b : ℝ) : Submodule ℂ V :=
  (fast b).comap (LinearMap.pi fun t ↦ (F t).toLinearMap)

lemma mem_shortSpace (v : V) :
    v ∈ shortSpace F b ↔ (fun t ↦ F t v) ∈ fast b := Iff.rfl

/-- If `F' = F ∘ D` and modulo fast functions `F ∘ D = -z F`, then
the space of short vectors is the kernel of a continuous linear form. -/
lemma exists_ker [IsUniformAddGroup V] [ContinuousSMul ℂ V] [BarrelledSpace ℂ V]
    (D : V → V) (hd : ∀ v t, HasDerivAt (fun s ↦ F s v) (F t (D v)) t)
    (z : ℂ) (hs : ∀ v, D v + z • v ∈ shortSpace F b) :
    ∃ T : V →L[ℂ] ℂ, ∀ v, T v = 0 ↔ v ∈ shortSpace F b := by
  let G (t : ℝ) := Complex.exp (z*t) • F t
  have iff' (v) : (fun t ↦ G t v) ∈ fast (b+z.re) ↔ v ∈ shortSpace F b :=
    fast_exp_iff (f := fun t ↦ F t v) z
  have hd' (v t) : HasDerivAt (fun s ↦ G s v) (G t (D v + z • v)) t := by
    convert! (((hasDerivAt_id' t).ofReal_comp.const_mul z).cexp.mul (hd v t)) using 1
    simp [G]; ring
  rcases lt_or_ge 0 (b+z.re) with h|h
  · exact ⟨0, fun v ↦ iff_of_true rfl
      ((iff' v).mp (pos_growth (hd' v) h ((iff' _).mpr (hs v))))⟩
  · choose y hy hy' using (fun v ↦ nonpos_growth (hd' v) h ((iff' _).mpr (hs v)))
    exact ⟨continuousLinearMapOfTendsto G (tendsto_pi_nhds.mpr hy),
      fun v ↦ (hy' v).trans (iff' v)⟩

end OAI.NumberTheory.Langlands.Arch.Subrep

/-!
## Eigenfunctional extraction

We shift the growth threshold to the first failure of a faster
exponential bound. The contraction of lower roots makes any
lower-root derivative short. Applying algebraicity on the argument
lets us isolate simultaneous diagonal exponents modulo short
functions. The remaining scalar ODE modulo short functions produces
an actual continuous eigenfunctional.
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

open scoped InnerProductSpace
open Matrix Asymptotics Filter

variable {K : Type} [RCLike K] [LocalFld K] [IsArch K] {n : ℕ}
  (π : HilbRep (MGL n K))

def Good (b : ℝ) : Prop :=
  ∀ w v : π.Smooth, (fun t ↦ c π w t v) ∈ fast b

lemma cutoff (hu : π.Unitary) (hf : NoFlat π) :
    ∃ b, Good π (b+1) ∧ ¬ Good π b := by
  by_contra! h
  have aux (m : ℕ) : Good π (1-m) := by
    induction m with
    | zero =>
      intro w v
      refine ⟨0, by simp, isBigO_iff.mpr ⟨‖(w : π)‖ * ‖(v : π)‖, Eventually.of_forall ?_⟩⟩
      intro t
      simp only [c_def, growth, zero_mul, Real.exp_zero, norm_one, mul_one]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hu]; rfl)
    | succ m ih =>
      apply h
      rwa [Nat.cast_succ, ← sub_sub, sub_add_cancel]
  apply hf
  intro w v b
  obtain ⟨m, hm⟩ := exists_nat_gt (1-b)
  exact (fast_O (aux m w v)).trans (growth_le (by linarith))

variable {π} {b : ℝ}

lemma short_root (hu : π.Unitary) (hg : Good π (b+1)) (w) :
    rootPart π ⊤ ≤ shortSpace (c π w) b := by
  refine rootPart_le (fun i j hji x v _ ↦ (mem_shortSpace ..).mpr ?_)
  let w' := D π (single i j x) w
  obtain ⟨u,hb,h⟩ := hg w' v
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨u-1, by linarith, isBigO_iff.mpr ⟨C, ?_⟩⟩
  filter_upwards [eventually_ge_atTop 0,hC] with t ht h
  rw [c_root hu, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (wave_pos _ _ _).le]
  refine ((mul_le_mul_of_nonneg_right (wave_le hji ht) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)).trans_eq ?_
  rw [growth_norm, growth_norm, mul_left_comm, growth, growth, ← Real.exp_add]
  ring_nf

structure State (b : ℝ) (s : Finset (Fin n)) (F : ℝ → π.Smooth →L[ℂ] ℂ) : Prop where
  deriv (v) (t) : HasDerivAt (fun u ↦ F u v) (F t (D π h v)) t
  ne : ¬ ∀ v, v ∈ shortSpace F b
  root : rootPart π ⊤ ≤ shortSpace F b
  eigen (i) : i ∈ s → ∃ z : ℂ, ∀ v, D π (H i) v - z • v ∈ shortSpace F b

def shiftMap (i : Fin n) (z : ℂ) : π.Smooth →L[ℂ] π.Smooth :=
  D π (H i) - z • .id _ _

lemma shiftMap_comm (i : Fin n) (z) {X} (hc : H i * X = X * H i) (v : π.Smooth) :
    shiftMap i z (D π X v) = D π X (shiftMap i z v) := by
  change D π (H i) (D π X v) - z • D π X v = D π X (D π (H i) v - z • v)
  rw [D_comm π hc, map_sub, map_smul]

variable {s : Finset (Fin n)} {F : ℝ → π.Smooth →L[ℂ] ℂ}

def allFil (π : HilbRep (MGL n K)) : Fil π where
  w _ := ⊤
  mono := monotone_const
  step _ _ _ _ := trivial

lemma State.shift (hs : State b s F) (i : Fin n) (z)
    (hne : ¬ ∀ v, shiftMap i z v ∈ shortSpace F b) :
    State b s (fun u ↦ (F u).comp (shiftMap i z)) where
  deriv v t := by
    change HasDerivAt _ (F t (shiftMap i z (D π h v))) t
    rw [shiftMap_comm _ _ (by simp [h_diag,H,mul_comm])]
    exact hs.deriv _ t
  ne := hne
  root := by
    intro v hv
    change D π (H i) v - z • v ∈ shortSpace F b
    exact hs.root (Submodule.sub_mem _ ((allFil π).root_H 0 i hv) (Submodule.smul_mem _ z hv))
  eigen j hj := by
    obtain ⟨w,hw⟩ := hs.eigen j hj
    refine ⟨w, fun v ↦ ?_⟩
    change shiftMap i z (D π (H j) v - w • v) ∈ shortSpace F b
    rw [map_sub, map_smul, shiftMap_comm _ _ (H_comm i j)]
    exact hw _

lemma State.progress (hs : State b s F) (i) (l)
    (hp : ∀ v, poly π i l v ∈ shortSpace F b) :
    ∃ F, State (π := π) b (insert i s) F := by
  induction l generalizing F with
  | nil => exact (hs.ne hp).elim
  | cons z l ih =>
    by_cases he : ∀ v, shiftMap i z v ∈ shortSpace F b
    · refine ⟨F, hs.deriv, hs.ne, hs.root, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨z,he⟩
      · exact hs.eigen j hj
    · exact ih (hs.shift i z he) hp

lemma state (hu : π.Unitary) (ha : Algebraic π) (hg : Good π (b+1)) (hb : ¬ Good π b)
    (s : Finset (Fin n)) : ∃ F, State (π := π) b s F := by
  induction s using Finset.induction with
  | empty =>
    obtain ⟨w,hw⟩ := not_forall.mp hb
    exact ⟨c π w, hasDeriv_c π w, hw, short_root hu hg w, by simp⟩
  | insert i s _ ih =>
    obtain ⟨F,hs⟩ := ih
    obtain ⟨l,-,hl⟩ := ha i
    exact hs.progress i l (fun v ↦ hs.root (hl (allFil π) 0 v trivial))

public theorem eig (hu : π.Unitary) (ha : Algebraic π) (hf : NoFlat π) : Eig π := by
  obtain ⟨b,hg,hb⟩ := cutoff π hu hf
  obtain ⟨F,hs⟩ := state hu ha hg hb Finset.univ
  choose z hz using fun i ↦ hs.eigen i (Finset.mem_univ _)
  have hm (v) : D π h v + (∑ i, z i) • v ∈ shortSpace F b := by
    have hm := (shortSpace F b).neg_mem
      ((shortSpace F b).sum_mem (t := Finset.univ) (fun i _ ↦ hz i v))
    rw [Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg, add_comm] at hm
    rw [h, map_neg, map_sum, _root_.neg_apply, _root_.sum_apply, Finset.sum_smul]
    exact hm
  obtain ⟨T,hT⟩ := exists_ker F _ hs.deriv _ hm
  refine ⟨T, ?_, fun i j hji x v ↦ ?_, fun i ↦ ⟨z i, fun v ↦ ?_⟩⟩
  · rintro rfl; exact hs.ne (fun v ↦ (hT v).mp rfl)
  · exact (hT _).mpr (hs.root (root_mem hji x trivial))
  · have := (hT _).mpr (hz i v)
    rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this

end OAI.NumberTheory.Langlands.Arch.Subrep
