module
public import OAI.NumberTheory.BSD.C04.G.P.Plan
public import OAI.NumberTheory.BSD.C04.G.P.GridFacts
public import OAI.NumberTheory.BSD.C04.G.P.BinFacts

/-!
# Latent observations and statistics

Model on atoms: all independent centered Gaussians. Use one weighting
profile throughout (T times the simplex score in SD units). Sum on masks
of cells, one factor or totals. Tag distinguishes targets from extras.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Hunt
open Round MeasureTheory HeckeWeil.M HeckeWeil.M.Gauss

variable {b : GRW} (r : Round b)

abbrev Mask := Finset r.Cells
abbrev Tick := Fin r.copies
abbrev Tag := Option (Fin b.D × r.Pos)
abbrev Ω := Sample r.Atom

-- Help TC synthesis when the two atom arguments aren't known yet.
abbrev atomDecEq : DecidableEq r.Atom := fun _ _ ↦ inferInstance
attribute [local instance] atomDecEq

def model : Model r.Atom :=
  gaussianModel (.diagonal fun a ↦ r.vol a.2.2 / r.copies)

lemma model_cov (a a') : (model r).c (coord a) (coord a') =
    if a = a' then r.vol a.2.2 / r.copies else 0 := by
  rw [model, gaussianModel_cov, Matrix.diagonal_apply]
  exact .diagonal (fun a ↦ div_nonneg (r.vol_pos a.2.2).le (Nat.cast_nonneg _))

variable {r} (j : r.J)

def weight (m : r.Cells) : ℝ := r.T / r.sd j * r.raw j m

/-- Twice information = total energy. -/
lemma energy (A : Mask r) :
    2 * r.info j A = ∑ m ∈ A, (weight j m)^2 * r.vol m := by
  rw [info, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [weight, mul_pow, div_pow]
  ring

lemma info_empty : r.info j ∅ = 0 := by simp [info]

lemma info_mono {A A' : Mask r} (h : A ⊆ A') : r.info j A ≤ r.info j A' := by
  rw [← mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2), energy, energy]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun m _ _ ↦
    mul_nonneg (sq_nonneg _) (r.vol_pos m).le

lemma info_nonneg (A : Mask r) : 0 ≤ r.info j A := by
  rw [← info_empty j]
  exact info_mono j (Finset.empty_subset _)

/-- Statistic on one factor. -/
def pulse (A : Mask r) (s : Tag r) (f : Tick r) : RV r.Atom :=
  ∑ m ∈ A, weight j m • coord (f,s,m)

/-- Statistic summed over factors. -/
def total (A : Mask r) (s : Tag r) : RV r.Atom := ∑ f, pulse j A s f

lemma pulse_eval (A s f ω) :
    pulse j A s f ω = ∑ m ∈ A, weight j m * ω (f,s,m) := by
  rw [pulse, RV.sum_eval]
  rfl

lemma total_eval (A s ω) :
    total j A s ω = ∑ f, pulse j A s f ω := RV.sum_eval ..

lemma pulse_congr (A) {s s' f} {ω ω' : Ω r}
    (h : ∀ m ∈ A, ω (f,s,m) = ω' (f,s',m)) :
    pulse j A s f ω = pulse j A s' f ω' := by
  rw [pulse_eval, pulse_eval]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [h m hm]

lemma total_congr (A) {s} {ω ω' : Ω r}
    (h : ∀ f, ∀ m ∈ A, ω (f,s,m) = ω' (f,s,m)) :
    total j A s ω = total j A s ω' := by
  rw [total_eval, total_eval]
  exact Finset.sum_congr rfl fun f _ ↦ pulse_congr j _ (h f)

lemma pulse_meas (A) {s f} {Q : Set r.Atom}
    (h : ∀ m ∈ A, (f,s,m) ∈ Q) :
    Measurable[fields Q] (pulse j A s f) := by
  change Measurable[fields Q] (fun ω ↦ pulse j A s f ω)
  simp only [pulse_eval]
  exact Finset.measurable_sum _ fun m hm ↦ measurable_const.mul (fields_eval (h m hm))

lemma total_meas (A) {s} {Q : Set r.Atom}
    (h : ∀ f, ∀ m ∈ A, (f,s,m) ∈ Q) :
    Measurable[fields Q] (total j A s) := by
  change Measurable[fields Q] (fun ω ↦ total j A s ω)
  simp only [total_eval]
  exact Finset.measurable_sum _ fun f _ ↦ pulse_meas j _ (h f)

lemma cov_pulse (A s f A' s' f') :
    (model r).c (pulse j A s f) (pulse j A' s' f') =
      if f=f' then (if s=s' then 2 * r.info j (A ∩ A') / r.copies else 0) else 0 := by
  rw [pulse, Model.c_sum_left]
  simp only [pulse, Model.c_sum_right, Model.c_smul_left, Model.c_smul_right,
    model_cov, Prod.mk.injEq]
  by_cases hf : f=f'
  · by_cases hs : s=s'
    · simp only [hf, hs, true_and, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.sum_ite_mem]
      rw [energy, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    · simp [hs]
  · simp [hf]

lemma cov_pulse_total (A s f A' s') :
    (model r).c (pulse j A s f) (total j A' s') =
      if s=s' then 2 * r.info j (A ∩ A') / r.copies else 0 := by
  rw [total, Model.c_sum_right]
  simp only [cov_pulse, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma cov_total (A s A' s') :
    (model r).c (total j A s) (total j A' s') =
      if s=s' then 2 * r.info j (A ∩ A') else 0 := by
  rw [total, Model.c_sum_left]
  simp_rw [cov_pulse_total]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_ite, mul_zero, mul_div_cancel₀ _ (by money)]

lemma var_pulse (A s f) :
    (model r).c (pulse j A s f) (pulse j A s f) = 2 * r.info j A / r.copies := by
  rw [cov_pulse, ite_eq_left rfl, ite_eq_left rfl, Finset.inter_self]

lemma var_total (A s) :
    (model r).c (total j A s) (total j A s) = 2 * r.info j A := by
  rw [cov_total, ite_eq_left rfl, Finset.inter_self]

/-- Family available while working on the walk on target mask A:
every observable whose covariance with each walk increment is
the corresponding fraction of its covariance with the total. -/
def Readers (A : Mask r) : Set (RV r.Atom) :=
  {Y | ∀ f, (model r).c (pulse j A none f) Y =
    (model r).c (total j A none) Y / r.copies}

abbrev readers (A) := fun y : Readers j A ↦ y.val

lemma sees_total (A A' s') :
    Measurable[sees (readers j A)] (total j A' s') := by
  have mem : total j A' s' ∈ Readers j A := by
    intro f
    rw [cov_pulse_total, cov_total]
    split
    · rfl
    · rw [zero_div]
  exact sees_eval (readers j A) ⟨_,mem⟩

lemma sees_pulse (A A' s') (h : s' = none → Disjoint A A') (f) :
    Measurable[sees (readers j A)] (pulse j A' s' f) := by
  have mem : pulse j A' s' f ∈ Readers j A := by
    intro g
    rw [cov_pulse, (model r).symm, cov_pulse_total, Finset.inter_comm A' A]
    by_cases hs : s' = none
    · simp [Finset.disjoint_iff_inter_eq_empty.mp (h hs), info_empty]

    · simp [hs, Ne.symm hs]
  exact sees_eval (readers j A) ⟨_,mem⟩

end OAI.NumberTheory.BSD.C04.G.Hunt
