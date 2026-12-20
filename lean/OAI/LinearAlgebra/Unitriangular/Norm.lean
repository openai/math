module

public import OAI.LinearAlgebra.Unitriangular.Basic
public import OAI.Analysis.Nonarchimedean.ContractiveHom
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Growth bounds on unitriangular matrices

For `r ≥ 1`, the bound `‖g‖ ≤ r` requires `‖g i j‖ ≤ r ^ (j - i)` above
the diagonal. Over a nonarchimedean ring these bounds define a filtration by
subgroups.
-/

@[expose] public section

noncomputable section

namespace OAI.LinearAlgebra.Unitriangular

open OAI.Analysis.Nonarchimedean

variable {m n : ℕ} {R S : Type*} [NormedCommRing R] [NormedCommRing S]

variable {x y : Unitriangular n R} {r : ℝ}

instance : Norm (Unitriangular n R) where
  norm x := sInf {r : ℝ | 1 ≤ r ∧
    ∀ (i j : Fin n), i < j → ‖x i j‖ ≤ r ^ (j.val - i.val)}

theorem norm_le_iff_upper :
    ‖x‖ ≤ r ↔ 1 ≤ r ∧ ∀ (i j : Fin n), i < j → ‖x i j‖ ≤ r ^ (j.val - i.val) := by
  let s := {r : ℝ | 1 ≤ r ∧ ∀ (i j : Fin n), i < j → ‖x i j‖ ≤ r ^ (j.val - i.val)}
  change sInf s ≤ r ↔ r ∈ s
  have hb : BddBelow s := ⟨1, fun _ h => h.1⟩
  refine ⟨fun h => ?_, csInf_le hb⟩
  have hmem : sInf s ∈ s := by
    refine IsClosed.csInf_mem ?_ ?_ hb
    · simp only [s, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_le continuous_const continuous_id).inter <|
        isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le continuous_const (continuous_id.pow _)
    · obtain ⟨t, ht⟩ := (Set.finite_range fun p : Fin n × Fin n => ‖x p.1 p.2‖).bddAbove
      refine ⟨max 1 t, le_max_left .., fun i j hij => ?_⟩
      have : ‖x i j‖ ≤ max 1 t := (ht ⟨(i, j), rfl⟩).trans (le_max_right ..)
      rw [← pow_one (max 1 t)] at this
      exact this.trans (pow_le_pow_right₀ (le_max_left ..) (by omega))
  exact ⟨hmem.1.trans h, fun i j hij => (hmem.2 i j hij).trans
    (pow_le_pow_left₀ (zero_le_one.trans hmem.1) h _)⟩

theorem one_le_norm (x : Unitriangular n R) : 1 ≤ ‖x‖ :=
  (norm_le_iff_upper.mp le_rfl).1

theorem norm_one : ‖(1 : Unitriangular n R)‖ = 1 := by
  refine le_antisymm (norm_le_iff_upper.mpr ⟨le_rfl, fun i j hij => ?_⟩) (one_le_norm _)
  simp [one_apply_ne hij.ne]

instance : NormOneClass (Unitriangular n R) := ⟨norm_one⟩

theorem norm_map_le (f : R →+*₁ S) (x : Unitriangular n R) : ‖map f.toRingHom x‖ ≤ ‖x‖ := by
  obtain ⟨h, hh⟩ := norm_le_iff_upper.mp (le_refl ‖x‖)
  exact norm_le_iff_upper.mpr ⟨h, fun i j hij => (f.norm_le _).trans (hh i j hij)⟩

theorem norm_map (f : R →+*₁ S) (hf : Isometry f) (x : Unitriangular n R) :
    ‖map f.toRingHom x‖ = ‖x‖ := by
  obtain ⟨h, hh⟩ := norm_le_iff_upper.mp (le_refl ‖map f.toRingHom x‖)
  refine le_antisymm (norm_map_le ..) (norm_le_iff_upper.mpr ⟨h, fun i j hij => ?_⟩)
  rw [← hf.norm_map_of_map_zero (map_zero f)]
  exact hh i j hij

theorem norm_leadingBlock_le (h : m ≤ n) (x : Unitriangular n R) : ‖leadingBlock h x‖ ≤ ‖x‖ := by
  obtain ⟨h', hh⟩ := norm_le_iff_upper.mp (le_refl ‖x‖)
  exact norm_le_iff_upper.mpr ⟨h', fun i j hij => hh (i.castLE h) (j.castLE h) hij⟩

section
variable [NormOneLeOne R]

theorem norm_le_iff :
    ‖x‖ ≤ r ↔ 1 ≤ r ∧ ∀ i j, ‖x i j‖ ≤ r ^ (j.val - i.val) := by
  rw [norm_le_iff_upper]
  refine ⟨fun h => ⟨h.1, fun i j => ?_⟩, fun h => ⟨h.1, fun i j _ => h.2 i j⟩⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h.2 _ _ hij
  · simpa only [diag_one, Nat.sub_self, pow_zero] using (norm_one_le (R := R))
  · rw [x.below_diag_zero hij, norm_zero]
    exact pow_nonneg (zero_le_one.trans h.1) _

theorem entry_le (h : ‖x‖ ≤ r) (i j : Fin n) : ‖x i j‖ ≤ r ^ (j.val - i.val) :=
  (norm_le_iff.mp h).2 i j

theorem entry_le_pow (h : ‖x‖ ≤ r) (i j : Fin n) : ‖x i j‖ ≤ r ^ n :=
  (entry_le h i j).trans (pow_le_pow_right₀ ((one_le_norm _).trans h) (by omega))

theorem norm_le_one_iff : ‖x‖ ≤ 1 ↔ ∀ i j, ‖x i j‖ ≤ 1 := by
  simp only [norm_le_iff, le_refl, true_and, one_pow]

open IsUltrametricDist

private theorem mul_entry_term (hr : 0 ≤ r) (i j k : Fin n)
    (hx : ‖x‖ ≤ r) (hy : i ≤ k → ‖y k j‖ ≤ r ^ (j.val - k.val)) :
    ‖x i k * y k j‖ ≤ r ^ (j.val - i.val) := by
  rcases lt_or_ge k i with hik | hik
  · rw [x.below_diag_zero hik, zero_mul, norm_zero]
    exact pow_nonneg hr _
  rcases lt_or_ge j k with hkj | hkj
  · rw [y.below_diag_zero hkj, mul_zero, norm_zero]
    exact pow_nonneg hr _
  rw [show j.val - i.val = (k.val - i.val) + (j.val - k.val) by omega, pow_add]
  exact (norm_mul_le ..).trans
    (mul_le_mul (entry_le hx i k) (hy hik) (norm_nonneg _) (pow_nonneg hr _))

variable [IsUltrametricDist R]

theorem mul_le (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x * y‖ ≤ r := by
  have hr := (one_le_norm x).trans hx
  have hr' := zero_le_one.trans hr
  refine norm_le_iff.mpr ⟨hr, fun i j => ?_⟩
  rw [mul_apply]
  exact norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr' _) fun k _ =>
    mul_entry_term hr' _ _ _ hx (fun _ => entry_le hy k j)

theorem norm_mul_le_max (x y : Unitriangular n R) : ‖x * y‖ ≤ max ‖x‖ ‖y‖ :=
  mul_le (le_max_left ..) (le_max_right ..)

private theorem le_of_mul_le (hx : ‖x‖ ≤ r) (h : ‖x * y‖ ≤ r) : ‖y‖ ≤ r := by
  have hr := (one_le_norm x).trans hx
  have hr' := zero_le_one.trans hr
  refine norm_le_iff.mpr ⟨hr, fun i j => ?_⟩
  induction i using (measure fun i : Fin n => n - i.val).wf.induction with
  | h i ih =>
    let s := Finset.univ.erase i
    have e : y i j = (x * y) i j - ∑ k ∈ s, x i k * y k j := by
      rw [mul_apply, eq_sub_iff_add_eq, add_comm, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        diag_one, one_mul]
    rw [e, sub_eq_add_neg]
    refine (norm_add_le_max ..).trans <| max_le (entry_le h _ _) ?_
    rw [norm_neg]
    exact norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr' _) fun k hk =>
      mul_entry_term hr' _ _ _ hx fun hik => ih k (by
        have := (Finset.mem_erase.mp hk).1
        change n - k.val < n - i.val
        omega)

private theorem norm_inv_le (x : Unitriangular n R) : ‖x⁻¹‖ ≤ ‖x‖ := by
  apply le_of_mul_le (le_refl ‖x‖)
  rw [mul_inv_cancel, norm_one]
  exact one_le_norm _

@[simp] theorem norm_inv (x : Unitriangular n R) : ‖x⁻¹‖ = ‖x‖ :=
  (norm_inv_le _).antisymm (by simpa only [inv_inv] using norm_inv_le x⁻¹)

theorem norm_div_symm (x y : Unitriangular n R) : ‖x / y‖ = ‖y / x‖ := by
  rw [← norm_inv, inv_div]

theorem div_le (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x / y‖ ≤ r := by
  rw [div_eq_mul_inv]
  exact mul_le hx (by rw [norm_inv]; exact hy)

theorem norm_div_le_trans {z : Unitriangular n R} (hxy : ‖x / y‖ ≤ r) (hyz : ‖y / z‖ ≤ r) :
    ‖x / z‖ ≤ r := by
  simpa only [div_mul_div_cancel] using mul_le hxy hyz

theorem norm_div_trans (x y z : Unitriangular n R) : ‖x / z‖ ≤ max ‖x / y‖ ‖y / z‖ :=
  norm_div_le_trans (le_max_left ..) (le_max_right ..)

theorem norm_div_eq_of_le_one (h : ‖x / y‖ ≤ 1) (z : Unitriangular n R) : ‖x / z‖ = ‖y / z‖ := by
  exact le_antisymm
    (norm_div_le_trans (h.trans (one_le_norm _)) le_rfl)
    (norm_div_le_trans ((norm_div_symm y x).trans_le (h.trans (one_le_norm _))) le_rfl)

end

/-- For every `ε > 1`, there is a change of frame over the base whose
right quotient from `y` has weighted norm at most `ε`. -/
def ApproximableOver (f : R →+*₁ S) (y : Unitriangular n S) : Prop :=
  ∀ ε : ℝ, 1 < ε → ∃ x : Unitriangular n R, ‖y / map f.toRingHom x‖ ≤ ε

section ApproximableOver

variable {R' S' : Type*} [NormedCommRing R'] [NormedCommRing S']
  {f : R →+*₁ S} {y : Unitriangular n S}

theorem map_normNonincreasing_comp (g : S →+*₁ S') (f : R →+*₁ S) (x : Unitriangular n R) :
    map (g.comp f).toRingHom x = map g.toRingHom (map f.toRingHom x) :=
  rfl

theorem map_square {f' : R' →+*₁ S'}
    {a : R →+*₁ R'} {b : S →+*₁ S'} (h : b.comp f = f'.comp a) (x : Unitriangular n R) :
    map b.toRingHom (map f.toRingHom x) = map f'.toRingHom (map a.toRingHom x) := by
  rw [← map_normNonincreasing_comp, ← map_normNonincreasing_comp, h]

theorem ApproximableOver.square (hy : ApproximableOver f y) (f' : R' →+*₁ S')
    (a : R →+*₁ R') (b : S →+*₁ S') (h : b.comp f = f'.comp a) :
    ApproximableOver f' (map b.toRingHom y) := by
  intro ε he
  obtain ⟨x, hx⟩ := hy ε he
  refine ⟨map a.toRingHom x, ?_⟩
  rw [← map_square h, ← map_div]
  exact (norm_map_le ..).trans hx

theorem ApproximableOver.of_div_le_one [NormOneLeOne S] [IsUltrametricDist S]
    (hy : ApproximableOver f y) {z : Unitriangular n S} (h : ‖z / y‖ ≤ 1) :
    ApproximableOver f z := by
  intro ε he
  obtain ⟨x, hx⟩ := hy ε he
  exact ⟨x, norm_div_le_trans (h.trans he.le) hx⟩

theorem approximableOver_map (f : R →+*₁ S) (x : Unitriangular n R) :
    ApproximableOver f (map f.toRingHom x) :=
  fun _ h => ⟨x, by rw [div_self', norm_one]; exact h.le⟩

theorem ApproximableOver.mul_map (hy : ApproximableOver f y) (x : Unitriangular n R) :
    ApproximableOver f (y * map f.toRingHom x) := by
  intro ε he
  obtain ⟨z, hz⟩ := hy ε he
  exact ⟨z * x, by simpa only [map_mul, mul_div_mul_right_eq_div] using hz⟩

/-- Two contractive maps that agree on the base carry an approximable
frame to frames whose ratio is integral. -/
theorem ApproximableOver.norm_div_le_one_of_agree [NormOneLeOne S'] [IsUltrametricDist S']
    (hy : ApproximableOver f y) (a b : S →+*₁ S') (h : a.comp f = b.comp f) :
    ‖map a.toRingHom y / map b.toRingHom y‖ ≤ 1 := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε he
  obtain ⟨x, hx⟩ := hy ε he
  have aux (c : S →+*₁ S') :
      ‖map c.toRingHom y / map (c.comp f).toRingHom x‖ ≤ ε := by
    rw [map_normNonincreasing_comp, ← map_div]
    exact (norm_map_le ..).trans hx
  apply norm_div_le_trans (aux a)
  rw [norm_div_symm, h]
  exact aux b

end ApproximableOver

end OAI.LinearAlgebra.Unitriangular
