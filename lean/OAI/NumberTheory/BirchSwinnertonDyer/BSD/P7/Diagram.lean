module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Lovasz
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Plane.ArenaOps


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P7.Transport
open SharedCat Finset
open scoped Classical

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Ω : Type} {n : ℝ} (q : Cut) (A : Arena X Ω n)
variable {I Y : Type}

/-- Test supported on a single side, one activated kernel. -/
def atom (i : I) (x : X) (o : Obs Ω) : Test I A.Z := fun j =>
  if j = i then
    ⟨fun s => A.block x (A.level q.h o s),
     fun _ _ h => A.block_mono le_rfl (A.level_antitone _ _ h)⟩
  else ⊤

theorem read_atom (i : I) (x : X) (o : Obs Ω) (j : I) (s : ℝ) :
    readTest (atom q A i x o) j s =
      if j = i then A.block x (A.level q.h o s) else ⊤ := by
  unfold readTest atom
  split <;> rfl

theorem atom_mono (i : I) {x x' : X} (h : x ≤ x') (o : Obs Ω) :
    atom q A i x o ≤ atom q A i x' o := by
  refine test_le.mpr (fun j s => ?_)
  rw [read_atom, read_atom]
  split
  · exact A.block_mono h le_rfl
  · exact le_rfl

theorem atom_top (i : I) (o : Obs Ω) : atom q A i ⊤ o = ⊤ := by
  refine test_ext (fun j s => ?_)
  simp [read_atom, readTest_top]

theorem atom_inf {α : Type*} (i : I) (T : Finset α) (f : α → X) (o : Obs Ω) :
    atom q A i (T.inf f) o = T.inf fun a => atom q A i (f a) o := by
  refine test_ext (fun j s => ?_)
  rw [read_atom, readTest_finset_inf]
  by_cases h : j = i
  · simp [read_atom, h, A.block_finset_inf_left]
  · simp [read_atom, h]

/-- Joint test with active set U. -/
def joint (S : I × Y → X) (o : I × Y → Obs Ω) (U : Finset (I × Y)) :=
  U.inf fun y => atom q A y.1 (S y) (o y)

theorem joint_mono {S S' : I × Y → X} (h : S ≤ S') (o : I × Y → Obs Ω) (U : Finset (I × Y)) :
    joint q A S o U ≤ joint q A S' o U :=
  inf_mono_fun (fun y _ => atom_mono q A _ (h y) _)

theorem fixed_le_atom (i : I) {x x' : X} (h : x ≤ x') (o : Obs Ω) :
    fixed (A.cylX x) ≤ atom q A i x' o := by
  refine test_le.mpr (fun j s => ?_)
  rw [readTest_fixed, read_atom]
  split
  · exact (OrderHomClass.mono A.cylX h).trans le_sup_left
  · exact le_top

theorem fixed_le_joint {x : X} {S : I × Y → X} (h : ∀ y, x ≤ S y)
    (o : I × Y → Obs Ω) (U : Finset (I × Y)) :
    fixed (A.cylX x) ≤ joint q A S o U := by
  exact Finset.le_inf (fun y _ => fixed_le_atom q A _ (h y) _)

/-- Cost rate, after averaging over sides I. -/
def rate (I : Type) [Fintype I] (h : ℝ) := h / Fintype.card I

def noise (n : ℝ) (d : ℕ) := 2 * Real.sqrt (Real.log d / Real.log 2 / n)

theorem noise_nonneg (n : ℝ) (d : ℕ) : 0 ≤ noise n d := by unfold noise; positivity

variable [Fintype I]

theorem rate_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ rate I h :=
  div_nonneg hh (by positivity)

theorem rate_mul_sum_le [Nonempty I] [Fintype Y] {h b : ℝ} (hh : 0 ≤ h)
    {f : I × Y → ℝ} (hf : ∀ i, ∑ y, f (i,y) ≤ b) :
    rate I h * ∑ y, f y ≤ h * b := by
  rw [Fintype.sum_prod_type]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hf i)) (rate_nonneg hh)).trans
  rw [rate, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, div_mul_cancel₀]
  exact_mod_cast (Fintype.card_pos (α := I)).ne'

open intervalIntegral

private theorem gap_atom (i : I) (x x' : X) (o o' : Obs Ω) :
    q.gap (atom q A i x o) (atom q A i x' o') =
      rate I (∫ s in -q.h..q.h,
        dirDist (A.block x (A.level q.h o s)) (A.block x' (A.level q.h o' s))) := by
  rw [Cut.gap, expect_eq_sum_div_card, card_univ, sum_eq_single i]
  · simp [read_atom, rate]
  · intro j _ h
    simp [read_atom, h, dirDist]
  · exact fun h => (h (mem_univ _)).elim

/-- With label fixed, integrated detection gap scales exactly. -/
theorem gap_atom_left (i : I) (x x' : X) (o : Obs Ω) :
    q.gap (atom q A i x o) (atom q A i x' o) = rate I q.h * dirDist x x' := by
  have h (y : A.Y) :
      dirDist (A.block x y) (A.block x' y) = (1 - size y) * dirDist x x' := by
    rw [dirDist, ← A.block_inf_left, A.block_size, A.block_size, dirDist]
    ring
  have hi : IntervalIntegrable (fun s => size (A.level q.h o s)) MeasureTheory.volume (-q.h) q.h :=
    (size_mono.comp_antitone (A.level_antitone _ _)).intervalIntegrable
  simp only [gap_atom, h, rate]
  rw [integral_mul_const, integral_sub intervalIntegrable_const hi, integral_const,
    A.level_int _ q.nonneg, smul_eq_mul]
  ring

/-- With kernel fixed, charge label change via the arena's list-entropy bound. -/
theorem gap_atom_right (i : I) (x : X) (o o' : Obs Ω) (d : ℕ)
    (close : x ≠ ⊤ → o.ListBound o' d ∧ o'.ListBound o d) :
    q.gap (atom q A i x o) (atom q A i x o') ≤ rate I (noise n d) * codim x := by
  by_cases hx : x = ⊤
  · rw [hx, atom_top, atom_top, q.gap_eq_zero le_rfl, codim_top, mul_zero]
  rw [gap_atom, rate, rate, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hanti (u : Obs Ω) : Antitone fun s => A.block x (A.level q.h u s) :=
    fun _ _ h => A.block_mono le_rfl (A.level_antitone _ _ h)
  apply (integral_mono q.lo (dirInt (hanti o) (hanti o') ..)
    (distInt (hanti o) (hanti o') ..) (fun _ => dirDist_le_dist ..)).trans
  simp only [A.block_dist_right]
  rw [integral_const_mul, ← A.topX, ← codim, mul_comm (noise n d)]
  exact mul_le_mul_of_nonneg_left
    (A.level_error _ q.nonneg o o' d (close hx).1 (close hx).2) (codim_nonneg x)

/-- Cost of activating U. -/
def pay (S : I × Y → X) (o : I × Y → Obs Ω) (U : Finset (I × Y)) :=
  q.value (joint q A S o U)

variable (S : I × Y → X) (o : I × Y → Obs Ω)

theorem increment_pay (U : Finset (I × Y)) (y : I × Y) :
    increment (pay q A S o) U y =
      q.value (atom q A y.1 (S y) (o y) ⊓ joint q A S o U) -
      q.value (joint q A S o U) := by
  rw [increment_eq, pay, joint, inf_insert]
  rfl

theorem subcost_pay : Subcost (pay q A S o) where
  empty := by rw [pay, joint, inf_empty, q.value_top]
  mono _ _ h := q.value_anti (inf_mono h)
  diminishing h y := by
    rw [increment_pay, increment_pay]
    exact q.exchange A.rich (inf_mono h) _

theorem increment_pay_le (U : Finset (I × Y)) (y : I × Y) :
    increment (pay q A S o) U y ≤ rate I q.h * codim (S y) := by
  rw [increment_pay, ← dirDist_top_eq_codim, ← gap_atom_left q A y.1 _ _ (o y), atom_top]
  simpa only [top_inf_eq] using
    q.value_inf_compare (atom q A y.1 (S y) (o y)) ⊤ (joint q A S o U)

/-- Activation system attached to the given kernels `S`. -/
def act : Activation (I × Y) (Obs Ω) where
  C := pay q A S
  sub := subcost_pay q A S
  congr U o₁ o₂ h := by
    unfold pay joint
    exact congrArg _ (inf_congr rfl (fun y hy => by rw [h y hy]))
  cap y := rate I q.h * codim (S y)
  cap_nonneg y := mul_nonneg (rate_nonneg q.nonneg) (codim_nonneg _)
  cap_bound := increment_pay_le q A S

theorem act_C : (act q A S).C o = pay q A S o := rfl

theorem act_budget [Fintype Y] : (act q A S).budget = rate I q.h * ∑ y, codim (S y) := by
  rw [mul_sum]
  rfl

/-- Invariance when simultaneously permuting all string labels.
Kernels that detect nothing can be ignored. -/
theorem pay_equiv (o' : I × Y → Obs Ω) (e : Equiv.Perm Ω)
    (h : ∀ y, S y ≠ ⊤ → o' y = (o y).comap e) :
    pay q A S o = pay q A S o' := by
  funext U
  refine q.value_equiv (A.action e) (A.action_size e) _ _ (fun i s => ?_)
  rw [joint, joint, readTest_finset_inf, readTest_finset_inf, map_finset_inf]
  refine inf_congr rfl (fun y _ => ?_)
  rw [Function.comp_apply]
  by_cases hy : S y = ⊤
  · simp only [hy, atom_top, readTest_top, map_top]
  · rw [h y hy, read_atom, read_atom]
    split
    · exact A.action_block ..
    · exact map_top _

/-- Change of observations, with fixed kernels. -/
theorem pay_diff_obs (U : Finset (I × Y)) (o' : I × Y → Obs Ω) (d : ℕ)
    (h : ∀ y, S y ≠ ⊤ → (o y).ListBound (o' y) d ∧ (o' y).ListBound (o y) d) :
    |pay q A S o U - pay q A S o' U| ≤ rate I (noise n d) * ∑ y ∈ U, codim (S y) := by
  rw [abs_sub_le_iff, mul_sum]
  constructor
  · exact (q.value_compare ..).trans ((q.gap_finset_inf ..).trans (sum_le_sum
      (fun y _ => gap_atom_right q A _ _ _ _ _ (fun hy => (h y hy).symm))))
  · exact (q.value_compare ..).trans ((q.gap_finset_inf ..).trans (sum_le_sum
      (fun y _ => gap_atom_right q A _ _ _ _ _ (h y))))

/-- With everything activated, this is the cost of the readings. -/
theorem pay_univ [Fintype Y] :
    pay q A S o univ = cost q.h q.t (A.bySide q.h S o) := by
  rw [pay, Cut.value]
  congr 1
  funext i s
  rw [joint, readTest_finset_inf, Arena.bySide, Arena.reading]
  apply le_antisymm
  · refine Finset.le_inf (fun y _ => (inf_le (mem_univ (i,y))).trans ?_)
    rw [read_atom]
    simp
  · refine Finset.le_inf ?_
    rintro ⟨j,y⟩ _
    rw [read_atom]
    by_cases h : i = j
    · subst j
      simpa using (inf_le (mem_univ y))
    · simp [h]

end BSD.P7.Transport


namespace BSD.P7.Diagram
open SharedCat Transport Finset

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Ω : Type} {n : ℝ}
variable {I J Y Z : Type} [Fintype Y] [Fintype Z] {δ : ℝ} {g : Bip I J Y Z δ}
section
variable (D : Diagram g X) (q : Cut) (A : Arena X Ω n)

/-- Kernels on edges incident to z. -/
def incident (z : J × Z) (y : I × Y) := D.E y z

variable [Fintype I]

theorem pay_incident_inv (z : J × Z) (o o' : I × Y → Obs Ω) (e : Equiv.Perm Ω)
    (h : ∀ y, 0 < g.f y z → o y = (o' y).comap e) :
    pay q A (D.incident z) o = pay q A (D.incident z) o' :=
  (pay_equiv q A _ _ _ e (fun y hy => h y (of_not_not (mt (D.E_eq_top y z) hy)))).symm

theorem keep [Nonempty I] (o : I × Y → Obs Ω) (U : Finset (I × Y)) (y : I × Y) (T : Finset (J × Z)) :
    increment (pay q A D.S o) U y ≤
      (∑ z ∈ T, increment (pay q A (D.incident z) o) U y) +
        rate I q.h * g.μ y * (max (1 - ∑ z ∈ T, g.f y z) 0 + δ) := by
  let K := joint q A D.S o U
  let x := T.inf (D.E y)
  have hx : D.S y ≤ x := Finset.le_inf (fun _ _ => D.S_le_E ..)
  simp only [increment_pay]
  refine (q.transfer_stack A.rich (fun z : T => A.cylX (D.T z)) K
    (fun z => joint q A (D.incident z.val) o U)
    _ (fun z => atom q A y.1 (D.E y z) (o y))
    (fun z => joint_mono q A (fun _ => D.S_le_E ..) _ _)
    (fun z => fixed_le_joint q A (fun _ => D.T_le_E ..) _ _)
    (fun z => fixed_le_atom q A _ (D.T_le_E ..) _)).trans ?_
  apply add_le_add
  · rw [← sum_attach T]
    exact le_rfl
  rw [← atom_inf, show univ = T.attach from rfl, inf_attach]
  rw [gap_atom_left, dirDist_eq_codim_sub hx, mul_assoc]
  exact mul_le_mul_of_nonneg_left (D.erasure y T) (rate_nonneg q.nonneg)

omit [Fintype I] in
private theorem fee_defect (hδ : 0 ≤ δ) (j : J) :
    (∑ z, q.fee (A.cylX (D.T (j,z)))) -
      q.fee (univ.inf fun z => A.cylX (D.T (j,z))) ≤ 2 * q.h * δ := by
  have hcyl (x : X) : codim (A.cylX x) = codim x := by
    rw [codim, codim, A.cylX_size, A.topZ, A.topX]
  have hinf :
      (univ.inf fun z => A.cylX (D.T (j,z))) = A.cylX ⊥ := by
    rw [← D.inf_T j, map_finset_inf]
    rfl
  simp only [hinf, Cut.fee_def, hcyl, codim_bot, D.size_top]
  rw [← mul_sum, ← mul_sub]
  have h : (∑ z, codim (D.T (j,z))) - 1 ≤ δ := sub_le_iff_le_add'.mpr (D.sum_T_le j)
  exact (mul_le_mul_of_nonneg_left h q.weight_nonneg).trans
    (mul_le_mul_of_nonneg_right q.weight_le hδ)

def localSum (j : J) (o : I × Y → Obs Ω) :=
  ∑ z, pay q A (D.incident (j,z)) o univ

private theorem edge_joint (j : J) (o : I × Y → Obs Ω) :
    A.edgeCost q.h q.t D j o =
      q.value (univ.inf fun z => joint q A (D.incident (j,z)) o univ) := by
  rw [Arena.edgeCost, ← pay_univ, pay]
  congr 1
  unfold joint
  apply le_antisymm
  · refine Finset.le_inf fun z _ => Finset.le_inf ?_
    rintro ⟨i,y⟩ _
    exact inf_le (mem_univ (i,y,z))
  · refine Finset.le_inf ?_
    rintro ⟨i,y,z⟩ _
    exact (inf_le (mem_univ z)).trans (inf_le (mem_univ (i,y)))

variable [Nonempty I]

/-- Refined cost agrees up to sink defect with the sum at sinks. -/
theorem edge_local (hδ : 0 ≤ δ) (j : J) (o : I × Y → Obs Ω) :
    A.edgeCost q.h q.t D j o ≤ D.localSum q A j o ∧
      D.localSum q A j o ≤ A.edgeCost q.h q.t D j o + 2 * q.h * δ := by
  rw [D.edge_joint]
  obtain ⟨lo, hi⟩ := q.joint_vs_sum A.rich (fun z => A.cylX (D.T (j,z)))
    (fun z => joint q A (D.incident (j,z)) o univ)
    (fun _ => fixed_le_joint q A (fun _ => D.T_le_E ..) _ _)
  exact ⟨lo, hi.trans (add_le_add le_rfl (D.fee_defect q A hδ j))⟩

theorem sum_incident_pay_le (hδ : 0 ≤ δ) (j : J) (o : I × Y → Obs Ω) :
    ∑ z, pay q A (D.incident (j,z)) o univ ≤ pay q A D.S o univ + 2 * q.h * δ := by
  apply (D.edge_local q A hδ j o).2.trans
  rw [D.edge_joint]
  apply add_le_add _ le_rfl
  exact q.value_anti (Finset.le_inf (fun _ _ => joint_mono q A (fun _ => D.S_le_E ..) _ _))

private theorem rate_sum_source (hδ : δ ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    rate I a * ∑ y, codim (D.S y) ≤ 2 * a := by
  rw [mul_comm 2]
  exact rate_mul_sum_le ha (fun i => (D.sum_S_le i).trans (by linarith))

private theorem rate_sum_incident (hδ : δ ≤ 1) (j : J) {a : ℝ} (ha : 0 ≤ a) :
    ∑ z, rate I a * ∑ y, codim (D.incident (j,z) y) ≤ 2 * a := by
  rw [← mul_sum, sum_comm, mul_comm 2]
  exact rate_mul_sum_le ha (fun i => (D.sum_E_le i j).trans (by linarith))

theorem budget_source (hδ : δ ≤ 1) : (act q A D.S).budget ≤ 2 * q.h := by
  rw [act_budget]
  exact D.rate_sum_source hδ q.nonneg

theorem cost_close (hδ : δ ≤ 1) (o o' : I × Y → Obs Ω) (d : ℕ)
    (h : ∀ y, (o y).ListBound (o' y) d ∧ (o' y).ListBound (o y) d) :
    |pay q A D.S o univ - pay q A D.S o' univ| ≤ 2 * noise n d :=
  (pay_diff_obs q A _ _ _ _ d (fun y _ => h y)).trans
    (D.rate_sum_source hδ (noise_nonneg n d))

/-- Like `cost_close`, but allowing a different change of coordinates
at each sink on one side; on the sum of local costs. -/
theorem cost_close_local (hδ : δ ≤ 1) (j : J) (o o' : I × Y → Obs Ω) (d : ℕ)
    (h : ∀ z : Z, ∃ e : Equiv.Perm Ω, ∀ y, 0 < g.f y (j,z) →
      ((o y).comap e).ListBound (o' y) d ∧ (o' y).ListBound ((o y).comap e) d) :
    |D.localSum q A j o - D.localSum q A j o'| ≤ 2 * noise n d := by
  rw [localSum, localSum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans (sum_le_sum ?_) (D.rate_sum_incident hδ j (noise_nonneg n d))
  intro z _
  obtain ⟨e,he⟩ := h z
  rw [pay_equiv q A _ o (fun y => (o y).comap e) e (fun _ _ => rfl)]
  exact pay_diff_obs q A _ _ _ _ d (fun y hy =>
    he y (of_not_not (mt (D.E_eq_top y (j,z)) hy)))

end

/-! ### Distribution of marginals over two sink sides -/

variable {κ : Type*} [LinearOrder κ] [Fintype I]
    {g₂ : Bip I (Fin 2) Y Z δ} (D : Diagram g₂ X)
    (q : Cut) (A : Arena X Ω n) (o : I × Y → Obs Ω) (k : I × Y ↪ κ)

local notation "m₀" => marginal k (pay q A D.S o)
local notation "m" => (fun z => marginal k (pay q A (D.incident z) o))

private theorem spread [Nonempty I] (hδ : δ ∈ Set.Icc 0 1) (y : I × Y) :
    ∑ z, |m z y - g₂.f y z * m₀ y| ≤
      3 * ((∑ z, m z y) - 2 * m₀ y) +
      16 * ((rate I q.h * g₂.μ y) * δ) +
      6 * ((rate I q.h * g₂.μ y) * |(∑ z, g₂.f y z) - 2|) := by
  have hr := rate_nonneg (I := I) q.nonneg
  have hμ := (g₂.μ_pos y).le
  have h₀ := (subcost_pay q A D.S o).marginal_nonneg k y
  have hm (z) := (subcost_pay q A (D.incident z) o).marginal_nonneg k y
  have h₀' : m₀ y ≤ 2 * (rate I q.h * g₂.μ y) := by
    apply (increment_pay_le ..).trans
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((D.S_le y).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hδ.2]) hμ)) hr
  have hm0 (z) (hz : g₂.f y z = 0) : m z y = 0 := by
    refine le_antisymm ((increment_pay_le ..).trans ?_) (hm z)
    rw [incident, D.codim_E, hz, mul_zero, mul_zero]
  rw [← mul_assoc 16, ← mul_assoc 6]
  exact median_bound (g₂.f y) (fun z => m z y) hδ.1 (mul_nonneg hr hμ) h₀ h₀'
    (g₂.f_nonneg y) (g₂.f_le y) hm hm0 (D.keep q A o _ y)

/-- Telescoping gives the aggregate upper comparison because on each
side the system of sinks is almost independent. -/
private theorem excess [Nonempty I] (hδ : 0 ≤ δ) :
    ∑ y, ((∑ z, m z y) - 2 * m₀ y) ≤ 4 * q.h * δ := by
  have hm (z) : (∑ y, m z y) = pay q A (D.incident z) o univ :=
    (subcost_pay ..).sum_marginal k
  rw [sum_sub_distrib, sum_comm, ← mul_sum, (subcost_pay ..).sum_marginal]
  simp only [hm]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  linarith only [D.sum_incident_pay_le q A hδ 0 o, D.sum_incident_pay_le q A hδ 1 o]

omit [Fintype I] in
private theorem outgoing_total (i : I) :
    ∑ y, (g₂.μ (i,y) * |(∑ z, g₂.f (i,y) z) - 2|) ≤ 2 * δ := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (g₂.outgoing i 0) (g₂.outgoing i 1))
  rw [← sum_add_distrib]
  refine sum_le_sum (fun y _ => ?_)
  rw [← mul_add, Fintype.sum_prod_type, Fin.sum_univ_two,
    show (2:ℝ) = 1 + 1 by norm_num, add_sub_add_comm]
  exact mul_le_mul_of_nonneg_left (abs_add_le ..) (g₂.μ_pos _).le

variable [Nonempty I]

theorem distribution (hδ : δ ∈ Set.Icc 0 1) :
    ∑ y, ∑ z, |m z y - g₂.f y z * m₀ y| ≤ 40 * q.h * δ := by
  apply (sum_le_sum (fun y _ => D.spread q A o k hδ y)).trans
  have h₁ := D.excess q A o k hδ.1
  have h₂ : (∑ y, rate I q.h * g₂.μ y * δ) ≤ q.h * δ := by
    simp only [mul_assoc]
    rw [← mul_sum]
    exact rate_mul_sum_le q.nonneg (fun i => by rw [← sum_mul, g₂.μ_sum, one_mul])
  have h₃ : (∑ y, rate I q.h * g₂.μ y * |(∑ z, g₂.f y z) - 2|) ≤ q.h * (2 * δ) := by
    simp only [mul_assoc]
    rw [← mul_sum]
    exact rate_mul_sum_le q.nonneg outgoing_total
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  linarith only [h₁,h₂,h₃]

theorem distribution_first (hδ : δ ∈ Set.Icc 0 1) :
    ∑ y, ∑ z, |m (0,z) y - g₂.f y (0,z) * m₀ y| ≤ 40 * q.h * δ := by
  refine le_trans (sum_le_sum ?_) (D.distribution q A o k hδ)
  intro y _
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => abs_nonneg _))

end BSD.P7.Diagram

end OAI.NumberTheory.BirchSwinnertonDyer
