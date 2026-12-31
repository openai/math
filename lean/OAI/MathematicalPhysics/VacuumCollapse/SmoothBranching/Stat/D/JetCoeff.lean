module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Jets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Jet coefficients and their action

We write real tensor coefficients through order-three terms. Each input slot
takes an entire jet indexed by `JetIx`. The action can take real or complex inputs
(complex-linear extension). `weight₂ ε` etc. supply monomials in the inverse frequency;
used for normalizing equations to order two.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false

public section

noncomputable section

open EAlg Ultra
open scoped ContDiff FastInstances

abbrev C1 := JetIx → Ten ℝ
abbrev C2 := JetIx → C1
abbrev C3 := JetIx → C2

variable {K E : Type} {S : Type*}

section
variable [Semiring K] [AddCommMonoid E] [Module K E]

/-- Contract a jet into a slot with arbitrary target. -/
def contract (c : JetIx → E) (u : Jets K) : E := ∑ i, u i • c i

theorem contract_eq_sum (c : JetIx → E) (u : Jets K) :
    contract c u = ∑ i, u i • c i := by rfl

theorem contract_add (c : JetIx → E) (u v : Jets K) :
    contract c (u + v) = contract c u + contract c v := by
  simp only [contract, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem add_contract (c d : JetIx → E) (u : Jets K) :
    contract (c + d) u = contract c u + contract d u := by
  simp only [contract, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem add_contract' (c d : JetIx → E) (u : Jets K) :
    contract (fun i => c i + d i) u = contract c u + contract d u :=
  add_contract ..

theorem contract_smul [SMul S K] [DistribSMul S E] [IsScalarTower S K E]
    (c : JetIx → E) (s : S) (u : Jets K) : contract c (s • u) = s • contract c u := by
  simp only [contract, Pi.smul_apply, smul_assoc, Finset.smul_sum]

theorem smul_contract [DistribSMul S E] [SMulCommClass K S E]
    (s : S) (c : JetIx → E) (u : Jets K) : contract (s • c) u = s • contract c u := by
  simp only [contract, Pi.smul_apply, smul_comm _ s, Finset.smul_sum]

theorem smul_contract' [DistribSMul S E] [SMulCommClass K S E]
    (s : S) (c : JetIx → E) (u : Jets K) :
    contract (fun i => s • c i) u = s • contract c u := smul_contract ..

theorem contract_zero (c : JetIx → E) : contract c (0 : Jets K) = 0 := by
  simp only [contract, Pi.zero_apply, zero_smul, Finset.sum_const_zero]

theorem zero_contract (u : Jets K) : contract (0 : JetIx → E) u = 0 := by
  simp only [contract, Pi.zero_apply, smul_zero, Finset.sum_const_zero]

theorem contract_single (c : JetIx → E) (i : JetIx) (r : K) :
    contract c (Pi.single i r) = r • c i := by
  simp only [contract, Pi.single_apply, ite_smul, zero_smul]
  exact Fintype.sum_ite_eq' _ _

theorem contract_apply {ι : Type} (c : JetIx → ι → E) (u : Jets K) (j : ι) :
    contract c u j = contract (fun i => c i j) u := by
  rw [contract, contract, Finset.sum_apply]
  rfl

theorem contract_map {F : Type} [AddCommMonoid F] [Module K F]
    (c : JetIx → E) (u : Jets K) (f : E → F)
    (ha : ∀ x y, f (x + y) = f x + f y) (hs : ∀ (r : K) x, f (r • x) = r • f x) :
    f (contract c u) = contract (fun i => f (c i)) u := by
  let g : E →ₗ[K] F := { toFun := f, map_add' := ha, map_smul' := hs }
  change g (contract c u) = contract (fun i => g (c i)) u
  simp only [contract, map_sum, map_smul]

end

theorem contract_exchange [CommSemiring K] [AddCommMonoid E] [Module K E]
    (c : JetIx → JetIx → E) (u v : Jets K) :
    contract (fun i => contract (c i) v) u =
    contract (fun j => contract (fun i => c i j) u) v := by
  simp only [contract, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

variable [RCLike K]

theorem contract_injectVec [AddCommMonoid E] [Module ℝ E] [Module K E] [IsScalarTower ℝ K E]
    (c : JetIx → E) (u : Jets ℝ) :
    contract c (injectVec K u) = contract c u := by
  unfold contract
  exact Finset.sum_congr rfl fun i _ => IsScalarTower.algebraMap_smul K (u i) _

attribute [local irreducible] contract

/-! ## The actions -/

@[expose] def act₁ (c : C1) (u : Jets K) : Ten K :=
  contract (fun i => injectVec K (c i)) u

@[expose] def act₂ (c : C2) (u v : Jets K) : Ten K :=
  contract (fun i => act₁ (c i) v) u

@[expose] def act₃ (c : C3) (u v w : Jets K) : Ten K :=
  contract (fun i => act₂ (c i) v w) u

theorem act₁_real (c : C1) (u : Jets ℝ) : act₁ c u = contract c u := rfl

theorem act₁_eq_sum (c : C1) (u : Jets K) :
    act₁ c u = ∑ i, u i • injectVec K (c i) := contract_eq_sum ..

theorem act₂_eq_sum (c : C2) (u v : Jets K) :
    act₂ c u v = ∑ i, ∑ j, u i • v j • injectVec K (c i j) := by
  simp only [act₂, contract_eq_sum, act₁_eq_sum, Finset.smul_sum]

theorem act₃_eq_sum (c : C3) (u v w : Jets K) :
    act₃ c u v w = ∑ i, ∑ j, ∑ k, u i • v j • w k • injectVec K (c i j k) := by
  simp only [act₃, contract_eq_sum, act₂_eq_sum, Finset.smul_sum]

/-! ## Linearity -/

theorem add_act₁ (c d : C1) (u : Jets K) : act₁ (c + d) u = act₁ c u + act₁ d u := by
  simp only [act₁, Pi.add_apply, map_add, add_contract']

theorem add_act₂ (c d : C2) (u v : Jets K) :
    act₂ (c + d) u v = act₂ c u v + act₂ d u v := by
  simp only [act₂, Pi.add_apply, add_act₁, add_contract']

theorem add_act₃ (c d : C3) (u v w : Jets K) :
    act₃ (c + d) u v w = act₃ c u v w + act₃ d u v w := by
  simp only [act₃, Pi.add_apply, add_act₂, add_contract']

theorem act₁_add (c : C1) (u v : Jets K) :
    act₁ c (u + v) = act₁ c u + act₁ c v := by
  simp only [act₁, contract_add]

theorem act₂_add_left (c : C2) (u u' v : Jets K) :
    act₂ c (u + u') v = act₂ c u v + act₂ c u' v := by
  simp only [act₂, contract_add]

theorem act₂_add_right (c : C2) (u v v' : Jets K) :
    act₂ c u (v + v') = act₂ c u v + act₂ c u v' := by
  simp only [act₂, act₁_add, add_contract']

theorem act₃_add_left (c : C3) (u u' v w : Jets K) :
    act₃ c (u + u') v w = act₃ c u v w + act₃ c u' v w := by
  simp only [act₃, contract_add]

theorem act₃_add_mid (c : C3) (u v v' w : Jets K) :
    act₃ c u (v + v') w = act₃ c u v w + act₃ c u v' w := by
  simp only [act₃, act₂_add_left, add_contract']

theorem act₃_add_right (c : C3) (u v w w' : Jets K) :
    act₃ c u v (w + w') = act₃ c u v w + act₃ c u v w' := by
  simp only [act₃, act₂_add_right, add_contract']

theorem smul_act₁ (r : ℝ) (c : C1) (u : Jets K) : act₁ (r • c) u = r • act₁ c u := by
  simp only [act₁, Pi.smul_apply, map_smul, smul_contract']

theorem smul_act₂ (r : ℝ) (c : C2) (u v : Jets K) :
    act₂ (r • c) u v = r • act₂ c u v := by
  simp only [act₂, Pi.smul_apply, smul_act₁, smul_contract']

theorem smul_act₃ (r : ℝ) (c : C3) (u v w : Jets K) :
    act₃ (r • c) u v w = r • act₃ c u v w := by
  simp only [act₃, Pi.smul_apply, smul_act₂, smul_contract']

section
variable [CommSemiring S] [Algebra S K]

theorem act₁_smul (c : C1) (s : S) (u : Jets K) :
    act₁ c (s • u) = s • act₁ c u := by
  simp only [act₁, contract_smul]

theorem act₂_smul_left (c : C2) (s : S) (u v : Jets K) :
    act₂ c (s • u) v = s • act₂ c u v := by
  simp only [act₂, contract_smul]

theorem act₂_smul_right (c : C2) (s : S) (u v : Jets K) :
    act₂ c u (s • v) = s • act₂ c u v := by
  simp only [act₂, act₁_smul, smul_contract']

theorem act₃_smul_left (c : C3) (s : S) (u v w : Jets K) :
    act₃ c (s • u) v w = s • act₃ c u v w := by
  simp only [act₃, contract_smul]

theorem act₃_smul_mid (c : C3) (s : S) (u v w : Jets K) :
    act₃ c u (s • v) w = s • act₃ c u v w := by
  simp only [act₃, act₂_smul_left, smul_contract']

theorem act₃_smul_right (c : C3) (s : S) (u v w : Jets K) :
    act₃ c u v (s • w) = s • act₃ c u v w := by
  simp only [act₃, act₂_smul_right, smul_contract']

end

theorem act₁_zero (c : C1) :
    act₁ c (0 : Jets K) = 0 := by
  simp only [act₁, contract_zero]

theorem act₂_zero_left (c : C2) (v : Jets K) :
    act₂ c 0 v = 0 := by
  simp only [act₂, contract_zero]

theorem act₂_zero_right (c : C2) (u : Jets K) :
    act₂ c u 0 = 0 := by
  simp only [act₂, act₁_zero, show (fun _ : JetIx => (0 : Ten K)) = 0 from rfl, zero_contract]

theorem act₃_zero_left (c : C3) (v w : Jets K) :
    act₃ c 0 v w = 0 := by
  simp only [act₃, contract_zero]

theorem act₃_zero_mid (c : C3) (u w : Jets K) :
    act₃ c u 0 w = 0 := by
  simp only [act₃, act₂_zero_left, show (fun _ : JetIx => (0 : Ten K)) = 0 from rfl, zero_contract]

theorem act₃_zero_right (c : C3) (u v : Jets K) :
    act₃ c u v 0 = 0 := by
  simp only [act₃, act₂_zero_right, show (fun _ : JetIx => (0 : Ten K)) = 0 from rfl, zero_contract]

/-! ## Insertion and complexification -/

theorem act₂_injectVec_left (c : C2) (u : Jets ℝ) (v : Jets K) :
    act₂ c (injectVec K u) v = act₁ (contract c u) v := by
  rw [act₂, contract_injectVec]
  exact (contract_map c u (fun d => act₁ d v) (fun _ _ => add_act₁ ..)
    (fun _ _ => smul_act₁ ..)).symm

theorem act₃_injectVec_left (c : C3) (u : Jets ℝ) (v w : Jets K) :
    act₃ c (injectVec K u) v w = act₂ (contract c u) v w := by
  rw [act₃, contract_injectVec]
  exact (contract_map c u (fun d => act₂ d v w) (fun _ _ => add_act₂ ..)
    (fun _ _ => smul_act₂ ..)).symm

theorem act₂_contract (c : C2) (u v : Jets ℝ) :
    act₂ c u v = act₁ (contract c u) v :=
  act₂_injectVec_left ..

theorem act₃_contract (c : C3) (u v w : Jets ℝ) :
    act₃ c u v w = act₂ (contract c u) v w :=
  act₃_injectVec_left ..

variable (K) in
theorem injectVec_act₁ (c : C1) (u : Jets ℝ) :
    injectVec K (act₁ c u) = act₁ c (injectVec K u) := by
  rw [act₁_real, act₁, contract_injectVec]
  exact contract_map _ _ _ (map_add _) (map_smul _)

variable (K) in
theorem injectVec_act₂ (c : C2) (u v : Jets ℝ) :
    injectVec K (act₂ c u v) = act₂ c (injectVec K u) (injectVec K v) := by
  rw [act₂_contract, act₂_injectVec_left, injectVec_act₁]

variable (K) in
theorem injectVec_act₃ (c : C3) (u v w : Jets ℝ) :
    injectVec K (act₃ c u v w) = act₃ c (injectVec K u) (injectVec K v) (injectVec K w) := by
  rw [act₃_contract, act₃_injectVec_left, injectVec_act₂]

theorem star_act₁ (c : C1) (u : Jets K) :
    star (act₁ c u) = act₁ c (star u) := by
  simp only [act₁_eq_sum, star_sum, star_smul, star_injectVec, Pi.star_apply]

theorem star_act₂ (c : C2) (u v : Jets K) :
    star (act₂ c u v) = act₂ c (star u) (star v) := by
  simp only [act₂, contract_eq_sum, star_sum, star_smul, star_act₁, Pi.star_apply]

theorem star_act₃ (c : C3) (u v w : Jets K) :
    star (act₃ c u v w) = act₃ c (star u) (star v) (star w) := by
  simp only [act₃, contract_eq_sum, star_sum, star_smul, star_act₂, Pi.star_apply]

/-! ## Symmetry -/

@[expose] def Symmetric₂ (c : C2) : Prop := ∀ i j, c i j = c j i

structure Symmetric₃ (c : C3) : Prop where
  left (i j : JetIx) : c i j = c j i
  right (i : JetIx) : Symmetric₂ (c i)

theorem Symmetric₂.act {c : C2} (h : Symmetric₂ c) (u v : Jets K) :
    act₂ c u v = act₂ c v u := by
  rw [act₂_eq_sum, act₂_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [h i j, smul_comm]

theorem Symmetric₃.act_left {c : C3} (h : Symmetric₃ c) (u v w : Jets K) :
    act₃ c u v w = act₃ c v u w := by
  simp only [act₃, act₂, contract_eq_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [h.left i j, smul_comm]

theorem Symmetric₃.act_right {c : C3} (h : Symmetric₃ c) (u v w : Jets K) :
    act₃ c u v w = act₃ c u w v := by
  simp only [act₃, contract_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h.right i).act]

/-! ## Order weighting -/

@[expose] section

def Graded₂ (c : C2) : Prop :=
  ∀ i j : JetIx, 2 < i.1.order + j.1.order → c i j = 0

def Graded₃ (c : C3) : Prop :=
  ∀ i j k : JetIx, 2 < i.1.order + j.1.order + k.1.order → c i j k = 0

def Homogeneous₂ (c : C2) : Prop :=
  ∀ i j : JetIx, i.1.order + j.1.order ≠ 2 → c i j = 0

def Homogeneous₃ (c : C3) : Prop :=
  ∀ i j k : JetIx, i.1.order + j.1.order + k.1.order ≠ 2 → c i j k = 0

def weight₁ (r : ℝ) (c : C1) : C1 :=
  fun i => r ^ (2 - i.1.order) • c i

def weight₂ (r : ℝ) (c : C2) : C2 :=
  fun i j => r ^ (2 - (i.1.order + j.1.order)) • c i j

def weight₃ (r : ℝ) (c : C3) : C3 :=
  fun i j k => r ^ (2 - (i.1.order + j.1.order + k.1.order)) • c i j k

end

theorem Graded₂.homogeneous {c : C2} (h : Graded₂ c) : Homogeneous₂ (weight₂ 0 c) := by
  intro i j hne
  rcases hne.lt_or_gt with hij | hij
  · rw [weight₂, zero_pow (Nat.sub_pos_of_lt hij).ne', zero_smul]
  · rw [weight₂, h _ _ hij, smul_zero]

theorem Graded₃.homogeneous {c : C3} (h : Graded₃ c) : Homogeneous₃ (weight₃ 0 c) := by
  intro i j k hne
  rcases hne.lt_or_gt with hij | hij
  · rw [weight₃, zero_pow (Nat.sub_pos_of_lt hij).ne', zero_smul]
  · rw [weight₃, h _ _ _ hij, smul_zero]

section

variable [CommSemiring S] [Algebra S K]

private theorem merge (r : S) (a b : ℕ) (u : K) (v : Ten K) :
    (r ^ a • u) • r ^ b • v = r ^ (a + b) • u • v := by
  rw [smul_assoc, smul_comm u, ← mul_smul, ← pow_add]

theorem Homogeneous₂.act_scale {c : C2} (h : Homogeneous₂ c)
    (r : S) (u v : Jets K) :
    act₂ c (u.scale r) (v.scale r) = r ^ 2 • act₂ c u v := by
  simp only [act₂_eq_sum, Jets.scale, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : i.1.order + j.1.order = 2
  · rw [smul_assoc _ (v j), merge, he]
  · rw [h i j he, map_zero]
    simp only [smul_zero]

theorem Homogeneous₃.act_scale {c : C3} (h : Homogeneous₃ c)
    (r : S) (u v w : Jets K) :
    act₃ c (u.scale r) (v.scale r) (w.scale r) = r ^ 2 • act₃ c u v w := by
  simp only [act₃_eq_sum, Jets.scale, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  by_cases he : i.1.order + j.1.order + k.1.order = 2
  · rw [smul_assoc _ (w k), merge, merge, ← add_assoc, he]
  · rw [h i j k he, map_zero]
    simp only [smul_zero]

end

theorem act₁_weight (r : ℝ) (c : C1) (u : Jets K) :
    act₁ (weight₁ r c) (u.scale r) = r ^ 2 • act₁ c u := by
  simp only [act₁_eq_sum, weight₁, map_smul, Jets.scale, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [merge, Nat.add_sub_of_le i.1.order_le]

theorem Graded₂.act_weight {c : C2} (h : Graded₂ c)
    (r : ℝ) (u v : Jets K) :
    act₂ (weight₂ r c) (u.scale r) (v.scale r) = r ^ 2 • act₂ c u v := by
  simp only [act₂_eq_sum, weight₂, map_smul, Jets.scale, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_or_ge 2 (i.1.order + j.1.order) with he | he
  · simp only [h i j he, map_zero, smul_zero]
  · rw [merge, merge, ← add_assoc, Nat.add_sub_of_le he]

theorem Graded₃.act_weight {c : C3} (h : Graded₃ c)
    (r : ℝ) (u v w : Jets K) :
    act₃ (weight₃ r c) (u.scale r) (v.scale r) (w.scale r) = r ^ 2 • act₃ c u v w := by
  simp only [act₃_eq_sum, weight₃, map_smul, Jets.scale, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rcases lt_or_ge 2 (i.1.order + j.1.order + k.1.order) with he | he
  · simp only [h i j k he, map_zero, smul_zero]
  · rw [merge, merge, merge, ← add_assoc, ← add_assoc, Nat.add_sub_of_le he]

/-! ## An order-two row in matrix form -/

open Matrix

/-- One block of the row. -/
@[expose] def C1.slot (c : C1) (d : DiffSlot) : Mat 10 10 :=
  of fun i j => c (d, j) i

@[expose] def C1.build (f : DiffSlot → Mat 10 10) : C1 :=
  fun u i => f u.1 i u.2

theorem C1.slot_build (f : DiffSlot → Mat 10 10) : (C1.build f).slot = f := rfl

theorem C1.slot_weight (r : ℝ) (c : C1) (d : DiffSlot) :
    (weight₁ r c).slot d = r ^ (2 - d.order) • c.slot d := rfl

theorem act₁_slots (c : C1) (u : Jets K) :
    act₁ c u = ∑ d, (c.slot d).map RCLike.ofReal *ᵥ u.part d := by
  rw [act₁_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  funext i
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm (u (d, j)) _

theorem act₁_slots_real (c : C1) (u : Jets ℝ) :
    act₁ c u = ∑ d, c.slot d *ᵥ u.part d :=
  act₁_slots c u

/-! ## Smoothness -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section

variable {x : X} {n : ℕ∞ω}

theorem contDiffAt_contract [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace K E]
    [IsScalarTower ℝ K E]
    {c : X → JetIx → E} {u : X → Jets K}
    (hc : ContDiffAt ℝ n c x) (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y => contract (c y) (u y)) x := by
  simp only [contract_eq_sum]
  exact ContDiffAt.sum fun i _ =>
    (contDiffAt_pi.mp hu i).smul (contDiffAt_pi.mp hc i)

variable {u v w : X → Jets K}

theorem contDiffAt_act₁ {c : X → C1}
    (hc : ContDiffAt ℝ n c x) (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y => act₁ (c y) (u y)) x := by
  unfold act₁
  refine contDiffAt_contract (contDiffAt_pi.mpr fun i => ?_) hu
  exact (injectVec K).toContinuousLinearMap.contDiff.comp_contDiffAt x (contDiffAt_pi.mp hc i)

theorem contDiffAt_act₂ {c : X → C2}
    (hc : ContDiffAt ℝ n c x) (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y => act₂ (c y) (u y) (v y)) x := by
  unfold act₂
  exact contDiffAt_contract (contDiffAt_pi.mpr fun i =>
    contDiffAt_act₁ (contDiffAt_pi.mp hc i) hv) hu

theorem contDiffAt_act₃ {c : X → C3}
    (hc : ContDiffAt ℝ n c x) (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x)
    (hw : ContDiffAt ℝ n w x) :
    ContDiffAt ℝ n (fun y => act₃ (c y) (u y) (v y) (w y)) x := by
  unfold act₃
  exact contDiffAt_contract (contDiffAt_pi.mpr fun i =>
    contDiffAt_act₂ (contDiffAt_pi.mp hc i) hv hw) hu

variable {r : X → ℝ}

theorem contDiffAt_weight₁ {c : X → C1}
    (hr : ContDiffAt ℝ n r x) (hc : ContDiffAt ℝ n c x) :
    ContDiffAt ℝ n (fun y => weight₁ (r y) (c y)) x := by
  unfold weight₁
  exact contDiffAt_pi.mpr fun i => (hr.pow _).smul (contDiffAt_pi.mp hc i)

theorem contDiffAt_weight₂ {c : X → C2}
    (hr : ContDiffAt ℝ n r x) (hc : ContDiffAt ℝ n c x) :
    ContDiffAt ℝ n (fun y => weight₂ (r y) (c y)) x := by
  unfold weight₂
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (hr.pow _).smul (contDiffAt_pi.mp (contDiffAt_pi.mp hc i) j)

theorem contDiffAt_weight₃ {c : X → C3}
    (hr : ContDiffAt ℝ n r x) (hc : ContDiffAt ℝ n c x) :
    ContDiffAt ℝ n (fun y => weight₃ (r y) (c y)) x := by
  unfold weight₃
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun k =>
    (hr.pow _).smul (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hc i) j) k)

end

variable {b : Budget} {A B D M : Hy ℝ} {x : Hy X} {u v w : Hy (X → Jets K)}

theorem allJetAt_contract [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace K E]
    [IsScalarTower ℝ K E] {c : Hy (X → JetIx → E)}
    (hc : AllJetAt b M c x) (hu : AllJetAt b A u x) :
    AllJetAt b (A * M) (fun y => contract (c y) (u y)) x := by
  simp only [contract_eq_sum]
  exact AllJetAt.sum (f := fun i y => u y i • c y i) fun i _ =>
    (hu.apply i).bilinear (ContinuousLinearMap.lsmul ℝ K) (hc.apply i)

theorem allJetAt_act₁ {c : Hy (X → C1)}
    (hc : AllJetAt b M c x) (hu : AllJetAt b A u x) :
    AllJetAt b (A * M) (fun y => act₁ (c y) (u y)) x := by
  unfold act₁
  exact allJetAt_contract (AllJetAt.pi fun i =>
    (hc.apply i).map (injectVec K).toContinuousLinearMap) hu

theorem allJetAt_act₂ {c : Hy (X → C2)}
    (hc : AllJetAt b M c x) (hu : AllJetAt b A u x) (hv : AllJetAt b B v x) :
    AllJetAt b (A * (B * M)) (fun y => act₂ (c y) (u y) (v y)) x := by
  unfold act₂
  exact allJetAt_contract (AllJetAt.pi fun i => allJetAt_act₁ (hc.apply i) hv) hu

theorem allJetAt_act₃ {c : Hy (X → C3)}
    (hc : AllJetAt b M c x) (hu : AllJetAt b A u x) (hv : AllJetAt b B v x)
    (hw : AllJetAt b D w x) :
    AllJetAt b (A * (B * (D * M))) (fun y => act₃ (c y) (u y) (v y) (w y)) x := by
  unfold act₃
  exact allJetAt_contract (AllJetAt.pi fun i => allJetAt_act₂ (hc.apply i) hv hw) hu

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
