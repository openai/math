module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Rows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Halo

/-!
# Localized equation in torus coordinates (V.D)

For angular division and local estimates, write the linearized
equation and quadratic vertex in torus coordinates. The dilation
normalization stays as it is (no extra scaling of the output,
nor of the component fields). Only jets change. In particular
the covector matrix `W` sends a torus covector to a physical
covector times the physical radius.

There may be a constant rate `ν` compressing time. Then `W`
is defined using *natural*, not compressed, coordinates, and
the actual matrix is `W` composed with the rate on the first coordinate.

`Setting` is the parameter space for the frozen coefficients.
`Form` is the position-dependent version, with a cutoff and
localized admissibility. `Film.form` is the main example.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
namespace D

open Matrix EAlg
open Ultra Micro Render
open Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Physical row and derivative conversion parameters. -/
abbrev Setting := RowArg × Mat 4 4 × (Ix → Ix → V 4)

variable {K : Type} [RCLike K]

namespace Setting

variable (s : Setting)

@[expose] section

abbrev arg := s.1
abbrev W := s.2.1
abbrev H := s.2.2

/-- Parameter admissibility at natural scale. -/
structure Valid : Prop where
  adm : s.arg.Admissible
  det : s.W.det ≠ 0
  temporal : (Cone.ofSlice (mat s.arg.g0)).temporal (s.W *ᵥ Pi.single 0 1)

/-- Full matrix including rate. -/
def matrix (ν : ℝ) : Mat 4 4 :=
  s.W * diagonal (stretchCoeff ν)

theorem matrix_apply (ν : ℝ) (i j : Ix) :
    s.matrix ν i j = s.W i j * stretchCoeff ν j := by
  rw [matrix, mul_diagonal]

theorem matrix_mulVec (ν : ℝ) (ξ : V 4) :
    s.matrix ν *ᵥ ξ = s.W *ᵥ stretch ν ξ := by
  rw [matrix, ← mulVec_mulVec]
  congr 1
  funext i
  rw [mulVec_diagonal, stretch_apply]

theorem matrix_normal (ν : ℝ) :
    s.matrix ν *ᵥ Pi.single 0 1 = ν • (s.W *ᵥ Pi.single 0 1) := by
  rw [matrix_mulVec, ← mulVec_smul]
  congr 1
  funext i
  simp [stretch_apply, stretchCoeff, Pi.single_apply]
  split <;> simp

theorem matrix_one : s.matrix 1 = s.W := by
  ext
  simp [matrix_apply, stretchCoeff]

theorem det_matrix (ν : ℝ) :
    (s.matrix ν).det = s.W.det * ν := by
  simp [matrix, det_mul, stretchCoeff]

/-- Conversion matrix on differential slots. -/
def chain (ν : ℝ) : DiffSlot → DiffSlot → ℝ
  | .val, .val => 1
  | .grad i, .grad a => s.matrix ν i a
  | .hess i j, .grad a => s.H i j a * stretchCoeff ν a
  | .hess i j, .hess a b => s.matrix ν i a * s.matrix ν j b
  | _, _ => 0

/-- Conversion matrix on all jet indices, at rescaling `ε`.
At zero rescaling this keeps just the top part. -/
def entry (ν ε : ℝ) (i j : JetIx) : ℝ :=
  ε ^ (i.1.order - j.1.order) * if i.2 = j.2 then s.chain ν i.1 j.1 else 0

/-- Send a jet to physical coordinates. -/
def convert (ν ε : ℝ) (u : Jets K) : Jets K :=
  fun i => ∑ j, s.entry ν ε i j • u j

/-- Linear vertex in torus coordinates. -/
def lin (ν : ℝ) : C1 :=
  fun j => ∑ i, s.entry ν 1 i j • D.lin s.arg i

/-- Quadratic vertex in torus coordinates. -/
def quad (ν : ℝ) : C2 :=
  fun j j' => ∑ i, ∑ i', s.entry ν 1 i j • s.entry ν 1 i' j' • D.quad s.arg.g i i'

end

variable (ν ε : ℝ) (u v : Jets K)

theorem convert_apply (i : JetIx) :
    s.convert ν ε u i = ∑ j, s.entry ν ε i j • u j := rfl

attribute [irreducible] convert

theorem chain_zero (i j : DiffSlot) (h : i.order < j.order) : s.chain ν i j = 0 := by
  cases i <;> cases j <;> first | rfl | simp [DiffSlot.order, DiffSlot.list] at h

theorem entry_zero (i j : JetIx) (h : i.1.order < j.1.order) :
    s.entry ν ε i j = 0 := by
  simp [entry, chain_zero _ _ _ _ h]

theorem entry_eq (i j : JetIx) :
    s.entry ν ε i j = ε ^ (i.1.order - j.1.order) * s.entry ν 1 i j := by
  simp [entry]

theorem part_convert (i : DiffSlot) :
    (s.convert ν ε u).part i =
    ∑ j, (ε ^ (i.order - j.order) * s.chain ν i j) • u.part j := by
  funext a
  rw [Finset.sum_apply, Jets.part, convert_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single a]
  · simp only [entry, ↓reduceIte, Jets.part, Pi.smul_apply]
  · intro _ _ h
    rw [entry, ite_eq_right h.symm, mul_zero, zero_smul]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem val_convert :
    (s.convert ν ε u).part .val = u.part .val := by
  simp [part_convert, DiffSlot.sum_split, chain]

theorem grad_convert (i : Ix) :
    (s.convert ν ε u).part (.grad i) = ∑ a, s.matrix ν i a • u.part (.grad a) := by
  simp [part_convert, DiffSlot.sum_split, chain, DiffSlot.order, DiffSlot.list]

theorem hess_convert (i j : Ix) :
    (s.convert ν ε u).part (.hess i j) =
    (∑ a, (ε * (s.H i j a * stretchCoeff ν a)) • u.part (.grad a)) +
    ∑ a, ∑ b, (s.matrix ν i a * s.matrix ν j b) • u.part (.hess a b) := by
  simp [part_convert, DiffSlot.sum_split, chain, DiffSlot.order, DiffSlot.list]

theorem convert_add :
    s.convert ν ε (u + v) = s.convert ν ε u + s.convert ν ε v := by
  funext i
  simp only [convert_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem convert_smul {S : Type*} [CommSemiring S] [Algebra S K] (a : S) :
    s.convert ν ε (a • u) = a • s.convert ν ε u := by
  funext i
  simp only [convert_apply, Pi.smul_apply, Finset.smul_sum, smul_comm _ a]

theorem convert_scale :
    s.convert ν ε (u.scale ε) = (s.convert ν 1 u).scale ε := by
  funext i
  simp only [convert_apply, Jets.scale, Finset.smul_sum, ← mul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [entry_eq _ _ ε, mul_right_comm, ← pow_add]
  rcases lt_or_ge i.1.order j.1.order with h|h
  · rw [entry_zero _ _ _ _ _ h, mul_zero, mul_zero]
  · rw [Nat.sub_add_cancel h]

theorem convert_plane_map (ξ : Vec K) (a : Ten K) :
    s.convert ν 0 (Jets.plane ξ a) =
      Jets.plane ((s.matrix ν).map RCLike.ofReal *ᵥ ξ) a := by
  apply Jets.ext
  rintro (_|i|⟨i,j⟩)
  · rw [val_convert, Jets.part_plane, Jets.part_plane]; rfl
  · simp only [grad_convert, Jets.part_plane, DiffSlot.monom,
      mulVec, dotProduct, map_apply, Finset.sum_smul, ← smul_assoc,
      RCLike.real_smul_eq_coe_mul]
  · simp only [hess_convert, zero_mul, zero_smul, Finset.sum_const_zero,
      zero_add, Jets.part_plane, DiffSlot.monom]
    simp only [mulVec, dotProduct, map_apply, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_smul, ← smul_assoc, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg (· • a) (mul_mul_mul_comm _ _ _ _)

theorem convert_plane (ξ : V 4) (a : Ten ℝ) :
    s.convert ν 0 (Jets.plane ξ a) = Jets.plane (s.matrix ν *ᵥ ξ) a :=
  s.convert_plane_map ν ξ a

theorem lin_apply (j : JetIx) :
    s.lin ν j = ∑ i, s.entry ν 1 i j • D.lin s.arg i := rfl

theorem quad_apply (j j' : JetIx) :
    s.quad ν j j' =
    ∑ i, ∑ i', s.entry ν 1 i j • s.entry ν 1 i' j' • D.quad s.arg.g i i' := rfl

attribute [irreducible] lin quad

theorem quad_graded : Graded₂ (s.quad ν) := by
  intro j j' h
  rw [quad_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun i' _ => ?_
  rcases lt_or_ge i.1.order j.1.order with h₁|h₁
  · rw [entry_zero _ _ _ _ _ h₁, zero_smul]
  rcases lt_or_ge i'.1.order j'.1.order with h₂|h₂
  · rw [entry_zero _ _ _ _ _ h₂, zero_smul, smul_zero]
  rw [D.quad_graded _ i i' (by omega), smul_zero, smul_zero]

theorem quad_symmetric : Symmetric₂ (s.quad ν) := by
  intro j j'
  rw [quad_apply, quad_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => ?_
  rw [D.quad_symmetric _ i i', smul_comm]

theorem weight_lin (j : JetIx) :
    weight₁ ε (s.lin ν) j =
    ∑ i, s.entry ν ε i j • weight₁ ε (D.lin s.arg) i := by
  simp only [weight₁, lin_apply, Finset.smul_sum, ← mul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry_eq _ _ ε, mul_right_comm _ (s.entry ν 1 i j) _, ← pow_add]
  rcases lt_or_ge i.1.order j.1.order with h|h
  · rw [entry_zero _ _ _ _ _ h, mul_zero, mul_zero]
  rw [show _ + (2 - i.1.order) = 2 - j.1.order by have := i.1.order_le; omega]

theorem weight_quad (j j' : JetIx) :
    weight₂ ε (s.quad ν) j j' =
    ∑ i, ∑ i', s.entry ν ε i j • s.entry ν ε i' j' • weight₂ ε (D.quad s.arg.g) i i' := by
  simp only [weight₂, quad_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rcases lt_or_ge i.1.order j.1.order with h₁|h₁
  · simp [entry_zero _ _ _ _ _ h₁]
  rcases lt_or_ge i'.1.order j'.1.order with h₂|h₂
  · simp [entry_zero _ _ _ _ _ h₂]
  rcases lt_or_ge 2 (i.1.order + i'.1.order) with h|h
  · simp [D.quad_graded _ i i' h]
  rw [entry_eq _ _ ε i, entry_eq _ _ ε i']
  rw [show 2 - (j.1.order + j'.1.order) = (i.1.order - j.1.order) +
    (i'.1.order - j'.1.order) + (2 - (i.1.order + i'.1.order)) by omega, pow_add, pow_add]
  simp only [← mul_smul]
  congr 1
  ac_rfl

theorem act_weight_lin :
    act₁ (weight₁ ε (s.lin ν)) u =
    act₁ (weight₁ ε (D.lin s.arg)) (s.convert ν ε u) := by
  simp only [act₁_eq_sum, weight_lin, map_sum, map_smul, convert_apply,
    Finset.smul_sum, Finset.sum_smul, smul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

private theorem swap {E : Type} [AddCommMonoid E]
    (f : JetIx → JetIx → JetIx → JetIx → E) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) =
    ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  have h : (∑ x : JetIx × JetIx, ∑ y : JetIx × JetIx, f x.1 x.2 y.1 y.2) =
      ∑ y : JetIx × JetIx, ∑ x : JetIx × JetIx, f x.1 x.2 y.1 y.2 :=
    Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

theorem act_weight_quad :
    act₂ (weight₂ ε (s.quad ν)) u v =
    act₂ (weight₂ ε (D.quad s.arg.g)) (s.convert ν ε u) (s.convert ν ε v) := by
  simp only [act₂_eq_sum, weight_quad, map_sum, map_smul, convert_apply]
  simp only [Finset.sum_smul]
  simp only [Finset.smul_sum, smul_assoc]
  rw [swap]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [smul_comm (v j') (s.entry _ _ _ _), smul_comm (v j') (s.entry _ _ _ _),
    smul_comm (u j) (s.entry _ _ _ _)]

theorem act_lin :
    act₁ (s.lin ν) u = act₁ (D.lin s.arg) (s.convert ν 1 u) := by
  have h (c : C1) : weight₁ 1 c = c := funext fun _ => by simp [weight₁]
  simpa only [h] using s.act_weight_lin ν 1 u

theorem act_quad :
    act₂ (s.quad ν) u v =
    act₂ (D.quad s.arg.g) (s.convert ν 1 u) (s.convert ν 1 v) := by
  have h (c : C2) : weight₂ 1 c = c := funext fun _ => funext fun _ => by simp [weight₂]
  simpa only [h] using s.act_weight_quad ν 1 u v

theorem sym_plane (ξ : V 4) (a : Ten ℝ) :
    act₁ (weight₁ 0 (s.lin ν)) (Jets.plane ξ a) =
    -(Wave.sym s.arg.g0 s.arg.b0 (s.matrix ν *ᵥ ξ) *ᵥ a) := by
  rw [act_weight_lin, convert_plane, Wave.sym_plane]

end Setting

/-! ### Smoothness of conversion -/

namespace Setting

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {n : ℕ∞ω}
  {s : X → Setting} {ν ε : X → ℝ}

private theorem stretch_cd (i : Ix) (hν : ContDiffAt ℝ n ν x) :
    ContDiffAt ℝ n (fun y => stretchCoeff (ν y) i) x := by
  unfold stretchCoeff
  by_cases hi : i = 0
  · simpa [hi]
  · simp only [hi, ite_false]
    exact contDiffAt_const

theorem matrix_cd (hs : ContDiffAt ℝ n s x) (hν : ContDiffAt ℝ n ν x) :
    ContDiffAt ℝ n (fun y => (s y).matrix (ν y)) x := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  simp only [matrix_apply]
  exact ((contDiffAt_pi.mp (contDiffAt_pi.mp hs.snd.fst i)) j).mul (stretch_cd j hν)

theorem chain_cd (i j : DiffSlot) (hs : ContDiffAt ℝ n s x) (hν : ContDiffAt ℝ n ν x) :
    ContDiffAt ℝ n (fun y => (s y).chain (ν y) i j) x := by
  have h (a b) : ContDiffAt ℝ n (fun y => (s y).matrix (ν y) a b) x :=
    contDiffAt_pi.mp (contDiffAt_pi.mp (matrix_cd hs hν) a) b
  cases i <;> cases j <;> simp only [chain]
  all_goals try exact contDiffAt_const
  · exact h _ _
  · exact (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hs.snd.snd _) _) _).mul
      (stretch_cd _ hν)
  · exact (h ..).mul (h ..)

theorem entry_cd (i j : JetIx) (hs : ContDiffAt ℝ n s x) (hν : ContDiffAt ℝ n ν x)
    (hε : ContDiffAt ℝ n ε x) :
    ContDiffAt ℝ n (fun y => (s y).entry (ν y) (ε y) i j) x := by
  by_cases h : i.2 = j.2
  · simp only [entry, h, ite_true]
    exact (hε.pow _).mul (chain_cd _ _ hs hν)
  simp only [entry, ite_eq_right h, mul_zero]
  exact contDiffAt_const

theorem lin_cd_of (hs : ContDiffAt ℝ n s x) (hν : ContDiffAt ℝ n ν x)
    (hl : ContDiffAt ℝ n (fun y => D.lin (s y).arg) x) :
    ContDiffAt ℝ n (fun y => (s y).lin (ν y)) x := by
  refine contDiffAt_pi.mpr fun j => ?_
  simp only [lin_apply]
  exact ContDiffAt.sum fun i _ =>
    (entry_cd i j hs hν contDiffAt_const).smul (contDiffAt_pi.mp hl i)

theorem quad_cd_of (hs : ContDiffAt ℝ n s x) (hν : ContDiffAt ℝ n ν x)
    (hq : ContDiffAt ℝ n (fun y => D.quad (s y).arg.g) x) :
    ContDiffAt ℝ n (fun y => (s y).quad (ν y)) x := by
  refine contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun j' => ?_
  simp only [quad_apply]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun i' _ =>
    (entry_cd i j hs hν contDiffAt_const).smul ((entry_cd i' j' hs hν contDiffAt_const).smul
      (contDiffAt_pi.mp (contDiffAt_pi.mp hq i) i'))

end Setting

/-! ### Form: equations in torus coordinates -/

@[expose] section

structure Form where
  val : V 4 → Setting
  cut : V 4 → ℝ
  rate : ℝ

namespace Form

variable (F : Form)

/-- Replace the cutoff. -/
def withCut (η : V 4 → ℝ) : Form :=
  { F with cut := η }

/-- Make a torus coefficient field from a pointwise function of
the setting. -/
def wrap {E : Type*} [SMul ℝ E] (p : Setting → E) : V 4 → E :=
  Cyl.wrapFun (fun y => F.cut y • p (F.val y))

def coeffL : V 4 → C1 := F.wrap fun s => s.lin F.rate
def coeffQ : V 4 → C2 := F.wrap fun s => s.quad F.rate

/-- Localized linear operator. -/
def lhs (u : V 4 → Ten K) (y : V 4) : Ten K :=
  act₁ (F.coeffL y) (jham 1 u y)

/-- Localized quadratic vertex. -/
def quadOp (u v : V 4 → Ten K) (y : V 4) : Ten K :=
  act₂ (F.coeffQ y) (jham 1 u y) (jham 1 v y)

variable [Freq]

/-- Admissible configuration. Parameter estimates are sharp in
natural coordinates, and in particular subpower in torus coordinates.
All the conditions on the setting are localized on the support
of the cutoff. -/
structure Good (F : Hy Form) : Prop where
  screen : Screen F.rate F.cut
  halo {y : Hy (V 4)} (hy : Ev (y ∈ tsupport F.cut)) :
    Halo 2 {s : Setting | s.Valid} (F.val y)
  jet {z : Hy (V 4)} (hz : Ev (stretch F.rate z ∈ tsupport F.cut)) :
    AllJetAt sharp 1 (F.val ∘ stretch F.rate) z
  valid : Ev (∀ y ∈ tsupport F.cut, (F.val y).Valid)

/-- Negligible change (cutoff and rate unchanged). -/
structure Near (F G : Hy Form) : Prop where
  rate : Ev (F.rate = G.rate)
  cut : Ev (F.cut = G.cut)
  tiny {y : Hy (V 4)} (hy : Ev (y ∈ tsupport F.cut)) :
    Tiny (dist (F.val y) (G.val y))

end Form

end

namespace Form

variable (F : Form) {E : Type*}

theorem wrap_apply [SMul ℝ E] (p : Setting → E) (y : V 4) :
    F.wrap p y = F.cut (Cyl.wrap y) • p (F.val (Cyl.wrap y)) := rfl

theorem coeffL_eq : F.coeffL = F.wrap fun s => s.lin F.rate := rfl
theorem coeffQ_eq : F.coeffQ = F.wrap fun s => s.quad F.rate := rfl

theorem lhs_apply (u : V 4 → Ten K) (y : V 4) :
    F.lhs u y = act₁ (F.coeffL y) (jham 1 u y) := rfl

theorem quadOp_apply (u v : V 4 → Ten K) (y : V 4) :
    F.quadOp u v y = act₂ (F.coeffQ y) (jham 1 u y) (jham 1 v y) := rfl

attribute [irreducible] coeffL coeffQ lhs quadOp

theorem per_wrap [SMul ℝ E] (p : Setting → E) : TPer (F.wrap p) := by
  intro x k
  rw [wrap_apply, wrap_apply, Cyl.wrap_grid]

theorem per_coeffL : TPer F.coeffL := by rw [coeffL_eq]; exact F.per_wrap _
theorem per_coeffQ : TPer F.coeffQ := by rw [coeffQ_eq]; exact F.per_wrap _

section
variable [Zero E] [SMulWithZero ℝ E] {F} {y : V 4}

theorem short_wrap_input (h : Cyl.Short F.cut) (p : Setting → E) :
    Cyl.Short (fun y => F.cut y • p (F.val y)) :=
  h.of_vanish (fun _ e => by rw [e, zero_smul])

theorem wrap_eq (h : Cyl.Short F.cut) (p : Setting → E) (hy : ‖y‖ < 3 / 4) :
    F.wrap p y = F.cut y • p (F.val y) :=
  (short_wrap_input h p).wrap_eq hy

theorem coeffL_of_short (h : Cyl.Short F.cut) (hy : ‖y‖ < 3 / 4) :
    F.coeffL y = F.cut y • (F.val y).lin F.rate := by
  rw [coeffL_eq, wrap_eq h _ hy]

theorem coeffQ_of_short (h : Cyl.Short F.cut) (hy : ‖y‖ < 3 / 4) :
    F.coeffQ y = F.cut y • (F.val y).quad F.rate := by
  rw [coeffQ_eq, wrap_eq h _ hy]

end

theorem coeffQ_graded (y : V 4) : Graded₂ (F.coeffQ y) := by
  intro i j h
  simp only [coeffQ_eq, wrap_apply, Pi.smul_apply]
  rw [Setting.quad_graded _ _ i j h, smul_zero]

theorem coeffQ_symmetric (y : V 4) : Symmetric₂ (F.coeffQ y) := by
  intro i j
  simp only [coeffQ_eq, wrap_apply, Pi.smul_apply]
  rw [Setting.quad_symmetric _ _ i j]

variable {S : Type*} [CommSemiring S] [Algebra S K]

theorem quadOp_comm (u v : V 4 → Ten K) :
    F.quadOp u v = F.quadOp v u := by
  funext y
  rw [quadOp_apply, quadOp_apply]
  exact (F.coeffQ_symmetric y).act ..

theorem lhs_add (u v : V 4 → Ten K) :
    F.lhs (u + v) = F.lhs u + F.lhs v := by
  funext y
  rw [Pi.add_apply, lhs_apply, lhs_apply, lhs_apply, jham_add, act₁_add]

theorem lhs_smul (a : S) (u : V 4 → Ten K) :
    F.lhs (a • u) = a • F.lhs u := by
  funext y
  rw [Pi.smul_apply, lhs_apply, lhs_apply, jham_smul, act₁_smul]

theorem quadOp_add_left (u u' v : V 4 → Ten K) :
    F.quadOp (u + u') v = F.quadOp u v + F.quadOp u' v := by
  funext y
  rw [Pi.add_apply, quadOp_apply, quadOp_apply, quadOp_apply, jham_add, act₂_add_left]

theorem quadOp_smul_left (a : S) (u v : V 4 → Ten K) :
    F.quadOp (a • u) v = a • F.quadOp u v := by
  funext y
  rw [Pi.smul_apply, quadOp_apply, quadOp_apply, jham_smul, act₂_smul_left]

theorem quadOp_add_right (u v v' : V 4 → Ten K) :
    F.quadOp u (v + v') = F.quadOp u v + F.quadOp u v' := by
  rw [quadOp_comm, quadOp_add_left, quadOp_comm _ u v, quadOp_comm _ u v']

theorem quadOp_smul_right (a : S) (u v : V 4 → Ten K) :
    F.quadOp u (a • v) = a • F.quadOp u v := by
  rw [quadOp_comm, quadOp_smul_left, quadOp_comm _ u v]

theorem star_lhs (u : V 4 → Ten K) : star (F.lhs u) = F.lhs (star u) := by
  funext y
  rw [Pi.star_apply, lhs_apply, lhs_apply, jham_star, star_act₁]

theorem star_quadOp (u v : V 4 → Ten K) :
    star (F.quadOp u v) = F.quadOp (star u) (star v) := by
  funext y
  rw [Pi.star_apply, quadOp_apply, quadOp_apply, jham_star, jham_star, star_act₂]

variable (K) in
theorem injectField_lhs (u : V 4 → Ten ℝ) :
    injectField K (F.lhs u) = F.lhs (injectField K u) := by
  funext y
  change injectVec K (F.lhs u y) = F.lhs (fun y => injectVec K (u y)) y
  rw [lhs_apply, lhs_apply, jham_injectVec, injectVec_act₁]

variable (K) in
theorem injectField_quadOp (u v : V 4 → Ten ℝ) :
    injectField K (F.quadOp u v) = F.quadOp (injectField K u) (injectField K v) := by
  funext y
  change injectVec K (F.quadOp u v y) =
    F.quadOp (fun y => injectVec K (u y)) (fun y => injectVec K (v y)) y
  rw [quadOp_apply, quadOp_apply, jham_injectVec, jham_injectVec, injectVec_act₂]

variable (S)

@[expose] def lhsL : (V 4 → Ten K) →ₗ[S] V 4 → Ten K where
  toFun := F.lhs
  map_add' := F.lhs_add
  map_smul' := F.lhs_smul

@[expose] def quadOpL : (V 4 → Ten K) →ₗ[S] (V 4 → Ten K) →ₗ[S] V 4 → Ten K :=
  LinearMap.mk₂ S F.quadOp F.quadOp_add_left F.quadOp_smul_left
    F.quadOp_add_right F.quadOp_smul_right

/-! ### Nested forms -/

section

variable {F} {η : V 4 → ℝ}

theorem wrap_withCut [AddCommMonoid E] [Module ℝ E]
    (hn : Nest η F.cut) (p : Setting → E) (y : V 4) :
    (F.withCut η).wrap p y = Cyl.wrapFun η y • F.wrap p y := by
  rw [wrap_apply, wrap_apply, ← mul_smul, Cyl.wrapFun, hn.mul]; rfl

theorem coeffL_withCut (hn : Nest η F.cut) (y : V 4) :
    (F.withCut η).coeffL y = Cyl.wrapFun η y • F.coeffL y := by
  rw [coeffL_eq, coeffL_eq]
  exact wrap_withCut hn _ y

theorem coeffQ_withCut (hn : Nest η F.cut) (y : V 4) :
    (F.withCut η).coeffQ y = Cyl.wrapFun η y • F.coeffQ y := by
  rw [coeffQ_eq, coeffQ_eq]
  exact wrap_withCut hn _ y

theorem lhs_withCut (hn : Nest η F.cut) (u : V 4 → Ten K) (y : V 4) :
    (F.withCut η).lhs u y = Cyl.wrapFun η y • F.lhs u y := by
  rw [lhs_apply, lhs_apply, coeffL_withCut hn, smul_act₁]

theorem quadOp_withCut (hn : Nest η F.cut) (u v : V 4 → Ten K) (y : V 4) :
    (F.withCut η).quadOp u v y = Cyl.wrapFun η y • F.quadOp u v y := by
  rw [quadOp_apply, quadOp_apply, coeffQ_withCut hn, smul_act₂]

end

variable [Freq] {F G : Hy Form}

theorem Good.withCut (h : Good F) {η : Hy (V 4 → ℝ)} (hc : Screen F.rate η)
    (hs : Ev (tsupport η ⊆ tsupport F.cut)) : Good (F.withCut η) where
  screen := hc
  halo hy := h.halo ((hs.and hy).mono fun ⟨s, hy⟩ => s hy)
  jet hz := h.jet ((hs.and hz).mono fun ⟨s, hz⟩ => s hz)
  valid := (hs.and h.valid).mono fun ⟨s, t⟩ _ hy => t _ (s hy)

theorem Near.withCut (h : Near F G) {η : Hy (V 4 → ℝ)}
    (hs : Ev (tsupport η ⊆ tsupport F.cut)) :
    Near (F.withCut η) (G.withCut η) where
  rate := h.rate
  cut := .of_forall rfl
  tiny hy := h.tiny ((hs.and hy).mono fun ⟨s, hy⟩ => s hy)

end Form

end D
end

/-! ### Physical charts -/

open EAlg D Matrix Ultra Micro Render
open Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Film

@[expose] section

variable (d : Film)

/-- Natural covector to radius-scaled physical covector. -/
def frame (y : V 4) : Mat 4 4 :=
  of fun i => rad (d.phys y) • pd i d.toNat (d.phys y)

/-- Second derivative correction. -/
def bend (y : V 4) (i j : Ix) : V 4 :=
  (rad (d.phys y)) ^ 2 • pd i (pd j d.toNat) (d.phys y)

/-- Actual form induced by a background on a film. -/
def form (b : Core) : Form where
  val y := (b.row (d.phys y), d.frame y, d.bend y)
  cut := d.cut
  rate := d.rate

theorem form_withCut (b : Core) (η : V 4 → ℝ) :
    (d.withCut η).form b = (d.form b).withCut η := rfl

/-- The natural time normal is robustly temporal for the background metric,
on the closed support of the cutoff. -/
def Temporal (d : Hy Film) (g : Hy Tensor) : Prop :=
  ∀ y : Hy (V 4), Ev (y ∈ tsupport d.cut) →
    Halo 2 {q : Ten ℝ × V 4 | Sliced (mat q.1) ∧ (Cone.ofSlice (mat q.1)).temporal q.2}
      (g (d.phys y), d.frame y *ᵥ Pi.single 0 1)

end

variable {d e : Film}

private theorem pd_scale (a : ℝ) (f : V 4 → V 4) (i : Ix) :
    pd i (fun x => f (a • x)) = a • (fun x => pd i f (a • x)) := by
  funext x
  rw [pd, fderiv_comp_smul]; rfl

theorem form_dilate (b : Core) {a : ℝ} (ha : 0 < a)
    (hp : ∀ y, a • d.phys y = e.phys y)
    (hc : ∀ x, d.coords x = e.coords (a • x))
    (he : d.cut = e.cut) (hr : d.rate = e.rate) :
    d.form (dilate a b) = e.form b := by
  have ht : d.toNat = (fun x => e.toNat (a • x)) := by
    funext x
    simp only [toNat, Function.comp_apply, hc, hr]
  have hrad (y : V 4) : rad (e.phys y) = rad (d.phys y) * a := by
    rw [← hp, rad_smul, abs_of_pos ha, mul_comm]
  unfold form
  rw [he, hr]
  congr 1
  funext y
  rw [Core.row_dilate _ ha, dilate_apply, hp]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change d.frame y = e.frame y
    apply Matrix.ext
    intro i j
    rw [frame, frame, of_apply, of_apply, ht, pd_scale,
      show ((a • (fun x => pd i e.toNat (a • x))) (d.phys y)) =
        a • pd i e.toNat (a • d.phys y) from rfl, hp,
      hrad, mul_smul]
  · change d.bend y = e.bend y
    funext i j
    rw [bend, bend, ht, pd_scale, pd_const_smul, pd_scale, Pi.smul_apply, hp,
      hrad, mul_pow, mul_smul, sq a, mul_smul]

theorem shell_form_scroll (j : ℤ) (η : V 4 → ℝ) (b : Core) (k : ℤ) :
    (shell j η).form (scroll k b) = (shell (j + k) η).form b := by
  refine form_dilate b (a := 2 ^ k) (zpow_pos (by norm_num) k) ?_ ?_ rfl rfl
  · intro y
    change (2 : ℝ)^k • (2 : ℝ)^j • y = (2 : ℝ)^(j+k) • y
    rw [add_comm, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_smul]
  · intro x
    change (2 : ℝ)^(-j) • x = (2 : ℝ)^(-(j+k)) • (2 : ℝ)^k • x
    rw [← mul_smul, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      show -(j+k)+k=-j by omega]

private theorem pd_shell (j : ℤ) (η : V 4 → ℝ) (i : Ix) :
    pd i (shell j η).toNat = fun _ => (2 : ℝ)^(-j) • Pi.single i 1 := by
  have h : (shell j η).toNat = (2 : ℝ)^(-j) • (id : V 4 → V 4) := by
    funext x
    change stretch (1:ℝ)⁻¹ _ = _
    rw [inv_one, stretch_one]
    rfl
  funext x
  rw [h, pd_const_smul, pd_id]

theorem shell_frame (j : ℤ) (η : V 4 → ℝ) (y : V 4) :
    (shell j η).frame y = rad y • (1 : Mat 4 4) := by
  have h : (shell j η).phys y = (2:ℝ)^j • y := rfl
  have ha : 0 < (2:ℝ)^j := by positivity
  ext i k
  rw [frame, of_apply, h, pd_shell, rad_smul, abs_of_pos ha, ← mul_smul, mul_right_comm,
    _root_.zpow_neg, mul_inv_cancel₀ ha.ne', one_mul]
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]

theorem shell_bend (j : ℤ) (η : V 4 → ℝ) (y : V 4) :
    (shell j η).bend y = 0 := by
  funext i k
  rw [bend, pd_shell, pd_const, smul_zero]
  rfl

end Film

namespace Chart.Works

variable {c : Chart} (h : c.Works)
include h

theorem form_scroll (j : ℤ) (a b : ℝ) (d : Core) (k : ℤ) :
    (c.film j a b).form (scroll k d) = (c.film (j + k) a b).form d := by
  rw [add_comm]
  refine Film.form_dilate d (a := 2 ^ k) (zpow_pos (by norm_num) k) ?_ ?_ rfl rfl
  · exact fun y => (c.phys_add k j y).symm
  · exact fun x => (h.coords_add k j x).symm

theorem frame (j : ℤ) (a b : ℝ) (y : V 4) :
    (c.film j a b).frame y = c.rho y • c.J y := by
  ext i k
  rw [Film.frame, of_apply]
  change (rad (c.phys j y) • pd i (stretch c.D⁻¹⁻¹ ∘ c.coords j) (c.phys j y)) k = _
  rw [inv_inv, pd_comp (ContinuousLinearMap.differentiableAt _)
      ((h.contDiff_coords (n := 1) j).differentiable one_ne_zero _),
    ContinuousLinearMap.fderiv, rad_phys, mul_comm, mul_smul, ← map_smul,
    h.pd_coords, ← stretch_eq, stretch_stretch, mul_inv_cancel₀ h.dPos.ne', stretch_one]
  rfl

theorem form_W (j : ℤ) (a b : ℝ) (d : Core) (y : V 4) :
    (((c.film j a b).form d).val y).W = c.rho y • c.J y :=
  h.frame j a b y

end Chart.Works

namespace Film

variable {d : Film} (b : Core) {K : Type} [RCLike K]

section
open SmoothBranching.Extensions
variable {x : V 4} {g : V 4 → V 4} {f : V 4 → Ten K}

private theorem pd2_comp (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x)
    (i j : Ix) :
    pd i (pd j (f ∘ g)) x =
      (∑ k, pd i (pd j g) x k • pd k f (g x)) +
      ∑ l, ∑ k, (pd i g x l * pd j g x k) • pd l (pd k f) (g x) := by
  have hn : (2 : ℕ∞ω) ≠ 0 := by decide
  have hd := hg.differentiableAt hn
  have he : pd j (f ∘ g) =ᶠ[𝓝 x] fun y => ∑ k, pd j g y k • pd k f (g y) := by
    filter_upwards [hg.eventually (by decide), hd.continuousAt.eventually
      (hf.eventually (by decide))] with y h₁ h₂
    rw [pd_comp (h₂.differentiableAt hn) (h₁.differentiableAt hn), fderiv_apply_eq_sum_pd]
  have h₁ := (hg.pd j le_rfl).differentiableAt (show (1 : ℕ∞ω) ≠ 0 from one_ne_zero)
  have h₂ (k) : DifferentiableAt ℝ (fun y => pd j g y k) x := differentiableAt_pi.mp h₁ k
  have h₃ (k) := (hf.pd k le_rfl).differentiableAt (show (1 : ℕ∞ω) ≠ 0 from one_ne_zero)
  rw [he.pd_eq, pd_fun_sum, Finset.sum_comm, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hh : DifferentiableAt ℝ (fun y => pd k f (g y)) x := (h₃ k).comp x hd
    rw [pd_fun_smul (h₂ k) hh, pd_apply h₁, pd_fun_comp (h₃ k) hd,
      fderiv_apply_eq_sum_pd, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul, smul_comm]
  · exact fun k _ => (h₂ k).smul ((h₃ k).comp x hd)

end

theorem matrix_eq_pd (hr : d.rate ≠ 0) {y : V 4}
    (hc : DifferentiableAt ℝ d.coords (d.phys y)) (i k : Ix) :
    ((d.form b).val y).matrix d.rate i k =
    rad (d.phys y) * pd i d.coords (d.phys y) k := by
  rw [Setting.matrix_apply]
  change d.frame y i k * _ = _
  rw [frame, of_apply, toNat, pd_comp (ContinuousLinearMap.differentiableAt _) hc,
    ContinuousLinearMap.fderiv, Pi.smul_apply, smul_eq_mul, stretch_apply]
  unfold stretchCoeff
  split
  · rw [mul_assoc, mul_right_comm _ _ d.rate, inv_mul_cancel₀ hr, one_mul]
  rw [one_mul, mul_one]

theorem bend_eq_pd (hr : d.rate ≠ 0) {y : V 4}
    (hc : ContDiffAt ℝ 2 d.coords (d.phys y)) (i j k : Ix) :
    ((d.form b).val y).H i j k * stretchCoeff d.rate k =
    rad (d.phys y) ^ 2 * pd i (pd j d.coords) (d.phys y) k := by
  have h : pd i (pd j d.toNat) (d.phys y) =
      stretch d.rate⁻¹ (pd i (pd j d.coords) (d.phys y)) :=
    pds_clm_comp (l := [i,j]) _ hc
  change d.bend y i j k * _ = _
  rw [bend, h, Pi.smul_apply, smul_eq_mul, stretch_apply]
  unfold stretchCoeff
  split
  · rw [mul_assoc, mul_right_comm _ _ d.rate, inv_mul_cancel₀ hr, one_mul]
  rw [one_mul, mul_one]

/-- Convert the torus jet into the physical jet, given local
agreement between the fields. -/
theorem convert_jet (hr : d.rate ≠ 0) {y : V 4}
    (hx : d.phys y ≠ 0) (he : d.coords (d.phys y) = y)
    (hc : ContDiffAt ℝ 2 d.coords (d.phys y))
    {f u : V 4 → Ten K} (hu : ContDiffAt ℝ 2 u y)
    (hf : f =ᶠ[𝓝 (d.phys y)] u ∘ d.coords) :
    ((d.form b).val y).convert d.rate 1 (jham 1 u y) =
    jPhys f (d.phys y) := by
  have hu' : ContDiffAt ℝ 2 u (d.coords (d.phys y)) := by rwa [he]
  rw [jham_ofWJ _ hu, Jets.scale_one, jPhys_congr hf, jPhys_pos _ hx,
    jham_ofWJ _ (hu'.comp _ hc)]
  have hd := hc.differentiableAt (by decide)
  apply Jets.ext
  intro slot
  rw [Jets.part_scale]
  cases slot with
  | val =>
    rw [Setting.val_convert]
    change u y = _ ^ (0 : ℕ) • u _
    rw [he, pow_zero, one_smul]
  | grad i =>
    rw [Setting.grad_convert]
    change _ = _ ^ (1 : ℕ) • pd i _ _
    rw [pow_one, pd_comp (hu'.differentiableAt (by decide)) hd,
      fderiv_apply_eq_sum_pd, he, Finset.smul_sum]
    simp only [matrix_eq_pd _ hr hd, mul_smul]
    rfl
  | hess i j =>
    rw [Setting.hess_convert]
    change _ = _ ^ (2 : ℕ) • pd i (pd j _) _
    rw [pd2_comp hu' hc, he, smul_add]
    simp only [one_mul, bend_eq_pd _ hr hc, matrix_eq_pd _ hr hd,
      Finset.smul_sum, ← mul_smul]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_)
    rw [mul_mul_mul_comm, ← sq]; rfl

variable {y : V 4} {f g u v : V 4 → Ten K}

theorem lhs_at (hr : d.rate ≠ 0) (hs : Cyl.Short d.cut) (hy : ‖y‖ < 3/4)
    (hx : d.phys y ≠ 0) (he : d.coords (d.phys y) = y)
    (hc : ContDiffAt ℝ 2 d.coords (d.phys y))
    (hu : ContDiffAt ℝ 2 u y) (hf : f =ᶠ[𝓝 (d.phys y)] u ∘ d.coords) :
    (d.form b).lhs u y = d.cut y • lhs b f (d.phys y) := by
  have hs' : Cyl.Short (d.form b).cut := hs
  rw [Form.lhs_apply, Form.coeffL_of_short hs' hy, smul_act₁, Setting.act_lin,
    lhs_apply]
  rw [show (d.form b).rate = d.rate from rfl, convert_jet b hr hx he hc hu hf]; rfl

theorem quadOp_at (hr : d.rate ≠ 0) (hs : Cyl.Short d.cut) (hy : ‖y‖ < 3/4)
    (hx : d.phys y ≠ 0) (he : d.coords (d.phys y) = y)
    (hc : ContDiffAt ℝ 2 d.coords (d.phys y))
    (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y)
    (hf : f =ᶠ[𝓝 (d.phys y)] u ∘ d.coords)
    (hg : g =ᶠ[𝓝 (d.phys y)] v ∘ d.coords) :
    (d.form b).quadOp u v y = d.cut y • quadOp b f g (d.phys y) := by
  have hs' : Cyl.Short (d.form b).cut := hs
  rw [Form.quadOp_apply, Form.coeffQ_of_short hs' hy, smul_act₂, Setting.act_quad,
    quadOp_apply, show (d.form b).rate = d.rate from rfl,
    convert_jet b hr hx he hc hu hf, convert_jet b hr hx he hc hv hg]; rfl

end Film

namespace D.Form

variable {K : Type} [RCLike K] {u v : V 4 → Ten K}

theorem per_jham (hu : TPer u) (r : ℝ) : TPer (jham r u) := by
  intro y k
  rw [← jham_translate, show (fun y => u (y + grid k)) = u from funext fun _ => hu _ _]

theorem per_lhs (F : Form) (hu : TPer u) : TPer (F.lhs u) := by
  intro y k
  rw [lhs_apply, lhs_apply, per_coeffL F y k, per_jham hu 1 y k]

theorem per_quadOp (F : Form) (hu : TPer u) (hv : TPer v) :
    TPer (F.quadOp u v) := by
  intro y k
  rw [quadOp_apply, quadOp_apply, per_coeffQ F y k, per_jham hu 1 y k,
    per_jham hv 1 y k]

end D.Form

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
