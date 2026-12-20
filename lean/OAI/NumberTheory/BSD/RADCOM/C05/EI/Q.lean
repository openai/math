module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Mat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Energy

section

variable {M N P : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ M] [FiniteDimensional ℝ N]

/-- Make a bilinear map continuous. In particular for constructing Euler forms. -/
def cont₂ (f : M →ₗ[ℝ] N →ₗ[ℝ] P) : M →L[ℝ] N →L[ℝ] P :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp f).toContinuousLinearMap

@[simp] theorem cont₂_apply (f : M →ₗ[ℝ] N →ₗ[ℝ] P) (x : M) (y : N) :
    cont₂ f x y = f x y := rfl

end

variable {B : Blocks} {v : Dims B}

namespace Euler

-- Cache some instance paths to keep synthesis small even with nested maps
-- into Euler space.
abbrev nacg : NormedAddCommGroup (Euler v) := inferInstance
abbrev ns : NormedSpace ℝ (Euler v) := inferInstance
abbrev top : TopologicalSpace (Euler v) := inferInstance
abbrev semi : SeminormedAddCommGroup (Euler v) := inferInstance
abbrev acm : AddCommMonoid (Euler v) := inferInstance
abbrev modl : Module ℝ (Euler v) := inferInstance
instance (priority := 1100) : FiniteDimensional ℝ (Euler v) := inferInstance
attribute [instance 1100] nacg ns top semi acm modl

theorem ext {e f : Euler v} (h : ∀ X Y, e X Y = f X Y) : e = f :=
  ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext (h X)

variable {e f : Euler v}

theorem IsSymm.zero : IsSymm (0 : Euler v) := fun _ _ => rfl
theorem IsSymm.add (he : e.IsSymm) (hf : f.IsSymm) : (e+f).IsSymm :=
  fun X Y => congrArg₂ (· + ·) (he X Y) (hf X Y)

theorem IsSymm.sub (he : e.IsSymm) (hf : f.IsSymm) : (e-f).IsSymm :=
  fun X Y => congrArg₂ (· - ·) (he X Y) (hf X Y)
theorem IsSymm.smul (c : ℝ) (he : e.IsSymm) : (c • e).IsSymm :=
  fun X Y => congrArg (c • ·) (he X Y)
theorem IsSymm.sum {α : Type*} {s : Finset α} {d : α → Euler v}
    (h : ∀ i ∈ s, (d i).IsSymm) : (∑ i ∈ s, d i).IsSymm :=
  Finset.sum_induction _ IsSymm (fun _ _ => IsSymm.add) IsSymm.zero h

end Euler

namespace Form

def bonusAux (g h : Form v) : Euler v :=
  cont₂ (LinearMap.mk₂ ℝ
    (fun X Y => ∑ i, B.κ i *
      ((X i).mat * (g i).mat * (Y i).mat * (h i).mat).trace)
    (by intros; simp [add_mul, mul_add, Finset.sum_add_distrib])
    (by intro c X Y; simp [Finset.mul_sum, mul_left_comm c])
    (by intros; simp [add_mul, mul_add, Finset.sum_add_distrib])
    (by intro c X Y; simp [Finset.mul_sum, mul_left_comm c]))

theorem bonusAux_eq (g h X Y : Form v) :
    bonusAux g h X Y = ∑ i, B.κ i *
      ((X i).mat * (g i).mat * (Y i).mat * (h i).mat).trace := rfl

def bonus : Form v →L[ℝ] Form v →L[ℝ] Euler v :=
  cont₂ (LinearMap.mk₂ ℝ (bonusAux (v := v))
    (fun _ _ _ => Euler.ext fun _ _ => by
      simp [bonusAux_eq, add_mul, mul_add, Finset.sum_add_distrib])
    (fun c _ _ => Euler.ext fun _ _ => by
      simp [bonusAux_eq, Finset.mul_sum, mul_left_comm c])
    (fun _ _ _ => Euler.ext fun _ _ => by simp [bonusAux_eq, mul_add, Finset.sum_add_distrib])
    (fun c _ _ => Euler.ext fun _ _ => by
      simp [bonusAux_eq, Finset.mul_sum, mul_left_comm c]))

theorem bonus_eq (g h X Y : Form v) :
    g.bonus h X Y = ∑ i, B.κ i *
      ((X i).mat * (g i).mat * (Y i).mat * (h i).mat).trace := rfl

def outerAux (g h : Form v) : Euler v :=
  cont₂ (LinearMap.mk₂ ℝ (fun X Y => X.dot g * Y.dot h)
    (by intros; simp [add_mul])
    (by intros; simp [mul_assoc])
    (by intros; simp [mul_add])
    (by intros; simp [mul_left_comm]))

theorem outerAux_eq (g h X Y : Form v) :
    outerAux g h X Y = X.dot g * Y.dot h := rfl

def outer : Form v →L[ℝ] Form v →L[ℝ] Euler v :=
  cont₂ (LinearMap.mk₂ ℝ (outerAux (v := v))
    (fun _ _ _ => Euler.ext fun _ _ => by simp [outerAux_eq, add_mul])
    (fun _ _ _ => Euler.ext fun _ _ => by simp [outerAux_eq, mul_assoc])
    (fun _ _ _ => Euler.ext fun _ _ => by simp [outerAux_eq, mul_add])
    (fun _ _ _ => Euler.ext fun _ _ => by simp [outerAux_eq, mul_left_comm]))

theorem outer_eq (g h X Y : Form v) : g.outer h X Y = X.dot g * Y.dot h := rfl

def Q : Form v →L[ℝ] Form v →L[ℝ] Euler v :=
  (1/2:ℝ) • (outer + outer.flip) - bonus

theorem Q_eq (g h X Y : Form v) :
    g.Q h X Y =
      (X.dot g * Y.dot h + X.dot h * Y.dot g)/2 - g.bonus h X Y := by
  rw [div_eq_inv_mul, ← one_div]
  rfl

theorem Q_self (g X Y : Form v) :
    g.Q g X Y = X.dot g * Y.dot g - g.bonus g X Y := by rw [Q_eq]; ring

theorem bonus_comm (g h : Form v) : g.bonus h = h.bonus g := by
  apply Euler.ext; intro X Y
  rw [bonus_eq, bonus_eq]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  rw [← Matrix.trace_transpose]
  simp only [Matrix.transpose_mul, SymMat.transpose_mat, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem bonus_symm (g h : Form v) : (g.bonus h).IsSymm := by
  intro X Y
  rw [bonus_eq, bonus_comm g h, bonus_eq]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

theorem Q_comm (g h : Form v) : g.Q h = h.Q g :=
  Euler.ext fun X Y => by rw [Q_eq, Q_eq, bonus_comm, add_comm]

theorem Q_symm (g h : Form v) : (g.Q h).IsSymm := by
  intro X Y
  rw [Q_eq, Q_eq, bonus_symm g h X Y]
  ring

theorem Q_add_self (g h : Form v) :
    (g+h).Q (g+h) = g.Q g + (2:ℝ) • g.Q h + h.Q h := by
  rw [map_add Q, _root_.add_apply, map_add, map_add, Q_comm h g, two_smul ℝ]
  abel

open Matrix in
private theorem trace_sq {ι : Type*} [Fintype ι]
    (g h : SymMat ι) (x y : ι → ℝ) :
    ((SymMat.sq x).mat * g.mat * (SymMat.sq y).mat * h.mat).trace =
      g.ev x y * h.ev x y := by
  rw [SymMat.mat_sq, SymMat.mat_sq, Matrix.mul_assoc (vecMulVec x x), mul_vecMulVec,
    vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_mul, trace_smul,
    vecMulVec_mul, trace_vecMulVec, ← mulVec_transpose, SymMat.transpose_mat]
  rfl

theorem bonus_sq (g h : Form v) (i : B) (x y : v i → ℝ) :
    g.bonus h (sq v i x) (sq v i y) = B.κ i * (g.ev i x y * h.ev i x y) := by
  rw [bonus_eq, Finset.sum_eq_single i]
  · rw [sq_eq, sq_eq, single_same, single_same, trace_sq, ev_eq, ev_eq]
  · intro j _ hji
    rw [sq_eq, single_of_ne hji]; simp
  · simp

theorem bonus_probe (g h : Form v) (p q : Probe v) :
    g.bonus h p.sq q.sq =
      p.k q * ((p.xy q).dot g * (p.xy q).dot h) := by
  obtain ⟨i, x⟩ := p
  obtain ⟨j, y⟩ := q
  rw [Probe.mk_sq, Probe.mk_sq]
  by_cases hij : i = j
  · subst j
    rw [bonus_sq, Probe.mk_k, Probe.mk_xy, xy_dot, xy_dot]
  · rw [Probe.k, ite_eq_right hij, zero_mul, bonus_eq, sq_eq, sq_eq]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · subst k; rw [single_of_ne hij]; simp
    · rw [single_of_ne hk]; simp

theorem Q_probe (g h : Form v) (p q : Probe v) :
    g.Q h p.sq q.sq =
      (p.sq.dot g * q.sq.dot h + p.sq.dot h * q.sq.dot g)/2 -
      p.k q * ((p.xy q).dot g * (p.xy q).dot h) := by
  rw [Q_eq, bonus_probe]

theorem Q_probe_self (g : Form v) (p q : Probe v) :
    g.Q g p.sq q.sq =
      p.sq.dot g * q.sq.dot g - p.k q * (p.xy q).dot g ^ 2 := by
  rw [Q_self, bonus_probe, pow_two]

end Form

namespace Subst

variable {w : Dims B} (S : Subst v w)

theorem euler_symm {e : Euler v} (he : e.IsSymm) : (S.euler e).IsSymm :=
  fun X Y => he (S.push X) (S.push Y)

open Matrix in
private theorem trace_pull {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (P : Matrix ι ι' ℝ) (g h : SymMat ι) (X Y : SymMat ι') :
    ((SymMat.pull Pᵀ X).mat * g.mat * (SymMat.pull Pᵀ Y).mat * h.mat).trace =
      (X.mat * (SymMat.pull P g).mat * Y.mat * (SymMat.pull P h).mat).trace := by
  simp only [SymMat.mat_pull, transpose_transpose, Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem euler_bonus (g h : Form v) :
    S.euler (g.bonus h) = (S.pull g).bonus (S.pull h) := by
  apply Euler.ext; intro X Y
  rw [euler_apply, Form.bonus_eq, Form.bonus_eq]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (B.κ i * ·) (trace_pull (S.mat i) (g i) (h i) (X i) (Y i))

theorem euler_Q (g h : Form v) : S.euler (g.Q h) = (S.pull g).Q (S.pull h) := by
  apply Euler.ext; intro X Y
  rw [euler_apply, Form.Q_eq, Form.Q_eq, ← euler_bonus, euler_apply]
  simp only [dot_pull]

end Subst

end OAI.NumberTheory.BSD.RADCOM.Energy
