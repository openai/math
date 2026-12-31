module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearWaveDefs

/-!
# Evolution operators in the renewal argument (He2)

`wave`: acceleration-normalized generator acting on Fourier arrays,
actual or paradifferential, with optional detuning.

`HP`: stencil high pass; `Design` for length enough to control symbol.
`wall`: multiplication by spatial cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro

variable {I : Type}

/-! ## Operators needed at each seam -/

/-- Seam high pass, at dyadic index `n`. -/
def HP (st : Stencil 3) (n len : ℕ) : FOp 3 I I :=
  LinearMap.id - st.avgSmooth n len

/-- Stencil high-pass left symbol. -/
def hpSym (st : Stencil 3) (n len : ℕ) (x ξ : V 3) : ℂ :=
  1 - (len : ℂ)⁻¹ * (∑ j ∈ Finset.range len, ∑ i, (st.patch i).χ x * (st.patch i).μ (n+j) ξ)

/-- Constraint on (positive) averaging length for an amplitude upper bound. -/
def Design (st : Stencil 3) (len : ℕ) (μ : ℝ) : Prop :=
  0 < len ∧ ∀ n x ξ, ‖hpSym st n len x ξ‖ ≤ μ

theorem Design.mono {st : Stencil 3} {len} {μ ν : ℝ}
    (h : Design st len μ) (hm : μ ≤ ν) : Design st len ν :=
  ⟨h.1, fun _ _ _ => (h.2 _ _ _).trans hm⟩

/-- Spatial cutoff. -/
def wall (χ : V 3 → ℝ) : FOp 3 I I :=
  componentOp (mulOp fun x => χ x)

/-- Fourier high pass (alternative to `HP` if no support restriction needed). -/
def FHP (k : ℝ) : FOp 3 I I :=
  componentOp (Damp.high k)

theorem HP_apply (st : Stencil 3) (n len : ℕ) (u : FSeq 3 I) :
    HP st n len u = u - st.avgSmooth n len u := rfl

theorem HP_scalar (st : Stencil 3) (n len : ℕ) :
    HP (I := I) st n len = componentOp (LinearMap.id - st.sAvgSmooth n len) := rfl

/-! ## Detuning on wave generators -/

namespace Damp

variable (d : Damp) (k t : ℝ)

theorem lift_eq (T : Op (Λ 3) (Λ 3)) :
    lift (I := I) T = componentOp T := rfl

def kickU : FOp 3 I I :=
  (-d.pulse t) • lift (d.displacement k)

def kickV : FOp 3 I I :=
  (-d.pulse t) • lift (d.velocity k)

/-- Acceleration from detuning. **RHS** sign. -/
def rhs : FOp 3 (Bool × I) I :=
  d.kickU k t ∘ₗ bpr false + d.kickV k t ∘ₗ bpr true

/-- Change to generator from detuning. -/
def gen : Op (WaveIdx 3 I) (WaveIdx 3 I) :=
  binj true ∘ₗ d.rhs k t

theorem rhs_apply (z : FSeq 3 (Bool × I)) :
    d.rhs k t z = d.kickU k t (bpr false z) + d.kickV k t (bpr true z) := rfl

theorem gen_apply (z : FSeq 3 (Bool × I)) :
    d.gen k t z = binj true (d.rhs k t z) := rfl

@[simp] theorem rhs_join (u v : FSeq 3 I) :
    d.rhs k t (joinWave u v) =
      d.kickU k t u + d.kickV k t v := by simp [rhs_apply]

@[simp] theorem kickU_off : d.kickU (I := I) 0 t = 0 := by
  simp [kickU]

@[simp] theorem zero_kickU : kickU (I := I) 0 k t = 0 := by
  simp [kickU]

@[simp] theorem kickV_off : d.kickV (I := I) 0 t = 0 := by
  simp [kickV]

@[simp] theorem zero_kickV : kickV (I := I) 0 k t = 0 := by
  simp [kickV]

@[simp] theorem rhs_off : d.rhs (I := I) 0 t = 0 := by
  simp [rhs]

@[simp] theorem zero_rhs : rhs (I := I) 0 k t = 0 := by
  simp [rhs]

@[simp] theorem gen_off : d.gen (I := I) 0 t = 0 := by
  simp [gen]

@[simp] theorem zero_gen : gen (I := I) 0 k t = 0 := by
  simp [gen]

attribute [irreducible] kickU kickV

end Damp

section

variable [Fintype I]

def generator (c : WaveChoice 3) (d : Damp) (k : ℝ) (w : ℝ → WC 3 I) (t : ℝ) :
    Op (WaveIdx 3 I) (WaveIdx 3 I) :=
  c.gen (w t) + d.gen k t

def wave (c : WaveChoice 3) (d : Damp) (k : ℝ) (w : ℝ → WC 3 I) :
    TrajOp (WaveIdx 3 I) (WaveIdx 3 I) :=
  instant (generator c d k w)

variable (c : WaveChoice 3) (d : Damp) (k : ℝ) (w : ℝ → WC 3 I) (t : ℝ)

theorem generator_apply (z : FSeq 3 (Bool × I)) :
    generator c d k w t z =
      joinWave (bpr true z) (c.accel (w t) z + d.rhs k t z) := by
  rw [generator, LinearMap.add_apply, WaveChoice.gen_apply, Damp.gen_apply,
    joinWave, joinWave, map_add, add_assoc]

@[simp] theorem generator_off :
    generator c d 0 w = fun t => c.gen (w t) := by
  funext; simp [generator]

@[simp] theorem wave_off :
    wave c d 0 w = instant (fun t => c.gen (w t)) := by
  simp [wave]

end

/-- Monodromy on the torus at a level. -/
def period (P j : ℝ) (L : TrajOp (WaveIdx 3 I) (WaveIdx 3 I)) :=
  wpFlow (fun _ => wg (waveWt j)) 0 P L

/-! ## Products -/

/-- Compose `T i`, ... through the indices <`j`, later on the left. -/
def chain (T : ℕ → Op I I) (i : ℕ) : ℕ → Op I I
  | 0 => LinearMap.id
  | j+1 => if i ≤ j then T j ∘ₗ chain T i j else LinearMap.id

variable (T : ℕ → Op I I) {i j k : ℕ}

theorem chain_eq_id (h : j ≤ i) : chain T i j = LinearMap.id := by
  cases j with
  | zero => rfl
  | succ => rw [chain, ite_eq_right (by omega)]

@[simp] theorem chain_self (i : ℕ) : chain T i i = LinearMap.id :=
  chain_eq_id _ le_rfl

theorem chain_succ (h : i ≤ j) : chain T i (j+1) = T j ∘ₗ chain T i j := by
  rw [chain, ite_eq_left h]

@[simp] theorem chain_one (i : ℕ) : chain T i (i+1) = T i := by
  rw [chain_succ _ le_rfl, chain_self]; rfl

attribute [irreducible] chain

theorem chain_cut (h : i ≤ j) (h' : j ≤ k) :
    chain T i k = chain T j k ∘ₗ chain T i j := by
  induction k, h' using Nat.le_induction with
  | base => rw [chain_self]; rfl
  | succ k hk ih => rw [chain_succ _ (h.trans hk), chain_succ _ hk, ih]; rfl

theorem chain_cons (h : i < j) :
    chain T i j = chain T (i+1) j ∘ₗ T i := by
  rw [chain_cut T (Nat.le_succ i) h, chain_one]

theorem chain_const (A : Op I I) : chain (fun _ => A) i j = A ^ (j-i) := by
  rcases le_total i j with h | h
  · induction j, h using Nat.le_induction with
    | base => rw [chain_self, Nat.sub_self, pow_zero]; rfl
    | succ j hj ih => rw [chain_succ _ hj, ih, Nat.succ_sub hj, pow_succ']; rfl
  · rw [chain_eq_id _ h, Nat.sub_eq_zero_of_le h, pow_zero]; rfl

theorem chain_shift (k i j : ℕ) :
    chain (fun n => T (k+n)) i j = chain T (k+i) (k+j) := by
  rcases le_total i j with h | h
  · induction j, h using Nat.le_induction with
    | base => rw [chain_self, chain_self]
    | succ j hj ih =>
      rw [chain_succ _ hj, ih, Nat.add_succ, chain_succ _ (by omega)]
  · rw [chain_eq_id _ h, chain_eq_id _ (by omega)]

theorem chain_congr {T T' : ℕ → Op I I} (h : ∀ k, i ≤ k → k < j → T k = T' k) :
    chain T i j = chain T' i j := by
  rcases le_total i j with hij | hij
  · induction j, hij using Nat.le_induction with
    | base => rw [chain_self, chain_self]
    | succ j hj ih =>
      rw [chain_succ _ hj, chain_succ _ hj, h _ hj (by omega),
        ih (fun _ h₁ _ => h _ h₁ (by omega))]
  · rw [chain_eq_id _ hij, chain_eq_id _ hij]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He
