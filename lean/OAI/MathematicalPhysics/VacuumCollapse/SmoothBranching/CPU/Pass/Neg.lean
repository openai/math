module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.FullBVP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Spool

/-!
# The phase in the mixed variables

For `n+1` steps in the bridge, we use one input momentum per step and one
intermediate position per join. There is also an input label since we take
the Fourier transform of the pulled-back kernel in that variable. This
file fixes conventions and the basic phase vocabulary; a `Negative`
(from photography) holds the phase data, without any symbol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

abbrev W := Arg → ℝ

/-- Labels, momenta, positions; indices for positions offset by one. -/
abbrev Ix (n : ℕ) :=
  Unit ⊕ ((Fin (n+1) × Fin 3) ⊕ (Fin n × Fin 3))

abbrev Y (n : ℕ) := Ix n → ℝ

namespace Ix

variable {n : ℕ}

def u : Ix n := .inl ()
def k (i : Fin (n+1)) (a : Fin 3) : Ix n := .inr (.inl (i, a))
def x (i : Fin n) (a : Fin 3) : Ix n := .inr (.inr (i, a))

@[elab_as_elim]
theorem cases {P : Ix n → Prop} (j : Ix n)
    (u : P .u)
    (k : ∀ i a, P (.k i a))
    (x : ∀ i a, P (.x i a)) : P j := by
  rcases j with _|⟨i,a⟩|⟨i,a⟩
  exacts [u, k _ _, x _ _]

end Ix

theorem card_ix (n : ℕ) : Fintype.card (Ix n) = 6*n + 4 := by simp [Ix]; omega

variable {n : ℕ}

namespace Y

def tab (u : ℝ) (k x : ℕ → V 3) : Y n
  | .inl _ => u
  | .inr (.inl (i, a)) => k i a
  | .inr (.inr (i, a)) => x (i+1) a

@[simp] theorem tab_u (u : ℝ) (k x : ℕ → V 3) :
    tab (n := n) u k x .u = u := rfl

@[simp] theorem tab_k (u : ℝ) (k x : ℕ → V 3) (i : Fin (n+1)) (a : Fin 3) :
    tab u k x (.k i a) = k i a := rfl

@[simp] theorem tab_x (u : ℝ) (k x : ℕ → V 3) (i : Fin n) (a : Fin 3) :
    tab u k x (.x i a) = x (i+1) a := rfl

/-- Momentum input at step i. -/
def k (y : Y n) (i : ℕ) : V 3 :=
  if h : i < n+1 then fun a => y (.k ⟨i, h⟩ a)
  else 0

@[simp] theorem k_idx (y : Y n) (i : Fin (n+1)) :
    y.k i = fun a => y (.k i a) := dite_eq_left i.isLt

theorem k_tab {i : ℕ} (hi : i ≤ n) (u : ℝ) (k x : ℕ → V 3) :
    (tab (n := n) u k x).k i = k i :=
  k_idx _ ⟨i, Nat.lt_succ_of_le hi⟩

end Y

open Bichar in
def sightGap (f : Face) (p : Phase) : ℝ :=
  ‖normed p - normed (sp f.center, covGrad f (f.center 0) (sp f.center))‖

structure Negative (n : ℕ) where
  S : ℝ → ℝ → V 3 → V 3 → ℝ
  src : Face
  dst : Face
  tick : ℕ → ℝ
  deriving Inhabited

def pose (z : W) : Aim :=
  (fun i => z (.src i),
   tx (z (.dst 0)) (tx (z .v) (sp (z <| .dst ·))))

def repack (q : ℝ) (w : Aim) : W :=
  pack q (sp w.2 0) w.1 (tx (w.2 0) (sp (sp w.2)))

@[simp] theorem pose_pack (q v : ℝ) (X Y : V 3) :
    pose (pack q v X Y) = (X, tx (Y 0) (tx v (sp Y))) := rfl

@[simp] theorem repack_q (q : ℝ) (w : Aim) : repack q w .q = q := rfl

@[simp] theorem pose_repack (q : ℝ) (w : Aim) : pose (repack q w) = w := by
  simp [repack]

@[simp] theorem repack_pose (z : W) : repack (z .q) (pose z) = z := by
  funext a
  cases a with
  | dst i =>
    refine Fin.cases ?_ (fun _ => ?_) i
    all_goals rfl
  | _ => rfl

def repackCLE : (ℝ × Aim) ≃L[ℝ] W :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := fun z => repack z.1 z.2
    invFun := fun y => (y .q, pose y)
    left_inv := by intro x; simp
    right_inv := repack_pose
    map_add' _ _ := by
      funext a
      cases a with
      | dst i => refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
      | _ => rfl
    map_smul' _ _ := by
      funext a
      cases a with
      | dst i => refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
      | _ => rfl }

def poseL : W →L[ℝ] Aim :=
  (ContinuousLinearMap.snd ℝ ℝ Aim).comp repackCLE.symm.toContinuousLinearMap

@[simp] theorem poseL_apply (z : W) : poseL z = pose z := rfl

namespace Negative

variable (N : Negative n) (z : W)

def left (u : ℝ) : V 3 := N.src.pos (z (.src 0)) (tx u (sp (pose z).1))
def right : V 3 := N.dst.pos (z (.dst 0)) (sp (pose z).2)

def time (i : ℕ) : ℝ :=
  if i = 0 then N.src.center 0 + z (.src 0)
  else if i = n+1 then N.dst.center 0 + z (.dst 0)
  else N.tick i

@[simp] theorem time_zero : N.time z 0 = N.src.center 0 + z (.src 0) := ite_eq_left rfl

@[simp] theorem time_last : N.time z (n+1) = N.dst.center 0 + z (.dst 0) := by simp [time]

theorem time_mid {i : ℕ} (hi : 0 < i) (hn : i ≤ n) :
    N.time z i = N.tick i := by
  unfold time
  rw [ite_eq_right hi.ne', ite_eq_right (by omega)]

def x (y : Y n) (i : ℕ) : V 3 :=
  if i = 0 then N.left z (y .u)
  else if h : i-1 < n then fun a => y (.x ⟨i-1, h⟩ a)
  else N.right z

@[simp] theorem x_zero (y : Y n) : N.x z y 0 = N.left z (y .u) := ite_eq_left rfl

@[simp] theorem x_last (y : Y n) : N.x z y (n+1) = N.right z := by simp [x]

@[simp] theorem x_idx (y : Y n) (i : Fin n) :
    N.x z y (i+1) = fun a => y (.x i a) := by simp [x]

theorem x_tab {i : ℕ} (hi : 0 < i) (hn : i ≤ n) (u : ℝ) (k x : ℕ → V 3) :
    N.x z (Y.tab u k x) i = x i := by
  let j : Fin n := ⟨i-1, by omega⟩
  rw [show i = (j:ℕ)+1 by dsimp [j]; omega]
  exact x_idx _ _ _ j

/-- Slot data are evaluated at the mixed arguments. -/
def read {E : Type*} (y : Y n) (i : ℕ) (f : ℝ → ℝ → V 3 → V 3 → E) : E :=
  f (N.time z i) (N.time z (i+1)) (N.x z y (i+1)) (y.k i)

def slot (i : ℕ) (y : Y n) : ℝ :=
  N.read z y i N.S - (N.x z y i) ⬝ᵥ (y.k i)

def phase (y : Y n) : ℝ :=
  z .q * y .u + ∑ i ∈ Finset.range (n+1), N.slot z i y

def grad (y : Y n) : Y n := fun a => pd a (N.phase z) y

def H (y : Y n) : Matrix (Ix n) (Ix n) ℝ := jacmat (N.grad z) y

def center (b : Bow) : Y n :=
  Y.tab (b.u (pose z))
    (fun i => z .q • (b.path (pose z) (N.time z i)).2)
    (fun i => (b.path (pose z) (N.time z i)).1)

end Negative

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
