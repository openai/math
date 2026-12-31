module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Plan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core

/-!
# Single-note guest recipe

A simple type of occupant for the slot between two stands: one
pipe and one seed wave packet, neither depending on other clocks.
We keep its seed as a sum over payments, each with a separate stamp.
The recipe at this level is for one spacetime; it's independent
of the experiments and the alphabet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

structure Single (keys payments : ℕ) where
  pipe : Score.Pipe (Fin keys)
  seed : Fin payments → MP (Fin keys)

namespace Single

section
variable {σ : Type} {k p : ℕ} (g : Single k p)

def play : MP (Fin k) := ∑ j, g.seed j

variable (stamp : Fin p → σ)

open Classical in
def emit (n : MI σ) : MP (Fin k) :=
  ∑ j, if MI.basis (stamp j) = n then g.seed j else 0

theorem emit_of_ne {n : MI σ} (h : ∀ j, MI.basis (stamp j) ≠ n) :
    g.emit stamp n = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (h j)

theorem emit_zero : g.emit stamp 0 = 0 :=
  g.emit_of_ne stamp (fun _ => MI.basis_ne_zero _)

theorem emit_basis (h : Function.Injective stamp) (j : Fin p) :
    g.emit stamp (MI.basis (stamp j)) = g.seed j := by
  unfold emit
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), ite_eq_left rfl]
  exact fun i _ hij => ite_eq_right (fun e => hij (h (MI.basis_inj.mp e)))

theorem sum_emit [Finite σ] {d : ℕ} (hd : 0 < d) :
    ∑ n ∈ MI.cap d, g.emit stamp n = g.play := by
  classical
  unfold emit
  rw [Finset.sum_comm]
  change 1 ≤ d at hd
  simp only [Finset.sum_ite_eq, MI.mem_cap, MI.size_basis, ite_eq_left hd, play]

end

variable [Request] [Design] {σ : Type}

-- `p` explicit for inference from result when needed.

def thread (p : Plan) (g : Single p.cameo.keys p.cameo.colors) (h : p.visits)
    (stamp : Fin p.cameo.colors → σ) : Logic.Meter σ p.tune.key :=
  ⟨fun n z => g.emit stamp n (z.1 (p.guestNote h), z.2)⟩

variable (p : Plan) (g : Single p.cameo.keys p.cameo.colors) (h : p.visits)
variable (stamp : Fin p.cameo.colors → σ)

theorem focus_thread (n : MI σ) (θ : Clocks p.tune.key) :
    Clocks.focus (p.guestNote h) (g.thread p h stamp n) θ = g.emit stamp n := by
  funext z
  exact congrArg (fun v => g.emit stamp n (v, z.2)) (Function.update_self ..)

theorem eval_thread [Finite σ] {d : ℕ} (hd : 0 < d) :
    (g.thread p h stamp).eval d = fun z => g.play (z.1 (p.guestNote h), z.2) := by
  rw [← g.sum_emit stamp hd]
  funext z
  rw [Series.eval, Finset.sum_apply, Finset.sum_apply]
  rfl

theorem focus_eval_thread [Finite σ] {d : ℕ} (hd : 0 < d) (θ : Clocks p.tune.key) :
    Clocks.focus (p.guestNote h) ((g.thread p h stamp).eval d) θ = g.play := by
  rw [eval_thread _ _ _ _ hd]
  funext z
  exact congrArg (fun v => g.play (v, z.2)) (Function.update_self ..)

end Single

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
