module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Record
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cipher
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wire
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Dictionary density contract

Any compatible pair of settings can be approximated by recordings, retaining compatibility.
-/

set_option autoImplicit false

public section
open scoped Extensions.Matrix
open SmoothBranching

open Filter SmoothBranching.Ultra
open scoped ENat Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

structure Records [Recorder] (k : ℕ∞) (P : ℝ) (s : Setup) (u : ℕ → Setup) : Prop where
  keys : ∀ n, s.Keys (u n)
  code : ∀ n, Recordable P (u n)
  tends : ∀ j : ℕ, j ≤ k → (Setup.iso j).Tendsto (fun n => (u n).wires) atTop s.wires
  upper : ∀ ε > 0, ∀ᶠ n in atTop, s.Upper (u n) ε
  timed : ∃ pad > 0, ∀ n, (u n).Timed pad

class RecordApprox [Recorder] : Prop where
  dense {i e k P} : Cipher i e k P →
    ∃ u v : ℕ → Setup, Records k P i u ∧ Records k P e v ∧ ∀ n, Cipher (u n) (v n) ⊤ P

theorem Records.approx [Recorder] {k P s u} (h : Records k P s u)
    {j : ℕ} (hj : j ≤ k) {m : Hy ℕ} (hm : Tendsto @m uf atTop) :
    Setup.Approx j s (u m) := by
  have hv : (Setup.iso j).Valid := Gauge.pi_valid (fun _ => Ground.Iso_valid)
  refine ⟨Ev.of_forall (h.keys _), ?_, fun ε hε => hm.eventually (h.upper ε hε)⟩
  exact (hv.tendsto_uf_iff (x := (u m).wires) (a := s.wires)).mp
    (fun ε hε => hm.eventually (h.tends j hj ε hε))

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
