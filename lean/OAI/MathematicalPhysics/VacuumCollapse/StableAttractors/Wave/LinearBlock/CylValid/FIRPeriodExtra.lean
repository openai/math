module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRPeriodAux

-- internal

/-!
# Further periodic solution statements
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Torus
open scoped Topology Matrix.Norms.Elementwise

open FIR -- internal

variable {ι : Type} [Fintype ι]

variable {a : ℋ (LinearBlock ι)} {b : LinearBlock ι} {bc : Boundary} {D : Set (X 3)}
  {t u : ℝ} {k m : ℕ}
variable (hb : b.CylValid k bc D t u)
include hb

-- Also trivial below order two -- internal

set_option linter.unusedVariables false in -- internal
/-- Full matching follows from matching the pair. -/
theorem chain_seam (hm : 2 ≤ m) (hm' : m ≤ k) (hs : b.Seam m D t u)
    {h : ℕ → X 4 → ι → ℝ} (hh : ClassicalChain b.resid m bc D t u h) :
    ∀ n (w : List (Fin 4)), w.length ≤ m → ∀ x ∈ D,
      pds w (h n) (X.cons u x) = pds w (h (n + 1)) (X.cons t x) := /-impl-/ by
  intro n
  exact hb.join hm' hs (hh.sol n).reg (hh.sol (n + 1)).reg (p := 0) (q := 0)
    (fun _ hx => (hh.sol n).solves _ hx) (fun _ hx => (hh.sol _).solves _ hx)
    (fun x hx => ⟨hh.seam n x hx, hh.seam_vel n x hx⟩)
    (fun _ _ => JEq.refl contDiffAt_const)

variable (hk : 200 ≤ k)
include hk

/-- Uniqueness over any number of periods. -/
theorem unique_periodic (hs : b.Stable 1 bc D t u) (n : ℕ) (hn : 0 < n)
    (h j : X 4 → ι → ℝ)
    (hh : COn 2 h {x | x.tail ∈ D}) (hj : COn 2 j {x | x.tail ∈ D})
    (hz : bc = .supp → EqOn h j {x | x.tail ∉ D})
    (hp : Function.Periodic (h - j) (X.cons (n * (u - t)) 0))
    (he : ∀ i : ℤ, EqOn
      (b.resid (fun x => h (x + X.cons (i * (u - t)) 0)))
      (b.resid (fun x => j (x + X.cons (i * (u - t)) 0))) (cyl D t u)) :
    EqOn h j {x | x.tail ∈ D} := /-impl-/ by
  have g := hb.diff hh hj hz he
  have per : Function.Periodic (h - j) (dt ((n : ℤ) * (u - t))) := by simpa [dt]
  exact piece_eq hb.lt fun i _ hx =>
    sub_eq_zero.mp (g.stable_zero (hb.one hk) hs hn (piece_period per) i hx)

variable [DecidableEq ι] (hs : b.Stable 1 bc D t u)
variable (ha : Ev (a.CylValid k bc D t u)) (hc : BlockCv k (cyl D t u) a b)
include hs ha hc

theorem stable_at (hd : b.CylDecay 100 D t u 1) :
    Ev (a.Stable 1 bc D t u) := /-impl-/ by
  exact ((hb.one hk).quasi_at hd ha hc).eventually_isStable hs

/-- Uniform periodic right inverse. The block coefficients repeat; the forcing need
only be periodic after n blocks. -/
theorem periodic_at (hm : 2 ≤ m) (hm' : m + 30 ≤ k)
    (hd : b.CylDecay 100 D t u (m + 10)) (hj : Ev (a.Seam m D t u)) :
    ∃ C : ℝ, 0 < C ∧ Ev (
      ∀ n : ℕ, 0 < n → ∀ (p : X 4 → ι → ℝ) (B : ℝ), 0 ≤ B →
        Function.Periodic p (X.cons (n * (u - t)) 0) →
        JetsBd (m + 20) p {x | x.tail ∈ D} B →
        (bc = .supp → ∀ x : X 4, x.tail ∉ D → p x = 0) →
      ∃ h, Function.Periodic h (X.cons (n * (u - t)) 0) ∧
        JetsBd m h {x | x.tail ∈ D} (C * B) ∧
        (bc = .supp → ∀ x : X 4, x.tail ∉ D → h x = 0) ∧
        ∀ i : ℤ, EqOn (a.resid (fun x => h (x + X.cons (i * (u - t)) 0)))
          (fun x => p (x + X.cons (i * (u - t)) 0)) (cyl D t u)) := /-impl-/ by
  obtain ⟨_, pos, e⟩ := hb.repeater_at hk hm hm' ha hc hj hd hs
  refine ⟨_, pos, e.mono ?_⟩
  intro i r n hn p B nn pp bd supp
  have g : Global (m + 20) bc D p := ⟨bd.smooth, supp⟩
  obtain ⟨_, hh, hbd, per, sol⟩ := r.solve n (piece t u p) B nn
    (piece_period (by simpa [dt])) (g.part t u) (piece_bd bd t u)
    (fun i _ => piece_link (g.smooth.lower le_self_add) t u i)
  exact ⟨_, by simpa [dt] using per, hbd, hh.supp, sol⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid
