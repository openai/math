module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRPeriodAux

-- internal

/-!
# Forward solution along repeated blocks

Outflow. Under seam conditions, for a period-translation-invariant
spacetime operator agreeing with the block equation, solve past-zero
problems on the whole tube; uniqueness. For the supported variant see
FIR.Supp.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid

set_option autoImplicit false

noncomputable section

open Set Filter

open FIR -- internal

variable {ι : Type} [Fintype ι] {b : LinearBlock ι} {D : Set (X 3)}
  {t u : ℝ} {k : ℕ} (hb : b.CylValid k .out D t u)
  (hk : 200 ≤ k)
include hb hk

variable {F : (X 4 → ι → ℝ) → X 4 → ι → ℝ}
  (hF : ∀ {y}, COn 2 y (cyl D t u) → EqOn (b.resid y) (F y) (cyl D t u))
  (hc : ∀ (m : ℤ) (y), (fun x => F y (x + X.cons (m * (u - t)) 0)) =
    F (fun x => y (x + X.cons (m * (u - t)) 0)))
include hF hc

theorem retarded (hj : b.Seam k D t u)
    {p : X 4 → ι → ℝ} (hp : COn 200 p {x | x.tail ∈ D})
    (hz : ∃ T, ∀ x : X 4, x 0 ≤ T → x.tail ∈ D → p x = 0) :
    ∃ y, COn 100 y {x | x.tail ∈ D} ∧
      (∃ T, ∀ x : X 4, x 0 ≤ T → x.tail ∈ D → y x = 0) ∧
      EqOn (F y) p {x | x.tail ∈ D} := /-impl-/ by
  obtain ⟨θ, z⟩ := hz
  obtain ⟨n, hn⟩ := early_idx hb.lt θ
  obtain ⟨g, reg, gz, sol⟩ := hb.forward hk (fun h => hF h.smooth) hc hj ⟨hp, by simp⟩
    (n := n) (fun x hx => z x (hx.1.trans hn) hx.2)
  exact ⟨g, reg.smooth, ⟨_, fun _ h k => gz ⟨h, k⟩⟩, sol⟩

theorem retarded_unique {v w : X 4 → ι → ℝ}
    (hv : COn 2 v {x | x.tail ∈ D}) (hw : COn 2 w {x | x.tail ∈ D})
    (hz : ∃ T, ∀ x : X 4, x 0 ≤ T → x.tail ∈ D → v x = w x)
    (he : EqOn (F v) (F w) {x | x.tail ∈ D}) :
    EqOn v w {x | x.tail ∈ D} := /-impl-/ by
  have eq {y} (hy : COn 2 y (Tube D)) (i : ℤ) :
      EqOn (b.resid (piece t u y i)) (piece t u (F y) i) (cyl D t u) := by
    rw [show piece t u (F y) i = F (piece t u y i) from hc i y]
    exact hF (piece_cd hy t u i)
  have g := hb.diff hv hw (by simp) fun i _ hx =>
    (eq hv i hx).trans ((he (inTube hx.2 _)).trans (eq hw i hx).symm)
  obtain ⟨θ, z⟩ := hz
  obtain ⟨n, hn⟩ := early_idx hb.lt θ
  have past : EqOn v w (Early D (t + n * (u - t))) := fun x hx => z x (hx.1.trans hn) hx.2
  have vanish := g.past_zero (hb.one hk)
    ((eventually_lt_atBot n).mono fun i hi _ hx =>
      sub_eq_zero.mpr ((piece_early hb.lt n).mp past i hi hx))
  exact piece_eq hb.lt fun i _ hx => sub_eq_zero.mp (vanish i hx)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid
