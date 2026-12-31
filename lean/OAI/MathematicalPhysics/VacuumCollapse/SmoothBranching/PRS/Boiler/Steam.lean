module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerBay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bearing

/-!
# Leading machine for smooth pinning and nonlinear iteration

PRS III.F–I. We use the metric-equation linearization modified in order zero.
The modification can be chosen not just to yield the gain estimates, but
robust to replacing the principal matrix by another nearby one. This is
particularly important for the nonlinear iteration, where the principal
matrix will be re-extracted at each step (and where regularity is limited).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg EAlg.Reduced WJ Set Filter House Ultra Storm
open Render (VField)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Outward.Exact

abbrev Motor := Ground (Ten ℂ) → Ground (Ten ℂ)

structure Override (K P : Hy ℝ) (L : Hy (Ground (LC SymIx ℝ))) (s : ℕ)
    (A : Hy (Ground (Mat 4 4))) : Prop where
  near : A - topA L ≺₀g[Budget.poly 0 K, shapeR P s] 1
  symm : Ev (∀ t x, Matrix.IsSymm (A t x) ∧ A t x 0 0 = -1)

structure Engine (K P : Hy ℝ) (r : ℝ) (s : ℕ)
    (A : Hy (Ground (Mat 4 4))) (motor lower : Hy Motor) : Prop where
  runs : Runs (.poly 0 K) (shaped P 1 r s) (shaped P 1 r (s - 2)) motor
  real : Ev (∃ T : Ground (Ten ℝ) → Ground (Ten ℝ),
    ∀ u w, pairing (motor u) w = T (pairing u w))
  principal : Ev (∀ u, (shaped P 1 r s).mem u → ∀ t x,
    (pairing (motor u)).re t x = -boxJet (A t x) ((pairing u).re.j2 t x).2 +
      (pairing (lower u)).re t x)
  win : ∃ C : Hy ℝ, C ≲[Budget.poly 0 K] 1 ∧ Ev (Win P 1 r s motor C)

def PlanT (K P : Hy ℝ) (r : ℝ) (L : Hy (Ground (LC SymIx ℝ))) : Prop :=
  ∃ (t : Hy (Ground (Mat 4 4) → Motor)) (lower : Hy Motor),
    ∀ s : ℕ, 100000000 ≤ s →
    Runs (.poly 0 K) (shaped P 1 r s) (shaped P 1 r s) (t (topA L) - wcC L) ∧
    Runs (.poly 0 K) (shaped P 1 r s) (shaped P 1 r (s - 1)) lower ∧
    ∀ A : Hy (Ground (Mat 4 4)), Override K P L s A → Engine K P r s A (t A) lower

class SteamAPI : Prop where
  get {D : Desk} {R} {G : Hy Fabric}
      (draw : D.RawOK) (dst : D.Stock) (hr : D.WeightOK R)
      (hg : D.Gust G R) (hd : D.Dew G) (b : Bool) {r : ℝ} (h : r ∈ Icc 0.12 0.13)
      {z : Hy ℂ} (hz : Ev (1 ≤ ‖z‖)) (zp : ‖z‖ ≲[Budget.poly 0 D.K] 1) :
    Bearing D.K D.P z r (wcC (Ground.curry (Pof b G D.d))) ∧
      Seal D.K D.P z r (wcC (Ground.curry (Pof b G D.d)))
  near {D : Desk} {R} {G H : Hy Fabric}
      (draw : D.RawOK) (dst : D.Stock) (hr : D.WeightOK R)
      (hg : D.Gust G R) (hd : D.Dew G) (b : Bool) {r : ℝ} (h : r ∈ Icc 0.12 0.13)
      {z : Hy ℂ} (hz : Ev (1 ≤ ‖z‖)) (zp : ‖z‖ ≲[Budget.poly 0 D.K] 1)
      (hh : D.Gust H R) (hΔ : CdNegl D.K (G - H)) :
    SealNear D.K D.P z r (wcC (Ground.curry (Pof b G D.d))) (wcC (Ground.curry (Pof b H D.d)))
  plan {D : Desk} {R} {G : Hy Fabric}
      (draw : D.RawOK) (dst : D.Stock) (hr : D.WeightOK R)
      (hg : D.Gust G R) (hd : D.Dew G) (b : Bool) {r : ℝ} (h : r ∈ Icc 0.12 0.13) :
    PlanT D.K D.P r (Ground.curry (Pof b G D.d))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler
