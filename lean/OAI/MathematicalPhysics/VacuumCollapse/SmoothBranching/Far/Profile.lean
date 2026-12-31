module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Common
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords

/-!
# Far-strip system interface

Compare CLK W2. There is an incoming and an outgoing transport block,
with angular principal part symmetric in a constant energy after
reweighting the fields. Subtract the reference, divide by the weight
exp(rate * t / 2), and evolve in `s = -log(Y)/2`. This version gets
strict damping even in the outgoing curvature fields by relaxing some
curvature weights (see `SolveAPI`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

structure Profile (ι : Type) where
  incoming : ι → Bool
  /-- Extra powers of η obtained by a final sharpening step. -/
  tier : ι → ℕ
  /-- Powers of η in the bounds on the reference solution. -/
  r : ι → ℕ
  /-- Linear damping coefficient before passing to differences. -/
  damp : ι → ℝ
  /-- Positive diagonal energy. -/
  weight : ι → ℝ
  bIx : Fin 2 → ι
  EIx : Fin 2 → Fin 2 → ι
  FIx : ι
  /-- Angular coefficient, apart from shift and an overall η^8. -/
  A : Fin 2 → (ι → ℝ) → ι → ι → ℝ
  /-- Algebraic source terms, including damping. -/
  src : ℝ → (ι → ℝ) → ι → ℝ

namespace Profile

variable {ι : Type} (P : Profile ι)

def normalized (d : Bool) (i : ι) : ℝ :=
  P.damp i + if P.incoming i then rate d else 0

variable [Fintype ι]

/-- Equations in local coordinates (Y,t,angle,angle). -/
def At (X : V 4 → ι → ℝ) (z : V 4) : Prop :=
  ∀ i,
    (-2 * z 0) * pd 0 X z i +
      (if P.incoming i then
        2 * (pd 1 X z i + ∑ a, X z (P.bIx a) * pd a.succ.succ X z i)
       else 0) =
      η (z 0) ^ 8 * (∑ a, ∑ j, P.A a (X z) i j * pd a.succ.succ X z j)
        + P.src (η (z 0)) (X z) i

structure Factors where
  R : ℝ × (ι → ℝ) → ι → ι → ι → ℝ
  C : ℝ × (ι → ℝ) → ι → ι → ℝ
  F : ℝ × (ι → ℝ) → ι → ℝ
  smooth_R : ContDiff ℝ ∞ R
  smooth_C : ContDiff ℝ ∞ C
  smooth_F : ContDiff ℝ ∞ F
  rot : ∀ z k i j, R z k i j ≠ 0 →
    P.incoming i = true ∧ P.incoming j = true ∧ P.tier i = P.tier j ∧ 1 ≤ P.r k
  link : ∀ z i j, C z i j ≠ 0 → P.tier i = 2 ∧ P.tier j = 1
  eq : ∀ e X i, P.src e X i =
    -P.damp i * X i +
      (∑ k, ∑ j, X k * R (e,X) k i j * X j) +
      e * (∑ j, C (e,X) i j * X j) +
      e ^ (if P.tier i = 0 then 1 else 2 : ℕ) * F (e,X) i

structure Good (d : Bool) : Prop where
  tier_le : ∀ i, P.tier i ≤ 2
  tier_r : ∀ i, P.tier i ≤ P.r i
  incoming_r : ∀ i, P.incoming i = true → 2 ≤ P.r i
  shift_r : ∀ a, 1 ≤ P.r (P.bIx a)
  damp_le : ∀ i, (P.tier i : ℝ) / 8 ≤ P.normalized d i
  damp_lt : ∀ i, P.tier i = 2 → 2 / 8 < P.normalized d i
  damp_pos : ∀ i, P.incoming i = true → 0 < P.normalized d i
  weight_pos : ∀ i, 0 < P.weight i
  smooth_A : ∀ a, ContDiff ℝ ∞ (P.A a)
  smooth_src : ContDiff ℝ ∞ (Function.uncurry P.src)
  sym : ∀ a X i j, P.weight i * P.A a X i j = P.weight j * P.A a X j i
  zero : ∀ i, P.normalized d i = 0 → ∀ a X j, P.A a X i j = 0
  congr : ∀ X X', (∀ a b, X (P.EIx a b) = X' (P.EIx a b)) → X P.FIx = X' P.FIx →
    ∀ a, P.A a X = P.A a X'
  factors : Nonempty P.Factors

end Profile

class SolveAPI : Prop where
  solve {ι : Type} [Fintype ι] (d : Bool) (P : Profile ι) (hp : P.Good d)
      (m : ℕ) (hm : 12 ≤ m)
      (G G' T T' C ε : ℝ) (hG : 0 < G) (hg : G < G') (ht : T' < T) (he : 0 < ε) :
    ∃ δ > 0, ∀ X Xg : V 4 → ι → ℝ,
      (∀ z : V 4, 0 < z 0 → z 0 < G' → z 1 < T → ‖sp (sp z)‖ < 8 →
        ContDiffAt ℝ (↑(m+12 : ℕ)) X z ∧ P.At X z ∧
        ∀ i, cnorm (m+12) (fun y => X y i) z ≤ C * η (z 0) ^ P.r i) →
      (∀ z : V 4, z 0 = G → z 1 < T → ‖sp (sp z)‖ < 8 →
        ContDiffAt ℝ (↑(m+12 : ℕ)) Xg z ∧
        ∀ i, cnorm (m+12) (fun y => Xg y i - X y i) z ≤ δ * wt d (z 1)) →
      ∃ X' : V 4 → ι → ℝ, ∀ z : V 4, 0 < z 0 → z 0 ≤ G → z 1 < T' → ‖sp (sp z)‖ < 7 →
        ContDiffAt ℝ m X' z ∧ (∀ᶠ y in 𝓝 z, P.At X' y) ∧
        (z 0 = G → X' z = Xg z) ∧
        ∀ i, cnorm m (fun y => X' y i - X y i) z ≤ ε * wt d (z 1) * η (z 0) ^ P.tier i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
