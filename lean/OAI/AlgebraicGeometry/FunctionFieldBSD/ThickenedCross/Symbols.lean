module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Coeff
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.StageJ
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Tip
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Board
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Scalar
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Spec

/-!
# Positive symbols and stage

Symbols are representatives for a thickness-adapted basis of positive
scalar obstruction classes. Their corner projections complete the fixed data
for the detection test. Scalar here means trivial line bundle, so in particular
none of these symbols depend on bundle-valued inputs.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry BFlag Surf Detection

variable {k : Type} [Field k] [IsAlgClosed k] {d q : ℕ}

/-- Zero obstructions for a line bundle. -/
abbrev Panel.zeroLine (P : Panel k d) (n : ℕ) (L : (P.D n).Line) :
    Submodule k (Jet k (Mark d) n) :=
  P.merLine n L ⊔ Jet.filtration k (Mark d) n none .vert 0

namespace Board

variable (B : Board k d q)

omit [IsAlgClosed k] in
include B in
/-- A ≤ total thickness. -/
lemma base_le (A : ℕ) : A ≤ q * A := Nat.le_mul_of_pos_left _ B.Q.pos

structure Symbols (A : ℕ) where
  Z : Type
  [fin : Fintype Z]
  wt : Z → ℕ
  pos (z) : 0 < wt z
  lt (z) : wt z < q
  ζ : Z → Jet k (Mark d) (q*A)
  hor (z) : (ζ z).Hor 0
  high (z) : (ζ z).X (wt z * A : ℕ)

  ind (r : ℕ) (hr : 1 ≤ r) (hrq : r ≤ q) (c : Z → k) :
    Jet.cut (Nat.mul_le_mul_right A hrq) (∑ z, c z • ζ z) ∈ B.zeroLine (r*A) 1 →
      ∀ z, wt z < r → c z = 0
  span (x : Jet k (Mark d) (q*A)) :
    Jet.cut (B.base_le A) x ∈ B.zeroLine A 1 →
      ∃ c : Z → k, x - ∑ z, c z • ζ z ∈ B.zeroLine (q*A) 1

attribute [instance] Symbols.fin

namespace Symbols

variable {B} {A : ℕ} (s : B.Symbols A)

/-- The fixed stage used for detection. -/
def stage (T w : ℕ) : Stage k (Band k (Mark d) (q*A) w) q where
  q_ge := B.q_ge
  q_power := B.q_power
  J := Jet.stageJ
  J_pow := Jet.stageJ_pow
  F :=
    letI : NeZero q := ⟨B.Q.pos.ne'⟩
    Jet.bandInflate q (B.base_le _) (B.base_le _)
  kill := by
    let : NeZero q := ⟨B.Q.pos.ne'⟩
    exact fun _ => Jet.kills_stageJ _ _
  Twist := Fin 3
  mu j := Jet.paint w (Jet.mu T j)
  Z := s.Z
  wt := s.wt
  wt_pos := s.pos
  wt_lt := s.lt
  zeta z := Jet.paint w (s.ζ z)
  zeta_mem z := (Jet.mem_stageJ_pow _).mpr ((s.high z).paint w)

lemma fil_eq {ι : Type} (T w : ℕ) {r : ℕ} (hr : r ≤ q) :
    ((s.stage T w).fil r : Submodule k (ι → Band k (Mark d) (q*A) w)) =
      (cutVec (Nat.mul_le_mul_right A hr)).ker := by
  ext x
  simp [Stage.fil, stage, Submodule.mem_pi, Jet.mem_stageJ_pow, cutVec_eq_zero]

lemma stage_mu (T w : ℕ) (j : Fin 3) :
    (s.stage T w).mu j = Jet.paint w (Jet.mu T j) := rfl

lemma stage_zeta (T w : ℕ) (z : s.Z) :
    (s.stage T w).zeta z = Jet.paint w (s.ζ z) := rfl

end Symbols
end Board
end OAI.AlgebraicGeometry.FunctionFieldBSD
