module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Fiber
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Call

/-!
# Energy bounds and raw phase hypothesis

For proving the energy bounds we weaken the phase hypothesis: we do not
need a factorization `B = A ⊠ H` itself but only its slope consequence
on partition intervals. This permits tensoring by spectators on the right
without reordering factors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR Filter
open scoped RealInnerProductSpace Topology

variable {T : Tower} {W : Coh}

/-- Pure reference case. Cofinal collection of bases with exact slope-shift
effect on full calls, for free twists. -/
def Pure (F : Pen T W.C) (u : Finset ℕ) (Q : HMat ℕ) : Prop :=
  ∀ ⦃b⦄, b ∈ F.dom → ∃ b' ∈ F.dom, b ≤ b' ∧
    ∀ ⦃x : HMat ℕ⦄, x.Width u → ∀ s,
      (W.slope (F.obj (b'+x))).call s = (W.slope (F.obj b')).call (s - ⟪x, Q⟫)

/-- A raw phase partition. Ignore `P.p`. -/
structure RawGood {d : ℕ} (M : Marks d) (B : Pen T W.C)
    (ta tw : ℚ) (Q : HMat ℕ) (ν ε : ℝ) (P : Partition W) : Prop where
  chain : Chain B P.p' P.n
  lex (k : ℕ) : Lex B (P.p' k)
  lower : ∀ k < P.n, ν ≤ ‖quat (P.q k)‖ ^ 2

  dispersion {a w : Fin d → ℚ} : (∀ i, ta < a i) → (∀ i, tw < w i) →
    ∀ i, ∀ k < P.n, ∀ {x : HMat ℕ}, x.Width M.free → ∀ t : ℚ, 0 ≤ t →
      cellDeg B P.p' k (M.diag a w + x + t • (err M i (P.q k)).sq) -
          cellDeg B P.p' k (M.diag a w + x) ≤
        (t : ℝ) * ε ^ 2 * cellLen P.p' k (M.diag a w)
  shift {a w : Fin d → ℚ} : (∀ i, ta < a i) → (∀ i, tw < w i) →
    ∀ k, ∀ ⦃l : HMat ℕ⦄, l.Width {M.vl} → ∀ ⦃x : HMat ℕ⦄, x.Width M.refs → ∀ s,
      call B (P.p' (k+1)) (P.p' k) s (M.diag a w + l + x) =
      call B (P.p' (k+1)) (P.p' k) (s + ⟪x, Q⟫) (M.diag a w + l)

/-- Fixed errors tending to zero. -/
def mesh (n : ℕ) : ℚ := ((n : ℚ) + 1)⁻¹

abbrev rate (n : ℕ) : ℝ := mesh n

variable {d : ℕ} (M : Marks d) (B : Pen T W.C)

structure RawSeq [W.Linear KB] (ta tw : ℚ) (Q : HMat ℕ) (ν : ℝ)
    (P : ℕ → Partition W) : Prop extends Ambient M B ta tw where
  entry (i j k) : Q (M.mu i j) (M.mu i k) = qb j * star (qb k)
  good (n) : RawGood M B ta tw Q ν (rate n) (P n)

structure EnergyOutput (ν : ℝ) (P : ℕ → Partition W) : Prop where
  powered : Powered B M.markers M.free
  energy : Amp.Energy M B ν
  vertical {X} : Lex B X → ∀ ⦃b⦄, b ∈ B.dom →
    Tendsto (fun n => ∑ k ∈ Finset.range (P n).n,
      ‖quat ((P n).q k)‖ ^ 2 * cellLen (cap (P n).p' X) k b) atTop
      (𝓝 (diff (B.cutDeg X) b (QMat.unitRow M.vl).sq))
  reference {X} : Lex B X → ∀ ⦃b⦄, b ∈ B.dom → ∀ i,
    diff (B.cutDeg X) b (QMat.unitRow (M.vr i)).sq = len (X b)

class EnergyService : Prop where
  of_pure {T : Tower} [T.Laws] {W : Coh}
      [W.Strict] [W.Metric] [W.TensorCompat] [W.Linear KB]
      {F : Pen T W.C} {m u t Q} :
    Mixed F m u t → Pure F u Q → Powered F m u
  of_seq {T : Tower} [T.Laws] {W : Coh}
      [W.Strict] [W.Metric] [W.TensorCompat] [W.Linear KB]
      {d : ℕ} {M : Marks d} {B : Pen T W.C} {ta tw Q ν P} :
    RawSeq M B ta tw Q ν P → EnergyOutput M B ν P

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
