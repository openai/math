module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit
public import Mathlib.Data.Matrix.Block

/-!
## Crystal wing

Optional extension of the BKF kit for P9 lower bound:
an over-kit and distinguished columns, representing an extension by Unit^t
and its crystalline lift.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

universe u

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Kit

variable (K : Kit p ι)

abbrev Pos := {k : ι // 0 < K.wt k}
abbrev Wide := ι ⊕ K.Pos

structure Wing where
  /-- Over-kit. -/
  over : Kit p K.Wide
  /-- A truncated crystalline lift in over-kit coordinates. -/
  table : ℤ → ℕ → Matrix K.Wide K.Pos (AQ p)
  /-- Denominator allowance. -/
  L : ℕ

namespace Wing

variable {K} (W : K.Wing)

abbrev cocycle (g : Gp p) : Matrix ι K.Pos ℤ_[p] := (W.over.ρ g).toBlocks₁₂

/-- De Rham reading target on each leg. -/
def mark : Matrix K.Wide K.Pos (AQ p) :=
  of fun row col => match row with
    | .inl i => if i = col.val then p ^ W.L else 0
    | .inr j => if j = col then 1 else 0

/-- Formal power series in the common frame at cutoff i>0, bounded with
cost d↦d/(p^i−1). Each truncation **exactly** matches low readings, avoiding limits in the scalar coefficients of readings. -/
structure Formal : Prop where
  proj {i} (a) : 0 < i → (W.table i a).submatrix Sum.inr id = 1
  growth {i} : 0 < i → ∃ C : ℕ, ∀ a, ∃ F : Matrix K.Wide K.Pos (AinfC p),
    (p : AQ p) ^ (C + a / (p ^ i.toNat - 1)) • W.table i a = F.map (incQ p)
  read {f i} (a) : 0 ≤ f → f < i →
    CongMat (W.over.leg f) (W.over.decode f i * W.table i a) W.mark
  thick {i a b} : 0 < i → a ≤ b →
    CongMat (incQ p (z p) ^ a) (W.table i b) (W.table i a)
  frequency {i j : ℤ} (a) : 0 < i → i ≤ j →
    CongMat (incQ p (z p) ^ a)
      ((W.over.up i j).map (incQ p) * W.table i a)
      (incQ p (jump p i j) ^ K.n • W.table j a)
  frob {i k} (a b) : 0 < i → 0 < i + k → z p ^ b ∣ phi p k (z p ^ a) →
    CongMat (incQ p (z p) ^ b) ((W.table i a).map (phiQ p k)) (W.table (i + k) b)

structure Sound : Prop extends W.Formal where
  under : K.Sound.{u}
  upper : W.over.Sound.{u}
  wt : W.over.wt = Sum.elim K.wt (fun _ => 0)
  n : W.over.n = K.n
  w : W.over.w = K.w
  ρ (g) : W.over.ρ g = fromBlocks (K.ρ g) (W.cocycle g) 0 1
  up {i j} : i ≤ j →
    ∃ b, W.over.up i j = fromBlocks (K.up i j) b 0 (jump p i j ^ K.n • 1)
  dn {i j} : i ≤ j →
    ∃ b, W.over.dn i j = fromBlocks (K.dn i j) b 0 (jump p i j ^ (K.w - K.n) • 1)
  decode {f : ℤ} {i : Cut} : ↑f < i →
    ∃ b, W.over.decode f i = fromBlocks (K.decode f i) b 0 1
  triangular : ∀ {R : Type u} [CommRing R] (T : Test p R), T.Sound →
    ∀ ⦃i L M⦄, K.Moves T i L → W.over.Moves T i M → ∃ b, M = fromBlocks L b 0 1
  compat : ∀ {R : Type u} [CommRing R] (T : Test p R), T.Sound →
    ∀ ⦃i⦄, T.Clean i → 0 < i → ∀ ⦃M⦄, W.over.Moves T i M →
    ∀ (c : R) (F : Matrix K.Wide K.Wide R), F.map T.loc = T.loc c • M →
    ∀ a b, T.Z ^ a ∣ T.Y ^ b →
      CongMat (valR p R T.Z ^ a)
        (F.map (valR p R) * (W.table i b).map T.yQ)
        (valR p R c • (W.table i a).map T.xQ)

end Wing
end Kit
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
