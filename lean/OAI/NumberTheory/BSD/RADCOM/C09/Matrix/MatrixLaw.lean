module
public import OAI.NumberTheory.BSD.RADCOM.C09.Center.CenterLaw
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.Expand
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.SpreadVol

/-!
# Matrix volume laws

Interfaces for repeated and spread indices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Quaternion Topology Classical

namespace Sky

variable {G : QGroup} {a : ℕ}

/-- Late volume laws: repeated and spread indices. -/
class MatrixLaw (S : Sky G a) : Prop extends CenterLaw S where
  /-- Repeat the spread indices exactly `a` times each. -/
  center_repeat {J K L : Type} [Finite J] [Finite K] [Finite L]
      (B : Edges K Packet) (D : HMat (J ⊕ K))
      (f : L → J) (hf : ∀ j, fiberSize f j = a) :
    S.center (Edges.block 0 B 0) (D.select (Sum.map f id)) =
      (a.factorial : ℝ) ^ Nat.card J * S.spreadVol B D
  /-- Spread by any number of leaves at each index.
  The limit requires large fibers, except that an index isolated and unit
  in the limiting matrix incurs no such requirement. -/
  center_expand {J K : Type} [Finite J] [Finite K]
      (D : HMat (J ⊕ K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, ∀ᶠ D' in 𝓝 D, ∀ (B : Edges K Packet)
      {L : Type} [Finite L] (f : L → J)
      (_ : ∀ j, (∀ i, (D-1) (.inl j) i = 0) ∨ m ≤ fiberSize f j),
      dist (S.center (Edges.block 0 B 0) (expandMat a f D')) (S.spreadVol B D) < ε
  continuous_spreadVol {J K : Type} [Finite J] [Finite K]
      (B : Edges K Packet) :
    Continuous (S.spreadVol (J := J) B)
  spreadVol_mono {J K : Type} [Finite J] [Finite K]
      (B : Edges K Packet) :
    Monotone (S.spreadVol (J := J) B)
  spreadVol_reindex {J K J' K' : Type} [Finite J] [Finite K] [Finite J'] [Finite K']
      (B : Edges K Packet) (D : HMat (J ⊕ K))
      (f : J' ≃ J) (g : K' ≃ K) :
    S.spreadVol (B.submatrix g) (D.select (Sum.map f g)) = S.spreadVol B D
  spreadVol_elim {I J K : Type} [Finite I] [Finite J] [Finite K]
      (B : Edges K Packet) (A : HMat I) (X : QMat I (J ⊕ K)) (D : HMat (J ⊕ K)) :
    S.spreadVol B ((A.block X D).select (Equiv.sumAssoc I J K)) =
      A.detP ^ a * S.spreadVol B (A.schur X D)
  spreadVol_no_spread {J K : Type} [IsEmpty J] [Finite K]
      (B : Edges K Packet) (D : HMat (J ⊕ K)) :
    S.spreadVol B D = S.center B D.lr
  spreadVol_all_spread {J K : Type} [Finite J] [IsEmpty K]
      (B : Edges K Packet) (D : HMat (J ⊕ K)) :
    S.spreadVol B D = D.ul.detP ^ a

export MatrixLaw (center_repeat center_expand continuous_spreadVol spreadVol_mono
  spreadVol_reindex spreadVol_elim spreadVol_no_spread spreadVol_all_spread)

variable (S : Sky G a) [S.MatrixLaw] {J K : Type} [Finite J] [Finite K]
variable {α : Type*} {l : Filter α}

theorem tendsto_center_expand {D : α → HMat (J ⊕ K)} {D₀ : HMat (J ⊕ K)}
    (B : Edges K Packet) (hD : Tendsto D l (𝓝 D₀))
    {L : α → Type} [∀ n, Finite (L n)] (f : ∀ n, L n → J)
    (hf : ∀ j, (∀ i, (D₀-1) (.inl j) i = 0) ∨ Tendsto (fun n => fiberSize (f n) j) l atTop) :
    Tendsto (fun n => S.center (Edges.block 0 B 0) (expandMat a (f n) (D n))) l
      (𝓝 (S.spreadVol B D₀)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := S.center_expand D₀ hε
  have h : ∀ᶠ n in l, ∀ j, (∀ i, (D₀-1) (.inl j) i = 0) ∨ m ≤ fiberSize (f n) j := by
    refine eventually_all.mpr fun j => ?_
    rcases hf j with h|h
    · exact Eventually.of_forall (fun _ => .inl h)
    · exact (h.eventually (eventually_ge_atTop m)).mono (fun _ => Or.inr)
  filter_upwards [hD.eventually hm, h] with n hn hn' using hn B (f n) hn'

theorem tendsto_center_expand_fst {D : α → HMat (J ⊕ K)} {D₀ : HMat (J ⊕ K)}
    (B : Edges K Packet) (hD : Tendsto D l (𝓝 D₀))
    {m : α → ℕ} (hm : Tendsto m l atTop) :
    Tendsto (fun n => S.center (Edges.block 0 B 0)
      (expandMat a (Prod.fst : J × Fin (m n) → J) (D n))) l (𝓝 (S.spreadVol B D₀)) :=
  S.tendsto_center_expand B hD (fun _ => Prod.fst) (fun _ => .inr (by simpa))

/-- Late volume laws (and earlier laws) from raw laws. -/
class MatrixService : Prop where
  proveMatrix {G : QGroup} {a : ℕ} (S : Sky G a) [S.Laws] : S.MatrixLaw

end Sky

end OAI.NumberTheory.BSD.RADCOM.C09
