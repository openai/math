module

public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.Expand
public import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Defs
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Peel
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Repeat

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Sweep
open C09 Filter Topology

/-- Uniform-size expansion in spread slots. -/
def expand (a n : ℕ) {J K : Type} [Finite J] (D : HMat (J ⊕ K)) :
    HMat ((J × Fin n) ⊕ K) :=
  expandMat a Prod.fst D

/-- Fixed expansion step: shorten one leaf, deleting the larger leaves of its group.
The cost is `V` applied to the corresponding selected and reduced matrix. -/
def StepLE (V : Vol) (a n : ℕ) {J K : Type} [Finite J] [Finite K]
    (D : HMat (J ⊕ K)) (q : J) (r budget : ℝ) : Prop :=
  ∀ (i : Fin n) {L : Type} [Fintype L] (e : L ↪ (J × Fin n) ⊕ K) (l : L),
    e l = .inl (q,i) →
    (∀ x, x ∈ Set.range e ↔ ∀ j, x = .inl (q,j) → j ≤ i) →
    V ((expand a n D).select e - (length a r i / a) • HMat.diagId {l}) ≤ budget / n

/-- Sweep bounds. -/
structure Law (V : Vol) (a : ℕ) : Prop where
  /-- For shortening the leaf in a spread group:
  after eliminating all other spreads, the cost is asymptotically
  ≤ (eliminated multiplier) * (bill on residual) / n. -/
  eventually_step {J K : Type} [Fintype J] [Fintype K] {D : HMat (J ⊕ K)}
      {q : J} {r m c : ℝ} {b : QCol K} {C : HMat K}
      (hr : 0 < r) (h : Peel D q m c b C)
      {ι : Type} {u : Filter ι} {n : ι → ℕ} (hn : Tendsto n u atTop)
      {D' : ι → HMat (J ⊕ K)} (hD : Tendsto D' u (𝓝 D)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in u, StepLE V a (n t) (D' t) q r (m ^ a * bill V a r c b C + ε)

  /-- Bill vanishes if r covers residual diagonal. -/
  bill_zero {K : Type} [Fintype K] {r c : ℝ}
      (hc : 0 < c) (hr : c ≤ r) (b : QCol K) (C : HMat K) :
    bill V a r c b C = 0

  /-- Bill tends to zero in the presence of groups of repeated individuals,
  if r covers tested diagonal after eliminating collapsed individuals. -/
  bill_rep {J K : Type} [Fintype J] [Fintype K]
      {A : HMat J} {G : QMat J K} {C : HMat K} (h : (A.block G C).PosDef)
      {r : ℝ} (hr : 0 < r) (q : J) (hd : (C.schur G.adj A).diagonal q ≤ r) :
    Tendsto (fun n => bill V a r (A.diagonal q)
      (repMat K n * G.adj * QMat.unitCol q)
      (repDiag a n C)) atTop (𝓝 0)

  /-- Volume after repeating individuals. -/
  volume_rep {J : Type} [Fintype J] {D : HMat J} (h : D.PosDef) :
    Tendsto (fun n => V (repDiag a n D)) atTop (𝓝 (D.det ^ a))

  /-- Shortening for repeated individuals; arbitrary other leaves may be deleted. -/
  eventually_rep {J : Type} [Fintype J] {D : HMat J} (h : D.PosDef)
      {r : ℝ} (hr : 0 < r) (hd : ∀ q, D.diagonal q ≤ r)
      {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∀ (q : J) (i : Fin n) {L : Type} [Fintype L]
      (e : L ↪ J × Fin n) (l : L),
      e l = (q,i) →
      (∀ j, (q,j) ∈ Set.range e ↔ j ≤ i) →
      V ((repDiag a n D).select e - (length a r i / a) • HMat.diagId {l}) ≤ ε / n

end OAI.NumberTheory.BSD.RADCOM.C10.Sweep
