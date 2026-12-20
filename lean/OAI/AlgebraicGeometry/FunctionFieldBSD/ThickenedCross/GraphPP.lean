module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.SlotRel
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.SlotPP
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.MerSplit
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.WarpSplit
import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MerTensor

/-! Defect of corner relations = geometric graph h¹. -/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open _root_.AlgebraicGeometry BFlag Surf Panel

variable {k J ι : Type} [Field k] [IsAlgClosed k] [Fintype ι] [DecidableEq ι]
  [ExpansionLaw] {d n q : ℕ} (B : Board k d q) (G : Warp J q)

lemma mer_act (j : J) {E : (B.D n).TB ι} {z} (hz : z ∈ B.mer E) :
    (fun i => G.act j (z i)) ∈ B.mer (E.pull (B.warpD G n j)) := by
  let : NeZero q := ⟨G.pos.ne'⟩
  cases h : G.twist j
  · simpa [warpD, Warp.act, h]
  · simpa [warpD, Warp.act, h] using
      B.mer_tilt B.Q B.Q_over (Nat.le_mul_of_pos_left n G.pos) hz

variable [Fintype J] [DecidableEq J]

lemma mer_graph {E : J → (B.D n).TB ι} {z : J → ι → _} (hz : ∀ j, z j ∈ B.mer (E j)) :
    G.graph z ∈ B.mer (B.graphBundle G E) :=
  B.mer_tprod fun j => B.mer_act G j (hz j)

lemma law (E : J → (B.D n).TB ι) :
    G.Law (B.merLine n 1) (fun j => B.mer (E j)) (fun j => B.mer (E j).dual)
      (B.mer (B.graphBundle G E)) (B.mer (B.graphBundle G E).dual) where
  pair _ := B.dualPair _
  pair' := B.dualPair _
  graph _ := B.mer_graph G
  dual _ := by rw [dual_graphBundle]; exact B.mer_graph G

theorem graph_defect [PrincipalLaw]
    {E : J → (B.D n).TB ι} (e : ∀ j, (E j).Neutral)
    {T : ℕ} {K C : ℤ} (hs : ∀ j, B.HasSplit C (B.more T (E j)))
    (hr : ScalarBounds (B.merLine n 1) K)
    {b w : ℕ} {m : ι → ℤ} (hm : Margins b m)
    (hb : G.threshold K C ≤ b)
    (hw : Fits (G.merge m) n w) :
    G.defect (fun j => B.slot T m w (E j)) =
      B.nh (B.graphBundle G (fun j => B.more T (E j))) 1 := by
  have h0 (i) : 0 ≤ m i := (Int.natCast_nonneg _).trans (hm i).1
  obtain ⟨span,interp⟩ := (B.law G _).at_threshold hs hr hb hm
  rw [Warp.defect, B.slot_rel G _ T h0, span]
  rw [nh, ← B.slot_defect
      (B.neutral_graphBundle G (fun j => (e j).twist _)) hw interp]
  rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
