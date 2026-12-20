module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Warps
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.WarpSpan
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Spec

/-!
# Graph relations and normalized defect

Translate the two separate graph definitions from detection to uniform
Warp ones.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Warp

open Detection Module

variable {k S J ι : Type} [Field k] [Fintype J] {q n w : ℕ}
local notation "C" => Band k S n w

def rel (G : Warp J q) (L : J → Slot k C ι) :
    Submodule k ((J → ι) → C) :=
  G.bandSpan (fun j => (L j).Hplus) ⊔ G.bandSpan (fun j => (L j).V)

def defect (G : Warp J q) [DecidableEq J] [Fintype ι] (L : J → Slot k C ι) : ℝ :=
  (finrank k (((J → ι) → C) ⧸ G.rel L) : ℝ) / Fintype.card (J → ι)

section Pair

def pairReindex : (ι × ι → C) ≃ₗ[k] ((Bool → ι) → C) :=
  LinearEquiv.funCongrLeft _ _ (Equiv.boolArrowEquivProd _)

lemma pairReindex_apply (z : ι × ι → C) (a : Bool → ι) :
    pairReindex z a = z (a false, a true) := rfl

lemma pairReindex_smul (c : C) (z : ι × ι → C) :
    pairReindex (c • z) = c • pairReindex z := rfl

variable (hq : 0 < q)

lemma pairReindex_pair (z : Bool → ι → C) :
    pairReindex (Detection.pair (z false) (z true)) = (pair hq).bandGraph z := by
  funext a
  simp [pairReindex_apply, Detection.pair, bandGraph, bandAct, mul_comm]

lemma map_pairSpan (U : Bool → Submodule k (ι → C)) :
    (pairSpan (U false) (U true)).map pairReindex.toLinearMap =
      (pair hq).bandSpan U := by
  rw [pairSpan, Submodule.map_span, bandSpan]
  congr 1
  ext
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨fun b => cond b y x, ?_, ?_⟩
    · rintro (_ | _)
      · exact hx
      · exact hy
    · rw [← pairReindex_pair]
      rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨_, hz false, _, hz true, rfl⟩, pairReindex_pair hq z⟩

lemma map_pairRel (L : Bool → Slot k C ι) :
    (pairRel (L false) (L true)).map pairReindex.toLinearMap = (pair hq).rel L := by
  rw [rel, ← map_pairSpan, ← map_pairSpan, pairRel, Submodule.map_sup]

lemma pair_defect [Fintype ι] (L : Slots k C q ι) (i : Pos q) :
    pairDefect (L 0) (L i) = (pair hq).defect (fun j => L (pairSel i j)) := by
  have e : finrank k ((ι × ι → C) ⧸ pairRel (L 0) (L i)) = finrank k
      (((Bool → ι) → C) ⧸ (pair hq).rel (fun j => L (pairSel i j))) :=
    (Submodule.Quotient.equiv _ _ _ (map_pairRel hq (fun j => L (pairSel i j)))).finrank_eq
  simp [pairDefect, defect, e]

end Pair

section Full

variable (hq : 0 < q) (s : Stage k (Band k S n w) q)
variable (h : s.F = letI : NeZero q := ⟨hq.ne'⟩
          Jet.bandInflate q (Nat.le_mul_of_pos_left _ hq) (Nat.le_mul_of_pos_left _ hq))
include h

lemma full_bandAct (i : Pos q) : (full hq).bandAct i = s.act i := by
  simp [bandAct, Stage.act, h]

lemma full_bandGraph : ((full hq).bandGraph : (Pos q → ι → C) → _) = s.graph := by
  funext x a
  simp [bandGraph, Stage.graph, full_bandAct hq s h]

lemma full_rel (L : Slots k C q ι) : (full hq).rel L = s.graphRel L := by
  simp only [rel, Stage.graphRel, bandSpan, Stage.graphSpan, full_bandGraph hq s h]

lemma full_defect [Fintype ι] (L : Slots k C q ι) :
    s.graphDefect L = (full hq).defect L := by
  rw [Stage.graphDefect, defect, full_rel hq s h]
  simp [Pos]

end Full

end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Warp
