module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Capture.CaptureCore

/-!
# Horizontal pieces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Capture

section

variable {C D : Ac} [Abel C] [Abel D] {A B : C}

def pushed (e : IsoA A B) (M : Sb A) : IsoA (e.hom.push M).obj M.obj :=
  (Mor.Monic.iso (Sb.incl_monic _) (M.incl_monic.seq e.hom_monic)
    (by rw [Sb.range_incl,Mor.range_seq,Sb.range_incl]))

variable {G : AF C D} (h : G.Exact) {Y : D} (e : IsoA (G A) Y) (M : Sb A)

def inFrame : IsoA (G.atSub e M).obj (G M.obj) :=
  (Sb.incl_monic _).iso ((h.map_monic M.incl_monic).seq e.hom_monic)
    (by rw [Sb.range_incl,Mor.range_seq]; rfl)
end

open ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H}
  {S : Arith}
  {P : PrimePlaces S} {r : ℝ} {a : Tape P r}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : a.Label G} {F : Filter (Profile G)}
  (c : Capture i t l F)

variable {X : H} {Y : S.C}

theorem neutral_at (e : IsoA (c.J X) Y) (M : Sb X) :
    NeutralObj (c.J.atSub e M).obj :=
  (c.uncharged _).of_iso (inFrame c.exactJ e M)

theorem rank_at (e : IsoA (c.J X) Y) (M : Sb X) :
    S.rk (c.J.atSub e M).obj = (len H).sb M :=
  (S.rk_iso (inFrame c.exactJ e M)).trans (c.rankJ _)


theorem largest_at [LengthComplete H] [S.Coherent] (e : IsoA (c.J X) Y)
    (Z : Sb Y) (hz : NeutralObj Z.obj) :
    ∃ U, ∀ V, V ≤ U ↔ c.J.atSub e V ≤ Z := by
  obtain ⟨U,h⟩ := c.largest (X := X) (e.inv.push Z)
    (hz.of_iso (pushed e.symm Z))
  exact ⟨U,fun V => by rw [h,AF.atSub,Mor.push_le_iff,e.pull_eq_push]⟩

theorem piece_rank {w} (hw : 0 < w) (M : Sb (t.T hw ⊗ₒ X)) :
    S.rk (c.piece hw M).obj = (len H).sb M := c.rank_at ..
end Capture
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
