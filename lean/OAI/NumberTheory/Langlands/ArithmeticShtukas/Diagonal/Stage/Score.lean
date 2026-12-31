module

public import OAI.NumberTheory.Langlands.DiagonalStage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Motif

/-!
# The canonical stage

Specification on a stage realizing a motif. Fractions means in
particular that embeddings into any voice extend uniquely; see
`Score.ScoreVoice`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage

open scoped Ac Topology
open Filter

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
variable (s : Stage σ S) (M : Motif σ S)

abbrev Line (X Y : s.D.N) := ∀ i, M.Word (s.atAngle i X) (s.atAngle i Y)

structure Score where
  play (X Y : s.D.N) : s.Line M X Y → s.D.W.Mat X Y
  map {X Y : s.D.N} (f : Mor X Y) :
    play X Y (fun i => M.map ((s.atAngle i).map f)) = s.D.W.wire.map f
  seq (X Y Z : s.D.N) (f : s.Line M X Y) (g : s.Line M Y Z) :
    play X Z (fun i => M.seq (f i) (g i)) = play X Y f ≫ₐ play Y Z g
  add (X Y : s.D.N) (f g : s.Line M X Y) :
    play X Y (fun i => M.add (f i) (g i)) = play X Y f + play X Y g
  wr (X Y : s.D.N) (f : s.Line M X Y) (Z : s.D.N) :
    play (X ⊗ₒ Z) (Y ⊗ₒ Z) (fun i => M.wr (f i) (s.atAngle i Z)) =
      s.D.R.active.wr (play X Y f) Z
  crk (X Y : s.D.N) (f : s.Line M X Y) (d : ℝ) :
    Tendsto (fun i => M.cost (f i) d) s.U.f (𝓝 (s.D.W.crk d (play X Y f)))
  move (X Y : s.D.N) (f : s.Line M X Y) (m : s.I → S.Move) :
    play X Y (fun i => M.move (m i) (f i)) =
      s.D.R.stored.move (s.U.cls m) (play X Y f)
  fraction (X Y : s.D.N) (f : s.D.W.Mat X Y) :
    ∃ a b, (play X X a).IsIso ∧ play X X a ≫ₐ f = play X Y b

namespace Score

variable {s M} (p : s.Score M)

def fixed {X Y} (f : M.Word X Y) : s.D.W.Mat (s.root X) (s.root Y) :=
  p.play (s.root X) (s.root Y) fun _ => f

/-- The horizontal-lift voice of fixed words. -/
def base : M.Voice s.D s.root where
  play := p.fixed
  mass := s.rank_root
  cost {X Y} f d := tendsto_nhds_unique
    (p.crk (s.root X) (s.root Y) (fun _ => f) d) tendsto_const_nhds
  map f := p.map (s.root.map f)
  seq {X Y Z} f g := p.seq (s.root X) (s.root Y) (s.root Z) _ _
  add {X Y} f g := p.add (s.root X) (s.root Y) _ _
  wr {X Y} f Z := by
    change _ = s.D.W.wire.map (aid _) ≫ₐ _ ≫ₐ s.D.W.wire.map (aid _)
    rw [AF.map_aid,AF.map_aid,Mor.aid_seq,Mor.seq_aid]
    exact p.wr (s.root X) (s.root Y) _ (s.root Z)

theorem base_move (m : S.Move) :
    p.base.Move m (s.U.cls fun _ => m) :=
  fun X Y f => p.move (s.root X) (s.root Y) (fun _ => f) _

end Score
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage
