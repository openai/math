module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Probe
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tile

/-!
# Corner: unit tile synthesis

If a word transforms beams as prescribed on the unit bottom
tile, it can be amplified to work on all beams (with fresh
enough backup marker). The tile transport itself preserves beams.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

/-- Marker subdivided into unit-width tiles. -/
structure Board where
  i : ℕ
  n : ℕ
  total : aperture i = n

theorem Board.fresh {n : ℕ} (hn : 0 < n) (m : ℕ) : ∃ B : Board, m < B.i ∧ aperture B.i = n := by
  obtain ⟨i,h,e⟩ := exists_aperture (Nat.cast_pos.mpr hn) (m+1)
  rw [Rat.cast_natCast] at e
  exact ⟨⟨i,n,e⟩,h,e⟩

namespace Board
variable (B : Board)

private def tile : Tile := ⟨B.i,B.n,1,zero_lt_one,by rw [mul_one,B.total]⟩

theorem fits : FitsMark B.i 0 1 :=
  ⟨le_rfl,zero_le_one,(zero_add (1:ℝ)).trans_le B.tile.le_aperture⟩

open Filter Topology
variable {p : ℕ} [Fact p.Prime]
open ScriptWord

def amplify := B.tile.repeatOp (pen (p:=p))

theorem amplify_mem {s : Set ℕ} (i : B.i ∈ s) {a} (h : a ∈ uses p s) :
    B.amplify a ∈ uses p s := by
  unfold amplify Tile.repeatOp Tile.send Tile.e Tile.recv Tile.clip
  have k : B.tile.x ∈ s := i
  exact sum_mem fun _ _ => mul_mem (mul_mem (mul_mem (pen_mem k _) (pen_mem k _)) h)
    (mul_mem (pen_mem k _) (sub_mem (pen_mem k _) (pen_mem k _)))

theorem amplify_run (T : Probe p) (fresh : T.L.x ≠ B.i) {c d} {a}
    (bottom : ∀ u, T.Beam u →
      (∀ b, u b ∈ (T.W.P.cut B.i).low 1) →
      (∀ b, u b ∈ (T.W.P.cut B.i).band 0 (0+1)) →
      T.run a (u c) = u d)
    {s} (h : T.Beam s) :
    T.run (B.amplify a) (s c) = s d := by
  have hp : PenRel T.W.P.run := (Pens.laws_iff _).mp T.W.j.toPenLaws
  rw [amplify,Tile.map_repeatOp]
  simp only [T.pen]
  calc
    _ = (∑ i ∈ Finset.range B.tile.count, B.tile.clip T.W.P.run i) (s d) := by
      rw [Tile.repeatOp,LinearMap.sum_apply,LinearMap.sum_apply]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      let g := B.tile.recv T.W.P.run i
      have comm : T.W.Commutes T.L.x g :=
        (T.W.read fresh 1 1).mul (T.W.clip fresh (B.tile.lo i) (B.tile.hi i))
      have low (b) : g (s b) ∈ (T.W.P.cut B.i).low 1 := T.W.j.read_low B.i 1 1 _
      have k := bottom _ (h.map comm) low (fun b =>
        ⟨(T.W.j.cut _).bot_apply le_rfl _,by rw [zero_add]; exact low b⟩)
      rw [← B.tile.send_recv hp (Finset.mem_range.mp hi)]
      exact congrArg (fun v => B.tile.send T.W.P.run i v) k
    _ = _ := by rw [B.tile.sum_clip hp]; rfl

end Board

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner
