module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Letterbox
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Quartet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Master
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Album


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open _root_.CategoryTheory CategoryTheory SharedCat
variable {I K : Type} [Fintype I] [Fintype K] {z : Ribbon}
variable {C : Type} [SmallCategory C] [Abelian C] [LengthInf C]
variable {m : Medium C} (s : Master z I K m)

universe u v

structure Playlist where
  P : Presentation (Coord I K)
  score : Signal z P
  transfer {D} {A : Type u} {L : Type v} [Ring A] [Lattice L] [OrderBot L]
    (M : Model P D A L) : (score.dial M).Meets ∧ (score.dial M).Mirrors s.dial
  silence (j) : s.tick j 0 = 1 →
    P.Relates {j} (MvPolynomial.X (score.signal j 0)) 1
  val : ℕ → P.Letter → s.A
  val_signal {N} : 0 < N → ∀ j p, val N (score.signal j p) = s.tick j p
  bounds {N} : 0 < N → ∀ v, s.board.Bounds (val N v) (P.shift v)
  rel {N} : 0 < N → ∀ e, MvPolynomial.aeval (val N) (P.rel e) = 0
  batch : Letterbox P score.soft s.step val

theorem Master.playlist : Nonempty (Playlist.{u,v} s) := by
  exact ⟨s.script, s.signal, fun M => s.playback M, s.silence, s.value,
    s.value_signal, s.value_bounds, s.value_rel, s.value_batch⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
