module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixed.FixedSigned
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperRaw
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SignedSource

/-!
# Raw coefficient input
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}

namespace Fixed

variable (S : Fixed K) (T : Point.Transfer (fun _ => S.E) uf.ultra s κ) (U : ℕ → Coef)

@[instance_reducible]
def raw : Raw S.P S.b T where
  M n := S.M (U n)
  X n := S.X (U n)
  c n := Real.log (Nat.card (U n))

lemma weighted_vol (U : Coef) (d) :
    ((S.signed U).weight d).vol = Real.log (Nat.card U) * Raw.vol S.P S.b d := by
  simp only [RR.Weight.vol, RR.Weight.coeff, RR.Weight.factors, Finset.notMem_empty,
    ↓reduceIte, Raw.vol]
  rfl

theorem raw_ok {c} (ok : ∀ V, (S.signed V).OK c) (fin : ∀ n, s n ≠ ⊤)
    (qp : QP' (fun n => (s n).toReal * Real.log (Nat.card (U n)))) : (S.raw T U).OK where
  pos := S.pos
  finite := fin
  nonneg n := (S.weight (U n)).nn
  qp := qp
  source n := (ok (U n)).source fun i => (S.pos i).le
  length n d hd := by
    change S.E.length ((S.signed (U n)).W d) = _
    rw [(ok _).length hd.1, weighted_vol]
    rfl

end Fixed
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
