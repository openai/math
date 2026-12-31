module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Docket.DocketTotal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.MarkerPass.Verse

/-!
# Paying for a row of the marker pass
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open ED Scale Y

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {d J : Type} [Fintype J]
variable {χ : Chime K d} {X : TimeGroup K → Matrix J J ℝ}

namespace Docket

variable {E : Point} {T V : Type} [AddCommGroup T] [Module E.R T] [AddCommGroup V] [Module E.R V]
  {s : Board K (d → GaussRat) E T V} (B : Docket s J)

/-- The row movement varies little on each tooth about the value used. -/
structure Hum (X : TimeGroup K → Matrix J J ℝ) (i : J)
    (tag : B.Tooth → J → ℝ) (q : ℕ) (D : ℝ) : Prop where
  q_ge : (2:ℝ) ≤ q
  q_size : (Fintype.card J : ℝ) ≤ q
  digits : (q:ℝ) ^ Trial.digits J ≤ D
  good (t) : (B.trial t).Good q D (tag t)
  reads (t j z) (hz : 0 < B.e t z) : |X z i j - tag t j| ≤ 1 / (2*D)

namespace Hum

variable {B} {i : J} {tag : B.Tooth → J → ℝ} {q : ℕ} {D : ℝ}
    (h : B.Hum X i tag q D)
include h

lemma one_le : 1 ≤ D :=
  (one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans h.q_ge)).trans h.digits

lemma root (t) : |((B.trial t).root : ℝ) - D * 1| ≤ D / q := by
  rw [mul_one]; exact (h.good t).root_err h.q_ge (zero_lt_one.trans_le h.one_le)

lemma leaf (t j) : |((B.trial t).leaf j : ℝ) - D * tag t j| ≤ D / q :=
  (h.good t).leaf_err h.q_ge (zero_lt_one.trans_le h.one_le) j

lemma tune [Fintype d] (pass : MarkerPass χ X B.leaf)
    (wt : ∀ v, s.wt v = χ.wt (GaussRat.toComplex ∘ v))
    (pair : ∀ v w, s.pair v w = χ.pair (GaussRat.toComplex ∘ v) (GaussRat.toComplex ∘ w))
    (marker : B.p = B.leaf i) (amp : B.a = q^4) :
    B.Tune q D where
  root := by rw [marker,wt,pass.wt]
  leaf j := by rw [wt,pass.wt]
  q_ge := h.q_ge
  d_ge := h.one_le
  a_pos := by
    have : 0 < q := by exact_mod_cast (by linarith [h.q_ge] : (0:ℝ) < q)
    rw [amp]; positivity
  good t := ⟨_,h.good t⟩
  pair t z hz := by
    rw [pair,marker,pass.pair,amp,Nat.cast_pow]
    exact (h.good t).price h.q_ge h.q_size _ (fun j => h.reads t j z hz)

end Hum

end Docket

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
