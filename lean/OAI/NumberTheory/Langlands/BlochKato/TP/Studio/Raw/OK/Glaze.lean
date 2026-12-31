module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tone
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pay
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperTransfer

/-!
# Raising guards to a batch
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw

open scoped ENNReal
open Filter Scale
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}

variable {U : Raw P b T} {I : ℕ → Type} {a r c : HD I K}

lemma OK.cast (h : U.OK) (I : ℕ → Type) :
    (P.hbar I b).Cast U.w (U.F I) (Lens.eta ..) :=
  (U.dye I).cast h.w_source

lemma OK.reveals (h : U.OK) (I : ℕ → Type) :
    (U.F I).Reveals (hyperScore I K) ((P.hbar I b).sat U.w) (U.F I).A.id :=
  (U.dye I).reveals h.w_source.toSeed

lemma OK.loupe (h : U.OK) (I : ℕ → Type) : (U.F I).Loupe := (h.reveals I).loupe

lemma OK.tone (h : U.OK)
    (ht : ∀ᶠ n in uf.f, ∀ i,
      (P.bar b).Tone (U.X n) (reps a n i) (reps r n i) (reps c n i)) :
    (P.hbar I b).Tone U.w a r c := by
  intro d wd
  have A := ((draw d).add (draw c)).sub (draw a)
  have B := ((draw d).add (draw c)).sub (draw r)
  rw [h.sat_w d, h.sat_w_eq _ _ A, h.sat_w_eq _ _ B]
  rw [← T.lane_sup]
  refine T.lane_mono ?_
  filter_upwards [ht,(A.sub (draw r)).hot wd] with n ht w i
  exact ht i _ (w i)

lemma OK.guard (h : U.OK) (al : ∀ n, (U.base n).Alit (P.bed b))
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (ae : ∀ᶠ n in uf.f, ∀ i,
      (U.base n).Monic {reps a n i} (reps r n i) ∧
      (U.base n).Guard {reps a n i, reps r n i} (reps c n i)) :
    (U.F I).Guard {a,r} c := by
  refine (U.dye I).guard h.w_source.toSeed ha hr hc (h.tone ?_)
  filter_upwards [(draw_zero.le (draw a)).mp ha,ae] with n ha ae i
  exact (P.dye_paint b _).tone (h.source n).toSeed (al n) (ha i) (ae i).1 (ae i).2

lemma OK.monic (h : U.OK) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (ae : ∀ᶠ n in uf.f, ∀ i, (U.base n).Monic {reps a n i} (reps r n i)) :
    (U.F I).Monic {a} r := by
  refine ((U.dye I).monic h.w_source.toSeed ha hr).mpr (h.meet ?_)
  filter_upwards [(draw_zero.le (draw a)).mp ha,(draw_zero.le (draw r)).mp hr,ae] with n ha hr ae i
  exact ((P.dye_paint b _).monic (h.source n).toSeed (ha i) (hr i)).mp (ae i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw
