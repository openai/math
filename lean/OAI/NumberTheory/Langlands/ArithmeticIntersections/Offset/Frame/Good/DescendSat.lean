module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Frame
public import OAI.NumberTheory.Langlands.Mor.SatMono
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.SaturationCriterion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.AFExact

/-!
# Descent preserves saturation
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset

open scoped Ac
open Arith

variable {R : Arith}

namespace Frame

open Filter

variable {X Y Z : Frame R} {v : Bool → R.Place}
  {f f' : X.Fam Y} {g g' : Mor X.V.obj Y.V.obj}

theorem Good.satMono (h : X.Good v) (k : Y.Good v)
    (hf : X.Maps Y f g) (hs : ∀ᶠ a in atTop, (f a).SatMono) : g.SatMono := by
  obtain ⟨a, hx, hy, he, ha⟩ := (h.leg.and (k.leg.and (Eventually.and hf hs))).exists
  have hc := (R.exact.map_monic ha.monic).seq (hy false).generic.monic
  rw [← AF.map_seq, ← he, AF.map_seq] at hc
  have hm : (R.η.map g).Monic := by
    obtain ⟨j, hj, hj'⟩ := (hx false).generic
    have hm := (Mor.IsIso.monic ⟨_, hj', hj⟩).seq hc
    rwa [← Mor.seq_assoc, hj', Mor.aid_seq] at hm
  apply satMono_criterion hm
  rintro Z _ i j rfl hi hj
  have := ha.bundle
  have hsharp b : (v b).Sharp i := by
    have hgen := (hx b).generic.seq hi
    rw [← AF.map_seq] at hgen
    have hle := (v b).tailLE_mono (hy b).generic hgen hj (f a).exact_range
      (by rw [Mor.seq_assoc, he])
    exact ((hle.sharp (hy b)).factors (hx b).generic hi).2
  exact (hsharp false).isIso (hsharp true) h.cp

end Frame

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset
