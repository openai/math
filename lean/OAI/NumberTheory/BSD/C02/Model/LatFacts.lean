module
public import OAI.NumberTheory.BSD.C02.Model.LatBasic

/-!
# Lattice displacement and length API
-/

public section

namespace OAI.NumberTheory.BSD.C02

open MeasureTheory Filter Set Topology

open Tower

noncomputable section

/-- Digit rate. -/
@[expose] def Tower.rate {K : NF} {v : K.Pl} (_ : Tower v)
    {s : Scale} (X : Coord s) (k : ℕ) : ℝ :=
  (X.lab (.digit v.1 k)).rate

class LatFacts : Prop where
  tendsto_dlen {K : NF} {v : K.Pl} {T : Tower v} {s} {X : Coord s} {k : ℕ}
      (U V : Lat T X k) :
    Tendsto (U.dlenSeq V) divF (𝓝 (U.dlen V))
  dlen_nonneg {K : NF} {v : K.Pl} {T : Tower v} {s} {X : Coord s} {k : ℕ}
      (U V : Lat T X k) : 0 ≤ U.dlen V
  dlen_zero_of_le {K : NF} {v : K.Pl} {T : Tower v} {s} {X : Coord s} {k : ℕ}
      {U V : Lat T X k} (h : U ≤ V) : U.dlen V = 0
  dlen_eq_inf {K : NF} {v : K.Pl} {T : Tower v} {s} {X : Coord s} {k : ℕ}
      (U V : Lat T X k) : U.dlen V = (U ⊓ V).col - U.col
  dlen_eq_sup {K : NF} {v : K.Pl} {T : Tower v} {s} {X : Coord s} {k : ℕ}
      (U V : Lat T X k) : U.dlen V = V.col - (U ⊔ V).col
  dlen_shift {K : NF} {v : K.Pl} {T : Tower v} {s} {X : Coord s} {k : ℕ}
      (U V : Lat T X k) (h : ℝ) :
    (U.shift h).dlen (V.shift h) = U.dlen V
  dlen_comap_le {K : NF} {v : K.Pl} {T : Tower v} {s} {X Y : Coord s} {k : ℕ}
      (U V : Lat T X k) (f : Tbl X Y ℤ) :
    (U.comap f).dlen (V.comap f) ≤ U.dlen V
  col_shift {K : NF} {v : K.Pl} {T : Tower v} {s} {X : Coord s} {k : ℕ}
      (U : Lat T X k) {h : ℝ} (hh : 0 ≤ h) :
    (U.shift h).col = U.col + h * T.rate X k
  continuous_dlen_shift {K : NF} {v : K.Pl} {T : Tower v} {s} {X : Coord s} {k : ℕ}
      (U V : Lat T X k) :
    Continuous (fun h => (U.shift h).dlen V)
  integrableOn_dlen_shift {K : NF} {v : K.Pl} {T : Tower v} {s} {X : Coord s} {k : ℕ}
      (U V : Lat T X k) :
    IntegrableOn (fun h => (U.shift h).dlen V) (Ioi 0)
  dsq_shift_left {K : NF} {v : K.Pl} {T : Tower v} {s} {X : Coord s} {k : ℕ}
      (U V : Lat T X k) {h : ℝ} (hh : 0 ≤ h) :
    (U.shift h).dsq V = U.dsq V + 2 * h * (U.col - V.col) + h^2 * T.rate X k

namespace Tower
namespace Lat

export LatFacts (tendsto_dlen dlen_nonneg dlen_zero_of_le dlen_eq_inf dlen_eq_sup
  dlen_shift dlen_comap_le col_shift continuous_dlen_shift integrableOn_dlen_shift
  dsq_shift_left)

variable {s : Scale} {K : NF} {v : K.Pl} {T : Tower v} {X : Coord s} {k : ℕ}
  (U V : T.Lat X k)

lemma dsq_comm : U.dsq V = V.dsq U := by
  simp only [dsq, add_comm]

variable [LatFacts]

lemma dlen_self : U.dlen U = 0 := dlen_zero_of_le le_rfl

lemma col_top : (⊤ : T.Lat X k).col = 0 := dlen_self _

lemma col_nonneg : 0 ≤ U.col := dlen_nonneg _ _

lemma col_anti : Antitone (col : T.Lat X k → ℝ) := by
  intro U V e
  have h := dlen_nonneg V U
  rwa [dlen_eq_inf, inf_eq_right.mpr e, sub_nonneg] at h

lemma col_modular : (U ⊓ V).col + (U ⊔ V).col = U.col + V.col := by
  linarith [U.dlen_eq_inf V, U.dlen_eq_sup V]

lemma col_comap_le {Y : Coord s} (f : Tbl X Y ℤ) :
    (U.comap f).col ≤ U.col := by
  rw [col, ← comap_top T k f]
  exact dlen_comap_le _ _ _

lemma dsq_self : U.dsq U = 0 := by
  have e (h : ℝ) : (U.shift h).dlen U = 0 := dlen_zero_of_le (U.shift_le h)
  simp [dsq, e]

lemma dsq_shift {h : ℝ} (hh : 0 ≤ h) :
    (U.shift h).dsq (V.shift h) = U.dsq V := by
  rw [dsq_shift_left _ _ hh, col_shift _ hh, dsq_comm U, dsq_shift_left _ _ hh,
    dsq_comm V]
  ring

end Lat

lemma col_anchor [LatFacts] {K : NF} {v : K.Pl} (T : Tower v)
    {s : Scale} (X : Coord s) (k : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (T.anchor X k h).col = h * T.rate X k := by
  rw [← shift_top, Lat.col_shift _ hh, Lat.col_top, zero_add]

end Tower
end
end OAI.NumberTheory.BSD.C02
