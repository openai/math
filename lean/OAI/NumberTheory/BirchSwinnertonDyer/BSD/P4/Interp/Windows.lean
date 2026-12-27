module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.Bound
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Disk hypotheses at interpolation points

An analytic chart is encoded algebraically: a point with coordinates in the
ring of disk series, together with a frame there. We need charts above all
interpolation points of the given table and the reference (branch) table.
The cost parameter β controls radius, transition bounds (including
leading coefficients from below), and absorbs fixed costs at infinity
and denominators at finite places.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

variable {T : Tower} {n : ℕ+} {K : Type} [NormedField K]

structure Chart (T : Tower) (n : ℕ+) (σ : Ω →+* K) where
  radius : ℝ
  pos : 0 < radius
  pt : (T.X n).pt ((algebraMap K (DiskSeries K radius)).comp σ)
  frame : ((T.line n).fiber pt).Frame
  coord_R : frame.coord ((T.liftSection n T.R).app pt) = 1

variable {σ : Ω →+* K}

namespace Chart

def series (c : Chart T n σ) (u : T.L.Section) : DiskSeries K c.radius :=
  c.frame.coord ((T.liftSection n u).app c.pt)

def eval [CompleteSpace K] (c : Chart T n σ) (z : K) (hz : ‖z‖ < c.radius) :
    (T.X n).pt σ :=
  (T.X n).map (DiskSeries.eval z hz)
    (by rw [← RingHom.comp_assoc, AlgHom.comp_algebraMap]; rfl) c.pt

end Chart

namespace DivTable

variable [CompleteSpace K] {U : DivTable T}

/-- A chart at a point in table U, with cross-bound wrt table V. -/
structure GoodChart (c : Chart T n σ) (a : U.Index n) (V : DivTable T) (β : ℝ) : Prop where
  center : c.eval 0 (by simpa using c.pos) = (T.X n).map σ rfl a.pt
  radius : Real.exp (-β) ≤ c.radius
  lower : Real.exp (-β) ≤ ‖(c.series U.U).val.coeff a.mult‖
  upper : DiskSeries.Bound (c.series U.U).val (Real.exp (-β)) (Real.exp β)
  cross : DiskSeries.Bound (c.series V.U).val (Real.exp (-β)) (Real.exp β)

/-- Table multiplicities at most M. -/
def Capped (U : DivTable T) (M : ℕ) : Prop := ∀ i, U.mult i ≤ M

/-- Local interpolation input for table U relative to reference S. -/
structure Windows (U S : DivTable T) (n : ℕ+) (σ : Ω →+* K) (M : ℕ) (β : ℝ) : Prop where
  nonneg : 0 ≤ β
  arch : ¬ IsUltrametricDist K → 1 ≤ β
  denom (i : ℕ) : 0 < i → i ≤ M → Real.exp (-β) ≤ ‖(i : K)‖
  cap : U.Capped M
  ref_cap : S.Capped M
  chart (a : U.Index n) : ∃ c : Chart T n σ, GoodChart c a S β
  ref_chart (b : S.Index n) : ∃ c : Chart T n σ, GoodChart c b U β

/-- An additional collision input: another point is visited in this chart,
at parameter of norm at most exp(-H). -/
def Close (S : DivTable T) (σ : Ω →+* K) (a : U.Index n) (p : (T.X n).pts Ω)
    (β H : ℝ) : Prop :=
  ∃ c : Chart T n σ, GoodChart c a S β ∧
    ∃ (z : K) (hz : ‖z‖ < c.radius),
      ‖z‖ ≤ Real.exp (-H) ∧ c.eval z hz = (T.X n).map σ rfl p

variable {c : Chart T n σ} {a : U.Index n} {S : DivTable T} {β β' : ℝ}

lemma GoodChart.mono (h : GoodChart c a S β) (hb : β ≤ β') : GoodChart c a S β' := by
  have hs := Real.exp_le_exp.mpr (neg_le_neg hb)
  exact ⟨h.center, hs.trans h.radius, hs.trans h.lower,
    (h.upper.mono hs).of_le (Real.exp_le_exp.mpr hb),
    (h.cross.mono hs).of_le (Real.exp_le_exp.mpr hb)⟩

lemma Windows.mono {M : ℕ} (h : U.Windows S n σ M β) (hb : β ≤ β') :
    U.Windows S n σ M β' :=
  ⟨h.nonneg.trans hb, fun hu => (h.arch hu).trans hb,
    fun i hi hi' => (Real.exp_le_exp.mpr (neg_le_neg hb)).trans (h.denom i hi hi'),
    h.cap, h.ref_cap, fun a => (h.chart a).imp fun _ h => h.mono hb,
    fun b => (h.ref_chart b).imp fun _ h => h.mono hb⟩

lemma Close.mono {p : (T.X n).pts Ω} {H H' : ℝ} (h : Close S σ a p β H)
    (hb : β ≤ β') (hH : H' ≤ H) : Close S σ a p β' H' := by
  obtain ⟨c,g,z,hz,hz',hzp⟩ := h
  exact ⟨c,g.mono hb,z,hz,hz'.trans (Real.exp_le_exp.mpr (neg_le_neg hH)),hzp⟩

end DivTable
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
