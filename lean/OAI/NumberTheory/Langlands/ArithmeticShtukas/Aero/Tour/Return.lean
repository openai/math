module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Tour
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Clear
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Building wave itineraries
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Filter Topology Telemetry

variable {q p : Pole g K} {I : Type} {U : UFrame I}

namespace Tour

def make (a : I → Pilot q p) : Tour q p I :=
  ⟨fun i => (a i).s.l, fun i => (a i).s.k, fun i => (a i).clear⟩

lemma pilot_make (a : I → Pilot q p) : (make a).pilot = a := by
  funext i
  simp only [pilot, make, Wave.x, Wave.y, Lander.turns, Function.comp_def, Stage.pack_last]

variable {w : Tour q p I} (h : w.Returns U)

include h in
lemma gap :
    Tendsto (w.x.lag - w.y.lag) U.f (𝓝 0) :=
  lag_gap q p (s := fun i => (w.pilot i).s) h

private lemma park_ok {k : I → g.d.High → ℤ}
    (hk : Extreme.Rising U.f
      (fun i => k i ∘ (Stage.last g.N_pos).pack)) :
    (⟨q.d,k⟩ : Lander g K (Stage.last g.N_pos) I).OK U := by
  refine ⟨⟨q.good, hk.high, hk.eventually_mono, .of_forall fun i => q.fixes _⟩, ?_⟩
  simp only [Function.comp_def, Stage.pack_last] at hk
  exact hk.escapes

private lemma time_z (d : Donor K) (n : ℤ) :
    (d.F.1 ^ n).toAdd = n * Real.log d.p := by
  rw [toAdd_zpow, zsmul_eq_mul, d.time]

include h

lemma close : Tendsto (fun i => w.x.motion i * (w.y.motion i)⁻¹) U.f (𝓝 1) := by
  simp only [Returns, pilot, Wave.x, Wave.y, Lander.turns, Function.comp_def, Stage.pack_last] at h
  apply tendsto_pi_nhds.mpr
  intro j
  rw [Prod.tendsto_iff]
  constructor
  · change Tendsto (fun i => (q.d.F.1 ^ (w.turnL i j)).toAdd +
      -(p.d.F.1 ^ (w.turnR i j)).toAdd) _ (𝓝 0)
    simpa only [time_z, Extreme.Station.δ, Extreme.Station.time, ← sub_eq_add_neg,
      neg_sub, neg_zero] using (h.gap j).neg
  · have e := ((h.l.echo j).power q.d.F.2).mul ((h.k.echo j).power p.d.F.2).inv
    rw [mul_inv_cancel] at e
    exact e

lemma good {b : Spark g} (v : ∀ i, (w.pilot i).Valid b) : w.Good U b := by
  have ne := (v U.nonempty.some).distinct
  have hx : w.x.OK U := park_ok (k := w.turnL) (q := q) h.l
  have hy : w.y.OK U := park_ok (k := w.turnR) (q := p) h.k
  have rx i : w.x.Room i (w.v i) := ⟨(v i).left.fresh.distinct, (v i).left.room⟩
  have ry i : w.y.Room i (w.v i) := ⟨(v i).right.fresh.distinct, (v i).right.room⟩
  have eq : g.d.highOnly (0 : g.d.High → ℝ) = 0 := by funext j; cases j <;> rfl
  have ok : ∀ᶠ i in U.f, (w.v i).OK := .of_forall fun i => (v i).vista
  refine ⟨⟨?_, ?_, close h, fun i => (v i).host⟩, fun i => (v i).fits, h, v⟩
  · refine ⟨⟨hx, hy, p.split, ne, 0, fun _ => le_rfl, monotone_const, fun _ => ?_, eq.symm ▸ gap h⟩,
      ok, .of_forall rx, .of_forall ry, 0, ?_⟩
    · rw [Pi.zero_apply, add_zero]
      exact Lists.half_le_log p.d.p.property.one_lt
    · simp [Wave.v]
  · refine ⟨⟨hy, hx, q.split, ne.symm, 0, fun _ => le_rfl, monotone_const, fun _ => ?_, ?_⟩,
      ok, .of_forall ry, .of_forall rx, 0, gap h⟩
    · rw [Pi.zero_apply, add_zero]
      exact Lists.half_le_log q.d.p.property.one_lt
    · simpa [eq] using! (gap h).neg

end Tour
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
