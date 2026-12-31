module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Mesh.Pin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.API
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Prototype
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirCool
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Calibration

/-! Splitting to attach resolution cells (P5 after vert:rules).
Cool/Hot give rank/thickness bounds on coefficient cohomology.
Use the short-window splitting enabled by widening; choose prototype from those bounds. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Mesh

open DG Filter Reservoir _root_.CategoryTheory

variable {I : Type} {U : UFrame I} {P : I → Cloud} {w : Width}
  [U.CI] [Serre.Available.{0}] [∀ i, QLinear (P i).C] [Db.Law] [BUP.Law] [Brew]

/-- Here `ask d x` is the antecedent (a fixed level of tightness at
depth d in an earlier effective station). -/
lemma catch_pin {μ : Mesh} (t : μ.Thin) {v : Width} (gap : v < w)
    {X : Type} (read : X → (Eff U P w).Obj) (ask : Depth → X → Prop)
    (wide : ∀ x, (effWide U P gap.le).h.essImage (read x))
    (temp : ∃ k : ℕ, ∃ c : ℝ, ∀ d x, ask d x →
      Cool U P w c ((cmp U P w).obj (read x)) ∧
      Hot U P w (k * (d:ℝ)) ((cmp U P w).obj (read x))) :
    ∃ k : ℕ, ∃ b : ℝ, ∀ R, b ≤ (U.brew P).W.rank R →
      Prototype μ (effPrice U P w) (μ.pin U P w k R) ∧
      ∀ᶠ j in μ.along, ∀ x, ask (μ.d j) x →
      ∃ N, Wraps (effPrice U P w) (μ.pin U P w k R j) N ∧
        ∃ q : N ⟶ read x, Splits (effPrice U P w) q := by
  obtain ⟨k, c, h⟩ := temp
  refine ⟨k, max 1 (c * w / 2), fun R r => ?_⟩
  obtain ⟨pos, hr⟩ := max_le_iff.mp r
  refine ⟨⟨fun j => up_pure _, μ.mass_pin U P w k R t (zero_lt_one.trans_le pos),
    calibrated_aperture (U.brew P).W w⟩, ?_⟩
  have d : 0 < (w : ℝ) - v := sub_pos.mpr gap
  filter_upwards [t.eventually w k _ (lt_min v.2 d)] with j hj
  intro x hx
  obtain ⟨hc, hd⟩ := h _ _ hx
  obtain ⟨a, b⟩ := lt_min_iff.mp hj.1
  obtain ⟨M, ⟨_, epi⟩, ⟨_, mono⟩, q, iso⟩ := cover gap.le (wide x) hc hd R hr (μ.caliper w k j).2.le
    (by rw [hj.2]; nlinarith [(μ.d j).2]) a.le (by linarith)
  exact ⟨_, wraps_up epi mono, q, up_pure M, iso⟩
