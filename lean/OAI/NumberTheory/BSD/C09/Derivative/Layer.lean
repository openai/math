module

public import OAI.NumberTheory.BSD.C09.Vol.Numerics
public import OAI.NumberTheory.BSD.C09.Wave.AsProfile
public import OAI.NumberTheory.BSD.C08.Diag.Cost
public import OAI.NumberTheory.BSD.C08.Diag.Profile

/-! Numerical input: projection onto a layer. -/

@[expose] public section

namespace OAI.NumberTheory.BSD.C09.Derivative

open MeasureTheory

/-- A measure on slopes of finite mass, with integrable first moment. -/
structure LawMoments (μ : Measure ℝ) (m d : ℝ) : Prop where
  finite : IsFiniteMeasure μ
  mass : μ.real Set.univ = m
  integrable : Integrable (fun x => x) μ
  moment : (∫ x, x ∂μ) = d

structure LayerModel (N : Numerics) {G : PhaseGroup} (C : Cost G) where
  probe {ι : Type} [Fintype ι] :
    WGraph ι → (ι → ℝ) → (ι → Profile G) → ℝ → ℝ
  probe_wave {ι : Type} [Fintype ι] (B : WGraph ι) (k : ι → ℝ)
    (P : ι → WaveSum) (W : ℝ) :
    probe B k (fun i => (P i).profile G) W = N.vol (B.aug P)
      (Sum.elim (fun i => k i - (P i).comass) (fun _ => W - ∑ j, (P j).mass))
  law : ℝ → Profile G → Profile G → Measure ℝ
  moments {W : ℝ} {p q : Profile G}
    (hp : C.Regular p) (hq : C.Regular q) (hpq : p ≤ q) (hw : q.mass < W) :
    LawMoments (law W p q) (q.mass - p.mass) (C.h q W - C.h p W)
  layer {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : WGraph ι) (k : ι → ℝ) (i : ι)
    {P Q : ι → Profile G} {W : ℝ}
    (hP : ∀ j, C.Regular (P j)) (hQ : ∀ j, C.Regular (Q j))
    (hPQ : P i ≤ Q i) (hoff : ∀ j ≠ i, P j = Q j)
    (hw : (Q i).mass < W)
    (A : WGraph ι)
    (hA : ∀ j ≠ i, ∀ l ≠ i, A j l = 0)
    (hrect : ∀ j ≠ i, (P j).Rect ((A i j).profile G) (Q i - P i)) :
    let f := fun t => N.vol (B + A) (k + Pi.single i t - A.mass)
    let μ := law W (P i) (Q i)
    Integrable f μ ∧
      probe B k P W - probe B k Q W ≤ ∫ t, f t ∂μ

end OAI.NumberTheory.BSD.C09.Derivative
