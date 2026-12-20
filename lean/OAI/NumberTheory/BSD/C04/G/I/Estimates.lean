module
public import OAI.NumberTheory.BSD.C04.G.I.Game
public import OAI.NumberTheory.BSD.C04.G.P.Bin
public import OAI.NumberTheory.BSD.C04.G.B.Base

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C04.G

open HeckeWeil.AR ShaFiniteness RankCircuits.EC Real

/-- Per-scale estimates. -/
structure Game.Estimates {E : Geo} {b : GRW} {C : ℝ}
    (g : Game E b C) (j : g.r.J) : Prop where
  isLift : IsLift (g.H j)
  bounded_cost {f : F g.A.L} (hf : g.A.h f ≠ ⊤) :
    ∃ d : ℝ, ∀ t : ℝ, g.B.ht (cut (g.H j f) t) ≤ ↑d
  small_cost (hC : C ≤ g.r.k) (lo : ℝ) {P} (hP : g.PointsOK P) :
    g.A.h (g.small j lo P) ≤
      ↑(g.r.m j * exp (lo + g.r.ell j) *
        (b.W + b.R * (∑ i, height E (P i)) + (g.r.N:ℝ)^(-0.4:ℝ)) : ℝ)
  old_finite {t : g.r.Trial} (ht : g.PointsOK t.P) :
    g.A.h (g.old j t) ≠ ⊤
  len_high {t : g.r.Trial} (ht : g.PointsOK t.P) {z} (hz : exp |z| ≤ g.r.k) :
    len (g.high j t z) ≤ 3 * (g.r.k:ℝ) * g.r.q
  ht_high {t : g.r.Trial} (ht : g.PointsOK t.P) {z} (hz : exp |z| ≤ g.r.k)
      {M : ℝ} (hM : 0 < M)
      (hc : g.A.h (g.old j t) ≤ ↑(g.r.m j * M * (1+(g.r.N:ℝ)^(-0.01:ℝ)) : ℝ)) :
    g.B.ht (g.high j t z) ≤
      ↑(M * g.r.lam j * (len (g.high j t z) + g.r.q * (g.r.N:ℝ)^(-0.005:ℝ)) : ℝ)
  lower {t : g.r.Trial} (ht : g.PointsOK t.P) {z} (hz : exp |z| ≤ g.r.k)
      {f : F g.A.L} (hf : InCap 0 1 f)
      {s : ℝ} (hs : s + ((g.r.N:ℝ)^2)⁻¹ ≤ pair (g.old j t) f / g.r.m j) :
    gap (g.high j t z) (cut (g.H j f) s) ≤ g.r.q / g.r.U^1000
  upper {t : g.r.Trial} (ht : g.PointsOK t.P) {z} (hz : exp |z| ≤ g.r.k)
      {f : F g.A.L} (hf : InCap 0 1 f)
      {s : ℝ} (hs : pair (g.old j t) f / g.r.m j + ((g.r.N:ℝ)^2)⁻¹ ≤ s) :
    len (g.high j t z ⊓ cut (g.H j f) s) ≤ g.r.q / g.r.U^1000
  offgrid {t : g.r.Trial} (ht : g.PointsOK t.P) {z} (hz : exp |z| ≤ g.r.k)
      {lo : ℝ} (hlo : |lo - t.lo j| ≤ g.r.ell j * (g.r.eps^6 / (g.r.T:ℝ)^2)) :
    gap (cut (g.H j (g.small j lo t.P))
        (g.r.sigma j * g.r.thresh (z + g.r.eps) / g.r.lam j))
      (g.high j t z) ≤ g.r.q / g.r.U^1000
  trials_le {i l} (hl : g.Good i l) :
    g.r.q * (l.trials g.r).card ≤ g.r.a j i * (g.r.N:ℝ)^(1e-9:ℝ)
  len_pos {i l} (hl : g.Good i l) (z : ℝ) : 0 < len (g.join j l z)
  len_le {i l} (hl : g.Good i l) {z} (hz : exp |z| ≤ g.r.k) :
    len (g.join j l z) ≤ g.r.a j i * (g.r.N:ℝ)^(1e-8:ℝ)
  terminal {l} (hl : g.Good b.D l) {z} (hz : exp |z| ≤ g.r.k) :
    len (g.join j l z) ≤ (exp (-z) + (g.r.k:ℝ)^(-0.001:ℝ)) * g.r.a j b.D
  negative {i l} (hl : g.Good i l) {z} (hz : exp |z| ≤ g.r.k)
      {f : F g.A.L} (hf : InCap (-(g.r.k:ℝ)) g.r.k f)
      {a : ℝ} (ha : anchor a ≤ f) :
    gap (anchor a) (restr (g.join j l z) (g.H j f)) ≤ g.r.a j i * (g.r.N:ℝ)^(-0.1:ℝ)

class EstimatesGap : Prop where
  est {E b C} (g : Game E b C) (j : g.r.J) : g.Estimates j
  cheap {E b C} (g : Game E b C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ xs : Finset ℝ, xs.card = g.r.count 0 ∧
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 ≤ |x-y|) ∧
      ∀ j : g.r.J,
        let c := g.join j (g.r.initialFamily xs) 0
        g.B.ht c ≤ ↑(len c * δ : ℝ)

theorem Game.est [EstimatesGap] {E b C} (g : Game E b C) (j : g.r.J) :
    g.Estimates j := EstimatesGap.est g j

end OAI.NumberTheory.BSD.C04.G
