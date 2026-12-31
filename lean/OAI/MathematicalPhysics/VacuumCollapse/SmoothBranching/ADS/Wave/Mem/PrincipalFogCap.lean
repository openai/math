module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalFog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartVocab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapForce

/-!
# Analytic discs in orbital calculus

Reflecting proof, ADS §hcell. For Schwartz-bounded analytic discs we
often need finer control over a finite number of derivatives. This is
the role of `FogCap`. A key tool is the Newton interpolation criterion
`FogCap.of_nodes`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open Pack

local macro "caps " b:ident n:ident M:ident w:ident ", " q:term : term =>
  `(∀ [Zoom] {$b : Budget} [Wispy $b] {$n : ℕ} {$M : K} {$w : K → Orbital}, $q)

/-- Calculus of `FogCap` orbital discs. -/
class FogTrapTheory : Prop where
  /-- Characterize by Taylor coefficients. -/
  coeff_iff : caps b n M w,
    FogCap b n M w ↔
      Arc w ∧ (∀ t ∈ delta, SchwartzCap b M (w t)) ∧
      (∀ j, j ≤ n → SchwartzCap b M (coeffZ w j))

  /-- Characterize by Newton errors. -/
  err_iff : caps b n M w,
    FogCap b n M w ↔
      ∀ (l : List K), Nodes l → ∀ c, (c = thin ∨ (c = b ∧ l.length ≤ n)) →
        ∀ t ∈ delta, SchwartzCap c M (newtonErr w l t)

  /-- A version with arcs of error control assumed for the interpolants.
  In an implicit equation this can be useful to test the interpolant itself.
  See `fog_of_nodes`. We allow additional scalar observables. -/
  of_nodes [Zoom] {b : Budget} [Wispy b] {n}
      {ι κ : Type} {f : ι → K → Orbital} {g : κ → K → K}
      {M : ι → K} {N : κ → K}
      (band : ∀ i, ∀ t ∈ delta, Band 0 (f i t))
      (hf : ∀ i, SchwartzCap b (M i) (f i 0)) (hg : ∀ i, g i 0 ≲ₖ[b] N i)
      (step : ∀ (l : List K), Nodes l → 0 ∈ l →
        (∀ i, FogCap b n (M i) (newton (f i) l)) →
        (∀ i, Fog b n (N i) (newton (g i) l)) →
        ∀ c, (c = thin ∨ (c = b ∧ l.length ≤ n)) →
        ∀ t ∈ delta, t ∉ l →
          (∀ i, SchwartzCap c (M i) (newtonErr (f i) l t)) ∧
          (∀ i, newtonErr (g i) l t ≲ₖ[c] N i)) :
      (∀ i, FogCap b n (M i) (f i)) ∧ (∀ i, Fog b n (N i) (g i))

  vanishing : caps b n M w, FogCap b n M w → ∀ {l : List K}, Nodes l →
    (∀ x ∈ l, w x = 0) → l.length ≤ n →
    ∀ t ∈ delta, SchwartzCap b (nodeProd l t * M) (w t)
  interp : caps b n M w, FogCap b n M w → ∀ {l : List K}, Nodes l →
    FogCap b n M (newton w l)
  interp_short : caps b n M w, FogCap b n M w → ∀ {l : List K}, Nodes l →
    l.length ≤ n+1 → ∀ m, FogCap b m M (newton w l)
  of_short : caps b n M w, FogCap thin 0 M w →
    (∀ (l : List K), Nodes l → l.length ≤ n+1 →
      ∃ g, FogCap b n M g ∧ ∀ x ∈ l, w x = g x) →
    FogCap b n M w

  basic : ∀ [Zoom] {n M} {w : K → Orbital}, Arc w →
    (∀ t ∈ delta, SchwartzCap thin M (w t)) →
    FogCap thin n M w
  arc : caps b n M w, FogCap b n M w → Arc w
  eval : caps b n M w, FogCap b n M w → ∀ y, Fog b n M (fun t => w t y)
  mono : caps b n M w, FogCap b n M w → ∀ {N}, M ≲ₖ[b] N → FogCap b n N w
  up : caps b n M w, FogCap b n M w → ∀ {c}, b ≤ c → FogCap c n M w
  down : caps b n M w, FogCap b n M w → ∀ {m}, m ≤ n → FogCap b m M w
  congr : caps b n M w, FogCap b n M w → ∀ {u : K → Orbital}, Set.EqOn w u delta → FogCap b n M u
  comp : caps b n M w, FogCap b n M w → ∀ {f : K → K}, Fog b n 1 f →
    Set.MapsTo f delta delta → FogCap b n M (fun t => w (f t))
  deriv : caps b n M w, FogCap b (n+1) M w →
    FogCap b n M (fun t => difZ w t 1)
  dd : caps b n M w, FogCap b (n+1) M w → ∀ {a}, a ∈ delta →
    FogCap b n M (ddZ w a)

  const [Zoom] {b : Budget} [Wispy b] {n M} {w : Orbital} :
    SchwartzCap b M w → FogCap b n M (fun _ => w)
  zero [Zoom] {b : Budget} [Wispy b] {n M} :
    FogCap b n M (fun _ => (0 : Orbital))
  add : caps b n M w, FogCap b n M w → ∀ {u : K → Orbital}, FogCap b n M u →
    FogCap b n M (fun t => w t + u t)
  sub : caps b n M w, FogCap b n M w → ∀ {u : K → Orbital}, FogCap b n M u →
    FogCap b n M (fun t => w t - u t)
  neg : caps b n M w, FogCap b n M w → FogCap b n M (fun t => -w t)
  sum [Zoom] {b : Budget} [Wispy b] {n M}
      {ι : Type} {s : Finset ι} {f : ι → K → Orbital} :
    (∀ i ∈ s, FogCap b n M (f i)) → FogCap b n M (fun t => ∑ i ∈ s, f i t)
  smul : caps b n M w, FogCap b n M w → ∀ {N} {f : K → K}, Fog b n N f →
    FogCap b n (N*M) (fun t => f t • w t)
  csmul : caps b n M w, FogCap b n M w → ∀ {N} {f : K → KC}, Fog b n N f →
    FogCap b n (N*M) (fun t => f t • w t)

  linear : caps b n M w, FogCap b n M w → ∀ {N} (L : Orbital →ₗ[K] Orbital),
    (∀ c, c = thin ∨ c = b → ∀ u, SchwartzCap c M u → SchwartzCap c N (L u)) →
    FogCap b n N (fun t => L (w t))
  integral_circle [Zoom] {b : Budget} [Wispy b] {n M} {f : K → K → Orbital} :
    (∀ x, FogCap b n M (fun t => f t x)) →
    (∀ t ∈ delta, Lifts (Function.uncurry (f t))) →
    FogCap b n M (fun t y => ∫ᶻ x, f t x y ∂circleZ)

  pair : caps b n M w, FogCap b n M w → ∀ {N} {u : K → Orbital}, FogCap b n N u →
    Fog b n (M*N) (fun t => kip2 (w t) (u t))
  perp [Zoom] {b : Budget} [Wispy b] {n M} {w u : K → Orbital} :
    FogCap b n 1 w → FogCap b n M u →
    FogCap b n M (fun t => u t - kip2 (w t) (u t) • w t)

  /-- Center values and width derivatives. -/
  atCenter : caps b n M w, FogCap b n M w →
    ∀ {N} {v : K → Orbital}, FogCap b n N v →
    ∀ {t : K → K}, Fog b n 1 t → t 0 ≐ₖ[b] 1 →
    ∀ d θ,
    Fog b n (M*N) (fun x => qAt d (t x) θ (w x) (v x))

  /-- Centered trap, gaining two powers of relative width for sources
  of matching parity, one otherwise. Width derivatives allowed. -/
  centerTrap : caps b n M w, FogCap b n M w →
    ∀ {N P} {v u : K → Orbital}, FogCap b n N v → FogCap b n P u →
    ∀ {s t : K → K}, Fog b n (s 0) s → Fog b n (t 0) t →
    s 0 ≠ 0 → s 0 ≲ₖ[b] t 0 →
    ∀ {k : ℕ}, (k = 1 ∨ (k = 2 ∧ ∃ c : K, c^2 = 1 ∧
      (∀ x ∈ delta, ∀ y, w x (-y) = c • w x y) ∧
      (∀ x ∈ delta, ∀ y, v x (-y) = c • v x y))) →
    ∀ {d : List TrapD}, .angle ∉ d → ∀ θ,
    FogCap b n ((s 0 / t 0)^k * M*N*P)
      (fun x => qCenterβ d (s x) (t x) θ (w x) (v x) (u x))
  rawTrap : caps b n M w, FogCap b n M w →
    ∀ {N P} {v u : K → Orbital}, FogCap b n N v → FogCap b n P u →
    ∀ {s t : K → K}, Fog b n (s 0) s → Fog b n 1 t →
    s 0 ≠ 0 → s 0 ≲ₖ[b] 1 → t 0 ≐ₖ[b] 1 →
    ∀ {d : List TrapD}, .angle ∉ d → ∀ θ,
    FogCap b n (M*N*P)
      (fun x => logTrapβ d (s x) (t x) θ (w x) (v x) (u x))

namespace FogCap
export FogTrapTheory (coeff_iff err_iff of_nodes vanishing interp interp_short of_short
  basic arc eval mono up down congr comp deriv dd const zero add sub neg sum smul csmul linear
  integral_circle pair perp atCenter centerTrap rawTrap)
end FogCap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
