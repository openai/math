module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallSweepGlossPane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Propagation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMan

/-!
# Geometric stability through the wall

We evolve near a regular patch of solution on and through a compact
dependence set, perturbing bottom data in the interior and through
compatible germs at the edge. Even for patch and data only of high
finite order, the new solution can be made smooth on dependence sets
based on smooth parts of the perturbed data. This provides the polish
required in passing from an upper guide to smooth insertion,
with stability of boundary readings.

See ADf1–3 and the applications ADl and ADj.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

/-- A sufficient derivative count. The actual loss is less important
than having it fixed in advance. -/
def glossPrice (k : ℕ) : ℕ := 10000 * k + 1000000

/-- Smooth Pane through the initial sheet; only its germ is of interest. -/
def Boot (S : Wall (flat 4)) : Prop :=
  ∃ U, sheet ⊆ U ∧ S.Pane ∞ U

/-- Smooth germ perturbation. Only jets on the initial sheet need
to be close. The marking at the edge is kept fixed; no estimates on
higher jets of the marking are required here. -/
structure BootChange (n : ℕ) (S : Wall (flat 4)) (S' : Hy (Wall (flat 4))) : Prop where
  base : Boot S
  boot : Ev (Boot S')
  edge : Ev (S'.edgeMap = S.edgeMap)
  near : ∀ ε : ℝ, 0 < ε → Ev (∀ p ∈ sheet,
    jnorm n (S'.h.mat - S.h.mat) p < ε ∧ jnorm n (S'.Ω - S.Ω) p < ε)

/-- Perturbation of physical data on the zero slice of the guide `W`.
Away from the rim we can use any constrained data converging with enough
derivatives on an open set. Through the rim (or elsewhere) we can use
data from a smooth germ. -/
def GlossData (n : ℕ) (W : Wall (flat 4)) (K : Set (V 4)) (d : Hy Data)
    (S : Wall (flat 4)) (S' : Hy (Wall (flat 4))) : Prop :=
  ∀ x : V 3, tx 0 x ∈ K →
    (∃ O ∈ 𝓝 x,
      EqOn S.floorData W.floorData (O ∩ interior disk) ∧
      Ev (EqOn S'.floorData d (O ∩ interior disk))) ∨
    (x ∈ interior disk ∧
      (∀ᶠ y in 𝓝 x, TendsCAt n uf @d W.floorData y) ∧
      ∃ O ∈ 𝓝 x, Ev (∀ y ∈ O, d.VacAtΛ (-3) y))

/-- Perturbed Pane on `D`, with data `d`; improves locally to smooth. -/
structure Polish (k : ℕ) (d : Data) (W' : Wall (flat 4)) (D : Set (V 4)) : Prop where
  pane : W'.Pane k D
  data : ∀ x ∈ interior disk, tx 0 x ∈ D → W'.floorData x = d x
  improves {L : Set (V 4)} (sub : L ⊆ D) (drained : Drained .unit W'.h L)
    (smooth : ∀ x ∈ interior disk, tx 0 x ∈ L → SmoothNear d x) :
    ∃ U, L ⊆ U ∧ U ⊆ D ∧ W'.Pane ∞ U

/-- Stability conclusion for a perturbation near a Pane through a
compact set. There is convergence at each point of the compact set,
in the ambient sense even through the wall. The marking is matched
on the rim, and otherwise is allowed to vary. -/
structure Polished (k : ℕ) (W : Wall (flat 4)) (K : Set (V 4)) (d : Hy Data)
    (W' : Hy (Wall (flat 4))) (D : Set (V 4)) : Prop where
  sub : K ⊆ D
  base : W.Pane k D
  polish : Ev (Polish k d W' D)
  edge : Ev (W'.edgeMap = W.edgeMap)
  regular : ∃ O, K ⊆ O ∧ W.h.Regular k O ∧ Ev (W'.h.Regular k O)
  metric : ∀ p ∈ K, TendsCAt k uf (fun i => (@W' i).h.mat) W.h.mat p
  omega : ∀ p ∈ K, TendsCAt k uf (fun i => (@W' i).Ω) W.Ω p
  domain : ∃ O, IsOpen O ∧ W.dom K ⊆ O ∧ Ev (O ⊆ W'.dom D)
  param : TendsMCOn cyl (flat 4) k uf (fun i => (@W' i).param D) (W.param D) (W.dom K)
  mark {p : V 4} (hp : p ∈ W.face K) {x : Hy (V 4)} (hx : Near (𝓝 p) x)
    (hf : Ev (x ∈ W'.face D)) : Near (𝓝 (W.mark p)) (W'.mark x)

class Gloss : Prop where
  polish {k : ℕ} (hk : 2 ≤ k)
    {W : Wall (flat 4)} {K U : Set (V 4)} (hW : W.Pane (glossPrice k) U)
    (sub : K ⊆ U) (drained : Drained .unit W.h K)
    (edge : ∀ x : sph 2, tx 0 x.val ∈ K)
    {S : Wall (flat 4)} {S' : Hy (Wall (flat 4))}
    (change : BootChange (glossPrice k) S S')
    (matchEdge : S.edgeMap = W.edgeMap)
    {d : Hy Data} (data : GlossData (glossPrice k) W K d S S') :
    ∃ (D : Set (V 4)) (W' : Hy (Wall (flat 4))), D ⊆ U ∧ Polished k W K d W' D

  /-- Smooth stability on a compact set over the whole sheet.
  Here we can fix even the defining function and marking. -/
  perturb {W : Wall (flat 4)} {K U : Set (V 4)} (hW : W.Pane ∞ U)
    (sub : K ⊆ U) (drained : Drained .unit W.h K) (bottom : sheet ⊆ K)
    {k : ℕ} {S : Wall (flat 4)} {S' : Hy (Wall (flat 4))}
    (change : BootChange (glossPrice k) S S')
    (matchEdge : S.edgeMap = W.edgeMap)
    (data : S.data (tx 0) = W.data (tx 0)) :
    ∃ (D O : Set (V 4)) (W' : Hy (Wall (flat 4))),
      K ⊆ D ∧ D ⊆ U ∧ K ⊆ O ∧ W.h.Regular k O ∧
      Ev (W'.Pane ∞ D ∧ W'.data (tx 0) = S'.data (tx 0) ∧ W'.mark = W.mark ∧ W'.Ω = W.Ω ∧
          W'.h.Regular k O) ∧
      ∀ p ∈ K, TendsCAt k uf (fun i => (@W' i).h.mat) W.h.mat p

  /-- Smooth stability in the gauges for spacetime jet topology. -/
  perturb_rep {g : Rep} {K U : Set (V 4)} (hg : g.wall.Pane ∞ U)
    (sub : K ⊆ U) (drained : Drained .unit g.wall.h K) (bottom : sheet ⊆ K)
    {a : Rep} (ha : a.Germ) (data : a.data = g.data)
    {k : ℕ} {b : Hy Rep} (hb : Ev (Rep.Germ b))
    (close : Near (𝓝 (0:ℝ)) (Rep.size (b - a) (glossPrice k))) :
    ∃ (D : Set (V 4)) (g' : Hy Rep), K ⊆ D ∧ D ⊆ U ∧
      Ev ((Rep.wall g').Pane ∞ D ∧ Rep.data g' = Rep.data b) ∧
      ∀ p ∈ K, TendsCAt k uf @g' g p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep
