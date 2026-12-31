module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Geometry

/-!
# Strict boxes, isotropic width and hue

Further definitions for echo palettes (ADS qecho).

In addition to boxes indexed by the adjacency relation `Adj` at tier `p`,
we often need their **strict** version. In patch coordinates this is
the disc of that width. In particular we can talk about an isotropic
width at `x`, meaning the same rate is used in all directions, **in
the box variables**, which can themselves be very anisotropic. This
lets us pass between wavefront bounds, box-wise regularity statements,
and more geometric arguments using the intersection geometry of boxes.

`Hue` is the intermediate condition used for propagation: the wavefront
rule of `Wash` with only *temporal* regularity retained at the core.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Rays

namespace Box

variable [Zoom]

/-- Strict box at tier `q` (we mostly use `0 ≤ q`). -/
def strict (L : K → K) (q : ℝ) (x : KESU) : Set KESU :=
  {y | ∃ p, q < p ∧ Adj L p x y}

variable {L : K → K} {p q : ℝ} {x y z : KESU}

theorem mem_strict : x ∈ strict L q x :=
  let ⟨_, h⟩ := exists_gt q
  ⟨_, h, .refl x⟩

theorem strict_mono (h : p ≤ q) : strict L q x ⊆ strict L p x :=
  fun _ ⟨_, hr, g⟩ => ⟨_, h.trans_lt hr, g⟩

theorem strict_adj (h : y ∈ strict L q x) : Adj L q x y :=
  let ⟨_, hp, g⟩ := h
  adj_mono g hp.le

theorem strict_zero : strict L 0 x = near L x := rfl

theorem strict_near (hq : 0 ≤ q) : strict L q x ⊆ near L x := strict_mono hq

theorem strict_symm (hL : Width L) (hq : 0 ≤ q) (hy : y ∈ strict L q x) :
    x ∈ strict L q y :=
  let ⟨_, hp, hy⟩ := hy
  ⟨_, hp, hy.symm hL (hq.trans_lt hp)⟩

theorem strict_trans (hL : Width L) (hq : 0 ≤ q)
    (hy : y ∈ strict L q x) (hz : z ∈ strict L q y) : z ∈ strict L q x :=
  let ⟨_, hp, hy⟩ := hy
  let ⟨_, hr, hz⟩ := hz
  have h := lt_min hp hr
  ⟨_, h, (adj_mono hy (min_le_left ..)).trans hL (hq.trans_lt h)
    (adj_mono hz (min_le_right ..))⟩

theorem strict_eq (hL : Width L) (hq : 0 ≤ q) (hy : y ∈ strict L q x) :
    strict L q y = strict L q x :=
  Set.ext fun _ => ⟨strict_trans hL hq hy, strict_trans hL hq (strict_symm hL hq hy)⟩

theorem strict_ball (hL : Width L) : strict L q x ⊆ kBall q x :=
  fun _ ⟨_, hp, g⟩ => ⟨_, hp, g.price_time_base hL, g.price_val_base hL⟩

theorem strict_core_iff (hx : Core L x) :
    y ∈ strict L q x ↔
      High q ((y.1 - x.1) / L x.1) ∧ High q ((L x.1)⁻¹ • (y.2.1 - x.2.1)) := by
  constructor
  · rintro ⟨_, hp, g⟩
    exact ⟨(g.core hx).1.high hp, (g.core hx).2.high hp⟩
  · rintro ⟨ht, hv⟩
    obtain ⟨_, hp, ht, hv⟩ := ht.pair hv
    exact ⟨_, hp, .of_core hx ht hv⟩

theorem strict_polar_iff (hx : ¬ Core L x) :
    y ∈ strict L q x ↔
      (∀ σ, High q ((co y σ - co x σ) / L (co x σ))) ∧ High q (n y - n x) := by
  constructor
  · rintro ⟨_, hp, g⟩
    exact ⟨fun σ => ((g.polar hx).1 σ).high hp, (g.polar hx).2.high hp⟩
  · rintro ⟨hc, hn⟩
    have hc : High q (fun σ => (co y σ - co x σ) / L (co x σ)) := high_pi_iff.mpr hc
    obtain ⟨_, hp, hc, hn⟩ := hc.pair hn
    exact ⟨_, hp, .of_polar hx hc hn⟩

theorem strict_rim_iff (hL : Width L) (hp : 0 < p) (hx : Rim L p x) :
    y ∈ strict L q x ↔
      High q ((y.1 - x.1) / L (mid x)) ∧
      High q ((χ y - χ x) / L (mid x)) ∧ High q (n y - n x) := by
  obtain ⟨a, hm⟩ := hL.exactAt (mid x)
  have hc := hx.exact_co hL hp hm
  have hn := hx.not_core hL hp
  constructor
  · rintro ⟨r, hr, g⟩
    have hc : ∀ σ, Price a (L (co x σ)) := fun σ => (hc σ).price
    exact ⟨(hm.div_price_iff.mpr (g.price_time hL hc)).high hr,
      (hm.div_price_iff.mpr (g.price_χ hL hc)).high hr, (g.price_n hn).high hr⟩
  · rintro ⟨ht, hv, ha⟩
    obtain ⟨_, hr, ht, hv, ha⟩ := ht.pair (hv.pair ha)
    exact ⟨_, hr, .of_polar hn
      (fun σ => (hc σ).div_price_iff.mpr
        (price_co_sub (hm.div_price_iff.mp ht) (hm.div_price_iff.mp hv) σ))
      ha⟩

variable [ChartTheory]

theorem ball_strict (hL : Width L) (hq : 0 ≤ q) {k : ℝ}
    (hl : ∀ t, Price (-k) (L t)⁻¹) : kBall (q+k) x ⊆ strict L q x := by
  rintro y ⟨r, hr, g⟩
  have e := lt_sub_iff_add_lt.mpr hr
  exact strict_symm hL hq
    ⟨_, e, close_adj hL (hq.trans_lt e) hl (by rwa [sub_add_cancel])⟩

namespace Lens

variable {F : Patch → KESU} {B : KESU → Patch}

theorem strict_iff (h : Lens L p x F B) (hq : 0 ≤ q)
    (hy : y ∈ near L x) (hz : z ∈ near L x) :
    z ∈ strict L q y ↔ B z ∈ disc (q-p) (B y) := by
  constructor
  · rintro ⟨_, hr, g⟩
    exact ((h.adj_iff (hq.trans_lt hr) hy hz).mp g).high
      (sub_lt_sub_right hr p)
  · rintro ⟨_, hr, g⟩
    have e := sub_lt_iff_lt_add.mp hr
    exact ⟨_, e, (h.adj_iff (hq.trans_lt e) hy hz).mpr
      (by rwa [add_sub_cancel_right])⟩

theorem maps_strict (h : Lens L p x F B) (hq : 0 ≤ q) (hy : y ∈ near L x) :
    Set.MapsTo B (strict L q y) (disc (q-p) (B y)) :=
  fun _ hz => (h.strict_iff hq hy (near_trans h.width hy (strict_near hq hz))).mp hz

theorem maps_disc (h : Lens L p x F B) (hq : 0 ≤ q)
    {u} (hu : u ∈ disc (-p) 0) :
    Set.MapsTo F (disc (q-p) u) (strict L q (F u)) := by
  intro v hv
  have hv' : v ∈ disc (-p) 0 :=
    disc_subset hu (High.mono hv (neg_le_sub_iff_le_add.mpr
      (le_add_of_nonneg_left hq)))
  rw [h.strict_iff hq (h.maps hu) (h.maps hv'), h.left hu, h.left hv']
  exact hv

end Lens

end Box

namespace Plan

variable [Request] [Design] [Block] [Loom]
variable (P : Plan)

/-- Cost in width (larger means narrower), relative to a tier-zero box.
We use this on the physical half, for valid plans. -/
def rate (x : KESU) : ℝ := by
  classical
  exact if Core P.s.L x then
          Classical.epsilon fun q => ExactPrice q (P.coreWidth x / P.s.L x.1)
        else if Rim P.s.L P.p x then
          Classical.epsilon fun q => ExactPrice q (P.rimDepth x / P.s.L (mid x))
        else P.rimWidth x

/-- Disc at the isotropic rate, restricted to the physical half. -/
def isoDisc (x : KESU) : Set KESU :=
  Box.strict P.s.L (P.rate x) x ∩ KESU.half

/-- Disc in time at fixed spatial coordinate; for use at the core. -/
def lineDisc (x : KESU) : Set K :=
  {t | High P.p ((t - x.1) / P.s.L x.1)}

/-- Wavefront rule and core neutrality as in `Wash`; but at core points
we only impose temporal regularity. -/
structure Hue (ν : Phase) (u : KESU → KC) : Prop where
  neutral (x) : x ∈ KESU.half → Core P.s.L x → u x ≠ 0 → ν = 0
  temporal (x) : x ∈ KESU.half → Core P.s.L x →
    Hol (fun t => u (t, x.2)) (P.lineDisc x)
  allow (x) : x ∈ KESU.half → ¬ Core P.s.L x →
    ∀ η, Box.Saw P.s.L P.p x u η → Allow P x ν (Box.dual P.s.L P.p x η)

variable {P}

theorem mem_isoDisc {x} (hx : x ∈ KESU.half) : x ∈ P.isoDisc x :=
  ⟨Box.mem_strict, hx⟩

theorem rimWidth_hit {x} (h : ∃ i, Hit P x i) : P.rimWidth x = 2*P.p := ite_eq_left h

theorem rimWidth_miss {x} (h : ¬ ∃ i, Hit P x i) : P.rimWidth x = P.p := ite_eq_right h

theorem rimDepth_hit {x} (h : ∃ i, Hit P x i) :
    P.rimDepth x = mon (2*P.p) * P.s.L (mid x) := ite_eq_left h

theorem rimDepth_miss {x} (h : ¬ ∃ i, Hit P x i) :
    P.rimDepth x = KESU.z x + mon 1.2 * P.s.L (mid x) := ite_eq_right h

theorem rate_polar {x} (hc : ¬ Core P.s.L x) (hr : ¬ Rim P.s.L P.p x) :
    P.rate x = P.rimWidth x := by
  rw [rate, ite_eq_right hc, ite_eq_right hr]

theorem Wash.hue {ν u} (h : P.Wash ν u) : P.Hue ν u where
  neutral := h.neutral
  allow := h.allow
  temporal x hx hc _ ha hm := h.core x hx hc (ha.pair (.const x.2)) (fun t ht =>
    ⟨hx, hm ht, by dsimp; rw [sub_self, smul_zero]; exact .zero⟩)

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
