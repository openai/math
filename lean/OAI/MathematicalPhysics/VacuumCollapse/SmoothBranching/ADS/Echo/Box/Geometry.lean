module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Patch geometry

See ADS qecho. We use a notion of especially nice chart (`Lens`) at a
box. It must extend to a regular, invertible change of coordinates at
a particular larger scale. This makes the transition between such charts
nearly affine, giving wavefront covariance in a band, by local theory.

In particular, the canonical `chart` is such a lens, and we can say a
good deal more for these charts and for the special rim slices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Wave Rays

/-! ## Lens -/

section

variable [Zoom] {L : K → K} {p : ℝ} {x y z : KESU}

/-- Adjacency class. -/
def patchSet (L : K → K) (p : ℝ) (x : KESU) : Set KESU := {y | Adj L p x y}

/-- Nearby class, using all strictly positive tiers. -/
def near (L : K → K) (x : KESU) : Set KESU :=
  {y | ∃ r : ℝ, 0 < r ∧ Adj L r x y}

/-- A nice patch parametrization. We work zoomed in by factor `mon p`.

By `Lens.maps_tile` and related results, it's also a regular equivalence
on the unit tile, with `patchSet L p x` as image. -/
structure Lens (L : K → K) (p : ℝ) (x : KESU)
    (F : Patch → KESU) (B : KESU → Patch) : Prop where
  width : Width L
  pos : 0 < p
  zero : F 0 = x
  maps : Set.MapsTo F (disc (-p) 0) (near L x)
  maps' : Set.MapsTo B (near L x) (disc (-p) 0)
  left : Set.LeftInvOn B F (disc (-p) 0)
  right : Set.LeftInvOn F B (near L x)
  lifts : LiftsOn F (disc (-p) 0)
  lifts' : LiftsOn B (near L x)
  hol : Hol F (disc (-p) 0)
  hol' : Hol B (near L x)

theorem patch_subset (hp : 0 < p) : patchSet L p x ⊆ near L x :=
  fun _ h => ⟨_,hp,h⟩

theorem patch_eq (hL : Width L) (hp : 0 < p) (h : Adj L p x y) :
    patchSet L p y = patchSet L p x :=
  Set.ext fun _ => ⟨h.trans hL hp, (h.symm hL hp).trans hL hp⟩

theorem adj_mono {q} (h : Adj L p x y) (hle : q ≤ p) : Adj L q x y where
  core hx := ⟨(h.core hx).1.mono hle, (h.core hx).2.mono hle⟩
  polar hx := ⟨fun σ => ((h.polar hx).1 σ).mono hle, (h.polar hx).2.mono hle⟩

theorem mem_near (L : K → K) (x : KESU) : x ∈ near L x := ⟨1, zero_lt_one, .refl x⟩

theorem near_symm (hL : Width L) (hy : y ∈ near L x) : x ∈ near L y :=
  let ⟨_, h, hy⟩ := hy
  ⟨_, h, hy.symm hL h⟩

theorem near_trans (hL : Width L) (hy : y ∈ near L x) (hz : z ∈ near L y) :
    z ∈ near L x :=
  let ⟨_, h, hy⟩ := hy
  let ⟨_, h', hz⟩ := hz
  ⟨_, lt_min h h', (adj_mono hy (min_le_left ..)).trans hL (lt_min h h')
    (adj_mono hz (min_le_right ..))⟩

theorem near_eq (hL : Width L) (hy : y ∈ near L x) :
    near L y = near L x :=
  Set.ext fun _ => ⟨near_trans hL hy, near_trans hL (near_symm hL hy)⟩

end

theorem tile_large {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {p : ℝ}
    (hp : 0 < p) : tile A ⊆ disc (-p) 0 :=
  fun _ h => by
    change High (-p) (_ - 0)
    rw [sub_zero]
    exact ⟨_, neg_lt_zero.mpr hp, h⟩

namespace Lens

variable [Zoom] {L : K → K} {p : ℝ} {x y : KESU} {F G : Patch → KESU} {B C : KESU → Patch}
variable (h : Lens L p x F B)
include h

theorem zero' : B x = 0 := by
  have : B (F 0) = 0 := h.left (tile_large h.pos (mem_tile.mpr .zero))
  rwa [h.zero] at this

theorem quiet : Quiet F := ⟨h.lifts.mono (tile_large h.pos), h.hol.mono (tile_large h.pos)⟩

theorem lifts_patch : LiftsOn B (patchSet L p x) :=
  h.lifts'.mono (patch_subset h.pos)

theorem hol_patch : Hol B (patchSet L p x) :=
  h.hol'.mono (patch_subset h.pos)

theorem left_tile : Set.LeftInvOn B F (tile Patch) :=
  fun _ hu => h.left (tile_large h.pos hu)

theorem right_patch : Set.LeftInvOn F B (patchSet L p x) :=
  fun _ hy => h.right (patch_subset h.pos hy)

theorem transition (g : Lens L p y G C) (hy : y ∈ near L x) :
    Room p (fun u => B (G u)) :=
  let hg : Set.MapsTo G (disc (-p) 0) (near L x) := by
    rw [← near_eq h.width hy]; exact g.maps
  ⟨h.pos, h.maps'.comp hg, h.lifts'.comp g.lifts hg, h.hol'.comp g.hol hg⟩

end Lens

/-! ## Differentials and frequencies -/

section

variable [Zoom]

/-- Inclusion into ambient vector space. -/
def amb (y : KESU) : Cov := (y.1, y.2.1)

/-- Ambient covector-vector evaluation. -/
def covEval (ξ v : Cov) : K := -(ξ.1 * v.1) + (ξ.2 ⬝ᵥ v.2)

/-- Derivative (via radial extension). -/
def dAmb {A : Type} [Sub A] [SMul K A] [Prices A] (f : KESU → A) (y : KESU) (v : Cov) : A :=
  difZ (fun w : Cov => f (w.1, KSph.toSph w.2)) (amb y) v

/-- Frequency in patch coordinates representing a covector at an arbitrary
patch point. Unlike `pull`, we can use this for arbitrary lens and away from
the center. -/
def freqAt (F : Patch → KESU) (u : Patch) (ξ : Cov) : Patch :=
  Cart.coord.symm (fun i => covEval ξ (difZ (fun v => amb (F v)) u (Cart.unit i)))

end

/-! ## Contracts -/

local macro "∀scale " L:ident p:ident ", " e:term : term =>
  `(∀ [Zoom] {$L : K → K} {$p : ℝ}, Width $L → 0 < $p → $e)

local macro "∀lens " L:ident p:ident x:ident F:ident B:ident ", " e:term : term =>
  `(∀ [Zoom] {$L $p $x $F $B}, Lens $L $p $x $F $B → $e)

/-- Geometric patch and frequency tools. -/
class ChartTheory : Prop where
  -- Arbitrary lens

  maps_tile : ∀lens L p x F B, Set.MapsTo F (tile Patch) (patchSet L p x)
  maps_patch : ∀lens L p x F B, Set.MapsTo B (patchSet L p x) (tile Patch)
  adj_iff : ∀lens L p x F B, ∀ {q : ℝ} {y z}, 0 < q →
    y ∈ near L x → z ∈ near L x →
    (Adj L q y z ↔ Price (q - p) (B z - B y))

  -- Wide in the ambient sense
  wide_patch : ∀scale L p, ∀ x, ∃ r, kThick r (patchSet L p x) ⊆ patchSet L p x
  wide_near : ∀ [Zoom] {L}, Width L → ∀ x, ∃ r, kThick r (near L x) ⊆ near L x
  close_adj : ∀scale L p, ∀ {x y} {k : ℝ},
    (∀ t, Price (-k) (L t)⁻¹) → kClose (p + k) x y → Adj L p x y

  -- Differential
  tan_dif : ∀lens L p x F B, ∀ {u}, u ∈ disc (-p) 0 →
    ∀ v, Tan (F u) (difZ (amb ∘ F) u v)
  dAmb_dif : ∀lens L p x F B, ∀ {u}, u ∈ disc (-p) 0 →
    ∀ v, dAmb B (F u) (difZ (amb ∘ F) u v) = v
  dif_dAmb : ∀lens L p x F B, ∀ {y}, y ∈ near L x →
    ∀ {w}, Tan y w → difZ (amb ∘ F) (B y) (dAmb B y w) = w

  lifts_dAmb : ∀lens L p x F B,
    LiftsOn (Function.uncurry (dAmb B)) (near L x ×ˢ Set.univ)
  hol_dAmb : ∀lens L p x F B,
    Hol (Function.uncurry (dAmb B)) (near L x ×ˢ Set.univ)
  dAmb_eq : ∀lens L p x F B,
    ∀ {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
      {f : KESU → A} {y r}, y ∈ near L x → Hol f (kBall r y) →
    ∀ w, dAmb f y w = difZ (f ∘ F) (B y) (dAmb B y w)

  -- Frequencies
  pair_freqAt : ∀lens L p x F B, ∀ {u}, u ∈ disc (-p) 0 → ∀ ξ v,
    pairZ (freqAt F u ξ) v = covEval ξ (difZ (amb ∘ F) u v)
  bij_freqAt : ∀lens L p x F B, ∀ {u}, u ∈ disc (-p) 0 →
    ∀ η, ∃! ξ, Tan (F u) ξ ∧ freqAt F u ξ = η

  pair_change : ∀lens L p x F B, ∀ {y G C}, Lens L p y G C → y ∈ near L x →
    ∀ {z}, z ∈ near L x → ∀ ξ v,
    pairZ (freqAt F (B z) ξ) v = pairZ (freqAt G (C z) ξ) (difZ (C ∘ F) (B z) v)
  price_change : ∀lens L p x F B, ∀ {y G C}, Lens L p y G C → y ∈ near L x →
    ∀ {z}, z ∈ near L x → ∀ {q ξ},
    Price q (freqAt F (B z) ξ) → Price q (freqAt G (C z) ξ)
  wf_change : ∀lens L p x F B, ∀ {y G C}, Lens L p y G C → Adj L p x y →
    ∀ {f : KESU → KC} {z}, LiftsOn f (patchSet L p x) → Adj L p x z →
    ∀ {ξ}, Price (-p) (freqAt F (B z) ξ) →
    WF (f ∘ F) (freqAt F (B z) ξ) → WF (f ∘ G) (freqAt G (C z) ξ)

  -- Angular move
  moveN_zero : ∀ [Zoom] (a : KS2), moveN a.1 0 = a
  diffN_moveN : ∀ [Zoom] (a : KS2) w,
    diffN a.1 (moveN a.1 w).1 = w - (a.1 ⬝ᵥ w) • a.1
  moveN_diffN : ∀ [Zoom] {a b : KS2}, 0 < a.1 ⬝ᵥ b.1 →
    ∀ c : K, moveN a.1 (c • a.1 + diffN a.1 b.1) = b
  moveN_add : ∀ [Zoom] (a w : Vec) (c : K),
    moveN a (c • a + w) = moveN a w
  dot_diffN : ∀ [Zoom] (a b : Vec), a ⬝ᵥ diffN a b = 0

  lifts_moveN : ∀ [Zoom], Lifts (fun p : KS2 × Vec => moveN p.1.1 p.2)
  liftsOn_diffN : ∀ [Zoom], LiftsOn (fun p : Vec × Vec => diffN p.1 p.2)
    {p | p.1 ⬝ᵥ p.2 ≠ 0}
  hol_moveN : ∀ [Zoom], Hol (fun p : KS2 × Vec => moveN p.1.1 p.2) (Set.univ ×ˢ tile Vec)
  hol_diffN : ∀ [Zoom] (q : ℝ), Hol (fun p : Vec × Vec => diffN p.1 p.2)
    {p | ExactPrice q (p.1 ⬝ᵥ p.2)}
  price_moveN : ∀ [Zoom] (a : KS2) {w : Vec} {q}, Price q w →
    Price q ((moveN a.1 w).1 - a.1)
  price_diffN : ∀ [Zoom] {a b : KS2} {q}, 0 < q → Price q (b.1 - a.1) →
    Price q (diffN a.1 b.1)

  -- Region maps and canonical lens

  polar_lens : ∀scale L p, ∀ {x}, ¬ Core L x →
    Lens L p x (polarMap L p x) (polarIn L p x)
  chart_lens : ∀scale L p, ∀ x, Lens L p x (chart L p x) (inChart L p x)

  xyz_cartMap : ∀scale L p, ∀ {x}, Core L x → ∀ {u}, u ∈ disc (-p) 0 →
    KS3.xyz (cartMap L p x u).2 = KS3.xyz x.2 + spanAt L p x.1 • u.2

  co_plus_polarMap : ∀scale L p, ∀ {x}, ¬ Core L x → ∀ {u}, u ∈ disc (-p) 0 →
    co (polarMap L p x u) .plus = co x .plus + spanAt L p (co x .plus) * u.1
  co_minus_polarMap : ∀scale L p, ∀ {x}, ¬ Core L x → ∀ {u}, u ∈ disc (-p) 0 →
    co (polarMap L p x u) .minus =
      co x .minus + spanAt L p (co x .minus) * (n x ⬝ᵥ u.2)
  n_polarMap : ∀scale L p, ∀ {x}, ¬ Core L x → ∀ {u}, u ∈ disc (-p) 0 →
    n (polarMap L p x u) = (moveN (n x) (mon p • u.2)).1

  χ_rimMap : ∀scale L p, ∀ {x}, Rim L p x → ∀ {u}, u ∈ disc (-p) 0 →
    χ (rimMap L p x u) = χ x + spanAt L p (mid x) * u.1
  n_rimMap : ∀scale L p, ∀ {x}, Rim L p x → ∀ {u}, u ∈ disc (-p) 0 →
    n (rimMap L p x u) = (moveN (n x) (mon p • u.2)).1

  -- Readout, pull, dual
  freqAt_zero : ∀scale L p, ∀ {x ξ}, Tan x ξ →
    freqAt (chart L p x) 0 ξ = pull L p x ξ

  dual_pull : ∀scale L p, ∀ {x ξ}, Tan x ξ → dual L p x (pull L p x ξ) = view L p x ξ
  mute_pull : ∀scale L p, ∀ x ξ,
    mute L p x (pull L p x ξ) = readout L p x (view L p x ξ)
  dual_mute : ∀scale L p, ∀ x η, dual L p x (mute L p x η) = dual L p x η
  readout_dual : ∀scale L p, ∀ x η, readout L p x (dual L p x η) = mute L p x η

  dual_add : ∀ [Zoom] L p x η θ,
    dual L p x (η + θ) = dual L p x η + dual L p x θ
  dual_smul : ∀ [Zoom] L p x (c : K) η, dual L p x (c • η) = c • dual L p x η
  readout_add : ∀ [Zoom] L p x v w,
    readout L p x (v + w) = readout L p x v + readout L p x w
  readout_smul : ∀ [Zoom] L p x (c : K) v, readout L p x (c • v) = c • readout L p x v
  price_dual : ∀scale L p, ∀ x {η q}, Price q η → Price (q - p) (dual L p x η)
  price_readout : ∀scale L p, ∀ x {v q}, Price q v → Price (q + p) (readout L p x v)
  adj_dual : ∀scale L p, ∀ {x y}, Adj L p x y →
    ∀ {η q}, Price q η → Price q (dual L p y η - dual L p x η)

  -- Recentering: small perturbation of translation
  price_transition : ∀scale L p, ∀ {x y}, Adj L p x y →
    ∀ {u}, Price 0 u →
    Price p (inChart L p y (chart L p x u) - inChart L p y x - u)

  wf_adj : ∀scale L p, ∀ {x y}, Adj L p x y → ∀ {η}, Price (-p) η →
    ∀ {f}, LiftsOn f (patchSet L p x) →
    WF (f ∘ chart L p x) η → WF (f ∘ chart L p y) η

  adj_freq : ∀scale L p, ∀ {x y}, Adj L p x y → ∀ {ξ}, Tan y ξ →
    ∀ {q}, Price q (pull L p y ξ) →
    Price (q + p)
      (freqAt (chart L p x) (inChart L p x y) ξ - pull L p y ξ)

  adj_muted : ∀scale L p, ∀ {x y}, Adj L p x y → ∀ {ξ}, Tan y ξ →
    ∀ {q}, Price q (mute L p y (pull L p y ξ)) →
    Price (q + p)
      (mute L p x (freqAt (chart L p x) (inChart L p x y) ξ) -
        mute L p y (pull L p y ξ))

  -- Rim slice
  rim_edge : ∀scale L p, ∀ {x}, Rim L p x → ∀ {a}, Price 0 a → ∀ v,
    edge L p (chart L p x (a, 0)) v = chart L p x (a, v)
  rim_dual : ∀scale L p, ∀ {x}, Rim L p x → ∀ {a}, Price 0 a →
    dual L p (chart L p x (a, 0)) = dual L p x

  -- Refining, both polar or both rim
  saw_finer : ∀ [Zoom] {L p M x}, Finer M p L p → 0 < p → ¬ Core L x →
    (Rim L p x → Rim M p x) →
    ∀ {f : KESU → KC},
    LiftsOn f {y | Adj L p x y ∧ (Rim L p x → χ y = χ x)} →
    ∀ {η}, Saw M p x f η →
    ∃ ξ, Tan x ξ ∧ Saw L p x f (mute L p x (pull L p x ξ)) ∧
      Price 0 (η - mute M p x (pull M p x ξ))

namespace Lens

export ChartTheory (maps_tile maps_patch adj_iff tan_dif dAmb_dif dif_dAmb lifts_dAmb hol_dAmb
  dAmb_eq pair_freqAt bij_freqAt pair_change price_change wf_change)

end Lens

export ChartTheory (wide_patch wide_near close_adj moveN_zero diffN_moveN moveN_diffN moveN_add
  dot_diffN lifts_moveN liftsOn_diffN hol_moveN hol_diffN price_moveN price_diffN polar_lens
  chart_lens xyz_cartMap co_plus_polarMap co_minus_polarMap n_polarMap χ_rimMap n_rimMap
  freqAt_zero dual_pull mute_pull dual_mute readout_dual dual_add dual_smul readout_add
  readout_smul price_dual price_readout adj_dual price_transition wf_adj adj_freq adj_muted
  rim_edge rim_dual saw_finer)

/-! ## Linearity and prices -/

section

variable [ChartTheory] [Zoom]
variable (L : K → K) (p : ℝ) (x : KESU)

def dualLinear : Patch →ₗ[K] View where
  toFun := dual L p x
  map_add' := dual_add L p x
  map_smul' := dual_smul L p x

def readoutLinear : View →ₗ[K] Patch where
  toFun := readout L p x
  map_add' := readout_add L p x
  map_smul' := readout_smul L p x

theorem dual_zero : dual L p x 0 = 0 := map_zero (dualLinear L p x)
theorem dual_neg (η) : dual L p x (-η) = -dual L p x η := map_neg (dualLinear L p x) _
theorem dual_sub (η θ) : dual L p x (η - θ) = dual L p x η - dual L p x θ :=
  map_sub (dualLinear L p x) _ _

theorem readout_zero : readout L p x 0 = 0 := map_zero (readoutLinear L p x)
theorem readout_neg (v) : readout L p x (-v) = -readout L p x v := map_neg (readoutLinear L p x) _
theorem readout_sub (v w) : readout L p x (v - w) = readout L p x v - readout L p x w :=
  map_sub (readoutLinear L p x) _ _

variable {L p x} (hL : Width L) (hp : 0 < p)
include hL hp

theorem price_dual_iff {q η} :
    Price q (dual L p x η) ↔ Price (q + p) (mute L p x η) := by
  constructor
  · intro h
    rw [← readout_dual hL hp]
    exact price_readout hL hp x h
  · intro h
    have h' := price_dual hL hp x h
    rwa [add_sub_cancel_right, dual_mute hL hp] at h'

end

/-! ## Canonical coordinates -/

variable [Zoom] {L : K → K} {p : ℝ} {x : KESU}

theorem chart_core (hc : Core L x) : chart L p x = cartMap L p x := ite_eq_left hc

theorem inChart_core (hc : Core L x) : inChart L p x = cartIn L p x := ite_eq_left hc

theorem chart_polar (hc : ¬ Core L x) (hr : ¬ Rim L p x) :
    chart L p x = polarMap L p x := by
  rw [chart, ite_eq_right hc, ite_eq_right hr]

theorem inChart_polar (hc : ¬ Core L x) (hr : ¬ Rim L p x) :
    inChart L p x = polarIn L p x := by
  rw [inChart, ite_eq_right hc, ite_eq_right hr]

variable (hL : Width L) (hp : 0 < p)
include hL hp

theorem chart_rim (hr : Rim L p x) : chart L p x = rimMap L p x := by
  rw [chart, ite_eq_right (hr.not_core hL hp), ite_eq_left hr]

theorem inChart_rim (hr : Rim L p x) : inChart L p x = rimIn L p x := by
  rw [inChart, ite_eq_right (hr.not_core hL hp), ite_eq_left hr]

variable [ChartTheory]

theorem χ_edge (hr : Rim L p x) {v} (hv : Price 0 v) :
    χ (edge L p x v) = χ x := by
  rw [edge, chart_rim hL hp hr, χ_rimMap hL hp hr
    (tile_large hp (mem_tile.mpr ⟨.zero, hv⟩))]
  simp only [mul_zero, add_zero]

theorem adj_chart {u} (hu : Price 0 u) : Adj L p x (chart L p x u) :=
  (chart_lens hL hp x).maps_tile hu

theorem adj_edge {v} (hv : Price 0 v) : Adj L p x (edge L p x v) :=
  adj_chart hL hp ⟨.zero, hv⟩

theorem exists_pull (x : KESU) (η : Patch) : ∃ ξ, Tan x ξ ∧ pull L p x ξ = η := by
  have h := chart_lens hL hp x
  have hx := (h.bij_freqAt (tile_large hp (mem_tile.mpr .zero)) η).exists
  rw [h.zero] at hx
  obtain ⟨ξ, htan, he⟩ := hx
  exact ⟨ξ, htan, (freqAt_zero hL hp htan).symm.trans he⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box
