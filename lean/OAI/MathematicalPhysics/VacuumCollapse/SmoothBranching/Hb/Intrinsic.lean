module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Cell

/-!
# Intrinsic properties of slots

See Hb3.3 (and uses e.g. Hb6.4 and Hc3).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter Topology
open Bichar hiding Phase
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Bridges -/

class BridgeAPI : Prop where
  /-- Transporting a basis in conjugate coordinates. -/
  transport {f : Phase → Phase} {x l b}
      (h : IsBasis f x l b) (hf : UnitFixed f x) (hcd : ContDiffAt ℝ 2 f x)
      {H g : Phase → Phase}
      (hH : ContactAt H x) (hd : Function.Bijective (fderiv ℝ H x))
      (hHc : ContDiffAt ℝ 2 H x) (hg : ContDiffAt ℝ 2 g (H x))
      (he : H ∘ f =ᶠ[𝓝 x] g ∘ H) :
    UnitFixed g (H x) ∧ ∃ L, IsBasis g (H x) L b ∧ ∀ u, L u = fderiv ℝ H x (l u)
  iterate {f : Phase → Phase} {x l b}
      (h : IsBasis f x l b) (hf : UnitFixed f x) (hcd : ContDiffAt ℝ 2 f x)
      {k : ℕ} (hk : 0 < k) :
    UnitFixed (f^[k]) x ∧ IsBasis (f^[k]) x l (b.1 ^ k, b.2 ^ k)
  exponent_eq {f : Phase → Phase} {x l b l' b'} :
    IsBasis f x l b → IsBasis f x l' b' → exponent b = exponent b'
  any_cut {p g y b} (h : AtBridge p g y b) {k : Cut}
      (hv : k.Valid y) (hc : ContDiffAt ℝ 3 k.coord y.1)
      (hs : ContDiffAt ℝ 3 k.space (k.coord y.1)) :
    UnitFixed (hop k p g) (k.chart y) ∧ ContDiffAt ℝ 2 (hop k p g) (k.chart y) ∧
      ∃ l, IsBasis (hop k p g) (k.chart y) l b
  exponent {p g y b b'} :
    AtBridge p g y b → AtBridge p g y b' → exponent b = exponent b'
  multiple {p g y b} (h : AtBridge p g y b) (hp : Function.Periodic g (tx p 0)) {k : ℕ}
      (hk : 0 < k) :
    AtBridge ((k:ℝ) * p) g y (b.1 ^ k, b.2 ^ k)
  congr {p g y b} (h : AtBridge p g y b) {g' : Met}
      (hu : Through g {z | g =ᶠ[𝓝 z] g'} 0 y p) :
    AtBridge p g' y b
  bridge {c p g} : Cell.Valid c p g → c.chart.d = 0 →
    AtBridge p g (c.dir 0) c.chart.blocks
  basis {c p g} : Cell.Valid c p g → c.chart.d = 0 →
    ∃ L, IsBasis (hop c.cut p g) (c.chart.ray 0) L c.chart.blocks ∧
      ∀ u, L u = fderiv ℝ c.chart.ray 0 u
  of_fixed {c p g y} : Cell.Valid c p g → c.inside y → ray g 0 y p = y →
    c.chart.d = 0 ∧ normed y = c.dir 0
  d_step {c p g} (h : Cell.Valid c p g) (a x y) :
    fderiv ℝ c.chart.step 0 (bp a x y) =
      bp a (c.chart.blocks.1 x) (c.chart.blocks.2 y)
  /-- Variation of detuning. -/
  detuning {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {C : E → Cell} {G : E → Met} {x y p}
      (h : ∀ᶠ z in 𝓝 x, (C z).Valid p (G z))
      (hz : (C x).chart.d = 0) (hy : (C x).dir 0 = y)
      (hdir : DifferentiableAt ℝ (fun z => (C z.1).dir z.2) (x,0))
      (hd : DifferentiableAt ℝ (fun z => (C z).chart.d) x)
      (hr : DifferentiableAt ℝ (fun z => ray (G z.1) 0 z.2 p) (x,y)) (v) :
    (C x).pitch 0 * fderiv ℝ (fun z => (C z).chart.d) x v =
      taut y (fderiv ℝ (fun z => ray (G z) 0 y p) x v)

namespace IsBasis
export BridgeAPI (transport iterate exponent_eq)
end IsBasis

namespace AtBridge
export BridgeAPI (any_cut exponent multiple congr)
end AtBridge

namespace Cell.Valid
export BridgeAPI (bridge basis of_fixed d_step)
end Cell.Valid

/-! ## Agreement on matching addresses -/

namespace Address

/-- The same unit ray at the same observation time in two slots. -/
structure Match (a b : Address) (s : End) (c : Cell) (p : ℝ) (g : Met)
    (c' : Cell) (p' : ℝ) (g' : Met) : Prop where
  left : a.Valid c p g s
  right : b.Valid c' p' g' s
  time : a.x.1 = b.x.1
  direction : a.direction c p g s = b.direction c' p' g' s

lemma Match.event {a b s c p g c' p' g'} (h : Match a b s c p g c' p' g') :
    a.event c p g s = b.event c' p' g' s := by
  rw [Address.event, Address.event, h.time, h.direction]

/-- Facts at a matching pair. -/
structure Agreement (a b : Address) (s : End) (c : Cell) (p : ℝ) (g : Met)
    (c' : Cell) (p' : ℝ) (g' : Met) (offset : ℝ) : Prop where
  value : b.value c' p' s 0 = a.value c p s 0 + offset
  loaded : a.loaded c p g s 0 = b.loaded c' p' g' s 0
  visible : a.Visible c p g s ↔ b.Visible c' p' g' s
  reads {v} : a.Reads c p g s 0 v ↔ b.Reads c' p' g' s 0 (fun z => v z + offset)

/-- A working set protects the half ray from this address's observation,
not necessarily the segment to its seam if that is on the other side. -/
def half (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) (U : Set (V 4)) : Prop :=
  ∀ t, 0 ≤ signed s (t - a.x.1) →
    Through g U a.x.1 (a.direction c p g s) t

end Address

namespace Cell

/-- Transfer through choice of cell or repetition of period. -/
structure Transfer (c : Cell) (p : ℝ) (c' : Cell) (p' : ℝ) (g : Met)
    (offset : ℝ) : Prop where
  left {a : Address} {s} : a.Valid c p g s → ∃ b, a.Match b s c p g c' p' g
  right {b : Address} {s} : b.Valid c' p' g s → ∃ a : Address, a.Match b s c p g c' p' g
  agreement {a b : Address} {s} : a.Match b s c p g c' p' g →
    a.Agreement b s c p g c' p' g offset
  pitch : p' * c'.pitch 0 = p * c.pitch 0
  /-- A common rotation (so intrinsic relative spin), for a fixed seam
  convention and a common label. -/
  spin (hs : c.Spins p g) (hs' : c'.Spins p' g) (s) (i j : ℤ) (label : ℝ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ a b : Address, a.i = i → b.i = j → a.Match b s c p g c' p' g →
        a.value c p s 0 = label → b.screen c' p' g s = Spin.rot (a.screen c p g s) z

/-- If the metric *germ* is unchanged along the bridge orbit and
the half ray, and the longitudinal chart gauge unchanged, the label
is unchanged (no offset). This doesn't require locality of chart
construction. -/
structure Privacy (c : Cell) (p : ℝ) (g : Met) (c' : Cell) (g' : Met) : Prop where
  agreement {a b : Address} {s} : a.Match b s c p g c' p g' →
    a.half c p g s {z | g =ᶠ[𝓝 z] g'} →
    a.Agreement b s c p g c' p g' 0
  spin (hs : c.Spins p g) (hs' : c'.Spins p g') (s) (i j : ℤ) (label : ℝ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ a b : Address, a.i = i → b.i = j → a.Match b s c p g c' p g' →
        a.half c p g s {z | g =ᶠ[𝓝 z] g'} → a.value c p s 0 = label →
        b.screen c' p g' s = Spin.rot (a.screen c p g s) z

end Cell

class TransferAPI : Prop where
  transfer {c p c' p' g} (hc : Cell.Pinned c p g) (hc' : Cell.Pinned c' p' g)
      (he : c.dir 0 = c'.dir 0) (k : ℕ) (hp : p' = (k:ℝ)*p) :
    ∃ d, c.Transfer p c' p' g d
  privacy {c p g c' g'} (hc : Cell.Pinned c p g) (hc' : Cell.Pinned c' p g')
      (he : c.dir 0 = c'.dir 0) (hz : c.win.z = c'.win.z) (hf : c.face = c'.face)
      (hu : Through g {z | g =ᶠ[𝓝 z] g'} 0 (c.dir 0) p) :
    c.Privacy p g c' g'
  /-- An open tube about a protected half and the bridge protects nearby addresses too. -/
  half_near {c p g} (hc : Cell.Pinned c p g) {s} {a : Address} (ha : a.Stays c p g s)
      {U} (ho : IsOpen U) (hp : ∀ z, z ∈ U ↔ z + tx p 0 ∈ U)
      (hu : Through g U 0 (c.dir 0) p) (hh : a.half c p g s U) :
    ∀ᶠ b in 𝓝 a, b.Stays c p g s → b.half c p g s U
  /-- Deep seam sampling when metrics agree on a prescribed small tube.
  Observe at the deep seam; the result still decodes using the *original*
  seam, so one can now apply privacy or move back to an observation. -/
  tiny {c p g s} {a : Address} {U}
      (hc : Cell.Pinned c p g) (ha : a.Stays c p g s)
      (hu : Through g (interior U) 0 (c.dir 0) p) :
    ∀ᶠ j in s.towards, ∀ {ι : Type} {l : Filter ι}
      {G : ι → Met} {C : ι → Cell} {A : ι → Address},
      (∀ᶠ i in l, (C i).Pinned p (G i) ∧ (C i).dir 0 = c.dir 0 ∧ EqOn (G i) g U ∧
        (A i).Stays c p g s) → TendsBox 1 l C c → Tendsto A l (𝓝 a) →
      let t := ((j:ℤ):ℝ) * p
      let Y := fun i => (A i).samples c p g s j
      let B := fun i => (C i).decode p (G i) s a.i t (Y i)
      Tendsto B l (𝓝 (a.atTime t)) ∧
        ∀ᶠ i in l,
          let e := (A i).atTime t
          e.Stays c p g s ∧ e.half c p g s {z | g =ᶠ[𝓝 z] G i} ∧
          (B i).Stays (C i) p (G i) s ∧
          ((B i).Valid (C i) p (G i) s ↔ (A i).Valid c p g s) ∧
          (B i).direction (C i) p (G i) s = e.direction c p g s

namespace Cell.Pinned
export TransferAPI (transfer privacy half_near tiny)
end Cell.Pinned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
