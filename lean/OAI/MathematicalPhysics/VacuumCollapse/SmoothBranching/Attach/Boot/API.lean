module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Defs

/-!
# Temporal and side markings of an exterior band

Supply the reference middle of an exterior, from the bottom (rounded
fold) to the top ("gate") entering the final outlier segment near Scri.
Input: actual geometry there, with provisional side collar trimming the
postregion. Output: the product chart of Middle.Base, with gate bridge,
on a possibly adjusted domain.

This uses flexibilities of the middle setup: we need not transport a
specific angular marking, nor arrange an optical label all across a slab.
In the closed-cone construction we will transport it where necessary,
in particular through label zero. In the crease, the side instead
retains a prescribed spacelike stop during part of the evolution.
Strict side control still lets us use temporal evolution from bottom to
gate without restarting for the crease.

Compare exterior product choices and marking arguments in Ge4, Iq2,
Ak; also Ie2 for crease collars.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Boot

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise

/-- Hosts the band, in coordinates `p=(s,y)`, with metric `g` (physical).
Bottom marked by spatial `z` (with relabeling `x`: `z ↦ y`); top by far
DN coordinates `(Y, ζ)` via `Δ`, where `h` is the far conformal metric.

Side label `l` matches far logarithmic null time on the gate through
the collar (`[lo,hi]`). Away from high markings labels can be
artificial. The geometry is exactly static sufficiently far out. -/
structure Band where
  K : Set (V 4)
  g : V 4 → Mat 4 4
  b : V 3 → ℝ
  x : V 3 ≃ₜ V 3
  Y : V 4 → ℝ
  G : ℝ
  Δ : OpenPartialHomeomorph (V 4) (V 4)
  h : V 4 → Mat 4 4
  m : ℝ
  R : ℝ
  closed : Bool
  l : V 4 → ℝ
  low : ℝ
  lo : ℝ
  last : ℝ
  hi : ℝ
  /-- Tilt mask on the side collar, 1 through the light parts. -/
  P : V 4 → ℝ

namespace Band
variable (D : Band)

/-- Time adjusted to the bottom graph. -/
def β (p : V 4) := p 0 - D.b (sp p)

/-- Bottom marking. -/
def mark (z : V 3) := tx (D.b (D.x z)) (D.x z)

def slice : Data :=
  Coord.sliceData
    (Coord.pullback (fun p => tx (p 0 + D.b (sp p)) (sp p)) D.g) 0

/-- Height of final side strip. -/
def cut := (D.last + D.hi) / 2

def gate := {p | p ∈ D.K ∧ D.Y p = D.G}

def cone (p : V 4) := Cone.ofSlice (D.g p)

structure TailAt (p : V 4) : Prop where
  low : D.l p ≤ D.low
  bottom : D.b =ᶠ[𝓝 (sp p)] fun y => Static.B D.m D.R y - Static.F D.m y
  Y : D.Y =ᶠ[𝓝 p] fun q => Static.B D.m D.R (sp q) - q 0
  metric : D.g =ᶠ[𝓝 p] Coord.pullback (Static.bend D.m D.R) (Far.phys (Static.h D.m))
  far : p ∈ D.gate → sp (D.Δ p) = sp p

structure GateAt (k : ℕ) (p : V 4) : Prop where
  source : p ∈ D.Δ.source
  cd : ContDiffAt ℝ k D.Δ p
  det : (jacmat D.Δ p).det ≠ 0
  metric : D.g =ᶠ[𝓝 p] Coord.pullback D.Δ (Far.phys D.h)
  y : D.Y =ᶠ[𝓝 p] fun q => D.Δ q 0
  label : D.l p = Far.t (D.Δ p) ∨ D.l p < D.lo ∧ Far.t (D.Δ p) < D.lo

/-- Specifications on the side collar. -/
structure CollarAt (k : ℕ) (p : V 4) : Prop where
  cd : ContDiffAt ℝ k D.l p
  mono : (D.cone p).mono (grad D.l p)
  cross : sp (grad D.l p) ≠ 0
  mask : ContDiffAt ℝ k D.P p ∧ D.P p ∈ Icc 0 1
  safe : (D.cone p).temporal (grad D.l p) ∨ ∀ᶠ q in 𝓝 p, D.P q = 1
  optical : D.closed = true ∨ p ∈ D.gate → ∀ᶠ q in 𝓝 p, Bichar.Optical D.g D.l q
  flat : D.closed = false → D.β p = 0 → ∀ᶠ x in 𝓝 (sp p), D.b x = D.b (sp p)

structure Ok (k : ℕ) : Prop where
  low_lo : D.low < D.lo
  lo_last : D.lo < D.last
  positive : 0 < D.last
  gap : D.last < D.hi
  neg : D.closed = true → D.lo < 0
  mass : 0 ≤ D.m
  shelf : 0 < D.R
  pos : 0 < D.G
  bound : D.G ≤ 1
  -- Shape with vacuum neighborhood
  compact (r : ℝ) : IsCompact {p | p ∈ D.K ∧ rad (sp p) ≤ r}
  local_iff {p} : p ∈ D.K →
    ∀ᶠ q in 𝓝 p, q ∈ D.K ↔ 0 ≤ D.β q ∧ D.G ≤ D.Y q ∧ D.l q ≤ D.hi
  vac {p} : p ∈ D.K → ∀ᶠ q in 𝓝 p, Middle.VacAt k D.g q
  cont {p} : p ∈ D.K → ∀ᶠ q in 𝓝 p, ContinuousAt D.l q
  cd_y {p} : p ∈ D.K → ContDiffAt ℝ k D.Y p
  cd_b : ContDiff ℝ k D.b
  -- Spacelike faces
  base {p} : p ∈ D.K → D.β p = 0 → (D.cone p).temporal (grad D.β p)
  top {p} : p ∈ D.gate → (D.cone p).temporal (-grad D.Y p)
  apart {p} : p ∈ D.gate → 0 < D.β p
  -- Collar and bottom marking
  collar {p} : p ∈ D.K → D.lo ≤ D.l p → D.CollarAt k p
  cd_x : ContDiff ℝ ∞ D.x
  cd_inv : ContDiff ℝ ∞ D.x.symm
  zero : D.mark 0 ∉ D.K
  radial {z} : D.mark z ∈ D.K → D.low < D.l (D.mark z) →
    ContDiffAt ℝ k D.l (D.mark z) ∧ fderiv ℝ (D.l ∘ D.mark) z z < 0
  -- Gate bridge
  bridge {p} : p ∈ D.gate → D.GateAt k p
  image : D.Δ '' D.gate = {q | q 0 = D.G ∧ sp q ≠ 0 ∧ Far.t q ≤ D.hi}
  dn {ζ} : ζ ∈ Middle.outside D.hi → ∀ᶠ q in 𝓝 (tx D.G ζ), Far.DN (D.h q) q
  -- Exact bent-static tail
  reaches : ∃ r, ∀ z, r < rad z → D.x z = z ∧ D.mark z ∈ D.K
  tail : ∃ r, ∀ p ∈ D.K, r < rad (sp p) → D.TailAt p

end Band

/-- Reference product, with final label and map from middle to host. -/
structure Web where
  B : Middle.Base
  L : V 4 → ℝ
  trail : OpenPartialHomeomorph (V 4) (V 4)

/-- The whole trimmed product. -/
def Web.slab (w : Web) := {p | p 0 ∈ Icc (0 : ℝ) 1 ∧ w.B.A (sp p) ≤ w.B.hi}

namespace Band
variable (D : Band)

/-- Middle to DN. -/
def bridge (w : Web) := w.trail.trans D.Δ

/-- Where labels are high enough to matter they agree. -/
def matchLabel (a b : ℝ) := a = b ∨ a < D.lo ∧ b < D.lo

namespace matchLabel
variable {D : Band} {a b c : ℝ}

lemma eq_left (h : D.matchLabel a b) (ha : D.lo ≤ a) : a = b :=
  h.resolve_right (fun h => h.1.not_ge ha)

protected lemma symm (h : D.matchLabel a b) : D.matchLabel b a :=
  h.imp Eq.symm And.symm

lemma eq_right (h : D.matchLabel a b) (hb : D.lo ≤ b) : a = b :=
  (h.symm.eq_left hb).symm

protected lemma trans (h : D.matchLabel a b) (h' : D.matchLabel b c) : D.matchLabel a c := by
  rcases h with e | h
  · exact e.symm ▸ h'
  rcases h' with rfl | h'
  · exact Or.inr h
  exact Or.inr ⟨h.1, h'.2⟩

lemma le_iff (h : D.matchLabel a b) (hc : D.lo ≤ c) : a ≤ c ↔ b ≤ c := by
  rcases h with rfl | h
  · exact Iff.rfl
  exact iff_of_true (h.1.le.trans hc) (h.2.le.trans hc)

lemma eq_iff (h : D.matchLabel a b) (hc : D.lo ≤ c) : a = c ↔ b = c := by
  rcases h with rfl | h
  · exact Iff.rfl
  exact iff_of_false (h.1.trans_le hc).ne (h.2.trans_le hc).ne

end matchLabel

structure TrailAt (k : ℕ) (w : Web) (p : V 4) : Prop where
  source : p ∈ w.trail.source
  cd : ContDiffAt ℝ k w.trail p
  det : (jacmat w.trail p).det ≠ 0
  cone : ∀ᶠ q in 𝓝 p,
    Cone.ofSlice (w.B.gm q) = (D.cone (w.trail q)).pull (jacmat w.trail q)
  label : D.matchLabel (w.B.A (sp p)) (w.L (w.trail p))
  top : p 0 = 1 ↔ w.trail p ∈ D.gate

structure Tilt (k : ℕ) (ε : ℝ) (L : V 4 → ℝ) : Prop where
  cont {p} : p ∈ D.K → ∀ᶠ q in 𝓝 p, ContinuousAt L q
  small {p} : p ∈ D.K → L p ∈ Icc (D.l p - ε) (D.l p)
  top {p} : p ∈ D.gate → L p = D.l p
  fixed {p} : p ∈ D.K → D.P p = 0 → L p = D.l p
  zero {p} : p ∈ D.K → (L p = 0 ↔ D.l p = 0)
  late {p} : p ∈ D.K → D.last ≤ L p →
    ContDiffAt ℝ k L p ∧ (D.cone p).temporal (grad L p)

structure Result (k : ℕ) (ε : ℝ) (w : Web) : Prop where
  lo : w.B.lo = D.lo
  last : w.B.last = D.last
  hi : w.B.hi = D.cut
  gate : w.B.G = D.G
  far : w.B.h = D.h
  ok : w.B.Ok 1 k
  static : w.B.StaticTail D.m
  bridge {z} : w.B.A z ≤ w.B.hi →
    tx 1 z ∈ (D.bridge w).source ∧
    Middle.BridgeAt k 1 D.G w.B.Z w.B.gm (Far.phys D.h) (D.bridge w) z
  optical {p} : D.closed = true → p ∈ w.slab → w.B.A (sp p) = 0 →
    ∀ᶠ q in 𝓝 p, Bichar.Optical w.B.gm (w.B.A ∘ sp) q
  tilt : D.Tilt k ε w.L
  bottom {z} : w.B.A z ≤ w.B.hi ↔ D.mark z ∈ D.K ∧ w.L (D.mark z) ≤ w.B.hi
  mark {z} : w.B.A z ≤ w.B.hi → w.trail (tx 0 z) = D.mark z
  data {z} : w.B.A z ≤ w.B.hi →
    Coord.sliceData w.B.gm 0 z = D.slice.pullback D.x z
  trail {p} : p ∈ w.slab → D.TrailAt k w p
  image : w.trail '' w.slab = {p | p ∈ D.K ∧ w.L p ≤ w.B.hi}
  tail : ∃ r, ∀ p ∈ w.slab, r < rad (sp p) →
    w.trail =ᶠ[𝓝 p] Static.bend D.m D.R ∘ Middle.ramp D.m D.G

end Band

class API : Prop where
  run {D : Band} {k : ℕ} (hk : 10 ≤ k) (ok : D.Ok (k + 10))
      {ε : ℝ} (he : 0 < ε) :
    ∃ w, D.Result k ε w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Boot
