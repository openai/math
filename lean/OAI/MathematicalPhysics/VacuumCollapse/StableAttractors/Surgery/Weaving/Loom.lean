module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Train
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Exterior WKB problem data and grafts
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

set_option autoImplicit false

open scoped Price

open Set Filter
open scoped Topology

open Cyl ER Robust.Train

/-! ## A finite-regularity, finite-loss WKB theorem

[V] N3.
Criterion `Weaves n q`; existence of n for given q proved in WxFinish. -/

def τ := 2 * Real.pi

def Loops {E : Type} (f : X 4 × ℝ → E) : Prop :=
  ∀ x z, f (x, z+τ) = f (x, z)

def Dark (V : X 4 × ℝ → Ten ℝ) (x : X 4) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ z, V (y, z) = 0

/-- Pattern: global slow field; phase and profile for each tile.
Graft along tiles (including copies), as the oscillatory contribution
is to vanish near tile edges. -/
structure Cloth where
  b : TenF
  φ : Tube → ScalF
  V : Tube → X 4 × ℝ → Ten ℝ

def Cloth.packet (c : Cloth) (t : Tube) : Packet :=
  ⟨t, c.b, c.φ t, c.V t⟩

/-- Background metric and law on buffered cylinder, finite set of
tiles (optical tubes cut at logarithmic age), bound parameter `H`. -/
structure Loom where
  R : ℝ
  d : ℝ
  L : ℝ
  H : ℝ
  g : TenF
  law : Law
  tiles : Finset Tube

namespace Loom
open Extensions

variable (l : Loom)

/-- Stop radial corrections here. Inside ring (`.3d` band), across
rim radius `R` we're given an oscillatory solution; we can leave it
as-is for radius > stop. -/
def stop := l.R - 0.2*l.d

def ring := {x | |rad x - l.R| ≤ 0.30*l.d}

def ball := tube (l.R+l.d)

def echo (m : ℤ) (x : X 4) := x + X.cons (m*l.L) 0

def HasTile (x : X 4) (p : Tube × ℤ) : Prop :=
  p.1 ∈ l.tiles ∧ l.echo p.2 x ∈ p.1.image

def lit := {x | ∃ p, l.HasTile x p}

open Classical in
/-- Graft: value on each tile copied to all echoes; default elsewhere. -/
def graft {E : Type} (f : X 4 → E) (v : Tube → X 4 → E) (x : X 4) : E :=
  if h : ∃ p, l.HasTile x p then v h.choose.1 (l.echo h.choose.2 x) else f x

/-- Physical metric of a pattern. -/
def emit (k : ℝ) (c : Cloth) : TenF :=
  l.graft c.b (fun t => (c.packet t).wave k 0)

def wt (t : Tube) (x : X 4) : ℝ := Real.exp ((t.lo 0 - x 0)/2)

def hem (t : Tube) (x : X 4) : Prop :=
  x 0 = t.lo 0 ∨ t.hi 0 - 0.25 ≤ x 0 ∨ ¬ t.margin x l.H⁻¹

def Supported (f : TenF) : Prop := Periodic f l.L ∧ ∀ x, l.stop < rad x → f x = 0

/-- Tile geometry strengthens Train's Optical; e.g., we have eikonal
equations and chart inverse equations even as germs in neighborhoods
of each point. -/
structure Tile (t : Tube) : Prop extends t.Optical l.H l.g where
  left' : ∀ y ∈ t.box, t.coord ∘ t.param =ᶠ[𝓝 y] id
  right : ∀ x ∈ t.image, t.param ∘ t.coord =ᶠ[𝓝 x] id
  null' : ∀ x ∈ t.image, ∀ᶠ z in 𝓝 x, ∀ i,
    (tensor l.g z).inv.bil (grad4 (t.lab 0) z) (grad4 (t.lab i) z) = 0
  time' (y) : t.param y 0 = y 0
  wide (i) : l.H⁻¹ ≤ t.hi i - t.lo i
  start : ∀ x ∈ t.image, x 0 = t.lo 0 → l.R < rad x
  radius : ∀ x ∈ t.image, rad x < l.R+l.d
  inward : ∀ y ∈ t.box, l.stop ≤ rad (t.param y) → pd 0 (rad ∘ t.param) y ≤ - l.H⁻¹

structure Board : Prop where
  pos : 0 < l.L
  one : 1 ≤ l.H
  width : l.H⁻¹ ≤ l.d
  lo : 1 < l.R-l.d
  hi : l.R+l.d ≤ 2
  tile : ∀ t ∈ l.tiles, l.Tile t
  isolated : ∀ t ∈ l.tiles, ∀ u ∈ l.tiles, ∀ x ∈ t.image, ∀ m,
    l.echo m x ∈ u.image → u = t ∧ m = 0

abbrev frozen (b : TenF) := l.law.freeze b

abbrev drift (v : TenF) := (l.law.varFreeze l.g v).data

abbrev wave := (l.frozen l.g).eWave l.g

open scoped Matrix.Norms.Elementwise in
structure Standard : Prop extends l.Board where
  -- Keep natural periodic background condition (not needed directly).
  periodic : Periodic l.g l.L
  safe : ∀ x ∈ l.ball, ∀ a, ‖a - l.g x‖ ≤ l.H⁻¹ →
    Temporal (unpack a) ∧ temporalSize (unpack a) ≤ l.H
  solves : ∀ x ∈ l.ball, l.law.F l.g x = 0
  freq (b) : Periodic b l.L → Periodic (l.frozen b).data l.L
  quiet (b) (x) : 1 < rad x → (l.frozen b).data x = (l.frozen l.g).data x
  blind (a b) : EqOn a b l.litᶜ → l.frozen a = l.frozen b
  affine (a b) : ContinuousOn a l.ball → ContinuousOn b l.ball →
    (l.frozen a).data - (l.frozen b).data = l.drift (a-b)
  decay (s t : ℝ) (hst : s ≤ t) (e z) :
    Wave.RayStays l.wave.prin (Cyl.ball (l.R+l.d)) s t e z →
    ‖Wave.weightedTransport l.wave e 1 s t z‖ ≤ l.H * Real.exp (-0.9*(t-s))

/-- Background conditions: geometry, exact solution, feedback properties,
HF decay estimate, finite-order bounds and a supported solver. -/
structure Ready (k : ℝ) (n : ℕ) : Prop extends l.Standard where
  base : ∀ x ∈ l.ball, Jets n l.g x l.H ∧ Jets n (l.frozen l.g).data x l.H
  param : ∀ t ∈ l.tiles, ∀ y ∈ t.box, Jets n t.param y l.H
  coord : ∀ t ∈ l.tiles, ∀ x ∈ t.image, Jets n t.coord x l.H
  endWeight : ∀ t ∈ l.tiles, Real.exp ((t.lo 0 - t.hi 0)/2) ≤ (k^n)⁻¹
  channel (v A) : ContinuousOn v l.ball → 0 ≤ A → (∀ x ∈ l.ball, ‖v x‖ ≤ A) →
    ∀ x ∈ l.ball, Jets n (l.drift v) x (l.H*A)
  solver (m : ℕ) : 2 ≤ m → m ≤ n → ∀ (f : TenF) (A : ℝ), 0 ≤ A →
    l.Supported f → (∀ x, Jets (m+20) f x A) →
      ∃ u, l.Supported u ∧ (∀ x, Jets m u x (l.H*A)) ∧ EqOn (l.law.linF l.g u) f l.ball

structure Neat (c : Cloth) : Prop where
  periodic : Periodic c.b l.L
  loops : ∀ t ∈ l.tiles, Loops (c.V t)
  dark : ∀ t ∈ l.tiles, ∀ x ∈ t.image, l.hem t x → Dark (c.V t) x

/-- Pattern bounds in terms of amplitude `A`. -/
structure Tame (c : Cloth) (n : ℕ) (A : ℝ) : Prop extends l.Neat c where
  slow : ∀ x ∈ l.ball, Jets n (c.b - l.g) x A
  phase : ∀ t ∈ l.tiles, ∀ x ∈ t.image, Jets n (c.φ t - t.lab 0) x A
  fast : ∀ t ∈ l.tiles, ∀ x ∈ t.image, ∀ z, Jets n (c.V t) (x, z) (A * wt t x)

/-- Input matching the equations on ring. -/
structure Seed (k : ℝ) (n : ℕ) (c : Cloth) : Prop
    extends l.Tame c n (l.H * k ^ (-0.25 : ℝ)) where
  exact : ∀ x ∈ l.ring, l.law.F (l.emit k c) x = 0
  eik : ∀ t ∈ l.tiles, ∀ x ∈ l.ring ∩ t.image, |(c.packet t).eik x| ≤ (k^n)⁻¹

/-- Output, highly accurate out to rim and giving packet structure. -/
structure Final (k : ℝ) (q : ℕ) (seed c : Cloth) : Prop
    extends l.Tame c q (k ^ (-0.20 : ℝ)) where
  agree (x) : l.stop < rad x → l.emit k c x = l.emit k seed x
  low : ∀ x ∈ l.ball, Jets 1 (l.emit k c - l.g) x (k ^ (-0.15 : ℝ))
  high (m : ℕ) : m ≤ q → ∀ x ∈ l.ball, Jets m (l.emit k c) x (k^(m+1))
  resid : ∀ x ∈ tube l.R, Jets q (l.law.F (l.emit k c)) x (k ^ (-6000 : ℝ))
  packet : ∀ t ∈ l.tiles,
    (c.packet t).Models k l.H l.g (l.emit k c) (l.frozen (l.emit k c)) (tube l.R)

/-- Given `Ready` loom and `Seed` pattern (with loss small compared
to frequency), get `Final` pattern. -/
def Weaves (n q : ℕ) : Prop :=
  ∀ (l : Loom) (k : ℝ), n ≤ k → l.H^n ≤ k → l.Ready k n →
  ∀ (seed : Cloth), l.Seed k n seed → ∃ c, l.Final k q seed c

/-! ## Grafting API -/

variable {E : Type} {t : Tube} {x : X 4}

lemma echo_zero (x) : l.echo 0 x = x := by simp [echo]

lemma echo_add (m n : ℤ) (x) : l.echo m (l.echo n x) = l.echo (m+n) x := by
  simp only [echo, add_assoc, ← X.cons_add, zero_add, Int.cast_add, add_mul]
  rw [add_comm (n*l.L)]

lemma echo_cancel (m : ℤ) (x) : l.echo (-m) (l.echo m x) = x := by
  rw [echo_add, neg_add_cancel, echo_zero]

lemma rad_echo (m : ℤ) (x) : rad (l.echo m x) = rad x := by simp [rad, echo]

lemma time_echo (m : ℤ) (x) : l.echo m x 0 = x 0 + m*l.L := by simp [echo]

lemma cont_echo (m : ℤ) : Continuous (l.echo m) := continuous_id.add continuous_const

variable {l}

lemma periodic_echo {f : X 4 → E} (h : Periodic f l.L) (m : ℤ) (x) : f (l.echo m x) = f x :=
  h.int_mul m x

lemma HasTile.shift {p : Tube × ℤ} (h : l.HasTile x p) (m : ℤ) :
    l.HasTile (l.echo m x) (p.1, p.2-m) := by
  exact ⟨h.1, by simpa only [echo_add, sub_add_cancel] using h.2⟩

lemma lit_echo (m : ℤ) : l.echo m x ∈ l.lit ↔ x ∈ l.lit := by
  constructor
  · rintro ⟨p, hp⟩
    rw [← l.echo_cancel m x]
    exact ⟨_, hp.shift _⟩
  · rintro ⟨p, hp⟩
    exact ⟨_, hp.shift _⟩

lemma first_tile (ht : t ∈ l.tiles) (hx : x ∈ t.image) : l.HasTile x (t, 0) :=
  ⟨ht, by simpa only [echo_zero]⟩

lemma Tile.cpt (a : l.Tile t) : IsCompact t.image :=
  isCompact_Icc.image_of_continuousOn
    (fun _ hy => (a.param _ hy).smooth.continuousAt.continuousWithinAt)

lemma Tile.times (a : l.Tile t) (hx : x ∈ t.image) : x 0 ∈ Icc (t.lo 0) (t.hi 0) := by
  rcases hx with ⟨y, hy, rfl⟩
  rw [a.time']
  exact ⟨hy.1 0, hy.2 0⟩

namespace Board
variable (a : l.Board)
include a

lemma unique {p q : Tube × ℤ} (hp : l.HasTile x p) (hq : l.HasTile x q) : q = p := by
  obtain ⟨e, e'⟩ := a.isolated _ hp.1 _ hq.1 _ hp.2 _ (hq.shift p.2).2
  exact Prod.ext e (sub_eq_zero.mp e')

lemma finite_tiles (b c : ℝ) :
    {p : Tube × ℤ | ∃ x, x 0 ∈ Icc b c ∧ l.HasTile x p}.Finite := by
  have G (t : Tube) (ht : t ∈ l.tiles) :
      {m : ℤ | ∃ x, x 0 ∈ Icc b c ∧ l.HasTile x (t, m)}.Finite := by
    refine (finite_Icc ⌈(t.lo 0-c)/l.L⌉ ⌊(t.hi 0-b)/l.L⌋).subset ?_
    rintro m ⟨x, ⟨hb, hc⟩, _, hx⟩
    have hr := (a.tile _ ht).times hx
    change l.echo m x 0 ∈ _ at hr
    rw [time_echo] at hr
    exact ⟨Int.ceil_le.mpr ((div_le_iff₀ a.pos).mpr (by price only [hr, hc])),
      Int.le_floor.mpr ((le_div_iff₀ a.pos).mpr (by price only [hr, hb]))⟩
  refine (l.tiles.finite_toSet.biUnion (fun t ht => (G t ht).image (Prod.mk t))).subset ?_
  rintro ⟨t, m⟩ hp
  have ht : t ∈ l.tiles := by obtain ⟨x, _, e⟩ := hp; exact e.1
  exact mem_iUnion₂.mpr ⟨t, ht, m, hp, rfl⟩

lemma closed (p : Tube × ℤ) : IsClosed {x | l.HasTile x p} := by
  by_cases hp : p.1 ∈ l.tiles
  · simpa [HasTile, hp] using!
      (a.tile _ hp).cpt.isClosed.preimage (l.cont_echo p.2)
  · simp [HasTile, hp]

lemma local_tiles (x : X 4) :
    ∀ᶠ y in 𝓝 x, ∀ p, l.HasTile y p → l.HasTile x p := by
  have fin : LocallyFinite (fun p => {x | l.HasTile x p}) := by
    intro y
    refine ⟨_, (continuous_apply 0).continuousAt
      (Icc_mem_nhds (sub_lt_self _ one_pos) (lt_add_one _)), ?_⟩
    apply (a.finite_tiles _ _).subset
    rintro p ⟨z, hz, h⟩
    exact ⟨z, h, hz⟩
  exact (fin.eventually_subset a.closed x).mono (fun _ h _ hp => h hp)

lemma near_dark (hx : x ∉ l.lit) : ∀ᶠ y in 𝓝 x, y ∉ l.lit := by
  filter_upwards [a.local_tiles x] with y hy
  rintro ⟨p, h⟩
  exact hx ⟨p, hy p h⟩

lemma inside (ht : t ∈ l.tiles) (hx : x ∈ t.image)
    (hm : ¬ l.hem t x) : ∀ᶠ y in 𝓝 x, y ∈ t.image := by
  have q := a.tile _ ht
  have wide : 0 < l.H⁻¹ := inv_pos.mpr (zero_lt_one.trans_le a.one)
  have m : t.margin x l.H⁻¹ := of_not_not (fun h => hm (.inr (.inr h)))
  have z : t.coord x 0 = x 0 := by
    rw [← q.time' (t.coord x)]
    rw [show t.param (t.coord x) = x from (q.right x hx).eq_of_nhds]
  have nei : t.box ∈ 𝓝 (t.coord x) := by
    have d (i) : t.coord x i ∈ Ioo (t.lo i) (t.hi i) := by
      cases i using Fin.cases with
      | zero =>
        rw [z]
        exact ⟨(q.times hx).1.lt_of_ne (fun e => hm (.inl e.symm)),
          lt_of_not_ge (fun e => hm (.inr (.inl ((sub_le_self _ (by norm_num)).trans e))))⟩
      | succ j =>
        obtain ⟨e, g⟩ := m j
        unfold Tube.lab at e g
        price only [e, g, wide]
    rw [Tube.box, ← pi_univ_Icc]
    exact set_pi_mem_nhds finite_univ (fun i _ => Icc_mem_nhds (d i).1 (d i).2)
  filter_upwards [(q.coord _ hx).smooth.continuousAt nei, q.right x hx] with y hy hr
  exact ⟨_, hy, hr⟩

variable {f : X 4 → E} {v : Tube → X 4 → E}

lemma graft_here {p : Tube × ℤ} (h : l.HasTile x p) :
    l.graft f v x = v p.1 (l.echo p.2 x) := by
  unfold graft
  rw [dite_eq_left (show ∃ _, _ from ⟨_, h⟩)]
  rw [a.unique h (Exists.choose_spec _)]

omit a in
lemma graft_default (h : x ∉ l.lit) : l.graft f v x = f x :=
  dite_eq_right h

lemma graft_dark (h : x ∉ l.lit) : l.graft f v =ᶠ[𝓝 x] f :=
  (a.near_dark h).mono (fun _ => graft_default)

lemma graft_per (hf : Periodic f l.L) : Periodic (l.graft f v) l.L := by
  intro x
  rw [show x + _ = l.echo 1 x by simp [echo]]
  by_cases h : x ∈ l.lit
  · obtain ⟨p, hp⟩ := h
    rw [a.graft_here hp, a.graft_here (hp.shift 1)]
    simp [echo_add]
  · rw [graft_default h, graft_default ((lit_echo _).not.mpr h), periodic_echo hf]

/-- Exact germ formula, even at tile edges, given agreement there. -/
lemma graft_tile (ht : t ∈ l.tiles) (hx : x ∈ t.image)
    (he : l.hem t x → v t =ᶠ[𝓝 x] f) : l.graft f v =ᶠ[𝓝 x] v t := by
  by_cases hm : l.hem t x
  · filter_upwards [a.local_tiles x, he hm] with y hy hfg
    by_cases hl : y ∈ l.lit
    · obtain ⟨p, hp⟩ := hl
      obtain rfl := a.unique (first_tile ht hx) (hy _ hp)
      rw [a.graft_here hp]
      simp [echo_zero]
    · rw [graft_default hl, hfg]
  · filter_upwards [a.inside ht hx hm] with y hy
    rw [a.graft_here (first_tile ht hy)]
    simp [echo_zero]

end Board

lemma emit_dark (a : l.Board) (hx : x ∉ l.lit) (k c) : l.emit k c =ᶠ[𝓝 x] c.b :=
  a.graft_dark hx

namespace Neat
variable {c : Cloth} (h : l.Neat c)
include h

lemma emit_per (a : l.Board) (k) : Periodic (l.emit k c) l.L :=
  a.graft_per h.periodic

lemma emit_tile (a : l.Board) (ht : t ∈ l.tiles) (hx : x ∈ t.image) (k) :
    l.emit k c =ᶠ[𝓝 x] (c.packet t).wave k 0 := by
  refine a.graft_tile ht hx ?_
  intro hm
  filter_upwards [h.dark _ ht _ hx hm] with y hy
  simp [Cloth.packet, Packet.wave, hy]

end Neat

lemma Board.Hpos (a : l.Board) : 0 < l.H := zero_lt_one.trans_le a.one
lemma Board.dpos (a : l.Board) : 0 < l.d := (inv_pos.mpr a.Hpos).trans_le a.width
lemma Board.stop_one (a : l.Board) : 1 < l.stop := by
  unfold stop; price only [a.dpos, a.lo]

lemma wt_pos (t : Tube) (x) : 0 < wt t x := Real.exp_pos _

lemma Tile.wt_le (a : l.Tile t) (hx : x ∈ t.image) : wt t x ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (a.times hx).1) (by norm_num))

/-! ## Optical propagation support -/

lemma in_box_time (hx : x ∈ t.box) {s} (hs : s ∈ Icc (t.lo 0) (t.hi 0)) :
    X.cons s (X.tail x) ∈ t.box := by
  rw [Tube.box, ← pi_univ_Icc] at hx ⊢
  intro i hi
  cases i using Fin.cases
  · simpa only [X.cons_zero]
  · rw [X.cons_succ]; exact hx _ trivial

lemma in_box {y : X 3} {s v} (hx : X.cons v y ∈ t.box) (hs : s ∈ Icc (t.lo 0) v) :
    X.cons s y ∈ t.box := by
  simpa using in_box_time hx ⟨hs.1, hs.2.trans (by simpa using hx.2 0)⟩

lemma Tile.past_stop (a : l.Tile t) (h : l.Board)
    {y : X 3} {s v} (hx : X.cons v y ∈ t.box) (hs : s ∈ Icc (t.lo 0) v)
    (hr : l.stop < rad (t.param (X.cons v y))) : l.stop < rad (t.param (X.cons s y)) := by
  let r u := rad (t.param (X.cons u y))
  have box : ∀ z ∈ Icc s v, X.cons z y ∈ t.box :=
    fun _ hz => in_box hx ⟨hs.1.trans hz.1, hz.2⟩
  have c : ContinuousOn r (Icc s v) :=
    fun z hz => (continuous_rad.continuousAt.comp
      (((a.param _ (box z hz)).smooth.continuousAt).comp (f := fun u => X.cons u y)
        (continuousAt_id.xcons continuousAt_const))).continuousWithinAt
  obtain ⟨z, hz, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs.2) c
  have zp : l.stop < r z := hr.trans_le (hm (right_mem_Icc.mpr hs.2))
  rcases hz.1.eq_or_lt with e|e
  · rwa [e]
  have db := DifferentiableAt.along_time (((rad_cAt (k := 1) (zero_lt_one.trans
    (h.stop_one.trans zp))).differentiableAt (by decide)).comp
    (X.cons z y) ((a.param _ (box z hz)).smooth.differentiableAt (by decide)))
  have neg := (a.inward _ (box z hz) zp.le).trans_lt (neg_lt_zero.mpr (inv_pos.mpr h.Hpos))
  have dh := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos
    db.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc s v).segment_subset hz (left_mem_Icc.mpr hs.2)))
  exact False.elim (dh.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr e) neg))

/-! ## Threshold reduction to all-orders symbol calculus -/

variable {k : ℝ} {n m : ℕ}

lemma jets_mono {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {B A : ℝ}
    (h : Jets n f x A) (hm : m ≤ n) (hb : A ≤ B := by exact le_rfl) : Jets m f x B :=
  ⟨h.smooth.of_le (by exact_mod_cast hm), fun w hw => (h.bound w (hw.trans hm)).trans hb⟩

lemma Ready.mono (h : l.Ready k n) (hk : 1 ≤ k) (hm : m ≤ n) : l.Ready k m where
  toStandard := h.toStandard
  base x hx := ⟨jets_mono (h.base x hx).1 hm, jets_mono (h.base x hx).2 hm⟩
  param t ht y hy := jets_mono (h.param t ht y hy) hm
  coord t ht y hy := jets_mono (h.coord t ht y hy) hm
  endWeight t ht := (h.endWeight t ht).trans (by gcongr)
  channel v A hv hA hb x hx := jets_mono (h.channel v A hv hA hb x hx) hm
  solver i hi hmi := h.solver i hi (hmi.trans hm)

lemma Seed.mono {c} (h : l.Seed k n c) (hk : 1 ≤ k) (hm : m ≤ n) : l.Seed k m c where
  toNeat := h.toNeat
  slow x hx := jets_mono (h.slow x hx) hm
  phase t ht x hx := jets_mono (h.phase t ht x hx) hm
  fast t ht x hx z := jets_mono (h.fast t ht x hx z) hm
  exact := h.exact
  eik t ht x hx := (h.eik t ht x hx).trans (by gcongr)

end Loom

/-- All (standard) orders, H sub-power. -/
structure Rich (l : ℋ Loom) (K : Scale) : Prop where
  ready (n : ℕ) : Ev (l.Ready K.val n)
  subpower : K.Bd 0 l.H

/-- Synthesis of the finite theorem from the all-orders regime:
if no threshold works, counterexamples at increasing orders produce a
counterexample there. -/
theorem uniform (q : ℕ)
    (hw : ∀ (l : ℋ Loom) (K : Scale) (seed : ℋ Cloth), Rich l K →
      (∀ n : ℕ, Ev (l.Seed K.val n seed)) →
      ∃ c : ℋ Cloth, Ev (l.Final K.val q seed c)) :
    ∃ n, q + 10 ≤ n ∧ Loom.Weaves n q := by
  by_contra hh
  let N (i : ℕ) := i + q + 10
  have bad (i : ℕ) : ¬ Loom.Weaves (N i) q :=
    fun h => hh ⟨_, by unfold N; omega, h⟩
  unfold Loom.Weaves at bad
  push Not at bad
  choose l k hk hsub hr seed hs hf using bad
  have big (i) : 1 < k i := (show (1 : ℝ) < N i by unfold N; price only []).trans_le (hk i)
  have grows (n) : Ev (n ≤ N Cur.n) := (Ev.le_n n).mono fun h => h.trans (by unfold N; omega)
  let K : Scale := {
    val := k Cur.n
    one_lt := big _
    large := by
      intro c
      obtain ⟨n, hn⟩ := exists_nat_gt c
      evt [grows n] with hi
      exact hn.le.trans ((Nat.cast_le.mpr hi).trans (hk _)) }
  have rich : Rich (l Cur.n) K := by
    constructor
    · intro n
      evt [grows n] with hi
      exact (hr _).mono (big _).le hi
    · intro c hc
      obtain ⟨n, hn⟩ := exists_nat_gt (1/c)
      evt [grows n] with hi
      have hp := (hr Cur.n).one
      rw [Real.norm_eq_abs, abs_of_pos (by price only [hp])]
      have hx : 1 ≤ (N Cur.n:ℝ) * c :=
        (div_le_iff₀ hc).mp (hn.le.trans (Nat.cast_le.mpr hi))
      calc (l Cur.n).H
        _ ≤ (l Cur.n).H ^ ((N Cur.n:ℝ)*c) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hp hx
        _ = ((l Cur.n).H ^ N Cur.n) ^ c := Real.rpow_natCast_mul (by price only [hp]) _ _
        _ ≤ K.val ^ c := Real.rpow_le_rpow (by positivity) (hsub _) hc.le
  have ev (n : ℕ) : Ev ((l Cur.n).Seed K.val n (seed Cur.n)) := by
    evt [grows n] with hi
    exact (hs _).mono (big _).le hi
  obtain ⟨c, hc⟩ := hw (l Cur.n) K (seed Cur.n) rich ev
  apply Ev.const_iff.mp
  evt [hc]
  exact hf _ _ hc

/-- `⊲` feeds an `Ev` argument (e.g., to constructors). -/
lemma feed {P Q : ℋ Prop} (h : Ev (P → Q)) (p : Ev P) : Ev Q := p.mp h

scoped infixl:60 " ⊲ " => feed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving
