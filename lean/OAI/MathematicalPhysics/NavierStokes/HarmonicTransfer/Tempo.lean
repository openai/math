module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DuoBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CellCaps
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryGeometry
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packet.Pays.CostAlgebraAboutOne
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.Analysis.AsymptoticField.Ultrametric


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.AxisymmetricTransport.Forge

open Analysis.AsymptoticField Packet Memory
open scoped FastPack

variable [Scale]

section Time
/-! ## Solver scales -/

/-- Timescale parameter; formulas saturated at the minimum solver
timescale if the norm is smaller. -/
structure Clock where
  scale : 𝓡

namespace Clock

variable (c : Clock)

def r := max (‖B‖ / ‖sig‖) ‖c.scale‖

/-- Spatial length scale. -/
def length :=
  max c.r (min ‖L0‖ (‖P‖ * max c.r ‖Qcut‖))

/-- Temporal derivative rate. -/
def σ := ‖B‖ / c.r

/-- Axial derivative rate. -/
def k := ‖B‖ / c.length

/-- Enlarged axial rate to cover inertial effects through focusing. -/
def μ := ‖B‖ / max (‖P‖ * ‖Qcut‖) (c.r / ‖P‖ ^ 2)

theorem r_pos : 0 < c.r := by cost_le
theorem σ_pos : 0 < c.σ := by cost_le
theorem k_pos : 0 < c.k := by cost_le

def dir : Set TZ :=
  {d | ‖d‖ ≤ c.σ⁻¹} ×ˢ {d | ‖d‖ ≤ c.k⁻¹}

def dirY : Set TZY :=
  c.dir ×ˢ {d | ‖d‖ ≤ ‖P‖⁻¹}

def dirQ : Set TZYQ :=
  c.dirY ×ˢ {d | ‖d‖ ≤ ‖B‖⁻¹}

theorem dir_zero : 0 ∈ c.dir := by simp [dir, c.σ_pos.le, c.k_pos.le]

theorem dirY_zero : 0 ∈ c.dirY :=
  ⟨c.dir_zero, by simp [Real.exp_nonneg]⟩

theorem dirQ_zero : 0 ∈ c.dirQ :=
  ⟨c.dirY_zero, by simp [Real.exp_nonneg]⟩

theorem cap_dir (w : Span) : w.slab.cap ⊆ c.dir :=
  fun _ hv => ⟨le_trans hv.1 (by cost_le : ‖K‖⁻¹ ≤ c.σ⁻¹),
    le_trans hv.2 (by cost_le : ‖K‖⁻¹ ≤ c.k⁻¹)⟩

theorem cap_dirY (w : Span) : w.slab.ySlab.cap ⊆ c.dirY :=
  fun _ hv => ⟨c.cap_dir _ hv.1, le_trans hv.2 (by tfast : yBand.radius ≤ ‖P‖⁻¹)⟩

theorem cap_dirQ (w : Span) [CellCap w.slab] : w.slab.qSlab.cap ⊆ c.dirQ :=
  fun _ hv => ⟨c.cap_dirY _ hv.1, le_trans hv.2
    ((CellCap.radius_le (a := w.slab)).trans (by tfast : qBand.margin ≤ ‖B‖⁻¹))⟩

end Clock

/-- Focus chart (used in the wide setting only). -/
def chart : Chart where
  per := 0
  B := ‖B‖
  y := ‖P‖⁻¹
  base := ‖Qcut‖
  mode := some ‖L0‖
  per_big := Or.inl rfl
  one_lt_B := by tfast
  B_le := by tfast
  cap_y := by tfast
  y_le := by tfast
  base_big := by tfast
  base_eq := by simp

variable [Challenge]

def tick (t : 𝓡) : Clock where
  scale := if Challenge.goal = .wide then cpowN (Real.log (chart.S t)) else 0

namespace Short

variable (hn : Challenge.goal = .narrow)

include hn

theorem tick_eq (t : 𝓡) : tick t = ⟨0⟩ := by unfold tick; rw [ite_eq_right (by rw [hn]; decide)]

theorem σ (t : 𝓡) : (tick t).σ = ‖sig‖ := by rw [tick_eq hn]; tfast

end Short

namespace Extended

variable (hw : Challenge.goal = .wide)

include hw

theorem raw (t : 𝓡) : ‖(tick t).scale‖ = chart.S t := by
  unfold tick
  simp only [ite_eq_left hw, norm_cpowN, Real.exp_log (chart.S_pos t)]

theorem r (t : 𝓡) : (tick t).r = chart.S t := by
  rw [Clock.r, raw hw]
  exact max_eq_right ((show ‖B‖ / ‖sig‖ ≤ chart.base by tfast).trans (chart.base_le_S t))

theorem σ (t : 𝓡) : (tick t).σ = chart.τ t := by rw [Clock.σ, r hw]; rfl

theorem length (x : TZ) : (tick x.1).length = chart.Z x := by
  rw [Clock.length, r hw, max_eq_left (show ‖Qcut‖ ≤ chart.S x.1 from chart.base_le_S _),
    min_comm]
  rfl

theorem k (x : TZ) : (tick x.1).k = chart.ζ x := by rw [Clock.k, length hw]; rfl

theorem dir (x : TZ) : (tick x.1).dir = chart.dir x := by rw [Clock.dir, σ hw, k hw]; rfl

theorem dirY (x : TZY) : (tick x.1.1).dirY = chart.dirY x := by rw [Clock.dirY, dir hw]; rfl

theorem dirQ (x : TZYQ) : (tick x.1.1.1).dirQ = chart.dirQ x := by
  rw [Clock.dirQ, dirY hw]
  rfl

end Extended

theorem stable {t t'} (h : ‖t' - t‖ ≤ (tick t).σ⁻¹) : tick t' = tick t := by
  cases hw : Challenge.goal with
  | narrow => rw [Short.tick_eq hw, Short.tick_eq hw]
  | wide =>
    rw [Extended.σ hw] at h
    unfold tick
    rw [chart.S_stable (h.trans_lt (chart.inv_τ_lt t))]

/-- Where evolution equations hold. Tested only on the domain of our slab. -/
def live := timeTile.dom ∪ FocusingFixedPoint.win.tile.dom

namespace Extended

omit [Challenge]

variable {t : 𝓡}

theorem norm_lo : ‖Nom.win.lo‖ = ‖Dawn‖ := by
  change ‖-(4 * Dawn)‖ = _
  rw [norm_neg, norm_mul, norm_ofNat_col, one_mul]

private theorem norm_hi : ‖Nom.win.hi‖ < ‖Dawn‖ :=
  Time.norm_stop.trans_lt norm_emissionTimescale_lt_Dawn

theorem norm_length : ‖Nom.win.hi - Nom.win.lo‖ = ‖Dawn‖ :=
  Nom.win.length_norm norm_lo norm_hi

theorem time_le (ht : t ∈ Nom.win.tile.dom) : ‖t‖ ≤ ‖Dawn‖ :=
  Nom.win.bound ht norm_lo.le norm_hi.le

theorem time_pos (ht : t ∈ Nom.win.tile.dom) (hp : 0 < t) : ‖t‖ ≤ ‖emissionTimescale‖ := by
  rcases le_total t Time.stop with h | h
  · exact (norm_mono hp.le h).trans_eq Time.norm_stop
  exact um_pass ((Nom.win.right ht h).trans Time.radius_lt.le) Time.norm_stop.le

theorem time_ok : chart.TimeOK Nom.win where
  good _ ht := ⟨fun hp => (time_pos ht hp).trans (by tfast), by simp [chart]⟩
  bound _ ht := (max_le (time_le ht) (by tfast)).trans_eq norm_length.symm

theorem small : Nom.win.Small := by
  unfold Span.Small
  rw [norm_length]
  tfast

open ThroughLayer.Segment in
theorem covers (ht : t ∈ live) : t ∈ Nom.win.tile.dom ∧ Nom.win.fade t = 1 := by
  obtain ⟨s, ⟨l, u⟩, d⟩ : t ∈ full.tile.dom :=
    Set.union_subset last_sub_full (sub_full .pre) ht
  change -(2 * Dawn) ≤ s at l
  have lo : Nom.win.lo = -(4 * Dawn) := rfl
  have pos := ThroughLayer.dawn_pos.le
  refine ⟨⟨s, ⟨by linarith, u⟩, d⟩, Nom.win.fade_one ?_⟩
  have hi : Nom.win.hi < Dawn := col_lt pos norm_hi
  have diff := col_lt pos ((um_symm d).trans_lt (Time.radius_lt.trans norm_emissionTimescale_lt_Dawn))
  linarith

end Extended

/-- Scope for the fixed point: the choice of a tile for the construction.
A specific cell cap is not important, given the bounds indicated here. -/
class Scope (w : Span) [CellCap w.slab] : Prop where
  short : Challenge.goal = .narrow → w = Span.last
  extended : Challenge.goal = .wide → w = Nom.win
  small : w.Small

omit [Challenge] in
@[reducible] scoped instance lastCap : CellCap Span.last.slab :=
  inferInstanceAs (CellCap slab)

theorem short_scope (hn : Challenge.goal = .narrow) : Scope Span.last where
  short _ := rfl
  extended h := by rw [hn] at h; contradiction
  small := by
    unfold Span.Small
    have l := um_sub Time.norm_stop.le Time.norm_start.le
    apply (mul_le_mul_of_nonneg_left l (by tfast)).trans
    tfast

theorem extended_scope (hw : Challenge.goal = .wide) : Scope Nom.win where
  short h := by rw [hw] at h; contradiction
  extended _ := rfl
  small := Extended.small

variable (w : Span) [CellCap w.slab] [Scope w]

theorem square : w.slab.SquareOK (fun x => (tick x.1).σ) (fun x => (tick x.1).k) := by
  cases h : Challenge.goal with
  | narrow =>
    rw [Scope.short (w := w) h, Span.last_slab]
    simp_rw [Short.σ h, Short.tick_eq h]
    exact ⟨Panel.rate_sig, Panel.rate_z (Clock.k_pos _), fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  | wide =>
    rw [Scope.extended (w := w) h]
    simp_rw [Extended.σ h, Extended.k h]
    exact chart.squareOK _ Extended.time_ok.bound

variable {w} {s t : 𝓡}

theorem time_le (ht : t ∈ w.tile.dom) : ‖t‖ ≤ (tick t).r := by
  cases h : Challenge.goal with
  | narrow =>
    rw [Scope.short (w := w) h] at ht
    exact (Time.norm_le ht).trans (by cost_le)
  | wide =>
    rw [Extended.r h]
    exact chart.norm_le_S t

theorem horizon (ht : t ∈ w.tile.dom) : ‖(tick t).scale‖ ≤ ‖Dawn‖ := by
  cases h : Challenge.goal with
  | narrow => rw [Short.tick_eq h]; tfast
  | wide =>
    rw [Extended.raw h, ← Extended.norm_length]
    rw [Scope.extended (w := w) h] at ht
    exact Extended.time_ok.bound t ht

theorem flow (ht : t ∈ w.tile.dom) (hs : s ∈ Set.uIcc w.lo t) :
    ‖(tick t).scale‖ ≤ ‖(tick s).scale‖ := by
  cases h : Challenge.goal with
  | narrow => rw [Short.tick_eq h, Short.tick_eq h]
  | wide =>
    rw [Extended.raw h, Extended.raw h]
    rw [Scope.extended (w := w) h] at ht hs
    exact Extended.time_ok.earlier ht hs

end Time

/-! ## Prices -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]

variable (X) in
/-- Price frames: timed products and their symbol boxes. -/
class Fabric where
  time : X → 𝓡
  dirs : Clock → Set X
  zero (c) : 0 ∈ dirs c
  et (c t) : ‖t‖ ≤ c.σ⁻¹ → (t : 𝓡) • Frame.et ∈ dirs c
  ez (c t) : ‖t‖ ≤ c.k⁻¹ → (t : 𝓡) • Frame.ez ∈ dirs c

attribute [reducible] Fabric.time Fabric.dirs

@[reducible]
instance : Fabric TZ where
  time := Prod.fst
  dirs := Clock.dir
  zero := Clock.dir_zero
  et c t h := by simp [Frame.et_base, Clock.dir, h, c.k_pos.le]
  ez c t h := by simp [Frame.ez_base, Clock.dir, h, c.σ_pos.le]

@[reducible]
instance : Fabric TZY where
  time x := x.1.1
  dirs := Clock.dirY
  zero := Clock.dirY_zero
  et c t h := ⟨Fabric.et c t h, by simp [Frame.et_prod, Real.exp_nonneg]⟩
  ez c t h := ⟨Fabric.ez c t h, by simp [Frame.ez_prod, Real.exp_nonneg]⟩

@[reducible]
instance : Fabric TZYQ where
  time x := x.1.1.1
  dirs := Clock.dirQ
  zero := Clock.dirQ_zero
  et c t h := ⟨Fabric.et c t h, by simp [Frame.et_prod, Real.exp_nonneg]⟩
  ez c t h := ⟨Fabric.ez c t h, by simp [Frame.ez_prod, Real.exp_nonneg]⟩

variable [Challenge] [Fabric X] {X₀ : ℕ → Type} [Model X X₀] {a : Tile X}

abbrev whenAt (x : X) := tick (Fabric.time x)
abbrev key (x : X) := Key.box (Fabric.dirs (whenAt x)) x

/-- Symbol bound at the clock rates (plus reality, label zero). -/
structure Price (f : Packet a) (p : Clock → ℝ) : Prop where
  single : Single f
  pays {x} : x ∈ a.dom → Pays (key x) f (p (whenAt x))

namespace Price

variable {f g : Packet a} {p q : Clock → ℝ}

theorem mono_at (hf : Price f p) (h : ∀ x ∈ a.dom, p (whenAt x) ≤ q (whenAt x)) :
    Price f q := ⟨hf.single, fun hx => (hf.pays hx).mono (h _ hx)⟩

theorem mono (hf : Price f p) (h : ∀ c, p c ≤ q c) : Price f q := hf.mono_at fun _ _ => h _

theorem nonneg (hf : Price f p) {x} (hx : x ∈ a.dom) : 0 ≤ p (whenAt x) := (hf.pays hx).nonneg

theorem zero : Price (0 : Packet a) (fun _ => 0) := ⟨.zero, fun h => .zero h⟩

theorem one : Price (1 : Packet a) (fun _ => 1) := ⟨.one, fun h => .one h⟩

theorem two : Price (2 : Packet a) (fun _ => 1) := ⟨.ofNat 2, fun h => .ofNat h 2⟩

theorem neg (hf : Price f p) : Price (-f) p := ⟨hf.single.neg, fun h => (hf.pays h).neg⟩

theorem add_same (hf : Price f p) (hg : Price g p) : Price (f + g) p :=
  ⟨hf.single.add hg.single, fun h => (hf.pays h).add_same (hg.pays h)⟩

theorem add (hf : Price f p) (hg : Price g q) : Price (f + g) (fun c => max (p c) (q c)) :=
  ⟨hf.single.add hg.single, fun h => (hf.pays h).add (hg.pays h)⟩

theorem sub (hf : Price f p) (hg : Price g q) : Price (f - g) (fun c => max (p c) (q c)) :=
  ⟨hf.single.sub hg.single, fun h => (hf.pays h).sub (hg.pays h)⟩

theorem mul (hf : Price f p) (hg : Price g q) : Price (f * g) (fun c => p c * q c) :=
  ⟨hf.single.mul hg.single, fun h => (hf.pays h).mul (hg.pays h)⟩

theorem pow (hf : Price f p) (n : ℕ) : Price (f ^ n) (fun c => p c ^ n) :=
  ⟨hf.single.pow n, fun h => (hf.pays h).pow n⟩

theorem smul (hf : Price f p) (r : 𝓡) : Price (r • f) (fun c => ‖r‖ * p c) :=
  ⟨hf.single.smul _, fun h => (hf.pays h).smul_real r⟩

theorem csmul (hf : Price f p) (r : 𝓡) : Price ((r : 𝓒) • f) (fun c => ‖r‖ * p c) := by
  simpa using hf.smul r

theorem half (hf : Price f p) : Price ((2⁻¹ : 𝓒) • f) p := by
  simpa [map_ofNat] using hf.csmul (2⁻¹ : 𝓡)

theorem inverse (hf : Price f (fun _ => 1)) (h : ‖f - 1‖ < 1) :
    Price (Ring.inverse f) (fun _ => 1) :=
  ⟨hf.single.inverse, fun hx => (hf.pays hx).inverse h⟩

theorem dt (hf : Price f p) : Price (dt f) (fun c => c.σ * p c) :=
  ⟨hf.single.dt, fun h => (hf.pays h).pd_cost (Fabric.zero _) (Clock.σ_pos _) (Fabric.et _)⟩

theorem dz (hf : Price f p) : Price (dz f) (fun c => c.k * p c) :=
  ⟨hf.single.dz, fun h => (hf.pays h).pd_cost (Fabric.zero _) (Clock.k_pos _) (Fabric.ez _)⟩

theorem red (hf : Price f p) : Price (red f) (fun c => c.k * p c) :=
  hf.single.sole.red_eq.symm ▸ hf.dz

theorem sum {ι : Type*} {f : ι → Packet a} (hp : ∀ x ∈ a.dom, 0 ≤ p (whenAt x))
    {s : Finset ι} (hf : ∀ i ∈ s, Price (f i) p) : Price (∑ i ∈ s, f i) p :=
  Finset.sum_induction _ (Price · p) (fun _ _ => add_same) (zero.mono_at hp) hf

theorem apply (hf : Price f p) {x} (hx : x ∈ a.dom) (i) :
    ‖f i x‖ ≤ p (whenAt x) := (hf.pays hx).norm i

theorem norm (hf : Price f p) {m} (h : ∀ x ∈ a.dom, p (whenAt x) ≤ m) :
    ‖f‖ ≤ m :=
  Pack.norm_le fun i => TrigonometricField.norm_le fun _ hx => (hf.apply hx i).trans (h _ hx)

open Classical in
theorem jet (hf : Price f p) {x} (hx : x ∈ a.dom) (i) :
    JetBound (Fabric.dirs (whenAt x)) (f i) x (p (whenAt x)) := by
  have h := (hf.pays hx).cjet (Fabric.zero _) i
  refine h.mono ?_
  split
  · exact le_rfl
  · exact hf.nonneg hx

theorem of_jet (hf : Single f) (h : ∀ x ∈ a.dom,
    JetBound (Fabric.dirs (whenAt x)) (f 0) x (p (whenAt x))) : Price f p := by
  refine ⟨hf, fun {x} hx => ?_⟩
  let := a.model
  rw [hf.sole.single]
  exact Pays.single_zero hx (.box (h x hx))

theorem closed (a : Tile X) (p : Clock → ℝ) : IsClosed {f : Packet a | Price f p} := by
  have he : {f : Packet a | Price f p} =
      {f | Single f} ∩ ⋂ x ∈ a.dom, {f | Pays (key x) f (p (whenAt x))} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.single, fun _ => h.pays⟩, fun h => ⟨h.1, h.2 _⟩⟩
  rw [he]; exact isClosed_single.inter (isClosed_biInter fun _ _ => Pays.isClosed ..)

variable {b : Tile TZ}

theorem liftY {f : Packet b} (hf : Price f p) : Price (liftY f) p := by
  refine ⟨vert_liftY.preservesSingle hf.single, fun {x} hx => ?_⟩
  exact (hf.pays hx.1).fst_box (Fabric.zero _) hx fun _ hv => hv.1

theorem liftQ [CellCap b] {f : b.Ypk} (hf : Price f p) : Price (liftQ f) p := by
  refine ⟨vert_liftQ.preservesSingle hf.single, fun {x} hx => ?_⟩
  exact (hf.pays hx.1).fst_box (Fabric.zero _) hx fun _ hv => hv.1

end Price

abbrev rateT (x : TZ) := (tick x.1).σ
abbrev rateZ (x : TZ) := (tick x.1).k

theorem square_eq (b : Tile TZ) (x) :
    b.square rateT rateZ x = Fabric.dirs (whenAt x) := by rw [Tile.square_base]; rfl

variable {w : Span} [CellCap w.slab] [Scope w] {p : Clock → ℝ} {f : Packet w.slab}

theorem Price.horizontal {m : ℝ} (hf : Price f (fun _ => m)) :
    Horizontal rateT rateZ f := by
  refine Horizontal.of_pays (a := m) (square w) hf.single.real fun x hx => ?_
  rw [square_eq]
  exact hf.pays hx

theorem Price.promote (hf : Single f) (hh : Horizontal rateT rateZ f)
    (h : ∀ x ∈ w.slab.dom, ‖f 0 x‖ ≤ p (tick x.1)) : Price f p := by
  refine ⟨hf, fun {x} hx => ?_⟩
  unfold key
  rw [← square_eq w.slab]
  refine hh.promote (square w) hx fun y hy ht _ => ?_
  rw [hf.sole.norm_ev]
  exact (h y hy).trans_eq (congrArg p (stable ht.le))

end HarmonicTransfer.AxisymmetricTransport.Forge

end

end OAI.MathematicalPhysics.NavierStokes
