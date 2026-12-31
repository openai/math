module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BHardScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkBuilt

/-!
# Working across a ruling

Zooming in on the hard & mask windows, in particular
making available still larger transverse reaches. See bchirp,
the periods/slotting and chirps, equations in subsidiary
coordinates, and study of the leading interaction.

* `PoseChart.Porch`: geometry for ruling transport, including
  the profile in a broad region (`yard`).
* `Armor.Chamber`: for the hard window, the actual motion of
  the phases and slots in the porch.
* `Armor.Aim.Gallery`: the window model: momenta for the symbol,
  gauges, and formulas for TT data, still with this transverse reach.

The contract is `Armor.PorchTheory`. This low-level API doesn't
require actual playing/compiling of the windows.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc DSL
open scoped Matrix

variable [Zoom]

variable {s : Pen.Staff}

/-! ## Wider porch for the pose chart -/

namespace PoseChart

open Pen

/-- Broad transverse reach for poses. -/
def reach (k : Key) : Set (Launch K) :=
  {ζ | High (-k.w 350000) ζ}

def row (k : Key) (b : ℝ) (t : K) : Set K4 :=
  {y | trans y ∈ reach k ∧ y 3 ∈ disc b t}

def bay (k : Key) (t : K) : Set K4 := row k (k.w 10) t

variable (c : PoseChart)

/-- Extension of the domain with broad transverse reach. -/
def yard (k : Key) : Set K4 :=
  {y | trans y ∈ reach k ∧ y 3 ∈ c.times}

def spot (y : K4) (t : K) : Spot := (c.Z y, c.a y, t)

/-- Regularity through this part of the porch. -/
structure Lacquer {A R : Type} [Reps A R] [Arcs A]
    (k : Key) (f : K4 → A) : Prop where
  lifts : LiftsOn f (c.yard k)
  hol {t} : t ∈ c.times → Hol f (bay k t)

structure Clear {A R : Type} [Reps A R] [Arcs A] [Prices A]
    (k : Key) (f : K4 → A) : Prop extends c.Lacquer k f where
  price {y} : y ∈ c.yard k → Price (-k.w 50) (f y)

theorem span_sub {k : Key} : Armor.span k ⊆ reach k :=
  fun _ h => High.mono h (neg_le_neg (k.mono (by decide)))

theorem domain_sub {k : Key} : c.domain k ⊆ c.yard k :=
  fun _ h => ⟨span_sub h.1, h.2⟩

theorem strip_sub_bay (k : Key) (t : K) :
    Armor.strip k t ⊆ bay k t :=
  fun _ h => ⟨span_sub h.1, disc_anti (k.mono (by decide)) h.2⟩

theorem spot_axis (u t : K) : c.spot (axis u) t = (c.z, (c.l, u), t) := by
  rw [spot, Z_axis, a_axis]

variable {c} {k : Key}

theorem disc_transverse {y z : K4} {b : ℝ} (h : z ∈ disc b y) :
    trans z ∈ disc b (trans y) :=
  high_pi_iff.mpr (fun i => High.apply h i.castSucc)

theorem disc_sub_bay {y : K4} {t} (hy : y ∈ bay k t) :
    disc (k.w 10) y ⊆ bay k t := by
  intro z hz
  constructor
  · have hd := High.mono (disc_transverse hz)
      ((neg_nonpos.mpr (k.pos 350000).le).trans (k.pos 10).le)
    simpa only [sub_add_cancel] using! hd.add hy.1
  · have hd : High (k.w 10) (z 3 - y 3) := High.apply hz 3
    simpa only [sub_add_sub_cancel] using! hd.add hy.2

theorem wide_bay (k : Key) (t) : WideZ (bay k t) := ⟨_, fun _ => disc_sub_bay⟩

theorem bay_here {y} (hy : y ∈ c.yard k) : y ∈ bay k (y 3) := ⟨hy.1, mem_disc_self⟩

theorem Lacquer.holAt {A R : Type} [Reps A R] [Arcs A] {f : K4 → A}
    (h : c.Lacquer k f) {y} (hy : y ∈ c.yard k) : HolAt f y :=
  (h.hol hy.2).atZ ⟨_, disc_sub_bay (bay_here hy)⟩

/-- Exact Rosen geometry at a point; all geometric terms
computed in the nominal metric. -/
structure Vista (g : K4 → Wing.M4) (c : PoseChart) (y : K4) : Prop where
  model : c.model g y = SW.Rosen.metric (c.screen g y)
  symm : (c.pulled g y).IsSymm
  density : |c.density g y| = (c.quarter g y) ^ 2
  density_sq : c.density g y ^ 2 = -(c.pulled g y).det
  dif_w : difZ c.w y (axis 1) = (1 / 2 : K) • (c.screen g y)⁻¹
  dif_pol : difZ c.pol y (axis 1) =
    SW.Rosen.evolve (c.screen g y)⁻¹ (difZ (c.screen g) y (axis 1)) (c.pol y)

/-- Looking around on the porch. Estimates in a pose with illuminated
base launch, along all ruling times with enough canvas. -/
structure Porch (k : Key) (r : Stave.Gear) (p : Snap s K) (e : Bool) (h : ℝ)
    (c : PoseChart) : Prop where
  built : p.Built k r
  wing : c.f = p.wing e
  boost : ExactPrice h c.β
  deep : k.w 390000 ≤ h
  valid : c.Valid p.nom r h

  /- Reach geometry -/
  reach_sub : reach k ⊆ panel h
  lit {t} : t ∈ c.times → c.Lit t
  wide {t} : t ∈ c.times → disc (k.w 10) t ⊆ c.times
  canvas {ζ} : ζ ∈ reach k → ∀ t,
    Price (k.w 375000) (c.f.canvas (c.L ζ, t) - c.f.canvas (c.l, t))
  times_iff {ζ} : ζ ∈ reach k → ∀ t,
    t ∈ c.times ↔ SlotAperture.ShadeLE 0.2 (c.f.canvas (c.L ζ, t))

  /- Spot details -/
  faces {y} : y ∈ c.yard k → ∀ t, p.face e (c.spot y t)
  area {y} : y ∈ c.yard k → c.hit y ∈ p.area
  posed {y} : y ∈ c.yard k → c.f.Posed r p.nom (c.Z y) (c.a y)
  vista {y} : y ∈ c.yard k → c.Vista p.nom y

  /- Rails -/
  switch : c.Clear k c.switch
  taper (y) : Price 0 (c.taper y)
  endpt {y} : y ∈ c.domain k → ∀ pin b,
    c.f.PinOk (c.L (trans y)) b (c.endpt pin y b)
  rail {y} : y ∈ c.domain k → ∀ pin, (c.rail pin y).Good (k.w 10) (c.domain k) y

namespace Porch

variable {r : Stave.Gear} {p : Snap s K} {e : Bool} {h : ℝ}
variable (H : c.Porch k r p e h)
include H

theorem yard_sub : c.yard k ⊆ c.cell h :=
  fun _ hy => ⟨H.reach_sub hy.1, H.lit hy.2⟩

theorem bay_sub {t} (ht : t ∈ c.times) : bay k t ⊆ c.yard k :=
  fun _ hy => ⟨hy.1, H.wide ht hy.2⟩

theorem wide_yard : WideZ (c.yard k) :=
  ⟨_, fun _ hy => (disc_sub_bay (bay_here hy)).trans (H.bay_sub hy.2)⟩

theorem L_near {ζ} (hζ : ζ ∈ reach k) : Price (k.w 375000) (c.L ζ - c.l) :=
  (H.valid.L_near (H.reach_sub hζ)).mono (by penfee [H.deep])

theorem offset_near {ζ} (hζ : ζ ∈ reach k) : Price (k.w 375000) (c.offset ζ - c.z) :=
  (H.valid.offset_near (H.reach_sub hζ)).mono (by penfee [H.deep])

theorem fee_le : fee r ≤ k.w 5 := by
  unfold fee
  penfee [H.built.aligned.entry]

theorem bay_sub_strip (t) : bay k t ⊆ strip r h t :=
  fun _ hy => ⟨H.reach_sub hy.1, disc_anti (H.fee_le.trans (k.mono (by decide))) hy.2⟩

theorem lacquer {A R : Type} [Reps A R] [Arcs A] {f : K4 → A}
    (hf : c.Smooth r h f) : c.Lacquer k f where
  lifts := hf.lifts.mono H.yard_sub
  hol ht := (hf.hol (H.lit ht)).mono (H.bay_sub_strip _)

theorem clear {A R : Type} [Reps A R] [Arcs A] [Prices A] [Sub A] {f : K4 → A}
    (hf : c.Light r h f) : c.Clear k f where
  toLacquer := H.lacquer hf.toSmooth
  price hy := (hf.price (H.yard_sub hy)).mono (by penfee [H.fee_le])

theorem near {y} (hy : y ∈ c.yard k) :
    Price (k.w 375000) (c.pulled p.nom y - SW.Rosen.metric (c.screen p.nom y)) := by
  rw [← (H.vista hy).model]
  exact (H.valid.near (H.yard_sub hy)).mono (by penfee [H.deep])

end Porch

/-- Pay for a transverse derivative using width of a transverse panel. -/
theorem trans_price [ArcTheory] {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] {f : K4 → A} {D : Set K4} {p h : ℝ} {y : K4}
    (hy : High (-h) (trans y))
    (hw : ∀ z, High (-h) (trans z) → z 3 = y 3 → z ∈ D)
    (hf : Hol f D) (hp : ∀ z ∈ D, Price p (f z))
    {i : Fin 4} (hi : i ≠ 3) :
    Price (p + h) (difZ f y (Pi.single i 1)) := by
  refine hf.price_difZ_scaled hp fun t ht => hw _ (hy.add ?_) ?_
  · refine high_pi_iff.mpr fun j => ?_
    change High _ (t * (mon _ * Pi.single (M := fun _ => K) i 1 j.castSucc))
    rw [Pi.single_apply]
    split
    · simpa using High.mul_price ht (Price.mon (-h))
    · simp
  · simp [hi.symm]

namespace Porch

variable {r : Stave.Gear} {p : Snap s K} {e : Bool} {h : ℝ}

theorem clear_trans [ArcTheory] (H : c.Porch k r p e h)
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Cart A] [Reps A R] {f : K4 → A} (hf : c.Clear k f)
    {y} (hy : y ∈ c.yard k) {i} (hi : i ≠ 3) :
    Price (k.w 340000) (difZ f y (Pi.single i 1)) :=
  (trans_price (D := bay k (y 3)) hy.1
    (fun _ h he => ⟨h, by rw [he]; exact mem_disc_self⟩)
    (hf.hol hy.2)
    (fun _ hz => hf.price (H.bay_sub hy.2 hz)) hi).mono (by penfee [])

end Porch

/-- Jump in mask. Doesn't depend on ruling time. -/
def jump (c : PoseChart) (p : Snap s K) (ζ : Launch K) : K :=
  c.mask p.mill.toDials.ratio ζ - c.mask p.mill.toDials.ratio 0

/-- The walk follows absolute-time parameter t on the center
ruling, corrected by the jump to get the same clock off-axis. -/
def walk (c : PoseChart) (p : Snap s K) (y : K4) (t : K) : Spot :=
  c.spot y (t + c.jump p (trans y))

end PoseChart

namespace Pen

open PoseChart

def Snap.hPose (p : Snap s K) (e : Bool) (z : K) (l : Launch K) : PoseChart where
  f := p.wing e
  z := z
  l := l
  β := p.mill.α

namespace Armor

open SW.Rosen

/-! ## Moments -/

namespace Moment

@[ext] theorem ext {m n : Moment} (a : m.a = n.a) (T : m.T = n.T) (L : m.L = n.L) :
    m = n := by cases m; cases n; congr

def single (a : K) (v : Vec2 K) : Moment :=
  ⟨a, a • v, a • Matrix.vecMulVec v v⟩

def bundle (t : Velocity K) (w : Weights K) : Moment :=
  ⟨momentA w, momentT t w, momentL t w⟩

structure Cheap (m : Moment) : Prop where
  a : Price 0 m.a
  T : Price 0 m.T
  L : Price 0 m.L

variable (m : Moment)

def press (G : Mat K) : K4 :=
  R.press G m.a m.T m.L

def iq (G : Mat K) : K :=
  (SW.sq (SW.Rosen.metric G) (m.press G))⁻¹

open Classical in
def gauge (G : Mat K) (shadow : Prop) : K4 :=
  if shadow then
    m.iq G • (SW.Rosen.metric G *ᵥ m.press G)
  else
    SW.Rosen.gauge m.a⁻¹

theorem bundle_single (t : Velocity K) (w : Weights K) (i : Fin 24) (z : ℤ) :
    bundle t (counts w (Voice.single i z)) = single (z * w i) (t i) := by
  rw [bundle, momentA_single, momentT_single, momentL_single]
  rfl

theorem press_single (G : Mat K) (a : K) (v : Vec2 K) :
    (single a v).press G = mom G v a :=
  R.press_mom ..

def unpack : Moment ≃ (K × Vec2 K × Mat K) where
  toFun m := (m.a, m.T, m.L)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩

instance : AddCommGroup Moment := unpack.addCommGroup

variable (n : Moment)

@[simp] theorem zero_a : (0 : Moment).a = 0 := rfl
@[simp] theorem add_a : (m + n).a = m.a + n.a := rfl
@[simp] theorem neg_a : (-m).a = -m.a := rfl
@[simp] theorem sub_a : (m - n).a = m.a - n.a := rfl

@[simp] theorem zero_T : (0 : Moment).T = 0 := rfl
@[simp] theorem add_T : (m + n).T = m.T + n.T := rfl
@[simp] theorem neg_T : (-m).T = -m.T := rfl
@[simp] theorem sub_T : (m - n).T = m.T - n.T := rfl

@[simp] theorem zero_L : (0 : Moment).L = 0 := rfl
@[simp] theorem add_L : (m + n).L = m.L + n.L := rfl
@[simp] theorem neg_L : (-m).L = -m.L := rfl
@[simp] theorem sub_L : (m - n).L = m.L - n.L := rfl

theorem vec_add (a c d f : K) (b e : Vec2 K) :
    SW.Rosen.vec (a + d) (b + e) (c + f) = SW.Rosen.vec a b c + SW.Rosen.vec d e f := by
  funext i
  fin_cases i <;> rfl

theorem pair_add (G M N : Mat K) :
    EE.pair G (M + N) = EE.pair G M + EE.pair G N := by
  simp [EE.pair, mul_add, Finset.sum_add_distrib]

theorem press_add (G : Mat K) : (m + n).press G = m.press G + n.press G := by
  simp only [press, R.press, add_a, add_T, add_L, pair_add, mul_add]
  exact vec_add ..

def pressure (G : Mat K) : Moment →+ K4 :=
  .mk' (fun m => m.press G) (fun _ _ => press_add ..)

theorem bundle_add (t : Velocity K) (u v : Weights K) :
    bundle t (u + v) = bundle t u + bundle t v := by
  apply ext
  · simp [bundle, momentA, Finset.sum_add_distrib]
  · funext i
    simp [bundle, momentT, add_mul, Finset.sum_add_distrib]
  · ext
    simp [bundle, momentL, add_mul, Finset.sum_add_distrib]

def count (t : Velocity K) (w : Weights K) : Voice →+ Moment :=
  .mk' (fun v => bundle t (counts w v)) (by
    intro a b
    change bundle _ _ = bundle _ _ + bundle _ _
    rw [← bundle_add]
    congr 1
    funext i
    simp [counts, add_mul])

theorem count_one (t : Velocity K) (w : Weights K) :
    count t w 1 = bundle t w := by
  have h : counts w 1 = w := by funext; simp [counts]
  exact congrArg (bundle t) h

theorem count_single (t : Velocity K) (w : Weights K) (i : Fin 24) (z : ℤ) :
    count t w (Voice.single i z) = single (z * w i) (t i) :=
  bundle_single ..

theorem balanced {t : Velocity K} {w} {d : Mat K} (h : Balance t w d) :
    bundle t w = ⟨0, 0, d⟩ :=
  ext h.scalar h.vector h.matrix

theorem match_label {t : Velocity K} {w} (h : Balance t w 0)
    {u v : Voice} (e : u.label = v.label) : count t w u = count t w v := by
  have eq : u = v + (u 0 - v 0) • (1 : Voice) := by
    have hh := congrArg (Label.miss 0) e
    rw [Label.miss_label, Label.miss_label] at hh
    funext i
    simp
    rw [← add_sub_assoc, eq_sub_iff_add_eq]
    exact sub_eq_sub_iff_add_eq_add.mp (congrFun hh i)
  have hw : count t w 1 = 0 := (count_one t w).trans (balanced h)
  rw [eq, map_add, map_zsmul, hw, smul_zero, add_zero]

theorem bundle_sum (t : Velocity K) (w : Weights K) :
    bundle t w = ∑ i, single (w i) (t i) := by
  rw [← count_one, show (1 : Voice) = ∑ i, Voice.single i 1 by
    funext j; simp [Finset.sum_apply, Voice.single]]
  simp [map_sum, count_single]

theorem press_bundle (G : Mat K) (t : Velocity K) (w : Weights K) :
    (bundle t w).press G = ∑ i, mom G (t i) (w i) := by
  change pressure G _ = _
  rw [bundle_sum, map_sum]
  exact Finset.sum_congr rfl (fun _ _ => press_single ..)

/-- Pose-phase functional and its frequency. -/
def fx (c : PoseChart) (y : K4) : K :=
  m.a * y 0 + dotProduct m.T (fun i => trans y i.succ) + contract (c.w y) m.L

def kx (c : PoseChart) (y : K4) : K4 :=
  SW.Rosen.vec m.a m.T 0 + fun i =>
    contract (difZ c.w y (Pi.single i 1)) m.L

private theorem contract_add (G M N : Mat K) :
    contract G (M + N) = contract G M + contract G N := pair_add ..

theorem fx_add (c : PoseChart) (y : K4) : (m + n).fx c y = m.fx c y + n.fx c y := by
  simp only [fx, add_a, add_T, add_L, add_mul, add_dotProduct, contract_add]
  abel

theorem kx_add (c : PoseChart) (y : K4) : (m + n).kx c y = m.kx c y + n.kx c y := by
  funext i
  simp only [kx, add_a, add_T, add_L, Pi.add_apply, contract_add]
  rw [add_add_add_comm, ← Pi.add_apply]
  congr 2
  rw [← vec_add, add_zero]

end Moment

end Armor

/-! ## Each voice has its part -/

namespace Snap

open Armor

def counted (p : Snap s K) (e : Bool) (i : s.Lane) (q : Spot) : Voice →+ Armor.Moment :=
  Moment.count (p.mill.paint i).t (p.weights e i q)

/-- The frozen hard oscillation. Use the phase at the anchor and
continue with the sample fixed, the detuned moments computed there
and applied through the yard. In particular this definition extends
through dark slots. -/
def part (p : Snap s K) (e : Bool) (i : s.Lane) (q : Spot) (v : Voice) (y : K4) : KC :=
  let m := p.counted e i q v
  let c := p.hPose e q.z q.l
  p.copy e i v q * KC.phase (p.mill.n * (m.fx c y - m.fx c (axis q.r)))

variable (p : Snap s K) (e : Bool) (i : s.Lane) (q : Spot)

theorem price_part (v : Voice) (y : K4) : ExactPrice 0 (p.part e i q v y) := by
  unfold part copy
  rw [← KC.phase_add]
  exact .phase _

theorem part_add (u v : Voice) (y : K4) :
    p.part e i q (u + v) y = p.part e i q u y * p.part e i q v y := by
  have hp : p.phase e i (u + v) q = p.phase e i u q + p.phase e i v q := by
    simp [phase, add_mul, Finset.sum_add_distrib]
  simp only [part, copy, ← KC.phase_add, hp, map_add, Moment.fx_add]
  congr 1
  rw [add_sub_add_comm, mul_add, add_add_add_comm]

theorem part_zero (y : K4) : p.part e i q 0 y = 1 := by
  apply mul_left_cancel₀ (p.price_part e i q 0 y).ne_zero
  rw [← part_add, add_zero, mul_one]

theorem part_neg (v : Voice) (y : K4) : p.part e i q (-v) y = (p.part e i q v y)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← part_add, neg_add_cancel, part_zero])

theorem part_sum {ι : Type*} (s' : Finset ι) (f : ι → Voice) (y : K4) :
    p.part e i q (∑ j ∈ s', f j) y = ∏ j ∈ s', p.part e i q (f j) y := by
  classical
  induction s' using Finset.induction_on with
  | empty => rw [Finset.sum_empty, part_zero, Finset.prod_empty]
  | @insert a s h ih =>
    rw [Finset.sum_insert h, part_add, ih, Finset.prod_insert h]

end Snap

namespace Armor

/-- Properties of the phase functional. The derivative vector
is close to pressing the moment against the inverse screen;
in the ruling direction this is exact. -/
structure Frequency (k : Key) (c : PoseChart) (g : K4 → Wing.M4) (m : Moment) : Prop where
  fx : c.Lacquer k (m.fx c)
  dif {y} : y ∈ c.yard k → ∀ i,
    difZ (m.fx c) y (Pi.single i 1) = m.kx c y i
  kx : c.Clear k (m.kx c)
  exact_s {y} : y ∈ c.yard k → m.kx c y 3 = m.press ((c.screen g y)⁻¹) 3
  near {y} : y ∈ c.yard k →
    Price (k.w 325000) (m.kx c y - m.press ((c.screen g y)⁻¹))

section

variable (k : Key) (r : Stave.Gear) (p : Snap s K) (e : Bool) (q : Spot)

local notation "c" => p.hPose e q.z q.l

/-- Hard oscilloscope on the porch. -/
structure Chamber : Prop where
  porch : (c).Porch k r p e (k.w 400000)
  jump_hol : Hol ((c).jump p) (reach k)
  jump_lifts : LiftsOn ((c).jump p) (reach k)
  jump_price {ζ} : ζ ∈ span k → Price (k.w 118000) ((c).jump p ζ)

  live_iff (i) {y t} : y ∈ (c).yard k → t ∈ disc (k.w 100000) q.t →
    (p.live e i ((c).spot y t) ↔ p.live e i q)
  freeze {i y t} : p.live e i q → y ∈ (c).yard k → t ∈ disc (k.w 100000) q.t →
    p.SpotFreeze e i q ((c).spot y t)

  peel {i ct h f} : p.live e i q → IntK (ct - p.clkT e q) →
    p.HPeel k e i h ct f →
    ∀ u ∈ (c).times,
      Hol (fun x : K4 × K =>
        let q' := (c).spot x.1 x.2
        f (p.clkM e q') (p.hit e q') / p.rep e i h q')
        (row k (k.w 104000) u ×ˢ disc (k.w 101000) q.t)

  weights (i j) : ExactPrice 0 (p.weights e i q j)
  detune (i) : Price (k.w 200000 - k.w 1900) (p.weights e i q - (p.mill.paint i).wt)
  cheap (i v) : (p.counted e i q v).Cheap
  frequency {m : Moment} : m.Cheap → Frequency k (c) p.nom m
  kx_lifts (i v) :
    LiftsOn (fun x : K × K4 => (p.counted e i (q.z, q.a, x.1) v).kx (c) x.2)
      (Set.univ ×ˢ (c).yard k)

  part_exact {i y t} :
    p.live e i q → y ∈ (c).yard k → t ∈ disc (k.w 100000) q.t →
      ∀ v, p.part e i q v y = p.copy e i v ((c).spot y t)
  part_axis (i v u) : p.part e i q v (axis u) = p.copy e i v (q.slide u)
  part_lifts (i v) :
    LiftsOn (fun x : K × K4 => p.part e i (q.z, q.a, x.1) v x.2)
      (Set.univ ×ˢ (c).yard k)
  part_hol (i v) {y} : y ∈ (c).yard k → HolAt (p.part e i q v) y
  part_dif (i v) {y} : y ∈ (c).yard k →
    ∀ j, difZ (p.part e i q v) y (Pi.single j 1) =
      KC.I * KC.ofK p.mill.n * KC.ofK ((p.counted e i q v).kx (c) y j) * p.part e i q v y

  payment {i} : s.solo i = false → ∀ y,
    p.part e i q 1 y = KC.phase (contract ((c).w y) (p.mix e i q))
  payment_hol {i} : s.solo i = false →
    ∀ u ∈ (c).times, Hol (p.part e i q 1) (row k (k.w 1500) u)

variable {k r p e q}

theorem clkT_spot (y : K4) (t : K) :
    p.clkT e ((c).spot y t) = p.clkT e q := by
  change p.clkT e (p.retouch e q ((c).a y) t) = _
  rw [Snap.clkT_retouch]

theorem walk_move (i : s.Lane) (h : Label) (pin : Bool → K) (y : K4) :
    (c).walk p y q.t = Aim.move ⟨e, .hard i h, q, pin⟩ p y := by
  simp only [walk, jump, spot, Aim.move, Aim.mask, Snap.clkM]
  have h0 : ∀ r, (c).mask r 0 = (p.wing e).mask r q.z q.l :=
    fun _ => by rw [PoseChart.mask, offset_zero, L_zero]; rfl
  rw [h0, ← add_sub_assoc, sub_add_eq_add_sub]
  rfl

theorem clkM_walk (y : K4) : p.clkM e ((c).walk p y q.t) = p.clkM e q := by
  have h0 : ∀ r, (c).mask r 0 = (p.wing e).mask r q.z q.l :=
    fun _ => by rw [PoseChart.mask, offset_zero, L_zero]; rfl
  change q.t + (c).jump p (trans y) - (c).mask p.mill.toDials.ratio (trans y) = _
  rw [jump, h0, ← add_sub_assoc, sub_right_comm, add_sub_cancel_right]
  rfl

namespace Chamber

variable (H : Chamber k r p e q)
include H

theorem time_close {y} (hy : y ∈ (c).domain k) :
    q.t + (c).jump p (trans y) ∈ disc (k.w 100000) q.t :=
  show High _ _ from by
    rw [add_sub_cancel_left]
    exact (H.jump_price hy.1).high (by penfee [])

theorem walk_live {y} (hy : y ∈ (c).domain k) (i) :
    p.live e i ((c).walk p y q.t) ↔ p.live e i q :=
  H.live_iff _ ((c).domain_sub hy) (H.time_close hy)

theorem walk_exact {i y} (hq : p.live e i q) (hy : y ∈ (c).domain k) (v) :
    p.part e i q v y = p.copy e i v ((c).walk p y q.t) :=
  H.part_exact hq ((c).domain_sub hy) (H.time_close hy) _

end Chamber

end

/-! ## Window display -/

namespace Flavor

variable (p : Snap s K) (e : Bool) (q : Spot)

theorem model_vertex (i : s.Lane) (j : Fin 24) {z : ℤ} (hz : z ≠ 0) :
    (hard i (Label.single j z)).model p e q =
    Moment.single (z * p.weights e i q j) ((p.mill.paint i).t j) := by
  rw [model, ite_eq_left (show (hard i (Label.single j z)).secular from ⟨j, z, hz, rfl⟩)]
  change Moment.count _ _ (Label.single _ _).canon = _
  rw [Label.canon_single, Moment.count_single]

theorem vel_vertex (m : Mill s K) (i : s.Lane) (j : Fin 24) {z : ℤ} (hz : z ≠ 0) :
    (hard i (Label.single j z)).vel m = (m.paint i).t j := by
  rw [vel, column_single _ hz]

theorem model_virtual (i : s.Lane) {h} (hv : ¬h.Vertex) :
    (hard i h).model p e q =
    Moment.count (p.mill.paint i).t (p.mill.paint i).wt h.canon := by
  rw [model, ite_eq_right (show ¬(hard i h).secular from hv)]
  rfl

theorem secular_not_shadow {f : Flavor s} {m : Mill s K} (hv : f.secular) : ¬ f.shadow m := by
  cases f with
  | hard i h => exact fun he => he.2.not_vertex hv
  | mask _ => exact id

end Flavor

namespace Aim

open SW.Rosen

variable (a : Aim s) (k : Key) (p : Snap s K)

local notation "w" => a.window k p
local notation "c" => a.chart p
local notation "Γ" => PoseChart.screen c p.nom
local notation "G" => fun y => (Γ y)⁻¹
local notation "m" => a.f.model p a.e a.q
local notation "sh" => a.f.shadow p.mill
local notation "vel" => a.f.vel p.mill

theorem window_m (y : K4) :
    (w).m y = KC.cmat (SW.Rosen.metric (Γ y)) := rfl

private theorem sheet_G (y : K4) :
    (sheet p 0 a.e (a.move p y)).G = G y :=
  clipMat_zero_floor _

theorem window_u (y : K4) :
    (w).u y = KC.cmat (SW.Rosen.metric (G y)) := by
  rw [← sheet_G]; rfl

theorem window_p (y : K4) :
    (w).p y = KC.cvec ((m).press (G y)) := by
  rw [← sheet_G]; rfl

theorem window_amp (y : K4) :
    (w).amp y = KC.ofK (((c).quarter p.nom y)⁻¹) :=
  congrArg KC.ofK (clipInv_zero_floor _)

theorem window_h (y : K4) (j) :
    (w).h y j = KC.cmat (SW.pols (co (Γ y) ((c).pol y) vel) j) := rfl

theorem window_b (y : K4) (hv : a.f.secular) :
    (w).b y = KC.ofK (-(m).a⁻¹) := by
  change KC.ofK (Sheet.b 0 m sh) = _
  rw [Sheet.b, ite_eq_right (Flavor.secular_not_shadow hv), clipInv_zero_floor]

private theorem sheet_v (d : Sheet) (N : Moment) (h : Prop) :
    d.v 0 N h = N.gauge d.G h := by
  simp only [Sheet.v, Sheet.iq, clipInv_zero_floor]
  rfl

theorem window_v (y : K4) :
    (w).v y = KC.cvec ((m).gauge (G y) sh) :=
  congrArg KC.cvec ((sheet_v _ m sh).trans (congrArg (fun t => (m).gauge t _) (sheet_G a p y)))

theorem window_iq (y : K4) :
    ((w).q y)⁻¹ = KC.ofK ((m).iq (G y)) := by
  rw [Axis.Window.q, window_u, window_p, Moment.iq, KC.ofK_inv, c_sq]

/-- The gallery: model momentum and gauge seen through the windows,
with estimates continuing to the whole yard of this porch. Including
through dark hard slots; then geometric quantities are fine and
moments are interpreted via the anchor. -/
structure Gallery : Prop where
  setup {y} : y ∈ (c).yard k → SW.Setup ((w).m y) ((w).u y) ((w).p y) ((w).v y)
  virtual : ¬a.f.secular → ∀ y ∈ (c).yard k, (w).q y ≠ 0
  null : a.f.secular → ∀ y ∈ (c).yard k, (w).q y = 0
  wave_p : (c).Clear k (w).p
  gauge : (c).Clear k (w).v
  iq : (c).Clear k (fun y => ((w).q y)⁻¹)
  jac_exact {y} : y ∈ (c).yard k → (w).jac y = KC.cmat ((c).jac y)

end Aim

/-- Contract.

* Geometry of a generic porch
* Chamber for any anchor on a face
* Gallery for allowed aims, not requiring live slots
-/
class PorchTheory : Prop where
  porch : ∀ [Zoom] {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K}
    {e h} {c : PoseChart}, p.Built k r → c.f = p.wing e →
      (∃ t, p.face e (c.z, (c.l, t), 0)) →
      ExactPrice h c.β → k.w 390000 ≤ h → c.Porch k r p e h
  chamber : ∀ [Zoom] {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K} {e q},
    p.Built k r → p.face e q → Chamber k r p e q
  gallery : ∀ [Zoom] {s : Staff} {k : Key} {p : Snap s K} {a : Aim s},
    p.Ready k → p.face a.e a.q → a.f.allowed k → a.Gallery k p

section

variable {k : Key} {r : Stave.Gear} {p : Snap s K} {e : Bool} {q : Spot}

theorem Chamber.wave {i} (H : Chamber k r p e q) (hq : p.live e i q) (h pin)
    {y} (hy : y ∈ (p.hPose e q.z q.l).domain k) :
    (Aim.window ⟨e, .hard i h, q, pin⟩ k p).e y = p.part e i q h.canon y := by
  rw [H.walk_exact hq hy, walk_move i h pin]
  rfl

end

end Armor

end Pen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
