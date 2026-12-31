module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Mint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Slices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Music

/-!
# Launch depot: the Einstein payment

Reflecting proof (ADS G end). Prepare a launch with
the effective error already high. This is the Einstein part.

* The lot assembles data for one launching attempt.
* Its cloth is at the chosen dial; we dye it by the Jacobi payment and
  then carry the lift terms as freight. We reach a “crate”, the
  actual cloth for launch.
* `net_zero` is exact cancellation at the initial cloth.
* `effective` (and `coarse`, `single`) realize the Einstein prices
  at the crate.
* We check the storage of waves and cloth for launch (other fields
  addressed separately).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc AxK Wave Wave.Pr Screen Drums
open scoped Matrix

variable [Request] [Design] [Block]

/-!
## The paid lot

Scales and inputs for one launch attempt.
-/

section

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule]

/-- One slice through the launching construction: fixed scales,
catalyst, ribbon profiles, payback. -/
structure Lot where
  k : ℕ
  C : ℝ
  r : ℝ
  Cpos : 0 < C
  height : (C+1) * 100000000 ≤ k
  log : R ≤ r * σG / 100000000
  c : Catalyst K
  kit : c.Kit Dress.D r
  balance : c.Balance Dress.D r
  w : Ribbon
  music : w.Good r C pitchLabel
  a : Slices
  data : a.Good c w r k 1

namespace Lot

variable (d : Lot)

/-- Single-wave price scale. -/
def e : ℝ := d.k * d.r

theorem cash :
    0 < R ∧ R ≤ d.r * σG / 100000000 ∧ 100000000 * d.r ≤ d.e ∧ d.e = d.k * d.r :=
  ⟨pos, d.log, by unfold e; rarith [d.height * d.kit.pos, d.Cpos * d.kit.pos], rfl⟩

theorem overhead : d.C * d.r ≤ d.e / 100000000 := by
  rarith [d.cash, d.height * d.kit.pos]

abbrev grid : MeasureZ (Label K) := Slices.grid d.c
abbrev ξ := d.a.ξ

theorem mass : Price (-(d.r/500)) d.grid.mass := d.kit.labels_mass

theorem vol : Vol d.ξ := d.data.pay.vol

/-- The catalyst's amplitude always has nearly the
full price scale left over, including for the first activation. -/
theorem stake' (i : ℕ) :
    99 * d.e / 100 ≤ d.r * (stake d.k i + 1 - τG) := by
  rarith [d.cash, le_stake d.k i * d.kit.pos]

theorem cost₁ : 193 * d.e / 100 ≤ 1.94 * d.k * d.r - s 850 := by
  have a : s 850 ≤ R := by unfold R; price []
  rw [show (1.94 : ℝ) = 194/100 by norm_num]
  rarith [d.cash, a]

theorem cost₂ : 96 * d.e / 100 ≤ 1.94 * d.k * d.r / 2 - s 850 := by
  have a : s 850 ≤ R := by unfold R; price []
  rw [show (1.94 : ℝ) = 194/100 by norm_num]
  rarith [d.cash, a]

end Lot

namespace Lot

scoped instance [IntegrationTheory] (c : Catalyst K) (b : K) : (c.labels b).Finite := by
  unfold Catalyst.labels
  infer_instance

end Lot

end

/-!
## Real and imaginary packets

Handling waves as real pairs.
-/

section

section
variable {Z A : Type} [Tint Z A] [AddCommGroup Z] [AddCommGroup A] [Module K Z] [Module K A]
  [Tint.Plus Z A] [Tint.Via K Z A]

/-- Take one real component of a complex quantity. -/
def axis : Bool → Z →ₗ[K] A
  | true => (LinearMap.fst ..).comp (Tint.axes K Z).toLinearMap
  | false => (LinearMap.snd ..).comp (Tint.axes K Z).toLinearMap

theorem axis_re (z : Z) : axis true z = Tint.re z := rfl
theorem axis_im (z : Z) : axis false z = Tint.im z := rfl

theorem axis_price [Prices Z] [Prices A] [Tint.Priced Z A] {p} {z : Z} (h : Price p z) (b) :
    Price p (axis b z) := by
  cases b
  · exact (Tint.price_iff.mp h).2
  · exact (Tint.price_iff.mp h).1

end

section
variable [Aria] {I I' A A' Z Z' : Type} [Reps I I'] [Reps A A'] [Reps Z Z']
  [Prices A] [Arcs A] [Prices Z] [Arcs Z] {D : Set I} {p : ℝ}
  {u : I → KV 4 → A}

theorem Pack.mono (h : Pack D p u) {q} (a : q ≤ p) : Pack D q u :=
  ⟨fun t => (h.each t).mono a, h.lift⟩

theorem Pack.pi {f : I → KV 4 → Bool → A}
    (h : ∀ i, Pack D p (fun l x => f l x i)) :
    Pack D p f := by
  refine ⟨fun a => ?_, LiftsOn.pi fun i => (h i).lift⟩
  exact
    ⟨fun b i => ((h i).each a).price b,
      fun b => hol_pi_iff.mpr fun i => ((h i).each a).hol b,
      fun x e => hol_pi_iff.mpr fun i => ((h i).each a).soft x e,
      fun b k c => funext fun i => ((h i).each a).deck b k c,
      LiftsOn.pi fun i => ((h i).each a).lift⟩

theorem Pack.pair {v : I → KV 4 → Z} (h : Pack D p u) (g : Pack D p v) :
    Pack D p (fun l x => (u l x, v l x)) := by
  refine ⟨fun a => ?_, h.lift.pair g.lift⟩
  have t := h.each a
  have s := g.each a
  exact
    ⟨fun b => ⟨t.price b, s.price b⟩, fun b => (t.hol b).pair (s.hol b),
      fun x e => (t.soft x e).pair (s.soft x e),
      fun b k c => Prod.ext (t.deck b k c) (s.deck b k c), t.lift.pair s.lift⟩

variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
  [AddCommGroup Z] [Module K Z] [Cart Z] [AddCommGroup Z'] [Module ℝ Z'] [RepsCart Z Z']

theorem Pack.linear (h : Pack D p u) (L : A →ₗ[K] Z) (a : ∀ y, Price p y → Price p (L y)) :
    Pack D p (fun l x => L (u l x)) := by
  refine ⟨fun b => ?_, h.lift.linear L⟩
  have t := h.each b
  exact ⟨fun c => a _ (t.price c), fun c => (t.hol c).linear L,
    fun x e => (t.soft x e).linear L, fun c k d => congrArg L (t.deck c k d), t.lift.linear L⟩

variable [Tint Z A] [Tint.Priced Z A] [Tint.Plus Z A] [Tint.Via K Z A]

theorem Pack.part {f : I → KV 4 → Z} (h : Pack D p f) (b) :
    Pack D p (fun l x => axis b (f l x)) :=
  h.linear (axis b) fun _ a => axis_price a b

theorem Pack.pack {v : I → KV 4 → A} (h : Pack D p u) (g : Pack D p v) :
    Pack D p (fun l x => (Tint.pack (u l x) (v l x) : Z)) :=
  (h.pair g).linear (Tint.axes K Z).symm.toLinearMap fun y a => Tint.price_iff.mpr
    ⟨show Price _ (Tint.re (Tint.pack y.1 y.2 : Z)) from (Tint.re_pack (Z:=Z) _ _).symm ▸ a.1,
     show Price _ (Tint.im (Tint.pack y.1 y.2 : Z)) from (Tint.im_pack (Z:=Z) _ _).symm ▸ a.2⟩

end

theorem sym_axis {m : Sq 4 KC} (h : m.IsSymm) (b) : (axis b m).IsSymm := by
  cases b
  · exact congrArg Tint.im h.eq
  · exact congrArg Tint.re h.eq

theorem sym_complex {m : Sq 4 KC} (a : (Tint.re m).IsSymm) (b : (Tint.im m).IsSymm) :
    m.IsSymm := Tint.ext a.eq b.eq

theorem sym_collect {I} {μ : MeasureZ I} {f : I → Sq 4 K}
    (h : ∀ i ∈ μ.set, (f i).IsSymm) : (integralZ μ f).IsSymm :=
  (map_integralZ μ f (Matrix.transposeLinearEquiv ..).toLinearMap).trans
    (integralZ_congr fun _ a => h _ a)

end

/-!
## Interior cloth and freight

Transform the waves and lifts from the screen. Their force
has already been paid for; this part is about estimates and domains.
-/

section

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

/-- Carry a monochromatic wave as far as the body. -/
def phase (l : Label K) (i : Bool) (x : KV 4) := d.a.phase i l (pull x)
def geom (l : Label K) (i : Bool) (x : KV 4) := tint (warp x) (d.a.geom i l (pull x))

def dg (l : Label K) (i : Bool) (x : KV 4) :=
  KC.wave (d.phase l i x) • d.geom l i x

/-- Real component of a wave. -/
def du (l : Label K) (i b : Bool) (x : KV 4) := axis b (d.dg l i x)

def lift (l : Label K) := weft (d.a.lift l)

def freight (x : KV 4) := ∫ᶻ l, d.lift l x ∂d.grid

abbrev cloth := ground d.ξ
def dyed := weft d.a.v
def pair : Cloth := d.cloth + d.dyed
def crate : Cloth := d.pair + d.freight

theorem re_geom (l i x) : Tint.re (d.geom l i x) = warp x (Tint.re (d.a.geom i l (pull x))) :=
  Tint.re_pack ..

theorem im_geom (l i x) : Tint.im (d.geom l i x) = warp x (Tint.im (d.a.geom i l (pull x))) :=
  Tint.im_pack ..

theorem du_chart (l i b) :
    d.du l i b = weft (fun y => axis b (d.a.dg l i y)) := by
  funext x
  cases b
  · rw [du, dg, phase, axis_im, weft_eq, Slices.dg, axis_im, Tint.im_cmul, Tint.im_cmul,
      d.im_geom, d.re_geom, map_add, map_smul, map_smul]
  · rw [du, dg, phase, axis_re, weft_eq, Slices.dg, axis_re, Tint.re_cmul, Tint.re_cmul,
      d.im_geom, d.re_geom, map_sub, map_smul, map_smul]

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [ArcTheory]

theorem deliver {A B} [Prices A] [Arcs A] [Reps A B] {g : Label K → KV 4 → A} {p q}
    (h : Slices.Field d.c p g) (a : q ≤ p) :
    Pack d.grid.set q (fun l x => g l (pull x)) := by
  have u : shore ⊆ apron := fun _ => lane_core
  have b : LiftsOn (fun y : Label K × KV 4 => pull y.2) (d.grid.set ×ˢ Floor) :=
    pull_reg.liftsOn.comp LiftsOn.id.snd (fun _ e => e.2)
  refine Pack.mono ⟨fun c => pull_piece ?_ (fun _ e => h.price _ c _ (u e))
    (fun _ e => h.hol _ c _ (u e)) (h.compact _ c)
    (fun _ e => shift_eq (h.period _ c) (u e)), ?_⟩ a
  · exact h.lift.comp ((LiftsOn.const _).pair .id) (fun _ e => ⟨c, u e⟩)
  · exact h.lift.comp (LiftsOn.id.fst.pair b)
      (fun _ e => ⟨e.1, u (pull_shore e.2)⟩)

theorem phase_pack (i) : Pack d.grid.set (-102 * d.r / 100) (fun l => d.phase l i) :=
  d.deliver (d.data.phase i) (by rw [show (1.02:ℝ) = 102/100 by norm_num]; rarith)

variable [TransferTheory] [FilterTheory]

theorem lift_pack : Pack d.grid.set (197 * d.e / 100) d.lift :=
  (d.deliver d.data.lift (by rw [show (1.97 : ℝ) = 197/100 by norm_num]; rarith [d.cash])).woven

theorem geom_pack (i) : Pack d.grid.set (985 * d.e / 1000) (fun l => d.geom l i) :=
  let h := d.deliver (d.data.geom i)
    (show 985 * d.e / 1000 ≤ _ by rw [show (0.985:ℝ) = 985/1000 by norm_num]; rarith [d.cash])
  (h.part true).woven.pack (h.part false).woven

theorem freight_piece [GenericTheory] [IntegrationTheory] :
    Piece (196 * d.e / 100) d.freight :=
  (d.lift_pack.collect d.mass).mono (by rarith [d.cash])

variable [Spoke]

theorem cloth_piece : Piece 0 d.cloth := piece_ground d.vol

theorem dye_piece : Piece (193 * d.e / 100) d.dyed :=
  (woven_sure d.data.pay.sure d.data.pay.small).mono d.cost₁

theorem pair_piece : Piece 0 d.pair := d.cloth_piece.add (d.dye_piece.mono (by rarith [d.cash]))

theorem crate_piece [GenericTheory] [IntegrationTheory] : Piece 0 d.crate :=
  d.pair_piece.add (d.freight_piece.mono (by rarith [d.cash]))

end Lot

/-! ## Symmetry -/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)
variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK]
variable {x : KV 4} {l : Label K}

omit [Shade] [Wire] [Capsule] in
theorem apron_pull (a : x ∈ Floor) : pull x ∈ apron :=
  lane_core (pull_shore a)

theorem sym_lift (hl : l ∈ d.grid.set) (a : x ∈ Floor) : (d.lift l x).IsSymm :=
  sym_warp (d.data.sample l hl true _ (apron_pull a)).lift_symm

theorem sym_geom (hl : l ∈ d.grid.set) (i) (a : x ∈ Floor) : (d.geom l i x).IsSymm := by
  have m := (d.data.sample l hl i _ (apron_pull a)).geom_symm
  apply sym_complex
  · rw [d.re_geom]
    exact sym_warp (sym_axis m true)
  · rw [d.im_geom]
    exact sym_warp (sym_axis m false)

theorem sym_freight (a : x ∈ Floor) : (d.freight x).IsSymm :=
  sym_collect fun _ hl => d.sym_lift hl a

variable [Spoke] [ArcTheory]

theorem sym_pair (a : x ∈ Floor) : (d.pair x).IsSymm :=
  (sym_ground d.vol a).add (sym_sure d.data.pay.sure a)

theorem sym_crate (a : x ∈ Floor) : (d.crate x).IsSymm :=
  (d.sym_pair a).add (d.sym_freight a)

theorem parity_pair (a : x ∈ Floor) :
    Rigid.parity.cloth (d.pair (Rigid.parity.φ x)) = d.pair x := by
  simp only [pair, cloth, ground, dyed, Pi.add_apply, map_add,
    parity_sure (Spoke.tablet d.vol).sure a, parity_sure d.data.pay.sure a]

end Lot

end

/-!
## Proximity and gauge

Estimates for the paid dye-lot, and adding freight.
-/

section

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

open Metro

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Spoke] [ArcTheory]
variable [TransferTheory] [FilterTheory] {x : KV 4}

theorem cloth_pass (a : x ∈ Floor) : Pass R d.cloth x :=
  ⟨d.cloth_piece.token a, low_ground d.vol a⟩

variable [GenericTheory] [IntegrationTheory]

theorem change_piece : Piece (193 * d.e / 100) (d.crate - d.cloth) := by
  rw [crate, pair, add_assoc, add_sub_cancel_left]
  exact d.dye_piece.add (d.freight_piece.mono (by rarith [d.cash]))

theorem crate_pass (a : x ∈ Floor) : Pass R d.crate x :=
  (d.cloth_pass a).perturb (d.change_piece.token a) (by rarith [d.cash])

variable [DressBasic]

omit [GenericTheory] [IntegrationTheory] in
theorem to_station : Piece (96 * d.e / 100) (d.cloth - Aria.g) := by
  refine { d.cloth_piece.sub (piece_ground DressBasic.vol) with price := fun {x} a => ?_ }
  have p := price_shore
    (fun y b => ((Spoke.tablet d.vol).sure.regular.hol y b).sub
      ((Spoke.tablet DressBasic.vol).sure.regular.hol y b))
    d.data.pay.near_g (pull_shore a)
  change Price _ (weft (central d.ξ) x - weft (central Dress.z₀) x)
  rw [weft_eq, weft_eq, ← map_sub]
  exact price_warp a (p.mono d.cost₂)

theorem crate_station : Piece (96 * d.e / 100) (d.crate - Aria.g) := by
  rw [← sub_add_sub_cancel d.crate d.cloth]
  exact (d.change_piece.mono (by rarith [d.cash])).add d.to_station

end Lot

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)
variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [ArcTheory] [Capsule.Chart] [FrameTheory]
variable {x : KV 4}

theorem pair_wall (h : z x = 0) :
    Price (387 * d.e / 100) (d.pair x - ticks.drum.blank x) := by
  have a := Bed.wall (r := R) h
  have b : s 850 ≤ R := by unfold R; price []
  rw [pair, Pi.add_apply, cloth, ground, dyed, weft_eq, weft_eq, ← backdrop_disk a, ← map_add, ← map_sub]
  exact price_warp (story_floor a)
    ((d.data.pay.wall _ (kZ_wall h)).mono
      (by rw [show (1.94 : ℝ) = 194/100 by norm_num]; rarith [d.cash, b]))

variable [Spoke] [TransferTheory] [FilterTheory]

theorem pair_radial (a : x ∈ story) :
    (d.pair x - ticks.drum.blank x) *ᵥ dr x = 0 := by
  rw [pair, Pi.add_apply, add_sub_right_comm, Matrix.add_mulVec, cloth, radial_ground d.vol a, zero_add]
  have hd := (framed.velvet.dr.hol (breach a).around).mono (disc_anti pos.le)
  refine zero_cross (f := fun t => d.dyed t *ᵥ dr t)
    ((d.dye_piece.hol (story_floor a)).mulVecZ hd) (fun _ _ b => ?_) a
  exact radial_disk b.1 (d.data.pay.radial _ (pull_shell (story_floor b.1) b.2)
    ((high_story b.1).mono tide_le))

end Lot

end

/-!
## Fast-width estimates

Use a thinner disc only for estimates of actual waves, not amplitudes.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

open Metro

omit [Aria] in
abbrev band : ℝ := 2 * (2 * d.r)

omit [Aria] in
theorem thin : R ≤ d.band ∧ d.band ≤ d.e/10000000 := by
  unfold band; constructor <;> rarith [d.cash]

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [ArcTheory] [ElemTheory]
variable {x : KV 4} {l : Label K}

theorem carrier (hl : l ∈ d.grid.set) (i) (a : x ∈ Floor) :
    Hol (fun y => KC.wave (d.phase l i y)) (disc d.band x) := by
  have u := (((d.phase_pack i).each hl).token a).narrow (by rarith [d.cash] : R ≤ 2*d.r)
  have b : FairZ (2*d.r) x (d.phase l i) :=
    ⟨by rarith [d.cash], u.hol, fun _ e => (u.paid _ e).mono (by rarith [d.cash])⟩
  exact b.wave.hol

variable [TransferTheory] [FilterTheory]

theorem wave_token (hl : l ∈ d.grid.set) (i) (a : x ∈ Floor) :
    Token d.band (985*d.e/1000) (d.dg l i) x := by
  have t := (((d.geom_pack i).each hl).token a).narrow d.thin.1
  exact ⟨(d.carrier hl i a).smul' t.hol,
    fun _ e => ((Price.wave _).smul (t.paid _ e)).mono (zero_add _).ge⟩

theorem du_token (hl : l ∈ d.grid.set) (i b) (a : x ∈ Floor) :
    Token d.band (985*d.e/1000) (d.du l i b) x :=
  let t := d.wave_token hl i a
  ⟨t.hol.linear (axis b), fun _ e => axis_price (t.paid _ e) b⟩

omit [ElemTheory] in
theorem lifts_du (i b) : LiftsOn (fun y => d.du y.1 i b y.2) (d.grid.set ×ˢ Floor) :=
  ((d.phase_pack i).lift.wave.smul (d.geom_pack i).lift).linear (axis b)

end Lot

/-!
## Paid accounts

Linear and quadratic identities before the metric is updated.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

open WAction (B dB d2B SymAt)

def tax (g : Cloth) (l : Label K) (i b : Bool) (x : KV 4) :=
  d2B omega g (d.du l i b) (d.du l i b) x

def duty (g : Cloth) (l : Label K) (x : KV 4) :=
  ∑ i : Bool, (d.tax g l i true x + d.tax g l i false x)

omit [Aria] in
def inside (l : Label K) (i b : Bool) (y : KV 4) := axis b (d.a.dg l i y)

theorem du_inside (l i b) : d.du l i b = weft (d.inside l i b) := d.du_chart ..

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK]
variable {x : KV 4} {l : Label K}

theorem lift_core (hl : l ∈ d.grid.set) (a : x ∈ Floor) : SymAt (d.a.lift l) (pull x) :=
  ⟨Cal.niceM_zoom.mpr ⟨_, d.data.lift.hol l hl _ (apron_pull a)⟩,
    (near_shore a).mono fun _ b => (d.data.sample l hl true _ (lane_core b)).lift_symm⟩

variable [ArcTheory] [ElemTheory]

theorem inside_core (hl : l ∈ d.grid.set) (i b) (a : x ∈ Floor) :
    SymAt (d.inside l i b) (pull x) := by
  have f : HolAt (d.a.phase i l) (pull x) :=
    ⟨_, (d.data.phase i).hol l hl _ (apron_pull a)⟩
  have h : HolAt (d.a.geom i l) (pull x) :=
    ⟨_, (d.data.geom i).hol l hl _ (apron_pull a)⟩
  have u := ((HolAt.comp ⟨_, hol_wave _⟩ f).smul' h).linear (axis b)
  exact ⟨Cal.niceM_zoom.mpr u, (near_shore a).mono fun _ c =>
    sym_axis ((d.data.sample l hl i _ (lane_core c)).geom_symm.smul _) _⟩

variable [Spoke] [WAction.Theory] [Cal.ZoomTheory]

theorem dB_warp {u : Cloth} (a : x ∈ Floor) (h : SymAt u (pull x)) :
    dB omega d.cloth (weft u) x = warp x (dB kZ (central d.ξ) u (pull x)) :=
  (tram a).dB_pull (center_metric d.vol a) h

theorem single_zero (hl : l ∈ d.grid.set) (i b) (a : x ∈ Floor) :
    dB omega d.cloth (d.du l i b) x = 0 := by
  have h := (d.data.sample l hl i _ (apron_pull a)).wave
  rw [d.du_inside, d.dB_warp a (d.inside_core hl i b a)]
  suffices e : dB kZ (central d.ξ) (d.inside l i b) (pull x) = 0 by rw [e, map_zero]
  cases b
  · have u := congrArg Tint.im h
    rw [tint, Tint.im_pack, Tint.im_zero] at u
    exact u
  · have u := congrArg Tint.re h
    rw [tint, Tint.re_pack, Tint.re_zero] at u
    exact u

theorem tax_pull (hl : l ∈ d.grid.set) (i b) (a : x ∈ Floor) :
    d.tax d.cloth l i b x =
      warp x (d2B kZ (central d.ξ) (d.inside l i b) (d.inside l i b) (pull x)) := by
  have h := d.inside_core hl i b a
  rw [tax, d.du_inside]
  have z := (tram a).d2B_pull (center_metric d.vol a) h h
  exact z

/-- The Jacobi force is exactly balanced by lift charge and duty. -/
theorem paid (a : x ∈ Floor) (b : srad x ≤ K.pi/2) :
    dB omega d.cloth d.dyed x +
      ∫ᶻ l, (dB omega d.cloth (d.lift l) x + d.duty d.cloth l x) ∂d.grid = 0 := by
  have h := pull_shell a b
  have e := congrArg (warp x) (d.data.pay.ein _ h)
  rw [d.data.owes h, map_zero, map_add] at e
  rw [dyed, d.dB_warp a (sym_at_sure d.data.pay.sure a)]
  exact (congrArg₂ (·+·) rfl (by
    rw [Slices.owed, map_integralZ]
    refine integralZ_congr fun l hl => ?_
    rw [lift, d.dB_warp a (d.lift_core hl a), duty, map_add, map_sum]
    refine congrArg₂ (·+·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_add, d.tax_pull hl _ _ a, d.tax_pull hl _ _ a]
    rfl)).trans e

end Lot

/-!
## Taking stock

For a finite measure, move averages through linear
calculations and derivatives.
-/

section

variable {I I' : Type} [Reps I I']

section
variable {A A' : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A A']

/-- A lifted family and its integral. -/
structure SumZ (μ : MeasureZ I) (u : I → A) (a : A) : Prop where
  lift : LiftsOn u μ.set
  val : integralZ μ u = a

/-- Smooth families and their integral on a domain. -/
structure Choir (μ : MeasureZ I) (D : Set (KV 4)) (u : I → KV 4 → A) (f : KV 4 → A) : Prop where
  sum {x} : x ∈ D → SumZ μ (fun i => u i x) (f x)
  hol : ∀ i ∈ μ.set, Hol (u i) D
  wide : WideZ D

end

variable {μ : MeasureZ I} {D : Set (KV 4)} {x : KV 4}

variable {A A' : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A A']
variable {B B' : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B']

variable {κ : Type} [Finite κ]

theorem SumZ.pi {u : I → κ → A} {a : κ → A}
    (h : ∀ j, SumZ μ (fun i => u i j) (a j)) : SumZ μ u a :=
  ⟨.pi fun j => (h j).lift, funext fun j => (integralZ_apply ..).trans (h j).val⟩

theorem SumZ.pair {u : I → A} {v : I → B} {a : A} {b : B}
    (h : SumZ μ u a) (g : SumZ μ v b) :
    SumZ μ (fun i => (u i, v i)) (a, b) :=
  ⟨h.lift.pair g.lift, Prod.ext
    ((map_integralZ μ (fun i => (u i, v i)) (LinearMap.fst K A B)).trans h.val)
    ((map_integralZ μ (fun i => (u i, v i)) (LinearMap.snd K A B)).trans g.val)⟩

variable [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
variable [AddCommGroup B'] [Module ℝ B'] [RepsCart B B']

theorem SumZ.linear {u : I → A} {a} (h : SumZ μ u a) (L : A →ₗ[K] B) :
    SumZ μ (fun i => L (u i)) (L a) :=
  ⟨h.lift.linear L, (map_integralZ μ u L).symm.trans (congrArg L h.val)⟩

variable {u : I → KV 4 → A} {f : KV 4 → A}

theorem Choir.linear (h : Choir μ D u f) (L : A →ₗ[K] B) :
    Choir μ D (fun i y => L (u i y)) (fun y => L (f y)) :=
  ⟨fun a => (h.sum a).linear L, fun _ e => (h.hol _ e).linear L, h.wide⟩

variable [ArcTheory] [IntegrationTheory] [μ.Finite]

theorem Choir.dif (h : Choir μ D u f) (v : KV 4) :
    Choir μ D (fun i y => difZ (u i) y v) (fun y => difZ f y v) := by
  refine ⟨fun {y} a => ?_, fun _ e => (h.hol _ e).hol_difZ_const h.wide _, h.wide⟩
  have g (z) (e : z ∈ D) : IntegrableZ (fun i => u i z) μ :=
    (h.sum e).lift.integrableZ
  have n := h.wide.near a
  refine ⟨(integrableZ_difZ_hol (f := fun z i => u i z) h.hol g n v).lifts,
    ((hasDifZ_integralZ_hol (f := fun z i => u i z) h.hol g n v).congr ?_).difZ.symm⟩
  exact Filter.eventually_of_mem (mem_nhdsZ.mpr n) (fun _ e => (h.sum e).val)

open WAction

theorem Choir.jet_sum {g : Cloth} {w : I → Cloth} (h : Choir μ D w g) (a : x ∈ D) :
    SumZ μ (fun i => jet (w i) x) (jet g x) := by
  let p j k := (h.linear (Matrix.entryLinearMap K K j k))
  exact (h.sum a).pair ((SumZ.pi fun i => SumZ.pi fun j => SumZ.pi fun k =>
    ((p j k).dif (Pi.single i 1)).sum a).pair
    (SumZ.pi fun m => SumZ.pi fun i => SumZ.pi fun j => SumZ.pi fun k =>
      (((p j k).dif (Pi.single i 1)).dif (Pi.single m 1)).sum a))

theorem Choir.wjet_sum {g : Cloth} {w : I → Cloth} (h : Choir μ D w g) (a : x ∈ D) :
    SumZ μ (fun i => wjet omega (w i) x) (wjet omega g x) :=
  (h.jet_sum a).linear ((Raw.weight_linear ..).mk' _)

theorem Choir.dB_sum {g : Cloth} {w : I → Cloth} (h : Choir μ D w g) (a : x ∈ D)
    (m : Cloth) :
    SumZ μ (fun i => dB omega m (w i) x) (dB omega m g x) :=
  (h.wjet_sum a).linear ((Raw.dT_linear ..).mk' _)

omit [ArcTheory] [IntegrationTheory] in
theorem bilift {C C' : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [Reps C C'] [AddCommGroup C'] [Module ℝ C'] [RepsCart C C']
    {U : Set I} {v : I → A} {w : I → B}
    (h : LiftsOn v U) (g : LiftsOn w U)
    (f : A → B → C) (l : ∀ y, IsLinearMap K (fun x => f x y))
    (r : ∀ x, IsLinearMap K (fun y => f x y)) :
    LiftsOn (fun i => f (v i) (w i)) U := by
  classical
  let := Fintype.ofFinite (Cart.Index A)
  have z : LiftsOn (fun i => ∑ j, Cart.coord (v i) j • f (Cart.unit j) (w i)) U :=
    .sum fun j _ => (h.coord.apply j).smul (g.linear ((r (Cart.unit j)).mk' _))
  refine z.congr fun i _ => ?_
  have a := congrArg ((l (w i)).mk' _) (Cart.sum_coord (v i))
  simp only [map_sum, map_smul] at a
  exact a

theorem Choir.d2B_lift {g : Cloth} {w : I → Cloth} (h : Choir μ D w g) (a : x ∈ D)
    (m : Cloth) :
    LiftsOn (fun i => d2B omega m (w i) (w i) x) μ.set :=
  bilift (h.wjet_sum a).lift (h.wjet_sum a).lift _
    (Raw.d2T_linear1 _ _) (Raw.d2T_linear2 _ _)

end

/-!
## Effective Einstein error

Accounting in body coordinates, through adding the lift.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

open Metro WAction

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory]
variable {x : KV 4}

omit [ElemTheory] in
theorem lifted (a : x ∈ Floor) :
    Choir d.grid (disc R x) d.lift d.freight :=
  ⟨fun b => ⟨d.lift_pack.slice (Floor.disc_subset a b), rfl⟩,
    fun _ hl => (d.lift_pack.each hl).hol a, .disc ..⟩

theorem du_family (a : x ∈ Floor) (i b) :
    ∃ v, Choir d.grid (disc d.band x) (fun l => d.du l i b) v :=
  ⟨_, fun {y} e => ⟨(d.lifts_du i b).comp (LiftsOn.id.pair (.const y))
    (fun _ hl => ⟨hl, Floor.disc_subset a (disc_anti d.thin.1 e)⟩), rfl⟩,
    fun _ hl => (d.du_token hl i b a).hol, .disc ..⟩

variable [IntegrationTheory]

theorem duty_lift (g : Cloth) (a : x ∈ Floor) :
    LiftsOn (fun l => d.duty g l x) d.grid.set :=
  have h (i b) := (d.du_family a i b).choose_spec.d2B_lift mem_disc_self g
  .sum fun i _ => (h i true).add (h i false)

variable [GenericTheory] [Spoke]

theorem rail (a : x ∈ Floor) :
    Rail d.band (193*d.e/100) omega d.cloth d.crate x :=
  ⟨pos.le.trans d.thin.1, by rarith [d.cash],
    ⟨(omegaHol a).mono (disc_anti d.thin.1), fun _ _ => .cos _⟩,
    (d.cloth_pass a).narrow d.thin.1, (d.crate_pass a).narrow d.thin.1,
    (d.change_piece.token a).narrow d.thin.1⟩

variable [Cal.ZoomTheory] [WAction.Theory]

/-- Exact linear-quadratic cancellation at the cloth. -/
theorem net_zero (a : x ∈ Floor) (b : srad x ≤ K.pi/2) :
    dB omega d.cloth (d.crate - d.cloth) x + ∫ᶻ l, d.duty d.cloth l x ∂d.grid = 0 := by
  have e : d.crate - d.cloth = d.dyed + d.freight := by
    rw [crate, pair, add_assoc, add_sub_cancel_left]
  have f : dB omega d.cloth (d.dyed + d.freight) x = _ :=
    (dT_slot .ein omega 0 d.cloth x).add
      (d.dye_piece.token a).nice (d.freight_piece.token a).nice
  have m := d.paid a b
  rw [integralZ_add, ((d.lifted a).dB_sum mem_disc_self d.cloth).val] at m
  rwa [e, f, add_assoc]

theorem coarse (a : x ∈ Floor) :
    Price (192*d.e/100) (B omega d.crate x) := by
  have z : B omega d.cloth x = 0 := vacuum d.vol a
  have h := (d.rail a).slip.delta (d.rail a).rate
  rw [z, sub_zero] at h
  exact h.mono (by rarith [d.thin, d.cash])

theorem single (a : x ∈ Floor) {l} (hl : l ∈ d.grid.set) (i b) :
    Price (290*d.e/100) (dB omega d.crate (d.du l i b) x) := by
  have h := ((d.rail a).first (d.du_token hl i b a)).delta (d.rail a).rate
  rw [d.single_zero hl i b a, sub_zero] at h
  exact h.mono (by rarith [d.thin, d.cash])

omit [WAction.Theory] in
theorem duty_near (a : x ∈ Floor) {l} (hl : l ∈ d.grid.set) :
    Price (389*d.e/100) (d.duty d.crate l x - d.duty d.cloth l x) := by
  have t := d.rail a
  have h (i b) : Price (389*d.e/100) (d.tax d.crate l i b x - d.tax d.cloth l i b x) :=
    let w := d.du_token hl i b a
    ((t.second w w).delta t.rate).mono (by rarith [d.thin, d.cash])
  rw [duty, duty, ← Finset.sum_sub_distrib]
  refine .sum fun i _ => ?_
  rw [add_sub_add_comm]
  exact (h i true).add (h i false)

/-- Effective Einstein estimate with conjugate effects included. -/
theorem effective (a : x ∈ Floor) (b : srad x ≤ K.pi/2) :
    Price (385*d.e/100) (B omega d.crate x + ∫ᶻ l, d.duty d.crate l x ∂d.grid) := by
  have z : B omega d.cloth x = 0 := vacuum d.vol a
  have h := (d.rail a).slip.err
  rw [z, sub_zero, eq_neg_of_add_eq_zero_left (d.net_zero a b), sub_neg_eq_add] at h
  have t := price_integralZ_finite d.mass ((d.duty_lift d.crate a).sub (d.duty_lift d.cloth a))
    (fun _ hl => d.duty_near a hl)
  rw [integralZ_sub] at t
  have u := (h.mono (by rarith [d.thin, d.cash] : 385*d.e/100 ≤ _)).add
    (t.mono (by rarith [d.cash]))
  rwa [add_assoc, add_sub_cancel] at u

end Lot

/-!
## Stocking the launch fields

Extend the updated cloth and waves for launch.
-/

section

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

omit [Aria] in
theorem rates :
    Check.softPrice true d.r ≤ 0-6*R ∧ 2*R ≤ Check.rate true d.r := by
  simp only [Check.softPrice, Check.rate, Bool.cond_true]
  constructor <;> rarith [d.cash]

variable [Aurora] [Aria.Sound]

def lemp (l : Label K) := curtain.store fun x i => d.phase l i x
def silk (l : Label K) := curtain.store fun x i => d.geom l i x

variable [AxK.Theory] {x : KV 4}

theorem lemp_eq (l i) (a : x ∈ Heart) : d.lemp l x i = d.phase l i x :=
  congrFun (curtain.store_eq _ (center a)) i

theorem silk_eq (l i) (a : x ∈ Heart) : d.silk l x i = d.geom l i x :=
  congrFun (curtain.store_eq _ (center a)) i

variable [Aria.OK] [ArcTheory] [ElemTheory]

theorem lemp_stored :
    StoredOn d.grid.set (-102*d.r/100) R ticks.spacePer d.lemp :=
  Pack.stored (Pack.pi (f := fun l x i => d.phase l i x) d.phase_pack)

variable [TransferTheory] [FilterTheory]

theorem silk_stored :
    StoredOn d.grid.set (985*d.e/1000) R ticks.spacePer d.silk :=
  Pack.stored (Pack.pi (f := fun l x i => d.geom l i x) d.geom_pack)

end Lot

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)
variable [Aurora] [Aria.Sound] [Nest]

def cachecloth : Cloth := Nest.seed.cloth + curtain.store (d.crate - Aria.g)

theorem cache_eq [Tor.Actual] [Nest.OK] [AxK.Theory] {x} (a : x ∈ Heart) :
    d.cachecloth x = d.crate x := by
  rw [cachecloth, Pi.add_apply, Nest.OK.cloth, Nest.OK.metric x (realm (heart a)),
    curtain.store_eq _ (center a), Pi.sub_apply, add_sub_cancel]

variable [AxK.Theory] [Aria.OK] [Spoke] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory] [DressBasic]

theorem cache_close (x) : Price (96*d.e/100) (d.cachecloth x - Nest.seed.cloth x) := by
  rw [cachecloth, Pi.add_apply, add_sub_cancel_left]
  exact d.crate_station.stored.price x

theorem cache_stored [Tor.Actual] [Nest.OK] :
    Stored (Check.softPrice true d.r) (Check.rate true d.r) ticks.spacePer d.cachecloth := by
  have r : deposit ≤ R := by unfold deposit R; price []
  have a : Check.softPrice true d.r ≤ -deposit := by rarith [r, d.cash, d.rates]
  have b : R ≤ Check.rate true d.r := by rarith [d.cash, d.rates]
  have h := relax a (r.trans b) Nest.OK.ready.cloth
  have k := relax (show Check.softPrice true d.r ≤ _ by rarith [d.cash, d.rates])
    b d.crate_station.stored
  rw [ticks_eq] at h
  exact ⟨fun x => (h.price x).add (k.price x), fun x => (h.hol x).add (k.hol x),
    fun t e x => congrArg₂ (·+·) (h.tile e x) (k.tile e x), h.lift.add k.lift⟩

end Lot

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store
