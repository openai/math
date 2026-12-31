module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fringe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Edge.Peel.Trim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FactorsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.DrumsAPI

/-!
# Peel: the fields to pass on, and how to bill their residuals

At the end of the day we have a base field that solves
the nonlinear equations **including** certain pending corrections,
to high accuracy. The pending corrections are obtained by probing how
the next catalyst will respond.

Here we set up that data and our choice of new seed. We estimate the fields
and verify support, wall, phase and gauge conditions. We also prepare
the check of residuals (there is a nontrivial shift of base in taking variations).

* Input hypotheses `Cargo.Packed`.
* Output `Cargo.seed`, `.cache`.
* `Packed.fine` gives global estimates.
* `Packed.eq...` gives the crucial agreements on discs.
* Later sections, starting "Billing": abstract estimates for
  transferring the nonlinear wave contributions to checkpoint
  residuals. Works in local finite jet coordinates.
* Finally, "Clearance": test the proposed seed and cache.
  Main result `clear`, producing the new checkpoint.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Edge.Peel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix RealArith
section
open ZoomCalc Set
open Ultra AxK
open scoped Matrix FastInstances FastInstances.Elementwise FastOrder
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

section
variable (d : Day)

abbrev principal := Check.wavePrice true HG d.height
abbrev coarse := Check.coarse true HG d.height
abbrev single := Check.single true HG d.height
abbrev mean := Check.mean true HG d.height

/-- The data of the base field and probes. -/
structure Cargo where
  μ : KV 4 → Potential K
  q : TS K → K
  y : KV 4 → Paint K
  g : KV 4 → Sq 4 K
  a : TS K → K
  probe : Label K → Probe.Doublet
  p : ℝ
  χ : KV 4 → K
  phase : Label K → Bool → KV 4 → K

namespace Cargo
variable (c : Cargo)

def target := d.seed.loft + c.q

def base : Probe.Base := ⟨c.y, c.g, c.a, clean (c.target d)⟩

abbrev leg (l) (i) := (c.probe l).leg i
abbrev pair (l) := (c.probe l).cross
abbrev soft (l) := (c.probe l).soft

def strip (l) (i) := Probe.strip d (c.phase l i) (c.leg l i)

def mixedPhase (l) := c.phase l true - c.phase l false

def stripPair (l) := Probe.strip d (c.mixedPhase l) (c.pair l)

/-- Our choice of material. Includes all the phase-neutral quadratic
corrections, but not e.g. the interactions between legs. -/
def hand : Hand where
  g x := c.g x + ∫ᶻ l, (c.soft l).g x ∂(labels d)
  a x := c.a x + ∫ᶻ l, (c.soft l).a x ∂(labels d)
  soft x := c.y x + ∫ᶻ l, (c.soft l).y x ∂(labels d)
  μ := c.μ
  q := c.q
  phase l x i := c.phase l i x
  geom l x i := (c.strip d l i).g x
  light l x i := (c.strip d l i).a x
  coat l x i := (c.strip d l i).y x
  cross l := (c.stripPair d l).y

def seed := (c.hand d).sow d
def cache := (c.hand d).basket d

/-- Control of the base. The spare rate on `q` will be useful in
establishing a jet tube (perturbing the optical operator). -/
structure Profile : Prop where
  μ : Swatch Yard d.booth.trueSpace (step d) c.μ
  q : Stored (step d) (3 * σG) d.booth.optPer c.q
  y : Fringe (isotropic Yard) (step d) (fun x => c.y x - d.y x)
  g : Fringe (isotropic (ice d)) (step d) (fun x => c.g x - d.g x)
  a : Fringe (isotropic (reel d)) (step d) (fun x => c.a x - d.seed.a x)
  tilesY : TilesOn d.booth.trueSpace Yard c.y
  tilesG : TilesOn d.booth.trueSpace (ice d) c.g
  tilesA : TilesOn d.booth.trueOpt (reel d) c.a
  skew : ∀ x ∈ Yard, Drum.skew (c.y x) = c.y x
  symm : ∀ x ∈ ice d, (c.g x).IsSymm
  lofted : Lofted (reel d) c.a

/-- Exact wall conditions for the base. The wall trace can use the
already-trimmed potential because we only need the germ. -/
structure Shore : Prop where
  fabric : ∀ x ∈ brink, d.seed.drum.fabric c.y x = c.g x
  wave : ∀ x ∈ brink, d.seed.drum.wave d.seed.ink c.y x = 0
  jet : ∀ x, z x = 0 → WAction.jet c.g x = WAction.jet d.seed.drum.blank x
  cauchy : ∀ x, z x = 0 → d.seed.drum.CauchyAt d.seed.charge (c.seed d).pot c.y x

structure Frequency : Prop where
  phase : Swatches (labels d).set (ice d) d.booth.trueSpace (Check.phasePrice true HG)
    (fun l x i => c.phase l i x)
  eikonal : ∀ l ∈ (labels d).set, ∀ i, ∀ x ∈ front d,
    InWindow d.booth.toTicks d.pencil l.slot.chord i (Check.wide true) x →
    Price gain (error d (c.hand d) l i x)
  wall : ∀ l ∈ (labels d).set, ∀ i x, z x = 0 →
    InWindow d.booth.toTicks d.pencil l.slot.chord i (Check.wide true) x →
    Price (Check.phaseGain true HG) (c.phase l i x - d.booth.wallPhase d.soon HG l x)

/-- All hypotheses for peeling. -/
structure Packed : Prop extends Large d where
  mass : Price (-(HG/500)) (labels d).mass
  profile : c.Profile d
  shore : c.Shore d
  freq : c.Frequency d
  price : principal d ≤ c.p
  off : ∀ x, Check.onset true ≤ z x → c.χ x = 0
  lift : Probe.Doublet.Lift d (labels d).set c.probe
  book (l) (hl : l ∈ (labels d).set) :
    Probe.Doublet.Book d (c.base d) c.χ .guest l.slot.chord c.p
      (c.phase l) (d.booth.wavelet d.soon HG d.height l) (c.probe l)
  lofted : ∀ l ∈ (labels d).set, Lofted (reel d) (c.soft l).a
  residual : ∀ x ∈ d.booth.Lane (night d), Price (mean d)
    (WAction.B omega c.g x + ∫ᶻ l, (c.soft l).E x ∂(labels d))
  optical : ∀ x ∈ d.booth.Rink (night d), Price (mean d)
    (d.booth.kl c.g c.a (clean (c.target d)) x + ∫ᶻ l, (c.soft l).O x ∂(labels d))
  leg : ∀ l ∈ (labels d).set, ∀ i, ∀ x ∈ d.booth.Lane (night d),
    Price (single d) ((c.leg l i).E x)

end Cargo
end

variable {d : Day} {c : Cargo} {l : Label K}

theorem labelsFinite [IntegrationTheory] (d : Day) : (labels d).Finite := by
  unfold labels Catalyst.labels; infer_instance

attribute [local instance] labelsFinite

theorem guest_le {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X] [Arcs X]
    {S : Set X} :
    isotropic S ≤ (Mesh.disc Probe.Band.guest.rate S).pad :=
  Mesh.pad_mono (Mesh.disc_mono (by norm_num [Probe.Band.rate, gloss]) Subset.rfl)

omit [Zoom] in
theorem wash_inj {X Z : Type} [Hue X Z] [Tint Z X] [Zero X] :
    Function.Injective (Tint.wash : X → Z) :=
  Function.LeftInverse.injective (g := Tint.re) Tint.re_wash

theorem skew_of_wash {m : Paint K}
    (h : Drum.skew (Tint.wash m) = Tint.wash m) : Drum.skew m = m := by
  let f := algebraMap K KC
  have F : (Drum.form : Sq 5 K).map f = Drum.form := by
    rw [Drum.form, Drum.form, Matrix.diagonal_map (map_zero f)]
    congr; funext i; split <;> simp
  have M (i) : (m i).map f = Tint.wash (m i) := by
    ext j k : 1
    change f _ = Tint.wash (m i j k)
    apply Tint.ext
    · rw [Tint.re_wash]; exact KC.ofK_re _
    · rw [Tint.im_wash]; exact KC.ofK_im _
  funext i
  show Drum.sk (m i) = _
  rw [Drum.sk_eq_self_iff]
  apply Matrix.map_injective (f.injective)
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul, F, Matrix.map_neg _ (map_neg f)]
  change _ * ((m i).map f)ᵀ * _ = _
  rw [M, ← Drum.sk_eq_self_iff]
  exact congrFun h i

namespace Cargo.Packed
variable (h : c.Packed d)
include h

/-! ## Soft quadratic interactions -/

theorem twice : 2 * principal d ≤ 2 * c.p :=
  mul_le_mul_of_nonneg_left h.price (by norm_num)

theorem soft_symm (hl : l ∈ (labels d).set) {x} (hx : x ∈ ice d) :
    ((c.soft l).g x).IsSymm :=
  wash_inj (((h.book l hl).soft.decent.symm _ hx).1.eq)

theorem soft_skew (hl : l ∈ (labels d).set) {x} (hx : x ∈ Yard) :
    Drum.skew ((c.soft l).y x) = (c.soft l).y x :=
  skew_of_wash ((h.book l hl).soft.decent.skew _ hx)

theorem softA : Swatches (labels d).set (reel d) d.booth.trueOpt
    (2 * principal d) (fun l => (c.soft l).a) where
  fringe := .of_loose h.lift.soft.reel.fst (by
    intro l hl
    have e := (h.book l hl).soft.regular.reel.fst
    exact ((e.re.restrict guest_le).mono h.twice).congr fun x _ => Tint.re_wash ((c.soft l).a x))
  tiles _ hl _ hv _ hx :=
    wash_inj (congrArg Prod.fst ((h.book _ hl).soft.decent.reel hv hx))

theorem softG : Swatches (labels d).set (ice d) d.booth.trueSpace
    (2 * principal d) (fun l => (c.soft l).g) where
  fringe := .of_loose h.lift.soft.ice.fst (fun l hl => .matrix fun i j =>
    let e := (h.book l hl).soft.regular.ice.fst.entry i j
    ((e.re.restrict guest_le).mono h.twice).congr fun x _ =>
      Tint.re_wash ((c.soft l).g x i j))
  tiles _ hl _ hv _ hx :=
    wash_inj (congrArg Prod.fst ((h.book _ hl).soft.decent.ice hv hx))

theorem softY : Swatches (labels d).set Yard d.booth.trueSpace
    (2 * principal d) (fun l => (c.soft l).y) where
  fringe := .of_loose h.lift.soft.wall.fst (fun l hl => .pi fun k => .matrix fun i j =>
    let e := ((h.book l hl).soft.regular.wall.fst.apply k).entry i j
    ((e.re.restrict guest_le).mono h.twice).congr fun x _ =>
      Tint.re_wash ((c.soft l).y x k i j))
  tiles _ hl _ hv _ hx :=
    wash_inj (congrArg Prod.fst ((h.book _ hl).soft.decent.wall hv hx))

/-! ## Incorporating the soft contributions -/

theorem symm (x) (hx : x ∈ ice d) : ((c.hand d).g x).IsSymm := by
  apply (h.profile.symm _ hx).add
  exact (map_integralZ (labels d) (fun l => (c.soft l).g x)
    (Matrix.transposeLinearEquiv _ _ K K).toLinearMap).trans
      (integralZ_congr fun _ hl => (h.soft_symm hl hx).eq)

theorem skew {x} (hx : x ∈ Yard) : (c.hand d).base x = (c.hand d).soft x := by
  change Drum.skewLinear (_ + _) = c.y x + _
  rw [map_add, map_integralZ, Drum.skewLinear_apply, h.profile.skew _ hx]
  exact congrArg _ (integralZ_congr fun _ hl => h.soft_skew hl hx)

theorem handLofted : Lofted (reel d) (c.hand d).a := by
  intro x hx t ht hy
  dsimp only [hand]
  rw [h.profile.lofted hx ht hy, smul_add, ← integralZ_smul]
  exact congrArg _ (integralZ_congr fun _ hl => h.lofted _ hl hx ht hy)

theorem step_le : step d ≤ -(HG/500) + 2 * principal d := by
  simp only [step, principal, Check.wavePrice, Bool.cond_true]
  rarith [h.high, h.h₁]

theorem y : Fringe (isotropic Yard) 0 c.y :=
  ((h.profile.y.mono (step_nonneg d)).add
    (h.sound.stored.fringe_disc.restrict (Mesh.pad_mono (Mesh.disc_mono
      (by unfold gloss; rarith) (subset_univ _))))).congr fun _ _ => sub_add_cancel ..

section
variable [GenericTheory] [IntegrationTheory]

theorem incorporate {X Y A B : Type}
    [Deck X] [AddCommGroup X] [Prices X] [PriceGroup X] [Arcs X] [Reps X A]
    [Reps Y B] [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [AddCommGroup B] [Module ℝ B] [RepsCart Y B]
    {S : Set X} {P : X} {f : Label K → X → Y}
    (w : Swatches (labels d).set S P (2 * principal d) f) :
    Swatch S P (step d) (fun x => ∫ᶻ l, f l x ∂(labels d)) where
  fringe := ((w.fringe.comp (.pair .right .left)).integral h.mass).mono h.step_le
  tiles := fun _ hv _ hx => integralZ_congr fun _ hl => w.tiles _ hl hv hx

theorem swatchG : Swatch (ice d) d.booth.trueSpace (step d) ((c.hand d).gChange d) := by
  have w := h.incorporate h.softG
  exact Hand.g_swatch h.sound
    ((h.profile.g.add w.fringe).congr fun _ _ => sub_add_eq_add_sub ..)
    (fun _ hv _ hx => congrArg₂ (· + ·) (h.profile.tilesG hv hx) (w.tiles hv hx))

theorem swatchA : Swatch (reel d) d.booth.trueOpt (step d) ((c.hand d).aChange d) := by
  have w := h.incorporate h.softA
  exact Hand.a_swatch h.sound
    ((h.profile.a.add w.fringe).congr fun _ _ => sub_add_eq_add_sub ..)
    (fun _ hv _ hx => congrArg₂ (· + ·) (h.profile.tilesA hv hx) (w.tiles hv hx))

theorem swatchY : Swatch Yard d.booth.trueSpace 0 (c.hand d).soft := by
  have w := h.incorporate h.softY
  exact ⟨h.y.add (w.fringe.mono (step_nonneg d)),
    fun _ hv _ hx => congrArg₂ (· + ·) (h.profile.tilesY hv hx) (w.tiles hv hx)⟩

end

end Cargo.Packed

/-! ## Hard responses -/

/-- Raw cost when the phase is included. -/
abbrev raw := Probe.Band.raw.rate

omit [Zoom] in
theorem gloss_raw : gloss ≤ raw := by norm_num [gloss, raw, Probe.Band.rate]

abbrev pool (d : Day) := Pad.loose (labels d).set

section
variable {X Y A B : Type} [Deck X] [AddCommGroup X] [Prices X] [PriceGroup X]
  [Arcs X] [Reps X A] [Reps Y B] [Prices Y] [Arcs Y]
  {S : Set X} {P : X} {p q : ℝ}

omit [Deck X] [Reps X A] in
abbrev tight (S : Set X) := (Mesh.disc raw S).pad

theorem Swatches.both {f : Label K → X → Bool → Y}
    (w : ∀ i, Swatches (labels d).set S P p (fun l x => f l x i)) :
    Swatches (labels d).set S P p f where
  fringe := .pi fun i => (w i).fringe
  tiles _ hl _ hv _ hx := funext fun i => (w i).tiles _ hl hv hx

theorem Swatches.strip [SMul KC Y] [SMul ℂ B] [RepsSMul KC ℂ Y B]
    {φ : Label K → X → K} (w : Swatches (labels d).set S P p φ)
    {f : Label K → X → Y} (a : Fringe ((pool d).prod (tight S)) q (fun z => f z.1 z.2))
    (b : ∀ l ∈ (labels d).set, TilesOn P S (f l))
    (k : ∀ l ∈ (labels d).set, Fringe (isotropic S) q (fun x => KC.wave (-φ l x) • f l x)) :
    Swatches (labels d).set S P q (fun l x => KC.wave (-φ l x) • f l x) where
  fringe := .of_loose (w.fringe.lift.neg.wave.smul a.lift) k
  tiles := by
    intro l hl v hv x hx
    dsimp only
    rw [w.tiles _ hl hv hx, b _ hl hv hx]

end

namespace Cargo.Packed
variable (h : c.Packed d)
include h

theorem rawG (i) : Fringe ((pool d).prod (tight (ice d))) (principal d)
    (fun z => (c.leg z.1 i).g z.2) :=
  .of_loose (h.lift.leg i).ice.fst fun _ hl =>
    ((h.book _ hl).first.hard i).decent.raw.ice.fst.mono h.price

theorem rawY (i) : Fringe ((pool d).prod (tight Yard)) (principal d)
    (fun z => (c.leg z.1 i).y z.2) :=
  .of_loose (h.lift.leg i).wall.fst fun _ hl =>
    ((h.book _ hl).first.hard i).decent.raw.wall.fst.mono h.price

theorem rawA (i) : Fringe ((pool d).prod (tight (reel d))) (principal d)
    (fun z => (c.leg z.1 i).a z.2) :=
  .of_loose (h.lift.leg i).reel.fst fun _ hl =>
    ((h.book _ hl).first.hard i).decent.raw.reel.fst.mono h.price

theorem rawPair : Fringe ((pool d).prod (tight Yard)) (2 * principal d)
    (fun z => (c.pair z.1).y z.2) :=
  .of_loose h.lift.cross.wall.fst fun _ hl =>
    (h.book _ hl).cross.decent.raw.wall.fst.mono h.twice

theorem phase (i) : Swatches (labels d).set (ice d) d.booth.trueSpace
    (Check.phasePrice true HG) (fun l => c.phase l i) :=
  ⟨h.freq.phase.fringe.apply i, fun _ hl _ hv _ hx => congrFun (h.freq.phase.tiles _ hl hv hx) i⟩

theorem geom : Swatches (labels d).set (ice d) d.booth.trueSpace
    (principal d) (c.hand d).geom :=
  .both fun i => (h.phase i).strip (f := fun l => (c.leg l i).g) (h.rawG i)
    (fun _ hl _ hv _ hx => congrArg Prod.fst (((h.book _ hl).first.hard i).decent.ice hv hx))
    (fun _ hl => (((h.book _ hl).first.hard i).stripped.ice.fst.mono h.price).restrict guest_le)

theorem phaseYard (i) : Swatches (labels d).set Yard d.booth.trueSpace
    (Check.phasePrice true HG) (fun l => c.phase l i) where
  fringe := (h.phase i).fringe.restrict (Pad.prod_mono le_rfl
    (Mesh.pad_mono (Mesh.disc_mono le_rfl yard_subset_ice)))
  tiles _ hl _ hv _ hx := (h.phase i).tiles _ hl hv (yard_subset_ice hx)

theorem coat : Swatches (labels d).set Yard d.booth.trueSpace
    (principal d) (c.hand d).coat :=
  .both fun i => (h.phaseYard i).strip (f := fun l => (c.leg l i).y) (h.rawY i)
    (fun _ hl _ hv _ hx => congrArg Prod.fst (((h.book _ hl).first.hard i).decent.wall hv hx))
    (fun _ hl => (((h.book _ hl).first.hard i).stripped.wall.fst.mono h.price).restrict guest_le)

theorem phaseMixed : Swatches (labels d).set Yard d.booth.trueSpace
    (Check.phasePrice true HG) c.mixedPhase where
  fringe := (h.phaseYard true).fringe.sub (h.phaseYard false).fringe
  tiles _ hl _ hv _ hx :=
    congrArg₂ (· - ·) ((h.phaseYard true).tiles _ hl hv hx) ((h.phaseYard false).tiles _ hl hv hx)

theorem cross : Swatches (labels d).set Yard d.booth.trueSpace
    (2 * principal d) (c.hand d).cross :=
  h.phaseMixed.strip (f := fun l => (c.pair l).y) h.rawPair
    (fun _ hl _ hv _ hx => congrArg Prod.fst ((h.book _ hl).cross.decent.wall hv hx))
    (fun _ hl => ((h.book _ hl).cross.stripped.wall.fst.mono h.twice).restrict guest_le)

section
variable [ArcTheory] [ElemTheory]

theorem seat {r} (hr : 0 ≤ r) :
    (Mesh.disc r (reel d)).pad.Map (Mesh.disc r (ice d)).pad d.booth.seat :=
  ((plain h.sound).seat_light (abs_le.mpr (shift h.sound).lo) hr).map Booth.reel_ice

theorem phaseReel (i) : Swatches (labels d).set (reel d) d.booth.trueOpt
    (Check.phasePrice true HG) (fun l x => c.phase l i (d.booth.seat x)) where
  fringe := (h.phase i).fringe.comp (.pair .left ((h.seat gloss_pos.le).comp .right))
  tiles := by
    intro l hl v hv x hx
    have t := (h.phase i).tiles l hl (Ticks.slides_seat hv x) (Booth.reel_ice hx)
    rw [add_sub_cancel] at t
    exact t

theorem light : Swatches (labels d).set (reel d) d.booth.trueOpt
    (principal d) (c.hand d).light :=
  .both fun i => (h.phaseReel i).strip (f := fun l => (c.leg l i).a) (h.rawA i)
    (fun _ hl _ hv _ hx => congrArg Prod.fst (((h.book _ hl).first.hard i).decent.reel hv hx))
    (fun _ hl => (((h.book _ hl).first.hard i).stripped.reel.fst.mono h.price).restrict guest_le)

theorem fine [GenericTheory] [IntegrationTheory] : (c.hand d).Fine d where
  symm := h.symm
  lofted := Hand.a_lofted h.handLofted
  g := h.swatchG
  a := h.swatchA
  μ := h.profile.μ
  q := store_mono h.profile.q le_rfl (by norm_num [gloss])
  soft := h.swatchY.mono (by norm_num [Check.softPrice])
  phase := h.freq.phase
  geom := h.geom
  light := h.light
  coat := h.coat
  cross := h.cross

end
end Cargo.Packed

/-! ## Recovering the fields and their germs -/

theorem wave_wash {Y : Type} [AddCommGroup Y] [Module KC Y] (t : K) (y : Y) :
    KC.wave t • KC.wave (-t) • y = y := by
  rw [smul_smul, ← KC.wave_add, add_neg_cancel, KC.wave_zero, one_smul]

theorem wave_skew {m : Paint KC} (h : Drum.skew m = m) (t : K) :
    KC.wave t • Drum.skew (KC.wave (-t) • m) = m := by
  rw [← Drum.skewLinear_apply, map_smul, wave_wash, Drum.skewLinear_apply, h]

namespace Cargo.Packed
variable (h : c.Packed d)
include h

section
variable [SpoolTheory] {x : KV 4}

omit h in
theorem nearYard (hx : x ∈ brink) : disc gloss x ⊆ Yard :=
  cozy_yard.sub (brink_yard hx)

theorem eqY (hx : x ∈ brink) : EqOn (c.cache d).base (c.hand d).soft (disc gloss x) :=
  fun _ hy => ((c.hand d).base_eq h.sound hx hy).trans (h.skew (nearYard hx hy))

theorem eqLeg (hx : x ∈ brink) (hl : l ∈ (labels d).set) (i) :
    EqOn ((c.cache d).leg l i) (c.leg l i).y (disc gloss x) :=
  fun y hy => ((c.hand d).leg_eq h.sound hx l i hy).trans
    (wave_skew (((h.book l hl).first.hard i).decent.skew _ (nearYard hx hy)) (c.phase l i y))

theorem eqMixed (hx : x ∈ brink) (hl : l ∈ (labels d).set) :
    EqOn ((c.cache d).mixed l) (c.pair l).y (disc gloss x) :=
  fun y hy => ((c.hand d).mixed_eq h.sound hx l hy).trans
    (wave_skew ((h.book l hl).cross.decent.skew _ (nearYard hx hy)) (c.mixedPhase l y))

theorem eqDg (hx : x ∈ front d) (hl : l ∈ (labels d).set) (i) :
    EqOn ((c.cache d).dg l i) (c.leg l i).g (disc gloss x) := by
  intro y hy
  apply ((c.hand d).dg_eq h.sound hx l i hy).trans
  show _ • evenM (KC.wave (-c.phase l i y) • _) = _
  rw [even_fix]
  · exact wave_wash ..
  exact (((h.book l hl).first.hard i).decent.symm _ ((shift h.sound).from_scene hx hy)).1.smul _

theorem eqDa [ArcTheory] [ElemTheory] [IntegrationTheory]
    {y} (hy : y ∈ back d) (l i) :
    EqOn ((c.cache d).da d.booth.toTicks l i) (c.leg l i).a (disc gloss y) :=
  fun w hw => ((c.hand d).da_eq h.sound hy l i hw).trans
    (wave_wash (c.phase l i (d.booth.seat w)) ((c.leg l i).a w))

end

section
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem eqA {x} (hx : x ∈ back d) :
    EqOn (c.seed d).a (c.hand d).a (disc gloss x) :=
  h.fine.a_eq h.sound hx

theorem eqG [SpoolTheory] {x} (hx : x ∈ front d) :
    EqOn (c.seed d).g (c.hand d).g (disc gloss x) :=
  h.fine.g_eq h.sound hx

end
end Cargo.Packed

/-! ## Collapse to the wall -/

theorem trace_eq {B : Type} [AddCommGroup B] [SMul K B] [Prices B] [PriceGroup B]
    {f g : KV 4 → B} {x} {p} (e : EqOn f g (disc p x)) :
    Cache.traceZ f x = Cache.traceZ g x :=
  Prod.ext (e mem_disc_self) (difZ_congr ((disc_mem_nhdsZ p).mono e) _)

namespace Cargo.Packed
variable [SpoolTheory] {x : KV 4}
  (h : c.Packed d)
include h

theorem collapse (hl : l ∈ (labels d).set) (hx : z x = 0) :
    (c.cache d).collapse (c.seed d) d.soon HG d.height l x = 0 := by
  rw [Cache.collapse, trace_eq (h.eqLeg (wall_brink hx) hl true),
    trace_eq (h.eqLeg (wall_brink hx) hl false), sub_eq_zero]
  exact (h.book l hl).first.collapse x hx

section
variable [ArcTheory] [GenericTheory] [IntegrationTheory]

theorem trace (hx : x ∈ brink) :
    Cache.traceZ (c.cache d).base x =
      Cache.traceZ c.y x + ∫ᶻ l, Cache.traceZ (c.soft l).y x ∂(labels d) := by
  rw [trace_eq (h.eqY hx)]
  unfold Cache.traceZ
  rw [integralZ_pair]
  have k := brink_yard hx
  have a := (h.incorporate h.softY).fringe.holAt cozy_yard k
  refine Prod.ext rfl (((h.y.holAt cozy_yard k).difZ_add a _).trans ?_)
  exact congrArg (_ + ·) (h.softY.fringe.difZ_integral_left cozy_yard k _)

theorem collapseMean (hx : z x = 0) :
    (c.cache d).collapseMean (c.seed d) d.soon x = 0 := by
  have k := wall_brink hx
  have a :
      (∫ᶻ l, Cache.traceZ (c.soft l).y x ∂(labels d)) +
      (2 : K) • (∫ᶻ l, Tint.re (Cache.traceZ ((c.cache d).mixed l) x) ∂(labels d)) = 0 := by
    rw [← integralZ_smul, ← integralZ_add]
    refine (integralZ_congr (g := fun _ => 0) ?_).trans (integralZ_zero _)
    intro l hl
    dsimp only
    rw [trace_eq (h.eqMixed k hl)]
    exact (h.book l hl).collapse x hx
  dsimp only [Cache.collapseMean]
  change _ + (2:K) • integralZ (labels d) _ - _ = 0
  rw [h.trace k, add_assoc, a, add_zero, sub_eq_zero]
  have b := h.shore.cauchy x hx
  exact Prod.ext b.1 b.2

end

/-! ## Support, gauge and phase -/

variable {i : Bool}

omit [SpoolTheory] in
private theorem outside {S} (hi : i ∈ S)
    (n : ¬ (c.seed d).Here l i (Check.thin true) x) :
    ¬ Probe.Window d l.slot.chord S x := by
  intro w
  obtain ⟨δ, a, j, zj, m⟩ := w i hi
  refine n ((Hand.here _).mpr ⟨j, zj, m.trans (mul_le_mul_of_nonneg_right ?_
    h.sound.good.ticks.pitch_pos.le)⟩)
  have b := lt_of_abs_lt (((Price.ofNat 10).mul_high a).abs_lt_mon)
  rw [zero_add, mon_zero] at b
  simp only [Check.thin, Bool.cond_true]
  linarith only [b]

variable (hl : l ∈ (labels d).set)
include hl

theorem g_off (hx : x ∈ front d) (n : ¬ (c.seed d).Here l i (Check.thin true) x) :
    (c.cache d).dg l i x = 0 :=
  (h.eqDg hx hl i mem_disc_self).trans (congrArg Prod.fst
    (((h.book l hl).first.hard i).ice _ (front_ice h.sound hx) (h.outside rfl n)))

theorem a_off [ArcTheory] [ElemTheory] [IntegrationTheory] {y} (hy : y ∈ back d)
    (n : ¬ (c.seed d).Here l i (Check.thin true) (d.booth.seat y)) :
    (c.cache d).da d.booth.toTicks l i y = 0 :=
  (h.eqDa hy l i mem_disc_self).trans (congrArg Prod.fst
    (((h.book l hl).first.hard i).reel _ (back_reel h.sound hy) (h.outside rfl n)))

theorem leg_off (hx : x ∈ brink) (n : ¬ (c.seed d).Here l i (Check.thin true) x) :
    (c.cache d).leg l i x = 0 :=
  (h.eqLeg hx hl i mem_disc_self).trans (congrArg Prod.fst
    (((h.book l hl).first.hard i).wall _ (brink_yard hx) (h.outside rfl n)))

theorem mixed_off (hx : x ∈ brink) (n : ¬ (c.seed d).Here l i (Check.thin true) x) :
    (c.cache d).mixed l x = 0 :=
  (h.eqMixed hx hl mem_disc_self).trans (congrArg Prod.fst
    ((h.book l hl).cross.wall _ (brink_yard hx) (h.outside (mem_univ _) n)))

theorem gauge (hx : x ∈ front d) (hz : Check.onset true ≤ z x) :
    (c.cache d).gauge (c.seed d) l i x = 0 := by
  have m := ((h.book l hl).first.single i).gauge _ (front_ice h.sound hx)
  rw [h.off x hz, zero_smul, sub_zero] at m
  rw [Cache.gauge, h.eqDg hx hl i mem_disc_self]
  exact m

theorem wall (hx : z x = 0)
    (k : (c.seed d).Here l i (Check.wide true) x) :
    Price (Check.phaseGain true HG)
      ((c.cache d).phase l x i - (c.seed d).wallPhase d.soon HG l x) := by
  rw [cache, (c.hand d).phase_eq h.sound (.inr (wall_brink hx)) l mem_disc_self]
  exact h.freq.wall l hl i x hx ((Hand.here _).mp k)

theorem phaseError [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [PorchTheory]
    (hx : x ∈ front d) (k : (c.seed d).Here l i (Check.wide true) x) :
    Price gain ((c.cache d).phaseError (c.seed d) d.soon HG l i x) :=
  h.fine.phasePrice h.toLarge hl hx
    (stable h.sound (ice_dom h.sound (front_ice h.sound hx)))
    (h.freq.eikonal l hl i x hx ((Hand.here _).mp k))

end Cargo.Packed

/-! ## Billing at a site

We now prepare the passage from residual statements at the base field
to the checkpoint residuals. The old point here is the base field,
the new point the actual handoff field (including quadratic interactions).

`Desk`: fields involved in testing one of the operators,
at a fixed site (that parameter is suppressed).
`Account`: that we understand the jets well enough to do the bookkeeping.
`View`: that the operator can be computed effectively at these jets.
Then we compare leg residuals, mean (prepaid) residuals and also
a mixed-leg expression.
-/

open Letter (Sleeve bundle bundleOpt)
open Tint (re im wash bar)

def penny (d : Day) := principal d - 2*raw
def toll := -(HG/500)
def jar (d : Day) := toll + 2 * penny d

omit [Zoom] in
theorem raw_pos : 0 < raw := gloss_pos.trans_le gloss_raw

theorem penny_soft (d : Day) : 2 * penny d ≤ 2 * principal d - 2*raw := by
  unfold penny; rarith [raw_pos]

namespace Large
variable (h : Large d)
include h

theorem room : 1000 < step d - 2*raw := by
  dsimp [step, raw, Probe.Band.rate]
  rarith [h.high]

theorem jar_gt : 1000 < jar d := by
  simp only [jar, toll, penny, principal, Check.wavePrice, raw, Probe.Band.rate, Bool.cond_true]
  rarith [h.high, h.h₁]

theorem coarse_room : coarse d ≤ jar d - 3000 := by
  simp only [coarse, Check.coarse, jar, toll, penny, principal, Check.wavePrice,
    raw, Probe.Band.rate, Bool.cond_true]
  rarith [h.high, h.h₁]

theorem single_room : single d ≤ jar d + penny d - 3000 := by
  simp only [single, Check.single, jar, toll, penny, principal, Check.wavePrice,
    raw, Probe.Band.rate, Bool.cond_true]
  rarith [h.high, h.h₁]

theorem mean_room : mean d ≤ 2 * jar d - 4000 := by
  simp only [mean, Check.mean, jar, toll, penny, principal, Check.wavePrice,
    raw, Probe.Band.rate, Bool.cond_true]
  rarith [h.high, h.h₁]

theorem coarse_pos : 0 < coarse d := by
  simp only [coarse, Check.coarse, Bool.cond_true]
  rarith [h.high, h.h₁]

theorem coarse_mean : coarse d ≤ mean d := by
  simp only [coarse, Check.coarse, mean, Check.mean, Bool.cond_true]
  rarith [h.high, h.h₁]

end Large

structure Desk (X U J : Type) where
  nominal : X
  old : X
  new : X
  soft : Label K → X
  leg : Label K → Bool → U
  finalLeg : Label K → Bool → U
  regular : Set X
  jet : X → J

namespace Desk

variable {X U J V : Type} (a : Desk X U J)
  [AddCommGroup X] [Hue X U] [Tint U X]
  [AddCommGroup J] [Module K J] [Prices J] [Arcs J] [Cart J]
  [Hue J V] [Tint V J] [Prices V]

def cast : U → V := tint a.jet
def allowed (u : U) := re u ∈ a.regular ∧ im u ∈ a.regular

/-- The two directions have matching jets. -/
structure Match (u v : U) : Prop where
  left : a.allowed u
  right : a.allowed v
  eq : a.cast v = a.cast u

abbrev center := a.jet a.old
abbrev move := a.jet a.new
abbrev disc := ZoomCalc.disc 1000 (a.jet a.nominal)
abbrev cash (l i) := a.cast (a.leg l i)
abbrev pair (l) := a.jet (a.soft l)

variable {J₀ V₀ : Type} [Reps J J₀]
  [Arcs V] [Reps V V₀]

structure Account (d : Day) (a : Desk X U J) : Prop extends Large d where
  mass : Price toll (labels d).mass
  old : a.old ∈ a.regular
  new : a.new ∈ a.regular
  center : a.center ∈ a.disc
  move : a.move = a.center + integralZ (labels d) a.pair
  pair : Fringe (pool d) (2 * penny d) a.pair
  soft (l : Label K) (hl : l ∈ (labels d).set) : a.soft l ∈ a.regular
  cash : Fringe (pool d) (penny d) a.cash
  leg (l : Label K) (hl : l ∈ (labels d).set) (i) : a.Match (a.leg l i) (a.finalLeg l i)
  neg {x} : x ∈ a.regular → -x ∈ a.regular ∧ a.jet (-x) = -a.jet x

namespace Account
variable {a} (h : Account d a)
include h

theorem bar_cast {u} (hu : a.allowed u) :
    a.allowed (bar u) ∧ a.cast (bar u) = bar (a.cast u) := by
  simp only [allowed, cast, tint, Tint.re_bar, Tint.im_bar]
  refine ⟨⟨hu.1, (h.neg hu.2).1⟩,?_⟩
  rw [(h.neg hu.2).2, Tint.bar, Tint.re_pack, Tint.im_pack]

theorem mirror {u v} (m : a.Match u v) : a.Match (bar u) (bar v) where
  left := (h.bar_cast m.left).1
  right := (h.bar_cast m.right).1
  eq := by rw [(h.bar_cast m.right).2, (h.bar_cast m.left).2, m.eq]

end Account

variable [GenericTheory] [IntegrationTheory] [AddCommGroup J₀] [Module ℝ J₀] [RepsCart J J₀]

namespace Account
variable {a} (h : Account d a)
include h

theorem price : Price (jar d) (a.move - a.center) := by
  rw [h.move, add_sub_cancel_left]
  exact price_integralZ_finite h.mass h.pair.lift fun _ hl => h.pair.price hl

theorem near : High 1000 (a.move - a.center) :=
  h.price.high h.jar_gt

theorem in_disc : a.move ∈ a.disc :=
  disc_subset h.center h.near

end Account

variable [Module K X]
variable {Y W : Type} [AddCommGroup Y] [Module K Y]
  [Prices Y] [Arcs Y] [Cart Y]

structure View (f : X → Y) (ψ : J → Y) : Prop where
  sleeve : Sleeve (a.jet a.nominal) ψ
  factor {x} : x ∈ a.regular → a.jet x ∈ a.disc → FactorsAt f x a.regular ψ a.jet

namespace Account
variable {a} (h : Account d a)
  {f : X → Y} {ψ : J → Y} (v : a.View f ψ)
include h v

theorem prepaid_new :
    prepaid (labels d) f a.new a.finalLeg =
      prepaid (labels d) ψ a.move a.cash := by
  have k := v.factor h.new h.in_disc
  rw [Letter.prepaid_eq, Letter.prepaid_eq, k.value]
  refine congrArg (_ + ·) (integralZ_congr fun l hl => Finset.sum_congr rfl fun i _ => ?_)
  rw [Desk.cash, ← (h.leg l hl i).eq, Letter.coin, Letter.coin, cast, tint,
    Tint.re_pack, Tint.im_pack]
  have m := (h.leg l hl i).right
  exact congrArg₂ (· + ·) (k.difZ₂ m.1 m.1) (k.difZ₂ m.2 m.2)

end Account

variable [Tint.Priced V J] [ArcTheory]

section
variable [Hue Y W] [Tint W Y] [AddCommGroup W]
  [Prices W] [Tint.Plus W Y] [Tint.Priced W Y]

namespace Account
variable {a} (h : Account d a)
  {f : X → Y} {ψ : J → Y} (v : a.View f ψ)
include h v

theorem shift {p u u'} (m : a.Match u u') (hp : Price p (a.cast u)) :
    Price (jar d + p - 3000) (var1 f a.new u' - var1 f a.old u) := by
  rw [(v.factor h.new h.in_disc).var1 m.right, (v.factor h.old h.center).var1 m.left]
  rw [show tint a.jet u' = tint a.jet u from m.eq]
  exact (v.sleeve.shift h.center).shift_var1 h.near h.price hp

theorem payLeg (hl : l ∈ (labels d).set) (i) :
    Price (single d) (var1 f a.new (a.finalLeg l i) - var1 f a.old (a.leg l i)) :=
  (h.shift v (h.leg l hl i) ((h.cash.price hl).apply i)).mono h.single_room

theorem shift_two {p u u' z z'} (m : a.Match u u') (n : a.Match z z')
    (hp : Price p (a.cast u)) (hq : Price p (a.cast z)) :
    Price (jar d + p + p - 4000) (var2 f a.new u' z' - var2 f a.old u z) := by
  rw [(v.factor h.new h.in_disc).var2 m.right n.right,
    (v.factor h.old h.center).var2 m.left n.left]
  rw [show tint a.jet u' = tint a.jet u from m.eq, show tint a.jet z' = tint a.jet z from n.eq]
  exact (v.sleeve.shift h.center).shift_var2 h.near h.price hp hq

theorem payMixed [PriceGroup W] {u u'} (hl : l ∈ (labels d).set)
    (m : a.Match u u') (hp : Price (2 * penny d) (a.cast u))
    (r : var1 f a.old u + var2 f a.old (a.leg l true) (bar (a.leg l false)) = 0) :
    Price (mean d) (var1 f a.new u' +
      var2 f a.new (a.finalLeg l true) (bar (a.finalLeg l false))) := by
  have b : Price (penny d) (a.cast (bar (a.leg l false))) := by
    rw [(h.bar_cast (h.leg l hl false).left).2, Tint.price_iff (A := J),
      Tint.re_bar, Tint.im_bar]
    have k := (Tint.price_iff (A := J)).mp ((h.cash.price hl).apply false)
    exact ⟨k.1, k.2.neg⟩
  have q := h.shift_two v (h.leg l hl true) (h.mirror (h.leg l hl false))
    ((h.cash.price hl).apply true) b
  rw [← sub_zero (_+_), ← r, add_sub_add_comm]
  refine ((h.shift v m hp).mono (h.mean_room.trans ?_)).add (q.mono (h.mean_room.trans ?_))
  all_goals unfold jar toll; rarith

end Account
end

variable [Hue Y W] [Tint W Y] [AddCommGroup W] [Tint.Plus W Y]

/-- Real part of a phase-neutral interaction, for label l. -/
def conjugate (f : X → Y) (l : Label K) : Y :=
  re (var1 f a.old (wash (a.soft l)) +
    ∑ i, var2 f a.old (a.leg l i) (bar (a.leg l i)))

namespace Account
variable {a} (h : Account d a)
  {f : X → Y} {ψ : J → Y} (v : a.View f ψ)
include h v

omit [GenericTheory] [IntegrationTheory] [AddCommGroup J₀] [Module ℝ J₀]
  [RepsCart J J₀] [Tint.Priced V J] in
theorem conjugate_eq (hl : l ∈ (labels d).set) :
    a.conjugate f l =
      difZ ψ a.center (a.pair l) + ∑ i, Letter.coin ψ a.center (a.cash l i) := by
  have k := v.factor h.old h.center
  rw [conjugate, Tint.re_add, var1, tint, Tint.re_pack, Tint.re_wash, k.difZ (h.soft l hl)]
  apply congrArg (_ + ·)
  change Tint.reAdd (∑ i, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have m := (h.leg l hl i).left
  rw [k.var2 m (h.bar_cast m).1, (v.sleeve.shift h.center).coin_eq]
  exact congrArg (fun z => re (var2 ψ a.center (a.cash l i) z)) (h.bar_cast m).2

variable [AddCommGroup V] [Module K V] [Cart V] [Tint.Plus V J] [Tint.Via K V J]
  [AddCommGroup V₀] [Module ℝ V₀] [RepsCart V V₀]
  {Y₀ : Type} [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
include Y₀

/-- As long as we can identify the conjugate-pair interaction with
R, we can replace prepayment by including R in the mean. -/
theorem payMean {R : Label K → Y}
    (e : ∀ l ∈ (labels d).set, a.conjugate f l = R l) :
    Price (mean d) (prepaid (labels d) f a.new a.finalLeg -
      (f a.old + integralZ (labels d) R)) := by
  have s := v.sleeve.shift h.center
  have E i hl := (e i hl).symm.trans (h.conjugate_eq v hl)
  have l : LiftsOn R (labels d).set :=
    ((h.pair.lift.linear s.holAt.difZLinear).add
      (.sum fun i _ => s.lifts_coin (h.cash.lift.apply i))).congr (fun _ hl => (E _ hl).symm)
  have k := s.pay h.mass h.cash.lift (fun _ hl => h.cash.price hl)
    h.near h.price l h.pair.lift (h.mean_room.trans (by rarith))
    (h.mean_room.trans (by unfold jar; rarith)) (by
      intro l hl; rw [E l hl, sub_self]; exact .zero)
  have z : a.center - a.move + integralZ (labels d) a.pair = 0 := by
    rw [sub_add_eq_add_sub, ← h.move, sub_self]
  rw [z, show difZ ψ a.center 0 = 0 from map_zero s.holAt.difZLinear, sub_zero] at k
  rw [h.prepaid_new v, (v.factor h.old h.center).value]
  exact k.sub_symm

theorem payCoarse :
    Price (coarse d) (f a.new - prepaid (labels d) f a.new a.finalLeg) := by
  rw [h.prepaid_new v, (v.factor h.new h.in_disc).value]
  exact ((v.sleeve.shift h.in_disc).prepaid_sub h.mass h.cash.lift
    (fun _ hl => h.cash.price hl)).sub_symm.mono h.coarse_room

end Account
end Desk

/-! ## Putting jets on account -/

open Filter

section
variable {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X]
  {S : Set X}

omit [Zoom] in
theorem tight_cozy (z : (Mesh.disc gloss S).Cozy) : (Mesh.disc raw S).Cozy :=
  Mesh.cozy_disc fun _ hx _ hy => z.sub hx (High.mono hy gloss_raw)

theorem tight_le [Arcs X] : tight S ≤ isotropic S :=
  Mesh.pad_mono (Mesh.disc_mono gloss_raw Subset.rfl)

end

/-- One group of fields on an aperture. -/
structure Parcel (X A B : Type) where
  set : Set X
  nominal : X → A
  old : X → A
  new : X → A
  soft : Label K → X → A
  leg : Label K → Bool → X → B
  finalLeg : Label K → Bool → X → B

namespace Parcel

variable {X A B X₀ A₀ B₀ : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

section Fields
variable [AddCommGroup X] [Prices X] [PriceGroup X] [Arcs X]

section
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Tint B A] [Tint.Plus B A] [Tint.Via K B A]

omit [PriceGroup X] in
theorem parts {f : X → B} {x} (h : HolAt f x) :
    HolAt (re f) x ∧ HolAt (im f) x :=
  ⟨h.linear ((LinearMap.fst ..).comp (Tint.axes K B).toLinearMap),
    h.linear ((LinearMap.snd ..).comp (Tint.axes K B).toLinearMap)⟩

end

def extra (d : Day) (f : Parcel X A B) (x) :=
  ∫ᶻ l, f.soft l x ∂(labels d)

variable [Reps X X₀] [Reps A A₀] [Reps B B₀] [Prices B] [Arcs B]

structure Good (d : Day) (f : Parcel X A B) (x : X) : Prop extends Large d where
  mass : Price toll (labels d).mass
  cozy : (Mesh.disc raw f.set).Cozy
  mem : x ∈ f.set
  nominal : HolAt f.nominal x
  step : Fringe (tight f.set) (Peel.step d) (f.old - f.nominal)
  soft : Fringe ((pool d).prod (tight f.set)) (2 * principal d)
    (fun p => f.soft p.1 p.2)
  leg (i) : Fringe ((pool d).prod (tight f.set)) (principal d)
    (fun p => f.leg p.1 i p.2)
  new_eq : f.new =ᶠ[nhdsZ x] f.old + f.extra d
  leg_eq : ∀ l ∈ (labels d).set, ∀ i, f.finalLeg l i =ᶠ[nhdsZ x] f.leg l i

namespace Good
variable {f : Parcel X A B} {x : X} (h : Good d f x)
include h

theorem old : HolAt f.old x := by
  rw [← sub_add_cancel f.old f.nominal]
  exact (h.step.holAt h.cozy h.mem).add h.nominal

theorem soft_regular (hl : l ∈ (labels d).set) : HolAt (f.soft l) x :=
  (h.soft.fixLeft hl).holAt h.cozy h.mem

theorem leg_regular (hl : l ∈ (labels d).set) (i) : HolAt (f.leg l i) x :=
  ((h.leg i).fixLeft hl).holAt h.cozy h.mem

variable [GenericTheory] [IntegrationTheory] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

theorem extra : HolAt (f.extra d) x :=
  ((h.soft.comp (.pair .right .left)).integral h.mass).holAt h.cozy h.mem

theorem new : HolAt f.new x :=
  (h.old.add h.extra).congr h.new_eq.symm

end Good
end Fields

section Spacetime

def desk (f : Parcel (KV 4) A B) (x : KV 4) : Desk (KV 4 → A) (KV 4 → B) (Letter.Bundle A) where
  nominal := f.nominal
  old := f.old
  new := f.new
  soft := f.soft
  leg := f.leg
  finalLeg := f.finalLeg
  regular := {g | HolAt g x}
  jet := bundle x

variable {f : Parcel (KV 4) A B} {x : KV 4} [ArcTheory]

/-- To compute at a point, all we need is a bounded analytic operator
on jets which represents our expression in a convenient disc. -/
theorem view {Y : Type} [Prices Y] [Arcs Y] {F : (KV 4 → A) → Y} {ψ : Letter.Bundle A → Y}
    (s : Sleeve (bundle x f.nominal) ψ)
    (e : ∀ g, HolAt g x → bundle x g ∈ disc 1000 (bundle x f.nominal) → F g = ψ (bundle x g)) :
    (f.desk x).View F ψ where
  sleeve := s
  factor := by
    intro g hg hx
    refine .localize (p := 1000) hg ?_ (fun _ ha b => e _ ha (disc_subset hx b))
    intro a ha b hb t
    change HolAt _ _ at ha hb
    have ht : HolAt (t • b) x := (HolAt.const t).smul hb
    exact ⟨ha.add ht, by dsimp [desk]; rw [Letter.bundle_add ha ht, Letter.bundle_smul hb]⟩

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Hue A B] [Tint B A] [Tint.Plus B A] [Tint.Via K B A]

theorem match_of_germ {g g' : KV 4 → B} (hg : HolAt g x)
    (e : g' =ᶠ[nhdsZ x] g) : (f.desk x).Match g g' where
  left := parts hg
  right := parts (hg.congr e.symm)
  eq := (Letter.tint_bundle (hg.congr e.symm)).trans
    ((Letter.bundle_congr e).trans (Letter.tint_bundle hg).symm)

variable [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  [GenericTheory] [IntegrationTheory]

theorem Good.account (h : Good d f x) : Desk.Account d (f.desk x) where
  toLarge := h.toLarge
  mass := h.mass
  old := h.old
  new := h.new
  center := by
    have k := ((h.step.bundle_solo h.cozy raw_pos.le le_rfl).price h.mem).high h.room
    rw [Letter.bundle_sub h.old h.nominal] at k
    exact k
  move := (Letter.bundle_congr h.new_eq).trans <|
    (Letter.bundle_add h.old h.extra).trans <|
    congrArg _ (h.soft.bundle_integral h.cozy h.mem)
  pair := ((h.soft.bundle h.cozy raw_pos.le le_rfl).fixRight h.mem).mono (penny_soft d)
  soft _ hl := h.soft_regular hl
  cash := .pi fun i =>
    (((h.leg i).bundle h.cozy raw_pos.le le_rfl).fixRight h.mem).congr
      (fun _ hl => (Letter.tint_bundle (h.leg_regular hl i)).symm)
  leg _ hl i := match_of_germ (h.leg_regular hl i) (h.leg_eq _ hl i)
  neg hg := ⟨HolAt.neg hg, Letter.bundle_neg hg⟩

end Spacetime

end Parcel

/-! ### Optical fields -/

namespace Opt

abbrev Metric := Parcel (KV 4) (Sq 4 K) (Sq 4 KC)
abbrev Generator := Parcel (TS K) K KC

def desk (s : Stage) (x : TS K) (m : Metric) (a : Generator) :
    Desk (Letter.OptFields K) (Letter.OptFields KC) (Letter.BundleOpt K) where
  nominal := (m.nominal, a.nominal)
  old := (m.old, a.old)
  new := (m.new, a.new)
  soft l := (m.soft l, a.soft l)
  leg l i := (m.leg l i, a.leg l i)
  finalLeg l i := (m.finalLeg l i, a.finalLeg l i)
  regular := {f | HolAt f.2 x}
  jet := bundleOpt s x

variable [ArcTheory] {x : TS K} {m : Metric} {a : Generator}

theorem view {s : Stage} {q : TS K → K}
    (h : Sleeve (bundleOpt s x (m.nominal, a.nominal)) (Letter.opt s q x)) :
    (desk s x m a).View (fun v => s.booth.kl v.1 v.2 (clean q) x) (Letter.opt s q x) where
  sleeve := h
  factor := by
    intro g hg _
    refine .global hg ?_ (fun _ _ => rfl)
    intro v hv w hw t
    change HolAt _ _ at hv hw
    have ht : HolAt (t • w).2 x := (HolAt.const t).smul hw
    exact ⟨hv.add ht, (Letter.bundleOpt_add s hv ht).trans
      (congrArg _ (Letter.bundleOpt_smul s hw t))⟩

variable (s : Stage)

private theorem cast_eq {g : Letter.OptFields KC} (hg : HolAt g.2 x) :
    (desk s x m a).cast g = bundleOpt s x g :=
  Letter.tint_bundleOpt _ hg

private theorem match_of_germ {g g' : Letter.OptFields KC} (hg : HolAt g.2 x)
    (e : g'.2 =ᶠ[nhdsZ x] g.2) (e' : g'.1 (s.booth.seat x) = g.1 (s.booth.seat x)) :
    (desk s x m a).Match g g' where
  left := Parcel.parts hg
  right := Parcel.parts (hg.congr e.symm)
  eq := by rw [cast_eq s (g := g') (hg.congr e.symm), cast_eq s hg, Letter.bundleOpt_congr s e' e]

variable (p : (tight a.set).Map (tight m.set) s.booth.seat)
  (g : Parcel.Good d m (s.booth.seat x)) (h : Parcel.Good d a x)

omit [Zoom] [ArcTheory] in
private theorem cost : raw ≤ 2*raw := by rarith [raw_pos]
omit [Zoom] [ArcTheory] in
private theorem lose {p : ℝ} : p - 2*raw ≤ p := by rarith [raw_pos]

variable [GenericTheory] [IntegrationTheory]
include p g h

theorem account : Desk.Account d (desk s x m a) where
  toLarge := h.toLarge
  mass := h.mass
  old := h.old
  new := h.new
  center := by
    show High 1000 (bundleOpt s x (m.old, a.old) - bundleOpt s x (m.nominal, a.nominal))
    rw [← Letter.bundleOpt_sub s]
    · exact ((h.step.bundleOpt_solo (g := m.old-m.nominal) s ((g.step.comp p).mono lose)
        h.cozy cost).price h.mem).high h.room
    · exact h.old
    · exact h.nominal
  move := by
    let v := (m.old, a.old)
    let w := (m.extra d, a.extra d)
    calc
      _ = bundleOpt s x (v+w) :=
        Letter.bundleOpt_congr s (of_eventually_nhdsZ g.new_eq : _) h.new_eq
      _ = bundleOpt s x v + bundleOpt s x w := Letter.bundleOpt_add s h.old h.extra
      _ = _ := congrArg (_ + ·) (h.soft.bundleOpt_integral s (fun b => m.soft b.1 b.2) h.cozy h.mem)
  pair :=
    ((h.soft.bundleOpt (g := fun b => m.soft b.1 b.2) s
      ((g.soft.comp (.pair .left (p.comp .right))).mono lose)
      h.cozy cost).fixRight h.mem).mono (penny_soft d)
  soft _ hl := h.soft_regular hl
  cash := .pi fun i =>
    (((h.leg i).bundleOpt (g := fun b => m.leg b.1 i b.2) s
      (((g.leg i).comp (.pair .left (p.comp .right))).mono lose)
      h.cozy cost).fixRight h.mem).congr fun _ hl => (cast_eq s (h.leg_regular hl i)).symm
  leg _ hl i := match_of_germ s (h.leg_regular hl i) (h.leg_eq _ hl i)
    (of_eventually_nhdsZ (g.leg_eq _ hl i) : _)
  neg hv := ⟨HolAt.neg hv, Letter.bundleOpt_neg s hv⟩

end Opt

end

/-! ## Clearance -/

open ZoomCalc Set
open Ultra AxK
open scoped Matrix FastInstances FastInstances.Elementwise FastOrder
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

open Letter (bundle bundleOpt)
open Filter

variable {d : Day} {c : Cargo} {l : Label K}

/-- Optical safety on perturbing jets. -/
structure Helm (d : Day) : Prop where
  hol {x} : x ∈ reel d → HolAt d.seed.a x
  safe (s : Seed K) (e : s.toBooth = d.booth) (x) (hx : x ∈ reel d) :
    bundleOpt d.toStage x (s.g, s.a) ∈ disc 0 (Letter.oJet d x) →
    s.OptSafe (mon HG) x

/-! ## The actual parcels -/

omit [Zoom] in
theorem deposit {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    {p : ℝ} {x y : A} (h : Price p (x - y)) (k : Price p y) : Price p x := by
  simpa only [sub_add_cancel] using h.add k

omit [Zoom] in
private theorem free {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    {x : A} {p : ℝ} (e : x = 0) : Price p x := by
  rw [e]; exact .zero

namespace Cargo
section
variable (d : Day) (c : Cargo)

def paint : Parcel (KV 4) (Paint K) (Paint KC) where
  set := Yard
  nominal := d.y
  old := c.y
  new := (c.cache d).base
  soft l := (c.soft l).y
  leg l i := (c.leg l i).y
  finalLeg := (c.cache d).leg

def metric : Opt.Metric where
  set := ice d
  nominal := d.g
  old := c.g
  new := (c.seed d).g
  soft l := (c.soft l).g
  leg l i := (c.leg l i).g
  finalLeg := (c.cache d).dg

def generator : Opt.Generator where
  set := reel d
  nominal := d.seed.a
  old := c.a
  new := (c.seed d).a
  soft l := (c.soft l).a
  leg l i := (c.leg l i).a
  finalLeg := (c.cache d).da d.booth.toTicks

abbrev yDesk (x) := (c.paint d).desk x
abbrev gDesk (x) := Parcel.desk (c.metric d) x
abbrev oDesk (x) := Opt.desk d.toStage x (c.metric d) (c.generator d)
end

namespace Packed
variable (h : c.Packed d)
include h

theorem stamp [Letter.Theory] : Letter.Stamps d :=
  Letter.stamp h.sound (le_trans (by norm_num) h.tall)

variable [SpoolTheory]

theorem goodY {x} (hx : x ∈ brink) : Parcel.Good d (c.paint d) x where
  toLarge := h.toLarge
  mass := h.mass
  cozy := tight_cozy cozy_yard
  mem := brink_yard hx
  nominal := ⟨_, h.sound.stored.hol x⟩
  step := h.profile.y.restrict tight_le
  soft := h.softY.fringe.restrict (Pad.prod_mono le_rfl tight_le)
  leg := h.rawY
  new_eq := (disc_mem_nhdsZ gloss).mono (h.eqY hx)
  leg_eq _ hl i := (disc_mem_nhdsZ gloss).mono (h.eqLeg hx hl i)

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem goodG {x} (hx : x ∈ front d) : Parcel.Good d (c.metric d) x where
  toLarge := h.toLarge
  mass := h.mass
  cozy := tight_cozy (cozy_ice h.sound.good.ticks h.sound.good.frugal (shift h.sound).lo)
  mem := front_ice h.sound hx
  nominal := ⟨_, h.sound.ground.stored.hol x⟩
  step := h.profile.g.restrict tight_le
  soft := h.softG.fringe.restrict (Pad.prod_mono le_rfl tight_le)
  leg := h.rawG
  new_eq := (disc_mem_nhdsZ gloss).mono (h.eqG hx)
  leg_eq _ hl i := (disc_mem_nhdsZ gloss).mono (h.eqDg hx hl i)

theorem goodA (b : Helm d) {x} (hx : x ∈ back d) :
    Parcel.Good d (c.generator d) x where
  toLarge := h.toLarge
  mass := h.mass
  cozy := tight_cozy (cozy_reel h.sound)
  mem := back_reel h.sound hx
  nominal := b.hol (back_reel h.sound hx)
  step := h.profile.a.restrict tight_le
  soft := h.softA.fringe.restrict (Pad.prod_mono le_rfl tight_le)
  leg := h.rawA
  new_eq := (disc_mem_nhdsZ gloss).mono (h.eqA hx)
  leg_eq l _ i := (disc_mem_nhdsZ gloss).mono (h.eqDa hx l i)

theorem accountO (b : Helm d) {x} (hx : x ∈ back d) : Desk.Account d (c.oDesk d x) :=
  Opt.account d.toStage (h.seat raw_pos.le) (h.goodG (back_front h.sound hx)) (h.goodA b hx)

theorem safe (b : Helm d) {x} (hx : x ∈ back d) : (c.seed d).OptSafe (mon HG) x :=
  b.safe (c.seed d) rfl x (back_reel h.sound hx)
    (High.mono (h.accountO b hx).in_disc (by norm_num))

end Packed

/-! ## The four views -/

namespace Operators

abbrev yy (d : Day) (x) (y) := d.seed.drum.wave d.seed.ink y x
abbrev fabric (d : Day) (x) (y) := d.seed.drum.fabric y x
abbrev ein (x) (g : KV 4 → Sq 4 K) := WAction.B omega g x
abbrev opt (d : Day) (c : Cargo) (x) (v : Letter.OptFields K) :=
  d.booth.kl v.1 v.2 (clean (c.target d)) x

end Operators

open Operators

namespace Packed
variable [ArcTheory] [Letter.Theory] (h : c.Packed d)
include h

theorem waveView {x} (hx : x ∈ brink) :
    (c.yDesk d x).View (yy d x) (Letter.yy d.toStage x) :=
  Parcel.view (h.stamp.yy.sleeve (brink_yard hx)) (fun _ => h.stamp.yy_eq (brink_yard hx))

theorem fabricView {x} (hx : x ∈ brink) :
    (c.yDesk d x).View (fabric d x) (Letter.fabric d.toStage x) :=
  Parcel.view (h.stamp.fabric.sleeve (brink_yard hx)) (fun _ _ _ => rfl)

theorem einView {x} (hx : x ∈ front d) :
    (c.gDesk d x).View (ein x) (Letter.ein x) :=
  Parcel.view (h.stamp.ein.sleeve (front_ice h.sound hx)) (fun _ a _ => Letter.ein_eq a)

theorem optView {x} (hx : x ∈ back d) :
    (c.oDesk d x).View (opt d c x) (Letter.opt d.toStage (c.target d) x) := by
  have r : 3 * σG ∈ Icc σG (3 * σG) := ⟨by norm_num, le_rfl⟩
  have p : 1000 ≤ step d := by rarith [h.room, raw_pos]
  exact Opt.view ((h.stamp.opt r (h.profile.q.fringe_disc.mono p)).sleeve (back_reel h.sound hx))

end Packed

/-! ## Einstein and optical residuals -/

namespace Packed
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [SpoolTheory] [Letter.Theory]
  (h : c.Packed d)
include h

section
variable {x} (hx : x ∈ d.booth.Lane (night d))
include hx

theorem einMean : Price (mean d) ((c.cache d).einMean (c.seed d) d.soon x) := by
  let a := c.gDesk d x
  have f := lane_scene hx
  have r (l) (hl : l ∈ (labels d).set) : a.conjugate (ein x) l = (c.soft l).E x :=
    (congrArg Tint.re ((h.book l hl).soft.rows.ein x (front_ice h.sound f))).trans
      (Tint.re_wash ((c.soft l).E x))
  have p := (h.goodG f).account.payMean (h.einView f) r
  exact deposit p (h.residual x hx)

theorem einCoarse : Price (coarse d) ((c.seed d).ein x) :=
  deposit ((h.goodG (lane_scene hx)).account.payCoarse (h.einView (lane_scene hx)))
    ((h.einMean hx).mono h.coarse_mean)

theorem einLeg (hl : l ∈ (labels d).set) (i) :
    Price (single d) ((c.cache d).einLeg (c.seed d) l i x) := by
  have f := lane_scene hx
  apply deposit ((h.goodG f).account.payLeg (h.einView f) hl i)
  show Price _ (var1 (ein x) c.g (c.leg l i).g)
  have e : var1 (ein x) c.g (c.leg l i).g = (c.leg l i).E x :=
    ((h.book l hl).first.hard i).rows.ein x (front_ice h.sound f)
  rw [e]
  exact h.leg l hl i x hx

end

section
variable (b : Helm d) {x} (hx : x ∈ d.booth.Rink (night d))
include b hx

theorem optMean : Price (mean d) ((c.cache d).optMean (c.seed d) d.soon x) := by
  let a := c.oDesk d x
  have f := Booth.rink_reel hx
  have r (l) (hl : l ∈ (labels d).set) : a.conjugate (opt d c x) l = (c.soft l).O x :=
    (congrArg Tint.re ((h.book l hl).soft.rows.opt x (back_reel h.sound f))).trans
      (Tint.re_wash ((c.soft l).O x))
  exact deposit ((h.accountO b f).payMean (h.optView f) r) (h.optical x hx)

theorem optCoarse : Price (coarse d) ((c.seed d).opt x) :=
  deposit ((h.accountO b (Booth.rink_reel hx)).payCoarse (h.optView (Booth.rink_reel hx)))
    ((h.optMean b hx).mono h.coarse_mean)

theorem optLeg (hl : l ∈ (labels d).set) (i) :
    Price (single d) ((c.cache d).optLeg (c.seed d) l i x) := by
  have f := Booth.rink_reel hx
  apply deposit ((h.accountO b f).payLeg (h.optView f) hl i)
  let a := c.oDesk d x
  have h' := (h.book l hl).first
  have k := back_reel h.sound f
  have e : var1 (opt d c x) a.old (a.leg l i) = 0 :=
    ((h'.hard i).rows.opt x k).trans ((h'.single i).opt x k)
  rw [e]
  exact .zero

end

end Packed

/-! ## Wave and fabric residuals -/

namespace Packed
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [SpoolTheory] [Letter.Theory]
  (h : c.Packed d)
  {x} (hx : x ∈ brink)
include h hx

theorem waveMean : Price (mean d) ((c.cache d).waveMean (c.seed d) d.soon x) := by
  let a := c.yDesk d x
  have r (l) (hl : l ∈ (labels d).set) : a.conjugate (yy d x) l = 0 :=
    (congrArg Tint.re ((h.book l hl).soft.rows.wave x (brink_yard hx))).trans Tint.re_zero
  apply deposit ((h.goodY hx).account.payMean (h.waveView hx) r)
  change Price _ (d.seed.drum.wave _ c.y x + _)
  rw [h.shore.wave x hx, integralZ_zero, add_zero]
  exact .zero

theorem waveLeg (hl : l ∈ (labels d).set) (i) :
    Price (single d) ((c.cache d).waveLeg (c.seed d) l i x) := by
  apply deposit ((h.goodY hx).account.payLeg (h.waveView hx) hl i)
  let a := c.yDesk d x
  have e : var1 (yy d x) a.old (a.leg l i) = 0 :=
    ((h.book l hl).first.hard i).rows.wave x (brink_yard hx)
  show Price _ (var1 (yy d x) a.old (a.leg l i))
  rw [e]
  exact .zero

theorem waveMixed (hl : l ∈ (labels d).set) :
    Price (mean d) ((c.cache d).waveMixed (c.seed d) l x) := by
  let a := c.yDesk d x
  have w := brink_yard hx
  have g := tight_cozy cozy_yard
  have k := h.rawPair.fixLeft hl
  have r : HolAt (c.pair l).y x := k.holAt g w
  have m : a.Match (c.pair l).y ((c.cache d).mixed l) :=
    Parcel.match_of_germ r ((disc_mem_nhdsZ gloss).mono (h.eqMixed hx hl))
  have p : Price (2 * penny d) (a.cast (c.pair l).y) := by
    rw [show a.cast (c.pair l).y = bundle x _ from Letter.tint_bundle r]
    exact ((k.bundle_solo g raw_pos.le le_rfl).price w).mono (penny_soft d)
  exact (h.goodY hx).account.payMixed (h.waveView hx) hl m p ((h.book l hl).cross.rows.wave x w)

theorem fitLeg (hl : l ∈ (labels d).set) (i) :
    Price (single d) ((c.cache d).fitLeg (c.seed d) l i x) := by
  let a := c.yDesk d x
  have w := brink_yard hx
  have b := (h.book l hl).first.hard i
  have e : var1 (fabric d x) a.old (a.leg l i) = (c.leg l i).g x :=
    (b.rows.fabric x w).trans (b.decent.foam x (yard_subset_ice w) (brink_foam hx)).1.symm
  rw [Cache.fitLeg, h.eqDg (.inr hx) hl i mem_disc_self, ← e]
  exact (h.goodY hx).account.payLeg (h.fabricView hx) hl i

variable [ElemTheory]

theorem fitMean : Price (mean d) ((c.cache d).fitMean (c.seed d) d.soon x) := by
  let a := c.yDesk d x
  have w := brink_yard hx
  have r (l) (hl : l ∈ (labels d).set) : a.conjugate (fabric d x) l = (c.soft l).g x :=
    let b := (h.book l hl).soft
    let e := (b.decent.foam x (yard_subset_ice w) (brink_foam hx)).1
    (congrArg Tint.re ((b.rows.fabric x w).trans e.symm)).trans (Tint.re_wash ((c.soft l).g x))
  have e : (c.seed d).g x =
      fabric d x a.old + ∫ᶻ l, (c.soft l).g x ∂(labels d) :=
    (h.eqG (.inr hx) mem_disc_self).trans (congrArg (· + _) (h.shore.fabric x hx).symm)
  rw [Cache.fitMean, e]
  exact (h.goodY hx).account.payMean (h.fabricView hx) r

theorem fabric_det [PorchTheory] :
    mon HG ≤ |((c.seed d).drum.fabric (c.cache d).base x).det| := by
  have p : Price (coarse d) (fabric d x (c.cache d).base - (c.seed d).g x) :=
    ((h.goodY hx).account.payCoarse (h.fabricView hx)).sub_trans
      ((h.fitMean hx).mono h.coarse_mean)
  have k := stable h.sound (ice_dom h.sound (yard_subset_ice (brink_yard hx)))
  have j := k.move ((h.fine.g_price h.sound x).high h.step_pos)
  exact ((j.move (p.high h.coarse_pos)).det.mon_lt_abs (by norm_num)).le

end Packed

/-! ## The last checks -/

namespace Packed
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [SpoolTheory]
  (h : c.Packed d)
include h

theorem rim (x) (hx : z x = 0) : Price (coarse d) ((c.seed d).rim x) := by
  have g := h.goodG (.inr (wall_brink hx))
  have a : HolAt c.g x := g.old
  have b : HolAt (c.seed d).g x := g.new
  show Price _ (WAction.jet _ x - WAction.jet d.seed.drum.blank x)
  rw [← h.shore.jet x hx, ← Letter.bundle_eq_jet a, ← Letter.bundle_eq_jet b]
  exact g.account.price.mono (h.coarse_room.trans (by rarith))

variable [Letter.Theory] (b : Helm d)
include b

theorem coarse : Check.Coarse true (c.seed d) (night d) HG d.height where
  ein _ hx := h.einCoarse hx
  opt _ hx := h.optCoarse b hx
  rim := h.rim

theorem mean : Check.Mean true (c.seed d) (night d) (c.cache d) d.soon HG d.height where
  ein _ hx := h.einMean hx
  opt _ hx := h.optMean b hx
  fit _ hx := h.fitMean hx
  wave _ hx := h.waveMean hx
  collapse _ hx := free (h.collapseMean hx)

variable [PorchTheory]

theorem waves (l) (hl : l ∈ (labels d).set) :
    Check.Wave true (c.seed d) (night d) (c.cache d) d.soon HG d.height l where
  leg i := {
    phase := fun _ hx => h.phaseError hl (hx.elim lane_scene .inr)
    wall := fun _ => h.wall hl
    ein := fun _ hx => h.einLeg hx hl i
    gauge := fun _ hx a => free (h.gauge hl (lane_scene hx) a)
    opt := fun _ hx => h.optLeg b hx hl i
    fit := fun _ hx => h.fitLeg hx hl i
    wave := fun _ hx => h.waveLeg hx hl i
    g_off := fun _ hx n => free (h.g_off hl (lane_scene hx) n)
    a_off := fun _ hx n => free (h.a_off hl (Booth.rink_reel hx) n)
    leg_off := fun _ hx n => free (h.leg_off hl hx n)
    mixed_off := fun _ hx n => free (h.mixed_off hl hx n)
  }
  collapse _ hx := free (h.collapse hl hx)
  mixed _ hx := h.waveMixed hx hl

theorem guard : Check.Guard (c.seed d) (night d) (c.cache d) HG where
  det := h.fine.det h.toLarge
  radius := Hand.radius h.sound _
  fabric _ hx := h.fabric_det hx
  opt _ hx := h.safe b (Booth.rink_reel hx)

variable [AxK.Theory]

theorem output : Check.Output (c.seed d) (night d) (c.cache d) d.soon HG d.height where
  ready := h.fine.ready h.sound
  guard := h.guard b
  tests := {
    bounds := h.fine.bounds h.sound
    pen := h.fine.pen h.toLarge
    coarse := h.coarse b
    mean := h.mean b
    waves := h.waves b
  }

theorem clear (k : d.pencil.Near d.seed.pen (0.27 * d.k / HG)) :
    ∃ s : Seed K, s.CloseTo d.seed (d.k / (5 * HG)) ∧
      ∃ w, Check.Output s (night d) w d.soon HG d.height :=
  ⟨_, h.fine.close h.sound k, _, h.output b⟩

end Packed
end Cargo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Edge.Peel
