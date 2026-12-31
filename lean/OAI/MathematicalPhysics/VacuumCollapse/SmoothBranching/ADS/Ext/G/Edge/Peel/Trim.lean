module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorchTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorReel

/-!
# Peel. Global storage

Prepare the seed & cache of the next stage by trimming the fields down
to a narrow region, then folding the spatial coordinates. The regions
still cover everything we have to test for the next checkpoint.
Unlike cutting off at the boundary of the region, smooth tapering
here guarantees the liftability we need.

* `Hand`: the material we want to pass along;
* `sow`, `basket`: next seed and its cache after trimming;
* `Fine`: local price, regularity, period hypotheses;
* if `Fine`, we get the global checkpoint bounds, closeness
  (`close`), and the desired germs;
* we also pay for changes in metric at the phase tests and
  pencil tests.

Part of the evaluation step in the exact AdS iteration. The material
will come from evaluating solution profiles at the fixed angle zero,
after the full campaign. It includes some quadratic corrections
for the next stage's waves (the ones with no phase of their own).
The strong estimates available from the last activation will let us
perform this correction while still solving the equations to the
necessary accuracy at the next frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Edge.Peel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Set
open Ultra AxK
open scoped Matrix FastInstances FastOrder
open scoped RealArith

variable [Zoom]

/-- Our common isotropic cost throughout this trimming operation. -/
def gloss : ℝ := 10^10

section

variable {I X Y A B J : Type}
  [Deck X] [AddCommGroup X] [Prices X] [PriceGroup X] [Arcs X] [Reps X A]
  [Prices Y] [Arcs Y] [Reps Y B] [Reps I J]

def isotropic (S : Set X) : Pad X := (Mesh.disc gloss S).pad

structure Swatch (S : Set X) (period : X) (p : ℝ) (f : X → Y) : Prop where
  fringe : Fringe (isotropic S) p f
  tiles : TilesOn period S f

structure Swatches (D : Set I) (S : Set X) (period : X) (p : ℝ) (f : I → X → Y) :
    Prop where
  fringe : Fringe ((Pad.loose D).prod (isotropic S)) p (fun a => f a.1 a.2)
  tiles : ∀ i ∈ D, TilesOn period S (f i)

variable {S : Set X} {D : Set I} {P Q : X} {p q : ℝ} {f : X → Y} {g : I → X → Y}

theorem Swatch.mono (h : Swatch S P p f) (l : q ≤ p) : Swatch S P q f :=
  ⟨h.fringe.mono l, h.tiles⟩

theorem Swatches.fix (h : Swatches D S P p g) {i} (hi : i ∈ D) : Swatch S P p (g i) :=
  ⟨h.fringe.fixLeft hi, h.tiles i hi⟩

structure Cut (S : Set X) (P Q : X) (σ : X → K) (w : X → X) : Prop where
  still : (isotropic univ).Still S
  hem : Hem (isotropic univ) S 0 σ
  tiles : Tiles P σ
  wrap : Wrap P Q w

def trim [SMul K Y] (σ : X → K) (w : X → X) (f : X → Y) (x : X) : Y :=
  σ (w x) • f (w x)

variable {r s : ℝ}

theorem store_mono (h : Stored p r P f) (a : q ≤ p) (b : r ≤ s) : Stored q s P f :=
  ((h.fringe_disc.mono a).restrict (Mesh.pad_mono (Mesh.disc_mono b Subset.rfl))).toStored h.tile

omit [PriceGroup X] in
theorem storedOn_mono (h : StoredOn D p r P g) (a : q ≤ p) (b : r ≤ s) :
    StoredOn D q s P g where
  price _ hi _ := (h.price _ hi _).mono a
  hol _ hi _ := (h.hol _ hi _).mono fun _ hx => High.mono hx b
  tile := h.tile
  lift := h.lift

variable [AddCommGroup Y] [Module K Y]
  {σ : X → K} {w : X → X}

omit [Deck X] [AddCommGroup X] [Prices X] [PriceGroup X] [Arcs X] [Prices Y] [Arcs Y] in
theorem trim_eq {x} (h : σ x = 1) (k : w x = x) : trim σ w f x = f x := by
  rw [trim, k, h, one_smul]

omit [Prices Y] [Arcs Y] in
theorem Cut.beforeTiles (k : Cut S P Q σ w) (h : TilesOn P S f) :
    Tiles P (fun x => σ x • f x) := by
  intro _ ht x
  dsimp only
  rw [k.tiles ht x]
  by_cases hx : x ∈ S
  · rw [h ht hx]
  · rw [k.hem.vanish (mem_univ x) hx, zero_smul, zero_smul]

omit [Deck X] in
theorem isotropic_cut_le : (isotropic univ).cut S ≤ isotropic S :=
  fun _ h => ⟨h.plot, fun _ ht => (h.maps ht).2⟩

theorem store_add [Cart Y] [AddCommGroup B] [RepsGroup Y B] {f' : X → Y}
    (h : Stored p r P f) (k : Stored p r P f') : Stored p r P (fun x => f x + f' x) :=
  (h.fringe_disc.add k.fringe_disc).toStored fun _ ht _ =>
    congrArg₂ _ (h.tile ht _) (k.tile ht _)

variable [Cart Y] [AddCommGroup B] [Module ℝ B] [RepsCart Y B]

theorem Swatch.store (h : Swatch S P p f) (k : Cut S P Q σ w) :
    Stored p gloss Q (trim σ w f) := by
  have m := k.hem.smul_cut (h.fringe.restrict isotropic_cut_le) k.still
  rw [zero_add] at m
  exact (m.toFringe.toStored (k.beforeTiles h.tiles)).wrap k.wrap (by unfold gloss; positivity)

theorem Swatches.store (h : Swatches D S P p g) (k : Cut S P Q σ w) :
    StoredOn D p gloss Q (fun i => trim σ w (g i)) where
  price i hi := ((h.fix hi).store k).price
  hol i hi := ((h.fix hi).store k).hol
  tile i hi := ((h.fix hi).store k).tile
  lift := by
    let R := Pad.loose D
    have t : ((Pad.loose D).prod (isotropic univ)).cut (Prod.snd ⁻¹' S) ≤
        R.prod (isotropic S) := by
      intro _ j
      exact j.uncut.fst.pair ((j.uncut.snd.cut (fun _ a => (j.maps a).2)).mono isotropic_cut_le)
    have m := (k.hem.comp .right).smul_cut (h.fringe.restrict t) (k.still.preimage .right)
    exact m.toFringe.lift.comp
      (.pair LiftsOn.id.fst (k.wrap.lift.comp LiftsOn.id.snd (mapsTo_univ ..)))
      (fun _ hx => ⟨hx.1, mem_univ _⟩)

end

omit [Zoom] in section
theorem gloss_pos : 0 < gloss := by unfold gloss; positivity
theorem gloss_le : gloss ≤ Check.rate true HG := by norm_num [gloss, Check.rate]
theorem fee_le : wallFee ≤ gloss := by norm_num [gloss, wallFee]
private theorem fee_mem : wallFee ∈ Icc 0 wallFee := ⟨wallFee_pos.le, le_rfl⟩
end

/-! ## Clearing the yard and the ice -/

abbrev brink := Check.Collar true HG

def scene (b : Ticks K) (j : K) := (b.Ice j ∩ {x | 0 ≤ z x}) ∪ brink

structure Shift (b : Ticks K) (i j : K) : Prop where
  good : b.Good
  frugal : b.Frugal 0
  lo : i ∈ Icc (-1) 1
  hi : j ∈ Icc (-1) 1
  lt : i < j
  low : Low 0 (j - i)

def curtain (b : Ticks K) (i j : K) (x : KV 4) :=
  b.iceTaper i j x * yardCurtain x

section
variable {x y : KV 4} {b : Ticks K} {i j : K}

theorem wall_brink (hx : z x = 0) : x ∈ brink := by
  change |z x| ≤ 3 * mon _
  rw [hx, abs_zero]
  exact mul_nonneg (by norm_num) (mon_pos _).le

theorem brink_high (hx : x ∈ brink) : High wallFee (z x) :=
  (((Price.ofNat 3).mul (.mon (HG * (σG/500)))).of_abs_le
    (hx.trans (le_abs_self _))).high (by norm_num [wallFee])

theorem brink_yard (hx : x ∈ brink) : x ∈ Yard :=
  mem_yard ((brink_high hx).abs_lt_mon.le.trans
    (le_mul_of_one_le_left (mon_pos _).le (by norm_num)))

theorem brink_foam (hx : x ∈ brink) : x ∈ Foam (1/4) := by
  have a : High wallFee (4 * z x) := by
    simpa only [zero_add] using (Price.ofNat 4).mul_high (brink_high hx)
  have h : 4 * z x < wallUnit := lt_of_abs_lt a.abs_lt_mon
  exact mem_foam (by linarith only [h])

theorem lane_scene (hx : x ∈ b.Lane j) : x ∈ scene b j :=
  .inl ⟨lane_subset_ice hx, sub_nonneg.mpr hx.2⟩

theorem rink_scene {b : Booth K} (g : b.Plain) (k : |j| ≤ 1) {x}
    (hx : x ∈ b.Reel j) : b.seat x ∈ scene b.toTicks j :=
  .inl ⟨Booth.reel_ice hx, zero_le_one.trans (g.seat_z k hx).le⟩

theorem scene_ice (hx : x ∈ scene b j) : x ∈ b.Ice j :=
  hx.elim (fun h => h.1) (fun h => yard_subset_ice (brink_yard h))

private theorem tiles_radius : Tiles b.trueSpace srad := by
  intro v hv x
  have h : ksp (x + v) = ksp x := by
    funext n
    show x n.succ + v n.succ = _
    have a : Slides 0 (v n.succ) := by fin_cases n <;> exact hv _
    rw [a.eq_zero, add_zero]; rfl
  rw [srad, h]; rfl

private theorem tiles_taper : Tiles b.trueSpace (b.iceTaper i j) := by
  intro v hv x
  unfold Ticks.iceTaper Ticks.iceGate z
  rw [tiles_radius hv x]

private theorem tiles_curtain : Tiles b.trueSpace (curtain b i j) := by
  intro v hv x
  unfold curtain yardCurtain z
  rw [tiles_taper hv x, tiles_radius hv x]

variable [SpoolTheory]

theorem isotropic_space {r S} (hr : r ≤ wallFee) :
    isotropic S ≤ (Mesh.wall r S).pad := by
  apply Mesh.pad_mono
  apply (Mesh.disc_mono fee_le Subset.rfl).trans
  rw [← Mesh.cord_self]
  exact Mesh.cord_mono hr le_rfl Subset.rfl

omit [SpoolTheory] in
private theorem cozy_space {S} (h : (Mesh.wall wallFee S).Cozy) :
    (Mesh.disc gloss S).Cozy :=
  Mesh.cozy_disc fun _ hx _ hy => h.sub hx (h.disc hx (High.mono hy fee_le))

theorem cozy_yard : (Mesh.disc gloss Yard).Cozy :=
  cozy_space (belt_yard wallFee_pos fee_mem).cozy

theorem cozy_ice (g : b.Good) (f : b.Frugal 0) (hi : i ∈ Icc (-1) 1) :
    (Mesh.disc gloss (b.Ice i)).Cozy :=
  cozy_space (belt_ice g f fee_mem hi).cozy

private theorem near_z (hx : x ∈ brink) (hy : y ∈ disc gloss x) :
    High wallFee (z y) := by
  simpa only [sub_add_cancel] using (z_high_sub (High.mono hy fee_le)).add (brink_high hx)

namespace Shift
variable (s : Shift b i j)
include s

theorem from_scene (hx : x ∈ scene b j) : disc gloss x ⊆ b.Ice i :=
  fun _ hy => ice_mono s.good s.lt.le
    ((cozy_ice s.good s.frugal s.hi).sub (scene_ice hx) hy)

theorem one (hx : x ∈ scene b j) (hy : y ∈ disc gloss x) : b.iceTaper i j y = 1 := by
  apply iceTaper_one s.good s.frugal s.hi s.lt s.low
    ((cozy_ice s.good s.frugal s.hi).sub (scene_ice hx) hy)
  rcases hx with h|h
  · exact (abs_le.mp (z_high_sub (High.mono hy fee_le)).abs_lt_mon.le).1.trans
      (sub_le_self _ h.2)
  · exact (abs_le.mp (near_z h hy).abs_lt_mon.le).1

variable {Y : Type} [AddCommGroup Y] [Module K Y] (f : KV 4 → Y)

theorem ice_eq (hx : x ∈ scene b j) (hy : y ∈ disc gloss x) :
    trim (b.iceTaper i j) foldSpace f y = f y :=
  trim_eq (s.one hx hy) (foldSpace_small (abs_ice_coord (s.from_scene hx hy)))

theorem yard_eq (hx : x ∈ brink) (hy : y ∈ disc gloss x) :
    trim (curtain b i j) foldSpace f y = f y := by
  apply trim_eq _ (foldSpace_small (abs_ice_coord (s.from_scene (.inr hx) hy)))
  have h : z y ≤ wallUnit := (le_abs_self _).trans (near_z hx hy).abs_lt_mon.le
  rw [curtain, s.one (.inr hx) hy, one_mul]
  exact yardCurtain_one (mem_foam (h.trans
    (le_mul_of_one_le_left wallUnit_pos.le (by norm_num))))

variable [ArcTheory] [ElemTheory]

theorem cut_ice :
    Cut (b.Ice i) b.trueSpace b.spacePer (b.iceTaper i j) foldSpace where
  still := (sat_ice s.good s.frugal fee_mem s.lo).still.mono (isotropic_space le_rfl)
  hem := (hem_iceTaper s.good s.frugal s.lo s.hi s.lt s.low fee_mem).restrict
    (isotropic_space le_rfl)
  tiles := tiles_taper
  wrap := b.wrap_space

theorem symm {f : KV 4 → Sq 4 K} (h : ∀ x ∈ b.Ice i, (f x).IsSymm) (x) :
    (trim (b.iceTaper i j) foldSpace f x).IsSymm := by
  by_cases hx : foldSpace x ∈ b.Ice i
  · exact (h _ hx).smul _
  · rw [trim, s.cut_ice.hem.vanish (mem_univ _) hx, zero_smul]
    exact Matrix.isSymm_zero

theorem cut_yard :
    Cut Yard b.trueSpace b.spacePer (curtain b i j) foldSpace where
  still := sat_yard.still.mono (isotropic_space le_rfl)
  hem := by
    have k := hem_yardCurtain (b:=b) (e:=i) fee_mem
    have f := s.cut_ice.hem.mul_cut
      (k.toFringe.restrict (isotropic_cut_le.trans (isotropic_space le_rfl))) s.cut_ice.still
    rw [zero_add] at f
    refine ⟨f.toFringe, ?_⟩
    intro x hx hy
    by_cases h : x ∈ b.Ice i
    · rw [curtain, k.vanish h hy, mul_zero]
    · exact f.vanish hx h
  tiles := tiles_curtain
  wrap := b.wrap_space

end Shift

end

omit [Zoom] in
theorem even_fix {α : Type} [Field α] [CharZero α] {a : Sq 4 α}
    (h : a.IsSymm) : evenM a = a := by
  rw [evenM, h.eq, ← two_smul α, inv_smul_smul₀ (by norm_num : (2:α) ≠ 0)]

theorem even_add {a b : Sq 4 K} (h : b.IsSymm) : evenM (a+b) = evenM a + b := by
  rw [evenM, Matrix.transpose_add, add_add_add_comm, smul_add]
  exact congrArg _ (even_fix h)

theorem rehom_add (f g : TS K → K) (x) :
    rehom (fun y => f y + g y) x = rehom f x + rehom g x :=
  mul_add ..

omit [Zoom] in
theorem stage_rate_le : σG/1000 ≤ gloss := by norm_num [gloss]

namespace Shift

variable {b : Booth K} {i j : K}
  (s : Shift b.toTicks i j) (g : b.Plain)
include s

theorem reel_le : b.Reel j ⊆ b.Reel i :=
  Booth.reel_mono s.good s.lt.le

include g

theorem reel_eq {Y : Type} [AddCommGroup Y] [Module K Y] (f : TS K → Y) {x}
    (hx : x ∈ b.Reel j) : trim (b.tape i j) foldOpt f x = f x :=
  trim_eq (g.tape_one (abs_le.mpr s.hi) s.lt s.low hx) (g.reel (abs_le.mpr s.hi) hx).fold

theorem rehom_trim {a : TS K → K} (l : Lofted (b.Reel i) a)
    {x} (hx : x ∈ b.Reel j) :
    rehom (trim (b.tape i j) foldOpt a) x = a x := by
  have k := abs_le.mpr s.hi
  have west := g.west k hx
  have p := neg_pos.mpr (g.reel k hx).well.crown.west
  have h : a x.west = (-x.2.2 0)⁻¹ * a x :=
    l (s.reel_le hx) (inv_pos.mpr p) (s.reel_le west)
  rw [rehom_eq, s.reel_eq g a west, h, mul_inv_cancel_left₀ p.ne']

variable [ArcTheory] [ElemTheory] [IntegrationTheory]

theorem cut_reel :
    Cut (b.Reel i) b.trueOpt b.optPer (b.tape i j) foldOpt where
  still := g.still (abs_le.mpr s.lo) (Tor.Light.id.mono gloss_pos.le)
  hem := g.hem_tape (abs_le.mpr s.lo) s.lt s.low stage_rate_le
  tiles := b.tape_tile i j
  wrap := b.wrap_opt

end Shift

/-! ## On the day of the handoff -/

section
variable (d : Day)

def night := d.e + d.slide

abbrev ice := d.booth.Ice d.ret
abbrev reel := d.booth.Reel d.ret
abbrev front := scene d.booth.toTicks (night d)
abbrev back := d.booth.Reel (night d)

abbrev labels := d.soon.labels d.booth.beats

/-- A price through which the material is still close to the previous seed. -/
def step : ℝ := (70/100) * d.k

/-- The data/material we want to use for our new seed and cache. These are
allowed merely local control and the true periods. The fields `μ`,
`q` are **increments**, `q` available globally. -/
structure Hand extends Cache K KC where
  g : KV 4 → Sq 4 K
  a : TS K → K
  μ : KV 4 → Potential K
  q : TS K → K

namespace Hand
variable (u : Hand)

def gChange (x) := u.g x - d.seed.g x
def aChange (x) := u.a x - d.seed.a x

def material (x) := d.seed.pot x + u.μ x
def design (x) := d.seed.loft x + u.q x

structure Fine : Prop where
  symm : ∀ x ∈ ice d, (u.g x).IsSymm
  lofted : Lofted (reel d) (u.aChange d)
  g : Swatch (ice d) d.booth.trueSpace (step d) (u.gChange d)
  a : Swatch (reel d) d.booth.trueOpt (step d) (u.aChange d)
  μ : Swatch Yard d.booth.trueSpace (step d) u.μ
  q : Stored (step d) gloss d.booth.optPer u.q
  soft : Swatch Yard d.booth.trueSpace (Check.softPrice true HG) u.soft
  phase : Swatches (labels d).set (ice d) d.booth.trueSpace
    (Check.phasePrice true HG) u.phase
  geom : Swatches (labels d).set (ice d) d.booth.trueSpace
    (Check.wavePrice true HG d.height) u.geom
  light : Swatches (labels d).set (reel d) d.booth.trueOpt
    (Check.wavePrice true HG d.height) u.light
  coat : Swatches (labels d).set Yard d.booth.trueSpace
    (Check.wavePrice true HG d.height) u.coat
  cross : Swatches (labels d).set Yard d.booth.trueSpace
    (Check.crossPrice true HG d.height) u.cross

variable {Y : Type} [SMul K Y]

def iceTrim (f : KV 4 → Y) :=
  trim (d.booth.iceTaper d.ret (night d)) foldSpace f

def yardTrim (f : KV 4 → Y) :=
  trim (curtain d.booth.toTicks d.ret (night d)) foldSpace f

def reelTrim (f : TS K → Y) :=
  trim (d.booth.tape d.ret (night d)) foldOpt f

/-- Grow and store the new seed. -/
def sow : Seed K :=
  { d.seed with
    send := d.pencil.send
    recv := d.pencil.recv
    cloth := fun x => d.seed.cloth x + iceTrim d (u.gChange d) x
    pot := fun x => d.seed.pot x + yardTrim d u.μ x
    face := fun x => d.seed.face x + reelTrim d (u.aChange d) x
    loft := u.design d }

/-- The cache that will accompany the seed. -/
def basket : Cache K KC where
  soft := yardTrim d u.soft
  phase l := iceTrim d (u.phase l)
  geom l := iceTrim d (u.geom l)
  light l := reelTrim d (u.light l)
  coat l := yardTrim d (u.coat l)
  cross l := yardTrim d (u.cross l)

theorem pen_eq : (u.sow d).pen = d.pencil :=
  congrArg₂ Pencil.mk (funext fun _ => funext fun _ => add_sub_cancel ..)
    (funext fun _ => funext fun _ => add_sub_cancel ..)

end Hand

theorem step_nonneg : 0 ≤ step d := by unfold step; positivity

theorem step_close : d.k / (5 * HG) ≤ step d := by
  unfold step
  linarith only [show (0:ℝ) ≤ d.k from Nat.cast_nonneg _]

end

variable {d : Day} {u : Hand}

theorem plain (h : d.Sound) : d.booth.Plain :=
  Booth.plain_of_stage h.good h.hues

theorem shift (h : d.Sound) : Shift d.booth.toTicks d.ret (night d) where
  good := h.good.ticks
  frugal := h.good.frugal
  lo := ⟨(by norm_num : (-1:K) ≤ 0).trans h.ground.mem.1, h.ground.mem.2⟩
  hi := ⟨(by norm_num : (-1:K) ≤ 0).trans (add_nonneg h.good.e_mem.1 h.good.slide_pos.le),
    (add_le_add h.good.e_mem.2 h.good.slide_le).trans (by norm_num)⟩
  lt := add_lt_add_right (div_lt_self h.good.slide_pos (by norm_num)) _
  low := by
    have a : Low 0 d.slide := by
      simpa only [neg_zero, inv_inv] using
        h.good.slide_price.inv (inv_ne_zero h.good.slide_pos.ne')
    have b : Low 0 (d.slide / 4) := by simpa only [sub_zero] using a.div (.ofNat 4) (by norm_num)
    apply b.of_abs_le
    rw [abs_of_pos (div_pos h.good.slide_pos (by norm_num)),
      night, Stage.ret, add_sub_add_left_eq_sub]
    exact le_trans (by linarith only [h.good.slide_pos]) (le_abs_self _)

theorem back_front (h : d.Sound) {x} (hx : x ∈ back d) : d.booth.seat x ∈ front d :=
  rink_scene (plain h) (abs_le.mpr (shift h).hi) hx

theorem back_reel (h : d.Sound) : back d ⊆ reel d :=
  (shift h).reel_le

theorem front_ice (h : d.Sound) : front d ⊆ ice d :=
  fun _ hx => ice_mono (shift h).good (shift h).lt.le (scene_ice hx)

section
variable [ArcTheory] [ElemTheory]

theorem cozy_reel [IntegrationTheory] (h : d.Sound) : (Mesh.disc gloss (reel d)).Cozy :=
  (plain h).cozy (abs_le.mpr (shift h).lo) gloss_pos.le

theorem cozy_back [IntegrationTheory] (h : d.Sound) : (Mesh.disc gloss (back d)).Cozy :=
  (plain h).cozy (abs_le.mpr (shift h).hi) gloss_pos.le

namespace Hand.Fine

section Space
variable [SpoolTheory] (v : u.Fine d) (h : d.Sound)
include v h

theorem cloth_patch : Stored (step d) gloss d.booth.spacePer (iceTrim d (u.gChange d)) :=
  v.g.store (shift h).cut_ice

theorem pot_patch : Stored (step d) gloss d.booth.spacePer (yardTrim d u.μ) :=
  v.μ.store (shift h).cut_yard

end Space

variable [IntegrationTheory] (v : u.Fine d) (h : d.Sound)
include v h

theorem face_patch : Stored (step d) gloss d.booth.optPer (reelTrim d (u.aChange d)) :=
  v.a.store ((shift h).cut_reel (plain h))

variable [SpoolTheory]

theorem bounds : Check.Bounds true (u.sow d) (u.basket d) d.soon HG d.height where
  soft := store_mono (v.soft.store (shift h).cut_yard) le_rfl gloss_le
  phase := storedOn_mono (v.phase.store (shift h).cut_ice) le_rfl gloss_le
  geom := storedOn_mono (v.geom.store (shift h).cut_ice) le_rfl gloss_le
  light := storedOn_mono (v.light.store ((shift h).cut_reel (plain h))) le_rfl gloss_le
  coat := storedOn_mono (v.coat.store (shift h).cut_yard) le_rfl gloss_le
  cross := storedOn_mono (v.cross.store (shift h).cut_yard) le_rfl gloss_le

theorem ready : (u.sow d).Ready (Check.softPrice true HG) (Check.rate true HG) := by
  have p : Check.softPrice true HG ≤ 0 := by norm_num [Check.softPrice]
  have p' := p.trans (step_nonneg d)
  have c := stage_rate_le.trans gloss_le
  have c' : σG/2 ≤ Check.rate true HG := by norm_num [Check.rate]
  have k := h.good.ready
  exact {
    charge := k.charge.mono p
    wall := store_mono k.wall p c
    T := store_mono k.T p c
    boost := store_mono k.boost p c
    freq := store_mono k.freq p c
    ink := store_mono k.ink p c
    cloth := store_add (store_mono k.cloth p c) (store_mono (v.cloth_patch h) p' gloss_le)
    pot := store_add (store_mono k.pot p c) (store_mono (v.pot_patch h) p' gloss_le)
    face := store_add (store_mono k.face p c) (store_mono (v.face_patch h) p' gloss_le)
    loft := store_add (store_mono k.loft p c) (store_mono v.q p' gloss_le)
    send := store_mono (h.fleet.send .flat) p c'
    recv := store_mono (h.fleet.recv .flat) p c'
  }

omit v h [Zoom] [SpoolTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] in
private theorem price_refl {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X]
    {a : X} {p : ℝ} : Price p (a-a) := by
  rw [sub_self]; exact .zero

omit v h [SpoolTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] in
private theorem price_patch {X : Type} [AddCommGroup X] [Prices X]
    (a : X) {b : X} (p : Price (step d) b) : Price (d.k / (5 * HG)) (a+b-a) := by
  rw [add_sub_cancel_left]
  exact p.mono (step_close d)

theorem close (k : d.pencil.Near d.seed.pen (0.27 * d.k / HG)) :
    (u.sow d).CloseTo d.seed (d.k / (5 * HG)) := by
  have p : d.k / (5 * HG) ≤ 0.27 * d.k / HG := by
    linarith only [show (0:ℝ) ≤ d.k from Nat.cast_nonneg _]
  refine {
    ticks := rfl
    charge := price_refl
    wall := fun _ => price_refl
    T := fun _ => price_refl
    boost := fun _ => price_refl
    freq := fun _ => price_refl
    ink := fun _ => price_refl
    cloth := fun x => price_patch (d.seed.cloth x) ((v.cloth_patch h).price x)
    pot := fun x => price_patch (d.seed.pot x) ((v.pot_patch h).price x)
    face := fun x => price_patch (d.seed.face x) ((v.face_patch h).price x)
    loft := fun x => price_patch (d.seed.loft x) (v.q.price x)
    send := fun _ => price_pi_iff.mpr fun _ => ?_
    recv := fun _ => price_pi_iff.mpr fun _ => ?_
  }
  · rename_i x i
    change Price _ (d.pencil.P i x - x - d.seed.send x i)
    rw [sub_sub]; exact (k.P i x).mono p
  · rename_i x i
    change Price _ (d.pencil.Q i x - x - d.seed.recv x i)
    rw [sub_sub]; exact (k.Q i x).mono p

end Hand.Fine

/-! ## The checks will see precisely these germs -/

namespace Hand

variable (h : d.Sound)

omit [ArcTheory] [ElemTheory] in
theorem even_symm (a : Sq 4 K) : (evenM a).IsSymm := by
  apply Matrix.IsSymm.smul
  show (_ + _)ᵀ = _
  rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

section space
variable [SpoolTheory] {x : KV 4}
include h

theorem Fine.sown (v : u.Fine d) (y) :
    (u.sow d).g y = d.seed.g y + iceTrim d (u.gChange d) y :=
  even_add ((shift h).symm (fun _ hy => (v.symm _ hy).sub (even_symm _)) y)

theorem Fine.g_price (v : u.Fine d) (x) : Price (step d) ((u.sow d).g x - d.g x) := by
  rw [v.sown h, add_sub_right_comm]
  apply Price.add _ ((v.cloth_patch h).price x)
  rw [← neg_sub]
  exact (h.g_near x).neg.mono (by unfold step; gcongr; norm_num)

theorem Fine.g_eq (v : u.Fine d) (hx : x ∈ front d) :
    EqOn (u.sow d).g u.g (disc gloss x) := by
  intro y hy
  rw [v.sown h, iceTrim, (shift h).ice_eq _ hx hy, gChange, add_sub_cancel]

omit [ArcTheory] [ElemTheory]

variable (u)

theorem pot_eq (hx : x ∈ brink) : EqOn (u.sow d).pot (u.material d) (disc gloss x) :=
  fun y hy => congrArg (d.seed.pot y + ·) ((shift h).yard_eq u.μ hx hy)

theorem base_eq (hx : x ∈ brink) : EqOn (u.basket d).base u.base (disc gloss x) :=
  fun _ hy => congrArg Drum.skew ((shift h).yard_eq u.soft hx hy)

theorem phase_eq (hx : x ∈ front d) (l) :
    EqOn ((u.basket d).phase l) (u.phase l) (disc gloss x) :=
  fun _ hy => (shift h).ice_eq (u.phase l) hx hy

theorem dg_eq (hx : x ∈ front d) (l) (i) :
    EqOn ((u.basket d).dg l i) (u.dg l i) (disc gloss x) := by
  intro y hy
  have e : (u.basket d).geom l y = u.geom l y := (shift h).ice_eq (u.geom l) hx hy
  rw [Cache.dg, Cache.dg, u.phase_eq h hx l hy, e]

theorem leg_eq (hx : x ∈ brink) (l) (i) :
    EqOn ((u.basket d).leg l i) (u.leg l i) (disc gloss x) := by
  intro y hy
  have e : (u.basket d).coat l y = u.coat l y := (shift h).yard_eq (u.coat l) hx hy
  rw [Cache.leg, Cache.leg, u.phase_eq h (.inr hx) l hy, e]

theorem mixed_eq (hx : x ∈ brink) (l) :
    EqOn ((u.basket d).mixed l) (u.mixed l) (disc gloss x) := by
  intro y hy
  have e : (u.basket d).cross l y = u.cross l y := (shift h).yard_eq (u.cross l) hx hy
  rw [Cache.mixed, Cache.mixed, u.phase_eq h (.inr hx) l hy, e]

end space

variable [IntegrationTheory] {x : TS K}
include h

theorem Fine.a_eq (v : u.Fine d) (hx : x ∈ back d) :
    EqOn (u.sow d).a u.a (disc gloss x) := by
  intro y hy
  have k := (cozy_back h).sub hx hy
  calc
    _ = d.seed.a y + rehom (reelTrim d (u.aChange d)) y :=
      rehom_add d.seed.face (reelTrim d (u.aChange d)) y
    _ = _ := by
      rw [reelTrim, (shift h).rehom_trim (plain h) v.lofted k, aChange, add_sub_cancel]

theorem da_eq [SpoolTheory] (u : Hand) (hx : x ∈ back d) (l) (i) :
    EqOn ((u.basket d).da d.booth.toTicks l i) (u.da d.booth.toTicks l i)
      (disc gloss x) := by
  intro y hy
  have k := (cozy_back h).sub hx hy
  have e : (u.basket d).light l y = u.light l y :=
    (shift h).reel_eq (plain h) (u.light l) k
  rw [Cache.da, Cache.da, u.phase_eq h (back_front h k) l mem_disc_self, e]

end Hand

end

/-! ## Paying for changes of metric -/

structure Stable (x : Sq 4 K) : Prop where
  price : Price 0 x
  det : Low 0 x.det

namespace Stable
variable {x y : Sq 4 K}

theorem fringe (h : Stable x) : Fringe (Pad.whole (disc 0 x)) 0 (fun y => y) := by
  refine .whole .id (fun y hy => ?_) .id
  simpa only [sub_add_cancel] using (High.price hy).add h.price

variable [ArcTheory]

theorem move (h : Stable x) (a : High 0 (y-x)) : Stable y := by
  have k : Fringe (Pad.whole (disc 0 x)) 0 Matrix.det := by
    simpa only [mul_zero] using h.fringe.det
  have l : Hol Matrix.det (disc 0 x) :=
    fun _ hg m => k.arc ⟨hg,m⟩
  have b : High 0 (y.det - x.det) := by
    simpa only [zero_add, sub_zero] using
      l.high_sub_disc (fun _ hy => k.price hy) a mem_disc_self a
  exact ⟨h.fringe.price a, by simpa only [add_sub_cancel] using h.det.add b⟩

theorem inv_price (h : Stable x) {p : ℝ} (s : 0 < p) (a : Price p (y-x)) :
    Price p (y⁻¹ - x⁻¹) := by
  have k := h.fringe.invMatrix fun _ b => (h.move b).det
  have l : Hol (·⁻¹) (disc 0 x) :=
    fun _ hg m => k.arc ⟨hg,m⟩
  simpa only [zero_add, sub_zero] using
    l.price_sub_disc (fun _ b => k.price b) (a.high s) mem_disc_self a

end Stable

theorem dot_price {p q : ℝ} {x y : KV 4} (a : Price p x) (b : Price q y) :
    Price (p+q) (x ⬝ᵥ y) :=
  Price.sum fun i _ => (a.apply i).mul (b.apply i)

theorem eye_price (i : Fin 4) : Price 0 (Pi.single i 1 : KV 4) := by
  refine price_pi_iff.mpr fun j => ?_
  classical
  by_cases h : j = i
  · rw [h, Pi.single_eq_same]
    exact .one
  · rw [Pi.single_eq_of_ne h]
    exact .zero

/-- Pen price relation needs a little headroom between stage height
and the next height. Take d.k sufficiently large throughout. -/
structure Large (d : Day) : Prop where
  sound : d.Sound
  tall : (10 : ℝ)^200 ≤ d.k

namespace Large
variable (h : Large d)
include h

theorem h₁ : (d.k:ℝ) ≤ d.height :=
  Nat.cast_le.mpr h.sound.le_height

theorem h₂ : (d.height:ℝ) ≤ d.k + 1 := by
  exact_mod_cast h.sound.height_le

theorem high : 100000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤
    (d.k:ℝ) :=
  le_trans (by norm_num) h.tall

theorem step_pos : 0 < step d := by
  unfold step; rarith [h.high]

theorem pen_room : Check.penPrice true HG d.height ≤ step d - 2 := by
  simp only [Check.penPrice, step, Bool.cond_true]
  rarith [h.high, h.h₂]

end Large

section phases

abbrev gain := Check.phaseGain true HG - HG

variable {x : KV 4} {l : Label K} {i : Bool}

def error (d : Day) (u : Hand) (l : Label K) (i : Bool) (x : KV 4) : KV 4 × K :=
  let k := u.dphase l i x
  (k - d.soon.labelHz HG l • d.pencil.dq i x, k ⬝ᵥ ((d.g x)⁻¹ *ᵥ k))

namespace Hand

theorem here (c : K) :
    (u.sow d).Here l i c x ↔ InWindow d.booth.toTicks d.pencil l.slot.chord i c x := by
  rw [Seed.Here, pen_eq]; rfl

variable [SpoolTheory]

theorem dphase_eq (h : d.Sound) (hx : x ∈ front d) :
    (u.basket d).dphase l i x = u.dphase l i x :=
  funext fun _ => difZ_congr
    ((disc_mem_nhdsZ gloss).mono fun _ hy => congrFun (u.phase_eq h hx l hy) i) _

variable [ArcTheory]

theorem Fine.price_dphase (v : u.Fine d) (h : d.Sound)
    (hl : l ∈ (labels d).set) (hx : x ∈ ice d) :
    Price (-(2 * HG)) (u.dphase l i x) := by
  have a := (v.phase.fix hl).fringe.apply i
  have c := cozy_ice h.good.ticks h.good.frugal (shift h).lo
  refine price_pi_iff.mpr fun j => ?_
  apply ((a.hol c hx).price_difZ_disc (fun _ hy => a.price (c.sub hx hy))
    mem_disc_self (eye_price j)).mono
  norm_num [Check.phasePrice, gloss]

/-- If the phase checks hold against the day's metric, they also hold
at handoff. This avoids a last-minute change of all the phases. -/
theorem Fine.phasePrice [ElemTheory] (v : u.Fine d) (h : Large d)
    (hl : l ∈ (labels d).set) (hx : x ∈ front d)
    (s : Stable (d.g x)) (a : Price gain (error d u l i x)) :
    Price gain ((u.basket d).phaseError (u.sow d) d.soon HG l i x) := by
  unfold Cache.phaseError
  rw [dphase_eq h.sound hx, pen_eq]
  apply a.fst.pair
  have b := s.inv_price h.step_pos (v.g_price h.sound x)
  have p := v.price_dphase (i:=i) h.sound hl (front_ice h.sound hx)
  have t := dot_price p (b.mulVec p)
  rw [Matrix.sub_mulVec, dotProduct_sub] at t
  have r : gain ≤ -(2 * HG) + (step d + -(2 * HG)) := by
    simp only [gain, Check.phaseGain, step, Bool.cond_true]
    rarith [h.high]
  simpa only [error, sub_add_cancel] using (t.mono r).add a.snd

end Hand

end phases

section pencil

structure QBoard (p : Pencil K) (i : Bool) (x : KV 4) : Prop where
  hol : HolAt (p.Q i) x
  price {v r} : Price r v → Price (r-1) (difZ (p.Q i) x v)

namespace QBoard
variable [ArcTheory] {p : Pencil K} {i : Bool} {x : KV 4}
  {g G : KV 4 → Sq 4 K}

theorem dq (h : QBoard p i x) : Price (-1) (p.dq i x) := by
  refine price_pi_iff.mpr fun j => ?_
  show Price _ (difZ (fun x => p.Q i x 0) _ _)
  rw [h.hol.difZ_apply, ← zero_sub]
  exact (h.price (eye_price j)).apply 0

theorem defect [AxK.Theory] {r} (h : QBoard p i x) (a : Price r ((G x)⁻¹ - (g x)⁻¹)) :
    Price (r-2) (p.defect G i x - p.defect g i x) := by
  have k : Price (r + -1) (p.ray G i x - p.ray g i x) := by
    rw [Pencil.ray, Pencil.ray, ← Matrix.sub_mulVec]
    exact a.mulVec h.dq
  rw [Pencil.defect, Pencil.defect, sub_sub_sub_comm, ← h.hol.difZ_dir_sub,
    ← sub_smul, Pencil.speed, Pencil.speed, ← dotProduct_sub]
  exact ((h.price k).mono (by rarith)).sub
    (((dot_price (price_dr _) k).smul (price_dr _)).mono (by rarith))

end QBoard

theorem qBoard [ArcTheory] (h : d.Sound) (i) (x) : QBoard d.pencil i x := by
  let f y := d.pencil.recv y i
  have e : d.pencil.Q i = fun y => y + f y := funext fun y => (add_sub_cancel ..).symm
  have st := h.fleet.recv .flat
  have m : Hol f (disc (σG/2) x) := (st.hol x).apply i
  have g : HolAt f x := ⟨_,m⟩
  refine ⟨by rw [e]; exact HolAt.id.add g, ?_⟩
  intro v r hv
  have a := m.price_difZ_disc (fun y _ => (st.price y).apply i) mem_disc_self hv
  rw [e, HolAt.id.difZ_add g, difZ_id]
  exact (hv.mono (by rarith)).add (a.mono (by rarith))

theorem dom (h : d.Sound) : d.booth.Dom (night d) ⊆ d.booth.Dom d.ret := by
  have g := h.good.ticks
  have s := (shift h).lt.le
  intro x hx
  constructor
  · refine le_trans ?_ hx.1
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (div_le_div_of_nonneg_right s (by norm_num))) g.gap_pos.le)) g.m_pos.le
  · exact hx.2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (sub_le_sub_left s _) g.halo_pos.le))

theorem close (h : d.Sound) {x} : d.booth.Close (night d) x → d.booth.Close d.ret x := by
  rintro ⟨_,a,m⟩
  exact ⟨_,a,m.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left
    (div_le_div_of_nonneg_right (shift h).lt.le (by norm_num)) _) h.good.ticks.pitch_pos.le)⟩

theorem flat (b : Booth K) : b.leaning .flat = b := by
  have e : (fun x => b.wall x + Tilt.flat.amount (b.yWall x)) = b.wall := by
    funext x
    rw [Tilt.amount, show Tilt.flat.ell = (0 : KV 3) by rfl,
      zero_dotProduct, mul_zero, add_zero]
  rw [Booth.leaning, e]

theorem old_pen (h : d.Sound) :
    ScoreP d.booth d.g d.pencil d.ret (· = 0) (· = 0) :=
  flat d.booth ▸ h.fleet.score .flat

theorem stable [PorchTheory] (h : d.Sound) {x} (hx : x ∈ d.booth.Dom d.ret) :
    Stable (d.g x) := by
  have m := h.ground.report.metric hx
  exact ⟨m.price,m.det.low⟩

variable [ArcTheory] [ElemTheory] [SpoolTheory] [PorchTheory]

theorem Hand.Fine.pen [AxK.Theory] (v : u.Fine d) (h : Large d) :
    ScoreP d.booth (u.sow d).g (u.sow d).pen (night d)
      (Price (Check.penPrice true HG d.height)) (Price (Check.penPrice true HG d.height)) := by
  rw [pen_eq]
  have g := old_pen h.sound
  have i := dom h.sound
  refine {
    p_rad := fun _ _ hx => by rw [g.p_rad _ _ (i hx)]; exact .zero
    q_rad := fun _ _ hx => by rw [g.q_rad _ _ (i hx)]; exact .zero
    pq := fun _ _ hx => by rw [g.pq _ _ (i hx)]; exact .zero
    qp := fun _ _ hx => by rw [g.qp _ _ (i hx)]; exact .zero
    wall := fun _ _ hx => by rw [g.wall _ _ hx]; exact .zero
    null := ?_ }
  intro j x hx a
  have k := (qBoard h.sound j x).defect
    ((stable h.sound (i hx)).inv_price h.step_pos (v.g_price h.sound x))
  rw [g.null _ _ (i hx) (Peel.close h.sound a), sub_zero] at k
  exact k.mono h.pen_room

theorem Hand.Fine.det (v : u.Fine d) (h : Large d)
    (x) (hx : x ∈ d.booth.Dom (night d)) : mon HG ≤ |((u.sow d).g x).det| :=
  (((stable h.sound (dom h.sound hx)).move ((v.g_price h.sound x).high h.step_pos)).det.mon_lt_abs
    (by norm_num)).le

end pencil

theorem Hand.radius (h : d.Sound) (u : Hand) (x) (hx : x ∈ d.booth.Dom (night d)) (i) :
    mon HG ≤ srad ((u.sow d).pen.Q i x) := by
  have a := dom h hx
  rw [pen_eq, sub_eq_zero.mp ((old_pen h).q_rad i _ a)]
  have t := h.good.ticks
  have m : mon HG ≤ d.seed.m := by
    rw [← abs_of_pos t.m_pos]
    exact ((exact_lane_m t h.good.frugal).low.mon_lt_abs (by norm_num)).le
  refine m.trans ((le_mul_of_one_le_right t.m_pos.le ?_).trans a.1)
  exact (by norm_num : (1:K) ≤ 3).trans (le_add_of_nonneg_right (mul_nonneg
    (add_nonneg (by norm_num) (div_nonneg h.ground.mem.1 (by norm_num))) t.gap_pos.le))

theorem ice_dom [SpoolTheory] (h : d.Sound) : ice d ⊆ d.booth.Dom d.ret :=
  fun _ a => SpoolTheory.ice_disc_dom h.good.ticks h.good.frugal (shift h).lo a
    h.ground.mem.2 mem_disc_self

/-! ## Cost accounting for the material -/

theorem seed_iso (h : d.Sound) : Fringe (isotropic (ice d)) 0 d.seed.g := by
  have p : Price 0 (2⁻¹:K) := (Price.one (A:=K)).of_abs_le (by norm_num)
  have a := h.good.ready.cloth.fringe_disc.restrict (Mesh.pad_mono
    (Mesh.disc_mono stage_rate_le (subset_univ (ice d))))
  exact ((Fringe.const p).smul (a.add a.transpose)).mono (zero_add _).ge

theorem day_iso (h : d.Sound) : Fringe (isotropic (ice d)) 0 d.g :=
  h.ground.stored.fringe_disc.restrict (Mesh.pad_mono
    (Mesh.disc_mono (by unfold gloss; rarith) (subset_univ _)))

namespace Hand

theorem g_swatch (h : d.Sound)
    (a : Fringe (isotropic (ice d)) (step d) (fun x => u.g x - d.g x))
    (t : TilesOn d.booth.trueSpace (ice d) u.g) :
    Swatch (ice d) d.booth.trueSpace (step d) (u.gChange d) where
  fringe := by
    have p : step d ≤ 1.8 * d.k := by
      unfold step; gcongr; norm_num
    exact (a.add (((day_iso h).sub (seed_iso h)).reprice (fun _ _ => (h.g_near _).mono p))).congr
      fun _ _ => sub_add_sub_cancel ..
  tiles := by
    intro _ b x hx
    rw [gChange, gChange, t b hx, Seed.g, Seed.g,
      h.good.ready.cloth.tile (d.booth.space_true.trans b)]

theorem a_swatch (h : d.Sound)
    (a : Fringe (isotropic (reel d)) (step d) (fun x => u.a x - d.seed.a x))
    (t : TilesOn d.booth.trueOpt (reel d) u.a) :
    Swatch (reel d) d.booth.trueOpt (step d) (u.aChange d) where
  fringe := a
  tiles := fun _ b _ hx => congrArg₂ (· - ·) (t b hx)
    ((h.good.ready.face.tile.weaken d.booth.opt_true).rehom b _)

theorem a_lofted (a : Lofted (reel d) u.a) : Lofted (reel d) (u.aChange d) := by
  intro x hx c hc hy
  rw [aChange, aChange, smul_sub, a hx hc hy, Seed.a, rehom_rise _ _ hc.ne']
  rfl

end Hand

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Edge.Peel
