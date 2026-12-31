module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Album
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.StubsReturn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac

/-!
# Sector chart estimates for the transition palettes

Cf. ADS `dann`. Specialize the geometry certificates for use in
the pitch estimates. In particular:

* deck and duplicate period proofs for the illuminated formulas;
* frame law relating the pocket meridian frame to each color of palette;
* screen, ruling-integral, chart and width estimates.

Along a sector the unperturbed launch pitch is used as the angle;
changes to the frame rule along the sector are absorbed at a
fractional pitch width using short chord estimates.

Then analyze the launch phases in a chart at one sector, in particular
the momentum for each vertex, for both hard tone representatives.
We calibrate it in the finest dilation, with the extra accuracy
for secular and exceptional labels.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow
open Classical

open Ultra ZoomCalc DSL D.Geo DSL.Geo T.Glide Stave
open scoped Matrix BandPrice

variable [Zoom]

/-! ## Ruling charts -/

def jacChart (c : Chart K) (a : Coord K) : Geo.Mat K :=
  Matrix.of fun i j => difZ c.pos a (Wing.unit j) i

/-- Single budget version. -/
structure Port (w : ℝ) (c : Chart K) : Prop extends c.Rich w w where
  fee : 0 < w

theorem price_unit (i) : Price 0 (Wing.unit i) := by
  rw [Wing.unit]
  constructor
  · intro j; dsimp only; split <;> first | exact .one | exact .zero
  · dsimp only; split <;> first | exact .one | exact .zero

theorem price_single {ι : Type} [DecidableEq ι] (i : ι) : Price 0 (Pi.single i 1 : ι → K) := by
  intro j; rw [Pi.single_apply]; split <;> first | exact .one | exact .zero

namespace Port
variable {c : Chart K} {w : ℝ} {a a' : Coord K} {x y : K4} {j : Branch}

theorem ofRich {η} (h : c.Rich w η) (e : η ≤ w) (p : 0 < w) : Port w c :=
  ⟨{ h with
      dif_pos := fun ha _ t => (h.dif_pos ha t).mono (neg_le_neg e)
      dif_back := fun hx hs _ t => (h.dif_back hx hs t).mono (neg_le_neg e) }, p⟩

private theorem bounded {x : K} (h : x ∈ Set.Icc 0 1) : Price 0 x :=
  Price.one.of_abs_le (by rw [abs_of_nonneg h.1, abs_one]; exact h.2)

variable (h : Port w c)
include h

theorem at_pos (p : Bright (c.light a)) : Bright (c.pad (c.pos a)) := by
  rwa [h.pad_at p.pos]

theorem at_back (p : Bright (c.pad x)) (q : Bright (c.share j x)) :
    Bright (c.light (c.back j x)) := by
  rwa [h.light_back p.pos q.pos]

/-- Use a macroscopic branch. Cf. Lyre Scroll. -/
theorem some (p : Bright (c.pad x)) : ∃ j, Bright (c.share j x) := by
  by_contra! g
  have b := Finset.sum_le_sum (s := Finset.univ) (g := fun _ => 1 / 1000)
    (fun j _ => le_of_not_ge fun t => g j (Bright.milli t))
  rw [h.sum_share p.pos] at b
  norm_num [Branch] at b

theorem locate (p : Bright (c.pad x)) : ∃ a, Bright (c.light a) ∧ c.pos a = x :=
  let ⟨_, q⟩ := h.some p
  ⟨_, h.at_back p q, h.pos_back p.pos q.pos⟩

theorem price_inverse (p : Bright (c.pad x)) {v : K4} (k : Price 0 v) :
    Price (-w) (c.inverse x v) := by
  apply Price.sum
  intro j _
  rcases (h.share j x).1.eq_or_lt with z|z
  · rw [← z, zero_smul]; exact .zero
  · simpa using (bounded (h.share j x)).smul (h.dif_back p.pos z k)

variable [ArcTheory]

theorem wide (p : Bright (c.light a)) (t : a' ∈ disc w a) : Bright (c.light a') :=
  p.congr (((h.light_reg.hol _).high_sub_disc
    (fun _ _ => bounded (h.light _)) t mem_disc_self (mem_disc.mp t)).mono (by simp))

theorem step (p : Bright (c.pad x)) (t : y ∈ disc w x) : Bright (c.pad y) :=
  p.congr (((h.pad_reg.hol _).high_sub_disc
    (fun _ _ => bounded (h.pad _)) t mem_disc_self (mem_disc.mp t)).mono (by simp))

theorem share_step (p : Bright (c.share j x)) (t : y ∈ disc w x) :
    Bright (c.share j y) :=
  p.congr ((((h.share_reg _).hol _).high_sub_disc
    (fun _ _ => bounded (h.share _ _)) t mem_disc_self (mem_disc.mp t)).mono (by simp))

theorem maps_back (p : Bright (c.pad x)) (q : Bright (c.share j x)) :
    Set.MapsTo (c.back j) (disc (w+w) x) (disc w (c.back j x)) := by
  intro y t
  have e := disc_anti (le_add_of_nonneg_right h.fee.le) t
  exact (((h.back _).hol _).high_sub_of_difZ
    (fun _ hu _ => h.dif_back (h.step p hu).pos (h.share_step q hu).pos)
    e mem_disc_self (mem_disc.mp t)).mono (by simp)

omit [ArcTheory] h in
private theorem collapse (v : Coord K) :
    ∑ i, Geo.Chord.vec v i • Wing.unit i = v := by
  ext i
  · fin_cases i <;> simp [Fin.sum_univ_succ, Wing.unit, Chord.vec]
  · simp [Fin.sum_univ_succ, Wing.unit, Chord.vec]

theorem mulVec (a v) :
    jacChart c a *ᵥ Chord.vec v = difZ c.pos a v := by
  let l := HolAt.difZLinear (f := c.pos) (x := a) ⟨_, h.pos.hol a⟩
  change _ = l v
  nth_rw 2 [← collapse v]
  simp only [map_sum, map_smul]
  ext i
  rw [Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm (jacChart c a i j) (Chord.vec v j)

theorem inverse (p : Bright (c.light a)) :
    (jacChart c a)⁻¹ * jacChart c a = 1 ∧ Price (-w) (jacChart c a)⁻¹ := by
  let g (j : Fin 4) := c.inverse (c.pos a) (Pi.single j 1)
  let B : Geo.Mat K := Matrix.of fun i j => Chord.vec (g j) i
  have e : jacChart c a * B = 1 := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.one_mulVec]
    exact (h.mulVec a (g j)).trans (h.pos_inv p.pos _)
  rw [Matrix.inv_eq_right_inv e]
  refine ⟨mul_eq_one_comm.mp e, ?_⟩
  intro i j
  have a : Price (-w) (g j) := h.price_inverse (h.at_pos p) (price_single _)
  fin_cases i
  · exact a.1 0
  · exact a.1 1
  · exact a.1 2
  · exact a.2

end Port

/-! ## The meridian reading

Check invariance under a deck change in the pocket chart.
-/

section
variable {w : ℝ}

private theorem band_nhds {b : Spine K} {v : K4} (h : v ∈ b.band) :
    b.band ∈ nhdsZ v := by
  have g : 0 < b.wide - |v 2 - b.p₀| := sub_pos.mpr h
  obtain ⟨p, hp⟩ := exists_low g.ne'
  apply Filter.mem_of_superset (disc_mem_nhdsZ p)
  intro u hu
  have e : High p (u 2 - v 2) := (mem_disc.mp hu).apply 2
  have a := e.abs_lt hp
  rw [abs_of_pos g] at a
  exact (abs_sub_le _ _ _).trans_lt (lt_sub_iff_add_lt.mp a)

private theorem band_jac [ArcTheory] {b : Spine K} (r : b.Charted w) {u v}
    (hu : u ∈ b.band) (hv : v ∈ b.band) (e : b.chart u = b.chart v) :
    T.Glide.jac b.chart u = T.Glide.jac b.chart v := by
  have g := (r.chart_eq hv hu).mp e.symm
  apply jac_eq_of_hasDifZ
  intro h
  have k : HasDifZ (fun z => z + (v-u)) u h h := by
    simpa only [add_zero] using HasDifZ.id (x := u) (v := h) |>.add (HasDifZ.const (v-u))
  have a : HolAt b.chart v := ⟨_, r.chart_reg.hol v hv⟩
  rw [jac_mulVec a]
  nth_rw 1 [show v = u + (v-u) from by abel]
  refine (k.comp (by simpa using a)).congr ?_
  filter_upwards [band_nhds hu] with z hz
  have x : z + (v-u) ∈ b.band := by
    change b.Wide (z 2 + (v-u) 2)
    rwa [g.2.2.1, add_zero]
  apply (r.chart_eq x hz).mpr
  simpa

theorem pocket_jac [ArcTheory] [PocketTheory] {b : Ann K} (r : b.Regular w) {u v}
    (hu : u ∈ b.pocketBand) (hv : v ∈ b.pocketBand) (e : b.pocketChart u = b.pocketChart v) :
    T.Glide.jac b.pocketChart u = T.Glide.jac b.pocketChart v := by
  rw [r.jac_pocketChart hu, r.jac_pocketChart hv]
  exact congrArg (· * _) (band_jac r.toCharted hu hv e)

end

/-! ## One sector -/

abbrev span (ℓ : ℝ) : ℝ := 2.01 * ℓ

/-- A sector containing our chart point. -/
structure Slot (c : Coil) (y : K) (a : Coord K) : Prop where
  tuned : c.Tuned
  rev : c.rev = false
  scale : c.scale = 1
  center : c.Center y
  wavy : c.wavy y a

namespace Slot

variable {c : Coil} {y : K} {a b : Coord K} (p : Slot c y a)
include p

theorem valid : c.toPattern.Valid := p.tuned.pattern

theorem safe : (c.chord y).Safe c.toPattern y c.k := p.tuned.safe p.center

theorem window : a ∈ c.window y := p.valid.window p.wavy

theorem short : c.short y ((c.chord y).pos a) := p.safe.short p.wavy

theorem band : (c.chord y).pos a ∈ c.b.pocketBand :=
  p.valid.band_region (p.valid.region p.short)

theorem place : c.Placement y a := p.tuned.place p.center p.wavy

theorem pos : c.wing.chart.pos a = c.b.pocketChart ((c.chord y).pos a) := by
  rw [p.place.pos, Coil.cart, Coil.pocket, Coil.place, p.rev, p.place.play]; rfl

theorem mark : c.spindle.center a.1 = y := (p.tuned.labels p.center p.wavy.1).center

theorem w : c.wing.w 0 a = (c.chord y).w a := by
  rw [p.place.w, p.scale, one_pow, inv_one, one_smul]

theorem pol : c.wing.pol 0 a = (c.chord y).pol a := by
  rw [p.place.pol, p.scale, inv_one, one_smul]

theorem bz : ExactPrice 0 (c.chord y).bz := by
  kgrow [p.safe.bz.1, p.safe.bz.2]

theorem q : Price 0 (c.chord y).q := by
  have m : Price 0 (c.centerMetric y 1 1) :=
    Spring.price_metric p.valid.regular (Cove.band p.valid.regular High.zero) 1 1
  have k := p.tuned.thread.k
  rw [p.safe.q]
  kgrow [m, k.1, k.2, p.valid.pi, p.valid.pitch_pos]

theorem pivot : c.Labels y (Geo.pivot y) :=
  p.tuned.labels p.center (by change Price _ (y-y); rw [sub_self]; exact .zero)

theorem broad : c.broad ≤ span c.fee := by
  unfold span; linarith only [p.valid.fee_pos, p.valid.broad_lt_fee]

theorem near (h : b ∈ disc (span c.fee) a) : Slot c y b := by
  have e : Price (2*c.fee) (b-a) :=
    (mem_disc.mp h).price.mono (by unfold span; linarith only [p.valid.fee_pos])
  refine { p with wavy := ⟨?_, ?_⟩ }
  · rw [Pattern.pure, ← sub_add_sub_cancel _ (a.1 2)]
    exact (e.1 2).add p.wavy.1
  · rw [← sub_add_cancel b.2 a.2]
    exact ((e.mono (by linarith only [p.valid.fee_pos] : c.fee ≤ _)).2).add p.wavy.2

theorem price_w : Price 0 (c.wing.w 0 a) := p.w.symm ▸ p.safe.w p.window

theorem hol_w : Hol (c.wing.w 0) (disc (span c.fee) a) :=
  ((p.safe.w_rate.hol a p.window).mono (disc_anti p.broad)).congr fun _ h => (p.near h).w.symm

theorem ruling :
    difZ (c.wing.w 0) a (Wing.unit 3) =
      (1/2 : K) • (c.wing.pol 0 a * (c.wing.pol 0 a)ᵀ) := by
  have e : Wing.unit 3 = (0, 1) := by ext i; fin_cases i <;> rfl; rfl
  have o := p.safe.ortho p.window
  rw [mul_assoc, mul_eq_one_comm, mul_assoc] at o
  rw [e, p.pol, difZ_congr (Filter.eventually_of_mem (disc_mem_nhdsZ _) fun _ h =>
    (p.near h).w), p.safe.dif_w p.window, Matrix.inv_eq_right_inv o]

variable [ArcTheory]

theorem jacChart_eq :
    jacChart c.wing.chart a =
      T.Glide.jac c.b.pocketChart ((c.chord y).pos a) * (c.chord y).jac a := by
  have f : HolAt (c.chord y).pos a := ⟨_, p.safe.pos_rate.hol _ p.window⟩
  have g : HolAt c.b.pocketChart ((c.chord y).pos a) :=
    ⟨_, (Spring.chart p.valid.regular).hol _ p.band⟩
  ext i j
  rw [jacChart, Matrix.of_apply, difZ_congr
    (Filter.eventually_of_mem (disc_mem_nhdsZ _) fun _ h => (p.near h).pos),
    g.difZ_comp f, ← jac_mulVec g]
  rfl

theorem near_pol : Price c.pitch (c.wing.pol 0 a - 1) := by
  let b : Coord K := (![a.1 0, a.1 1, y], 0)
  have d : Price c.fee (a - b) := by
    constructor
    · intro i; fin_cases i
      · change Price _ (a.1 0 - a.1 0); rw [sub_self]; exact .zero
      · change Price _ (a.1 1 - a.1 1); rw [sub_self]; exact .zero
      · exact p.wavy.1.mono (by linarith only [p.valid.fee_pos])
    · change Price _ (a.2 - 0); rw [sub_zero]; exact p.wavy.2
  have win : (Geo.pivot y, 0) ∈ c.window y :=
    ⟨by change High _ (y-y); rw [sub_self]; exact .zero, .zero⟩
  let z := a.1 1 / (c.chord y).bz
  have e : (c.chord y).pol b = 1 := by
    rw [show b = (c.chord y).slide (a.1 0 - (c.chord y).q * z) z (Geo.pivot y, 0) from ?_,
      p.safe.pol_slide win, p.safe.center_pol]
    ext i
    · fin_cases i <;> simp [b, z, Chord.slide, Chord.shift, Geo.pivot,
        mul_div_cancel₀ _ p.bz.low.ne_zero]
    · rfl
  have bounds (u) (h : u ∈ disc c.broad a) : Price 0 ((c.chord y).pol u) := by
    have k := mem_disc.mp h
    apply p.safe.pol
    constructor
    · change High _ (u.1 2 - y)
      rw [← sub_add_sub_cancel _ (a.1 2)]
      exact (k.fst.apply 2).add p.window.1
    · rw [← sub_add_cancel u.2 a.2]; exact k.snd.add p.window.2
  have mem : b ∈ disc c.broad a := mem_disc.mpr <|
    by simpa using (d.high p.valid.broad_lt_fee).neg
  rw [p.pol, ← e]
  exact ((p.safe.pol_rate.hol _ p.window).price_sub_disc bounds mem_disc_self mem d).mono
    (by linarith only [p.valid.broad_lt_pitch, p.valid.fee_ge, p.valid.pitch_pos])

theorem screen : Price c.pitch (c.wing.pol 0 a * (c.wing.pol 0 a)ᵀ - 1) := by
  have k : Price 0 (c.wing.pol 0 a) := p.pol.symm ▸ p.safe.pol p.window
  have w : Price c.pitch ((c.wing.pol 0 a)ᵀ - 1) := by
    rw [← Matrix.transpose_one, ← Matrix.transpose_sub]
    exact fun i j => p.near_pol j i
  have e := k.matMul w
  rw [zero_add, mul_sub, mul_one] at e
  simpa using e.add p.near_pol

end Slot

/-- Graded dilation on the four ruling-chart coordinates. -/
def stretch (z : K) : Geo.Mat K := Matrix.diagonal ![z^2, z, z, 1]

theorem stretch_one : stretch 1 = (1 : Geo.Mat K) := by
  rw [stretch, ← Matrix.diagonal_one]
  congr 1; ext i; fin_cases i <;> simp

theorem stretch_mul (z w : K) : stretch (z*w) = stretch z * stretch w := by
  rw [stretch, stretch, stretch, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp [mul_pow]

theorem stretch_symm (z : K) : (stretch z)ᵀ = stretch z := by simp [stretch]

theorem stretch_inv {z : K} (e : z ≠ 0) : stretch z⁻¹ * stretch z = 1 := by
  rw [← stretch_mul, inv_mul_cancel₀ e, stretch_one]

theorem scale_inverse {J : Geo.Mat K} (h : J⁻¹ * J = 1) {z : K} (e : z ≠ 0) :
    (J * stretch z)⁻¹ * (J * stretch z) = 1 := by
  have p : stretch z⁻¹ * J⁻¹ * (J * stretch z) = 1 := by
    rw [mul_assoc, ← mul_assoc J⁻¹, h, one_mul, stretch_inv e]
  rwa [Matrix.inv_eq_left_inv p]

theorem Slot.yaw [ArcTheory] [PocketTheory] {c : Coil} {y : K} {a : Coord K} (p : Slot c y a)
    (h : (jacChart c.wing.chart a)⁻¹ * jacChart c.wing.chart a = 1)
    {u} (hu : u ∈ c.b.pocketBand) (e : c.wing.chart.pos a = c.b.pocketChart u) :
    Price (0.5 * c.pitch)
      ((jacChart c.wing.chart a * stretch c.d.pi)⁻¹ *
        (T.Glide.jac c.b.pocketChart u * frame (c.b.gPocket u) false *
          Matrix.diagonal ![1, c.d.pi^2, c.d.pi, c.d.pi]) - Chord.yawModel c.k) := by
  rw [p.pos] at e
  have r := p.valid.regular
  rw [pocket_jac r hu p.band e.symm, (Peer.of_chart r hu p.band e.symm).metric r p.band]
  let C := jacChart c.wing.chart a * stretch c.d.pi
  have ne := p.valid.pi_pos.ne'
  let v := (c.chord y).pos a
  have k : C * (c.chord y).yaw c.toPattern v =
      T.Glide.jac c.b.pocketChart v * frame (c.b.gPocket v) false *
        Matrix.diagonal ![1, c.d.pi^2, c.d.pi, c.d.pi] := by
    unfold C Chord.yaw
    dsimp only
    rw [← inv_pow, ← stretch, p.jacChart_eq]
    simp only [mul_assoc]
    rw [← mul_assoc (stretch _), mul_eq_one_comm.mp (stretch_inv ne), one_mul,
      ← mul_assoc ((c.chord y).jac a), mul_eq_one_comm.mp (p.safe.inverse p.window), one_mul]
  rw [← k, ← mul_assoc, scale_inverse h ne, one_mul]
  exact p.safe.yaw p.short

/-! ## Putting sectors into a roll -/

variable [Request] [Design] [Forecast] {m : Menu}

namespace Roll

abbrev width (f : ℝ) (h : Hue m) := span (f * h.band.scale)

theorem Lit.pos {b : Roll m K} {h a} (p : b.Lit h a) : 0 < (b.chart h).light a := Bright.pos p

/-- Estimates passed on to phase analysis. -/
structure Climate [Pen.Press] (b : Roll m K) (f : ℝ) : Prop extends b.Temper f where
  ink : b.Ink f
  marks : b.Marks f
  copy : ∃ w, b.Copy w
  port (h) : Port (width f h) (b.chart h)
  duplicate {h a a'} : b.Lit h a → (b.chart h).Same a a' →
    b.Seam h (b.packet h a) (b.packet h a')
  center {h a} : b.Lit h a → ∀ z ∈ disc (width f h) a,
    (b.spindle h).center z.1 = (b.spindle h).center a.1
  hol_w {h a} : b.Lit h a → Hol ((b.wing h).w 0) (disc (width f h) a)
  price_w {h a} : b.Lit h a → Price 0 ((b.wing h).w 0 a)
  ruling {h a} : b.Lit h a →
    difZ ((b.wing h).w 0) a (Wing.unit 3) = (1/2 : K) • b.gInv h a
  screen {h a} : b.Lit h a → Price (tol m f) (b.gInv h a - 1)
  frame {h a} : b.Lit h a → ∃ N, b.Frame f ((b.chart h).pos a) N

end Roll

open Roll

namespace Concert

variable [Pen.Press] [Camera] [Flute]

structure Sound (p : Concert m) : Prop where
  begun : Mark.Begun p
  deck : p.roll.Deck p.A
  frame (u) : u ∈ p.A.pocketBand → p.roll.Frame p.f (p.A.pocketChart u) (p.roll.meridian p.A u)
  climate : p.roll.Climate p.f

structure Ensemble (p : Concert m) where
  begun : Mark.Begun p
  album (g : Band m) : (p.picture g).Album
  valid (g) : (album g).Valid

namespace Ensemble

variable {p : Concert m} (r : Ensemble p) {h : Hue m} {a : Coord K}

def coil (h : Hue m) : Coil :=
  { (r.album h.band).coil h.seat with spindle := p.roll.spindle h }

theorem coil_eq (h) : r.coil h = (r.album h.band).coil h.seat := by
  unfold coil; rw [r.begun.spindle]; rfl

theorem tuned (h) : (r.coil h).Tuned := by
  rw [r.coil_eq]
  exact (r.valid _).tuned _

theorem fits (h) : (r.coil h).Fits (p.picture h.band).gear := by
  rw [r.coil_eq]
  exact (r.valid _).fits _

theorem slot (g : p.roll.Lit h a) :
    Slot (r.coil h) ((p.roll.spindle h).center a.1) a := by
  obtain ⟨y, e, t⟩ := (r.tuned h).lit.wavy g.pos
  have z : Slot (r.coil h) y a := ⟨r.tuned h, rfl, rfl, e, t⟩
  exact (show (p.roll.spindle h).center a.1 = y from z.mark).symm ▸ z

omit [Request] [Design] [Forecast] [Pen.Press] [Camera] [Flute] in
theorem step_ne {c : Coil} (t : c.Tuned) : c.spindle.step ≠ 0 := by
  rw [t.step]
  exact ((mul_pos (by norm_num) t.pattern.ℓ_pos).trans_le t.thread.ribbon.spacing).ne'

include r

theorem port [ChartTheory] (h) : Port (width p.f h) (p.roll.chart h) := by
  let c := r.coil h
  have t := r.tuned h
  have e : 1000*c.cost ≤ span c.fee := by
    have x : c.broad < c.fee := t.pattern.broad_lt_fee
    have y : 1e12*c.cost ≤ c.buffer := t.pattern.buffer_ge
    have z : 0 < c.cost := t.pattern.cost_pos
    unfold Pattern.broad at x; unfold span; linarith only [x, y, z]
  have a : 0 < 1000*c.cost := mul_pos (by norm_num) t.pattern.cost_pos
  have z := a.trans_le e
  exact .ofRich (((t.chart (r.fits h).fee Unit).chartVision z.le a.le).rich 0) e z

theorem key (g : p.roll.Lit h a) : p.roll.Key h ((p.roll.spindle h).center a.1) := by
  let c := r.coil h
  have t : Slot c (c.spindle.center a.1) a := r.slot g
  constructor
  · obtain ⟨i, n, _, _, d⟩ := t.center
    rw [← t.tuned.first, ← t.tuned.step] at d
    change IntK ((c.spindle.center a.1 - c.spindle.first) / c.spindle.step)
    rwa [d, add_sub_cancel_left, mul_div_cancel_right₀ _ (step_ne t.tuned)]
  · exact t.pivot.azim.symm ▸ t.q
  · change ExactPrice _ (c.spindle.tilt (pivot (c.spindle.center a.1)) 0 0)
    rw [t.pivot.tilt]
    exact t.bz

theorem deck [ChartTheory] [Return] : p.roll.Deck p.A where
  key _ _ := r.key
  period := r.begun.basic
  duplicate h a b g e := by
    have l := (r.port h).at_pos g
    rw [e.pos, (r.port h).pad_at e.right] at l
    have k := r.key (h := h) (a := b) l
    obtain ⟨z, t, rfl⟩ := (r.tuned h).duplicate e.right e.left e.pos
    let c := r.coil h
    have j := (r.tuned h).roll ((r.tuned h).lit.wavy e.right) 0 z
    rw [packet]
    change p.roll.Seam h (c.spindle.center _, _, c.wing.w _ _) _
    rw [j.center, j.w]
    exact r.begun.basic h _ b.1 _ 0 _ k (by simp [Turn]) t

variable [ArcTheory] [PocketTheory] [ChartTheory]

theorem frame (u) (hu : u ∈ p.A.pocketBand) :
    p.roll.Frame p.f (p.A.pocketChart u) (p.roll.meridian p.A u) := by
  intro h a g e
  have t := (r.slot g).yaw ((r.port h).inverse g).1 hu e
  rw [columns, meridian, r.begun.angle, r.begun.pitch, ← p.pitchFee_eq]
  refine t.mono ?_
  change _ ≤ 0.5 * (p.f * pitchFee m)
  eprice [r.begun.pos]

theorem sound [Return] : p.Sound where
  begun := r.begun
  deck := r.deck
  frame := r.frame
  climate := {
    r.begun with
    copy := ⟨_, r.begun.copy⟩
    port := r.port
    duplicate := fun g => r.deck.duplicate _ _ _ g
    center := fun g _ h => ((r.slot g).near h).mark
    hol_w := fun g => (r.slot g).hol_w
    price_w := fun g => (r.slot g).price_w
    ruling := fun g => (r.slot g).ruling
    screen := fun g => (r.slot g).screen.mono
      (show _ ≤ p.f * pitchFee m by eprice [r.begun.pos])
    frame := by
      intro h a g
      have s := r.slot g
      change ∃ N, p.roll.Frame p.f ((r.coil h).wing.chart.pos _) N
      rw [s.pos]
      exact ⟨_, r.frame _ s.band⟩
  }

end Ensemble
end Concert

attribute [local instance] Mark.makeFlute

theorem Concert.Ready.sound [Pen.Press] [Camera] [CameraLaw] [ArcTheory]
    [ChartTheory] [PocketTheory] [Return] {p : Concert m} (r : p.Ready) : p.Sound := by
  choose a v using fun h => CameraLaw.album _ (r.picture h)
  refine Ensemble.sound ⟨Mark.begin_concert r (fun h => (v h.band).renders h.seat)
    (fun h => Ensemble.step_ne ((v h.band).tuned h.seat)), a, v⟩

/-! ## Launch calculations

At a fixed center phases are linear in the labels and W. We can
thus treat gradients by feeding new labels and W; we track in
particular the derivative along the ruling, where the screen
identity gives an exact formula.
-/

namespace Roll
variable (b : Roll m K)

def penL (h : Hue m) (p : Pool m) (i : Fin 24) (k t y : K) :
    (Launch K × Sym K) →ₗ[K] K where
  toFun u := b.pen h p i k t (y, u)
  map_add' := by
    intros
    simp only [pen, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_mulVec, dotProduct_add]
    ring
  map_smul' := by
    intros
    simp only [pen, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_mulVec,
      dotProduct_smul, RingHom.id_apply, smul_eq_mul]
    ring

def maskL (h : Hue m) (y : K) : Launch K →ₗ[K] K where
  toFun := b.penMask h y
  map_add' := by intros; simp only [penMask, Pi.add_apply]; ring
  map_smul' := by intros; simp only [penMask, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

namespace Climate

variable [Pen.Press] {b} {f : ℝ} (r : b.Climate f) {h : Hue m} {a : Coord K}
include r

abbrev ctr (b : Roll m K) (h : Hue m) (a : Coord K) := (b.spindle h).center a.1

theorem mask (g : b.Lit h a) : Hol (fun z => b.mask h z.1) (disc (width f h) a) :=
  (Hol.id.fst.linear (b.maskL h (ctr b h a))).congr fun z ez => by
    rw [Roll.mask, r.center g z ez]; rfl

theorem mask_diff (g : b.Lit h a) (v) :
    HasDifZ (fun z => b.mask h z.1) a v (b.penMask h (ctr b h a) v.1) :=
  (HasDifZ.id.fst.linear (b.maskL h (ctr b h a))).congr
    (Filter.eventually_of_mem (disc_mem_nhdsZ _) fun z ez => by
      change _ = b.mask h z.1; rw [Roll.mask, r.center g z ez]; rfl)

theorem vertex (g : b.Lit h a) (p i k t) :
    Hol (b.vertex h p i k t) (disc (width f h) a) :=
  ((Hol.id.fst.pair (r.hol_w g)).linear (b.penL h p i k t (ctr b h a))).congr fun z ez => by
    rw [Roll.vertex, packet, r.center g z ez]; rfl

variable [ArcTheory]

theorem vertex_diff (g : b.Lit h a) (p i k t v) :
    difZ (b.vertex h p i k t) a v =
      b.pen h p i k t (ctr b h a, v.1, difZ ((b.wing h).w 0) a v) := by
  have j : HolAt ((b.wing h).w 0) a := ⟨_, r.hol_w g⟩
  rw [difZ_congr (show b.vertex h p i k t =ᶠ[nhdsZ a]
    fun u => b.penL h p i k t (ctr b h a) (u.1, (b.wing h).w 0 u)
    from Filter.eventually_of_mem (disc_mem_nhdsZ _) fun z ez => by
      rw [Roll.vertex, packet, r.center g z ez]; rfl)]
  exact ((HasDifZ.id.fst.pair (j.hasDifZ v)).linear _).difZ

theorem nib (g : b.Lit h a) (p i k t) :
    Hol (b.nib h p i k t) (disc (width f h) a) := by
  unfold Roll.nib
  simp only [div_eq_mul_inv]
  exact hol_pi_iff.mpr fun _ => ((Hol.const _).mul
    ((r.vertex g ..).hol_difZ_const (.disc ..) _)).mul (.const _)

theorem diff_lifts [TransferTheory] [FilterTheory] (h p i v) :
    LiftsOn (fun u : (K × K) × Coord K => difZ (b.vertex h p i u.1.1 u.1.2) u.2 v)
      {u | b.Lit h u.2} := by
  obtain ⟨w, c⟩ := r.copy
  have j : LiftsOn ((b.wing h).w 0) {a | b.Lit h a} :=
    ⟨(w.wing h).w 0, fun _ _ _ ha => (c.wing h).w (Set.mem_univ _) (Reads.zero.pair ha)⟩
  obtain ⟨d, rd⟩ := j.difZ_local fun _ ha => ⟨fun _ => (r.port h).wide ha, r.hol_w ha⟩
  refine ⟨fun u => w.pen h p i u.1.1 u.1.2
    ((w.spindle h).center u.2.1, (rep v).1, d (u.2, rep v)), ?_⟩
  intro u g x rx
  dsimp only
  rw [r.vertex_diff g]
  exact c.pen _ _ _ rx.fst.fst rx.fst.snd (Set.mem_univ _)
    (((c.spindle h).center (Set.mem_univ _) rx.snd.fst).pair
    ((Reads.rep v).fst.pair (@rd (u.2, v) ⟨g, trivial⟩ _ (rx.snd.pair (.rep v)))))

theorem nib_lifts [TransferTheory] [FilterTheory] (h p i) :
    LiftsOn (fun u : (K × K) × Coord K => b.nib h p i u.1.1 u.1.2 u.2)
      {u | b.Lit h u.2} := by
  unfold Roll.nib
  simp only [div_eq_mul_inv]
  exact .pi fun _ => ((LiftsOn.const _).mul (r.diff_lifts ..)).mul (.const _)

theorem nib_family (g : b.Lit h a) (i k t) :
    PoleFamily (fun p => b.nib h p i k t a) := by
  intro L
  let s := ![b.alpha^2, b.alpha, b.alpha, 1]
  let arg (j) : Packet K := (ctr b h a, (Wing.unit j).1, difZ ((b.wing h).w 0) a (Wing.unit j))
  choose u v e using fun j => r.marks.family_pen h i k t (arg j) L
  refine ⟨fun j => s j * u j / b.hard h, fun j => s j * v j / b.hard h, fun n pol => ?_⟩
  funext j
  dsimp only
  rw [Roll.nib, r.vertex_diff g]
  change s j * b.pen _ _ _ _ _ (arg j) / _ = _
  dsimp only at e
  rw [e]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Individual momentum -/

open Roll.Temper

section
omit r [Pen.Press] [Request] [Design] [Forecast] [ArcTheory]

/-- Lower-order contributions before dilation. -/
private def spills (n w : K) (v d : Two K) (W : Sym K) (l : Launch K) : K :=
  w * (v ⬝ᵥ (W *ᵥ v)) + (d 0 * l 0 + d 1 * l 1) / n

private theorem pen_entry (σ n w : K) (v d : Two K) (g W : Sym K) (j : Fin 4)
    (z : σ ≠ 0) (nz : n ≠ 0) (e : j = 3 → W = (1/2 : K) • g) :
    let l := (Wing.unit j).1
    let x := n * w * (l 0 / σ ^ 2 + (v 0 * l 1 + v 1 * l 2) / σ + v ⬝ᵥ (W *ᵥ v)) +
      (d 0 * l 0 + d 1 * l 1)
    ![σ^2, σ, σ, 1] j * x / n - (w • ray g v) j = ![σ^2, σ, σ, 0] j * spills n w v d W l := by
  have a (h : j = 3) : v ⬝ᵥ (W *ᵥ v) = (1/2 : K) * (v ⬝ᵥ (g *ᵥ v)) := by
    rw [e h, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [ray, spills]
  generalize v ⬝ᵥ (W *ᵥ v) = q, v ⬝ᵥ (g *ᵥ v) = t at *
  fin_cases j <;> simp [Wing.unit]
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · rw [a rfl]; field_simp; ring

end

omit [ArcTheory] in
theorem weight_price {k t} (x : Price 0 k) (y : Price 0 (b.plot h t)) (p i) :
    Price 0 (b.weight h p i k t) := by
  rw [← sub_add_cancel (b.weight ..) (k * b.ref p i)]
  ezprice [r.repairTag h p i k t x y, x, r.refTag p i, r.pos]

omit [ArcTheory] in
theorem tick_price {t} (y : Price 0 (b.plot h t)) :
    Price (-(f * h.band.grid)) t := by
  rw [plot, r.mesh] at y
  kgrow [r.tau, y]

omit [ArcTheory] in
theorem ray_price (g : b.Lit h a) (p i) :
    Price 0 (ray (b.gInv h a) (b.vel p i)) := by
  have m := r.g_ae (r.screen g)
  unfold ray
  ezprice [m.left, r.velTag p i]

private theorem nib_entry (g : b.Lit h a) {k t} (x : Price 0 k) (y : Price 0 (b.plot h t))
    (p i j) :
    ∃ R : K, Price (-aperture f h) R ∧
      b.nib h p i k t a j - b.jet h p i k t a j =
        ![b.alpha^2, b.alpha, b.alpha, 0] j * R := by
  rw [Roll.nib, r.vertex_diff g, pen, jet]
  refine ⟨_, ?_, pen_entry _ _ _ _ _ _ _ _ r.alphaTag.low.ne_zero
    (r.hardTag h).low.ne_zero (fun e => by rw [e]; exact r.ruling g)⟩
  have w := (r.hol_w g).price_difZ_disc
    (fun _ z => r.price_w ((r.port h).wide g z)) mem_disc_self (price_unit j)
  have unit : Price 0 (Wing.unit j).1 := (price_unit j).1
  unfold spills
  apply Price.add
  · have v := r.velTag p i
    refine ((r.weight_price x y p i).mul
      (Price.sum fun j _ => (v j).mul ((w.mulVec v) j))).mono (by eprice [r.pos])
  · let d := k • b.dot h p i 0 (ctr b h a) + t • b.dot h p i 1 (ctr b h a)
    have pd : Price (-(f * Spice.hard m)) d := by
      refine Price.add ((x.smul (r.marks.dot h p i 0 _)).mono ?_)
        (((r.tick_price y).smul (r.marks.dot h p i 1 _)).mono ?_) <;> eprice [r.pos]
    change Price _ ((d 0 * _ + d 1 * _) / _)
    ezprice [pd, unit, r.hardTag h, r.pos]

theorem clean (g : b.Lit h a) {k t} (x : Price 0 k) (y : Price 0 (b.plot h t)) (p i) :
    b.Clean f h p i k t a := by
  have h₁ := r.nib_entry g x y p i
  have jet : Price 0 (b.jet h p i k t a) := by
    simpa using! (r.weight_price x y p i).smul (r.ray_price g p i)
  have e : Price (alphaRate m f - aperture f h) (b.nib h p i k t a - b.jet h p i k t a) := by
    have v : Price (alphaRate m f) ![b.alpha^2, b.alpha, b.alpha, 0] := by
      ezprice [r.alphaTag, r.pos]
    intro j
    obtain ⟨R, k, d⟩ := h₁ j
    rw [Pi.sub_apply, d]
    exact (v j).mul k
  refine ⟨(Ease.of_right jet e (by eprice [r.pos])).left, e, ?_, ?_⟩
  · obtain ⟨R, k, d⟩ := h₁ 0
    simp [Roll.jet, ray] at d
    rw [d]; ezprice [k, r.alphaTag]
  · obtain ⟨_, _, d⟩ := h₁ 3
    simpa [sub_eq_zero] using d

omit [ArcTheory] in
theorem aperture (h : Hue m) : width f h ≤ Roll.aperture f h := by eprice [r.pos]

theorem script [TransferTheory] [FilterTheory] : b.Script f where
  vertex h p i k t _ g := (r.vertex g p i k t).mono (disc_anti (r.aperture h))
  nib h p i k t _ g := (r.nib g p i k t).mono (disc_anti (r.aperture h))
  nib_lifts := r.nib_lifts
  clean _ p i _ _ _ x y g := r.clean g x y p i
  family _ i k t _ g := r.nib_family g i k t

end Climate

/-! ## A whole hard color

Calculate first in its own ruling chart, boosted by the finest
dilation. `bass` combines two cases: the additive phase, and
the representative used to calibrate secular modes.
-/

def basis (z : K) := ![z^2, z, z, 1]

def bass (part : Bool) (h : Hue m) (d : Hard m K) : Coord K → K :=
  if part then b.song h d else b.music h d

def keyGrad (h : Hue m) (F : Coord K → K) (a : Coord K) : K4 :=
  fun j => basis b.alpha j * difZ F a (Wing.unit j) / b.hard h

def bassGrad (part : Bool) (h : Hue m) (d : Hard m K) : Coord K → K4 :=
  b.keyGrad h (b.bass part h d)

def tally (part : Bool) (d : Hard m K) (i : Fin 24) : K :=
  if part then d.label.fill d.label i else d.label.full i

variable {h : Hue m} {d : Hard m K}

theorem bass_unison (part) (u : d.Unison) :
    b.bass part h d = fun a => ∑ i ∈ vertexSet d.pool,
      tally part d i * b.vertex h d.pool i 1 d.slot a := by
  funext a
  conv_lhs => rw [u.eq_strike]
  rw [bass]
  split
  · simp only [song_strike, tally, ite_eq_left (by assumption)]
  · rw [music_line, line_strike]
    simp only [tally, ite_eq_right (by assumption), vertex]

section
variable [ArcTheory] {a : Coord K}

theorem keyGrad_sum {ι : Type} {S : Finset ι} {F : Coord K → ι → K}
    (g : ∀ i ∈ S, HolAt (fun x => F x i) a) :
    b.keyGrad h (fun x => ∑ i ∈ S, F x i) a =
      ∑ i ∈ S, b.keyGrad h (fun x => F x i) a := by
  funext j
  rw [Finset.sum_apply, keyGrad, HolAt.difZ_sum g, Finset.mul_sum, Finset.sum_div]
  rfl

theorem keyGrad_mul {F : Coord K → K} (g : HolAt F a) (c : K) :
    b.keyGrad h (fun x => c * F x) a = c • b.keyGrad h F a := by
  funext j
  simp only [Pi.smul_apply, keyGrad, ((HasDifZ.const c).mul (g.hasDifZ _)).difZ, smul_eq_mul]
  ring

end

namespace Climate
open Roll.Temper

variable [Pen.Press] {b} {f : ℝ} (r : b.Climate f) {a : Coord K}
include r

theorem hol_bass (g : b.Lit h a) (part d) : Hol (b.bass part h d) (disc (width f h) a) := by
  unfold bass music song
  split <;> exact .sum fun _ _ => .sum fun _ _ => r.vertex g ..

theorem tally_price (u : b.Tight h d) (part i) : Price 0 (tally part d i) := by
  unfold tally
  split
  · refine (r.full_price u _ _).add ?_
    unfold Label.atLast
    split
    · exact (u.knot_price r.toRegister _ _).neg
    · exact .zero
  · exact r.full_price u _ _

theorem count_price (u : b.Tight h d) : Price 0 d.count :=
  r.tally_price u true _

theorem tally_plane (u : b.Tight h d) (part G) :
    ∑ i ∈ vertexSet d.pool,
      tally part d i • b.ref d.pool i • ray G (b.vel d.pool i) = b.plane d G := by
  simp only [← mul_smul, tally]
  cases part
  · rfl
  · exact r.filled u.teeth G

theorem tally_mass (u : b.Tight h d) (part) :
    ∑ i ∈ vertexSet d.pool, tally part d i * b.ref d.pool i = b.mass d := by
  have e := congrFun (r.tally_plane u part 1) 0
  simpa [b.plane_zero, ray, Finset.sum_apply] using e

variable [ArcTheory]

theorem grad_unison (g : b.Lit h a) (v : d.Unison) (part) :
    b.bassGrad part h d a =
      ∑ i ∈ vertexSet d.pool, tally part d i • b.nib h d.pool i 1 d.slot a := by
  rw [bassGrad, b.bass_unison _ v, keyGrad_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact b.keyGrad_mul ⟨_, r.vertex g ..⟩ _
  · exact fun _ _ => ⟨_, (Hol.const _).mul (r.vertex g ..)⟩

/-- For the additive stream no unison is needed. -/
theorem grad_stream (g : b.Lit h a) (u : b.Tight h d) : Price 0 (b.bassGrad false h d a) := by
  unfold bassGrad
  change Price _ (b.keyGrad h (b.music h d) _)
  unfold music
  rw [keyGrad_sum]
  · refine Price.sum fun p _ => ?_
    rw [keyGrad_sum]
    · refine Price.sum fun i _ => (r.clean g (r.full_price u p i) ?_ _ _).price
      induction i using Fin.lastCases with
      | last => rw [Label.full_last, plot, zero_div]; exact .zero
      | cast i =>
        rw [Label.full_castSucc]
        kgrow [u.plot_tick p i, r.toRegister.limit_price]
    · exact fun _ _ => ⟨_, r.vertex g ..⟩
  · exact fun _ _ => .sum fun _ _ => ⟨_, r.vertex g ..⟩

variable (g : b.Lit h a) (u : b.Tight h d) (v : d.Unison)

include g u

private theorem nib_slot (p i) :
    Ease (bank m f + tol m f) (b.nib h p i 1 d.slot a)
      (b.weight h p i 1 d.slot • ray (b.gInv h a) (b.vel p i)) := by
  have w := r.slot_plot_price u
  have k := r.clean g .one w p i
  refine ⟨k.price, by simpa using (r.slotTag _ p i _ w).price.smul (r.ray_price g p i),
    k.bound.mono ?_⟩
  calc bank m f + tol m f
    _ ≤ bank m f + bank m f := by gcongr; eprice [r.pos]
    _ ≤ alphaRate m f - bank m f := by eprice [r.pos]
    _ ≤ _ := sub_le_sub_left (by eprice [r.pos]) _

include v

/-- Calibration to leading accuracy at every unison digit. -/
theorem grad_plane (part) :
    Ease (bank m f - yawFee m f) (b.bassGrad part h d a) (b.plane d (b.gInv h a)) := by
  rw [r.grad_unison g v, ← r.tally_plane u part]
  refine .sum fun i _ => (Ease.refl (r.tally_price u _ _)).smul
    (((r.nib_slot g u _ _).mono (by eprice [r.pos])).trans ?_)
  refine Ease.smul ?_ (.refl (r.ray_price g _ _))
  refine .of_right (r.refTag _ _).price ?_ (by eprice [r.pos])
  simpa only [one_mul] using r.repairTag _ d.pool i _ _ .one (r.slot_plot_price u)

theorem grad_price (part) : Price 0 (b.bassGrad part h d a) :=
  (r.grad_plane g u v part).left

/-- Better accuracy for a vertex with its small frequency shift. -/
theorem grad_sec (sec : d.sec) :
    Ease (bank m f + tol m f) (b.bassGrad true h d a)
      ((d.count * b.weight h d.pool d.vertex 1 d.slot) •
        ray (b.gInv h a) (b.vel d.pool d.vertex)) := by
  rw [bassGrad, bass, ite_eq_left rfl, show b.song h d = _ from funext (fun x => b.song_sec h x v sec),
    keyGrad_mul _ (show HolAt _ _ from ⟨_, r.vertex g ..⟩), mul_smul]
  exact (Ease.refl (r.count_price u)).smul (r.nib_slot g u _ _)

/- In the exceptional case both conventions are half-counts, and
the longitudinal shim survives repair exactly. -/

omit g v [ArcTheory] in
private theorem tally_exact (z : d.exc) (part) :
    ∑ i ∈ vertexSet d.pool, tally part d i * b.weight h d.pool i 1 d.slot = b.mass d := by
  obtain ⟨hp, ep⟩ := Hard.exc_iff.mp z
  have hs : solo d.pool = false := by
    generalize d.pool = p at hp ⊢
    cases p <;> first | rfl | contradiction
  let n := d.label 0
  have aux (w : Fin 24 → K) :
      ∑ i ∈ vertexSet d.pool, tally part d i * w i = n * Pen.momentH w := by
    have E : d.label = Label.half n := (Label.pair_iff.mp ep).2
    rw [vertexSet, ite_eq_right (Bool.eq_false_iff.mp hs), Pen.momentH, Pen.momentA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tally, E, Label.full_half, Label.fill_half, ite_self, Pen.counts, Pen.Voice.half]
    split_ifs <;> simp
  rw [← r.tally_mass u part, aux, aux]
  obtain ⟨L, j, pol, q⟩ : ∃ L j pol, d.pool = .pole L j pol := by
    generalize d.pool = p at hp ⊢
    cases p <;> first | contradiction | exact ⟨_, _, _, rfl⟩
  rw [q, r.ink.paired_exact, one_mul]

/-- Longitudinal upgrade for the exception. -/
theorem grad_exc (z : d.exc) (part) :
    Price (2 * alphaRate m f - Roll.aperture f h)
      (b.bassGrad part h d a 0 - b.mass d) := by
  rw [r.grad_unison g v part, ← r.tally_exact u z part,
    Finset.sum_apply, ← Finset.sum_sub_distrib]
  apply Price.sum
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, ← mul_sub]
  simpa using (r.tally_price u part i).mul
    (r.clean g .one (r.slot_plot_price u) d.pool i).longitude

end Climate
end Roll

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head
