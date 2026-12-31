module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stave.Factory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Stave geometry toolkit

This file implements the contract of `B.Stave.Relief`. See `Stave.Core`,
`Stave.Law` and `Stave.Relief` for vocabulary and ADS references.

This is an important part of setting up the numerous WKB formulas.
In particular, consider working with a tile-clock shift (differentiating
on a leaf), doing geometry in patch coordinates, then in Rosen
coordinates for instance for the screen calculations, while oscillatory
fields will ultimately be evaluated in the original spacetime coordinates.
There are some key questions:

* **Movement**: What happens to unbounded coordinates and unwrapped phases
  when moving around? How regular is the pickup of a placed patch point,
  including its leaf offset? What if we use a different lift?
* **Pose**: Are the frame, screen inverse and area (quarter-power of
  screen determinant) controlled, with offset variations small? Are
  they analytic on a box with particularly good offset width?
* **Rose**: Can we indeed change to Rosen coordinates, on domains
  appropriate for the calculations?

There is also regulation of how most of this data can depend on extra
spacetime-independent "spectator" variables.
The three corresponding parts of this file provide the needed
analyticity, liftability, estimates and intrinsic properties.
See the contract for how these are exposed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stave

set_option autoImplicit false

noncomputable section
open scoped RealArith

/-! ## Movement -/

section
namespace Factory

open DSL ZoomCalc Wing

variable [Zoom] {ρ : Type}
local notation "V" => (ρ → K)
variable {r : Gear}

/-! ### Basic contexts -/

structure Book (r : Gear) (g : V → K4 → M4) (f : V → Wing K) : Prop
    extends Wing.Quality r f where
  valid : r.Valid
  legal (v) : (f v).Legal r (g v)
  nominal (v) : Nominal r (g v)
  metric_reg : UniformZ r.b (Function.uncurry g)
  metric_inv_reg : UniformZ r.b (fun x : V × K4 => (g x.1 x.2)⁻¹)

theorem book {g : V → K4 → M4} {s : V → Stave K}
    (h : Stave.Quality r g s) (e) : Book r g (fun v => (s v).wing e) where
  valid := (h.legal 0).valid
  legal v := (h.legal v).wing e
  nominal v := (h.legal v).nominal
  metric_reg := h.nominal
  metric_inv_reg := h.nominal_inv
  __ := h.wing e

structure Page (r : Gear) (g : K4 → M4) (f : Wing K) : Prop
    extends Wing.Legal r g f where
  valid : r.Valid
  nominal : Nominal r g
  metric_reg : UniformZ r.b g
  metric_inv_reg : UniformZ r.b (fun x => (g x)⁻¹)
  smooth : f.Smooth r
  motion {a a' p} : f.Lit a → a' ∈ disc r.b a → Price p (a' - a) →
    Motion r f a f a' p

lemma b_nonneg (h : r.Valid) : 0 ≤ r.b := h.offset_nonneg.trans h.offset_le

lemma skew_high (h : r.Valid) : r.b < r.pitch - r.b := by
  linarith only [h.lt_pitch, b_nonneg h]

section
variable {A B : Type} [Sub A] [Prices A] [Sub B] [Prices B] {p : ℝ} {x y : A × B}

omit [Zoom]
lemma pair_mem (ha : y.1 ∈ disc p x.1) (hb : y.2 ∈ disc p x.2) :
    y ∈ disc p x :=
  (mem_disc.mp ha).pair hb

@[elab_without_expected_type]
lemma fst_mem (h : y ∈ disc p x) : y.1 ∈ disc p x.1 := (mem_disc.mp h).fst

@[elab_without_expected_type]
lemma snd_mem (h : y ∈ disc p x) : y.2 ∈ disc p x.2 := (mem_disc.mp h).snd
end

/-! ### Snapshots and varying derivatives -/

section
variable {A B R S : Type} [Sub A] [Prices A] [Arcs A] [Arcs B] [Reps A R] [Reps B S]

lemma snap {p : ℝ} (v : V) {f : V × A → B} (h : UniformZ p f) :
    UniformZ p (fun x => f (v, x)) where
  lifts := h.lifts.comp ((LiftsOn.const v).pair .id) (Set.mapsTo_univ ..)
  hol a := (h.hol (v, a)).comp ((Hol.const v).pair .id)
    (fun _ ha => pair_mem mem_disc_self ha)

lemma snap_strip (v : V) {f : K × V × A → B} (h : Strip r f) :
    Strip r (fun x : K × A => f (x.1, v, x.2)) where
  lifts := h.lifts.comp (LiftsOn.id.fst.pair ((LiftsOn.const v).pair LiftsOn.id.snd))
    (Set.mapsTo_univ ..)
  hol z a := (h.hol z (v, a)).comp (Hol.id.fst.pair ((Hol.const v).pair Hol.id.snd))
    (fun _ ha => ⟨ha.1, pair_mem mem_disc_self ha.2⟩)

end

section
variable {A B R S : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S]

omit [Module K A] [Cart A] [AddCommGroup B] [Module K B] [Prices B] [Cart B] in
/-- In strip regularity, the cost for isotropic discs is at most b. -/
lemma iso (hv : r.Valid) {f : K × A → B} (h : Strip r f) :
    UniformZ r.b f where
  lifts := h.lifts
  hol x := (h.hol x.1 x.2).mono
    (fun _ ha => ⟨disc_anti hv.offset_le (fst_mem ha), snd_mem ha⟩)

variable [ArcTheory] [TransferTheory] [FilterTheory]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]

omit [ArcTheory] in
lemma lifts_dif {p : ℝ} {f : A → B} (h : UniformZ p f)
    {d : A → A} (hd : Lifts d) : Lifts (fun x => difZ f x (d x)) :=
  (h.lifts.difZ_local (fun a _ => ⟨Set.subset_univ _, h.hol a⟩)).comp
    (f := fun x => (x, d x)) (LiftsOn.id.pair hd) (fun _ _ => ⟨trivial, trivial⟩)

lemma uniform_dif {p : ℝ} {f : A → B} (h : UniformZ p f) (d : A) :
    UniformZ p (fun x => difZ f x d) where
  lifts := lifts_dif h (.const d)
  hol x := (h.hol x).hol_difZ_const (.disc ..) _

lemma strip_dif (hv : r.Valid) {f : K × A → B} (h : Strip r f)
    {d : K × A → K × A} (hd : Strip r d) :
    Strip r (fun x => difZ f x (d x)) where
  lifts := lifts_dif (iso hv h) hd.lifts
  hol z x := ((h.hol z x).hol_difZ ((WideZ.disc ..).prod (.disc ..))).comp
    (f := fun y => (y, d y)) (Hol.id.pair (hd.hol z x)) (fun _ hu => ⟨hu, trivial⟩)

end

section
variable {A B C : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [SMul K C] [Prices C] [PriceGroup C]

/-- Restriction identity. -/
lemma dif_line {f : A → C} {g : B → C} {x d : A} {y e : B}
    (h : ∀ t : K, f (x + t • d) = g (y + t • e)) :
    difZ f x d = difZ g y e := by
  have l := funext h
  rw [← difZ_line, l, difZ_line]

lemma dif_slice (f : A × B → C) (x : A) (y d : B) :
    difZ (fun y => f (x, y)) y d = difZ f (x, y) (0, d) :=
  dif_line fun _ => by simp

end

/-! ### Regularity on wings -/

namespace Book
variable {g : (ρ → K) → K4 → M4} {f : (ρ → K) → Wing K} (h : Book r g f)
include h

lemma enter : Strip r (fun x : K × V × Coord K => (f x.2.1).enter x.1 x.2.2) where
  lifts := LiftsOn.id.snd.snd.add h.skew.lifts
  hol z x := Hol.id.snd.snd.add (h.skew.hol z x)

lemma leave : Strip r (fun x : K × V × Coord K => (f x.2.1).leave x.1 x.2.2) where
  lifts := LiftsOn.id.snd.snd.add h.unskew.lifts
  hol z x := Hol.id.snd.snd.add (h.unskew.hol z x)

lemma send : Strip r (fun x : K × V × Coord K => (f x.2.1).send x.1 x.2.2) where
  lifts := LiftsOn.id.fst.add h.drift.lifts
  hol z x := Hol.id.fst.add (h.drift.hol z x)

lemma recv : Strip r (fun x : K × V × Coord K => (f x.2.1).recv x.1 x.2.2) where
  lifts := LiftsOn.id.fst.add h.undrift.lifts
  hol z x := Hol.id.fst.add (h.undrift.hol z x)

lemma enter_mem (v z a) : (f v).enter z a ∈ disc r.b a :=
  add_mem_disc (((h.legal v).diagram.skew z a).high (skew_high h.valid))

lemma hit : Strip r (fun x : K × V × Coord K => (f x.2.1).hit x.1 x.2.2) where
  lifts := h.chart.pos.lifts.comp (LiftsOn.id.snd.fst.pair h.enter.lifts)
    (Set.mapsTo_univ ..)
  hol z x := (h.chart.pos.hol x).comp (Hol.id.snd.fst.pair (h.enter.hol z x))
    (fun _ hx => pair_mem (fst_mem hx.2)
      (disc_subset (snd_mem hx.2) (h.enter_mem ..)))

/-- With ruling parameter also included. -/
lemma u_full : Strip r (fun x : K × V × Coord K => (f x.2.1).u x.1 x.2.2.1) where
  lifts := h.u.lifts.comp
    (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.fst)) (Set.mapsTo_univ ..)
  hol z x := (h.u.hol z (x.1, x.2.1)).comp
    (Hol.id.fst.pair (Hol.id.snd.fst.pair Hol.id.snd.snd.fst))
    (fun _ hx => ⟨hx.1, pair_mem (fst_mem hx.2) (fst_mem (snd_mem hx.2))⟩)

variable [Finite ρ] [ArcTheory] [TransferTheory] [FilterTheory]

lemma dtheta (d : Launch K) :
    UniformZ r.b (fun x : V × Launch K => difZ (f x.1).theta x.2 d) := by
  have e (x : V × Launch K) := dif_slice (fun y => (f y.1).theta y.2) x.1 x.2 d
  rw [funext e]
  exact uniform_dif h.theta (0, d)

lemma mesh : UniformZ r.b (fun x : V × Launch K => (f x.1).mesh x.2) := by
  have dk (d : Launch K) :
      UniformZ r.b (fun x : V × Launch K => difZ (f x.1).knit x.2 d) := by
    have e (x : V × Launch K) := dif_slice (fun y => (f y.1).knit y.2) x.1 x.2 d
    rw [funext e]
    exact uniform_dif h.knit (0, d)
  exact ⟨.matrix (fun i j => (dk (Pi.single j 1)).lifts.apply i),
    fun x => hol_matrix_iffZ.mpr (fun i j => ((dk (Pi.single j 1)).hol x).apply i)⟩

lemma dir (i : Fin 4) :
    Strip r (fun x : K × V × Coord K =>
      (difZ (f x.2.1).theta x.2.2.1 (unit i).1, (0 : V), unit i)) where
  lifts := ((h.dtheta (unit i).1).lifts.comp
    (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.fst)
    (Set.mapsTo_univ ..)).pair (.const _)
  hol _ x := (((h.dtheta (unit i).1).hol (x.1, x.2.1)).comp
    (Hol.id.snd.fst.pair Hol.id.snd.snd.fst)
    (by exact fun _ hx => pair_mem (fst_mem hx.2) (fst_mem (snd_mem hx.2)))).pair (.const _)

/-- Regularity of the derivative on a patch leaf, as function of offset
and patch coordinate and spectator (not restricted to the leaf itself). -/
lemma patch_dif {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {F : K × V × Coord K → B} (hF : Strip r F) (i : Fin 4) :
    Strip r (fun x : K × V × Coord K =>
      difZ (fun y : K × Coord K => F (y.1, x.2.1, y.2)) (x.1, x.2.2)
        ((f x.2.1).direction x.2.2 i)) := by
  refine Eq.mp (congrArg (Strip r) (funext ?_)) (strip_dif h.valid hF (h.dir i))
  intro x
  apply dif_line
  intro t
  congr 1
  ext <;> simp [direction]

lemma jac : Strip r (fun x : K × V × Coord K => (f x.2.1).jac x.1 x.2.2) where
  lifts := .matrix fun i j => (h.patch_dif h.hit j).lifts.apply i
  hol z x := hol_matrix_iffZ.mpr fun i j => ((h.patch_dif h.hit j).hol z x).apply i

lemma opt : Strip r (fun x : K × V × Coord K => (f x.2.1).opt x.1 x.2.2) where
  lifts := .pi fun i => (h.patch_dif h.u_full i).lifts
  hol z x := hol_pi_iff.mpr fun i => (h.patch_dif h.u_full i).hol z x

lemma adapt : Strip r (fun x : K × V × Coord K => (f x.2.1).adapt x.1 x.2.2) where
  lifts := .matrix fun i j => by
    by_cases hi : i = 0
    · simp only [Wing.adapt, Matrix.of_apply, ite_eq_left hi]
      exact h.opt.lifts.apply j
    · simp only [Wing.adapt, Matrix.of_apply, ite_eq_right hi]
      exact .const _
  hol z x := hol_matrix_iffZ.mpr fun i j => by
    by_cases hi : i = 0
    · simp only [Wing.adapt, Matrix.of_apply, ite_eq_left hi]
      exact (h.opt.hol z x).apply j
    · simp only [Wing.adapt, Matrix.of_apply, ite_eq_right hi]
      exact .const _

lemma smooth (v) : (f v).Smooth r where
  chart_pos := snap v h.chart.pos
  chart_back j := snap v (h.chart.back j)
  chart_share j := snap v (h.chart.share j)
  chart_light := snap v h.chart.light
  chart_pad := snap v h.chart.pad
  warp_slope := snap v h.warp.slope
  warp_aff := snap v h.warp.aff
  warp_g := snap v h.warp.g
  warp_plus := snap v h.warp.plus
  warp_minus := snap v h.warp.minus
  leg := snap v h.leg
  theta := snap v h.theta
  shine := snap v h.shine
  canvas := snap v h.canvas
  hinge := snap v h.hinge
  knit := snap v h.knit
  fine := snap v h.fine
  q := snap v h.q
  p := snap v h.p
  mesh := snap v h.mesh
  skew := snap_strip v h.skew
  unskew := snap_strip v h.unskew
  drift := snap_strip v h.drift
  undrift := snap_strip v h.undrift
  u := snap_strip v h.u
  w := snap_strip v h.w
  pol := snap_strip v h.pol
  enter := snap_strip v h.enter
  leave := snap_strip v h.leave
  hit := snap_strip v h.hit
  send := snap_strip v h.send
  recv := snap_strip v h.recv
  jac := snap_strip v h.jac
  opt := snap_strip v h.opt
  adapt := snap_strip v h.adapt

end Book

/-! ### Joint movement -/

lemma bright_pos {t : K} (ht : Bright t) : 0 < t := by
  obtain ⟨c, hc, ht⟩ := ht
  exact lt_of_lt_of_le (by simpa using K.real_strictMono hc) ht

lemma bright_stable {t u : K} (ht : Bright t) (hu : High 0 (u - t)) : Bright u := by
  obtain ⟨c, hc, ht⟩ := ht
  have hc' : 0 < K.real c := by simpa using K.real_strictMono hc
  have hh := hu.abs_lt (ExactPrice.real (half_pos hc).ne').low
  rw [map_div₀, map_ofNat, abs_of_pos (half_pos hc')] at hh
  refine ⟨c / 2, half_pos hc, ?_⟩
  rw [map_div₀, map_ofNat]
  linarith only [(abs_lt.mp hh).1, ht]

lemma bright_disc [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] {p : ℝ} {f : A → K} {a b : A}
    (h : Hol f (disc p a)) (hp : ∀ x, f x ∈ Set.Icc 0 1)
    (ha : Bright (f a)) (hb : b ∈ disc p a) : Bright (f b) := by
  apply bright_stable ha
  simpa only [zero_add, sub_self] using h.high_sub_disc
    (fun x _ => Price.one.of_le (hp x).1 (hp x).2)
    hb mem_disc_self (mem_disc.mp hb)

namespace Book
variable {g : (ρ → K) → K4 → M4} {f : (ρ → K) → Wing K} (h : Book r g f)
include h

variable [Finite ρ] [ArcTheory] {v v' : ρ → K} {a a' : Coord K}

lemma lit (ha : (f v).Lit a) (hb : (v', a') ∈ disc r.b (v, a)) : (f v').Lit a' :=
  bright_disc (b := (v', a')) (h.chart.light.hol (v, a)) (fun _ => (h.legal _).chart.light _) ha hb

lemma rates_disc (ha : (f v).Lit a) {y : V × Launch K}
    (hy : y ∈ disc r.b (v, a.1)) : Rates r f y.1 y.2 :=
  h.rates (a := (y.2, a.2)) (h.lit ha (pair_mem (fst_mem hy)
    (pair_mem (snd_mem hy) mem_disc_self)))

lemma motion {p : ℝ} (ha : (f v).Lit a) (hb : (v', a') ∈ disc r.b (v, a))
    (hp : Price p ((v', a') - (v, a))) : Motion r (f v) a (f v') a' p := by
  have hy : (v', a'.1) ∈ disc r.b (v, a.1) :=
    pair_mem (fst_mem hb) (fst_mem (snd_mem hb))
  have hq : Price p ((v', a'.1) - (v, a.1)) := hp.fst.pair hp.snd.fst
  refine ⟨h.lit ha hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hbnd (x : V × Coord K) := (h.legal x.1).chart.light x.2
    simpa only [zero_add] using (h.chart.light.hol (v, a)).price_sub_disc
      (fun x _ => Price.one.of_le (hbnd x).1 (hbnd x).2) hb mem_disc_self hp
  · exact ((h.chart.pos.hol (v, a)).price_sub_of_difZ
      (fun x hx _ hv => h.chart.dif_pos (bright_pos (h.lit ha hx)) hv)
      hb mem_disc_self hp).mono (by linarith only)
  · exact ((h.theta.hol (v, a.1)).price_sub_of_difZ
      (fun _ hx _ hv => (h.rates_disc ha hx).theta hv) hy mem_disc_self hq).mono
      (by linarith only)
  · exact ((h.knit.hol (v, a.1)).price_sub_of_difZ
      (fun _ hx _ hv => (h.rates_disc ha hx).knit hv) hy mem_disc_self hq).mono
      (by linarith only)
  · exact ((h.fine.hol (v, a.1)).price_sub_of_difZ
      (fun _ hx _ hv => (h.rates_disc ha hx).fine hv) hy mem_disc_self hq).mono
      (by linarith only)
  · intro z
    have hz : (z, v', a'.1) ∈ disc r.b (z, v, a.1) := pair_mem mem_disc_self hy
    have hzq : Price p ((z, v', a'.1) - (z, v, a.1)) :=
      (show Price p (z - z) by rw [sub_self]; exact .zero).pair hq
    exact (((iso h.valid h.u).hol (z, v, a.1)).price_sub_of_difZ
      (fun _ hx _ hv => (h.rates_disc ha (snd_mem hx)).u _ hv)
      hz mem_disc_self hzq).mono (by linarith only)

lemma page [TransferTheory] [FilterTheory] (v) : Page r (g v) (f v) where
  valid := h.valid
  nominal := h.nominal v
  metric_reg := snap v h.metric_reg
  metric_inv_reg := snap v h.metric_inv_reg
  smooth := h.smooth v
  motion {a a' p} ha hb hp :=
    h.motion ha (pair_mem mem_disc_self hb)
      ((show Price p (v - v) by rw [sub_self]; exact .zero).pair hp)
  __ := h.legal v

end Book

lemma period {A : Type} {f : K → A} (h : PeriodicZ f) {z w : K}
    (e : IntK (z - w)) : f z = f w := by
  simpa only [add_sub_cancel] using h w _ (cartInt_k.mpr e)

lemma price_undrift {f : Wing K} {g} (h : f.Legal r g) (z a) :
    Price 0 (f.undrift z a) := by
  have send (k) (e : IntK k) : f.send k a = k := by
    have h0 := h.diagram.send_zero a
    rw [Wing.send, zero_add] at h0
    rw [Wing.send, period h.periods.drift (w := 0) (by simpa), h0, add_zero]
  obtain ⟨k, ek, el, er⟩ := IntK.exists_floor z
  have lo : k ≤ f.recv z a := (h.diagram.mono a).le_iff_le.mp (by
    rwa [send k ek, h.diagram.send_recv])
  have hi : f.recv z a ≤ k + 1 := (h.diagram.mono a).le_iff_le.mp (by
    rw [h.diagram.send_recv, send _ (ek.add .one)]
    exact er.le)
  unfold recv at lo hi
  apply Price.one.of_abs_le
  rw [abs_one, abs_le]
  constructor
  · linarith only [er, lo]
  · linarith only [el, hi]

/-! ### Picking a location -/

lemma lit_back {g} {f : Wing K} (h : f.Legal r g) {x j}
    (hp : Bright (f.chart.pad x)) (hs : 0 < f.chart.share j x) :
    f.Lit (f.chart.back j x) := by
  rw [Lit, h.chart.light_back (bright_pos hp) hs]
  exact hp

namespace Book
variable {g : (ρ → K) → K4 → M4} {f : (ρ → K) → Wing K} (h : Book r g f)
include h

variable [Finite ρ] [ArcTheory]
variable {v v' : ρ → K} {a a' : Coord K} {clk clk' : K} {p : ℝ}

lemma leaf_lip (e) (ha : (f v).Lit a) (hp : 0 ≤ p)
    (hc : clk' ∈ disc (10 * r.b + p) clk)
    (hb : (v', a') ∈ disc (r.pitch + 9 * r.b + p) (v, a)) :
    (f v').leaf e clk' a'.1 ∈ disc (8 * r.b + p) ((f v).leaf e clk a.1) := by
  have hn := b_nonneg h.valid
  rw [mem_disc, leaf, leaf, add_sub_add_comm, ← mul_sub]
  apply High.add
  · obtain ⟨q, hq, hb'⟩ := mem_disc.mp hb
    exact (h.motion ha (disc_anti (by linarith only [hn, hp, h.valid.lt_pitch]) hb)
      hb').theta.high (by linarith only [hq])
  · have hs : Price 0 (sign e : K) := by
      cases e
      · exact Price.one
      · exact Price.one.neg
    exact (hs.mul_high (mem_disc.mp hc)).mono (by linarith only [hn])

lemma read_lip (e) (ha : (f v).Lit a) (hp : 0 ≤ p)
    (hc : clk' ∈ disc (10 * r.b + p) clk)
    (hb : (v', a') ∈ disc (r.pitch + 9 * r.b + p) (v, a)) :
    (f v').read e clk' a' ∈ disc (7 * r.b + p) ((f v).read e clk a) := by
  let z := (f v).leaf e clk a.1
  let z' := (f v').leaf e clk' a'.1
  change (f v').recv z' a' ∈ disc _ ((f v).recv z a)
  have hn := b_nonneg h.valid
  have hz := h.leaf_lip e ha hp hc hb
  have hm : (z', v', a') ∈ disc (8 * r.b + p) (z, v, a) :=
    pair_mem hz (disc_anti (by linarith only [hn, h.valid.lt_pitch]) hb)
  rw [mem_disc, Wing.recv, Wing.recv, add_sub_add_comm]
  apply High.add ((mem_disc.mp hz).mono (by linarith only [hn]))
  exact (((iso h.valid h.undrift).hol (z, v, a)).high_sub_disc
    (fun _ _ => price_undrift (h.legal _) _ _)
    (disc_anti (by linarith only [hn, hp]) hm) mem_disc_self (mem_disc.mp hm)).mono
    (by linarith only)

lemma leave_lip {z z'} (hp : 0 ≤ p) (hz : z' ∈ disc (7 * r.b + p) z)
    (hb : (v', a') ∈ disc (r.pitch + 9 * r.b + p) (v, a)) :
    (f v').leave z' a' ∈ disc (r.pitch + p) ((f v).leave z a) := by
  have hn := b_nonneg h.valid
  have hm : (z', v', a') ∈ disc (7 * r.b + p) (z, v, a) :=
    pair_mem hz (disc_anti (by linarith only [hn, h.valid.lt_pitch]) hb)
  rw [mem_disc, Wing.leave, Wing.leave, add_sub_add_comm]
  apply High.add ((mem_disc.mp hb).snd.mono (by linarith only [hn]))
  exact (((iso h.valid h.unskew).hol (z, v, a)).high_sub_disc
    (fun _ _ => (h.legal _).diagram.unskew _ _)
    (disc_anti (by linarith only [hn, hp]) hm) mem_disc_self (mem_disc.mp hm)).mono
    (by linarith only [hn])

variable {x x' : K4} {j : Branch}

lemma back_lip (hb : Bright ((f v).chart.pad x))
    (hs : Bright ((f v).chart.share j x)) (hp : 0 ≤ p)
    (hx : (v', x') ∈ disc (r.pitch + 10 * r.b + p) (v, x)) :
    (v', (f v').chart.back j x') ∈ disc (r.pitch + 9 * r.b + p) (v, (f v).chart.back j x) := by
  have pad {y} (hy : y ∈ disc r.b (v, x)) := bright_disc
    (h.chart.pad.hol _) (fun _ => (h.legal _).chart.pad _) hb hy
  have share {y} (hy : y ∈ disc r.b (v, x)) := bright_disc
    ((h.chart.share j).hol _) (fun _ => (h.legal _).chart.share _ _) hs hy
  have hn := b_nonneg h.valid
  refine pair_mem (disc_anti (by linarith only [hn]) (fst_mem hx)) ?_
  exact (((h.chart.back j).hol (v, x)).high_sub_of_difZ
    (fun _ hy _ hu => h.chart.dif_back (bright_pos (pad hy)) (bright_pos (share hy)) hu)
    (disc_anti (by linarith only [hn, hp, h.valid.lt_pitch]) hx)
    mem_disc_self (mem_disc.mp hx)).mono (by linarith only)

lemma pick_lip (hb : Bright ((f v).chart.pad x))
    (hs : Bright ((f v).chart.share j x)) (e) (hp : 0 ≤ p)
    (hc : clk' ∈ disc (10 * r.b + p) clk)
    (hx : (v', x') ∈ disc (r.pitch + 10 * r.b + p) (v, x)) :
    ((f v').pick e clk' j x').1 ∈ disc (r.b + p) ((f v).pick e clk j x).1 ∧
    ((f v').pick e clk' j x').2 ∈ disc (r.pitch + p) ((f v).pick e clk j x).2 := by
  have ha := h.back_lip hb hs hp hx
  have hz := h.read_lip e (lit_back (h.legal v) hb (bright_pos hs)) hp hc ha
  exact ⟨disc_anti (by linarith only [b_nonneg h.valid]) hz, h.leave_lip hp hz ha⟩

lemma pick_hol (hb : Bright ((f v).chart.pad x))
    (hs : Bright ((f v).chart.share j x)) (e clk) :
    Hol (fun u : K × V × K4 => (f u.2.1).pick e u.1 j u.2.2)
      (disc (10 * r.b) clk ×ˢ disc (r.pitch + 10 * r.b) (v, x)) := by
  let D := disc (10 * r.b) clk ×ˢ disc (r.pitch + 10 * r.b) (v, x)
  let A (u : K × V × K4) := (u.2.1, (f u.2.1).chart.back j u.2.2)
  let B (u : K × V × K4) := (f u.2.1).leaf e u.1 (A u).2.1
  let R (u : K × V × K4) := (f u.2.1).read e u.1 (A u).2
  let u₀ := (clk, v, x)
  have hn := b_nonneg h.valid
  have lit := lit_back (h.legal v) hb (bright_pos hs)
  have c {u} (hu : u ∈ D) : u.1 ∈ disc (10 * r.b + 0) clk := by
    rw [add_zero]; exact hu.1
  have a {u} (hu : u ∈ D) :
      A u ∈ disc (r.pitch + 9 * r.b + 0) (A u₀) :=
    h.back_lip hb hs le_rfl (by rw [add_zero]; exact hu.2)
  have a' {u} (hu : u ∈ D) : A u ∈ disc r.b (A u₀) :=
    disc_anti (by linarith only [hn, h.valid.lt_pitch]) (a hu)
  have b {u} (hu : u ∈ D) : B u ∈ disc r.offset (B u₀) :=
    disc_anti (by linarith only [hn, h.valid.offset_le]) (h.leaf_lip e lit le_rfl (c hu) (a hu))
  have z {u} (hu : u ∈ D) : R u ∈ disc r.offset (R u₀) :=
    disc_anti (by linarith only [hn, h.valid.offset_le]) (h.read_lip e lit le_rfl (c hu) (a hu))
  have hA : Hol A D := Hol.id.snd.fst.pair
    (((h.chart.back j).hol (v, x)).comp (f := Prod.snd) Hol.id.snd
      (fun _ hu => disc_anti (by linarith only [hn, h.valid.lt_pitch]) hu.2))
  have hB : Hol B D :=
    ((h.theta.hol (v, (A u₀).2.1)).comp
      (f := fun u => ((A u).1, (A u).2.1)) (hA.fst.pair hA.snd.fst)
      (fun _ hu => pair_mem (fst_mem (a' hu)) (fst_mem (snd_mem (a' hu))))).add
      ((Hol.const _).mul Hol.id.fst)
  have hR : Hol R D := (h.recv.hol (B u₀) (A u₀)).comp
    (f := fun u => (B u, A u)) (hB.pair hA)
    (fun _ hu => ⟨b hu, a' hu⟩)
  exact hR.pair ((h.leave.hol (R u₀) (A u₀)).comp
    (f := fun u => (R u, A u)) (hR.pair hA)
    (fun _ hu => ⟨z hu, a' hu⟩))

lemma pickup (hb : Bright ((f v).chart.pad x))
    (hs : Bright ((f v).chart.share j x)) (e clk) :
    (f v).PickUp r e clk j x where
  hol := (h.pick_hol hb hs e clk).comp
    (f := fun u : K × K4 => (u.1, v, u.2))
    (Hol.id.fst.pair ((Hol.const v).pair Hol.id.snd))
    (fun _ hu => ⟨hu.1, pair_mem mem_disc_self hu.2⟩)
  lip hp hc hx := h.pick_lip hb hs e hp hc (pair_mem mem_disc_self hx)

end Book

/-! ### Deck shifts -/

open Filter

section
variable {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

lemma small_smul (b : ℝ) (d : A) :
    ∀ᶠ t : K in nhdsZ 0, High b (t • d) := by
  simpa only [zero_add, sub_zero] using (limZ_line 0 d).high b

lemma dif_translate [ArcTheory] {f : A → B} (h : ∀ x, HolAt f x) {x y : A} {b : ℝ}
    {u v : B} (e : ∀ a, High b a → f (x + a) - u = f (y + a) - v) (d : A) :
    difZ f x d = difZ f y d := by
  have hd : difZ (fun p => f p - u) x d = difZ (fun p => f p - v) y d :=
    difZ_congr_line ((small_smul b d).mono fun _ ht => e _ ht)
  rwa [(h x).difZ_sub (.const _), (h y).difZ_sub (.const _), difZ_const,
    difZ_const, sub_zero, sub_zero] at hd
end

lemma holAt {A B R S : Type} [Sub A] [Prices A] [Arcs A] [Arcs B] [Reps A R] [Reps B S]
    {p : ℝ} {f : A → B} (h : UniformZ p f) (x) : HolAt f x :=
  ⟨p, h.hol x⟩

namespace Page
variable {g : K4 → M4} {f : Wing K} (h : Page r g f)
include h

variable {a c : Coord K} {z w : K}

lemma lit_disc (ha : f.Lit a) (hc : c ∈ disc r.b a) : f.Lit c :=
  (h.motion ha hc (mem_disc.mp hc).price).lit

lemma lit_iff (hc : c ∈ disc r.b a) : f.Lit c ↔ f.Lit a :=
  ⟨(h.lit_disc · (mem_disc.mp hc).sub_symm), (h.lit_disc · hc)⟩

lemma skew (z a) : High r.b (f.skew z a) :=
  (h.diagram.skew z a).high (skew_high h.valid)

lemma unskew (z a) : High r.b (f.unskew z a) :=
  (h.diagram.unskew z a).high (skew_high h.valid)

lemma enter_mem (z a) : f.enter z a ∈ disc r.b a := add_mem_disc (h.skew z a)

lemma lit_enter (z a) : f.Lit (f.enter z a) ↔ f.Lit a := h.lit_iff (h.enter_mem z a)

lemma lit_leave (z a) : f.Lit (f.leave z a) ↔ f.Lit a :=
  h.lit_iff (add_mem_disc (h.unskew z a))

lemma pad_eq (ha : f.Lit a) (z) :
    f.chart.pad (f.hit z a) = f.chart.light (f.enter z a) :=
  h.chart.pad_at (bright_pos ((h.lit_enter z a).mpr ha))

lemma bright_pad (ha : f.Lit a) (z) : Bright (f.chart.pad (f.hit z a)) := by
  rw [h.pad_eq ha]
  exact (h.lit_enter z a).mpr ha

lemma skew_motion (ha : f.Lit a) (z) :
    Motion r f a f (f.enter z a) (r.pitch - r.b) :=
  h.motion ha (h.enter_mem z a) (by rw [enter, add_sub_cancel_left]; exact h.diagram.skew _ _)

lemma canvas_pad (ha : 0 < f.canvas a) (z) :
    High 0 (f.chart.pad (f.hit z a) - 1) := by
  have e := h.aperture.light ha
  have hb : f.Lit a := ⟨1, one_pos, by rw [map_one, e]⟩
  rw [h.pad_eq hb, ← e]
  exact (h.skew_motion hb z).light.high (sub_pos.mpr (skew_high h.valid))

lemma deck_of (m : f.Mate a c) : f.Deck r a c := h.deck m.left m.same

lemma shift (m : f.Mate a c) {x} (hx : High r.b x) : f.Mate (a + x) (c + x) :=
  ⟨h.lit_disc m.left (add_mem_disc hx), h.lit_disc m.right (add_mem_disc hx),
    (h.deck_of m).shift hx⟩

lemma along (m : f.Mate a c) {s} (hs : f.Lit (a.1, s)) : f.Mate (a.1, s) (c.1, s) := by
  have hs' : f.Lit (c.1, s) := by rwa [Lit, ← h.chart.deck_light m.same]
  exact ⟨hs, hs', bright_pos hs, bright_pos hs', h.chart.deck_pos m.same (bright_pos hs)⟩

lemma enter_pair (m : f.Mate a c) (e : IntK (z - w)) :
    f.Mate (f.enter z a) (f.enter w c) := by
  rw [enter, enter, period h.periods.skew e, (h.deck_of m).skew]
  exact h.shift m (h.skew ..)

lemma leave_pair (m : f.Mate a c) (e : IntK (z - w)) :
    f.Mate (f.leave z a) (f.leave w c) := by
  rw [leave, leave, period h.periods.unskew e, (h.deck_of m).unskew]
  exact h.shift m (h.unskew ..)

lemma leaf_pair (m : f.Mate a c) (i t) :
    IntK (f.leaf i t a.1 - f.leaf i t c.1) := by
  rw [leaf, leaf, add_sub_add_right_eq_sub]
  exact (h.deck_of m).theta

lemma read_pair (m : f.Mate a c) (i t) :
    IntK (f.read i t a - f.read i t c) := by
  have e := h.leaf_pair m i t
  change IntK (f.recv (f.leaf i t a.1) a - f.recv (f.leaf i t c.1) c)
  rwa [recv, recv, period h.periods.undrift e, (h.deck_of m).undrift, add_sub_add_right_eq_sub]

lemma hinge_dif (m : f.Mate a c) (d) : difZ f.hinge a d = difZ f.hinge c d :=
  difZ_congr_line ((small_smul r.b d).mono fun _ ht => (h.deck_of (h.shift m ht)).hinge)

lemma along_slope (m : f.Mate a c) {y} (hy : f.Lit (f.warp.unbend (a.1, y))) :
    f.Mate (f.warp.unbend (a.1, y)) (f.warp.unbend (c.1, y)) := by
  let s := f.warp.aff (a.1, y)
  have n := h.along m (s := s) hy
  have e : f.warp.slope (c.1, s) = y := by
    rw [← h.warp.deck_slope n.same]; exact h.warp.slope_aff ..
  change f.Mate (a.1, s) (c.1, f.warp.aff (c.1, y))
  rw [← e, h.warp.aff_slope]
  exact n

section
variable [ArcTheory]

lemma stretch (m : f.Mate a c) :
    difZ f.warp.aff (f.warp.bend a) (0, 1) = difZ f.warp.aff (f.warp.bend c) (0, 1) := by
  apply difZ_congr_line
  let y := f.warp.slope a
  have hol := holAt h.smooth.warp_aff (a.1, y)
  obtain ⟨p, hp⟩ := hol.contAtZ r.b
  filter_upwards [small_smul p ((0, 1) : Coord K)] with t ht
  have ht' := hp (add_mem_disc ht)
  have center : f.warp.aff (a.1, y) = a.2 := h.warp.aff_slope a.1 a.2
  simp only [center, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] at ht'
  have ha : f.Lit (f.warp.unbend (a.1, y + t • (1 : K))) :=
    h.lit_disc m.left (pair_mem mem_disc_self ht')
  rw [Warp.bend, Warp.bend, ← h.warp.deck_slope m.same]
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  exact h.chart.deck_snd (h.along_slope m ha).same

lemma mesh_pair (m : f.Mate a c) : f.mesh a.1 = f.mesh c.1 := by
  have e := dif_translate (holAt h.smooth.knit)
    (fun _ => (h.deck_of m).knit_shift)
  unfold mesh
  rw [funext e]

lemma dir_pair (m : f.Mate a c) : f.direction a = f.direction c := by
  have e := dif_translate (holAt h.smooth.theta)
    (fun _ => (h.deck_of m).theta_shift)
  unfold direction
  rw [funext e]

lemma jac_pair (m : f.Mate a c) (e : IntK (z - w)) : f.jac z a = f.jac w c := by
  have d (u : K × Coord K) :
      difZ (fun v => f.hit v.1 v.2) (z, a) u = difZ (fun v => f.hit v.1 v.2) (w, c) u := by
    apply difZ_congr_line
    filter_upwards [small_smul r.b u] with t ht
    have e' : IntK ((z + (t • u).1) - (w + (t • u).1)) := by rwa [add_sub_add_right_eq_sub]
    exact (h.enter_pair (h.shift m ht.snd) e').same.pos
  unfold jac
  rw [h.dir_pair m, funext d]

end

lemma u_coord (z a) :
    Hol (fun x : K × Coord K => f.u x.1 x.2.1) (disc r.offset z ×ˢ disc r.b a) :=
  (h.smooth.u.hol z a.1).comp (f := fun x : K × Coord K => (x.1, x.2.1))
    (Hol.id.fst.pair Hol.id.snd.fst) (fun _ hx => ⟨hx.1, fst_mem hx.2⟩)

lemma u_coord_at (x) : HolAt (fun x : K × Coord K => f.u x.1 x.2.1) x :=
  (h.u_coord x.1 x.2).atZ ((NearZ.disc ..).prod (.disc ..))

section
variable [ArcTheory]

lemma opt_pair (m : f.Mate a c) (e : IntK (z - w)) : f.opt z a = f.opt w c := by
  unfold opt
  rw [h.dir_pair m]
  funext i
  refine dif_translate h.u_coord_at (b := r.b) (u := f.u 0 a.1) (v := f.u 0 c.1) ?_ _
  intro u hu
  have e' : IntK ((z + u.1) - (w + u.1)) := by rwa [add_sub_add_right_eq_sub]
  change f.u (z + u.1) _ - _ = _
  rw [period h.periods.u e']
  exact (h.deck_of m).u_shift hu.snd.fst _

lemma twins (m : f.Mate a c) : f.Twins r a c where
  mate_shift := h.shift m
  along := h.along m
  snd := h.chart.deck_snd m.same
  slope := h.warp.deck_slope m.same
  stretch := h.stretch m
  hinge_dif := h.hinge_dif m _
  along_slope := h.along_slope m
  mesh := h.mesh_pair m
  leaf := h.leaf_pair m
  read := h.read_pair m
  hit e := (h.enter_pair m e).same.pos
  enter := h.enter_pair m
  leave := h.leave_pair m
  jac := h.jac_pair m
  opt := h.opt_pair m
  frame _ {_ _} e := by unfold frame adapt; rw [h.jac_pair m e, h.opt_pair m e]
  __ := h.deck_of m

end

/-! ### Placements -/

variable {e : Bool} {clk : K} {x : K4}

/-- Leaf equation in core coordinates. -/
lemma leaf_core (ha : f.Lit a) :
    f.leaf e clk (f.leave z a).1 = z ↔ f.send z a = f.leaf e clk a.1 := by
  rw [leaf, send, leaf, h.diagram.drift ha]
  constructor <;> intro he <;> linear_combination -he

lemma send_place (hp : f.Places e clk x z a) :
    f.send z (f.enter z a) = f.leaf e clk (f.enter z a).1 :=
  (h.leaf_core ((h.lit_enter z a).mpr hp.lit)).mp (by rw [h.diagram.leave_enter, hp.leaf])

lemma read_place (hp : f.Places e clk x z a) :
    f.read e clk (f.enter z a) = z := by
  change f.recv (f.leaf _ _ _) _ = _
  rw [← h.send_place hp, h.diagram.recv_send]

lemma pick {j} (hb : Bright (f.chart.pad x)) (hs : 0 < f.chart.share j x) (e clk) :
    f.Places e clk x (f.pick e clk j x).1 (f.pick e clk j x).2 := by
  let b := f.chart.back j x
  let u := f.read e clk b
  have hl : f.Lit b := lit_back h.toLegal hb hs
  change f.Places e clk x u (f.leave u b)
  refine ⟨(h.lit_leave ..).mpr hl, (h.leaf_core hl).mpr (h.diagram.send_recv ..), ?_⟩
  rw [hit, h.diagram.enter_leave]
  exact h.chart.pos_back (bright_pos hb) hs

lemma mate (hz : f.Places e clk x z a) (hw : f.Places e clk x w c) :
    f.Mate a c ∧ IntK (z - w) := by
  have ha := (h.lit_enter z a).mpr hz.lit
  have hc := (h.lit_enter w c).mpr hw.lit
  have m : f.Mate (f.enter z a) (f.enter w c) :=
    ⟨ha, hc, bright_pos ha, bright_pos hc, hz.hit.trans hw.hit.symm⟩
  have i := h.read_pair m e clk
  rw [h.read_place hz, h.read_place hw] at i
  have n := h.leave_pair m i
  rw [h.diagram.leave_enter, h.diagram.leave_enter] at n
  exact ⟨n, i⟩

/-! #### Offset change of optical field -/

lemma u_motion [IntegrationTheory] [ArcTheory] (ha : f.Lit a)
    {p : ℝ} (hp : Price p (w - z)) :
    Price (p + r.pitch - r.b) (f.u w a.1 - f.u z a.1) := by
  let F (t) := f.u t a.1
  have hf : Lifts F :=
    h.smooth.u.lifts.comp (f := fun t : K => (t, a.1))
      (LiftsOn.id.pair (.const _)) (Set.mapsTo_univ ..)
  have hh (t) : HolAt F t := ⟨r.offset, (h.smooth.u.hol t a.1).comp
    (f := fun y : K => (y, a.1)) (Hol.id.pair (.const _))
    (fun _ hy => ⟨hy, mem_disc_self⟩)⟩
  have key {u v} (hu : u < v) (hq : Price p (v - u)) :
      Price (p + r.pitch - r.b) (F v - F u) := by
    obtain ⟨t, _, ht⟩ := mean_valueZ hu (hf.mono (Set.subset_univ _))
      (fun _ _ => (hh _).hasDifZ 1)
    rw [ht]
    exact ((h.dif_offset ha t).mul hq).mono (by linarith only)
  rcases lt_trichotomy z w with he|he|he
  · exact key he hp
  · rw [he, sub_self]; exact Price.zero
  · exact (key he hp.sub_symm).sub_symm

end Page

/-! ### Wing separation

At a tiled placement with positive port offset, the phase of the shifted
tile character is small, nonzero, with sign distinguishing the wing.
The untiled separation is simpler, by disjoint pads.
-/

section
variable {g : K4 → M4} {s : Stave K}
  {e e' : Bool} {clk : K} {x : K4} {z z' : K} {a a' : Coord K}

lemma angle {m : Mast} (hm : m.Legal r s) (ht : r.tiled = true)
    (h : Page r g (s.wing e)) (p : (s.wing e).Places e clk x z a)
    (hz : z ∈ r.positive) :
    ∃ u ∈ Set.Ioc (0 : K) (1 / 4), KC.wave (sign e * u) = m.tile 1 x * KC.wave clk := by
  rw [Gear.positive, ite_eq_left ht] at hz
  obtain ⟨k, hk, hk'⟩ := hz
  let f := s.wing e
  let b := f.enter z a
  let u := f.send (z - k) b
  have hb : f.Lit b := (h.lit_enter z a).mpr p.lit
  have hu : 0 < u := by
    rw [← h.diagram.send_zero b]
    exact h.diagram.mono _ hk'.1
  refine ⟨u, ⟨hu, ((h.diagram.mono b).monotone hk'.2).trans (h.diagram.send_port hb)⟩, ?_⟩
  have e1 : u = (s.wing e).send z b - k := by
    have eq : IntK ((z - k) - z) := by rw [sub_right_comm, sub_self, zero_sub]; exact hk.neg
    dsimp only [u, f, send]
    rw [period h.periods.drift eq]
    abel
  have tile := hm.tile e ht hb (k := 1)
    ⟨.one, Price.one.mono (neg_nonpos.mpr h.valid.cap_nonneg)⟩
  have ex : (s.wing e).chart.pos b = x := p.hit
  rw [ex, one_mul] at tile
  rw [tile, ← KC.wave_add, KC.wave_eq_wave_iff, e1]
  have e2 : (s.wing e).send z b = _ := h.send_place p
  change _ = (s.wing e).leaf e clk b.1 at e2
  rw [e2, leaf]
  cases e
  · simp only [sign]; ring_nf; exact hk.neg
  · simp only [sign]; ring_nf; exact hk

lemma separate (h : s.Legal r g) (hp : ∀ e, Page r g (s.wing e))
    (mast : r.tiled = true → ∃ m : Mast, m.Legal r s)
    (p : (s.wing e).Places e clk x z a) (p' : (s.wing e').Places e' clk x z' a')
    (hz : z ∈ r.positive) (hz' : z' ∈ r.positive) :
    e = e' := by
  cases ht : r.tiled
  · have b := (hp e).bright_pad p.lit z
    have b' := (hp e').bright_pad p'.lit z'
    rw [p.hit] at b
    rw [p'.hit] at b'
    cases e <;> cases e'
    · rfl
    · exact (h.disjoint ht b b').elim
    · exact (h.disjoint ht b' b).elim
    · rfl
  obtain ⟨m, hm⟩ := mast ht
  obtain ⟨u, hu, eu⟩ := angle hm ht (hp e) p hz
  obtain ⟨v, hv, ev⟩ := angle hm ht (hp e') p' hz'
  have he := KC.wave_eq_wave_iff.mp (eu.trans ev.symm)
  have hne (hs : IntK (u + v)) : False := by
    have := IntK.add_one_le .zero hs (add_pos hu.1 hv.1)
    linarith only [hu.2, hv.2, this]
  cases e <;> cases e'
  · rfl
  · exact (hne (by simpa [sign] using he)).elim
  · exact (hne (by simpa [sign, add_comm] using he.neg)).elim
  · rfl

end

end Factory
end

/-! ## Pose -/

section
namespace Factory

open DSL ZoomCalc Wing

variable [Zoom] {ρ : Type}
local notation "V" => (ρ → K)
variable {r : Gear}

open scoped Matrix

/-! ### Algebra of a dyad

From an orthonormal dyad one gets positivity of the screen determinant.
Two-sided bounds on screen metric give bounds on dyad and the inverse,
so testing large covectors costs little.
-/

structure Dyad (η : ℝ) (G P : Wing.M2) : Prop where
  nonneg : 0 ≤ η
  price : Price (-η) G
  inv_price : Price (-η) G⁻¹
  orth : Pᵀ * G * P = 1

namespace Dyad

variable {η : ℝ} {G P : Wing.M2}

lemma entry_price (x : Fin 2 → K) {p} (h : Price p (x ⬝ᵥ x)) :
    Price (p / 2) x := by
  intro i
  have hh : Price p (x i ^ 2) :=
    h.of_le (sq_nonneg _) (by
      rw [sq]
      exact Finset.single_le_sum (f := fun j => x j * x j)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
  simpa only [K.sqrt_sq_eq_abs, price_abs_iff] using hh.sqrt

lemma matrix_price {p} (h : Price p (P * Pᵀ)) : Price (p / 2) P :=
  fun i => entry_price (P i) (h.entry i i)

variable (h : Dyad η G P)
include h

lemma det_identity : G.det * P.det ^ 2 = 1 := by
  have e := congrArg Matrix.det h.orth
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at e
  rw [← e]
  ring

lemma det_pos : 0 < G.det :=
  pos_of_mul_pos_left (show 0 < G.det * P.det ^ 2 by rw [h.det_identity]; exact one_pos)
    (sq_nonneg _)

lemma det_low : Low (2 * η) G.det := by
  have hu := h.inv_price.detZ
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Fintype.card_fin] at hu
  have hu' := hu.inv (inv_ne_zero h.det_pos.ne')
  rwa [inv_inv, Nat.cast_ofNat, mul_neg, neg_neg] at hu'

lemma inv_eq : G⁻¹ = P * Pᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [← mul_assoc, mul_eq_one_comm, ← mul_assoc, h.orth]

lemma pol : Price (-η) P :=
  (matrix_price (h.inv_eq ▸ h.inv_price)).mono (by rarith [h.nonneg])

lemma quad_eq (t : Fin 2 → K) :
    t ⬝ᵥ G⁻¹ *ᵥ t = (Pᵀ *ᵥ t) ⬝ᵥ (Pᵀ *ᵥ t) := by
  rw [h.inv_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

lemma cancel (t) : (Pᵀ)⁻¹ *ᵥ (Pᵀ *ᵥ t) = t := by
  have e : (Pᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]
    intro h0
    simpa [h0] using h.det_identity
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ e.isUnit, Matrix.one_mulVec]

lemma quad_pos (t) (ht : t ≠ 0) : 0 < (t ⬝ᵥ G⁻¹ *ᵥ t) := by
  have hh : Pᵀ *ᵥ t ≠ 0 := by
    intro he
    apply ht
    rw [← h.cancel t, he, Matrix.mulVec_zero]
  rw [h.quad_eq]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hh
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

lemma quad_low {p t} (i) (ht : Low p (t i)) :
    Low (2 * p + η) (t ⬝ᵥ G⁻¹ *ᵥ t) := by
  have hP : Price (-η / 2) (Pᵀ)⁻¹ := by
    apply matrix_price
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, ← Matrix.mul_inv_rev,
      ← h.inv_eq, Matrix.nonsing_inv_nonsing_inv _ h.det_pos.ne'.isUnit]
    exact h.price
  rw [h.quad_eq]
  rintro ⟨q, hq, hx⟩
  have hb := hP.mulVec (entry_price _ hx)
  rw [h.cancel] at hb
  exact ht ((hb.apply i).high (by rarith [hq]))

end Dyad

/-! ### Some variation estimates -/

lemma positive_stable {p} {x y : K} (hx : Low p x) (hx' : 0 < x) (hy : High p (y - x)) :
    Low p y ∧ 0 < y := by
  refine ⟨by simpa only [add_sub_cancel] using hx.add hy, ?_⟩
  have e := hy.abs_lt hx
  rw [abs_of_pos hx', abs_lt] at e
  linarith only [e.left]

lemma price_sqrt {p q} {x y : K} (hx : 0 < x) (hy : 0 ≤ y) (hl : Low q x)
    (hd : Price p (y - x)) :
    Price (p - q / 2) (y.sqrt - x.sqrt) := by
  have hl' : Low (q / 2) (y.sqrt + x.sqrt) := by
    apply (hl.sqrt hx.le).of_abs_le
    rw [abs_of_nonneg x.sqrt_nonneg]
    exact (le_add_of_nonneg_left y.sqrt_nonneg).trans (le_abs_self _)
  have e : y.sqrt - x.sqrt = (y - x) / (y.sqrt + x.sqrt) := by
    rw [eq_div_iff hl'.ne_zero, mul_comm, ← sq_sub_sq, K.sq_sqrt hx.le, K.sq_sqrt hy]
  rw [e]
  exact hd.div hl'

section
variable {n : Type} [Fintype n] {p q : ℝ} {X Y : Matrix n n K}

lemma price_mul_diff {A B : Matrix n n K} {v w t}
    (hx : Price p X) (hb : Price q B) (hy : Price v (Y - X)) (ha : Price w (B - A))
    (h : t ≤ v + q) (k : t ≤ p + w) :
    Price t (Y * B - X * A) := by
  have h₁ := hy.matMul hb
  have h₂ := hx.matMul ha
  rw [sub_mul] at h₁
  rw [mul_sub] at h₂
  exact (h₁.mono h).sub_trans (h₂.mono k)

variable [DecidableEq n]

lemma price_inv_diff (hx : Price q X⁻¹) (hy : Price q Y⁻¹)
    (hxd : X.det ≠ 0) (hyd : Y.det ≠ 0) (hd : Price p (Y - X)) :
    Price (q + p + q) (Y⁻¹-X⁻¹) := by
  have i := (hy.matMul hd.sub_symm).matMul hx
  rwa [mul_sub, Matrix.nonsing_inv_mul _ hyd.isUnit, sub_mul, one_mul,
    Matrix.mul_nonsing_inv_cancel_right _ _ hxd.isUnit] at i

lemma price_det_diff [ArcTheory] (hx : Price q X) (hd : Price p (Y - X)) (h : q < p) :
    Price (Fintype.card n * q + p - q) (Y.det - X.det) := by
  have hb A (hA : A ∈ disc q X) : Price q A := by
    simpa only [add_sub_cancel] using hx.add (mem_disc.mp hA).price
  exact Hol.id.detZ.price_sub_disc (fun A hA => (hb A hA).detZ)
    (hd.high h) mem_disc_self hd

end

/-! ### Periodic return to portal -/

lemma zero_band (hv : r.Valid) : (0 : K) ∈ r.band (-1) 1 := by
  unfold Gear.band
  split
  · exact ⟨0, .zero, by simpa using hv.port_pos.le⟩
  · trivial

lemma band_period {z} (hz : z ∈ r.band (-1) 1) :
    ∃ w ∈ r.portal, IntK (z - w) := by
  unfold Gear.portal
  split
  next ht =>
    rw [Gear.band, ite_eq_left ht] at hz
    obtain ⟨k, hk, hz⟩ := hz
    exact ⟨z - k, by simpa only [neg_one_mul, one_mul] using hz, by simpa⟩
  · exact ⟨z, trivial, by rw [sub_self]; exact .zero⟩

lemma dif_period {B : Type} [AddCommGroup B] [SMul K B] [Prices B] [PriceGroup B]
    {F : K × Coord K → B}
    (h : ∀ {z w}, IntK (z - w) → ∀ a, F (z, a) = F (w, a)) {z w}
    (e : IntK (z - w)) (a d) : difZ F (z, a) d = difZ F (w, a) d := by
  apply dif_line
  intro t
  have e' : IntK (z + (t • d).1 - (w + (t • d).1)) := by rwa [add_sub_add_right_eq_sub]
  exact h e' (a + (t • d).2)

namespace Page
variable {g : K4 → M4} {f : Wing K} (h : Page r g f)
include h

lemma hit_period {z w} (e : IntK (z - w)) (a) : f.hit z a = f.hit w a := by
  unfold hit enter
  rw [period h.periods.skew e]

lemma jac_period {z w} (e : IntK (z - w)) (a) : f.jac z a = f.jac w a := by
  have d := dif_period (F := fun x => f.hit x.1 x.2) (fun e => h.hit_period e) e a
  unfold jac
  rw [funext d]

lemma opt_period {z w} (e : IntK (z - w)) (a) : f.opt z a = f.opt w a := by
  have d := dif_period (F := fun x => f.u x.1 x.2.1)
    (fun e a => congrFun (period h.periods.u e) a.1) e a
  unfold opt
  rw [funext d]

lemma pose_band {z a} (hz : z ∈ r.band (-1) 1) (ha : f.Lit a) :
    f.Pose r g z a := by
  obtain ⟨w, hw, e⟩ := band_period hz
  have em (a) : f.metric g 0 z a = f.metric g 0 w a := by
    unfold metric frame adapt
    rw [h.hit_period e, h.jac_period e, h.opt_period e]
  have es : f.screen g 0 z = f.screen g 0 w := by
    unfold screen
    rw [funext em]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h.pose hw ha
  constructor <;>
    simp only [h.jac_period e, h.opt_period e, em, es,
      period h.periods.w e, period h.periods.pol e] <;> assumption

end Page

/-! ### Frame identities (also see `Frame`) -/

section
variable (f : Wing K)

/-- No dependence of the derivative of the optical phase on ruling time. -/
lemma opt_any (z l s t) : f.opt z (l, s) = f.opt z (l, t) := by
  funext i
  unfold opt direction
  exact dif_line (fun _ => rfl)

end

/-! ### Staging a pose -/

/-- A legalized page and pose, including laws for its offset. -/
structure Stage (r : Gear) (g : K4 → M4) (f : Wing K) (z : K) (a : Coord K) : Prop
    extends Pose r g f z a where
  page : Page r g f
  lit : f.Lit a

section
variable {g : K4 → M4} {f : Wing K} {z : K} {a : Coord K}

lemma Page.stage (h : Page r g f) (hz : z ∈ r.band (-1) 1) (ha : f.Lit a) :
    Stage r g f z a where
  page := h
  lit := ha
  __ := h.pose_band hz ha

namespace Stage
variable (h : Stage r g f z a)
include h

lemma zero : Stage r g f 0 a := h.page.stage (zero_band h.page.valid) h.lit

lemma bn : 0 ≤ r.b := b_nonneg h.page.valid

lemma dyad : Dyad r.η (f.screen g 0 z a) (f.pol z a) :=
  ⟨h.page.valid.η_nonneg, h.screen, h.screen_inv, h.orthonormal⟩

lemma det_low : Low r.b (f.adapt z a).det := by rw [det_adapt]; exact h.opt_low

lemma unit_det : IsUnit (f.adapt z a).det := h.det_low.ne_zero.isUnit

lemma price_jac_inv : Price (-(4 * r.b)) (f.jac z a)⁻¹ :=
  (h.jac.matrix_invZ h.jac_low).mono (by rw [Fintype.card_fin, Nat.cast_ofNat]; rarith)

lemma adapt_row (i j) :
    Price (if i = 0 then -r.b else 0) (f.adapt z a i j) := by
  simp only [adapt, Matrix.of_apply]
  split
  · exact h.opt.apply _
  split
  · exact Price.one
  · exact Price.zero

lemma price_adapt : Price (-r.b) (f.adapt z a) :=
  fun i j => (h.adapt_row i j).mono (by split <;> rarith [h.bn])

lemma price_adapt_adj : Price (-r.b) (f.adapt z a).adjugate := by
  intro i j
  rw [Matrix.adjugate_apply]
  let weight (k : Fin 4) := if k = 0 then -r.b else 0
  have hw : (∑ k, weight k) = -r.b := by simp [weight]
  rw [← hw]
  apply price_det_rowsZ
  intro k l
  rw [Matrix.updateRow_apply]
  split
  · rw [Pi.single_apply]
    split
    · exact Price.one.mono (by unfold weight; split <;> rarith [h.bn])
    · exact Price.zero
  · exact h.adapt_row k l

lemma price_adapt_inv : Price (-(2 * r.b)) (f.adapt z a)⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (h.det_low.inv.smul h.price_adapt_adj).mono (by rarith)

lemma price_frame : Price (-(3 * r.b)) (f.frame 0 z a) := by
  rw [frame_eq]
  exact (h.jac.matMul h.price_adapt_inv).mono (by rarith)

lemma price_frame_inv : Price (-(5 * r.b)) (f.frame 0 z a)⁻¹ := by
  rw [frame_inv_eq h.unit_det]
  exact (h.price_adapt.matMul h.price_jac_inv).mono (by rarith)

lemma frame_low : Low (2 * r.b) (f.frame 0 z a).det := by
  rw [frame_eq, Matrix.det_mul, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, det_adapt]
  exact (h.jac_low.mul ((h.opt.apply 0).inv h.opt_low.ne_zero)).mono (by rarith)

lemma frame_clip {δ} (hδ : High r.b δ) :
    f.frame δ z a = f.frame 0 z a := by
  rw [frame_eq, frame, clipMat_of_le (hδ.abs_lt h.det_low).le]

lemma screen_symm : (f.screen g 0 z a).IsSymm := by
  unfold Wing.screen
  apply Matrix.IsSymm.submatrix
  unfold Matrix.IsSymm metric
  dsimp only
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (h.page.nominal.symm _).eq, mul_assoc]

lemma adapt_small :
    Price (r.pitch - r.b) (f.adapt z a - f.adapt 0 a) := by
  intro i j
  simp only [Matrix.sub_apply, adapt, Matrix.of_apply]
  split
  · exact h.opt_small.apply _
  · rw [sub_self]; exact Price.zero

lemma frame_small :
    Price (r.pitch - 10 * r.b) (f.frame 0 z a - f.frame 0 0 a) := by
  have adapt_inv_small := price_inv_diff h.zero.price_adapt_inv h.price_adapt_inv
    h.zero.det_low.ne_zero h.det_low.ne_zero h.adapt_small
  rw [frame_eq, frame_eq]
  exact price_mul_diff h.zero.jac h.price_adapt_inv h.jac_small adapt_inv_small
    (by rarith [h.bn]) (by rarith [h.bn])

end Stage

lemma Page.hit_small (h : Page r g f) (ha : f.Lit a) (z) :
    Price (r.pitch - 2 * r.b) (f.hit z a - f.chart.pos a) :=
  (h.skew_motion ha z).pos.mono (by rarith)

lemma Page.hit_mem (h : Page r g f) (ha : f.Lit a) (z) :
    f.hit z a ∈ disc r.b (f.chart.pos a) :=
  (h.hit_small ha z).high (by rarith [h.valid.lt_pitch, b_nonneg h.valid])

namespace Stage
variable (h : Stage r g f z a) [ArcTheory]
include h

lemma nominal_small :
    Price (r.pitch - 4 * r.b) (g (f.hit z a) - g (f.hit 0 a)) := by
  have e : f.hit 0 a = f.chart.pos a := by rw [hit, h.page.diagram.enter_zero]
  rw [e]
  exact ((h.page.metric_reg.hol _).price_sub_disc
    (fun y _ => h.page.nominal.price y) (h.page.hit_mem h.lit z)
    mem_disc_self (h.page.hit_small h.lit z)).mono (by rarith)

lemma metric_small :
    Price (r.pitch - 20 * r.b) (f.metric g 0 z a - f.metric g 0 0 a) := by
  have left := price_mul_diff (t := r.pitch - 11 * r.b)
    h.zero.price_frame.transposeZ (h.page.nominal.price _)
    (by rw [← Matrix.transpose_sub]; exact h.frame_small.transposeZ)
    h.nominal_small (by rarith) (by rarith [h.bn])
  exact price_mul_diff (h.zero.price_frame.transposeZ.matMul (h.page.nominal.price _))
    h.price_frame left h.frame_small (by rarith [h.bn]) (by rarith [h.bn])

lemma screen_small : Price (r.pitch - 20 * r.b) (f.screen g 0 z a - f.screen g 0 0 a) :=
  fun i j => h.metric_small.entry (ys i) (ys j)

lemma inv_small :
    Price (r.pitch - 22 * r.b) ((f.screen g 0 z a)⁻¹ - (f.screen g 0 0 a)⁻¹) :=
  (price_inv_diff h.zero.screen_inv h.screen_inv h.zero.dyad.det_pos.ne'
    h.dyad.det_pos.ne' h.screen_small).mono (by rarith [h.page.valid.η_le])

lemma det_small : Price (r.pitch - 21 * r.b)
    ((f.screen g 0 z a).det - (f.screen g 0 0 a).det) :=
  (price_det_diff h.zero.screen h.screen_small
    (by rarith [h.page.valid.η_nonneg, h.page.valid.lt_pitch, h.bn])).mono
    (by rw [Fintype.card_fin, Nat.cast_ofNat]; rarith [h.page.valid.η_le])

lemma area_small :
    Price (r.pitch - 30 * r.b) (f.area g 0 z a - f.area g 0 0 a) := by
  have hd := price_sqrt h.zero.dyad.det_pos h.dyad.det_pos.le
    h.zero.dyad.det_low h.det_small
  exact (price_sqrt (K.sqrt_pos.mpr h.zero.dyad.det_pos) (K.sqrt_nonneg _)
    (h.zero.dyad.det_low.sqrt h.zero.dyad.det_pos.le) hd).mono
      (by rarith [h.page.valid.η_le, h.bn])

lemma cq : Low r.b (pair (f.screen g 0 z a)⁻¹ (f.q a.1)) ∧
    0 < pair (f.screen g 0 z a)⁻¹ (f.q a.1) := by
  have c := h.page.calibration h.lit
  apply positive_stable c.q_low c.q_pos
  apply Price.high (p := r.pitch - 22 * r.b + -r.b) _ (by rarith [h.page.valid.lt_pitch, h.bn])
  unfold pair
  rw [← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Price.sum fun j _ => ?_
  rw [← sub_mul]
  exact (h.inv_small.entry i j).mul (c.q.entry ..)

lemma posed : f.Posed r g z a where
  screen_symm := h.screen_symm
  det_screen_pos := h.dyad.det_pos
  det_screen_low := h.dyad.det_low
  inv_eq_pol := h.dyad.inv_eq
  pol_price := h.dyad.pol
  quad_pos := h.dyad.quad_pos
  quad_low := h.dyad.quad_low
  area_pos := K.sqrt_pos.mpr (K.sqrt_pos.mpr h.dyad.det_pos)
  area_pow := by
    rw [area, quarter, show 4 = 2 * 2 from rfl, pow_mul,
      K.sq_sqrt (K.sqrt_nonneg _), K.sq_sqrt h.dyad.det_pos.le]
  area_low := ((h.dyad.det_low.sqrt h.dyad.det_pos.le).sqrt (K.sqrt_nonneg _)).mono
    (by rarith [h.page.valid.η_nonneg])
  area := h.screen.detZ.sqrt.sqrt.mono
    (by rw [Fintype.card_fin, Nat.cast_ofNat]; rarith [h.page.valid.η_nonneg])
  jac_inv := h.price_jac_inv
  opt_last := opt_last ..
  det_adapt := det_adapt ..
  adapt := h.price_adapt
  adapt_inv := h.price_adapt_inv
  frame := h.price_frame
  frame_inv := h.price_frame_inv
  frame_low := h.frame_low
  frame_last := frame_last h.unit_det
  frame_clip := h.frame_clip
  hit_small := h.page.hit_small h.lit z
  frame_small := h.frame_small
  metric_small := h.metric_small
  screen_small := h.screen_small
  inv_small := h.inv_small
  area_small := h.area_small
  cq_pos := h.cq.2
  cq_low := h.cq.1
  __ := h.toPose

end Stage

lemma Page.posed [ArcTheory] (h : Page r g f) (hz : z ∈ r.band (-1) 1) (ha : f.Lit a) :
    f.Posed r g z a :=
  (h.stage hz ha).posed

end

/-! ### Boxes

A pivotal determinant on a pose box may lose base fees, but does not
lose them anew in its offset width. Indeed its offset variation is
small, and when shrinking the other radii of the box we obtain a
fixed price throughout. We can then take reciprocals on the whole
shrunk box. For the screen, we can also take roots.
-/

section
variable {X : Type} [Arcs X] {D : Set X} {F : X → K}

structure Steady (F : X → K) (D : Set X) : Prop where
  hol : Hol F D
  fixed : ∃ p, ∀ x ∈ D, ExactPrice p (F x)

lemma Steady.inv [ArcTheory] (h : Steady F D) : Hol (fun x => (F x)⁻¹) D :=
  let ⟨_, hp⟩ := h.fixed
  h.hol.inv hp

lemma Steady.sqrt [ElemTheory] (h : Steady F D) (hn : ∀ x ∈ D, 0 ≤ F x) :
    Steady (fun x => (F x).sqrt) D := by
  obtain ⟨p, hp⟩ := h.fixed
  refine ⟨?_, p / 2, fun x hx => (hp x hx).sqrt (hn x hx)⟩
  intro c hc hv
  have h0 := hp _ (hv zero_mem_delta)
  exact (h.hol hc hv).sqrt h0.low (fun _ ht => (hp _ (hv ht)).price.sub h0.price)

variable [ArcTheory] [AddCommGroup X] [Module K X] [Prices X] [Cart X]

lemma steady_box {F : K × X → K} {S : Set K} {x : X} {p q s t : ℝ}
    (h : Hol F (S ×ˢ disc s x)) (hp : ∀ y ∈ S ×ˢ disc s x, Price p (F y))
    (hl : Low q (F (0, x)))
    (hz : ∀ z ∈ S, High q (F (z, x) - F (0, x)))
    (st : s ≤ t) (ht : q ≤ p + t - s) :
    Steady F (S ×ˢ disc t x) := by
  obtain ⟨v, hv⟩ := exists_exact hl.ne_zero
  refine ⟨h.mono (fun _ hy => ⟨hy.1, disc_anti st hy.2⟩), v, ?_⟩
  rintro ⟨z, y⟩ ⟨hz', hy⟩
  have hh : Hol (fun y => F (z, y)) (disc s x) :=
    h.comp (f := fun y => (z, y)) ((Hol.const z).pair .id) (fun _ hy => ⟨hz', hy⟩)
  have hy' := hh.high_sub_disc (fun y hy => hp _ ⟨hz', hy⟩) (disc_anti st hy)
    mem_disc_self (mem_disc.mp hy)
  have hq := (hy'.mono ht).sub_trans (hz _ hz')
  simpa only [add_sub_cancel] using hv.add (hq.mono (hv.low_iff.mp hl))

end

lemma band_window (hv : r.Valid) {z} (hz : z ∈ r.window) :
    disc r.offset z ⊆ r.band (-1) 1 := by
  unfold Gear.band
  split
  next ht =>
    rw [Gear.window, Gear.band, ite_eq_left ht] at hz
    obtain ⟨k, hk, h₁, h₂⟩ := hz
    intro y hy
    have low : Low r.offset (r.port / 20) := by
      simpa only [sub_zero] using hv.port_low.div (Price.ofNat 20) (by norm_num)
    have h := (mem_disc.mp hy).abs_lt low
    rw [abs_of_pos (div_pos hv.port_pos (by norm_num)), abs_lt] at h
    exact ⟨k, hk, by linarith only [h.1, h₁], by linarith only [h.2, h₂]⟩
  · exact Set.subset_univ _

structure Booth (r : Gear) (g : V → K4 → M4) (f : V → Wing K)
    (z : K) (x : V × Coord K) : Prop extends Book r g f where
  window : z ∈ r.window
  lit_here : (f x.1).Lit x.2

namespace Booth

local notation "Y" => (K × V × Coord K)

variable {g : (ρ → K) → K4 → M4} {f : (ρ → K) → Wing K} {z : K} {x : (ρ → K) × Coord K}
  (h : Booth r g f z x)
include h

local notation "S" => (disc r.offset z)
local notation "D₁" => (Set.prod S (disc r.b x))
local notation "D₂" => (Set.prod S (disc (10 * r.b) x))
local notation "D₃" => (Set.prod S (disc (100 * r.b) x))

lemma bn : 0 ≤ r.b := b_nonneg h.valid

lemma le12 : r.b ≤ 10 * r.b := by rarith [h.bn]
lemma le23 : 10 * r.b ≤ 100 * r.b := by rarith [h.bn]
lemma sub21 : D₂ ⊆ D₁ := fun _ hy => ⟨hy.1, disc_anti h.le12 hy.2⟩
lemma sub32 : D₃ ⊆ D₂ := fun _ hy => ⟨hy.1, disc_anti h.le23 hy.2⟩

variable [Finite ρ] [ArcTheory] [TransferTheory] [FilterTheory]

lemma base : Stage r (g x.1) (f x.1) 0 x.2 :=
  (h.page _).stage (zero_band h.valid) h.lit_here

lemma stage {y : Y} (hy : y ∈ D₁) :
    Stage r (g y.2.1) (f y.2.1) y.1 y.2.2 :=
  (h.page _).stage (band_window h.valid h.window hy.1) (h.lit h.lit_here hy.2)

lemma here {w} (hw : w ∈ S) : Stage r (g x.1) (f x.1) w x.2 :=
  h.stage (y := (w, x)) ⟨hw, mem_disc_self⟩

lemma jac_inv : Hol (fun y : Y => ((f y.2.1).jac y.1 y.2.2)⁻¹) D₂ := by
  apply ((h.jac.hol z x).mono h.sub21).matrix_inv_of_holZ
  apply Steady.inv
  refine steady_box ((h.jac.hol z x).detZ) (fun _ hy => (h.stage hy).jac.detZ)
    h.base.jac_low ?_ h.le12 ?_
  · intro w hw
    apply (price_det_diff h.base.jac (h.here hw).jac_small
      (by rarith [h.valid.lt_pitch, h.bn])).high
    rw [Fintype.card_fin, Nat.cast_ofNat]
    rarith [h.valid.lt_pitch, h.bn]
  · rw [Fintype.card_fin, Nat.cast_ofNat]
    rarith [h.bn]

lemma adapt_inv : Hol (fun y : Y => ((f y.2.1).adapt y.1 y.2.2)⁻¹) D₂ := by
  apply ((h.adapt.hol z x).mono h.sub21).matrix_inv_of_holZ
  simp only [det_adapt]
  apply Steady.inv
  exact steady_box ((h.opt.hol z x).apply 0) (fun _ hy => (h.stage hy).opt.apply 0)
    h.base.opt_low (fun _ hw => ((h.here hw).opt_small.apply 0).high
      (by rarith [h.valid.lt_pitch, h.bn])) h.le12 (by rarith [h.bn])

lemma frame : Hol (fun y : Y => (f y.2.1).frame 0 y.1 y.2.2) D₂ := by
  simp only [frame_eq]
  exact ((h.jac.hol z x).mono h.sub21).matMulZ h.adapt_inv

lemma frame_inv : Hol (fun y : Y => ((f y.2.1).frame 0 y.1 y.2.2)⁻¹) D₂ :=
  (((h.adapt.hol z x).mono h.sub21).matMulZ h.jac_inv).congr
    (fun _ hy => (frame_inv_eq (h.stage (h.sub21 hy)).unit_det).symm)

lemma nominal_hol : Hol (fun y : Y => g y.2.1 ((f y.2.1).hit y.1 y.2.2)) D₂ := by
  apply (h.metric_reg.hol (x.1, (f x.1).chart.pos x.2)).comp
    (f := fun y : Y => (y.2.1, (f y.2.1).hit y.1 y.2.2))
    (Hol.id.snd.fst.pair ((h.hit.hol z x).mono h.sub21))
  intro y hy
  have hy' := h.sub21 hy
  refine pair_mem (fst_mem hy'.2) ?_
  have hy'' := h.stage hy'
  refine disc_subset ?_ (hy''.page.hit_mem hy''.lit y.1)
  obtain ⟨q, hq, hp⟩ := mem_disc.mp hy.2
  exact (h.motion h.lit_here hy'.2 hp).pos.high (by rarith [hq, h.bn])

lemma metric : Hol (fun y : Y => (f y.2.1).metric (g y.2.1) 0 y.1 y.2.2) D₂ :=
  (h.frame.transposeZ.matMulZ h.nominal_hol).matMulZ h.frame

lemma screen : Hol (fun y : Y => (f y.2.1).screen (g y.2.1) 0 y.1 y.2.2) D₂ :=
  hol_matrix_iffZ.mpr (fun i j => h.metric.entryZ (ys i) (ys j))

lemma steady_det : Steady (fun y : Y => ((f y.2.1).screen (g y.2.1) 0 y.1 y.2.2).det) D₃ :=
  steady_box h.screen.detZ
    (fun _ hy => (h.stage (h.sub21 hy)).screen.detZ)
    h.base.dyad.det_low
    (fun _ hw => (h.here hw).det_small.high (by rarith [h.bn, h.valid.η_le, h.valid.lt_pitch]))
    h.le23
    (by rw [Fintype.card_fin, Nat.cast_ofNat]; rarith [h.bn, h.valid.η_le])

variable [ElemTheory]

lemma steady_area : Steady (fun y : Y => (f y.2.1).area (g y.2.1) 0 y.1 y.2.2) D₃ :=
  (h.steady_det.sqrt (fun _ hy => (h.stage (h.sub21 (h.sub32 hy))).dyad.det_pos.le)).sqrt
    (fun _ _ => K.sqrt_nonneg _)

lemma posed_hol :
    PoseHol (fun y : Y => f y.2.1) (fun y => g y.2.1) Prod.fst (fun y => y.2.2) D₃ where
  jac_inv := h.jac_inv.mono h.sub32
  adapt_inv := h.adapt_inv.mono h.sub32
  frame := h.frame.mono h.sub32
  frame_inv := h.frame_inv.mono h.sub32
  metric := h.metric.mono h.sub32
  screen := h.screen.mono h.sub32
  screen_inv := (h.screen.mono h.sub32).matrix_inv_of_holZ h.steady_det.inv
  area := h.steady_area.hol
  area_inv := h.steady_area.inv

end Booth

lemma pose_comp {X Y : Type} [Arcs X] [Arcs Y] {F : X → Wing K}
    {G : X → K4 → M4} {Z : X → K} {A : X → Coord K} {D : Set X}
    (h : PoseHol F G Z A D) {E : Set Y} {q : Y → X}
    (hq : Hol q E) (hm : Set.MapsTo q E D) :
    PoseHol (fun y => F (q y)) (fun y => G (q y)) (fun y => Z (q y)) (fun y => A (q y)) E where
  jac_inv := h.jac_inv.comp (f := q) hq hm
  adapt_inv := h.adapt_inv.comp (f := q) hq hm
  frame := h.frame.comp (f := q) hq hm
  frame_inv := h.frame_inv.comp (f := q) hq hm
  metric := h.metric.comp (f := q) hq hm
  screen := h.screen.comp (f := q) hq hm
  screen_inv := h.screen_inv.comp (f := q) hq hm
  area := h.area.comp (f := q) hq hm
  area_inv := h.area_inv.comp (f := q) hq hm

namespace Book
variable {g : (ρ → K) → K4 → M4} {f : (ρ → K) → Wing K} (h : Book r g f)
include h

variable [Finite ρ] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]

lemma varies : Varies r g f where
  mesh := h.mesh
  enter := h.enter
  leave := h.leave
  hit := h.hit
  send := h.send
  recv := h.recv
  jac := h.jac
  opt := h.opt
  adapt := h.adapt
  posed_hol hz ha := Booth.posed_hol ⟨h, hz, ha⟩
  motion := h.motion
  pick_hol := h.pick_hol
  pick_lip {_ _ _} hb hs e {_ _ _ _ _} hp hc hx := h.pick_lip hb hs e hp hc hx

lemma posed_hol {z v a} (hz : z ∈ r.window) (ha : (f v).Lit a) :
    PoseHol (fun _ => f v) (fun _ => g v) Prod.fst Prod.snd
      (disc r.offset z ×ˢ disc (100 * r.b) a) :=
  pose_comp (h.varies.posed_hol hz ha)
    (q := fun y : K × Coord K => (y.1, v, y.2))
    (Hol.id.fst.pair ((Hol.const v).pair Hol.id.snd))
    (fun _ hy => ⟨hy.1, pair_mem mem_disc_self hy.2⟩)

end Book

end Factory
end

/-! ## Rose -/

section
namespace Factory

open DSL ZoomCalc Wing

variable [Zoom] {ρ : Type}
local notation "V" => (ρ → K)
variable {r : Gear}

open scoped Matrix

/-! ### Passing between coordinates and vectors -/

local notation "C" => Coord K

def pack : C ≃ₗ[K] K4 where
  toFun x := Fin.snoc (α := fun _ => K) x.1 x.2
  invFun v := (fun i => v i.castSucc, v (Fin.last 3))
  left_inv x := by simp only [Fin.snoc_castSucc, Fin.snoc_last]
  right_inv v := by
    funext i
    cases i using Fin.lastCases <;> simp only [Fin.snoc_castSucc, Fin.snoc_last]
  map_add' x y := by
    funext i
    cases i using Fin.lastCases <;>
      simp only [Pi.add_apply, Fin.snoc_castSucc, Fin.snoc_last] <;> rfl
  map_smul' c x := by
    funext i
    cases i using Fin.lastCases <;>
      simp only [Pi.smul_apply, Fin.snoc_castSucc, Fin.snoc_last] <;> rfl

lemma pack_cast (x) (i : Fin 3) : pack x i.castSucc = x.1 i := by
  simp only [pack, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Fin.snoc_castSucc]

lemma pack_last (x) : pack x (Fin.last 3) = x.2 := by
  simp only [pack, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Fin.snoc_last]

lemma pack_unit (j i) : pack (unit j) i = if i = j then 1 else 0 := by
  cases i using Fin.lastCases
  · rw [pack_last]; rfl
  · rw [pack_cast]; rfl

lemma price_pack {p x} : Price p (pack x) ↔ Price p x := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · rw [← pack_cast]; exact h.apply _
    · rw [← pack_last]; exact h.apply _
  · intro h i
    cases i using Fin.lastCases
    · rw [pack_last]; exact h.snd
    · rw [pack_cast]; exact h.fst.apply _

lemma pack_sum (x : C) : ∑ i, pack x i • unit i = x := by
  apply pack.injective
  rw [map_sum]
  funext j
  simp [pack_unit]

lemma column_unit (m : M4) (j i) : (m *ᵥ pack (unit j)) i = m i j := by
  simp [Matrix.mulVec, dotProduct, pack_unit]

lemma columns (L : C →ₗ[K] K4) (m : M4)
    (e : ∀ j i, L (unit j) i = m i j) (x) :
    L x = m *ᵥ pack x := by
  conv_lhs => rw [← pack_sum x, map_sum]
  funext i
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, e, smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

def act (m : M4) : C →ₗ[K] C :=
  pack.symm.toLinearMap.comp (m.mulVecLin.comp pack.toLinearMap)

lemma pack_act (m x) : pack (act m x) = m *ᵥ pack x :=
  pack.apply_symm_apply _

lemma price_act {p q m x} (hm : Price p m) (hx : Price q x) : Price (p + q) (act m x) := by
  rw [← price_pack, pack_act]
  exact hm.mulVec (price_pack.mpr hx)

lemma act_inv_act {m : M4} (hm : IsUnit m.det) (x) : act m⁻¹ (act m x) = x := by
  apply pack.injective
  rw [pack_act, pack_act, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hm,
    Matrix.one_mulVec]

lemma act_act_inv {m : M4} (hm : IsUnit m.det) (x) : act m (act m⁻¹ x) = x := by
  apply pack.injective
  rw [pack_act, pack_act, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hm,
    Matrix.one_mulVec]

/-! ### Changing to Rosen coordinates -/

section
variable (f : Wing K) (e : Bool) (clk : K)

def stamp (a : C) : K × C := (f.leaf e clk a.1, a)

/-- `rise` on full coordinates. -/
def rosen (a : C) : C := (f.rise e clk a.1, a.2)

def location (a : C) : K4 := f.hit (f.leaf e clk a.1) a

end

namespace Page
variable {g : K4 → M4} {f : Wing K} (h : Page r g f)
include h

variable {e : Bool} {clk : K} {a : Coord K}

lemma stamp_hol (e clk a) : Hol (stamp f e clk) (disc r.b a) :=
  (((h.smooth.theta.hol a.1).comp (f := Prod.fst)
    Hol.id.fst (fun _ ha => fst_mem ha)).add (.const _)).pair Hol.id

variable [ArcTheory]

lemma stamp_dif (e clk a j) :
    HasDifZ (stamp f e clk) a (unit j) (f.direction a j) := by
  have hd := (HasDifZ.id (x := a) (v := unit j))
  have ht := hd.fst.comp (holAt h.smooth.theta _)
  have hp := (ht.add (HasDifZ.const (sign e * clk))).pair hd
  rw [add_zero] at hp
  exact hp

omit [ArcTheory] in
lemma stamp_at (e clk a) : HolAt (stamp f e clk) a := ⟨_, h.stamp_hol ..⟩

lemma location_at (e clk a) : HolAt (location f e clk) a :=
  (holAt (iso h.valid h.smooth.hit) _).comp (f := stamp f e clk) (h.stamp_at ..)

lemma location_dif (e clk a x) :
    difZ (location f e clk) a x = f.jac (f.leaf e clk a.1) a *ᵥ pack x := by
  apply columns (h.location_at e clk a).difZLinear
  intro j i
  exact congrFun ((h.stamp_dif e clk a j).comp
    (holAt (iso h.valid h.smooth.hit) _)).difZ i

lemma rosen_at (e clk a) : HolAt (rosen f e clk) a := by
  unfold rosen rise
  apply HolAt.pair _ HolAt.id.snd
  apply holAt_pi_iff.mpr
  intro i
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    exact (h.u_coord_at _).comp (f := stamp f e clk) (h.stamp_at ..)
  · simp only [ite_eq_right hi]
    exact HolAt.id.fst.apply _

lemma rosen_column (e clk a j i) :
    pack (difZ (rosen f e clk) a (unit j)) i =
      f.adapt (f.leaf e clk a.1) a i j := by
  have hd := (h.rosen_at e clk a).hasDifZ (unit j)
  have hid := HasDifZ.id (x := a) (v := unit j)
  cases i using Fin.lastCases
  · rw [pack_last, adapt, Matrix.of_apply, ite_eq_right (by decide)]
    exact hd.snd.uniq hid.snd
  next i =>
    have hi := hd.fst.apply i
    generalize difZ (rosen f e clk) a (unit j) = b at hi ⊢
    rw [pack_cast, adapt, Matrix.of_apply]
    by_cases ii : i = 0
    · rw [ite_eq_left (show i.castSucc = 0 by rw [ii]; rfl)]
      simp only [rosen, rise, ite_eq_left ii] at hi
      have hu := (h.stamp_dif e clk a j).comp (h.u_coord_at _)
      exact hi.uniq hu
    · have ii' : i.castSucc ≠ 0 := fun eq => ii (Fin.castSucc_injective _ eq)
      rw [ite_eq_right ii']
      simp only [rosen, rise, ite_eq_right ii] at hi
      exact hi.uniq (hid.fst.apply i)

lemma rosen_dif (e clk a d) :
    difZ (rosen f e clk) a d = act (f.adapt (f.leaf e clk a.1) a) d := by
  apply pack.injective
  rw [pack_act]
  exact columns (pack.toLinearMap.comp (h.rosen_at e clk a).difZLinear) _
    (h.rosen_column e clk a) d

end Page

/-! ### Local inverse for launch part of Rosen chart

`roseStep` corrects with the fixed inverse matrix at the central
launch across the tiny basin; we can work with the full Rosen map,
for which the ruling coordinate is simply unchanged.
-/

def roseStep (f : Wing K) (e : Bool) (clk : K) (a : C) (u x : C) : C :=
  x + act (f.adapt (f.leaf e clk a.1) a)⁻¹ (u - rosen f e clk x)

def roseSolve (r : Gear) (f : Wing K) (e : Bool) (clk : K) (a : C) (u : C) : C :=
  fixedZ (roseStep f e clk a u) (disc (5 * r.pitch) a)

structure Center (r : Gear) (g : K4 → M4) (f : Wing K) (e : Bool) (clk : K) (a : C) : Prop
    extends Page r g f where
  lit : f.Lit a
  window : f.leaf e clk a.1 ∈ r.window

namespace Center

variable {g : K4 → M4} {f : Wing K} {e : Bool} {clk : K} {a : Coord K}
  (h : Center r g f e clk a)
include h

local notation "z" => (f.leaf e clk (Prod.fst a))
local notation "R" => rosen f e clk
local notation "A" => f.adapt z a
local notation "D" => disc (2 * r.pitch) a
local notation "S" => disc (5 * r.pitch) a
local notation "U" => disc (20 * r.pitch) (R a)

lemma bn : 0 ≤ r.b := b_nonneg h.valid

lemma pp : 0 < r.pitch := by rarith [h.valid.lt_pitch, h.bn]

lemma sub2b : D ⊆ disc r.b a :=
  disc_anti (by rarith [h.valid.lt_pitch, h.bn])

lemma sub52 : S ⊆ D := disc_anti (by rarith [h.pp])

lemma leaf_mem {x} (hx : x ∈ D) : f.leaf e clk x.1 ∈ disc r.offset z := by
  rw [mem_disc, leaf, leaf, add_sub_add_right_eq_sub]
  exact (h.motion h.lit (h.sub2b hx) (mem_disc.mp hx).price).theta.high
    (by rarith [h.valid.lt_pitch, h.bn, h.valid.offset_le])

lemma nearby {x} (hx : x ∈ D) : Stage r g f (f.leaf e clk x.1) x :=
  h.stage (band_window h.valid h.window (h.leaf_mem hx))
    (h.lit_disc h.lit (h.sub2b hx))

lemma here : Stage r g f z a := h.nearby mem_disc_self

lemma rosen_hol : Hol R D := by
  have hs := (h.stamp_hol e clk a).mono h.sub2b
  have hu := (h.u_coord z a).comp (f := stamp f e clk) hs
    (fun _ hx => ⟨h.leaf_mem hx, h.sub2b hx⟩)
  unfold rosen rise
  apply Hol.pair _ Hol.id.snd
  apply hol_pi_iff.mpr
  intro i
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    exact hu
  · simp only [ite_eq_right hi]
    exact Hol.id.fst.apply _

variable [ArcTheory]

lemma rosen_lip : PriceLip (-r.b) R D := by
  intro x hx y hy q hq
  rw [add_comm]
  refine h.rosen_hol.price_sub_of_difZ ?_ hx hy hq
  intro w hw d hd
  rw [h.rosen_dif]
  simpa only [add_zero] using price_act (h.nearby hw).price_adapt hd

lemma quadratic {x} (hx : x ∈ S) :
    Price (7 * r.pitch) (R x - R a - act A (x - a)) := by
  have hp y (hy : y ∈ D) : Price r.pitch (R y - R a) :=
    (h.rosen_lip.price hy mem_disc_self (mem_disc.mp hy).price).mono
      (by rarith [h.valid.lt_pitch, h.bn])
  have ht := (h.rosen_hol.sub (.const (R a))).price_taylor₂Z hp
    (mem_disc.mp (h.sub52 hx)) (mem_disc.mp hx).price
  rw [add_sub_cancel, sub_self, sub_zero, (h.rosen_at ..).difZ_sub (.const _),
    difZ_const, sub_zero, h.rosen_dif] at ht
  exact ht.mono (by rarith)

local notation "step" => roseStep f e clk a
local notation "solve" => roseSolve r f e clk a

lemma step_price {u} (hu : u ∈ U) {x} (hx : x ∈ S) :
    Price (6 * r.pitch) (step u x - a) := by
  have hp : Price (7 * r.pitch) (u - R a) := (mem_disc.mp hu).price.mono (by rarith [h.pp])
  have hd := price_act h.here.price_adapt_inv (hp.sub (h.quadratic hx))
  have hs : (u - R a) - (R x - R a - act A (x - a)) = (u - R x) + act A (x - a) := by abel
  rw [hs, map_add, act_inv_act h.here.unit_det,
    ← add_sub_assoc, add_comm _ x] at hd
  exact hd.mono (by rarith [h.valid.lt_pitch, h.bn])

omit [ArcTheory] in
lemma step_hol : Hol (fun x : C × C => step x.1 x.2) (U ×ˢ S) := by
  have hx : Hol Prod.snd (U ×ˢ S) := Hol.id.snd
  have hu : Hol Prod.fst (U ×ˢ S) := Hol.id.fst
  have hr := h.rosen_hol.comp hx (fun _ hx => h.sub52 hx.2)
  exact hx.add ((hu.sub hr).linear (act A⁻¹))

lemma basin {u} (hu : u ∈ U) : BasinZ (step u) S := by
  have hf : Hol (step u) S :=
    h.step_hol.comp (f := fun x => (u, x))
      ((Hol.const u).pair .id) (fun _ hx => ⟨hu, hx⟩)
  exact BasinZ.of_hol hf (fun _ => h.step_price hu) (by rarith [h.pp])

lemma solve_hol : Hol solve U :=
  hol_fixedZ_prod (f := step) (fun _ hu => h.basin hu) h.step_hol

lemma rosen_solve {u} (hu : u ∈ U) : R (solve u) = u := by
  have hs : solve u + act A⁻¹ (u - R (solve u)) = solve u := (h.basin hu).fixed
  have hz : act A⁻¹ (u - R (solve u)) = 0 := add_left_cancel (hs.trans (add_zero _).symm)
  have ht := act_act_inv h.here.unit_det (u - R (solve u))
  rw [hz, map_zero] at ht
  exact (sub_eq_zero.mp ht.symm).symm

lemma solve_mem {u} (hu : u ∈ U) : solve u ∈ D :=
  h.sub52 (h.basin hu).mem

lemma solve_rosen {x} (hx : x ∈ disc (21 * r.pitch) a) : solve (R x) = x := by
  have hx' : x ∈ S := disc_anti (by rarith [h.pp]) hx
  have hu : R x ∈ U :=
    (h.rosen_lip.high (h.sub52 hx') mem_disc_self (mem_disc.mp hx)).mono
      (by rarith [h.valid.lt_pitch, h.bn])
  exact (h.basin hu).eq hx' (by rw [roseStep, sub_self, map_zero, add_zero])

lemma solve_lip : PriceLip (-(2 * r.b)) solve U := by
  intro u hu v hv p hp
  apply ((h.basin hu).price_fixed_iff (h.basin hv).mem).mpr
  change Price _ (step u (solve v) - solve v)
  rw [roseStep, add_sub_cancel_left, h.rosen_solve hv, add_comm p]
  exact price_act h.here.price_adapt_inv hp

/-! ### Launch and arbitrary ruling -/

def lower (_h : Center r g f e clk a) (l : Launch K) : Launch K :=
  (solve (l, a.2)).1

local notation "T" => disc (20 * r.pitch) (Prod.fst (R a))

lemma lower_hol : Hol h.lower T :=
  (h.solve_hol.comp (f := fun l => (l, a.2))
    (Hol.id.pair (.const _)) (fun _ hu => pair_mem hu mem_disc_self)).fst

lemma rise_lower {l} (hl : l ∈ T) : f.rise e clk (h.lower l) = l :=
  congrArg Prod.fst (h.rosen_solve (u := (l, a.2)) (pair_mem hl mem_disc_self))

lemma lower_rise {l} (hl : l ∈ disc (21 * r.pitch) a.1) :
    h.lower (f.rise e clk l) = l :=
  congrArg Prod.fst (h.solve_rosen (x := (l, a.2)) (pair_mem hl mem_disc_self))

lemma lower_mem {l} (hl : l ∈ T) : (h.lower l, a.2) ∈ D :=
  pair_mem (fst_mem (h.solve_mem (u := (l, a.2)) (pair_mem hl mem_disc_self))) mem_disc_self

lemma lower_lip : PriceLip (-(2 * r.b)) h.lower T :=
  fun l hl m hm p hp =>
    have hs : Price p (a.2 - a.2) := by rw [sub_self]; exact .zero
    (h.solve_lip (l, a.2) (pair_mem hl mem_disc_self) (m, a.2) (pair_mem hm mem_disc_self)
      p (hp.pair hs)).fst

def changeBack (x : C) : C := (h.lower x.1, x.2)

lemma back_hol (s) : Hol h.changeBack (T ×ˢ disc r.b s) :=
  (h.lower_hol.comp (f := Prod.fst) Hol.id.fst (fun _ hl => hl.1)).pair Hol.id.snd

lemma back_mem {s x} (hx : x ∈ T ×ˢ disc r.b s) :
    h.changeBack x ∈ disc r.b (a.1, s) :=
  pair_mem (fst_mem (h.sub2b (h.lower_mem hx.1))) hx.2

lemma pos_hol (s) :
    Hol (fun x => location f e clk (h.changeBack x)) (T ×ˢ disc r.b s) := by
  have hs := (h.stamp_hol e clk (a.1, s)).comp (h.back_hol s) (fun _ => h.back_mem)
  exact (h.smooth.hit.hol z (a.1, s)).comp (f := fun x => stamp f e clk (h.changeBack x)) hs
    (fun x hx => ⟨h.leaf_mem (x := (h.lower x.1, a.2)) (h.lower_mem hx.1), h.back_mem hx⟩)

lemma unit_back {l} (hl : l ∈ T) (s) :
    IsUnit (f.adapt (f.leaf e clk (h.lower l)) (h.lower l, s)).det := by
  rw [det_adapt, opt_any _ _ _ _ a.2]
  exact (h.nearby (h.lower_mem hl)).opt_low.ne_zero.isUnit

open Filter

lemma pos_dif {x : C} (hx : x.1 ∈ T) (i j) :
    difZ (fun y => location f e clk (h.changeBack y)) x (unit j) i =
    f.frame 0 (f.leaf e clk (h.changeBack x).1) (h.changeBack x) i j := by
  have hn : NearZ x (T ×ˢ disc r.b x.2) :=
    ((WideZ.disc ..).near hx).prod (.disc ..)
  have hb := (h.back_hol x.2).atZ hn
  have he : (fun y => R (h.changeBack y)) =ᶠ[nhdsZ x] (fun y => y) := by
    filter_upwards [mem_nhdsZ.mpr hn] with y hy
    exact Prod.ext (h.rise_lower hy.1) rfl
  have hd := difZ_congr he (unit j)
  rw [(h.rosen_at ..).difZ_comp (f := h.changeBack) hb, h.rosen_dif, difZ_id] at hd
  let m := f.adapt (f.leaf e clk (h.changeBack x).1) (h.changeBack x)
  have hu : IsUnit m.det := h.unit_back hx x.2
  have hd' := congrArg (act m⁻¹) hd
  change act m⁻¹ (act m _) = _ at hd'
  rw [act_inv_act hu] at hd'
  rw [(h.location_at ..).difZ_comp (f := h.changeBack) hb, h.location_dif, hd',
    pack_act, Matrix.mulVec_mulVec, column_unit, frame_eq]

lemma rose : Nonempty (f.Rose r e clk a.1) :=
  ⟨{
    read := h.lower
    hol := h.lower_hol
    center := h.lower_rise mem_disc_self
    lip := fun hu hv _ hp => (h.lower_lip.price hu hv hp).mono (by rarith)
    rise_read := h.rise_lower
    read_rise := h.lower_rise
    pos_hol := h.pos_hol
    frame := h.pos_dif
  }⟩

end Center

/-! ## Providing the toolkit -/

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [ElemTheory]
  [Finite ρ]

lemma Book.rich {g : V → K4 → M4} {f : V → Wing K} (h : Book r g f) (v) :
    (f v).Rich r (g v) := by
  have h' := h.page v
  exact {
    h' with
    twins := h'.twins
    posed := h'.posed
    posed_hol := h.posed_hol
    u_motion := fun ha _ _ _ hp => h'.u_motion ha hp
    rose := fun ha hz => Center.rose ⟨h', ha, hz⟩
    lit_disc := h'.lit_disc
    lit_enter := h'.lit_enter
    lit_leave := h'.lit_leave
    bright_pad := h'.bright_pad
    canvas_pad := h'.canvas_pad
    read_place := h'.read_place
    pick := h'.pick
    mate := h'.mate
    pickup := h.pickup
  }

lemma rich {g : V → K4 → M4} {s : V → Stave K} (h : Quality r g s) (v) :
    Stave.Rich r (g v) (s v) where
  pen e := (book h e).rich v
  flag := snap v h.flag
  freq := snap v h.freq
  separate hm {_ _ _ _ _ _ _ _} p p' := separate (h.legal v) (fun e => (book h e).page v) hm p p'
  __ := h.legal v

end Factory
end

public section

section
open ZoomCalc

theorem makeTheory [ArcTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] [ElemTheory] : Theory where
  rich := Factory.rich
  varies h e := (Factory.book h e).varies

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Stave.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stave
