module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Finance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Financing the A/glider layer

Providers for `Fabric` (sleeve builder) and `Chest`.

* The calculation of the sleeve in real and zoom fields is parallel:
  for a given Cartesian point we consult the camera to find the original
  point and its level and edge margin, then assess the score there. The
  aperture here is the one used for the sleeve; it will be divided
  more finely (bands) when choosing the actual shots.
* The camera result over real fields uses an extra small scale
  for rendering. We check it's sufficiently small for our flight
  budget, so the calculation lifts from the reals as needed. This
  will also prove liftability jointly in the family parameter.
* The environment provided by `Province.Trust` enables both the
  geometric flight estimates and the camera results. Cash will
  ensure we can also afford the depth cutoffs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Currency

set_option autoImplicit false

noncomputable section

open Ultra ZoomCalc Stage Silo T.Glide

variable [Request] [Design] [Forecast] [Block]

local instance : ∀ [Zoom], Zero (D.Dial K) := fun [_] => ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

section
variable [T.Ridge] [T.Glide.Loop] [Cap] [FlightTheory] [Cinema]

/-! ## The sleeve -/

def τ (p : Print) : ℝ :=
  (p.year.X ^ c 95)⁻¹

def pointsRaw (p : Print) (g : Cloth ℝ) (k : Leg) (x : Fin 4 → ℝ) : ℝ :=
  let h := p.hall
  let d := p.year.dial
  let y := (Cinema.camera.moveRaw (τ p) h g).rev x
  let margin := (Cinema.camera.sensorRaw h).edge k y
  let l := h.level y
  let dp := min (1000 * (l / d.a - 1)) ((h.d ^ s 612 - l) / d.Δ - 50)
  min 30 (max (-70) (min dp ((margin - h.d ^ s 611) / d.Δ)))

public def real (p : Print) (l : Ledger ℝ) (n : ℕ) : Sleeve ℝ :=
  let f := pointsRaw p l.nom (Leg.get n)
  ⟨fun _ => f, f, fun _ => .blank⟩

public def zoom [Zoom] (p : Hy Print) (l : Ledger K) (n : ℕ) : Sleeve K :=
  let f := pointsAt (shadowCard p).hall (readExt p.year.dial) l.nom (Leg.get n)
  ⟨fun _ => f, f, fun _ => .blank⟩

@[instance_reducible, expose]
public def fabric : Fabric := ⟨real, zoom⟩

end

/-! ## Depth budget

The valuations are ordered as

`dw*s630 ≤ dw*s650 ≪ Δ ≪ W ≪ a`,

where here Δ, W, a mean the dial prices. Cutoff depths are
the reverse; the full crop goes distinctly deeper than the lite
crop, which goes distinctly deeper than the lower one.
-/

section

variable [Zoom] [Desk] [Calendar]
variable {y : Slip} (m : Capital y)
include m

lemma w_sep : 10000 * y.dialPrices.W < y.dialPrices.a := by
  change 10000 * _ < y.x * 10
  by_cases h : y.age = 0
  · rw [Slip.dialPrices, h]
    change 10000 * (y.x * D.Dial.startupW y.oldPage) < _
    eprice [y.pos]
  · rw [Slip.dialPrices, show (y.age == 0) = false by simpa using h]
    change 10000 * D.Depth.W y.old < _
    rw [m.tailored.rate]
    eprice [m.tailored.old_pos]

lemma wide : Calendar.dw * s 650 < y.dialPrices.Δ := by
  eprice [m.η, m.Δ, Calendar.dw_nonneg]

lemma from630 : Calendar.dw * s 630 < y.dialPrices.W := by
  eprice [wide m, m.W, Calendar.dw_nonneg]

lemma w_pos : 0 < y.dialPrices.W :=
  lt_of_le_of_lt (mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _)) (from630 m)

lemma w_lt : y.dialPrices.W < y.dialPrices.a :=
  (le_mul_of_one_le_left (w_pos m).le (by norm_num)).trans_lt (w_sep m)

lemma fare_bound : 100 * fare Calendar.dw ≤ y.x * c 95 := by
  have h : Calendar.dw * s 630 < y.x * 10 := (from630 m).trans (w_lt m)
  unfold fare
  eprice [h, y.pos, Calendar.dw_nonneg]

end

omit [Request] [Design] [Forecast] [Block] in
lemma stamp [Zoom] {x : ℝ} (h : 0 < x) : Calendar.Stamp 0 (K.real x) :=
  .of_exact (.real h.ne') (by simpa using K.real_strictMono h)

section

variable [Zoom] [Desk] [Calendar] {H : Hall K}
variable (e : H.d = Calendar.scale) (d : H.d ≤ 1e-100)
include e d

lemma shrink {m n : ℕ} (h : (m : ℝ) + 1 ≤ n) :
    100 * H.d ^ n ≤ H.d ^ m := by
  rw [e, ← season.nat, ← season.nat]
  refine season.absorb ?_ h
  rw [← e]
  linarith only [d]

lemma cutoff {y : Slip} (m : Capital y) (k) :
    let v := Wheel.cutoff H y.dial k
    let p := pCut Calendar.dw y k
    0 < v ∧ v ≤ tip H / 1000 ∧ 0 ≤ p ∧ ExactPrice p v := by
  have hz : Calendar.Stamp (Calendar.dw * s 630) (limit H y.dial .lower) := by
    unfold limit
    rw [e]
    simpa only [sub_zero, map_ofNat] using
      (Calendar.stamp_scale.pow (s 630)).div (stamp (x := 10) (by norm_num))
  have hx : Calendar.Stamp y.dialPrices.a (0.9965 * y.dial.a) := by
    simpa only [zero_add, show K.real 0.9965 = 0.9965 by norm_num [map_ofNat]] using!
      (stamp (x := 0.9965) (by norm_num)).mul (Calendar.Tag.mon y.dialPrices.a)
  have hy : Calendar.Stamp y.dialPrices.W (limit H y.dial .lite) := by
    simpa only [zero_add, show K.real 1e-11 = 1e-11 by norm_num [map_ofNat]] using!
      (stamp (x := 1e-11) (by norm_num)).mul (Calendar.Tag.mon y.dialPrices.W)
  have xy := (hx.lt hy (w_lt m)).le
  have yz := (hy.lt hz (from630 m)).le
  have zb : limit H y.dial .lower ≤ tip H / 1000 := by
    unfold limit tip
    linarith only [shrink e d (m := s 612) (n := s 630) (by eprice [])]
  have yb := yz.trans zb
  dsimp only [Wheel.cutoff]
  cases k with
  | full =>
    rw [max_eq_left (show limit H y.dial .full ≤ _ from hx.pos.le)]
    exact ⟨hx.pos, xy.trans yb, (w_pos m).le.trans (w_lt m).le, hx.exactPrice⟩
  | lite =>
    rw [max_eq_right xy]
    exact ⟨hy.pos, yb, (w_pos m).le, hy.exactPrice⟩
  | lower =>
    rw [max_eq_right (xy.trans yz)]
    exact ⟨hz.pos, zb, mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _), hz.exactPrice⟩

end

lemma depths [Bell] [AlmanacTables] [Zoom] [Desk] [Calendar] {u : Stagebill}
    (a : Audit u) (nw : 0 ≤ u.w)
    (e : u.b.hall.d = Calendar.scale) (d : u.b.hall.d ≤ 1e-100) :
    Depths u where
  W := w_sep a.capital
  bound {k t} r := by
    have m := a.means (Or.inl r)
    have dc := a.capital.tailored.finer_pos
    have Δ : 0 < u.b.slip.dialPrices.Δ :=
      lt_of_le_of_lt (mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _)) (wide a.capital)
    have ds := mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg (s 650))
    have r4 : Role.fly.rank ≤ 4 := le_rfl
    have cut : 10^100 * pCut Calendar.dw u.b.slip k ≤ t.charge := by
      cases k with
      | full =>
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (r.rim r4)
        exact mul_le_mul_of_nonneg_left (by eprice []) u.b.slip.pos.le
      | lite => exact (m.W r4 (by decide)).le
      | lower =>
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) m.charge.le
        unfold pCut
        exact (mul_le_mul_of_nonneg_left (show (s 630 : ℝ) ≤ s 650 by eprice [])
            Calendar.dw_nonneg).trans (by linarith only [nw, dc, Δ])
    linarith only [cut, m.charge, ds, dc, Δ, nw]
  cutoff := Currency.cutoff e d a.capital

/-! ## The flight environment -/

section

omit [Request] [Design] [Forecast] [Block]

lemma slice_model [Zoom] {g : K → Cloth K} {r : Hy (ℝ × (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)}
    (m : Models (Function.uncurry g) r) {v : K} {t : Hy ℝ} (h : Reads v t) :
    Models (g v) (fun x => r (t, x)) :=
  fun _ _ _ hx => m.reads_univ (h.pair hx)

lemma slice_width [Zoom] {g : K → Cloth K} {w w' : ℝ}
    (h : UniformZ w (Function.uncurry g)) (v : K) (le : w ≤ w') :
    UniformZ w' (g v) where
  lifts := by
    obtain ⟨r, m⟩ := h.lifts
    exact ⟨_, slice_model m (.rep _)⟩
  hol x := by
    refine (h.hol (v, x)).comp ((Hol.const v).pair Hol.id) ?_
    rw [disc_prod]
    exact fun _ hz => ⟨mem_disc_self, disc_anti le hz⟩

lemma slice_size [Zoom] {v : K4} (h : Cart.size v ≤ 1) :
    Cart.size ((0 : K), v) ≤ 1 := by
  rw [Cart.size, Finset.sup'_le_iff]
  rintro (_|(_|i)) -
  · exact zero_le_one
  · change |(0 : K)| ≤ _
    simp
  · rw [Cart.size, Finset.sup'_le_iff] at h
    exact h (some i) (by simp)

end

section

variable [T.Ridge] [T.Glide.Loop] [Cap] [Aperture] [Vista] [T.Bridge.Outlook]
variable [Geod.RoundTheory] [Bell]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

lemma reel {p : Province} (hp : p.Depot) {u : Stagebill} (hu : u.OK p)
    (m : Capital u.b.slip)
    (v : K) {w} (hf : 100 * fare Calendar.dw ≤ w) (lw : u.w ≤ w) :
    Reel u.b.hall Calendar.dw w (u.b.nom v) := by
  rw [hu.hall]
  refine {
    width := slice_width hu.taut.width v lw
    symm := hu.taut.symm v
    drift := ?_
    fare := hf
    center := ?_
  }
  · intro n hn x hx vs b
    have k := shrink hp.d_eq hp.d_small (m := s 603) (n := s 612) (by eprice [])
    have bound := hp.near hu.taut (v, x) (hx.trans k) n (by omega) (fun i => (0, vs i))
      (fun i => slice_size (b i))
    rwa [← iterZ_change (P := fun x => (v, x)) (v := vs) (by intros; ext <;> simp)] at bound
  · refine ⟨_, ?_, hu.near v⟩
    rw [m.tailored.toNormal.oldX]
    exact mul_pos (by norm_num) (inv_pos.mpr (pow_pos (mon_pos _) _))

lemma station {p : Province} (hp : p.Depot) {b : ℝ} (hb : p.hall.d ≤ K.real b) :
    Station p.hall Calendar.dw b where
  small := hb
  main := hp.lane
  data := by
    obtain ⟨r, echo⟩ := hp.echo
    refine ⟨season, r, _, hp.mag, season.one.trans hp.d_eq.symm, hp.h_eq.symm, ?_, echo⟩
    exact mul_le_mul_of_nonneg_left (by rw [annWidth]; eprice []) Calendar.dw_nonneg

end

/-! ## Rendering -/

omit [Block] in
lemma fine [Zoom] {b : Ticket} (h : b.slip.toAlmanac.Link b.print.year) (n : b.slip.Normal) :
    Geod.Fine (b.slip.x * c 95) (τ b.print) := by
  have p : ExactPrice (-b.slip.x) b.slip.X := n.X.symm ▸ .mon _
  have q := p.pow (c 95)
  refine ⟨_, _, (h.X.pow _).inv q.ne_zero, ?_, mul_pos b.slip.pos (by eprice []), le_rfl⟩
  exact (show -((c 95 : ℝ) * -b.slip.x) = b.slip.x * c 95 by ring) ▸ q.inv

omit [Request] [Design] [Forecast] [Block] in
lemma blank_link [Zoom] : Glimpse.Link .blank .blank where
  depth _ _ _ _ := .zero
  retreat _ _ _ _ := .one
  eye _ _ _ _ := .zero
  normal _ _ _ _ := .zero

variable [T.Ridge] [T.Glide.Loop] [Cap] [FlightTheory] [Cinema]

def move (p : Print) := Cinema.camera.moveRaw (τ p) p.hall

lemma screen [Zoom] (b : Ticket) (h : b.hall.Link b.print.hall)
    (a : D.Dial.Renders b.slip.dial b.print.year.dial)
    {dw} (s : Studio b.hall dw Cinema.camera)
    {w} (f : Geod.Fine w (τ b.print))
    {g} (r : Reel b.hall dw w g) ⦃g' : Hy (Cloth ℝ)⦄ (m : Models g g') :
    Models (viewer b.hall g).map (move b.print g').fwd ∧
      Models (reverseMap b.hall g) (move b.print g').rev ∧
      ∀ k, Models (pointsAt b.hall b.slip.dial g k) (pointsRaw b.print g' k) := by
  obtain ⟨fwd, rev⟩ := s.link r h.d h.ann m f
  refine ⟨fwd, rev, ?_⟩
  intro k x _ y hxy
  have z := rev.reads_univ hxy
  have l := h.ann.a.mul ((h.ann.pitch.reads_univ z).sub h.ann.pdag)
  have margin := (s.sensor_link h.d h.ann k).reads_univ z
  have ha : b.slip.dial.a ≠ 0 := (mon_pos _).ne'
  have hΔ : b.slip.dial.Δ ≠ 0 := (mon_pos _).ne'
  refine .min (.ofNat 30) (.max ((Reads.ofNat 70).neg) (.min (.min ?_ ?_) ?_))
  · exact .mul (.ofNat 1000) ((l.div a.a ha).sub .one)
  · exact .sub (((h.d.pow _).sub l).div a.Δ hΔ) (.ofNat 50)
  · exact (margin.sub (h.d.pow _)).div a.Δ hΔ

-- Here and in `chest`, `Laced` assumes the show uses *these* sleeves.

attribute [local instance] fabric

variable [Aperture] [Vista] [T.Bridge.Outlook] [Geod.RoundTheory] [Bell]
variable [PiecerAll] [Show] [Fit] [Laced]

section

variable [AlmanacTables] [Zoom] [Desk] [Calendar]

lemma stock {p : Province} (hp : p.Depot)
    (s : Studio p.hall Calendar.dw Cinema.camera) {u : Stagebill} (hu : u.OK p) (a : Audit u) :
    Filmstock u ∧ Seating u.b := by
  have fmla (v k) :
      let f := pointsAt u.b.hall u.b.slip.dial (u.b.nom v) (Leg.get k)
      sleeve u.b v k = ⟨fun _ => f, f, fun _ => .blank⟩ := by
    rw [sleeve, Fit.eq, Laced.zoom]
    change zoom .. = _
    rw [zoom, hu.card, readExt_eq a.dial, hu.hall]
  -- Use one joint real lift for all snapshots: it is enough that we can lift
  -- the background jointly and then apply the raw camera on each slice.
  have reels := reel hp hu a.capital
  rw [← hu.hall] at s
  have read (v) := screen _ hu.edition.link a.dial s (fine hu.edition.date a.capital.tailored.toNormal)
    (reels v (fare_bound a.capital) hu.width)
  obtain ⟨g, m⟩ := hu.taut.width.lifts
  refine ⟨⟨reels, ?_, ?_⟩, fmla, ?_, ?_⟩
  · exact ⟨fun z => (move u.b.print (fun x => g (z.1, x))).fwd z.2, fun _ _ _ h =>
      (read _ (slice_model m h.fst)).1.reads_univ h.snd⟩
  · exact ⟨fun z => (move u.b.print (fun x => g (z.1, x))).rev z.2, fun _ _ _ h =>
      (read _ (slice_model m h.fst)).2.1.reads_univ h.snd⟩
  · exact fun k => ⟨fun z => pointsRaw u.b.print (fun x => g (z.1, x)) k z.2, fun _ _ _ h =>
      ((read _ (slice_model m h.fst)).2.2 k).reads_univ h.snd⟩
  · intro v r l k
    have link := (read v l.nom).2.2 (Leg.get k)
    rw [fmla, Fit.eq, Laced.real]
    exact ⟨fun _ => link, link, fun _ => blank_link⟩

end

/-! ## Assembly -/

variable [Ceiling] [Funded] [Margin] [Small] [Rider] [Province.Trust] [Cash]

public section

theorem chest : Chest where
  reserves := by
    intro _ _ _ _ p hp
    have pay (b) (hb : Ceiling.val ≤ b) : Station p.hall Calendar.dw b :=
      station hp.depot (hp.margin.trans (K.real_strictMono.monotone (Small.bound.trans hb)))
    have theater := pay _ Funded.camera
    have batch {u : Stagebill} (hu : u.OK p) :=
      stock hp.depot (Cinema.plays theater) hu (Cash.audit hp hu)
    exact {
      flight := pay _ Funded.flight
      camera := theater
      film h := (batch h).1
      seating h := (batch h).2
      depths h := depths (Cash.audit hp h) h.nonneg
        (h.hall.symm ▸ hp.depot.d_eq)
        (h.hall.symm ▸ hp.depot.d_small)
    }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.Currency.fabric
  SmoothBranching.ADS.Ext.Relay.Fly.Currency.chest

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Currency
