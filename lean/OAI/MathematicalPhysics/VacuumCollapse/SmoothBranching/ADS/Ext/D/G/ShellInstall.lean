module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellAgate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Paying for palette factors
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open Ultra ZoomCalc Geo T.Glide

open DSL Rotate Lyre Head

/-!
## Paths — Coupon paths

Realize coupon eligibility by tests on paths in pocket coordinates.
These suffice: a thin-disc arc that hits support lifts through such
a path, by perturbing a constant observation.
-/

namespace Issue

variable [Zoom] [Request] [Design] [Forecast]

open Shell

/-- Path criteria in pocket coordinates. The all-band version is
the variable-width test; the long-band version allows a wider
motion than would be safe in shorter bands, and can be specified
without looking at depth. -/
def Path (i : Issue) (wide : Bool) (p : K → K4) : Prop :=
  if wide then
    Set.MapsTo p delta i.ann.pocketBand ∧ ∃ g A,
      Wx.Probe i.ann (Wx.scope i.y g Set.univ) A p ∧ Wx.Legit i.y g (p 0 2)
  else Sea i p

def paths (i : Issue) (w : Bool) : Set (K → K4) :=
  (fun p => i.ann.pocketChart ∘ p) '' {p | i.Path w p}

private def thin (i : Issue) (w : Bool) : ℝ :=
  if w then 3 * i.y.nextDialPrices.δ else i.y.x * c 68

private theorem wide_rate (i : Issue) :
    1.01 * Depth.W i.y.x ≤ i.thin false - 3 * i.cost := by
  change _ ≤ i.y.x * _ - _
  eprice [i.y.pos]

private theorem thin_lead (i : Issue) (w) : 6 * i.cost ≤ i.thin w := by
  cases w
  · change _ ≤ i.y.x * _
    eprice [i.y.pos]
  · change _ ≤ 3 * (i.y.f * db i.menu)
    eprice [i.y.pos]

private theorem path_of_thin (i : Issue) (w) {p : K → K4}
    (arc : Arc p) (band : Set.MapsTo p delta i.ann.pocketBand)
    (tiny : Set.MapsTo p delta (disc (i.thin w - 3 * i.cost) (p 0))) :
    i.Path w p := by
  cases w with
  | false =>
    change Sea i p
    refine ⟨arc, band, fun {t} ht j => (high_pi_iff.mp (tiny ht) j).mono ?_⟩
    refine le_trans ?_ i.wide_rate
    split <;> eprice [i.y.pos]
  | true =>
    let d := i.y.f * db i.menu
    let g : Wx.Gauge := ⟨d, 0, 1.5 * d, False⟩
    have k : Wx.kappa i.y (p 0 2) ≤ 2 * d := Wx.kappa_le ..
    rw [Path, ite_eq_left rfl]
    refine ⟨band, g, _, ⟨Wx.Fair.const 0, arc, trivial, ?_⟩, ?_⟩
    · have l : d ≤ 1.5 * d := by dsimp [d]; eprice [i.y.pos]
      have a : 1.5 * d ≤ 2.5 * d := by dsimp [d]; eprice [i.y.pos]
      have r : 2.5 * d ≤ i.thin true - 3 * i.cost := by
        change 2.5 * (i.y.f * db i.menu) ≤ 3 * (i.y.f * db i.menu) - _
        karith [show 6 * i.cost ≤ i.y.f * db i.menu by eprice [i.y.pos]]
      intro t ht j
      refine (high_pi_iff.mp (tiny ht) j).mono (le_trans ?_ r)
      fin_cases j
      · exact l.trans a
      · exact l.trans a
      · change 1.5 * d + Wx.kappa i.y (p 0 2) / 2 ≤ _
        karith [k]
      · exact a
    · have a : 0.76 * Depth.W i.y.x ≤ d := by dsimp [d]; eprice [i.y.pos]
      have b : d + Wx.extra i.y ≤ 1.5 * d := by
        have e : Wx.extra i.y ≤ 0.5 * d := by unfold d; eprice [i.y.pos]
        karith [e]
      exact ⟨a, b, le_trans (by karith [k]) b⟩

namespace Credible

variable {i : Issue} (hi : i.Credible)
include hi

private theorem pocket {x} (hx : x ∈ i.area) :
    ∃ q ∈ i.ann.pocketBand, i.ann.pocketChart q = x ∧ High i.cost (q 2) := by
  obtain ⟨q, hq, rfl⟩ := Door.exists_pocket hi.regular (hx.1.tube hi.regular)
  refine ⟨q, hq, rfl, ?_⟩
  rw [← Door.level_chart hi.regular hq]
  have hd := ((i.area_iff _).mp hx).2
  have h := hd.high (abs_nonneg _)
    (show High i.cost (4 * i.d.W) by ezprice [i.W_exact, i.y.pos])
  exact h.of_abs_le (by rw [abs_abs]; exact le_rfl)

variable [ArcTheory] [ElemTheory]

private theorem uniform {w f} (hf : Test i.area (i.paths w) f) :
    UniformZ (i.thin w) f := by
  refine ⟨hf.lifts, ?_⟩
  intro z x arc pos
  by_cases zero : ∀ t ∈ delta, f (x t) = 0
  · exact (Arc.const 0).congr fun t ht => (zero t ht).symm
  push Not at zero
  obtain ⟨τ, hτ, ne⟩ := zero
  obtain ⟨q, hq, e, d⟩ := hi.pocket (hf.support ne)
  have s : Sweep i.ann i.cost 0 (fun _ => q) :=
    ⟨hi.regular, le_rfl, .const _, fun _ _ => hq,
      by simp, by simp, by simp⟩
  have hx (t) (ht : t ∈ delta) : High (i.thin w) (x t - i.ann.pocketChart q) := by
    rw [e]
    exact High.sub_trans (pos ht) (High.sub_symm (pos hτ))
  obtain ⟨p, hp, band, eq, tiny⟩ := s.perturb d (i.thin_lead w) arc hx
  have path := i.path_of_thin w hp band fun _ ht =>
    (tiny _ ht).sub_trans (High.sub_symm (tiny 0 zero_mem_delta))
  exact (hf.on ⟨p, path, rfl⟩).congr fun _ ht => congrArg f (eq ht)

theorem material_of_test {w f} (hf : Test i.area (i.paths w) f) :
    i.material w f := by
  cases w with
  | false =>
    exact ⟨hi.uniform hf, hf.support, fun p hp => hf.on ⟨p, hp, rfl⟩⟩
  | true =>
    change i.Pattern f
    refine ⟨hi.uniform hf, hf.support, fun {g A p} hp band legit => ?_⟩
    exact hf.on ⟨p, ⟨band, g, A, hp, legit⟩, rfl⟩

end Credible

end Issue

/-!
## May — Coupon screen

We want to pay a coefficient on an enjoying color. Here we have
motion through its sector data and work in ruling coordinates.

* The tests there use a rate lens, also asking that the stage
  cut be analytic along the path.
* The probes required for ground membership (all-band or long)
  can be lifted if they hit the footprint. Use two entries from
  Travel respectively: the legitimate probe and a coarser test.
* The marker flare can also itself be paid.
-/

namespace Issue

variable [Zoom] [Request] [Design] [Forecast]

open Shell Wx

variable [Camera] [Flute] [Pen.Press]

/-- Situation for coupon tests: one issue, one skin and hue, and
access to chords, motion through them, pitch data. -/
structure May where
  i : Issue
  o : Option EChi
  h : Hue i.menu
  enjoys : (i.skin o).enjoys h
  cue : Cue i
  wing_eq : i.roll.wing h = (cue.chord h).wing
  lamp (x) : Lamp (i.roll.wing h) x → x ∈ i.area
  route : Route i.y (cue.chord h)
  receipt : i.concert.Receipt

namespace May

variable (s : May)

abbrev chord := s.cue.chord s.h
abbrev skin := s.i.skin s.o
abbrev kit := s.skin.kit
abbrev wing := s.i.roll.wing s.h
abbrev chart := s.wing.chart
abbrev warp := s.wing.warp
abbrev picture := s.i.concert.picture s.h.band
abbrev gear := s.picture.gear

theorem eq : s.wing = s.chord.wing := s.wing_eq
theorem tuned : s.chord.Tuned := s.cue.tuned _
theorem fits : s.chord.Fits s.gear := s.cue.fits _
theorem credible : s.i.Credible := s.cue.credible

abbrev Movie (a) := ∃ g, Lens s.i.y s.chord g a

def screen : Screen :=
  ⟨s.chart, {a | s.Movie a ∧ Arc (fun t => s.kit.cut (s.chart.pos (a t)))}⟩

variable {s} {a : K → Coord K}

namespace Movie
variable (w : s.Movie a)
include w

theorem wavy {t} (ht : t ∈ delta) : s.chord.Wavy (a t) :=
  let ⟨_, h⟩ := w
  let ⟨y, c, l⟩ := h.sector
  ⟨y, c, l t ht⟩

theorem pos {t} (ht : t ∈ delta) : s.chart.pos (a t) = s.chord.cart (a t) := by
  rw [chart, s.eq]
  exact (s.route.collision (w.wavy ht)).pos

theorem light : Drift 0 (fun t => s.chart.light (a t)) := by
  rw [chart, s.eq]
  obtain ⟨_, h⟩ := w
  exact (s.route.see h).light

theorem flood {τ} (hτ : τ ∈ delta) (v : s.screen.sees (a τ)) : s.screen.Lit a :=
  fun _ ht => v.congr ((w.light.delta ht).sub_trans (w.light.delta hτ).sub_symm)

end Movie

variable {p : K → K4}

private theorem enter {τ b} (hτ : τ ∈ delta)
    {g A} (hp : Probe s.i.ann (scope s.i.y g Set.univ) A p)
    (h : Legit s.i.y g (p 0 2)) (band : p τ ∈ s.i.ann.pocketBand)
    (wb : s.chord.Wavy b) (eb : s.chord.cart b = s.i.ann.pocketChart (p τ)) :
    ∃ a, s.Movie a ∧ a τ = b ∧ ∀ t ∈ delta, s.chord.cart (a t) = s.i.ann.pocketChart (p t) := by
  have m := (hp.move hτ 2).mono (show kappa s.i.y (p 0 2) ≤
      g.ang + kappa s.i.y (p 0 2) / 2 by
    karith [h.kappa, show 0 ≤ extra s.i.y by eprice [s.i.y.pos]])
  have legit : Legit s.i.y g (p τ 2) :=
    ⟨h.lower, h.width, by rw [kappa_congr _ m]; exact h.kappa⟩
  obtain ⟨a, sample, eq, link⟩ := s.route.enter hp hτ band wb eb legit
  exact ⟨a, ⟨g, (s.route.view sample).lens⟩, eq, link⟩

private theorem inspect {τ b} (n : s.o.isSome = false) (hτ : τ ∈ delta)
    (hp : Sea s.i p) (wb : s.chord.Wavy b) (eb : s.chord.cart b = s.i.ann.pocketChart (p τ)) :
    ∃ a, s.Movie a ∧ a τ = b ∧ ∀ t ∈ delta, s.chord.cart (a t) = s.i.ann.pocketChart (p t) := by
  have east := s.enjoys.resolve_left (mt (show _ → s.o.isSome = true from id)
    (by rw [n]; decide))
  let d := Depth.D0 s.i.y.x
  have fee : s.chord.fee = d :=
    calc (s.i.concert.picture s.h.band).fee
      _ = d := east.symm ▸ s.i.concert.fee_zero
  let g : Gauge := ⟨d, 0, 1.01 * d, False⟩
  have p0 : 0 ≤ d := by unfold d; eprice [s.i.y.pos]
  have e : extra s.i.y ≤ 0.01 * d := by unfold d; eprice [s.i.y.pos]
  have l : extra s.i.y ≤ d := by karith [e, p0]
  have w : d + extra s.i.y ≤ 1.01 * d := by karith [e]
  have u : 1.01 * d ≤ 0.6 * (2 * d) := by karith [p0]
  have v : d ≤ 0.6 * (2 * d) := by karith [p0]
  have r := s.route.inspect (g := g) hp.arc hτ (hp.pocket hτ) wb eb l w (by rw [fee]; exact w)
  rw [fee] at r
  have m : Set.MapsTo p delta (box ![d, d, d+g.ang, g.ang] (p 0)) := by
    intro t ht j
    refine (hp.moves ht j).mono ?_
    fin_cases j
    · exact v
    · exact v
    · change d + 1.01 * d ≤ 1.01 * (2 * d)
      karith [p0]
    · exact u
  obtain ⟨a, ma, eq, link⟩ := r m
  exact ⟨a, ⟨_, ma⟩, eq, link⟩

private theorem enters {τ b} (hp : s.i.Path s.o.isSome p) (hτ : τ ∈ delta)
    (vb : s.screen.sees b) (e : s.chart.pos b = s.i.ann.pocketChart (p τ)) :
    ∃ a, s.Movie a ∧ a τ = b ∧ ∀ t ∈ delta, s.chord.cart (a t) = s.i.ann.pocketChart (p t) := by
  have v : 0 < s.chord.wing.chart.light b := by rw [← s.eq]; exact vb.pos
  have wb := (s.route.light v).1
  rw [chart, s.eq, (s.route.collision wb).pos] at e
  cases n : s.o.isSome with
  | false => rw [n] at hp; exact inspect n hτ hp wb e
  | true =>
    rw [Path, ite_eq_left n] at hp
    obtain ⟨band, g, A, probe, legit⟩ := hp
    exact enter hτ probe legit (band hτ) wb e

private theorem cuts [ElemTheory] (hp : s.i.Path s.o.isSome p) :
    Arc (fun t => s.kit.cut (s.i.ann.pocketChart (p t))) := by
  cases n : s.o.isSome with
  | false =>
    rw [Path, n, ite_eq_right (by decide)] at hp
    have l (t) (ht : t ∈ delta) : s.i.h.level (s.i.ann.pocketChart (p t)) = p t 2 :=
      Door.level_chart s.credible.regular (hp.pocket ht)
    apply s.i.cut_arc s.o ((hp.arc.apply 2).congr fun _ ht => (l _ ht).symm)
    intro t ht r hr _
    rw [l _ ht, l _ zero_mem_delta]
    rw [n] at hr
    refine (hp.moves ht 2).mono (hr.trans ?_)
    change Depth.W s.i.y.x ≤ 1.01 * _
    eprice [s.i.y.pos]
  | true =>
    rw [Path, ite_eq_left n] at hp
    obtain ⟨band, g, A, probe, legit⟩ := hp
    exact s.credible.cut_probe s.o probe band legit

variable (s)

theorem legal : s.wing.Legal s.gear s.chord.model := by
  rw [s.eq]
  exact s.tuned.legal s.fits (fun _ _ => rfl)

theorem quality (ρ : Type) [Finite ρ] :
    Wing.Quality s.gear (fun _ : ρ → K => s.wing) := by
  rw [s.eq]
  exact s.tuned.quality s.fits _

theorem b_pos : 0 < s.gear.b := by
  have p : 0 < Depth.D0 s.i.y.x := by eprice [s.i.y.pos]
  exact mul_pos (show (0 : ℝ) < 2.01 by karith)
    (p.trans_le (s.credible.ready.fee_lower s.h.band))

theorem eta_pos : 0 < s.gear.η := by
  change _ < 1000 * s.i.cost
  eprice [s.i.y.pos]

variable [ChartTheory]

theorem rich : s.chart.Rich s.gear.b s.gear.η := by
  rw [chart, s.eq]
  exact (ChartTheory.chartVision (s.tuned.chart s.fits.fee Unit)
    s.b_pos.le s.eta_pos.le).rich 0

theorem view :
    Warp.Vision s.gear.b 0 (fun _ : Unit → K => s.chart) (fun _ => s.warp) :=
  ChartTheory.warpVision (s.quality Unit).warp s.b_pos.le le_rfl

theorem richWarp : s.warp.Rich s.gear.b 0 s.chart := s.view.rich 0

variable [ElemTheory]

theorem ok : s.screen.OK s.i.area (s.i.paths s.o.isSome) where
  rich := ⟨_, _, s.rich⟩
  cover va := s.lamp _ ⟨_, va.pos, rfl⟩
  flare n {a} ha _ :=
    ((flare_uniform n).hol _).arc ha.1.light.arc fun _ ht => ha.1.light.delta ht
  trace := by
    rintro _ ⟨p, hp, rfl⟩ τ hτ b vb e
    obtain ⟨a, m, eq, l⟩ := enters hp hτ vb e
    have r := fun t ht => (m.pos ht).trans (l t ht)
    exact ⟨a, ⟨m, (cuts hp).congr (fun _ ht => congrArg _ (r _ ht).symm)⟩,
      m.flood hτ (eq.symm ▸ vb), r⟩

variable [ArcTheory] {β ρ : Type}

theorem admits {A : Ground β ρ → Prop} (h : s.i.Buys s.o.isSome A)
    {f} (hf : s.screen.Spark f) :
    Chart.Admits (fun _ _ => s.chart) A (fun _ z => f z.2) :=
  fun n => ⟨_, h _ (s.credible.material_of_test (hf.field s.ok (n + 1))),
    fun _ _ _ v => (hf.agrees s.ok v).symm⟩

theorem admits_flare {A : Ground β ρ → Prop} (h : s.i.Buys s.o.isSome A)
    (n : ℕ) :
    A (fun _ z => flare n (s.chart.pad z.2)) := by
  apply h (fun x => flare n (s.screen.c.pad x))
  rw [← s.screen.field_one]
  exact s.credible.material_of_test ((Screen.Spark.const _).field s.ok _)

end May

end Issue

/-!
## Swatch — More coupon calculus
-/

namespace Shell.Screen.Spark

variable [Zoom] {s : Screen}
open scoped Matrix

variable [ArcTheory]

theorem mul {f g : Coord K → K} (h : s.Spark f) (k : s.Spark g) :
    s.Spark (fun a => f a * g a) :=
  (h.pair k).poly _ (Hol.id.fst.mul Hol.id.snd)

theorem abs [ElemTheory] {f : Coord K → K} (h : s.Spark f)
    (p : ∀ a ∈ s.paths, s.Lit a → ∃ r, ∀ t ∈ delta, ExactPrice r (f (a t))) :
    s.Spark (fun a => |f a|) := by
  simp only [← K.sqrt_sq_eq_abs, sq]
  refine (h.mul h).sqrt fun a ha la => ?_
  obtain ⟨r, hr⟩ := p a ha la
  exact ⟨r+r, fun t ht => (hr t ht).mul (hr t ht)⟩

variable {n : Type} [Fintype n]

theorem apply {f : Coord K → n → K} (h : s.Spark f) (j) :
    s.Spark (fun a => f a j) :=
  h.poly _ (Hol.id.apply j)

variable {f : Coord K → Matrix n n K}

theorem entry (h : s.Spark f) (i j) :
    s.Spark (fun a => f a i j) :=
  h.poly _ (Hol.id.entryZ i j)

variable [DecidableEq n]

theorem det (h : s.Spark f) : s.Spark (fun a => (f a).det) :=
  h.poly _ Hol.id.detZ

theorem inverse (h : s.Spark f) (nz : ∀ a ∈ s.footprint, (f a).det ≠ 0)
    (p : ∀ a ∈ s.paths, s.Lit a → ∃ r, ∀ t ∈ delta, ExactPrice r (f (a t)).det) :
    s.Spark (fun a => (f a)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((h.det.inv nz p).pair h).poly _ (Hol.id.fst.smul Hol.id.snd.adjugateZ)

theorem star {f : Coord K → KC} (h : s.Spark f) : s.Spark (fun a => star (f a)) :=
  h.poly (fun z => starRingEnd _ z) (fun _ ha _ => by
    simpa only [arc_kc_iff, KC.conj_re, KC.conj_im] using And.intro ha.re ha.im.neg)

end Shell.Screen.Spark

/-!
## Jac — Coupons: Jacobians

Along a sector path, the chart Jacobian is analytic with small
variation. Its inverse is cheap enough that relative transition
matrices go both ways for free. Thus the price of its determinant
is constant along the path, so the absolute determinant and the
inverse are analytic too.
-/

namespace Issue

variable [Zoom] [Request] [Design] [Forecast]

namespace May

open Shell Wx
open scoped Matrix

section
omit [Request] [Design] [Forecast]

private def join (a : Coord K) : K4 := Fin.snoc a.1 a.2

private def splitV (v : K4) : Coord K := (fun j => v j.castSucc, v 3)

private theorem split_join (a : Coord K) : splitV (join a) = a := by
  ext j
  · simp [splitV, join]
  · change join a (Fin.last 3) = _
    rw [join, Fin.snoc_last]

private theorem join_price {a p} (h : Price p a) : Price p (join a) :=
  price_pi_iff.mpr (Fin.lastCases
    (by rw [join, Fin.snoc_last]; exact (price_prod_iff.mp h).2)
    (fun j => by
      rw [join, Fin.snoc_castSucc]
      exact price_pi_iff.mp (price_prod_iff.mp h).1 j))

private theorem split_sum (v : K4) : splitV v = ∑ j, v j • Wing.unit j := by
  ext j
  · simp [splitV, Wing.unit, Prod.fst_sum, Finset.sum_apply]
  · simp [splitV, Wing.unit, Prod.snd_sum]

private theorem split_hol : Hol splitV Set.univ :=
  (hol_pi_iff.mpr fun j => Hol.id.apply j.castSucc).pair (Hol.id.apply 3)

theorem lifts_dif [TransferTheory] [FilterTheory] {B S : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [Reps B S] [RepsCart B S]
    {f : Coord K → B} {w : ℝ} (h : UniformZ w f) (d) :
    Lifts (fun x => difZ f x d) :=
  (h.lifts.difZ_local (fun x _ => ⟨Set.subset_univ _, h.hol x⟩)).comp
    (.pair .id (.const d)) (fun _ _ => ⟨trivial, trivial⟩)

/-- Price0 determinant transition without determinant expansion. -/
private theorem det_change {A B : Geo.Mat K} {η r}
    (a : ExactPrice r A.det) (b : B.det ≠ 0)
    (pa : Price (-η) A⁻¹) (pb : Price (-η) B⁻¹)
    (p : Price η (B - A)) :
    ExactPrice r B.det := by
  have ratio {A B : Geo.Mat K} (a : A.det ≠ 0) (pa : Price (-η) A⁻¹)
      (p : Price η (B - A)) : Price 0 (B.det / A.det) := by
    have q : Price 0 (B * A⁻¹) := by
      have h := p.matMul pa
      rw [add_neg_cancel, sub_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr a)] at h
      exact sub_add_cancel (B * A⁻¹) 1 ▸ h.add Price.one
    simpa only [mul_zero, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      div_eq_mul_inv] using q.detZ
  zprice [ratio a.ne_zero pa p, ratio b pb p.sub_symm, a, b]

end

variable [Camera] [Flute] [Pen.Press]

abbrev Jacob (s : May) := s.i.roll.jac s.h

variable [ChartTheory] [ArcTheory] (s : May)

private theorem jac_split (a v) :
    s.Jacob a *ᵥ v = difZ s.chart.pos a (splitV v) := by
  have h : HolAt s.chart.pos a := ⟨_, s.rich.pos.hol a⟩
  rw [split_sum, h.difZ_dir_sum]
  simp_rw [h.difZ_dir_smul]
  ext i
  rw [Finset.sum_apply]
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ (v j)

private theorem jac_join (a v) :
    s.Jacob a *ᵥ join v = difZ s.chart.pos a v := by rw [jac_split, split_join]

private theorem jac_inverse {a} (ha : s.screen.sees a) (v) :
    s.Jacob a *ᵥ join (s.chart.inverse (s.chart.pos a) v) = v := by
  rw [jac_join, s.rich.pos_inv ha.pos]

theorem jac_unit {a} (ha : s.screen.sees a) :
    IsUnit (s.Jacob a).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  exact fun v => ⟨_, s.jac_inverse ha v⟩

private theorem jac_inv_apply {a} (ha : s.screen.sees a) (v) :
    (s.Jacob a)⁻¹ *ᵥ v = join (s.chart.inverse (s.chart.pos a) v) := by
  conv_lhs => rw [← s.jac_inverse ha v, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (s.jac_unit ha), Matrix.one_mulVec]

theorem jac_inv_price {a} (ha : s.screen.sees a) :
    Price (-s.gear.η) (s.Jacob a)⁻¹ := by
  let x := s.chart.pos a
  have pad : 0 < s.chart.pad x := ha.pos.trans_eq (s.rich.pad_at ha.pos).symm
  refine price_matrix_iff.mpr fun i j => ?_
  let v : K4 := Pi.single j 1
  have pv : Price 0 v :=
    price_pi_iff.mpr fun k => by
      by_cases e : k = j
      · subst k; rw [show v j = 1 from Pi.single_eq_same ..]; exact Price.one
      · rw [show v k = 0 from Pi.single_eq_of_ne e _]; exact Price.zero
  change Price _ ((s.Jacob a)⁻¹.col j i)
  rw [← Matrix.mulVec_single_one, s.jac_inv_apply ha]
  refine price_pi_iff.mp (join_price ?_) i
  unfold DSL.Chart.inverse
  refine Price.sum fun k _ => ?_
  change Price _ (s.chart.share k x • _)
  rcases (s.rich.share k x).1.eq_or_lt with h|h
  · rw [← h, zero_smul]
    exact Price.zero
  have q : Price 0 (s.chart.share k x) :=
    Price.one.of_abs_le (by rw [abs_one, abs_of_pos h]; exact (s.rich.share k x).2)
  simpa only [zero_add] using q.smul (s.rich.dif_back pad h pv)

omit [ChartTheory] [ArcTheory] in
private theorem Jacob_eq : s.Jacob = chartJac s.chord := by
  unfold Jacob Roll.jac Roll.chart
  rw [s.wing_eq]

private theorem jac_exact {a : K → Coord K} (la : a ∈ s.screen.paths)
    (ha : s.screen.Lit a) :
    ∃ r, ∀ t ∈ delta, ExactPrice r (s.Jacob (a t)).det := by
  have b := ha _ zero_mem_delta
  obtain ⟨r, m⟩ := exists_exact (s.jac_unit b).ne_zero
  refine ⟨r, fun t ht => det_change m (s.jac_unit (ha t ht)).ne_zero
    (s.jac_inv_price b) (s.jac_inv_price (ha t ht)) ?_⟩
  obtain ⟨g, h⟩ := la.1
  rw [s.Jacob_eq]
  refine ((s.route.see h).jac_high t ht).price.mono ?_
  change 1000 * s.i.cost ≤ _
  eprice [s.i.y.pos]

variable [TransferTheory] [FilterTheory]

omit [ArcTheory] in
theorem sp_jac : s.screen.Spark s.Jacob where
  lifts := LiftsOn.matrix fun i j =>
    ((lifts_dif s.rich.pos (Wing.unit j)).apply i).restrict _
  deck := by
    intro a b ha hb e
    have d : difZ (s.i.roll.chart s.h).pos a = difZ (s.i.roll.chart s.h).pos b :=
      s.rich.deck_dif ⟨ha.pos, hb.pos, e⟩
    rw [Jacob, Roll.jac, Roll.jac, d]
  on := by
    intro a la _
    obtain ⟨g, h⟩ := la.1
    rw [s.Jacob_eq]
    exact (s.route.see h).jac

theorem sp_inv_jac : s.screen.Spark (fun a => (s.Jacob a)⁻¹) :=
  s.sp_jac.inverse (fun _ h => (s.jac_unit h).ne_zero) (fun _ => s.jac_exact)

theorem sp_abs_det [ElemTheory] : s.screen.Spark (fun a => |(s.Jacob a).det|) :=
  s.sp_jac.det.abs (fun _ => s.jac_exact)

theorem sp_dpos (d) : s.screen.Spark (fun a => difZ s.chart.pos a d) := by
  simp only [← s.jac_join]
  exact s.sp_jac.poly _ (Hol.id.mulVecZ (.const _))

theorem sp_inverse (v) :
    s.screen.Spark (fun a => s.chart.inverse (s.chart.pos a) v) := by
  refine (s.sp_inv_jac.poly (fun m => splitV (m *ᵥ v))
    (split_hol.comp (Hol.id.mulVecZ (.const v)) (fun _ _ => trivial))).congr ?_
  intro a ha
  change splitV _ = _
  rw [s.jac_inv_apply ha, split_join]

end May

end Issue

/-!
## Install — Installing ruling geometry

Combines screen criterion with warp information through sector
motion. For stretch, use reciprocal slope derivative. For band
tests, it matters that along the motion, slope and
g-slope change even less than required for the probe frequencies.
-/

namespace Issue

variable [Zoom] [Request] [Design] [Forecast]

namespace May

open Shell Wx
open scoped Matrix

variable [Camera] [Flute] [Pen.Press]

namespace Movie

variable {s : May} {a : K → Coord K} (w : s.Movie a)
include w

theorem arc : Arc a :=
  let ⟨_, h⟩ := w
  h.arc

theorem slope : Drift (extra s.i.y) (s.warp.slope ∘ a) := by
  obtain ⟨_, h⟩ := w
  have d := (s.route.see h).slope
  rw [warp, s.eq]
  exact ⟨d.arc, fun ht => (d.delta ht).mono (by karith [h.upper])⟩

theorem gSlope : Drift (extra s.i.y) (s.warp.gSlope ∘ s.warp.bend ∘ a) := by
  obtain ⟨_, h⟩ := w
  have d := (s.route.see h).gSlope
  rw [warp, s.eq]
  exact ⟨d.arc, fun ht => (d.delta ht).mono (by karith [h.upper])⟩

theorem limit (side) : Drift 0 (s.warp.limit side ∘ s.warp.bend ∘ a) := by
  obtain ⟨_, h⟩ := w
  rw [warp, s.eq]
  cases side with
  | plus => exact (s.route.see h).plus
  | minus => exact (s.route.see h).minus

/-- A small constant displacement of the plot is still a plot. -/
theorem nudge (v : Coord K) :
    ∀ᶠ e : K in nhdsZ 0, s.Movie (fun t => a t + e • v) := by
  obtain ⟨g, h⟩ := w
  obtain ⟨r, p⟩ := ZoomCalc.exists_price v
  filter_upwards [eventually_high_nhdsZ (x := (0 : K)) (10 * g.ang - r)] with e he
  rw [sub_zero] at he
  refine ⟨g, (s.route.see h).nudge (h.arc.add (.const _)) (fun t _ => ?_)⟩
  have hv := he.smul_price p
  rwa [add_sub_cancel_left, ← sub_add_cancel (10 * g.ang) r]

theorem stretch [ChartTheory] [ArcTheory] :
    Arc (s.warp.stretch ∘ s.warp.bend ∘ a) := by
  have d (t) : HolAt s.warp.slope (a t) := ⟨_, s.richWarp.slope.hol _⟩
  have j (t) : ExactPrice (-s.chord.fee) (difZ s.warp.slope (a t) (0, 1)) := by
    rw [warp, s.eq]
    exact s.tuned.fine.slope _
  have b : Arc (fun t => difZ s.warp.slope (a t) (0, 1)) :=
    arc_of_hasDifZ (fun t _ => (d t).hasDifZ _)
      ((w.nudge _).mono fun _ l => l.slope.arc)
  simpa only [s.richWarp.slope_dif, inv_inv] using! b.inv (fun t _ => (j t).price) (j 0).low

end Movie

variable (s : May)

abbrev palette (β ρ : Type) (H : ℝ) : Palette β ρ :=
  (Unary.pump s.skin s.h 0).palette H

theorem palette_quality (β ρ) [Finite ρ] {H} (h : 0 ≤ H) :
    (s.palette β ρ H).Quality s.gear.b s.gear.η 0 where
  band := h
  nonneg := s.b_pos.le
  fee := s.eta_pos.le
  cost_nonneg := le_rfl
  warp _ := (s.quality ρ).warp
  chart _ := by
    change Chart.Quality _ _ (fun _ : ρ → K => s.wing.chart)
    rw [s.eq]
    exact s.tuned.chart s.fits.fee _

variable [ChartTheory]

theorem vision : (s.palette Unit Unit 0).Vision s.gear.b s.gear.η 0 :=
  ChartTheory.vision (s.palette_quality _ _ le_rfl)

theorem sp_slope : s.screen.Spark s.warp.slope :=
  ⟨s.richWarp.slope.lifts.restrict _,
    fun va vb e => s.richWarp.deck_slope ⟨va.pos, vb.pos, e⟩,
    fun ha _ => ha.1.slope.arc⟩

theorem lifts_bend : Lifts s.warp.bend :=
  LiftsOn.id.fst.pair s.richWarp.slope.lifts

theorem sp_g : s.screen.Spark (s.warp.g ∘ s.warp.bend) where
  lifts := (s.lifts_bend.post s.richWarp.g.lifts).restrict _
  deck va vb e := s.richWarp.deck_g ⟨va.pos, vb.pos, e⟩
  on := by
    intro a ha _
    obtain ⟨g, l⟩ := ha.1
    rw [warp, s.eq]
    exact (s.route.see l).g_bend.arc

theorem sp_stretch [ArcTheory] : s.screen.Spark (s.warp.stretch ∘ s.warp.bend) :=
  ⟨(((LiftsOn.const (0 : Unit → K)).pair s.lifts_bend).post s.view.stretch.lifts).restrict _,
    fun va vb e => s.vision.deck_stretch (b := ()) (v := 0) ⟨va.pos, vb.pos, e⟩,
    fun ha _ => ha.1.stretch⟩

theorem sp_gSlope : s.screen.Spark (s.warp.gSlope ∘ s.warp.bend) :=
  ⟨(((LiftsOn.const (0 : Unit → K)).pair s.lifts_bend).post s.view.gSlope.lifts).restrict _,
    fun va vb e => s.vision.deck_gSlope (b := ()) (v := 0) ⟨va.pos, vb.pos, e⟩,
    fun ha _ => ha.1.gSlope.arc⟩

theorem sp_limit (side n) :
    s.screen.Spark (flare n ∘ s.warp.limit side ∘ s.warp.bend) where
  lifts :=
    ((s.lifts_bend.post (s.richWarp.limit side).lifts).post (flare_uniform n).lifts).restrict _
  deck va vb e := by
    refine congrArg (flare n) ?_
    cases side
    · exact s.richWarp.deck_plus ⟨va.pos, vb.pos, e⟩
    · exact s.richWarp.deck_minus ⟨va.pos, vb.pos, e⟩
  on ha _ :=
    have d := ha.1.limit side
    ((flare_uniform n).hol _).arc d.arc fun _ ht => d.delta ht

variable [ElemTheory] [ArcTheory]
variable {β ρ : Type} {A : Ground β ρ → Prop} (h : s.i.Buys s.o.isSome A)

include h

theorem band {f} (hf : s.screen.Spark f)
    (dr : ∀ a, s.Movie a → Drift (extra s.i.y) (f ∘ a)) (H) :
    DSL.Band (extra s.i.y) ((s.palette β ρ H).Allows A) (fun _ z => f z.2) where
  val := s.admits h hf.ofK
  phase {ξ} q := s.admits h (((Screen.Spark.const ξ).mul hf).phase (by
    intro a ha _ t ht
    rw [← mul_sub]
    simpa only [neg_add_cancel] using! q.mul ((dr a ha.1).delta ht).price))

variable [TransferTheory] [FilterTheory]

theorem installed (H) :
    (s.palette β ρ H).Installed (extra s.i.y) A where
  pad := s.admits_flare h
  jac d i := s.admits h ((s.sp_dpos d).apply i).ofK
  inv_fst v i :=
    s.admits h ((s.sp_inverse v).poly _ (Hol.id.fst.apply i)).ofK
  inv_snd v := s.admits h ((s.sp_inverse v).poly _ Hol.id.snd).ofK
  stretch := s.admits h s.sp_stretch.ofK
  limit side n := s.admits h (s.sp_limit side n)
  slope := s.band h s.sp_slope (fun _ m => m.slope) H
  g := s.admits h s.sp_g.ofK
  gSlope := s.band h s.sp_gSlope (fun _ m => m.gSlope) H

end May

end Issue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
