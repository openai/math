module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pouch.PouchBare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Cashbox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Harp.Harp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Gateway.WaveHymnal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Chance.WaveMill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket

/-!
# Operator alignment and unison through detuning

Part of the `Dusk` solver. Intertwining identities, the station nonlinear
feedback equation, supporting pay and rigidity statements. Together they
verify the information that is exported on the shorter "sheet" of a sweep,
under `ProgramNotes` hypotheses (to be checked after assembling).

In particular, `StageLeft` gives the feedback law on the clean degrees.
This law and individual station tickets suffice to inductively recover
field properties not immediately transported by the global solver (e.g.
stronger regularity on detuning rows, and agreement after layout changes).
This supports the use of sheets without exporting the implementation in
solver hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Pressure test

At a test point, naturality of the linear density operator rewrites it
on an increment as an operator on cylindrical waves. Pulling the pocket
jet commutes with evaluation, and the plays calculus identifies bands of
the jet with packed jets of the bands.

These identities are also used to test nonlinear accounting on the acting
slab.
-/

section
open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]
open Filter Cal

namespace Pouch

section

omit [Request] [Design] [Forecast]
variable [ArcTheory] {g : MF} {x : K4}

private theorem dm (h : HolAt g x) (i a b) :
    EE.Spot.dm g x i a b = difZ g x (Pi.single i 1) a b :=
  by
    let h₁ : HolAt (fun y a b => g y a b) x := h
    exact ((h₁.apply a).difZ_apply b _).trans
      (congrFun (h₁.difZ_apply a _) b)

private theorem ddm (h : HolAt g x) (i j a b) :
    EE.Spot.ddm g x i j a b =
      difZ (fun v => difZ g v (Pi.single j 1)) x (Pi.single i 1) a b := by
  have h' := h.holAt_difZ_const (Pi.single j 1)
  rw [← dm h']
  exact difZ_congr (h.eventually.mono fun _ hv => dm hv _ _ _) _

end

variable [ArcTheory]

/-- Reading the pocket jet of a field expressed on the cylinder.
It suffices to be given a germ identification of fields; we make
no choices of derivative extensions. -/
theorem jet_eval {c : Chance} {θ a} {g : MF} {u} {F}
    (h : HolAt g u)
    (e : g =ᶠ[nhdsZ u] fun v => F (eval c θ a v)) :
    jet g u = c.jet F (eval c θ a u) := by
  simp only [jet, Chance.jet, Prod.mk.injEq]
  refine ⟨eq_of_eventuallyEq_nhdsZ e, ?_, ?_⟩
  · funext i
    apply Matrix.ext; intro p q
    rw [dm h, dx_eval, difZ_congr e]
  · funext i j
    apply Matrix.ext; intro p q
    rw [ddm h, dx_eval]
    rw [difZ_congr (g := fun v => Spool.dx c j F (eval c θ a v))]
    filter_upwards [eventually_eventually_nhdsZ e] with v hv
    exact (difZ_congr hv _).trans (dx_eval ..).symm

end Pouch

namespace Chance

abbrev InMeter (c : Chance) (u : K4) := Price (0.270 * c.ω) (u 2)

variable {c : Chance} {u : K4}

theorem InMeter.near (h : c.InMeter u) :
    ∀ᶠ v in nhdsZ u, c.InMeter v := by
  filter_upwards [eventually_high_nhdsZ (0.270 * c.ω)] with v hv
  have d : Price (0.270 * c.ω) (v 2 - u 2) := (high_pi_iff.mp hv 2).price
  simpa only [sub_add_cancel] using d.add h

namespace Valid
variable (v : c.Valid)
include v

theorem meter_domain (hu : c.InMeter u) : u ∈ Pouch.domain c.b :=
  v.regular.quiet_near (v.quiet_depth (hu.high (by eprice [c.y.pos])))

theorem meter_band (hu : c.InMeter u) : u ∈ c.b.pocketBand :=
  v.regular.near_wide (v.meter_domain hu)

theorem meter_gp [PocketTheory] (hu : c.InMeter u) (a) :
    c.b.gPocket u = c.gp (c.place a u) := by
  have e : mid (c.place a u) = slide (-(u 0)) (-(u 1)) u := by
    ext i
    fin_cases i <;> simp [mid, slide, place]
  rw [gp, e]
  exact (v.regular.pocket_slide (v.meter_band hu) _ _).symm

theorem meter_pull [PouchTheory] [ArcTheory] (hu : c.InMeter u) {m : MF}
    (h : HolAt m (c.b.pocketChart u)) :
    HolAt (Pouch.pull c.b m) u := by
  have r := Pouch.rates v.regular
  have p := h.comp (show HolAt c.b.pocketChart u from
    ⟨_, r.chart.hol _ (v.meter_domain hu)⟩)
  have g : HolAt (Pouch.matrix c.b) u :=
    ⟨_, r.matrix_rate.hol _ (v.meter_domain hu)⟩
  have t : HolAt (fun z => (Pouch.matrix c.b z)ᵀ) u := by
    have g' : HolAt (fun z i j => Pouch.matrix c.b z i j) u := g
    exact holAt_pi_iff.mpr fun i => holAt_pi_iff.mpr fun j => (g'.apply j).apply i
  exact (HolAt.const _).smul' ((t.mul p).mul g)

end Valid
end Chance

namespace Wave

/-- A studio whose venue covers the pocket reference meter. -/
structure Meter (f : Gateway) (s : Studio) (Λp : KC) : Prop where
  valid : f.c.Valid
  specs : s.Specs
  cosm : Pouch.cosm f.c.b s.Λ = Λp
  venue {u} : f.c.InMeter u → ∀ a,
    s.venue a =ᶠ[nhdsZ (f.c.b.pocketChart u)] Soft.venue f.c.emit

variable {f : Gateway}

omit [Request] [Design] [Forecast] in
private theorem nice_of_hol {g : MF} {x} (h : HolAt g x) : niceM g x := by
  change HolAt (fun y i j => g y i j) x at h
  intro i j
  exact (h.apply i).apply j

namespace Meter
variable {s : Studio} {Λp : KC} (m : Meter f s Λp)
include m

theorem hol (a x) : HolAt (s.venue a) x :=
  ⟨_, (m.specs.venue_uniform a).hol x⟩

theorem metric (a x) : EE.Spot.IsMetricAt (s.venue a) x where
  nice := nice_of_hol (m.hol a x)
  eventually_isSymm := Eventually.of_forall fun _ => (m.specs.venue_background _ _).symmetric
  det_ne := by
    intro z
    have g := (m.specs.venue_background a x).negative
    rw [z] at g
    simp at g

variable [PouchTheory] [PocketTheory] {u : K4}

theorem pull (hu : f.c.InMeter u) (a b) :
    Pouch.pull f.c.b (s.venue a) u = f.c.met (f.c.place b u) := by
  have h := Pouch.sound m.valid.regular (m.valid.meter_band hu)
  rw [Pouch.pull, eq_of_eventuallyEq_nhdsZ (m.venue hu a)]
  unfold Chance.met
  rw [← m.valid.meter_gp hu b]
  exact h.pull_cart

theorem volume (hu : f.c.InMeter u) (a b) :
    Raw.vol (Pouch.pull f.c.b (s.venue a)) u = f.c.volume (f.c.place b u) := by
  have h := Pouch.sound m.valid.regular (m.valid.meter_band hu)
  have g := h.pull_det (m.specs.venue_background a _).negative
  have e : (Pouch.pull f.c.b (s.venue a) u).det =
      ((f.c.gp (f.c.place b u)).det : KC) := by
    rw [m.pull hu a b]
    exact ((algebraMap K KC).map_det _).symm
  rw [e] at g
  rw [Raw.vol, e, ← KC.ofK_neg]
  exact KC.sqrt_ofK (neg_pos.mpr (by simpa using g))

variable [ArcTheory]

theorem spot (hu : f.c.InMeter u) (a b) :
    Pouch.jet (Pouch.pull f.c.b (s.venue a)) u = f.c.spot (f.c.place b u) :=
  (Pouch.jet_eval (θ := 0) (a := b)
    (m.valid.meter_pull hu (m.hol a _))
    (hu.near.mono fun _ hv => m.pull hv a b)).trans
      (f.c.jet_place f.c.met (eval f.c 0 b u))

end Meter

open Pict

/-- A Cartesian line which reads back on the cylinder. -/
structure Heard (f : Gateway) (G : TLine) : Prop where
  hol (k x) : HolAt (G k) x
  read {u} : f.c.InMeter u → ∀ t θ a,
    Pouch.pull f.c.b (G (pack t θ a)) u = cov f G t (eval f.c θ a u)

namespace Heard
variable {G : TLine}

theorem of_width {r} (width : Width r G)
    (read : ∀ {u}, f.c.InMeter u → ∀ t θ a,
      Pouch.pull f.c.b (G (pack t θ a)) u = cov f G t (eval f.c θ a u)) :
    Heard f G where
  hol k x := ⟨r, (width.hol (k, x)).comp ((Hol.const k).pair Hol.id) fun _ h =>
    high_prod_iff.mpr ⟨mem_disc_self, h⟩⟩
  read := read

theorem jet [ArcTheory] [PouchTheory] (h : Heard f G)
    (v : f.c.Valid) {u} (hu : f.c.InMeter u) (t θ a) :
    Pouch.jet (Pouch.pull f.c.b (G (pack t θ a))) u =
      f.c.jet (cov f G t) (eval f.c θ a u) :=
  Pouch.jet_eval (v.meter_pull hu (h.hol _ _)) (hu.near.mono fun _ hv => h.read hv t θ a)

end Heard

namespace Meter
variable {s : Studio} {Λp : KC} (m : Meter f s Λp)
variable [PouchTheory] [PocketTheory] [ArcTheory] {G : TLine}
include m

/-- Exact reading of a linear density on the pocket cylinder. -/
theorem den_lin (h : Heard f G) (sym : Symm G) (t)
    {z : Cyl} (hz : z.2.2 ∈ f.arena) :
    den f (Pict.lin s G) t z = Bare.linearMap Λp (f.c.volume z.2.2)
      (f.c.spot z.2.2) (f.c.jet (cov f G t) z) := by
  let u := mid z.2.2
  let a := Spool.sky z
  let k := pack t z.1 a
  have hu : f.c.InMeter u := hz
  have e : eval f.c z.1 a u = z := eval_sky ..
  have e' : f.c.place a u = z.2.2 := congrArg (fun z => z.2.2) e
  have p := Pouch.sound m.valid.regular (m.valid.meter_band hu)
  let b := Pict.sky k
  refine (p.pull_L s.Λ (m.metric b _) (m.specs.venue_background b _).negative
    (nice_of_hol (h.hol k _)) (Eventually.of_forall (sym k))).symm.trans ?_
  change Bare.linearMap (Pouch.cosm f.c.b s.Λ)
    (Raw.vol (Pouch.pull f.c.b (s.venue b)) u)
    (Pouch.jet (Pouch.pull f.c.b (s.venue b)) u)
    (Pouch.jet (Pouch.pull f.c.b (G (pack t z.1 a))) u) = _
  rw [m.cosm, m.volume hu b a, m.spot hu b a, h.jet m.valid hu, e, e']

theorem band_lin [FourierTheory] [ElemTheory] {n w t}
    (h : Heard f G) (sym : Symm G)
    (hn : n ≤ f.c.wall)
    {A : Set Place} (sub : A ⊆ f.arena) (st : f.road.Stage A w)
    (wh : f.road.Wheels A w n (cov f G t))
    {p} (hp : p ∈ A) {ℓ} (tk : f.road.Tickets ℓ) :
    f.road.band ℓ (den f (Pict.lin s G) t) p =
      lin f Λp ℓ (f.road.band ℓ (cov f G t)) p := by
  let L := Bare.linearMap Λp (f.c.volume p) (f.c.spot p)
  have eq : (Road.onCyl {p}).EqOn (den f (Pict.lin s G) t)
      (fun z => L (f.c.jet (cov f G t) z)) := by
    intro z hz
    change z.2.2 = p at hz
    subst p
    exact m.den_lin h sym _ (sub hp)
  rw [Road.band_congr eq ℓ (Set.mem_singleton p), Road.band_linear]
  exact congrArg L ((wh.jet st hn).2 ℓ tk hp)

end Meter

end Wave

namespace Pouch

omit [Request] [Design] [Forecast]
variable {g g' : MF} {x : K4}

theorem jet_congr (e : g =ᶠ[nhdsZ x] g') : jet g x = jet g' x := by
  have dm : ∀ᶠ y in nhdsZ x, EE.Spot.dm g y = EE.Spot.dm g' y := by
    filter_upwards [eventually_eventually_nhdsZ e] with y hy
    funext i; apply Matrix.ext; intro a b
    exact difZ_congr (hy.mono fun _ h => congrArg (fun m => m a b) h) _
  simp only [jet, Prod.mk.injEq]
  refine ⟨eq_of_eventuallyEq_nhdsZ e, eq_of_eventuallyEq_nhdsZ dm, ?_⟩
  funext i j; apply Matrix.ext; intro a b
  exact difZ_congr (dm.mono fun _ h => congrArg (fun m => m j a b) h) _

theorem L_venue (e : g =ᶠ[nhdsZ x] g') (Λ : KC) (h : MF) :
    Raw.L Λ g h x = Raw.L Λ g' h x := by
  change Bare.linear Λ (Raw.vol g x) (jet g x) (jet h x) =
    Bare.linear Λ (Raw.vol g' x) (jet g' x) (jet h x)
  rw [jet_congr e, Raw.vol, Raw.vol, eq_of_eventuallyEq_nhdsZ e]

end Pouch

namespace Wave.Harp.Reply

variable {f : Gateway} {Λ : K} {F G : TLine} (r : Reply f Λ F G)
include r

theorem level (t : K) (z : Cyl) :
    G (pack t z.1 (sky z)) = G (pack t 0 (sky (origin z.2.2))) := by
  have e : sky z = sky (origin z.2.2) + Pi.single 1 z.2.1 := by
    ext i
    fin_cases i <;> simp [origin, sky]
  rw [e]
  exact r.quiet ..

theorem cov_eq (t : K) (z : Cyl) :
    cov f G t z = cov f G t (origin z.2.2) := by
  rw [cov, r.level]
  rfl

variable {s : Studio} {Λp : KC} (m : Meter f s Λp) (lam : s.Λ = Λ)
include m lam

theorem den_eq (t : K) {z : Cyl} (hz : z.2.2 ∈ f.arena) :
    den f (Pict.lin s G) t z = den f (density f Λ G) t (origin z.2.2) := by
  have hu : f.c.InMeter (mid z.2.2) := hz
  rw [den, Pict.lin, Pict.venue, r.level, lam, Pouch.pullDen,
    Pouch.L_venue (m.venue hu _)]
  rfl

variable [FourierTheory] (w : f.Won)
include w
open Classical

omit m lam in
theorem band_cov (t) {ℓ} (tk : f.road.Tickets ℓ) :
    f.road.band ℓ (cov f G t) =
      if 0 = ℓ then fun p => cov f G t (origin p) else fun _ => 0 :=
  (congrArg (f.road.band ℓ) (funext (r.cov_eq t))).trans
    (Road.band_place w.keyed tk (fun p => cov f G t (origin p)))

theorem band_lin (t) {ℓ} (tk : f.road.Tickets ℓ) {p} (hp : p ∈ f.arena) :
    f.road.band ℓ (den f (Pict.lin s G) t) p =
      if 0 = ℓ then den f (density f Λ G) t (origin p) else 0 := by
  let g (p : Place) := den f (density f Λ G) t (origin p)
  have e : (Road.onCyl f.arena).EqOn (den f (Pict.lin s G) t) (fun z => g z.2.2) :=
    fun _ hz => r.den_eq m lam t hz
  rw [Road.band_congr e ℓ hp, Road.band_place w.keyed tk g]
  split <;> rfl

end Wave.Harp.Reply

namespace Pict.House.Lawful

variable {b : House} (v : b.Lawful)
include v

theorem meter_carriage {u} (hu : b.c.InMeter u) :
    b.c.b.pocketChart u ∈ b.carriage := by
  apply b.enters_carriage
  change |b.c.b.level _| ≤ _
  rw [Door.level_chart v.chance.regular (v.chance.meter_band hu)]
  have h := (hu.high (by eprice [b.c.y.pos])).abs_lt b.c.L_exact.low
  rw [abs_of_pos b.c.L_pos] at h
  exact h.le.trans (le_mul_of_one_le_left b.c.L_pos.le (by norm_num))

theorem meter {f : Gateway} (e : f.c = b.c) :
    Wave.Meter f b.blank b.lamP where
  valid := by rw [e]; exact v.chance
  specs := v.valid.blank.toSpecs
  cosm := by
    rw [Pouch.cosm, v.valid.lambda, v.lam, e, lamP, KC.ofK_mul, KC.ofK_pow]
    rfl
  venue hu a := by
    rw [e] at hu ⊢
    rw [v.valid.venue]
    filter_upwards [eventually_high_nhdsZ b.c.F75] with X h
    exact v.venue_carriage (v.carriage_width (v.meter_carriage hu) h) _

end Pict.House.Lawful

namespace Bare

omit [Request] [Design] [Forecast]
variable {σ : Type} [Finite σ] {d : MI σ}

omit [Zoom] in
theorem split_smaller {n} (hn : 2 ≤ n) {u} (hu : u ∈ splits d n) (i) :
    u i < d := by
  obtain ⟨e, ne⟩ := mem_splits.mp hu
  let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨j, hj⟩ := exists_ne i
  rw [← e, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact lt_add_of_pos_right _ <|
    (lt_of_le_of_ne (by simp) (ne j).symm).trans_le <|
      Finset.single_le_sum (fun _ _ => by simp) (by simp [hj])

variable [Theory] {g g' : Series σ Jet}

theorem nonlin_earlier (Λ v : KC) (hg : EE.IsMetric (g 0).1) (hd : d ≠ 0)
    (he : ∀ i < d, g i = g' i) :
    nonlin Λ v g d = nonlin Λ v g' d := by
  have z := he 0 (lt_of_le_of_ne (by simp) (Ne.symm hd))
  rw [expansion _ _ hg hd, expansion _ _ (z ▸ hg) hd]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun u hu => ?_
  have : (fun i => g (u i)) = fun i => g' (u i) :=
    funext fun i => he _ (split_smaller (Finset.mem_Icc.mp hn).1 hu i)
  rw [z, this]

theorem density_congr (Λ v : KC) (hg : EE.IsMetric (g 0).1) (hd : d ≠ 0)
    (he : ∀ i ≤ d, g i = g' i) :
    density Λ v g d = density Λ v g' d := by
  have h := nonlin_earlier Λ v hg hd (fun i hi => he i hi.le)
  rw [nonlin, nonlin, he 0 (by simp), he d le_rfl] at h
  exact sub_left_inj.mp h

end Bare

namespace Wave

variable (f : Gateway)
open Pict

omit [Request] [Design] [Forecast] in
private theorem pull_add (b : Ann K) (g h : MF) (x) :
    Pouch.pull b (g+h) x = Pouch.pull b g x + Pouch.pull b h x := by
  simp only [Pouch.pull, Pouch.cov, Pi.add_apply, mul_add, add_mul, smul_add]

theorem cov_zero (t) : cov f 0 t = 0 := by
  funext z; simp [cov, Pouch.pull, Pouch.cov]

theorem cov_add (F G : TLine) (t) : cov f (F+G) t = cov f F t + cov f G t :=
  funext fun _ => pull_add ..

theorem den_zero (t) : den f 0 t = 0 := by
  funext z; simp [den, Pouch.pullDen, Pouch.den]

theorem den_add (F G : TLine) (t) : den f (F+G) t = den f F t + den f G t := by
  funext z
  simp only [den, Pouch.pullDen, Pouch.den, Pi.add_apply, mul_add, add_mul, smul_add]

theorem den_sub (F G : TLine) (t) : den f (F-G) t = den f F t - den f G t := by
  rw [eq_sub_iff_add_eq, ← den_add, sub_add_cancel]

/-- Recording available on the central bench. -/
structure Filmed (G : TLine) : Prop extends Heard f G where
  bench (t) {z} : z ∈ f.onBench → HolAt (cov f G t) z

variable {f}

theorem Filmed.zero : Filmed f 0 where
  hol _ _ := .const _
  read _ t _ _ := by simp [Pouch.pull, Pouch.cov, cov_zero]
  bench _ _ _ := by rw [cov_zero]; exact .const _

theorem Filmed.add {F G} (h : Filmed f F) (g : Filmed f G) : Filmed f (F+G) where
  hol k x := (h.hol k x).add (g.hol k x)
  read hu _ _ _ := by rw [Pi.add_apply, pull_add, h.read hu, g.read hu, cov_add]; rfl
  bench t _ hz := by rw [cov_add]; exact (h.bench t hz).add (g.bench t hz)

/-! ## Recording the source equation on clean slots -/

abbrev Program (b : House) (f : Gateway) := Panel b.blank (Artist f) (Fin 2)

variable {b : House}

/-- Background data for the slate recording. -/
structure Booth (q : Slipway b f) : Prop where
  gateway : f.Usable
  meter : Meter f b.blank b.lamP
  cast : q.Cast
  invoice : q.Invoice
  base {d} : d.size ≤ b.blank.cap → Filmed f (q.base d)

/-- Recording the series solver on the bench. -/
structure Tape (q : Slipway b f) (h : Program b f) : Prop where
  inc : q.Increment h
  film {d} : d.size ≤ b.blank.cap → Filmed f (h d)

namespace Booth
variable (q : Slipway b f)

/-- Series on the pocket cylinder. -/
def column (h : Program b f) (t : K) (z : Cyl) :
    Series (b.blank.Tag (Artist f)) Bare.Jet :=
  ⟨fun d => f.c.jet (cov f (q.base d) t + cov f (h d) t) z⟩

def roar (h : Program b f) (t : K) (d : RowID b f) (z : Cyl) : KM :=
  Bare.nonlin b.lamP (f.c.volume z.2.2) (column q h t z) d

open Classical in
/-- External issue. The value in degree zero is never used. -/
def issue (t : K) (d : RowID b f) : Cyl → KM :=
  if d = 0 then 0 else den f (q.S 0 d) t - roar q 0 t d

variable {q} (r : Booth q) {h : Program b f} (i : Tape q h)
  {d : RowID b f} {z : Cyl}

include r

theorem zero : Tape q 0 where
  inc := r.invoice.start
  film _ := .zero

omit r in
private theorem meter_here (hz : z ∈ f.onBench) : f.c.InMeter (mid z.2.2) :=
  f.bed_subset (f.bench_subset hz)

variable [ArcTheory] [PouchTheory]

include i

theorem pull (hd : d.size ≤ b.blank.cap) (t) (hz : z ∈ f.onBench) :
    Pouch.series f.c.b (mid z.2.2)
      (q.take h (pack t z.1 (Spool.sky z))).g d = column q h t z d := by
  have fi := (r.base hd).add (i.film hd)
  have e := fi.toHeard.jet r.meter.valid (meter_here hz) t z.1 (Spool.sky z)
  rw [eval_sky, cov_add] at e
  exact e

variable [PocketTheory]

theorem spot (t) (hz : z ∈ f.onBench) : column q h t z 0 = f.c.spot z.2.2 := by
  rw [← r.pull i (by simp) t hz]
  change Pouch.jet (Pouch.pull _ ((q.take _ _).g 0)) _ = _
  rw [r.cast.take_head i.inc, venue, r.meter.spot (meter_here hz) _ (Spool.sky z)]
  rw [show f.c.place (Spool.sky z) (mid z.2.2) = z.2.2 from
    congrArg (fun y => y.2.2) (eval_sky f.c z)]

theorem metric (t) (hz : z ∈ f.onBench) :
    EE.IsMetric ((column q h t z) 0).1 := by
  rw [r.spot i t hz]
  exact r.gateway.rig.rock.metric (f.arena_subset (f.bed_subset (f.bench_subset hz)))

omit r i [ArcTheory] [PouchTheory] [PocketTheory] in
theorem count_clean (cl : Fees.Clean d) (A) : b.blank.count A d = 0 := by
  unfold Studio.count MI.weight
  apply Finset.sum_eq_zero
  rintro (j|j) _
  · exact smul_zero _
  · rw [cl j, zero_smul]

section Bare

variable [Bare.Theory] [RawTheory] [Pouch.BareTheory]

attribute [local irreducible] Bare.density

theorem density (hd : d.size ≤ b.blank.cap) (cl : Fees.Clean d)
    (ne : d ≠ 0) (t) (hz : z ∈ f.onBench) :
    den f (q.eff h d) t z =
      Bare.density b.lamP (f.c.volume z.2.2) (column q h t z) d := by
  let u := mid z.2.2
  let k := pack t z.1 (Spool.sky z)
  have hu : f.c.InMeter u := meter_here hz
  have em : f.c.place (Spool.sky z) u = z.2.2 :=
    congrArg (fun y => y.2.2) (eval_sky f.c z)
  rw [r.invoice.bare i.inc hd (count_clean cl _)]
  refine (Pouch.pocket_bare r.meter.specs (r.cast.fine i.inc k)
    (r.cast.take_symm i.inc k) r.meter.valid.regular (r.meter.valid.meter_band hu) hd).trans ?_
  rw [r.cast.take_head i.inc, venue, r.meter.cosm, r.meter.volume hu _ (Spool.sky z), em]
  exact (Bare.density_congr _ _ (r.metric i t hz) ne
    (fun _ he => (r.pull i ((MI.size_mono he).trans hd) t hz).symm)).symm

private theorem gap_paid (hd : d.size ≤ b.blank.cap) (cl : Fees.Clean d)
    (pd : q.Bills d) (t) (hz : z ∈ f.onBench) :
    den f (q.S h d) t z - roar q h t d z =
      Bare.linearMap b.lamP (f.c.volume z.2.2) (f.c.spot z.2.2)
        (f.c.jet (cov f (q.base d) t) z) -
      den f (stub (b.frame .emit) (q.eff 0 d)) t z := by
  have hz' : z.2.2 ∈ f.arena := f.bed_subset (f.bench_subset hz)
  have e := r.invoice.diagonal i.inc hd
  rw [Slate.Q, ite_eq_left pd] at e
  have k := congrArg (fun G => den f G t z) e
  rw [den_sub, den_add, Pi.sub_apply, Pi.add_apply, r.density i hd cl pd.ne t hz,
    r.meter.den_lin (i.film hd).toHeard (i.inc.line hd).symm t hz'] at k
  let L := Bare.linearMap b.lamP (f.c.volume z.2.2) (f.c.spot z.2.2)
  have e' : Bare.linear b.lamP (f.c.volume z.2.2) (column q h t z 0) (column q h t z d) =
      L (f.c.jet (cov f (q.base d) t) z) + L (f.c.jet (cov f (h d) t) z) := by
    rw [r.spot i t hz, ← map_add]
    exact congrArg L (f.c.jet_add ((r.base hd).bench t hz) ((i.film hd).bench t hz))
  rw [roar, Bare.nonlin, e']
  exact (show ∀ a b c d e : KM, b - e = d + a → a - (b - (c + d)) = c - e by
    intro a b c d e h
    rw [sub_eq_iff_eq_add.mp h]
    abel) _ _ _ _ _ k

theorem equation (hd : d.size ≤ b.blank.cap) (cl : Fees.Clean d)
    (ne : d ≠ 0) (t) (hz : z ∈ f.onBench) :
    den f (q.S h d) t z = roar q h t d z + issue q t d z := by
  rw [issue, ite_eq_right ne, Pi.sub_apply, ← sub_eq_iff_eq_add']
  by_cases stat : q.Stat d
  · have np : ¬ q.Bills d := fun p => p.1 stat
    rw [((r.invoice.source i.inc).line hd).null np,
      ((r.invoice.source r.invoice.start).line hd).null np]
    refine congrArg (_ - ·) (Bare.nonlin_earlier _ _ (r.metric i t hz) ne ?_)
    intro e he
    have e' := (i.inc.line ((MI.size_mono he.le).trans hd)).null
      (fun p => p.1 (stat.down he.le))
    exact congrArg (fun G => f.c.jet (cov f (q.base e) t + cov f G t) z) e'
  · have p : q.Bills d := ⟨stat, count_clean cl _⟩
    rw [r.gap_paid i hd cl p t hz, r.gap_paid r.zero hd cl p t hz]

omit i

/-- If both bare terms of the background vanish, so does the issue. -/
theorem no_issue (hd : d.size ≤ b.blank.cap) (cl : Fees.Clean d) (t)
    (hz : z ∈ f.onBench)
    (bg : column q 0 t z d = 0) (nl : roar q 0 t d z = 0) :
    issue q t d z = 0 := by
  by_cases ne : d = 0
  · rw [issue, ite_eq_left ne]; rfl
  rw [issue, ite_eq_right ne, Pi.sub_apply, nl, sub_zero]
  have sz : q.S 0 d = q.Q 0 d := by
    rw [Slate.S]
    have e : (0 : Program b f).truncate d.size = 0 := by
      funext j
      simp [Panel.truncate]
    rw [e]
  rw [sz, Slate.Q]
  split
  · have eq : den f (q.eff 0 d) t z = 0 := by
      rw [r.density r.zero hd cl ne t hz]
      rw [roar, Bare.nonlin, bg, sub_eq_zero] at nl
      exact nl.trans (map_zero (Bare.linearMap _ _ _))
    rw [den_sub, Pi.sub_apply]
    have k : den f (stub (b.frame .emit) (q.eff 0 d)) t z =
        (1 - (b.frame .emit).hook (f.c.b.pocketChart (mid z.2.2))) •
          den f (q.eff 0 d) t z := by
      simp only [stub, den, Pouch.pullDen, Pouch.den,
        mul_smul_comm, smul_mul_assoc]
      exact smul_comm ..
    rw [k, eq, smul_zero, sub_zero]
  · rw [den_zero, Pi.zero_apply]

end Bare

omit i [ArcTheory] [PouchTheory] [PocketTheory] in
theorem issue_stat (hd : d.size ≤ b.blank.cap) (stat : q.Stat d) (ne : d ≠ 0) (t) :
    issue q t d = -roar q 0 t d := by
  rw [issue, ite_eq_right ne,
    ((r.invoice.source r.invoice.start).line hd).null (fun p => p.1 stat),
    den_zero, zero_sub]

end Booth
end Wave
end

/-!
## Coefficient recursion on the cylinder

Optimal alignment (including detuning) and sharp-start cost accounting for
an earlier-input nonlinear response on clean rows.
-/

section
open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

namespace Wave
open Fees Gateway

variable (f : Gateway) {σ : Type} [Finite σ]

def shots (M : Index f.c σ → Cyl → KM) (z : Cyl) : Series (Token f.c ⊕ σ) Bare.Jet :=
  ⟨fun d => f.c.jet (M d) z⟩

def fx (Λp : KC) (M : Index f.c σ → Cyl → KM) (d : Index f.c σ)
    (z : Cyl) : KM :=
  Bare.nonlin Λp (f.c.volume z.2.2) (shots f M z) d

variable {f} {M : Index f.c σ → Cyl → KM} {d : Index f.c σ}

structure Cue (f : Gateway) (M : Index f.c σ → Cyl → KM) : Prop where
  bench : f.Benched
  rock : f.c.Rock
  spot {z} : z ∈ f.onBench → shots f M z 0 = f.c.spot z.2.2

namespace Cue
variable (q : Cue f M)
include q

variable {z : Cyl}

omit [Finite σ] in
theorem metric (hz : z ∈ f.onBench) : EE.IsMetric (shots f M z 0).1 := by
  rw [q.spot hz]
  exact q.rock.metric (q.bench.rock hz)

variable [Bare.Theory] (Λp : KC)

theorem fx_eq (ne : d ≠ 0) (hz : z ∈ f.onBench) :
    fx f Λp M d z =
      ∑ n ∈ Finset.Icc 2 d.size, ∑ u ∈ Bare.splits d n,
        f.c.voice Λp (fun i => f.c.jet (M (u i))) z := by
  rw [fx, Bare.expansion _ _ (q.metric hz) ne, q.spot hz]
  rfl

theorem voices [FourierTheory] [TransferTheory] [FilterTheory] [ArcTheory] [ElemTheory]
    {w} (ne : d ≠ 0) (wall : payload d ≤ f.c.wall)
    (v : ∀ e < d, e ≠ 0 → f.Voices w (payload e) (M e)) :
    f.Voices w (payload d) (fx f Λp M d) := by
  refine Voices.congr q.bench ?_ (Set.EqOn.symm (fun _ hz => q.fx_eq Λp ne hz))
  apply Voices.sum q.bench
  intro n hn
  apply Voices.sum q.bench
  intro u hu
  have e : payload d = ∑ i, payload (u i) := by
    rw [← (Bare.mem_splits.mp hu).1]
    exact map_sum (⟨⟨payload, payload_zero⟩, payload_add⟩ : Index f.c σ →+ ℕ) _ _
  rw [e]
  refine voice q.rock q.bench Λp ?_ (e ▸ wall)
  intro i
  refine (v _ (Bare.split_smaller (Finset.mem_Icc.mp hn).1 hu i)
    ((Bare.mem_splits.mp hu).2 i)).jet q.bench ?_
  refine le_trans ?_ (e ▸ wall)
  exact Finset.single_le_sum (f := fun j => payload (u j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem agree {M' : Index f.c σ → Cyl → KM} (ne : d ≠ 0)
    (eq : ∀ e < d, Set.EqOn (M e) (M' e) f.onBench) :
    Set.EqOn (fx f Λp M d) (fx f Λp M' d) f.onBench := by
  intro _ hz
  apply Bare.nonlin_earlier _ _ (q.metric hz) ne
  intro e he
  exact f.c.jet_congr (Filter.mem_of_superset (q.bench.wide.near hz) (eq e he))

omit [Bare.Theory] [Finite σ] in
theorem shots_zero (h : Set.EqOn (M d) 0 f.onBench) (hz : z ∈ f.onBench) :
    shots f M z d = 0 :=
  (f.c.jet_congr (Filter.mem_of_superset (q.bench.wide.near hz) h)).trans
    (f.c.jet_const 0)

theorem vanishes {r} (hd : ¬ Uses r d)
    (h : ∀ e < d, ¬ Uses r e → Set.EqOn (M e) 0 f.onBench) :
    Set.EqOn (fx f Λp M d) 0 f.onBench := by
  intro z hz
  have ne : d ≠ 0 := fun e => hd (e ▸ uses_zero)
  rw [fx, Bare.expansion _ _ (q.metric hz) ne]
  apply Finset.sum_eq_zero
  intro n hn
  apply Finset.sum_eq_zero
  intro u hu
  obtain ⟨i, hi⟩ : ∃ i, ¬ Uses r (u i) := by
    by_contra! no
    apply hd
    rw [← (Bare.mem_splits.mp hu).1]
    exact Finset.sum_induction _ _ (fun _ _ => Uses.add) uses_zero (fun j _ => no j)
  rw [← Bare.vertexMap_apply _ _ (q.metric hz)]
  exact MultilinearMap.map_coord_zero _ i
    (q.shots_zero (h _ (Bare.split_smaller (Finset.mem_Icc.mp hn).1 hu i) hi) hz)

end Cue

/-- Doesn't see the passive spin coordinate. -/
def Unstamped {V : Type*} (u : Cyl → V) : Prop :=
  ∀ ⦃z z' : Cyl⦄, z.2 = z'.2 → u z = u z'

namespace Unstamped
variable {u : Cyl → KM}

theorem dx (c : Chance) (hu : Unstamped u) (i) : Unstamped (Spool.dx c i u) := by
  intro z z' e
  apply difZ_congr_line
  exact Filter.Eventually.of_forall fun _ => hu (congrArg (· + _) e)

theorem jet (c : Chance) (hu : Unstamped u) : Unstamped (c.jet u) :=
  fun _ _ e => Prod.ext (hu e) <| Prod.ext (funext fun i => hu.dx c i e)
    (funext fun i => funext fun j => ((hu.dx c j).dx c i e))

theorem response (h : ∀ i, Unstamped (M i)) (Λp) : Unstamped (fx f Λp M d) := by
  intro z z' e
  have hs : shots f M z = shots f M z' := by
    apply Series.ext
    intro i
    exact (h i).jet _ e
  rw [fx, fx, hs, e]

variable [FourierTheory]

open Register

theorem noD (hu : Unstamped u) (k : f.road.Keyed) {n w}
    (h : f.Voices w n u) {p : Place} (hp : p ∈ f.bench) {ℓ} (tk : f.road.Tickets ℓ)
    (nz : f.road.band ℓ u p ≠ 0) : ℓ.D = 0 := by
  have e : (f.road.pairFreq ℓ).2 = 0 := by
    by_contra no
    have e (x : K) :
        fourierCoeffZ (fun y => f.road.wheel u p (x, y)) (f.road.pairFreq ℓ).2 = 0 := by
      have e : (fun y => f.road.wheel u p (x, y)) = fun _ => f.road.wheel u p (x, 0) :=
        funext fun _ => hu rfl
      rw [e, fourierCoeffZ_const _ (cartInt_prod.mp (k.pair_int ℓ)).2, ite_eq_right no]
    apply nz
    change _ • fourierCoeffZ (f.road.wheel u p) (f.road.pairFreq ℓ) = 0
    rw [fourierCoeffZ_prod ((h.wheels.hums p hp).lifts.mono (Set.subset_univ _)),
      funext e, fourierCoeffZ_zero, smul_zero]
  have hzero : f.road.Tickets 0 := .zero _
  have s := k.key.stamp_eq tk.cost hzero.cost (e.trans (k.key.hash_zero _).symm)
  rw [Payee.stamp_zero] at s
  have hd : (f.pay.code ℓ).D = 0 := congrArg Label.D s
  rw [← f.pay.see_eq tk.clear, ← f.pay.see_code, f.pay.see_eq (Label.clear_of_D hd)]
  exact hd

end Unstamped

theorem Sheet.Income.make [FourierTheory] {u}
    (k : f.road.Keyed)
    (tunes : f.Tunes (payload d) u)
    (price : d ≠ 0 → ∀ z ∈ f.onBench, Price (sharp d + earnings f) (u z))
    (source : ¬ Uses Ambient d → Set.EqOn u 0 f.onBench)
    (det : Det d → f.Detunes (payload d) u)
    (quiet : Unstamped u) : Sheet.Income f d u where
  tunes := tunes
  price := price
  source hz h := by_contra fun c => h (source c hz)
  origin {ℓ p} tk hp nz := by
    have hd := quiet.noD k tunes hp tk nz
    refine ⟨?_, hd, fun stat => ?_⟩
    · by_contra no
      apply nz
      rw [Road.band_congr (source no) _ hp, Road.band]
      simp only [Pi.zero_apply, fourierCoeffZ_zero, smul_zero]
    · have l : Det d := by
        refine ⟨stat.1, fun i hi => ?_⟩
        rw [stat.2 i hi]
        trivial
      have dl := ((det l).solo rfl).det tk hp nz
      exact Register.Label.ext hd dl.e dl.g

private theorem step_price {c : Chance} (v : c.Valid) (i) : Price (-c.ω) (step c i) := by
  let u : KV 4 := Pi.single i (1:K)
  have hu j : Price 0 (u j) := by simp [u, Pi.single_apply]; split <;> zprice []
  have mono : -c.ω ≤ 0 := by eprice [c.y.pos]
  refine ⟨.zero, ?_, ⟨?_, .zero⟩, (hu 2).mono mono, (hu 3).mono mono⟩
  · change Price (-c.ω) (u 1 * c.b.pocketUnit / 3 + 0)
    ezprice [hu 1, v.unit_price, c.y.pos]
  · change Price (-c.ω) (u 0 * c.b.pocketUnit * c.b.red + 0)
    ezprice [hu 0, v.unit_price, v.red_exact, c.y.pos]

variable [ArcTheory]

private theorem ground (r : f.c.Rock) {p} (hp : p ∈ f.c.rock) {Λp} (h : Price 0 Λp) :
    Bare.Ground 0 f.c.f Λp (f.c.volume p) (f.c.spot p) := by
  have g := r.ground hp (h.mono (by eprice [f.c.y.pos]))
  refine ⟨g.nonneg, g.metric, h.mono ?_, g.vol,
    ⟨g.jet.zero, g.jet.one.mono ?_, g.jet.two.mono ?_⟩, g.inv⟩ <;> eprice [f.c.y.pos]

variable [FourierTheory]

private theorem count (v : f.c.Valid) (b : f.Benched)
    {u : Cyl → KM} {n} (hn : n ≤ f.c.wall) (h : f.Tunes n u)
    {r} (p : ∀ z ∈ f.onBench, Price r (u z))
    {z} (hz : z ∈ f.onBench) : Bare.Count f.c.f r (f.c.jet u z) := by
  refine f.c.count_jet (.disc _ _) (h.hol b hn hz)
    (fun _ hw => p _ (b.small hz hw)) ?_ (by simp)
  intro w hw i t ht
  change High _ (_ - z)
  rw [add_comm, add_sub_assoc]
  exact ((ht.smul_price (step_price v i)).mono (by eprice [f.c.y.pos])).add hw

theorem Cue.price [Bare.Theory]
    (q : Cue f M) (v : f.c.Valid) {Λp} (h : Price 0 Λp)
    (ne : d ≠ 0)
    (wall : ∀ e < d, payload e ≤ f.c.wall)
    (tune : ∀ e < d, e ≠ 0 → f.Tunes (payload e) (M e))
    (price : ∀ e < d, e ≠ 0 → ∀ z ∈ f.onBench, Price (sharp e + earnings f) (M e z)) :
    ∀ z ∈ f.onBench, Price (sharp d + earnings f) (fx f Λp M d z) := by
  intro z hz
  rw [q.fx_eq Λp ne hz]
  apply Price.sum
  intro n hn
  have ge := (Finset.mem_Icc.mp hn).1
  apply Price.sum
  intro u hu
  unfold Chance.voice Chance.vertex
  refine (Bare.vertex_price (ground q.rock (q.bench.rock hz) h)
    (r := fun i => sharp (u i) + earnings f) ?_).mono ?_
  · intro i
    have lt := Bare.split_smaller ge hu i
    have ne' := (Bare.mem_splits.mp hu).2 i
    exact count v q.bench (wall _ lt) (tune _ lt ne') (price _ lt ne') hz
  · have e : sharp d = ∑ i, sharp (u i) := by
      rw [← (Bare.mem_splits.mp hu).1]
      exact map_sum (⟨⟨sharp, sharp_zero⟩, sharp_add⟩ : Index f.c σ →+ ℝ) _ _
    rw [Finset.sum_add_distrib, ← e, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_zero, sub_zero, add_sub_assoc]
    refine add_le_add le_rfl ?_
    have ge' : (2 : ℝ) ≤ n := by exact_mod_cast ge
    unfold earnings
    eprice [ge', f.c.y.pos]

end Wave

namespace Wave
open Pict Fees Booth

variable {b : House} {f : Gateway}

abbrev ambient (q : Slipway b f) (t : K) (d : RowID b f) := cov f (q.base d) t

abbrev rent (q : Slipway b f) (t : K) (d : RowID b f) := den f (q.S 0 d) t

structure StageLeft (q : Slipway b f) : Prop extends Booth q where
  bench : f.Benched
  rock : f.c.Rock
  price : Price 0 (b.lamP : KC)
  stat : q.stat = .stat
  wall {d : RowID b f} : d.size ≤ b.blank.cap → payload d ≤ f.c.wall
  bg_voice {d} : d.size ≤ b.blank.cap → ∀ t, f.Tunes (payload d) (ambient q t d)
  bg_det {d} : d.size ≤ b.blank.cap → Det d → ∀ t, f.Detunes (payload d) (ambient q t d)
  bg_free {d} : ¬ Uses Ambient d → ∀ t, ambient q t d = 0
  bg_quiet (t d) : Unstamped (ambient q t d)
  bg_price {d} : d.size ≤ b.blank.cap → Uses Ambient d → d ≠ 0 →
    ∀ t z, z ∈ f.onBench → Price (sharp d + earnings f) (ambient q t d z)
  rent_voice {d} : d.size ≤ b.blank.cap → ∀ t, f.Tunes (payload d) (rent q t d)
  rent_quiet {d} : d.size ≤ b.blank.cap → ∀ t, Unstamped (rent q t d)
  rent_price {d} : d.size ≤ b.blank.cap → Uses Ambient d → d ≠ 0 →
    ∀ t z, z ∈ f.onBench → Price (sharp d + earnings f) (rent q t d z)

theorem voices_neg [FourierTheory] {w n} {u : Cyl → KM}
    (h : f.Voices w n u) : f.Voices w n (-u) :=
  h.linear (-LinearMap.id : KM →ₗ[KC] KM)

namespace StageLeft
variable {q : Slipway b f} (a : StageLeft q) {d : RowID b f}

theorem column_zero (q : Slipway b f) (t z) :
    column q 0 t z = shots f (ambient q t) z := by
  apply Series.ext
  intro d
  change f.c.jet (_ + cov f 0 t) z = _
  rw [cov_zero, add_zero]
  rfl

theorem roar_zero (q : Slipway b f) (t) :
    roar q 0 t = fx f b.lamP (ambient q t) := by
  funext d z
  rw [roar, column_zero]
  rfl

include a

theorem bg [FourierTheory] (hd : d.size ≤ b.blank.cap) (t) :
    Sheet.Income f d (ambient q t d) := by
  refine .make (a.bench.stage .regular).toKeyed (a.bg_voice hd t) ?_ ?_
    (a.bg_det hd · t) (a.bg_quiet t d)
  · intro ne z hz
    by_cases h : Uses Ambient d
    · exact a.bg_price hd h ne t z hz
    · rw [a.bg_free h]
      exact Price.zero
  · intro h
    exact fun z _ => congrFun (a.bg_free h t) z

variable [ArcTheory] [PouchTheory] [PocketTheory]

theorem cue (t) : Cue f (ambient q t) where
  bench := a.bench
  rock := a.rock
  spot hz := by rw [← column_zero]; exact a.spot a.zero t hz

variable [Bare.Theory]

theorem absent (h : ¬ Uses Ambient d) (t) :
    Set.EqOn (fx f b.lamP (ambient q t) d) 0 f.onBench :=
  (a.cue t).vanishes _ h (fun _ _ no z _ => congrFun (a.bg_free no t) z)

variable [RawTheory] [Pouch.BareTheory]

theorem absent_issue (hd : d.size ≤ b.blank.cap) (cl : Clean d)
    (t) (h : ¬ Uses Ambient d) :
    Set.EqOn (issue q t d) 0 f.onBench := by
  intro z hz
  apply a.no_issue hd cl _ hz
  · rw [column_zero]
    exact (a.cue t).shots_zero (fun z _ => congrFun (a.bg_free h t) z) hz
  · rw [roar_zero]
    exact a.absent h t hz

theorem det_eq (hd : d.size ≤ b.blank.cap) (ne : d ≠ 0) (dt : Det d) (t) :
    Set.EqOn (issue q t d) (-fx f b.lamP (ambient q t) d) f.onBench := by
  intro z hz
  by_cases h : Uses Ambient d
  · have stat : q.Stat d := by
      rintro (i|j) hi
      · by_contra nz
        apply hi
        rw [a.stat]
        rcases h.2 i nz with rfl|⟨n, rfl⟩
        · rfl
        · exact (dt.2 _ nz).elim
      · exact dt.1 _
    rw [a.issue_stat hd stat ne, roar_zero]
  · rw [a.absent_issue hd dt.1 t h hz, Pi.neg_apply, a.absent h t hz, Pi.zero_apply,
      neg_zero]

variable [FourierTheory] [TransferTheory] [FilterTheory] [ElemTheory]

theorem glow (hd : d.size ≤ b.blank.cap) (dt : Det d) (t) :
    f.Detunes (payload d) (issue q t d) := by
  by_cases ne : d = 0
  · rw [issue, ite_eq_left ne]
    exact Gateway.Voices.const a.bench _
  · have v := (a.cue t).voices b.lamP ne (a.wall hd)
      (fun _ lt _ => a.bg_det ((MI.size_mono lt.le).trans hd) (dt.mono lt.le) t)
    exact (voices_neg v).congr a.bench (a.det_eq hd ne dt t).symm

theorem income (hd : d.size ≤ b.blank.cap) (cl : Clean d) (t) :
    Sheet.Income f d (issue q t d) := by
  have lo : ∀ e : RowID b f, e < d → e.size ≤ b.blank.cap :=
    fun _ lt => (MI.size_mono lt.le).trans hd
  have v := fun e lt (_ : e ≠ 0) => a.bg_voice (lo e lt) t
  refine .make (a.bench.stage .regular).toKeyed ?_ ?_ (a.absent_issue hd cl t)
    (a.glow hd · t) ?_
  · unfold issue
    split
    · exact Gateway.Voices.const a.bench _
    · rename_i ne
      rw [roar_zero, sub_eq_add_neg]
      exact (a.rent_voice hd t).add
        (voices_neg ((a.cue t).voices b.lamP ne (a.wall hd) v))
  · intro ne z hz
    by_cases h : Uses Ambient d
    · rw [issue, ite_eq_right ne, roar_zero]
      exact (a.rent_price hd h ne t z hz).sub ((a.cue t).price a.gateway.valid a.price ne
        (fun _ lt => a.wall (lo _ lt)) v
        (fun _ lt => (a.bg (lo _ lt) t).price) z hz)
    · rw [a.absent_issue hd cl t h hz]
      exact Price.zero
  · unfold issue
    split
    · exact fun _ _ _ => rfl
    · rw [roar_zero]
      exact fun _ _ e => congrArg₂ (· - ·) (a.rent_quiet hd t e)
        (Unstamped.response (a.bg_quiet t) b.lamP e)

end StageLeft
end Wave

/-! ## Background stationarity

Only the stat transaction contributes to the detuning background on
the bench. There, its stationary envelope needn't pay a detuning closure
tax; it already has the larger width by the rate hypothesis.
-/

namespace Pict.House.Lawful
variable {b : House} (v : b.Lawful)
include v

theorem ga_pull [PouchTheory] [ArcTheory] {u} (hu : b.c.InMeter u) :
    Hol (Pouch.pull b.c.b b.ga) (disc b.c.flagFee u) := by
  have r := Pouch.rates v.chance.regular
  have d := v.chance.meter_domain hu
  have incl : disc b.c.flagFee u ⊆ disc (1e3 * geo b.c.y) u :=
    fun _ hx => High.mono hx (by eprice [b.c.y.pos])
  have g := (r.matrix_rate.hol _ d).mono incl
  have t : Hol (fun x => (Pouch.matrix b.c.b x)ᵀ) (disc b.c.flagFee u) := by
    have g' : Hol (fun z i j => Pouch.matrix b.c.b z i j) _ := g
    exact hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j => (g'.apply j).apply i
  refine (Hol.const _).smul' ((t.mul ?_).mul g)
  have ground := b.carriage_ground (v.meter_carriage hu)
  exact (v.ga_rate.hol _ ground).comp ((r.chart.hol _ d).mono incl)
    (fun _ hx => r.chart.mapsTo_disc d (by eprice [b.c.y.pos])
      (High.mono hx (by eprice [b.c.y.pos])))

theorem seat {u} (hu : b.c.InMeter u) (hb : b.c.Bed (u 2)) :
    b.c.emit.seat (b.c.b.pocketChart u) = 1 := by
  change b.c.emit.seatX (b.c.b.level _) = 1
  rw [Door.level_chart v.chance.regular (v.chance.meter_band hu)]
  apply Frame.seatX_one
  · have h : Low (2*b.c.db) ((1.1e-5:K)*b.c.d.Ldiam) := by zprice [b.c.L_exact]
    have lt := (hu.high (by eprice [b.c.y.pos])).abs_lt h
    rw [abs_of_pos (mul_pos (by norm_num) b.c.L_pos)] at lt
    rw [neg_mul]
    exact (abs_lt.mp lt).1.le
  · have d := hb.2 (1/5) (by norm_num)
    have p : 0 < b.c.bedTop := b.c.emit.width_pos
    rw [abs_of_pos p, map_div₀, map_one, map_ofNat] at d
    change _ ≤ 1.2 * b.c.bedTop
    exact d.trans (by apply le_of_eq; ring)

end Pict.House.Lawful

namespace Gateway.Tunes

theorem promote [FourierTheory] {f : Gateway} {u n} (b : f.Benched)
    (h : f.Tunes n u) (g : Place → KM)
    (stat : ∀ p q : Place, p.2 = q.2 → g p = g q)
    (hol : ∀ p ∈ f.bench, Hol g (f.c.floorBox p))
    (e : Set.EqOn u (fun z => g z.2.2) f.onBench) : f.Detunes n u := by
  refine Voices.congr b (Voices.place b g ?_ ?_ ?_ (fun _ p _ q => stat p q)) e.symm
  · exact (h.lift.comp ((LiftsOn.const 0).pair ((LiftsOn.const 0).pair LiftsOn.id))
        (show Set.MapsTo origin f.bench f.onBench from fun _ h => h)).congr
      (fun _ hp => e (show origin _ ∈ f.onBench from hp))
  · exact fun _ hp => (hol _ hp).mono (b.shoe _ _ hp)
  · intro p hp y hy
    have p' : origin p + (0, 0, 0, 0, y) ∈ f.onBench := by
      change f.road.Act (p.2.1 + 0)
      simpa using hp
    have hz : origin p ∈ f.onBench := hp
    exact (e p').symm.trans ((h.deck hz hy).trans (e hz))

end Gateway.Tunes

namespace Wave.Account
open Pict Fees

variable {b : House} {u : Fan.Ash b.active} {f : Gateway} {s : Slipway b f} {P : Shelf}
  (x : Account b u f s P) {d : RowID b f}

omit [Request] [Design] [Forecast] in
private theorem sky_eq {z z' : Cyl} (e : z.2 = z'.2) : Spool.sky z = Spool.sky z' := by
  unfold Spool.sky
  rw [e]

include x

theorem ready : s.Ready := x.plan.ready

theorem base_absent (no : ¬ Uses Ambient d) : s.base d = 0 :=
  x.basis_other (by rintro rfl; exact no uses_zero)
    (by rintro rfl; exact no (uses_token (.inl rfl)))
    (by rintro i rfl; exact no (uses_token (.inr ⟨i, rfl⟩)))

theorem base_rest (dt : Det d) (ne : d ≠ 0) (ns : d ≠ token .stat) :
    s.base d = 0 := by
  refine x.basis_other ne ns ?_
  rintro i rfl
  exact dt.2 (.income i) (by simp [token, MI.basis])

theorem bg_quiet (t d) : Unstamped (ambient s t d) := by
  intro z z' e
  unfold ambient cov
  rw [x.quiet _ _ t _ z'.1, sky_eq e, e]

theorem rent_quiet (hd : d.size ≤ b.blank.cap) (t) : Unstamped (rent s t d) := by
  intro z z' e
  unfold rent den
  rw [sky_eq e, e, x.invoice.causal x.invoice.start x.invoice.start hd
    (show Pict.sky (pack t z.1 (Spool.sky z')) = Pict.sky (pack t z'.1 (Spool.sky z')) from rfl)
    (fun _ _ => x.quiet ..) (fun _ _ => rfl)]

section
variable [PouchTheory] [PocketTheory]

theorem met {p} (hp : p ∈ f.bench) (k : Keys) :
    Pouch.pull f.c.b (venue b.blank k) (mid p) = f.c.met p := by
  have h : f.c.InMeter (mid p) := f.bed_subset (f.bench_subset hp)
  rw [venue, (x.lawful.meter (f := f) x.chance).pull h _ (Spool.sky (origin p))]
  apply congrArg f.c.met
  exact congrArg (fun z => z.2.2) (eval_sky f.c (origin p))

theorem bg_head (t) : Set.EqOn (ambient s t 0) (fun z => f.c.met z.2.2) f.onBench := by
  intro _ hz
  rw [ambient, x.ready.head]
  exact x.met hz _

theorem bg_stat (t) : Set.EqOn (ambient s t (token .stat))
    (fun z => Pouch.pull f.c.b b.ga (mid z.2.2) - f.c.met z.2.2) f.onBench := by
  intro z hz
  apply eq_sub_iff_add_eq.mpr
  rw [← (show ambient s t 0 z = f.c.met z.2.2 from x.bg_head t hz), ambient, ambient,
    ← Pi.add_apply, ← cov_add,
    x.basis_stat, x.ready.head, sub_add_cancel]
  rw [cov, Pouch.pull, Pouch.pull]
  congr 1
  have bed := f.bench_subset hz
  have hb : f.c.Bed (mid z.2.2 2) := bed
  have m : f.c.InMeter (mid z.2.2) := f.bed_subset bed
  rw [x.chance] at hb m ⊢
  rw [House.set, show b.frame .emit = b.c.emit from rfl,
    x.lawful.seat m hb, one_smul, sub_sub_cancel]

omit [PocketTheory] in
theorem sky_hol [ArcTheory] (p) (hp : p ∈ f.bench) :
    Hol (fun q => Pouch.pull f.c.b b.ga (mid q)) (f.c.floorBox p) := by
  have m : f.c.InMeter (mid p) := f.bed_subset (f.bench_subset hp)
  rw [x.chance] at m ⊢
  refine (x.lawful.ga_pull m).comp ?_ ?_
  · apply hol_pi_iff.mpr
    intro i
    fin_cases i
    · exact Hol.const 0
    · exact Hol.const 0
    · exact Hol.id.snd.fst
    · exact Hol.id.snd.snd
  · intro q hq
    have h : High b.c.flagFee (q.2 - p.2) := hq.2
    apply high_pi_iff.mpr
    intro i
    fin_cases i
    · change High _ ((0:K)-0)
      simp
    · change High _ ((0:K)-0)
      simp
    · exact h.fst
    · exact h.snd

theorem bg_det [FourierTheory] [ArcTheory] [ElemTheory]
    (r : f.c.Rock) (dt : Det d) (t)
    (h : f.Tunes (payload d) (ambient s t d)) :
    f.Detunes (payload d) (ambient s t d) := by
  have be := x.benched
  have st : ∀ p q : Place, p.2 = q.2 → f.c.met p = f.c.met q := by
    intro p q e
    unfold Chance.met Chance.gp mid
    rw [e]
  by_cases ne : d = 0
  · subst d
    exact h.promote be _ st (fun _ hp => r.met.wide (be.rock hp)) (x.bg_head t)
  by_cases ns : d = token .stat
  · subst d
    refine h.promote be (fun p => Pouch.pull f.c.b b.ga (mid p) - f.c.met p) ?_ ?_ (x.bg_stat t)
    · intro p q e
      rw [st p q e, show mid p = mid q by unfold mid; rw [e]]
    · exact fun p hp => (x.sky_hol p hp).sub (r.met.wide (be.rock hp))
  rw [ambient, x.base_rest dt ne ns, cov_zero]
  exact Gateway.Voices.const be _

end

end Wave.Account

namespace Wave
open Fees Pict

variable {b : House} {u : Fan.Ash b.active} {f : Gateway} {s : Slipway b f} {P : Shelf}

section Price
variable [PouchTheory]

omit [Request] [Design] [Forecast] [PouchTheory] in
private theorem trans_cost {m : KM} {p} (h : Price p m) : Price p mᵀ := fun i j => h j i

variable (v : f.c.Valid) {g : TLine} {p} (h : Price p g)
include v h

theorem cov_price (t) {z : Cyl} (hz : z.2.2 ∈ f.arena) :
    Price (p - f.c.ω) (cov f g t z) := by
  have m := (Pouch.rates v.regular).matrix_rate.price
    (v.meter_domain (show f.c.InMeter (mid z.2.2) from hz))
  rw [cov, Pouch.pull, Pouch.cov, ← inv_pow]
  exact ((v.unit_low.ofK.inv.pow 2).smul
    (((trans_cost m).mul ((h.apply _).apply _)).mul m)).mono (by eprice [f.c.y.pos])

theorem den_price (t) {z : Cyl} (hz : z.2.2 ∈ f.arena) :
    Price (p - f.c.ω) (den f g t z) := by
  have r := Pouch.rates v.regular
  have d := v.meter_domain (show f.c.InMeter (mid z.2.2) from hz)
  have m := r.minv_rate.price d
  rw [den, Pouch.pullDen, Pouch.den]
  exact ((r.volJac_rate.price d).smul
    ((m.mul ((h.apply _).apply _)).mul (trans_cost m))).mono (by eprice [f.c.y.pos])

end Price

namespace Account
variable (x : Account b u f s P) {d : RowID b f}
include x

theorem cost_ambient (h : Uses Ambient d) : s.cost d = sharp d := by
  have e : pins d = 0 := by
    by_contra ne
    rcases h.2 .pin ne with h|⟨_, h⟩ <;> cases h
  rw [x.cost, h.clean.bill_eq, h.clean.sharp_eq, e, Nat.cast_zero, sub_zero]

theorem minimal (ne : d ≠ 0) : minimum f ≤ s.cost d := by
  rw [x.cost]
  unfold minimum
  exact le_trans (by eprice [f.c.y.pos]) (x.calendar.bill_min _ ne)

theorem fee : b.blank.fee = f.c.f * ADS.c 195 := by rw [x.chance]; exact x.blank_fee

variable [PouchTheory]

theorem cost_bg (hd : d.size ≤ b.blank.cap) (ne : d ≠ 0) (t) :
    ∀ z ∈ f.onBench, Price (s.cost d + earnings f) (ambient s t d z) :=
  fun _ hz => (cov_price x.valid (x.ready.price hd ne) t
    (f.bed_subset (f.bench_subset hz))).mono (by rw [x.fee, earnings]; eprice [f.c.y.pos])

theorem cost_y {h} (i : s.Increment h) (hd : d.size ≤ b.blank.cap) (t) :
    ∀ z ∈ f.onBench, Price (s.cost d) (cov f (h d) t z) :=
  fun _ hz => (cov_price x.valid (i.line hd).price t
    (f.bed_subset (f.bench_subset hz))).mono (by rw [x.fee]; eprice [f.c.y.pos])

theorem cost_S {g} (i : s.Source g) (hd : d.size ≤ b.blank.cap) (t) :
    ∀ z ∈ f.onBench, Price (s.cost d + earnings f) (den f (g d) t z) :=
  fun _ hz => (den_price x.valid (i.line hd).price t
    (f.bed_subset (f.bench_subset hz))).mono (by rw [x.fee, earnings]; eprice [f.c.y.pos])

theorem stage_left [PocketTheory] [ArcTheory] [ElemTheory] [FourierTheory]
    (r : f.c.Rock)
    (heard : ∀ {d}, d.size ≤ b.blank.cap → Heard f (s.base d))
    (bg : ∀ {d}, d.size ≤ b.blank.cap → ∀ t, f.Tunes (payload d) (ambient s t d))
    (rv : ∀ {d}, d.size ≤ b.blank.cap → ∀ t, f.Tunes (payload d) (rent s t d)) :
    StageLeft s where
  gateway := x.toUsable
  meter := x.lawful.meter x.chance
  cast := x.ledger.slate.cast x.ready
  invoice := x.invoice
  base hd := ⟨heard hd, fun t _ hz => ⟨_, (bg hd t).hol x.benched (x.payload_wall hd) hz⟩⟩
  bench := x.benched
  rock := r
  price := x.lamPocket_price.ofK
  stat := x.stat
  wall := x.payload_wall
  bg_voice := bg
  bg_det hd dt t := x.bg_det r dt t (bg hd t)
  bg_free no t := by rw [ambient, x.base_absent no, cov_zero]
  bg_quiet := x.bg_quiet
  bg_price hd h ne t := x.cost_ambient h ▸ x.cost_bg hd ne t
  rent_voice := rv
  rent_quiet := x.rent_quiet
  rent_price hd h _ t := x.cost_ambient h ▸
    x.cost_S (x.invoice.source x.invoice.start) hd t

end Account

/-! ### The feedback law for a fixed controller -/

abbrev out (h : Program b f) (t : K) (d : RowID b f) := cov f (h d) t
abbrev inFeed (s : Slipway b f) (h : Program b f) (t : K) (d : RowID b f) :=
  den f (s.S h d) t

variable {h : Program b f} {d : RowID b f}

theorem Account.bg_eq (x : Account b u f s P)
    {g e} {s' : Slipway b (f.reload g e)} {P'}
    (x' : Account b u (f.reload g e) s' P')
    (dt : Det d) (t) :
    ambient s t d = ambient s' t d := by
  have : s.base d = s'.base d := by
    by_cases ne : d = 0
    · subst d
      exact x.ready.head.trans x'.ready.head.symm
    by_cases ns : d = token .stat
    · subst d
      exact x.basis_stat.trans x'.basis_stat.symm
    exact (x.base_rest dt ne ns).trans (x'.base_rest dt ne ns).symm
  unfold ambient; rw [this]; rfl

namespace StageLeft
open Booth
variable (a : StageLeft s) (i : Tape s h) (t : K)
include a i

omit a i in
theorem zero_not_bills (s : Slipway b f) : ¬ s.Bills 0 :=
  fun b => b.1 (fun _ _ => rfl)

omit a in
theorem out_zero : out h t 0 = 0 := by
  unfold out
  rw [(i.inc.line (by simp)).null (zero_not_bills s), cov_zero]

theorem in_zero : inFeed s h t 0 = 0 := by
  unfold inFeed
  rw [((a.invoice.source i.inc).line (by simp)).null (zero_not_bills s), den_zero]

variable [ArcTheory] [PouchTheory] [PocketTheory]

theorem out_cue : Cue f (ambient s t + out h t) where
  bench := a.bench
  rock := a.rock
  spot hz := a.spot i t hz

variable [Bare.Theory] [RawTheory] [Pouch.BareTheory]

theorem feed (hd : d.size ≤ b.blank.cap) (cl : Clean d) (ne : d ≠ 0) :
    Set.EqOn (inFeed s h t d)
      (fx f b.lamP (ambient s t + out h t) d + issue s t d) f.onBench :=
  fun _ hz => a.equation i hd cl ne t hz

theorem det_feed (hd : d.size ≤ b.blank.cap) (dt : Det d) (ne : d ≠ 0) :
    Set.EqOn (inFeed s h t d)
      (fx f b.lamP (ambient s t + out h t) d - fx f b.lamP (ambient s t) d) f.onBench := by
  intro _ hz
  rw [a.feed i t hd dt.1 ne hz, sub_eq_add_neg, Pi.add_apply, a.det_eq hd ne dt t hz]
  rfl

theorem in_glow [FourierTheory] [TransferTheory] [FilterTheory] [ElemTheory]
    (hd : d.size ≤ b.blank.cap) (dt : Det d)
    (prev : ∀ e < d, f.Detunes (payload e) (out h t e)) :
    f.Detunes (payload d) (inFeed s h t d) := by
  by_cases ne : d = 0
  · rw [ne, a.in_zero i]
    exact Gateway.Voices.const a.bench _
  have v := (a.out_cue i t).voices b.lamP ne (a.wall hd)
    (fun _ he _ => (a.bg_det ((MI.size_mono he.le).trans hd)
      (dt.mono he.le) t).add (prev _ he))
  exact (v.add (a.glow hd dt t)).congr a.bench (a.feed i t hd dt.1 ne).symm

theorem agree
    (x : Account b u f s P)
    {g e} {s' : Slipway b (f.reload g e)} {P' h'}
    (x' : Account b u (f.reload g e) s' P')
    (a' : StageLeft s') (i' : Tape s' h')
    (hd : d.size ≤ b.blank.cap) (dt : Det d)
    (prev : ∀ k < d, Set.EqOn (out h t k) (out h' t k) f.onBench) :
    Set.EqOn (inFeed s h t d) (inFeed s' h' t d) f.onBench := by
  by_cases ne : d = 0
  · subst d
    intro z _
    rw [a.in_zero i, a'.in_zero i']
  refine (a.det_feed i t hd dt ne).trans (Set.EqOn.trans ?_ (a'.det_feed i' t hd dt ne).symm)
  have eq (k) (hk : k < d) : Set.EqOn (ambient s t k) (ambient s' t k) f.onBench :=
    fun z _ => congrFun (x.bg_eq x' (dt.mono hk.le) t) z
  intro z hz
  simp only [Pi.sub_apply]
  apply congrArg₂ (· - ·)
  · exact (a.out_cue i t).agree _ (M' := ambient s' t + out h' t) ne
      (fun k hk _ hz => congrArg₂ (· + ·) (eq k hk hz) (prev k hk hz)) hz
  · exact (a.cue t).agree _ ne eq hz

end StageLeft
end Wave
end

/-!
## Unison through detuning

Turning the station solver tickets into per-slot laws and proving
coherence between reloaded solutions on detuning rows.
-/

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

open Register

namespace Gateway

theorem front_of_bench {f : Gateway} {p} (hp : p ∈ f.bench) :
    f.c.FrontRow p.2.1 :=
  fun _ h => le_trans (le_trans
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) f.c.boxEnd_pos.le)
    (half_pos (show 0 < f.road.center from mon_pos _)).le) (hp.2 _ h)

theorem Benched.near_bench {f : Gateway} (b : f.Benched) {p} (hp : p ∈ f.bench) :
    f.bench ∈ nhdsZ p :=
  Filter.mem_of_superset Road.Stage.hood_near ((b.stage .regular).closed p hp)

end Gateway

namespace ED

theorem gauge_deck {c : Chance} (r : c.Rock) {p y} (hp : p ∈ c.rock)
    (hy : c.DeckY y) (s) : gauge c s (p + (0, 0, y)) = gauge c s p := by
  have m := r.met.deck hp hy
  have g : c.gp (p + (0, 0, y)) = c.gp p :=
    Matrix.ext fun i j => KC.ofK_injective (congrArg (fun m : KM => m i j) m)
  rw [gauge, m, g, r.vol.deck hp hy]
  rfl

end ED

namespace Wave.Sheet
open Fees
variable {σ : Type} {f : Gateway} {s : Sheet f σ} {Λp : KC}
  {q : Glider.Book f} {a : Rail f} {d : Index f.c σ} {ℓ : f.register.Label}

namespace TicketED
variable {G : ED.Lane} (b : f.Benched) (sl : s.slate.Ready Λp)
  (h : s.TicketED a d ℓ G)

include b sl h

theorem driven (rings : ED.Rings f.road) (hd : ℓ.D ≠ 0) :
    ED.Driven f.road ℓ Λp (s.yl d ℓ) (s.sl d ℓ) := by
  have g := sl.light h.input
  have side : ℓ.side = true := by simp [Label.side, hd]
  refine ⟨h.input.allowed, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (g.lane.hol hp.1).congr
      (h.get.symm.mono ((b.stage .regular).closed p hp))
  · intro p hp; rw [h.get hp]
    exact fun ne => g.lane.live ne
  · obtain ⟨p, g1, g2⟩ := h.input.rich
    refine ⟨p, fun z hz => ?_⟩
    rw [h.get hz]
    exact (g.price g1 g2).1 _
  · intro p hp; rw [h.get hp.1, ← side]
    exact g.slice _
  · intro p hp
    have e := g.test p (Gateway.front_of_bench (f := f) hp.1)
    rw [Finset.sum_eq_zero, sub_zero, side] at e
    · rw [h.source hp.1, Chance.lin, f.road.c.pack_congr
        (Filter.mem_of_superset (b.near_bench hp.1) h.get)
        (Filter.EventuallyEq.refl ..)]
      exact e
    · intro t _
      rw [(g.ends t).quiet (fun no => hd no.d), (rings.linear _ _).map_zero]
      rfl

theorem launch (r : f.c.Rock)
    {l n p} (hn : (n : ℤ) ≠ 0) (e : ℓ = .beam l n) (hp : p ∈ f.bench)
    (hy : f.c.DeckY (p.2.2 - f.start l)) :
    ED.readD f.c (s.yl d ℓ) p = a.ed d ℓ (p.1, p.2.1) := by
  have g := sl.light h.input
  let z : Place := (p.1, p.2.1, f.start l)
  have e' : z + (0, 0, p.2.2 - f.start l) = p :=
    Prod.ext (add_zero _) (Prod.ext (add_zero _) (add_sub_cancel ..))
  have h1 := ED.gauge_deck r (b.rock (show z ∈ f.bench from hp)) hy true
  have h2 := g.lane.period (show f.road.c.Loop 0 from Round.zero) hy z
  rw [e'] at h1 h2
  rw [ED.readD, h.get hp, h1, h2]
  exact g.launch hn e _ _

omit b in
theorem act {p} (hs : ∀ z ∈ f.bench, Price p (s.sl d ℓ z)) (he : Price p (a.ed d ℓ)) :
    (∀ z ∈ f.bench, Price p (s.yl d ℓ z)) ∧
    ∀ {i n}, ℓ = .note i n → ∀ j, Price p (s.knot d j i n) := by
  have act : ED.Cheap p G f.road.Act := by
    intro z hz; rw [← h.source hz]; exact hs z hz
  have c := (sl.light h.input).act act (fun z => he.apply z)
  constructor
  · intro z hz; rw [h.get hz]; exact c.1 z hz
  · intro i n e j
    rw [h.knot e]
    exact c.2 j

end TicketED
end Wave.Sheet

namespace Wave
section Labels

omit [Request] [Design] [Forecast]
variable {r : Register} {ℓ : r.Label}

theorem slot_cases (ℓ : r.Label) : ℓ.Hard ∨ ℓ.Gliding ∨ ℓ = 0 := by
  by_cases hd : ℓ.D = 0
  · by_cases he : ℓ.E = 0
    · by_cases hg : ℓ.G = 0
      · exact .inr (.inr (Label.ext hd he hg))
      · exact .inr (.inl ⟨hd, he, hg⟩)
    · exact .inl (.inr he)
  · exact .inl (.inl hd)

theorem gliding_primary (j : r.Glider) {n : ℤ} (hn : n ≠ 0) : (Label.primary j n).Gliding :=
  ⟨by simp, by simp, by simpa using hn⟩

theorem hard_beam (l : r.Leaf) {n : ℤ} (hn : n ≠ 0) : (Label.beam l n).Hard :=
  .inl (by simpa using hn)

theorem hard_note (i : r.Carrier) {n : ℤ} (hn : n ≠ 0) : (Label.note i n).Hard :=
  .inr (by simpa using hn)

end Labels

namespace Sheet
open Fees
variable {σ : Type} [Finite σ] {f : Gateway} {s : Sheet f σ} {Λp : KC}
  {q : Glider.Book f} {a : Rail f} {d : Index f.c σ} {ℓ : f.register.Label}

theorem Glide.price (h : s.Glide q a d ℓ) (pre : Prepped f Λp q)
    {p} (hs : ∀ z ∈ f.bench, Price p (s.sl d ℓ z)) (hg : Price p (a.gl d ℓ)) :
    (∀ z ∈ f.bench, Price (p - slotFee f) (s.yl d ℓ z)) ∧
    ∀ {j}, ℓ = .primary j 1 → Price (p - slotFee f) (s.tail d j) := by
  have i : Price p (s.gli d ℓ) := by
    intro z
    unfold gli
    by_cases hz : z ∈ f.bench
    · rw [Set.indicator_of_mem hz]
      exact hs z hz
    · rw [Set.indicator_of_notMem hz]
      exact Price.zero
  obtain ⟨y, t⟩ := (pre.ok.act.reply false h.ask).price i hg
  constructor
  · intro z hz; rw [h.get hz]; exact y.apply z
  · intro j e; rw [h.tail e]; exact t

theorem Slot.make (pre : Prepped f Λp q) (sl : s.slate.Ready Λp)
    (r : f.c.Rock) (rings : ED.Rings f.road)
    (ed : ℓ.Hard → ∃ G, s.TicketED a d ℓ G)
    (gl : ℓ.Gliding → s.Glide q a d ℓ)
    (soft : ℓ = 0 → ∀ {p}, (∀ z ∈ f.bench, Price p (s.sl d ℓ z)) →
      ∀ z ∈ f.bench, Price (p - f.c.ω) (s.yl d ℓ z))
    (k0 : ∀ h i, s.knot d h i 0 = 0) : s.Slot Λp q a d ℓ where
  ed := ed
  driven hd := (ed (.inl hd)).elim fun _ h => h.driven pre.benched sl rings hd
  launch hn e := (ed (e ▸ hard_beam _ hn)).elim fun _ h => h.launch pre.benched sl r hn e
  glide := gl
  price {p} hs he hg := by
    have fee : p - slotFee f ≤ p := by unfold slotFee; eprice [f.c.y.pos]
    refine ⟨?_, ?_, ?_⟩
    · rcases slot_cases ℓ with hd|gl'|e
      · obtain ⟨_, h⟩ := ed hd
        exact fun z hz => ((h.act sl hs he).1 z hz).mono fee
      · exact ((gl gl').price pre hs hg).1
      · exact fun z hz => (soft e hs z hz).mono (by unfold slotFee; eprice [f.c.y.pos])
    · intro j e
      exact ((gl (e ▸ gliding_primary _ one_ne_zero)).price pre hs hg).2 e
    · intro i n e k
      by_cases hn : n = 0
      · rw [hn, k0]; exact Price.zero
      obtain ⟨_, h⟩ := ed (e ▸ hard_note _ hn)
      exact ((h.act sl hs he).2 e k).mono fee

section Promote

omit [Finite σ] in
private theorem det_token {t} (dt : Det d) (e : d = token t) : t.det :=
  dt.2 _ (by simp [e, token])

omit [Finite σ] in
private theorem det_ed (dt : Det d) (v : a.Valid) :
    (a.ed d ℓ ≠ 0 → f.Det ℓ) ∧
      ∀ p q x, a.ed d ℓ (p, x) = a.ed d ℓ (q, x) := by
  by_cases z : a.ed d ℓ = 0
  · rw [z]; exact ⟨fun h => (h rfl).elim, fun _ _ _ => rfl⟩
  rcases Rail.ed_ne z with ⟨l, e, sign, _⟩|⟨i, e, _⟩
  · have t := det_token dt e
    have inj : ∀ a j, ((Sum.inr a, j) : f.Leaf) ≠ l := by
      rintro ⟨a, b⟩ j rfl
      simp [Press.token] at t
      split at t <;> exact t
    obtain ⟨n, rfl⟩ : ∃ n, ℓ = .beam l n := sign.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
    constructor
    · exact fun _ => ⟨by simp, by simp, fun a j => by simp [(inj a j).symm]⟩
    · intro p q x
      rw [Rail.ed_beam, ite_eq_left e]
      split
      · exact v.still t ..
      split
      · exact congrArg star (v.still t p q x)
      · rfl
  · exact (det_token dt e).elim

abbrev Wide (f : Gateway) (F : ED.Lane) :=
  ED.Still f.road F ∧ ED.Glow f.road F

variable (b : f.Benched)
include b

theorem Wide.congr {F G} (h : Wide f F) (e : Set.EqOn F G f.bench) :
    Wide f G :=
  ⟨fun _ _ _ _ hx => (e hx).symm.trans ((h.1 _ _ _ _ hx).trans (e hx)),
   fun p hp => (h.2 _ hp).congr (e.mono ((b.stage .glow).closed p hp))⟩

theorem slot_promote (sl : s.slate.Ready Λp) (v : a.Valid)
    (solve : ∀ {ℓ}, f.road.Tickets ℓ → s.Slot Λp q a d ℓ)
    (soft : Wide f (s.sl d 0) → Wide f (s.yl d 0))
    (dt : Det d) (hs : f.Detunes (payload d) (s.S d)) (hy : f.Tunes (payload d) (s.y d)) :
    f.Detunes (payload d) (s.y d) := by
  have det {ℓ} (tk : f.road.Tickets ℓ) (no : ¬ f.Det ℓ) : Set.EqOn (s.yl d ℓ) 0 f.bench := by
    refine ((solve tk).silent (fun z hz => ?_) ?_ ?_).yl
    · exact by_contra fun nz => no (hs.det tk hz nz)
    · exact by_contra fun nz => no ((det_ed dt v).1 nz)
    · by_contra nz
      obtain ⟨_, e, _⟩ := Rail.gl_ne nz
      exact det_token dt e
  have wide {ℓ} (tk : f.road.Tickets ℓ) : Wide f (s.yl d ℓ) := by
    have ws : Wide f (s.sl d ℓ) :=
      ⟨fun _ _ _ _ hp => hs.still tk hp rfl, fun _ hp => hs.wheels.hol _ hp _ tk⟩
    by_cases yes : f.Det ℓ
    · by_cases hd : ℓ.D = 0
      · have : ℓ = 0 := Label.ext hd yes.e yes.g
        subst ℓ; exact soft ws
      obtain ⟨G, h⟩ := (solve tk).ed (.inl hd)
      have wg := ws.congr b h.source
      have light := sl.light h.input
      exact Wide.congr b ⟨light.still hd wg.1 (det_ed dt v).2, light.glow hd wg.2⟩
        h.get.symm
    · exact Wide.congr b ⟨fun _ _ _ _ _ => rfl, fun _ _ => .const _⟩ (det tk yes).symm
  refine ⟨⟨hy.wheels.hums, fun _ hp _ tk => (wide tk).2 _ hp⟩, hy.lift, hy.deck,
    fun _ => ⟨fun tk hp nz => by_contra fun no => nz (det tk no hp), ?_⟩⟩
  rintro _ ⟨u, p⟩ ⟨v, q⟩ tk hp (e : p = q)
  subst q; exact (wide tk).1 _ _ _ _ hp

end Promote

end Sheet

omit [Request] [Design] [Forecast] in
theorem test_lin (G : ED.Gauge) : IsLinearMap KC G.test := SW.lin_test _ _

namespace Unison
open ED Fees
variable {σ : Type} {f : Gateway} {Λp : KC} {ℓ : f.register.Label}

section
variable {y y' G G' : Lane}

private theorem rewind {g e} (h : Driven (f.reload g e).road ℓ Λp y G) (dl : f.Det ℓ) :
    Driven f.road ℓ Λp y G where
  allowed := h.allowed
  hol := h.hol
  live p hp ne := (f.reload g e).live_reload f.g f.more dl (h.live p hp ne)
  rich := h.rich
  slice p hp := h.slice p ⟨hp.1, f.live_reload g e dl hp.2⟩
  test p hp := by
    rw [← f.momentum_reload g e dl]
    exact h.test p ⟨hp.1, f.live_reload g e dl hp.2⟩

private theorem diff [ArcTheory] (b : f.Benched)
    (h : Driven f.road ℓ Λp y G) (h' : Driven f.road ℓ Λp y' G')
    (eq : Set.EqOn G G' f.bench) :
    Driven f.road ℓ Λp (y - y') 0 where
  allowed := h.allowed
  hol p hp := (h.hol p hp).sub (h'.hol p hp)
  live p hp ne := by
    by_cases z : y p = 0
    · apply h'.live p hp; intro z'
      apply ne; rw [Pi.sub_apply, z, z', sub_self]
    · exact h.live p hp z
  rich := by
    obtain ⟨c, hc⟩ := h.rich
    obtain ⟨d, hd⟩ := h'.rich
    exact ⟨min c d, fun p hp =>
      ((hc p hp).mono (min_le_left ..)).sub ((hd p hp).mono (min_le_right ..))⟩
  slice p hp := SW.Slice.sub (h.slice p hp) (h'.slice p hp)
  test p hp := by
    have m := ((b.stage .regular).hol_momentum hp.1 hp.2).atZ Road.Stage.hood_near
    rw [show y - y' = fun p => y p - y' p from rfl,
      Chance.lin_sub _ _ ((h.hol p hp.1).atZ Road.Stage.hood_near)
        ((h'.hol p hp.1).atZ Road.Stage.hood_near) m]
    rw [show (0:Lane) p = G p - G' p by rw [eq hp.1, sub_self]; rfl,
      sub_add_sub_comm, (test_lin _).map_sub, h.test p hp, h'.test p hp, sub_self]

end

section
variable [Finite σ]
  {g e} {a : Rail f} {a' : Rail (f.reload g e)}
  {s : Sheet f σ} {s' : Sheet (f.reload g e) σ}
  {q : Glider.Book f} {q' : Glider.Book (f.reload g e)} {d : Index f.c σ}

omit [Finite σ] in
private theorem shot
    (shoot : ∀ l, (f.token l).det → a.shoot l = a'.shoot l)
    (dt : Det d) (l n) :
    a.ed d (.beam l n) = a'.ed d (.beam l n) := by
  rw [Rail.ed_beam, Rail.ed_beam]
  by_cases h : d = token (f.token l)
  · rw [ite_eq_left h, ite_eq_left h, shoot l (Sheet.det_token dt h)]
  · rw [ite_eq_right h, ite_eq_right h]

variable [ArcTheory] [FourierTheory]

private theorem reply
    (b : f.Benched) (b' : (f.reload g e).Benched)
    (sharp : Sharp f Λp)
    (shoot : ∀ l, (f.token l).det → a.shoot l = a'.shoot l)
    (h : s.Row Λp q a d) (h' : s'.Row Λp q' a' d)
    (dt : Det d) (tk : f.road.Tickets ℓ)
    (dl : f.Det ℓ) (hd : ℓ.D ≠ 0)
    (eq : Set.EqOn (s.sl d ℓ) (s'.sl d ℓ) f.bench) :
    Set.EqOn (s.yl d ℓ) (s'.yl d ℓ) f.bench := by
  intro p hp
  apply sub_eq_zero.mp
  refine sharp.unique (diff b ((h.slot tk).driven hd)
    (rewind ((h'.slot tk).driven hd) dl) eq) hd ?_ ?_ p hp
  · rintro ⟨l, n, hn, rfl⟩ j hj z hz hy
    have : l = j := by
      by_contra no
      apply hj
      simp [no]
    subst j
    rw [readD, Pi.sub_apply, Gauge.read, (Pit.linear_read (R := KC) _).map_sub, sub_eq_zero]
    exact ((h.slot tk).launch hn rfl hz.1 hy).trans
      ((congrFun (shot shoot dt l n) _).trans ((h'.slot tk).launch hn rfl hz.1 hy).symm)
  · intro _
    exact ((h.y.tunes.lift_lane b ℓ).sub (h'.y.tunes.lift_lane b' ℓ)).mono (fun _ hz => hz.1)

theorem response
    (b : f.Benched) (b' : (f.reload g e).Benched)
    (sharp : Sharp f Λp)
    (shoot : ∀ l, (f.token l).det → a.shoot l = a'.shoot l)
    (h : s.Row Λp q a d) (h' : s'.Row Λp q' a' d)
    (dt : Det d)
    (eq : Set.EqOn (s.S d) (s'.S d) f.onBench)
    (soft : Set.EqOn (s.sl d 0) (s'.sl d 0) f.bench →
      Set.EqOn (s.yl d 0) (s'.yl d 0) f.bench) :
    Set.EqOn (s.y d) (s'.y d) f.onBench := by
  have y := h.y.detunes dt
  have y' := h'.y.detunes dt
  refine (y.reload g e h.wall b').wheels.eq_of y'.wheels (b'.stage _) h.wall h'.wall ?_
  intro ℓ tk
  refine (y.reload_band g e h.wall b' tk).trans ?_
  by_cases dl : f.Det ℓ
  · have hs : Set.EqOn (s.sl d ℓ) (s'.sl d ℓ) f.bench := by
      rw [Sheet.sl, Sheet.sl, f.band_det_reload g e dl]
      exact Road.band_congr (R := f.road) eq ℓ
    by_cases hd : ℓ.D = 0
    · have : ℓ = 0 := Label.ext hd dl.e dl.g
      subst ℓ; exact soft hs
    exact reply b b' sharp shoot h h' dt tk dl hd hs
  intro p hp
  exact (not_ne_iff.mp (mt (y.det tk hp) dl)).trans
    (not_ne_iff.mp (mt (y'.det tk hp) dl)).symm

end
end Unison

open Fees Pict

variable {b : House} {u : Fan.Ash b.active} {f : Gateway}
  {s : Slipway b f} {P : Shelf} {a : Rail f}

namespace Account
variable (x : Account b u f s P)
include x

omit x [Request] [Design] [Forecast] [Zoom] in
private theorem write_good {L A V : Type} [Zero V] [Star V]
    (Q : V → Prop) (z : Q 0) (bar : ∀ v, Q v → Q (star v))
    {g : A → ℤ → L} {v} (pv : ∀ i, Q (v i)) (ℓ) :
    Q (Rail.write g v ℓ) := by
  unfold Rail.write; split
  · apply pv
  · split
    · exact bar _ (pv _)
    · exact z

theorem fund_token (t) : s.cost (token t) + 1.5 * b.blank.fee ≤ Wave.fund f t := by
  rw [x.cost, bill_token, x.fee, Wave.fund]
  eprice [f.c.y.pos]

theorem ed_price (h : a.Funded) (d ℓ) :
    Price (s.cost d + 1.5 * b.blank.fee) (a.ed d ℓ) := by
  have bar : ∀ v : Slice → Screen, Price (s.cost d + 1.5 * b.blank.fee) v →
      Price (s.cost d + 1.5 * b.blank.fee) (star v) :=
    fun _ p i j => (p.apply i |>.apply j).conj
  refine Price.add (write_good _ .zero bar ?_ _) (write_good _ .zero bar ?_ _)
  · intro l
    split
    · subst d; exact (h.shoot_price l).mono (x.fund_token _)
    · exact .zero
  · intro i
    split
    · subst d
      cases i with
      | inl => exact Price.zero
      | inr j => exact (h.trace_price.apply j).mono (x.fund_token _)
    · exact .zero

theorem gl_price (h : a.Funded) (d ℓ) :
    Price (s.cost d + 1.5 * b.blank.fee) (a.gl d ℓ) := by
  refine write_good _ .zero (fun _ p i => (p.apply i).conj) ?_ _
  intro j
  split
  · subst d
    exact (h.pin_price.apply j).mono (x.fund_token _)
  · exact .zero

end Account

/-! ## Assembling the compact sheet

Around a fixed solve (and a single control value, here 0), index
row outputs by coefficient. It suffices to check the tickets row by
row, before upgrading any waves to detuning width.
-/

structure Tokens (f : Gateway) where
  tail : f.Glider → K → KC
  knot : HalfBelt → f.Carrier → ℤ → Slice → Screen

def page (s : Slipway b f) (sl : ED.Slate f.road)
    (h : Program b f) (ts : RowID b f → Tokens f) : Sheet f b.blank.Stamp where
  slate := sl
  y := out h 0
  S := inFeed s h 0
  bg := ambient s 0
  issue := Booth.issue s 0
  tail d := (ts d).tail
  knot d := (ts d).knot

namespace Sheet

open scoped ComplexConjugate

structure Color {σ : Type} [Finite σ] (f : Gateway) (d : Index f.c σ) (u : Cyl → KM) :
    Prop where
  tunes : f.Tunes (payload d) u
  symm {z} : z ∈ f.onBench → (u z).IsSymm
  pay {ℓ p} : f.road.Tickets ℓ → p ∈ f.bench → f.road.band ℓ u p ≠ 0 →
    f.road.Pays (letters d) (load d) (traces d) ℓ p.2.1
  real : Clean d → ∀ {z}, z ∈ f.onBench → ∀ i j, conj (u z i j) = u z i j

theorem Color.row {σ : Type} [Finite σ] {d : Index f.c σ} {u}
    (c : Color f d u) (det : Det d → f.Detunes (payload d) u) :
    RowVoice f d u := ⟨c.tunes, det, c.symm, c.pay⟩

end Sheet

abbrev Choir := Gateway → Harp.Pad

/-- Available tickets for this performance. -/
structure StudioKit (u : Fan.Ash b.active) (C : Choir) (s : Slipway b f)
    (P : Shelf) (q : Glider.Book f) (sl : ED.Slate f.road) : Prop
    extends Account b u f s P where
  choir : Harp.Session b.h.lam C
  left : StageLeft s
  book : Prepped f b.lamP q
  sharp : ED.Sharp f b.lamP
  rings : ED.Rings f.road
  slate : sl.Ready b.lamP

structure ProgramNotes (u : Fan.Ash b.active) (C : Choir) (s : Slipway b f)
    (P : Shelf) (q : Glider.Book f) (sl : ED.Slate f.road)
    (a : Rail f) (h : Program b f) (ts : RowID b f → Tokens f) : Prop
    extends StudioKit u C s P q sl where
  funded : a.Funded
  tape_ok : Tape s h
  bg {d} : d.size ≤ b.blank.cap → Sheet.Color f d (ambient s 0 d)
  y {d} : d.size ≤ b.blank.cap → Sheet.Color f d (out h 0 d)
  S {d} : d.size ≤ b.blank.cap → Sheet.Color f d (inFeed s h 0 d)
  soft {d} : d.size ≤ b.blank.cap →
    f.bench.EqOn ((page s sl h ts).yl d 0) (Harp.note f (C f (s.S h d)) 0)
  ed {d ℓ} : d.size ≤ b.blank.cap → f.road.Tickets ℓ → ℓ.Hard →
    ∃ G, (page s sl h ts).TicketED a d ℓ G
  gl {d ℓ} : d.size ≤ b.blank.cap → f.road.Tickets ℓ → ℓ.Gliding →
    (page s sl h ts).Glide q a d ℓ
  seals {d} : d.size ≤ b.blank.cap → (page s sl h ts).Seals d
  mirror {d} : d.size ≤ b.blank.cap →
    ∀ r i n, (ts (b.blank.flip d)).knot r i (-n) = star ((ts d).knot r i n)

namespace ProgramNotes
variable {C : Choir} {q : Glider.Book f} {sl : ED.Slate f.road}
  {h : Program b f} {ts : RowID b f → Tokens f}
  (k : ProgramNotes u C s P q sl a h ts) {d : RowID b f}

include k

theorem cord (hd : d.size ≤ b.blank.cap) : Harp.Cord f (s.S h d) := by
  have i := (k.invoice.source k.tape_ok.inc).line hd
  exact ⟨(k.low_packet hd i).mono k.won le_rfl (k.payload_wall hd), _, i.price⟩

theorem harp (hd : d.size ≤ b.blank.cap) :
    Harp.Reply f b.h.lam (s.S h d) (C f (s.S h d)) :=
  (k.choir.ready k.toUsable).reply (k.cord hd)

local notation "ss" => page s sl h ts

theorem slot (hd : d.size ≤ b.blank.cap) {ℓ} (tk : f.road.Tickets ℓ) :
    (ss).Slot b.lamP q a d ℓ := by
  refine .make k.book k.slate k.left.rock k.rings (k.ed hd tk) (k.gl hd tk) ?_ ?_
  · rintro rfl p hp z hz
    rw [k.soft hd hz]
    exact (k.harp hd).act 0 hp z hz
  · exact fun _ _ => by_contra fun nz => ((k.seals hd).address nz).nonzero rfl

theorem pay [PouchTheory] [FourierTheory]
    (hd : d.size ≤ b.blank.cap) {p} (ge : d ≠ 0 → p ≤ s.cost d) :
    (ss).Pay d p := by
  have seals := k.seals hd
  by_cases ne : d = 0
  · subst d
    refine ⟨fun z _ => ?_, fun z _ => ?_, fun ne => (ne rfl).elim, ?_, ?_⟩
    · change Price _ (out h 0 0 z)
      rw [StageLeft.out_zero k.tape_ok]
      exact Price.zero
    · change Price _ (inFeed s h 0 0 z)
      rw [k.left.in_zero k.tape_ok]
      exact Price.zero
    · intro j
      have e : (ss).tail 0 j = 0 := by
        by_contra nz
        simpa [load_zero] using (seals.load nz).1
      rw [e]; exact .zero
    · intro r i n
      have e : (ss).knot 0 r i n = 0 := by
        by_contra nz
        have t := seals.address nz
        exact t.nonzero (by simpa [letters_zero] using t.letters)
      rw [e]; exact .zero
  have cs := k.cost_S (k.invoice.source k.tape_ok.inc) hd 0
  have ge' : p ≤ s.cost d + earnings f := (ge ne).trans (by unfold earnings; eprice [f.c.y.pos])
  have ge'' : p ≤ s.cost d + earnings f - slotFee f :=
    (ge ne).trans (by unfold earnings slotFee; eprice [f.c.y.pos])
  have earns {ℓ} (tk : f.pay.Allowed (payload d) ℓ) :
      (ss).Earns d ℓ (s.cost d + earnings f - slotFee f) := by
    have cov : s.cost d + earnings f ≤ s.cost d + 1.5 * b.blank.fee := by
      rw [earnings, k.fee]; eprice [f.c.y.pos]
    exact (k.slot hd (tk.mono (k.payload_wall hd))).price
      (fun z hz => (k.S hd).tunes.wheels.band_price hz (fun _ _ => cs _ hz))
      ((k.ed_price k.funded d ℓ).mono cov) ((k.gl_price k.funded d ℓ).mono cov)
  refine ⟨fun z hz => (k.cost_y k.tape_ok.inc hd 0 z hz).mono (ge ne),
    fun z hz => (cs z hz).mono ge', fun _ z hz => (k.cost_bg hd ne 0 z hz).mono ge', ?_, ?_⟩
  · intro j
    by_cases e : (ss).tail d j = 0
    · rw [e]; exact .zero
    exact ((earns (seals.load e).2).tail rfl).mono ge''
  · intro r i n
    by_cases e : (ss).knot d r i n = 0
    · rw [e]; exact .zero
    exact ((earns (seals.address e).allowed).knot rfl r).mono ge''

variable [ArcTheory] [PouchTheory] [PocketTheory] [Bare.Theory] [RawTheory]
  [Pouch.BareTheory] [FourierTheory] [TransferTheory] [FilterTheory] [ElemTheory]

theorem clear (hd : d.size ≤ b.blank.cap) (cl : Clean d) :
    (ss).Clear b.lamP d where
  bg := k.left.bg hd 0
  issue := k.left.income hd cl 0
  equation ne _ hz := k.left.feed k.tape_ok 0 hd cl ne hz
  bg_real := (k.bg hd).real cl
  y_real := (k.y hd).real cl
  S_real := (k.S hd).real cl
  knot r i n := by
    have e := k.mirror hd r i n
    rw [cl.flip_eq] at e
    exact e

theorem row (hd : d.size ≤ b.blank.cap) : (ss).Row b.lamP q a d := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    have glow (dt : Det d) :=
      k.left.in_glow k.tape_ok 0 hd dt (fun _ he =>
        (ih _ he ((MI.size_mono he.le).trans hd)).y.detunes (dt.mono he.le))
    refine ⟨k.payload2 hd, (k.bg hd).row (k.left.bg_det hd · 0),
      (k.y hd).row ?_, (k.S hd).row glow, k.seals hd, k.pay hd k.minimal, k.slot hd, k.clear hd⟩
    intro dt
    refine Sheet.slot_promote k.book.benched k.slate k.funded.toValid (k.slot hd) ?_ dt
      (glow dt) (k.y hd).tunes
    rintro ⟨still, wide⟩
    exact Sheet.Wide.congr k.book.benched ⟨(k.harp hd).still 0 still, (k.harp hd).glow 0 wide⟩
      (k.soft hd).symm

theorem ready : (ss).Ready b.blank.cap b.lamP q a where
  prepped := k.book
  funded := k.funded
  slate := k.slate
  cap_pos := k.blank_pos
  row := k.row
  y_zero := StageLeft.out_zero k.tape_ok 0
  S_zero := k.left.in_zero k.tape_ok 0
  head hz := k.bg_head 0 hz
  spot hz := (k.left.out_cue k.tape_ok 0).spot hz

theorem accord {g e s' P' q' sl' h' ts'} {a' : Rail (f.reload g e)}
    (k' : ProgramNotes u C s' P' q' sl' a' h' ts')
    (shoot : ∀ l, (f.token l).det → a.shoot l = a'.shoot l) :
    (ss).AccordDet b.blank.cap (page s' sl' h' ts') where
  bg {_} _ dt := fun z _ => congrFun (k.bg_eq k'.toAccount dt 0) z
  y {d} hd dt := by
    induction d using WellFoundedLT.induction with
    | ind d ih =>
      refine Unison.response k.book.benched k'.book.benched k.sharp shoot
        (k.row hd) (k'.row hd) dt ?_ ?_
      · exact k.left.agree k.tape_ok 0 k.toAccount k'.toAccount k'.left k'.tape_ok hd dt
          (fun _ he => ih _ he ((MI.size_mono he.le).trans hd) (dt.mono he.le))
      · intro e
        exact (k.soft hd).trans ((k.choir.agree k.toUsable k'.toUsable
          (k.cord hd) (k'.cord hd) e).trans (k'.soft hd).symm)

omit [ArcTheory] [PouchTheory] [PocketTheory] [Bare.Theory] [RawTheory]
  [Pouch.BareTheory] [FourierTheory] [TransferTheory] [FilterTheory] [ElemTheory] in
theorem knots_star (r i n) : (ss).knots b.blank.cap r i (-n) =
    star ((ss).knots b.blank.cap r i n) := by
  simp only [Sheet.knots, Finset.sum_apply, star_sum]
  have fw (d : RowID b f) (hd : d ∈ MI.cap b.blank.cap) : b.blank.flip d ∈ MI.cap b.blank.cap :=
    MI.mem_cap.mpr ((k.blank_specs.size_flip d).le.trans (MI.mem_cap.mp hd))
  exact (Finset.sum_nbij' _ _ fw fw (fun d _ => k.blank_specs.flip_twice d)
    (fun d _ => k.blank_specs.flip_twice d)
    (fun _ hd => (k.mirror (MI.mem_cap.mp hd) r i n).symm)).symm

theorem printed {w : Sweep b f} (hw : w.sheet a = ss) : w.Printed q a where
  ready := hw.symm ▸ k.ready
  paid := by
    rw [hw]
    exact fun _ hd => k.pay hd fun _ => by rw [k.cost]
  conj r i n := by
    simp only [Sweep.knots, hw]
    exact k.knots_star r i n

end ProgramNotes
end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
