module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.PalPlate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveDusk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Origin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutRadar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Displaying leading plane waves

Preparatory estimates to recognize a `Sees` observation.

## Axial mean and local jets

ADS `demit`. For the observation tests it suffices to work with the
metric and variation themselves. We read the local displays by working
uniformly near the pocket point, through a width that controls our
spatial differentiation. We can use a very narrow width for the
remainders (beyond leading waves), and we do *not* need the leading
band powers to be stable across different tests. This file gives the
jet estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.View

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay

section

open ZoomCalc Pal Spool

variable [Zoom]
open scoped Matrix

def read (p : K4) (g : MF) : Jet :=
  (g p, fun i => difZ g p (Pi.single i 1))

/-- Spatial field at spot (θ and sky frozen). -/
def field (u : Spot) (g : Spot → KM) : MF := fun p => g (u.1,u.2.1,p)

def jet (g : Spot → KM) (u : Spot) : Jet :=
  read u.2.2 (field u g)

/-- Mean field, varying the passive axial angle. -/
def avg (u : Spot) (g : Spot → KM) : MF :=
  fun p => ∫ᶻ z, field (scanZ u z) g p ∂unitZ

section Algebra
variable [ArcTheory] {p : K4} {g h : MF}

theorem read_add (hg : HolAt g p) (hh : HolAt h p) :
    read p (fun y => g y + h y) = read p g + read p h :=
  Prod.ext rfl (funext fun _ => hg.difZ_add hh _)

theorem read_sub (hg : HolAt g p) (hh : HolAt h p) :
    read p (fun y => g y - h y) = read p g - read p h :=
  Prod.ext rfl (funext fun _ => hg.difZ_sub hh _)

theorem read_smul (hg : HolAt g p) (b : KC) :
    read p (fun y => b • g y) = b • read p g :=
  Prod.ext rfl (funext fun _ => ((HolAt.const b).difZ_smul' hg _).trans (by simp [read]))

theorem read_sum {ι : Type} {s : Finset ι} {g : ι → MF}
    (h : ∀ i ∈ s, HolAt (g i) p) :
    read p (fun y => ∑ i ∈ s, g i y) = ∑ i ∈ s, read p (g i) := by
  simp only [Prod.ext_iff, read, Prod.fst_sum, Prod.snd_sum, true_and]
  funext
  rw [HolAt.difZ_sum h, Finset.sum_apply]

theorem read_price {r w : ℝ} (hw : 0 ≤ w)
    (hg : Hol g (disc w p)) (hp : ∀ y ∈ disc w p, Price r (g y)) :
    Price (r-w) (read p g) := by
  refine Price.pair ((hp p (mem_disc_self ..)).mono (by linarith)) (price_pi_iff.mpr fun i =>
    Spool.price_difZ hg hp ?_)
  intro t ht
  rw [mem_disc, add_sub_cancel_left]
  have e : Price 0 (Pi.single i 1 : K4) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  simpa using ht.smul_price e

theorem dm (hg : HolAt g p) : EE.Spot.dm g p = (read p g).2 := by
  funext i
  ext1 j k
  exact hg.difZ_linear (Matrix.entryLinearMap K _ j k) _

end Algebra

variable [Request] [Design] [Forecast] {f : Gateway}

abbrev room (f : Gateway) := f.c.f * Design.c 199
abbrev Fore (f : Gateway) := cylinder f.fore
abbrev Wide (f : Gateway) := T.Glide.Adapted (room f) (Fore f) (B := KM)
abbrev neighborhood (f : Gateway) (u : Spot) := disc (room f) u.2.2

variable {u : Spot} {g h : Spot → KM}

theorem neighborhood_fore (hu : u ∈ Fore f)
    {y : K4} (hy : y ∈ neighborhood f u) : y 2 ∈ f.fore :=
  f.fore_wide hu (by xpay f.c.y.pos []) hy

theorem hol_field (hg : Wide f g) (hu : u ∈ Fore f) :
    Hol (field u g) (neighborhood f u) := by
  refine (hg.hol u hu).comp ((Hol.const u.1).pair ((Hol.const u.2.1).pair Hol.id)) ?_
  intro y hy
  have h := mem_disc.mp hy
  rw [mem_disc, high_prod_iff]
  exact ⟨by simp, high_prod_iff.mpr ⟨by simp, h⟩⟩

theorem lifts_scan (hg : Wide f g) (u : Spot) {y : K4} (hy : y 2 ∈ f.fore) :
    Lifts (fun z => field (scanZ u z) g y) := by
  unfold field scanZ
  refine hg.lifts.comp (f := fun z => ((scanZ u z).1, (scanZ u z).2.1, y))
    (.pair (.const _) (.pair (LiftsOn.pi ?_) (.const _))) (fun _ _ => hy)
  intro i
  fin_cases i
  · exact .const _
  · exact (LiftsOn.const _).mul .id
  · exact .const _

theorem lifts_jet [TransferTheory] [FilterTheory] (hg : Wide f g) :
    LiftsOn (jet g) (Fore f) := by
  refine LiftsOn.pair hg.lifts (LiftsOn.pi fun i => ?_)
  have H := hg.lifts.difZ_local fun u hu =>
    ⟨fun v hv => neighborhood_fore hu (high_prod_iff.mp (high_prod_iff.mp hv).2).2,
      hg.hol u hu⟩
  refine (H.comp (.pair .id (.const (pdir i))) (fun _ h => ⟨h, trivial⟩)).congr (fun u _ => ?_)
  apply difZ_congr_line
  filter_upwards with t
  simp [field, pdir, Prod.add_def]

variable [IntegrationTheory]

theorem hol_avg (hg : Wide f g) (hu : u ∈ Fore f) :
    Hol (avg u g) (neighborhood f u) :=
  hol_integralZ (fun z _ => hol_field (u := scanZ u z) hg hu)
    (fun _ hy => ((lifts_scan hg u (neighborhood_fore hu hy)).mono
      (Set.subset_univ _)).integrableZ)

theorem avg_read (hg : Wide f g) (hu : u ∈ Fore f) :
    read u.2.2 (avg u g) = ∫ᶻ z, jet g (scanZ u z) ∂unitZ := by
  refine Prod.ext ((fst_integralZ unitZ (fun z => jet g (scanZ u z))).symm) ?_
  rw [snd_integralZ]
  funext i
  rw [integralZ_apply]
  exact (hasDifZ_integralZ_finite_hol (μ := unitZ)
    (f := fun p z => field (scanZ u z) g p)
    (fun z _ => hol_field (u := scanZ u z) hg hu)
    (fun _ hy => (lifts_scan hg u (neighborhood_fore hu hy)).mono (Set.subset_univ _))
    ⟨_, fun _ h => h⟩ _).difZ

/-! ### Quiet background -/

abbrev margin (f : Gateway) := f.c.f * f.c.m.v 222

/-- Healthy and slowly varying to high accuracy. -/
structure Calm (f : Gateway) (g : Spot → KM) : Prop where
  valid : f.c.Valid
  wide : Wide f g
  nominal {u : Spot} : u ∈ Fore f → Logic.Background (nick f) (Wake.nom f u.2.2)
  healthy {u : Spot} : u ∈ Fore f → Logic.Background (nick f) (g u)
  cost {u : Spot} : u ∈ Fore f → Price (margin f) (g u - Wake.nom f u.2.2)

variable [GenericTheory]

namespace Calm
variable (c : Calm f g)
include c

theorem avg_cost (u : Spot) {p : K4} (hp : p 2 ∈ f.fore) :
    Price (margin f) (avg u g p - Wake.nom f p) := by
  rw [avg, ← unitZ_const (A := K) (Wake.nom f p), ← integralZ_sub, ← zero_add (margin f)]
  exact price_integralZ_finite (by rw [unitZ_mass]; exact .one)
    (((lifts_scan c.wide u hp).mono (Set.subset_univ _)).sub (.const _))
    (fun _ _ => c.cost hp)

theorem avg_healthy (hu : u ∈ Fore f) :
    Logic.Background (nick f) (avg u g u.2.2) := by
  apply Wake.near_background (by xpay f.c.y.pos []) (c.nominal hu) ?_
    ((c.avg_cost u hu).mono (by xpay f.c.y.pos []))
  unfold avg
  rw [Matrix.IsSymm]
  refine (map_integralZ unitZ (fun z => field (scanZ u z) g u.2.2)
    (Matrix.transposeLinearEquiv _ _ K KC).toLinearMap).trans ?_
  exact integralZ_congr' fun z _ => (c.healthy (u := scanZ u z) hu).1

variable [ArcTheory]

theorem avg_slow (hu : u ∈ Fore f) :
    Price (-nick f) (read u.2.2 (avg u g)) := by
  have hn := Wake.nom_rate c.valid
  have hd := f.fore_anc hu
  have pn : Price (-nick f) (read u.2.2 (Wake.nom f)) :=
    (read_price (by xpay f.c.y.pos []) (hn.hol _ hd) (hn.val _ hd)).mono (by xpay f.c.y.pos [])
  have hg := hol_avg c.wide hu
  have hng : Hol (Wake.nom f) (neighborhood f u) :=
    (hn.hol _ hd).mono fun _ hy => High.mono hy (by xpay f.c.y.pos [])
  have e := read_price (by xpay f.c.y.pos []) (hg.sub hng)
    (fun _ hy => c.avg_cost u (neighborhood_fore hu hy))
  rw [read_sub ⟨_,hg⟩ ⟨_,hng⟩] at e
  simpa using (e.mono (by xpay f.c.y.pos [])).add pn

end Calm

structure Level (f : Gateway) where
  a : K
  base : ℝ
  cheap : Price (base - margin f) a
  valuable : Low (base + margin f) a

variable [ArcTheory] (U : Level f)

/-- Axial mean of the variation very small (beyond quadratic scale). -/
def Still (h : Spot → KM) (u : Spot) : Prop :=
  ∀ p ∈ neighborhood f u, Price (2*U.base + 4*margin f) (avg u h p)

/-- Putting the quiet conditions together. -/
theorem rests (cg : Calm f g) (wh : Wide f h) (hu : u ∈ Fore f)
    (quiet : Still U h u) :
    Rest f (jet g) (jet h) u U.a (read u.2.2 (avg u g)) where
  healthy z := cg.healthy (u := scanZ u z) hu
  quiet := cg.avg_healthy hu
  cost z := (cg.cost (u := scanZ u z) hu).mono (by xpay f.c.y.pos [])
  close := (cg.avg_cost u hu).mono (by xpay f.c.y.pos [])
  slow := (cg.avg_slow hu).snd
  mean := by
    rw [← avg_read wh hu]
    have e := read_price (by xpay f.c.y.pos []) (hol_avg wh hu) quiet
    have k : Price (f.c.ω - 2*(U.base + margin f)) ((pen f : KC)/U.a^2) := by
      unfold pen
      zprice [U.valuable]
    exact (k.smul e).mono (by
      linarith only [show room f ≤ 2*margin f by xpay f.c.y.pos []])

omit [ArcTheory] [IntegrationTheory] [GenericTheory] in
theorem scale_diff_price {x y : Jet} (hp : Price (U.base + 2*margin f) (x-y)) :
    Price f.c.ω (scale (pen f) U.a x - scale (pen f) U.a y) := by
  rw [scale, scale, ← smul_sub]
  have h : Price (-(U.base + margin f)) (U.a : KC)⁻¹ := by zprice [U.valuable]
  have he : Price (U.base + 2*margin f) ((x.1,(pen f : KC) • x.2) - (y.1,(pen f : KC) • y.2)) :=
    Price.pair hp.fst (by
      rw [← smul_sub]
      exact ((Price.mon _).ofK.smul hp.snd).mono (le_add_of_nonneg_left f.c.ω_pos.le))
  exact (h.smul he).mono (by
    linarith only [show f.c.ω ≤ margin f by xpay f.c.y.pos []])

end

/-!
## Observing leading waves

ADS `demit`. Here is the reduction from observing finitely many leading
terms themselves to the jet observations for quadratic calibration.
We only require the remainder on a local disc, and lane conditions
(amount, envelope derivatives and widths) individually for that test.
-/

section

open ZoomCalc Pal Spool
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

/-- Local tone and target amount: amplitude for the band display. -/
structure Tone (f : Gateway) where
  label : f.register.Label
  charge : K
  lane : Place → KM
  target : KM

namespace Tone

variable (t : Tone f)

abbrev term (u : Spot) := plane f u t.label t.charge t.target
def wave (u : Spot) := f.road.stage t.label t.lane (cyl f u)
abbrev cost := KC.I * (t.charge : KC)
def crest (u : Spot) := t.wave u + (t.wave u).map conj
def kick (u : Spot) := t.cost • t.wave u + (-t.cost) • (t.wave u).map conj

structure Visible (U : Level f) (u : Spot) (d : ℝ) : Prop where
  charge : Price (-nick f) t.charge
  k : Price (-nick f) (t.term u).k
  phase : HolAt (f.road.space t.label) (cyl f u).2.2.2
  lane : HolAt t.lane (cyl f u).2.2
  wave (z) : Hol (field (scanZ u z) t.wave) (neighborhood f u)
  amount : Price (d + 2*nick f)
    ((U.a : KC)⁻¹ • t.lane (cyl f u).2.2 - t.target)
  slow (i) : Price (d + nick f)
    ((U.a : KC)⁻¹ • (pen f : KC) • f.c.dp i t.lane (cyl f u).2.2)
private theorem phase (u : Spot) (z : K) :
    KC.phase (f.road.arg t.label (cyl f (scanZ u z))) =
      waveZ (t.term u).freq z * KC.phase (f.road.arg t.label (cyl f (scanZ u 0))) := by
  rw [waveZ, KC.wave, ← KC.phase_add, pairZ_k]
  change _ = KC.phase (2*K.pi*(f.road.freq t.label*z) + _)
  rw [Road.arg_def, Road.arg_def]
  simp [cyl, eval, scanZ, Chance.place]
  congr 1
  ring

end Tone

omit [Request] [Design] [Forecast] in
private theorem scale_add (e a : KC) (x y : Jet) :
    scale e a (x+y) = scale e a x + scale e a y := by
  rw [scale, scale, scale, ← smul_add]
  simp [smul_add]

omit [Request] [Design] [Forecast] in
private theorem scale_smul (e a b : KC) (x : Jet) :
    scale e a (b • x) = b • scale e a x := by
  rw [scale, scale, smul_comm b]
  simp [smul_comm e b]

section
omit [Request] [Design] [Forecast]

@[no_expose] private def mirror : KM →ₗ[K] KM where
  toFun x := x.map conj
  map_add' _ _ := by ext1; simp
  map_smul' a x := by
    ext1 i j
    change conj (a • x i j) = a • conj (x i j)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    exact congrArg (· * _) (KC.conj_ofK a)

end

namespace Tone.Visible
variable {t : Tone f} {u : Spot} {d : ℝ} {U : Level f}
variable (h : t.Visible U u d)

include h

theorem crest (z) : Hol (field (scanZ u z) t.crest) (neighborhood f u) :=
  (h.wave z).add ((h.wave z).linear mirror)

theorem kick (z) : Hol (field (scanZ u z) t.kick) (neighborhood f u) :=
  ((Hol.const t.cost).smul' (h.wave z)).add
    ((Hol.const _).smul' ((h.wave z).linear mirror))

variable [ArcTheory] [ElemTheory]

private theorem dx (z i) :
    (jet t.wave (scanZ u z)).2 i =
      KC.phase (f.road.arg t.label (cyl f (scanZ u z))) •
        f.c.der (f.road.momentum t.label) i t.lane (cyl f u).2.2 := by
  change difZ (fun p => f.road.stage t.label t.lane
    (eval _ (scanZ u z).1 (scanZ u z).2.1 p)) (scanZ u z).2.2 _ = _
  rw [← dx_eval]
  exact Chirp.dx_wave (f.road.chirp t.label) f.c (f.road.stamp t.label)
    (z := cyl f (scanZ u z)) (f := t.lane) h.phase h.lane i

omit [Request] [Design] [Forecast] [ArcTheory] [ElemTheory] h in
private theorem calc_grad (a b e p q k : KC) (D x y : KM) :
    a • e • ((b*q) • (D + (p*k) • x)) - b • (p • (e*k) • q • y) =
      (b*q) • ((a • e • D) + p • (e*k) • (a • x - y)) := by
  simp only [smul_add, smul_sub, ← mul_smul]
  rw [← add_sub_assoc]
  congr 1
  · congr 1 <;> congr 1 <;> ring
  · congr 1; ring

private theorem plus (z) :
    Price (d + nick f) (scale (pen f) U.a (jet t.wave (scanZ u z)) -
      waveZ (t.term u).freq z • (t.term u).p) := by
  let b := waveZ (t.term u).freq z
  let q := KC.phase (f.road.arg t.label (cyl f (scanZ u 0)))
  let e := (pen f : KC)
  let a := (U.a : KC)⁻¹
  let x := t.lane (cyl f u).2.2
  have price : Price 0 (b*q) := by
    rw [show b*q = _ from (t.phase u z).symm]
    exact Price.phase _
  refine Price.pair ?_ (price_pi_iff.mpr fun i => ?_)
  · change Price _ (a • (KC.phase (f.road.arg _ (cyl f (scanZ u z))) • x) -
      b • q • t.target)
    rw [t.phase, smul_comm a, ← mul_smul b q, ← smul_sub]
    exact (price.smul h.amount).mono (by linarith only [show 0 < nick f by xpay f.c.y.pos []])
  · let k := (f.road.momentum t.label (cyl f u).2.2 i : KC)
    change Price _ (a • e • (jet t.wave (scanZ u z)).2 i -
      b • (KC.I • (e*k) • q • t.target))
    rw [h.dx, t.phase, Chance.der, calc_grad]
    exact (price.smul ((h.slow i).add
      ((Price.I.smul ((h.k.apply i).smul h.amount)).mono (by linarith only)))).mono (by linarith only)

private theorem minus (z) :
    Price (d + nick f) (scale (pen f) U.a
      (jet (fun p => (t.wave p).map conj) (scanZ u z)) -
      waveZ (-(t.term u).freq) z • (t.term u).n) := by
  have m : (t.term u).minus = (t.term u).plus.map conj := rfl
  have k (i) : conj ((t.term u).k i) = (t.term u).k i := by
    change conj ((pen f : KC) * (_ : K)) = _
    rw [map_mul, KC.conj_ofK, KC.conj_ofK]
    rfl
  have j0 : (jet (fun p => (t.wave p).map conj) (scanZ u z)).1 =
    ((jet t.wave (scanZ u z)).1).map conj := rfl
  have j (i) : (jet (fun p => (t.wave p).map conj) (scanZ u z)).2 i =
    ((jet t.wave (scanZ u z)).2 i).map conj :=
      Chance.difZ_conj (field (scanZ u z) t.wave) _ _
  refine Price.pair ?_ (price_pi_iff.mpr fun i => ?_)
  · intro i j
    simpa [scale, Term.n, Term.p, pulse, m, j0] using ((h.plus z).fst i j).conj
  · intro s t'
    simpa [scale, Term.n, Term.p, pulse, Pal.wave, m, k, j] using
      ((h.plus z).snd i s t').conj

theorem sees_crest (z) :
    Price d (scale (pen f) U.a (jet t.crest (scanZ u z)) - (t.term u).jet z) := by
  have w : HolAt (field (scanZ u z) t.wave) (scanZ u z).2.2 := ⟨_, h.wave z⟩
  have e : jet t.crest (scanZ u z) = _ := read_add w (w.linear mirror)
  rw [e, scale_add, Term.jet, add_sub_add_comm]
  exact ((h.plus z).add (h.minus z)).mono (le_add_of_nonneg_right (by xpay f.c.y.pos []))

theorem sees_kick (z) :
    Price d (scale (pen f) U.a (jet t.kick (scanZ u z)) - (t.term u).deltaJet z) := by
  have w : HolAt (field (scanZ u z) t.wave) (scanZ u z).2.2 := ⟨_, h.wave z⟩
  have e : jet t.kick (scanZ u z) = _ :=
    read_add ((HolAt.const t.cost).smul' w) ((HolAt.const (-t.cost)).smul' (w.linear mirror))
  have p : Price (-nick f) t.cost := (Price.I.mul h.charge.ofK).mono (zero_add _).symm.le
  rw [e.trans (congrArg₂ (·+·) (read_smul w t.cost) (read_smul (w.linear mirror) (-t.cost))),
    scale_add, scale_smul, scale_smul,
    Term.deltaJet, show KC.I * (t.term u).charge = t.cost from rfl, add_sub_add_comm,
    smul_comm (waveZ _ _) t.cost, smul_comm (waveZ _ _) (-t.cost), ← smul_sub, ← smul_sub]
  exact ((p.smul (h.plus z)).add (p.neg.smul (h.minus z))).mono (by linarith only)

end Tone.Visible

variable {ι : Type}

/-- Leading display. The finite key set is local: spatial tests
take place near the same point of observation, fixing the keys. -/
structure Display (U : Level f) (g h : Spot → KM) (u : Spot)
    (s : Finset ι) (t : ι → Tone f) (d : ℝ) : Prop where
  visible : ∀ i ∈ s, (t i).Visible U u d
  crest (z) : ∀ p ∈ neighborhood f u, Price (U.base + 4*margin f)
    ((field (scanZ u z) g p - avg u g p) -
      ∑ i ∈ s, field (scanZ u z) (t i).crest p)
  kick (z) : ∀ p ∈ neighborhood f u, Price (U.base + 4*margin f)
    (field (scanZ u z) h p - ∑ i ∈ s, field (scanZ u z) (t i).kick p)
  still : Still U h u

omit [Request] [Design] [Forecast] in
private theorem scale_sum (e a : KC) (s : Finset ι) (x : ι → Jet) :
    scale e a (∑ i ∈ s, x i) = ∑ i ∈ s, scale e a (x i) :=
  map_sum (IsLinearMap.mk' _ (show IsLinearMap KC (scale e a)
    from ⟨scale_add e a, scale_smul e a⟩)) x s

variable [ArcTheory] {u : Spot} {U : Level f} {s : Finset ι} {d : ℝ}

private theorem add_up (hd : d ≤ f.c.ω)
    {x : MF} {y : ι → MF} {j : ι → Jet}
    (hx : Hol x (neighborhood f u))
    (hy : ∀ i ∈ s, Hol (y i) (neighborhood f u))
    (hp : ∀ p ∈ neighborhood f u, Price (U.base + 4*margin f) (x p - ∑ i ∈ s, y i p))
    (hj : ∀ i ∈ s, Price d (scale (pen f) U.a (read u.2.2 (y i)) - j i)) :
    Price d (scale (pen f) U.a (read u.2.2 x) - ∑ i ∈ s, j i) := by
  have hz : Hol (fun p => ∑ i ∈ s, y i p) (neighborhood f u) := Hol.sum hy
  have e := read_price (by xpay f.c.y.pos []) (hx.sub hz) hp
  rw [read_sub ⟨_,hx⟩ ⟨_,hz⟩, read_sum (fun i h => ⟨_, hy i h⟩)] at e
  refine ((scale_diff_price U (e.mono ?_)).mono hd).sub_trans ?_
  · linarith only [show room f ≤ 2*margin f by xpay f.c.y.pos []]
  · rw [scale_sum, ← Finset.sum_sub_distrib]
    exact Price.sum hj

variable [IntegrationTheory] [GenericTheory] [ElemTheory]

/-- Seeing the leading band from scalar displays. -/
theorem Display.sees {g h} {t : ι → Tone f} (H : Display U g h u s t d)
    (hu : u ∈ Fore f) (hd : d ≤ f.c.ω) (cg : Calm f g) (wh : Wide f h) :
    Sees f (jet g) (jet h) u U.a ⟨s, fun i => (t i).term u⟩ d := by
  refine ⟨_, rests U cg wh hu H.still, fun z => ⟨?_,?_⟩⟩
  · have hb := hol_avg cg.wide hu
    have hg : Hol (field (scanZ u z) g) (neighborhood f u) :=
      hol_field (u := scanZ u z) cg.wide hu
    change Price d (scale _ _ (read u.2.2 (field (scanZ u z) g) - _) - _)
    rw [← read_sub ⟨_,hg⟩ ⟨_,hb⟩]
    exact add_up (u := u) hd (hg.sub hb) (fun i h => (H.visible i h).crest z)
      (H.crest z) (fun i h => (H.visible i h).sees_crest z)
  · exact add_up (u := u) hd (hol_field (u := scanZ u z) wh hu)
      (fun i h => (H.visible i h).kick z) (H.kick z)
      (fun i h => (H.visible i h).sees_kick z)

end

/-!
## Primary tokens and axial pitch

Cheap labels for the mean-current calculation (ADS `demit`).
In station observations a low-cost label with axial pitch zero
cannot couple to rotations; a label which does couple must pay
for the primary pin. We also need the analogue at the common cut,
where pitch zero cannot couple (regardless of price), and now
coupling requires payment for a connector trace.

Also identify the sectors at a primary token itself on the whole
active set, using the slot rule and the positive-degree origin condition.
-/

open ZoomCalc Spool Pal Wave Fees
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

/-- Data in a local calculation at single launches. -/
structure Page (f : Gateway) where
  σ : Type
  [finite : Finite σ]
  cap : ℕ
  lam : KC
  q : Glider.Book f
  a : Rail f
  s : Sheet f σ
  year : Year
  txn : Set σ

attribute [instance] Page.finite

namespace Page

variable (P : Page f)

abbrev Row := Index f.c P.σ
abbrev cost (d : P.Row) := bill P.year P.txn d
abbrev layer (d : P.Row) := P.s.M d
abbrev lane (d : P.Row) (ℓ : f.register.Label) := f.road.band ℓ (P.layer d)

structure Issued : Prop where
  ready : P.s.Ready P.cap P.lam P.q P.a
  paid : P.s.Paid P.cap P.year P.txn
  calendar : Fees.Calendar f.c P.year
  origin {d : P.Row} {ℓ} : d.size ≤ P.cap → Clean d → f.road.Tickets ℓ →
    ¬ Stress.Origin f d ℓ → P.s.Silent d ℓ
  pin (j) : Set.EqOn (P.s.yl (token .pin) (.primary j 1))
    (P.q.get false (.primary j 1) (0,P.a.pin j)) f.bench
  quiet (ℓ) : Set.EqOn (P.s.sl (token .trace) ℓ) 0 f.bench
  flat : FlatPin f P.a.pin
  sharp : Price (f.c.linkCash - 0.001 * f.c.ω) P.a.trace
  bright : Bright f P.q

namespace Issued
variable {P} (v : Issued P)
include v

theorem usable : f.Usable := v.ready.prepped.usable
theorem won : f.Won := v.usable.won
theorem room : f.c.Room := v.usable.valid.room
theorem chamber {p} (hp : p ∈ f.bench) : f.road.Chamber p :=
  v.ready.prepped.benched.chamber hp
theorem bench : f.Benched := v.ready.prepped.benched

end Issued

/-- A label heard somewhere in the layered metric on the bench. -/
structure Hit (d : P.Row) (ℓ : f.register.Label) (p : Place) : Prop where
  size : d.size ≤ P.cap
  seat : p ∈ f.bench
  ticket : f.road.Tickets ℓ
  ne : P.lane d ℓ p ≠ 0

namespace Hit
variable {P} {d : P.Row} {ℓ : f.register.Label} {p : Place}
variable (h : P.Hit d ℓ p) (v : P.Issued)
include h

theorem either : f.road.band ℓ (P.s.bg d) p ≠ 0 ∨ P.s.yl d ℓ p ≠ 0 := by
  by_contra! hn
  apply h.ne
  change f.road.band ℓ (fun z => P.s.bg d z + P.s.y d z) p = 0
  simp only [Road.band_add, hn.1, zero_add]
  exact hn.2

include v

theorem live : f.road.Plays (payload d) p ℓ := by
  have r := v.ready.row h.size
  exact (r.tunes.wheels.bands v.won.keyed r.wall).plays h.ticket h.seat h.ne

theorem pays : f.road.Pays (letters d) (load d) (traces d) ℓ p.2.1 :=
  h.either.elim ((v.ready.row h.size).bg.pay h.ticket h.seat)
    ((v.ready.row h.size).y.pay h.ticket h.seat)

theorem origin (hc : Clean d) (hd : d ≠ 0) : Stress.Origin f d ℓ := by
  rcases h.either with b | y
  · obtain ⟨⟨cd,amb⟩,rest⟩ := ((v.ready.row h.size).clear hc).bg.origin h.ticket h.seat b
    exact .source (.issue hd ⟨cd, fun t ht => by rcases amb t ht with rfl|⟨_,rfl⟩ <;> trivial⟩
      rest.1 rest.2)
  · by_contra n
    exact y ((v.origin h.size hc h.ticket n).yl h.seat)

theorem cheap (lt : P.cost d < 9*f.c.p0) : Stress.Quiet f d ℓ := by
  rcases eq_or_ne d 0 with rfl | hd
  · have play := h.live v
    rw [Fees.payload_zero] at play
    have : ℓ = 0 := by_contra fun n => (play.pos n).false
    subst ℓ
    exact ⟨fun _ _ => rfl,rfl,fun _ => rfl⟩
  · have c := v.calendar.cheap lt
    exact (h.origin v c.1 hd).quiet ⟨c.1, fun t ht => by
      have := c.2 _ ht
      cases t <;> trivial⟩

theorem glider_pitch (hg : ℓ.G ≠ 0) :
    ℓ.G.dot f.road.freqS.g ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hg
  have cl := v.usable.geometry.clear
    (fun i hi => v.won.good.halo_unique v.room ((h.live v).halo hi) ((h.live v).halo hj))
    ?_ hg
  · exact (div_ne_zero_iff.mp cl.2.low.ne_zero).1
  · refine ℓ.size_G.trans ((v.won.bound.size_le h.ticket.clear).trans
      ((Nat.mul_le_mul_right _ h.ticket.cost).trans ?_))
    eprice [f.c.y.pos]

theorem carrier_pitch (he : ℓ.E ≠ 0) :
    ℓ.E.dot f.road.freqS.e ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp he
  rw [J.Word.dot_def, Finset.sum_eq_single_of_mem i (Finsupp.mem_support_iff.mpr hi)]
  · rw [zsmul_eq_mul]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hi) (v.won.orchestra.valid i).freq_pos.ne'
  · exact fun j hj n => (n (v.won.orchestra.solo
      ((h.live v).outer (Finsupp.mem_support_iff.mp hj)) ((h.live v).outer hi))).elim

theorem gap (hg : f.c.Gap f.center p.2.1) : ℓ.G = 0 :=
  by_contra fun ne =>
    let ⟨_, hj⟩ := Finsupp.ne_iff.mp ne
    v.won.good.halo_no_gap v.room ((h.live v).halo hj) hg

end Hit

end Page

/-- Two kinds of calculation: G current and E jump. -/
inductive Ink | gold | red

namespace Ink

def token (f : Gateway) : Ink → Token f.c
  | .gold => .pin
  | .red => .trace

def base (f : Gateway) : Ink → ℝ
  | .gold => f.c.p0
  | .red => f.c.linkCash

def here (f : Gateway) : Ink → Place → Prop
  | .gold => fun _ => True
  | .red => fun p => f.c.Gap f.center p.2.1

def Carrier (f : Gateway) : Ink → Type
  | .gold => f.Glider
  | .red => f.Inside

def label : (i : Ink) → i.Carrier f → f.register.Label
  | .gold => fun j => .primary j 1
  | .red => fun j => .note (.inr j) 1

def sees : (i : Ink) → i.Carrier f → Place → Prop
  | .gold => fun (j : f.Glider) p => f.c.Halo (f.xSlot j.1) p.2.1
  | .red => fun j p => (f.inside j).Outer f.c (p.1.1, p.2.2)

end Ink
namespace Page

abbrev main (P : Page f) (i : Ink) : P.Row := token (i.token f)

def Muted (f : Gateway) (ℓ : f.register.Label) : Prop :=
  ℓ.E = 0 ∧ ℓ.G = 0

theorem Muted.read {ℓ} (h : Muted f ℓ) {s : Score f.register K} (e : s.d = 0) :
    s.read ℓ = 0 := by simp [Score.read,h.1,h.2,e]

theorem Issued.pitch_d {P : Page f} (v : P.Issued) : f.road.freqS.d = 0 :=
  funext fun l => (v.won.rays l).freq

variable {P : Page f} {i : Ink} {d : P.Row} {ℓ : f.register.Label} {p : Place}
namespace Hit
variable (h : P.Hit d ℓ p) (v : P.Issued)
include h v

/-- The mean of a rotation is negligible to beyond quadratic price. -/
theorem still (hi : i.here f p)
    (cheap : P.cost d < 2*i.base f + 8*margin f) (hz : f.road.freq ℓ = 0) :
    Muted f ℓ := by
  rw [Road.freq, Score.read, v.pitch_d, J.Word.dot_zero, zero_add] at hz
  cases i with
  | gold =>
    rw [Ink.base] at cheap
    have q := h.cheap v (cheap.trans (by xpay f.c.y.pos []))
    rw [q.E,J.Word.zero_dot,zero_add] at hz
    exact ⟨q.E, by_contra fun n => h.glider_pitch v n hz⟩
  | red =>
    rw [h.gap v hi,J.Word.zero_dot,add_zero] at hz
    exact ⟨by_contra fun n => h.carrier_pitch v n hz, h.gap v hi⟩

/-- Except at the primary token, pitch is zero to beyond linear price. -/
theorem other (hi : i.here f p) (cheap : P.cost d < i.base f + 8*margin f)
    (hn : d ≠ P.main i) : Muted f ℓ := by
  cases i with
  | gold =>
    rw [Ink.base] at cheap
    have q := h.cheap v (cheap.trans (by xpay f.c.y.pos []))
    refine ⟨q.E, q.G (by_contra fun n => cheap.not_ge ?_)⟩
    refine le_trans ?_ (v.calendar.bill_gap P.txn
      (token_le.mpr (Nat.pos_of_ne_zero n)) hn)
    rw [Token.gross]
    xpay f.c.y.pos []
  | red =>
    rw [Ink.base] at cheap
    have e : traces d = 0 := by_contra fun n => cheap.not_ge
      (le_trans (by xpay f.c.y.pos []) (v.calendar.bill_trace P.txn n hn))
    exact ⟨J.Word.len_eq_zero.mp (Nat.eq_zero_of_le_zero
      (((h.pays v).gap hi).trans (le_of_eq e))), h.gap v hi⟩

end Hit

theorem main_ne (P : Page f) (i) : P.main i ≠ 0 := Stress.tok_ne _
theorem main_clean (P : Page f) (i) : Clean (P.main i) := clean_token _
theorem main_size (P : Page f) (i) : (P.main i).size = 1 := MI.size_basis _

namespace Issued
variable (v : P.Issued)
include v

theorem fits (i) : (P.main i).size ≤ P.cap := (P.main_size i).trans_le v.ready.cap_pos

theorem clear (i) : P.s.Clear P.lam (P.main i) :=
  (v.ready.row (v.fits i)).clear (P.main_clean i)

theorem employee (h : P.Hit (P.main i) ℓ p) :
    ∃ j : i.Carrier f, i.sees j p ∧ (ℓ = i.label j ∨ ℓ = -i.label j) := by
  have src := (h.origin v (P.main_clean i) (P.main_ne i)).at_token rfl
  cases i with
  | gold =>
    obtain ⟨j,b,rfl⟩ := src.only_pin rfl
    refine ⟨j, (h.live v).halo (j := j) (by simp), ?_⟩
    cases b
    · right; ext <;> simp [Ink.label]
    · left; rfl
  | red =>
    obtain ⟨j,b,rfl⟩ := src.only_trace rfl
    refine ⟨j,(h.live v).outer (i := .inr j) (by simp),?_⟩
    cases b
    · right; ext <;> simp [Ink.label]
    · left; rfl

theorem band (i ℓ) : Set.EqOn (P.lane (P.main i) ℓ) (P.s.yl (P.main i) ℓ) f.bench := by
  unfold lane Sheet.yl
  apply Road.band_congr
  intro z hz
  change P.s.bg (P.main i) z + P.s.y (P.main i) z = _
  refine add_eq_right.mpr (by_contra fun n => ?_)
  have amb := (v.clear i).bg.source hz n
  have h := amb.2 (i.token f) (token_le.mp le_rfl).ne'
  cases i <;> rcases h with h|⟨_,h⟩ <;> cases h

set_option backward.isDefEq.respectTransparency.types false in
theorem pitch (hi : i.here f p) (h : P.Hit (P.main i) ℓ p) :
    f.road.freq ℓ ≠ 0 := by
  intro hz
  have cheap : P.cost (P.main i) < 2*i.base f + 8*margin f := by
    rw [cost, main, bill_token]
    cases i <;> rw [Ink.token,Token.gross,Ink.base] <;> xpay f.c.y.pos []
  obtain ⟨e,g⟩ := h.still v hi cheap hz
  obtain ⟨_,_,h|h⟩ := v.employee h <;> subst ℓ <;> cases i <;> simp [Ink.label] at e g

end Issued
end Page

namespace Ink

variable (i : Ink)

theorem label_injective : Function.Injective (i.label (f := f)) := by
  intro j k h
  cases i
  · exact (((Finsupp.single_eq_single_iff ..).mp (congrArg Register.Label.G h)).resolve_right
      (fun w => one_ne_zero w.1)).1
  · exact Sum.inr.inj (Register.Label.note_inj one_ne_zero h).1

set_option backward.isDefEq.respectTransparency.types false in
theorem label_ne_neg (j k : i.Carrier f) : i.label j ≠ -i.label k := by
  intro h
  cases i
  · have e := congrArg (fun r => Register.Label.G r j) h
    classical
    simp [Ink.label] at e
    rw [Finsupp.single_apply] at e
    split at e <;> contradiction
  · simp only [label,Register.Label.neg_note] at h
    exact absurd (Register.Label.note_inj one_ne_zero h).2 (by decide)

theorem ticket (j : i.Carrier f) : f.road.Tickets (i.label j) := by
  have h : (1:ℤ).natAbs ≤ f.c.wall := f.c.m.pos (by decide +kernel)
  cases i
  · exact f.road.allowed_primary _ _ h
  · exact f.road.allowed_note _ _ h

theorem finite (w : f.Won) (r : f.c.Room) (p : Place) :
    {j | i.sees (f := f) j p}.Finite := by
  cases i
  · exact w.good.halo_finite r _
  · refine Set.Subsingleton.finite ?_
    intro j hj k hk
    exact Sum.inr.inj (show (Sum.inr j : f.Carrier) = Sum.inr k from
      w.orchestra.solo hj hk)

end Ink

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.View
