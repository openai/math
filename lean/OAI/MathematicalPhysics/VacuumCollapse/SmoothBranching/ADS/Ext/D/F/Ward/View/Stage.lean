module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.View.Screen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Visualizing current

Steps toward producing the axial observations given sweep
and infinitesimal-action data.

## Mean filter and spectral expansion

Local filter on an axial scan. We break the mean and its complement
into chimes, using a two-dimensional orbit through the spot. Layer
chimes on such orbits can be read directly from lanes. This will
be used to exhibit leading waves (ADS `demit`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.View

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay

section

open ZoomCalc Spool Pal Wave Fees
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

namespace Orbit

abbrev seat (f : Gateway) (u : Spot) : Place := (cyl f u).2.2

def orbit (f : Gateway) (g : Spot → KM) (u : Spot) : Pair → KM :=
  g ∘ f.road.scroll u

abbrev sector (f : Gateway) (g : Spot → KM) (u : Spot) := f.road.chime (orbit f g u)

abbrev Hums (f : Gateway) (g : Spot → KM) (u : Spot) : Prop :=
  f.road.Hums f.c.wall (seat f u) (orbit f g u)

/-- Mean mask. -/
def zero (f : Gateway) (ℓ : f.register.Label) : KC := if f.road.freq ℓ = 0 then 1 else 0

theorem cyl_scroll (u : Spot) (b : Pair) :
    cyl f (f.road.scroll u b) = f.road.spin (cyl f u) b := by
  simp [Road.scroll,cyl,eval,Road.spin,Chance.place, add_assoc]

variable {g : Spot → KM} {u : Spot}

theorem scroll_scan (f : Gateway) (u : Spot) (z : K) :
    f.road.scroll u (z + (-(u.2.1 1 / (2 * K.pi))), 0) = scanZ u z := by
  have hn := (mul_pos zero_lt_two K.pi_pos).ne'
  simp only [Road.scroll,scanZ,mul_zero,add_zero]
  congr 2
  funext i
  fin_cases i <;> simp [mul_add,mul_div_cancel₀ _ hn]

variable [FourierTheory]

private theorem mask (c : f.road.Keyed) (ℓ : f.register.Label) (r : K) (m : KM) :
    (∫ᶻ z, waveZ (f.road.pairFreq ℓ) (z+r, 0) • m ∂unitZ) = zero f ℓ • m := by
  let k := f.road.freq ℓ
  simp only [waveZ_prod,Road.pairFreq]
  have e : CartInt k := fun _ => c.integer ℓ
  let L : KC →ₗ[K] KM :=
    ((LinearMap.id : KC →ₗ[K] KC).smulRight (waveZ k r • m))
  refine (integralZ_congr' (g := fun z => L (waveZ k z)) ?_).trans ?_
  · intro z _
    simp [L,waveZ_add_right,mul_smul,k]
  rw [← map_integralZ,unitZ_waveZ e]
  by_cases hz : f.road.freq ℓ = 0 <;> simp [k,hz,L,zero]

theorem value (c : f.road.Chamber (seat f u)) (hg : Hums f g u) :
    g u = ∑ ℓ ∈ f.road.roll (seat f u), sector f g u ℓ := by
  refine Eq.trans ?_ (hg.expand_zero c le_rfl)
  simp [orbit,Road.scroll]

theorem mean (c : f.road.Chamber (seat f u)) (hg : Hums f g u) :
    avg u g u.2.2 = ∑ ℓ ∈ f.road.roll (seat f u), zero f ℓ • sector f g u ℓ := by
  let r := -(u.2.1 1 / (2*K.pi))
  change (∫ᶻ z, g (scanZ u z) ∂unitZ) = _
  simp only [← scroll_scan f]
  change (∫ᶻ z, orbit f g u (z+r,0) ∂unitZ) = _
  rw [hg.expand c le_rfl, integralZ_sum]
  exact Finset.sum_congr rfl fun ℓ _ => mask c.toKeyed ℓ _ _

omit [FourierTheory] in
theorem conj_neg (c : f.road.Keyed)
    (real : ∀ y i j, conj (orbit f g u y i j) = orbit f g u y i j)
    (ℓ : f.register.Label) :
    (sector f g u ℓ).map conj = sector f g u (-ℓ) := by
  ext1 i j
  let e := Matrix.entryLinearMap KC KC i j
  change conj (e (f.road.chime _ _)) = e (f.road.chime _ _)
  rw [← Road.chime_linear, ← Road.chime_linear]
  conv => lhs; rw [← neg_neg ℓ, ← Road.chime_conj c]
  exact congrArg (fun h => f.road.chime h (-ℓ)) (funext fun y => real y _ _)

theorem read (c : f.road.Keyed)
    {F : Cyl → KM}
    (h : f.road.Hums f.c.wall (seat f u) (f.road.wheel F (seat f u))) :
    Hums f (F ∘ cyl f) u ∧
    ∀ ℓ, sector f (F ∘ cyl f) u ℓ =
      f.road.stage ℓ (f.road.band ℓ F) (cyl f u) := by
  let p := seat f u
  obtain ⟨s,hs⟩ : ∃ s, f.road.spin (origin p) s = cyl f u := c.exists_spin _
  have e : orbit f (F ∘ cyl f) u = fun x => f.road.wheel F p (x+s) := by
    funext x
    rw [Road.wheel, add_comm x,Road.spin_add,hs]
    exact congrArg F (cyl_scroll u x)
  constructor
  · rw [Hums,e]
    exact h.translate s
  intro ℓ
  rw [sector,e,h.chime_translate c,← hs,c.stage_spin]
  rw [Road.chime_sound (f.road.tuning (origin p)) ℓ]
  rfl

end Orbit

open Orbit

namespace Page

abbrev note (P : Page f) (u : Spot) (d : P.Row) (ℓ : f.register.Label) : KM :=
  f.road.stage ℓ (P.lane d ℓ) (cyl f u)

variable {P : Page f} {u : Spot} {d : P.Row} {ℓ : f.register.Label}

theorem note_hit (hd : d.size ≤ P.cap) (hu : seat f u ∈ f.bench)
    (ht : f.road.Tickets ℓ) (ne : P.note u d ℓ ≠ 0) : P.Hit d ℓ (seat f u) where
  size := hd
  seat := hu
  ticket := ht
  ne h := ne (by rw [note,Road.stage_def,show (cyl f u).2.2 = seat f u from rfl,h,smul_zero])

namespace Issued
variable (v : P.Issued)
include v
variable [FourierTheory]

theorem note_price (hd : d.size ≤ P.cap) (hn : d ≠ 0)
    (hu : seat f u ∈ f.bench) (ℓ) : Price (P.cost d) (P.note u d ℓ) := by
  have y : Price (P.cost d) (P.lane d ℓ (seat f u)) :=
    (v.ready.row hd).tunes.wheels.band_price hu
      (fun _ _ => (v.paid d hd).M hn _ hu)
  rw [note,Road.stage_def]
  exact ((Price.phase _).smul y).mono (zero_add _).symm.le

theorem read (hd : d.size ≤ P.cap) (hu : seat f u ∈ f.bench) :
    Hums f (P.layer d ∘ cyl f) u ∧ ∀ ℓ,
      sector f (P.layer d ∘ cyl f) u ℓ = P.note u d ℓ :=
  Orbit.read v.won.keyed
    (((v.ready.row hd).tunes.wheels.hums _ hu).mono (v.chamber hu) le_rfl (v.ready.row hd).wall)

theorem mirror (i : Ink) (hu : seat f u ∈ f.bench) (ℓ) :
    (P.note u (P.main i) ℓ).map conj = P.note u (P.main i) (-ℓ) := by
  rw [← (v.read (v.fits i) hu).2, ← (v.read (v.fits i) hu).2]
  apply conj_neg v.won.keyed
  intro y j k
  change conj (P.layer _ (cyl _ _) _ _) = P.layer _ (cyl _ _) _ _
  rw [cyl_scroll]
  let z := f.road.spin (cyl f u) y
  have hz : z ∈ f.onBench := hu
  exact (map_add _ _ _).trans (congrArg₂ (·+·)
    ((v.clear i).bg_real hz j k)
    ((v.clear i).y_real hz j k))

theorem total (hu : seat f u ∈ f.bench)
    {g : Spot → KM}
    (eval : ∀ w, seat f w = seat f u →
      g w = ∑ d ∈ MI.cap P.cap, P.layer d (cyl f w)) :
    Hums f g u ∧ ∀ ℓ, sector f g u ℓ = ∑ d ∈ MI.cap P.cap, P.note u d ℓ := by
  have e : orbit f g u = fun y => ∑ d ∈ MI.cap P.cap, orbit f (P.layer d ∘ cyl f) u y :=
    funext fun y => eval _ (by rw [seat,cyl_scroll];rfl)
  constructor
  · rw [Hums,e]
    exact Road.Hums.sum fun _ hd => (v.read (MI.mem_cap.mp hd) hu).1
  · intro ℓ
    rw [sector,e,Road.chime_sum]
    exact Finset.sum_congr rfl fun _ hd => (v.read (MI.mem_cap.mp hd) hu).2 ℓ

omit [FourierTheory] in
/-- Re-index a sum living on the note support of a primary layer. -/
theorem rekey (hu : seat f u ∈ f.bench)
    {i : Ink} {s : Finset (i.Carrier f)}
    (hs : ∀ j, i.sees j (seat f u) → j ∈ s)
    (m : f.register.Label → KM)
    (hm : ∀ ℓ, P.note u (P.main i) ℓ = 0 → m ℓ = 0) :
    ∑ ℓ ∈ f.road.roll (seat f u), m ℓ =
      ∑ j ∈ s, (m (i.label j) + m (-i.label j)) := by
  let sig : i.Carrier f × Bool → f.register.Label :=
    fun t => if t.2 then i.label t.1 else -i.label t.1
  have hit (ℓ) (ht : f.road.Tickets ℓ) (hne : m ℓ ≠ 0) :=
    note_hit (v.fits i) hu ht (fun e => hne (hm ℓ e))
  symm
  calc
    _ = ∑ t ∈ s ×ˢ Finset.univ, m (sig t) := by simp [Finset.sum_product,sig]
    _ = _ := ?_
  refine Finset.sum_bij_ne_zero (fun t _ _ => sig t) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · intro t _ h
    refine (v.chamber hu).mem_of ((hit _ ?_ h).live v)
      (v.ready.row (v.fits i)).wall
    unfold sig; split
    · exact i.ticket _
    · exact (i.ticket _).neg
  · rintro ⟨j,_|_⟩ _ _ ⟨k,_|_⟩ _ _ h
    · simpa using i.label_injective (neg_injective h)
    · exact (i.label_ne_neg k j h.symm).elim
    · exact (i.label_ne_neg j k h).elim
    · simpa using i.label_injective h
  · intro ℓ hℓ ne
    rcases v.employee (hit ℓ ((v.chamber hu).tickets hℓ) ne) with ⟨j,h,rfl|rfl⟩
    · exact ⟨⟨j,true⟩, Finset.mem_product.mpr ⟨hs j h,Finset.mem_univ _⟩, ne,rfl⟩
    · exact ⟨⟨j,false⟩, Finset.mem_product.mpr ⟨hs j h,Finset.mem_univ _⟩, ne,rfl⟩

end Issued
end Page
end

/-!
## Current waves

Leading wave estimates (ADS `demit`). Show that, up to high orders,
the Ward variation consists of just primary waves, using a chime
calculation on the two-dimensional angle orbit.
-/

section

open ZoomCalc Spool Pal Wave Fees
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

open Ultra Orbit

theorem act_fore {x} (h : f.road.Act x) : x ∈ f.fore :=
  ⟨h.2, Fuzzy.trans_right h.1.2 f.bedTop_headland⟩

theorem act_of_fore {x} (h : x ∈ f.fore) (hx : Fuzzy x f.c.bedTop) : f.road.Act x :=
  ⟨⟨Fuzzy.of_le ((mul_nonpos_of_nonpos_of_nonneg (by norm_num) (mon_pos _).le).trans
    (f.anc_pos (f.fore_anc h)).le), hx⟩, h.1⟩

abbrev rearPrice (f : Gateway) := (f.c.f * f.c.m.v 233)/2

/-- Spectral hypotheses for the wave calculation. -/
structure Stage (P : Page f) (s : Score f.register K) (g h : Spot → KM) :
    Prop extends P.Issued where
  free : s.d = 0
  ePrice : Price (-chit f) s.e
  gPrice : Price (-chit f) s.g
  eval {u} : seat f u ∈ f.bench → g u = ∑ d ∈ MI.cap P.cap, P.layer d (cyl f u)
  hums {u} : u ∈ Fore f → Hums f h u
  rotate {u ℓ} : u ∈ Fore f → f.road.Tickets ℓ →
    sector f h u ℓ = (KC.I * (s.read ℓ : KC)) • sector f g u ℓ
  calm : Calm f g
  wide : Wide f h
  read (j) : LiftsOn (fun u => boundary (jet g u) (jet h u) j) (Fore f)
  aft {u} : u ∈ Fore f → ¬ Fuzzy (depth u) f.c.bedTop →
    Price (rearPrice f) (h u) ∧ ∃ t, ∀ v : Spot, v.2.2 = u.2.2 →
      Price (rearPrice f) (g v - t)

namespace Stage

abbrev cost (s : Score f.register K) (ℓ : f.register.Label) : KC := KC.I * (s.read ℓ : KC)
abbrev hitPrice (f : Gateway) (i : Ink) := i.base f + 4*margin f
abbrev missPrice (f : Gateway) (i : Ink) := 2*i.base f + 4*margin f

theorem cost_neg (s : Score f.register K) (ℓ) : cost s (-ℓ) = -cost s ℓ := by
  simp [cost,Score.read_neg]

variable {P : Page f} {s : Score f.register K} {g h}
  (v : Stage P s g h) {u : Spot} {i : Ink} {ℓ : f.register.Label}
include v

theorem score_price (ℓ) : Price (-chit f) (s.read ℓ) := by
  rw [Score.read,v.free,J.Word.dot_zero,zero_add]
  exact (Stress.price_dot (fun i _ => v.ePrice i)).add
    (Stress.price_dot (fun i _ => v.gPrice i))

theorem cost_price (ℓ) : Price (-chit f) (cost s ℓ) :=
  (Price.I.mul (v.score_price ℓ).ofK).mono (zero_add _).symm.le

variable [FourierTheory]

theorem total (hu : seat f u ∈ f.bench) :
    Hums f g u ∧ ∀ ℓ, sector f g u ℓ = ∑ d ∈ MI.cap P.cap, P.note u d ℓ :=
  v.toIssued.total hu (fun _ e => v.eval (by rwa [e]))

variable (hu : seat f u ∈ f.bench) (hi : i.here f (seat f u))
include hu

/-- A cheap hit is required in order that a filtered sum not be negligible. -/
private theorem suppress (t : Finset P.Row) (ht : t ⊆ MI.cap P.cap)
    (hℓ : f.road.Tickets ℓ)
    {b : ℝ} (hb : 0 < b + 4*margin f)
    (free : ∀ d ∈ t, P.Hit d ℓ (seat f u) → P.cost d < b + 4*margin f → False) :
    Price (b + 4*margin f) (∑ d ∈ t, P.note u d ℓ) := by
  refine Price.sum (fun d hd => ?_)
  rcases eq_or_ne (P.note u d ℓ) 0 with e|e
  · rw [e]; exact .zero
  have size := MI.mem_cap.mp (ht hd)
  have ge := le_of_not_gt (free d hd (Page.note_hit size hu hℓ e))
  have ne : d ≠ 0 := fun hz =>
    hb.not_ge (ge.trans_eq (by rw [hz, Page.cost, Fees.bill_zero]))
  exact (v.note_price size ne hu ℓ).mono ge

include hi

private theorem others (ht : f.road.Tickets ℓ) (coupled : ¬ Page.Muted f ℓ) :
    Price (hitPrice f i + 4*margin f)
      (sector f g u ℓ - P.note u (P.main i) ℓ) := by
  classical
  rw [(v.total hu).2, ← Finset.sum_erase_eq_sub
    (h := MI.mem_cap.mpr (v.fits i))]
  refine v.suppress hu _ (Finset.erase_subset ..) ht ?_ ?_
  · cases i <;> unfold hitPrice <;> rw [Ink.base] <;> xpay f.c.y.pos []
  intro d hd hh cheap
  exact coupled (hh.other v.toIssued hi (by unfold hitPrice at cheap; linarith only [cheap])
    (Finset.mem_erase.mp hd).1)

private theorem axial (ht : f.road.Tickets ℓ) (hz : f.road.freq ℓ = 0) :
    Price (missPrice f i) (sector f h u ℓ) := by
  rw [v.rotate (act_fore hu) ht]
  by_cases m : Page.Muted f ℓ
  · rw [m.read v.free]
    simp [Price.zero]
  have p : Price (missPrice f i + 4*margin f) (sector f g u ℓ) := by
    rw [(v.total hu).2]
    refine v.suppress hu _ (le_refl _) ht ?_ ?_
    · cases i <;> unfold missPrice <;> rw [Ink.base] <;> xpay f.c.y.pos []
    intro d _ hh cheap
    exact m (hh.still v.toIssued hi (by unfold missPrice at cheap; linarith only [cheap]) hz)
  exact ((v.cost_price _).smul p).mono (by
    linarith only [show chit f ≤ 4*margin f by xpay f.c.y.pos []])

theorem mean_price : Price (missPrice f i) (avg u h u.2.2) := by
  rw [mean (v.chamber hu) (v.hums (act_fore hu))]
  refine Price.sum fun ℓ hℓ => ?_
  rw [Orbit.zero]
  split
  · rw [one_smul]
    exact v.axial hu hi ((v.chamber hu).tickets hℓ) ‹_›
  · rw [zero_smul]; exact .zero

theorem crest :
    Price (hitPrice f i) ((g u - avg u g u.2.2) -
      ∑ ℓ ∈ f.road.roll (seat f u), P.note u (P.main i) ℓ) := by
  have c := v.chamber hu
  have a := (v.total hu).1
  rw [value c a, mean c a, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Price.sum fun ℓ hℓ => ?_
  have ht := c.tickets hℓ
  rw [Orbit.zero]
  split
  · rw [one_smul,sub_self]
    have e : P.note u (P.main i) ℓ = 0 := by_contra fun n =>
      v.pitch hi (Page.note_hit (v.fits i) hu ht n) ‹_›
    rw [e, sub_self]; exact .zero
  · rename_i n
    rw [zero_smul, sub_zero]
    exact (v.others hu hi ht (fun e => n (e.read v.pitch_d))).mono
      (le_add_of_nonneg_right (by xpay f.c.y.pos []))

theorem kick :
    Price (hitPrice f i) (h u -
      ∑ ℓ ∈ f.road.roll (seat f u), cost s ℓ • P.note u (P.main i) ℓ) := by
  have c := v.chamber hu
  rw [value c (v.hums (act_fore hu)), ← Finset.sum_sub_distrib]
  refine Price.sum fun ℓ hℓ => ?_
  have ht := c.tickets hℓ
  rw [v.rotate (act_fore hu) ht,cost,← smul_sub]
  by_cases m : Page.Muted f ℓ
  · rw [m.read v.free]
    simp [Price.zero]
  exact ((v.cost_price _).smul (v.others hu hi ht m)).mono (by
    linarith only [show chit f ≤ 4*margin f by xpay f.c.y.pos []])

end Stage

namespace Page

/-- Local target. -/
def target (P : Page f) : (i : Ink) → i.Carrier f → Place → KM
  | .gold => fun j p => ((P.a.pin j (f.c.slowAngle p.1)) / lamp f) • P.q.wave j p.2
  | .red => fun j p => (wire f : KC)⁻¹ •
      (ED.gauge f.c false p).write (ED.mom f.road (Ink.red.label j) p) (P.a.trace j (p.1,p.2.2))

def tone (P : Page f) (s : Score f.register K) (u : Spot)
    {i} (j : Ink.Carrier f i) : Tone f where
  label := i.label j
  charge := s.read (i.label j)
  lane := P.lane (P.main i) (i.label j)
  target := P.target i j (seat f u)

end Page

namespace Stage

/-- Leading variation on the two-angle orbit is given by just the
tones of the corresponding primary token. For the metric itself,
there can also be background constant on the axial period. -/
structure Shows (P : Page f) (s : Score f.register K) (g h : Spot → KM)
    {i : Ink} (u : Spot) (t : Finset (i.Carrier f)) : Prop where
  mean : Price (missPrice f i) (avg u h u.2.2)
  crest : Price (hitPrice f i)
    ((g u - avg u g u.2.2) - ∑ j ∈ t, (P.tone s u j).crest u)
  kick : Price (hitPrice f i)
    (h u - ∑ j ∈ t, (P.tone s u j).kick u)

variable {P : Page f} {s : Score f.register K} {g h}
  (v : Stage P s g h) {u : Spot} {i : Ink}
include v

theorem shows [FourierTheory]
    (hu : seat f u ∈ f.bench) (hi : i.here f (seat f u))
    {t : Finset (i.Carrier f)} (ht : ∀ j, i.sees j (seat f u) → j ∈ t) :
    Shows P s g h u t where
  mean := v.mean_price hu hi
  crest := by
    have a := v.crest hu hi
    rw [v.rekey hu ht _ (fun _ e => e)] at a
    simp only [← v.mirror i hu] at a
    exact a
  kick := by
    have a := v.kick hu hi
    rw [v.rekey hu ht _ (fun _ e => by rw [e,smul_zero])] at a
    simp only [cost_neg, ← v.mirror i hu] at a
    exact a

variable [IntegrationTheory] [GenericTheory]

theorem shows_aft
    (hu : u ∈ Fore f) (hx : ¬ Fuzzy (depth u) f.c.bedTop) :
    Shows P s g h (i := .gold) u ∅ where
  mean := by
    have p : Price (0 + rearPrice f) (avg u h u.2.2) :=
      price_integralZ_finite (by rw [unitZ_mass]; exact .one)
        ((lifts_scan v.wide u hu).mono (Set.subset_univ _))
        (fun z _ => (v.aft (u := scanZ u z) hu hx).1)
    exact p.mono (by rw [missPrice,Ink.base]; xpay f.c.y.pos [])
  crest := by
    rw [Finset.sum_empty, sub_zero]
    obtain ⟨t,ht⟩ := (v.aft hu hx).2
    have p : Price (rearPrice f) (avg u g u.2.2 - t) := by
      rw [avg,← unitZ_const (A := K) t,← integralZ_sub,← zero_add (rearPrice f)]
      exact price_integralZ_finite (by rw [unitZ_mass]; exact .one)
        (((lifts_scan v.calm.wide u hu).mono (Set.subset_univ _)).sub (.const _))
        (fun z _ => ht (scanZ u z) rfl)
    exact ((ht _ rfl).sub_trans p.sub_symm).mono
      (by rw [hitPrice,Ink.base]; xpay f.c.y.pos [])
  kick := by
    rw [Finset.sum_empty,sub_zero]
    exact (v.aft hu hx).1.mono (by rw [hitPrice,Ink.base]; xpay f.c.y.pos [])

end Stage
end

/-!
## Widths to see the leading waves

ADS `demit`. When primary waves can occur, we are active.
We give the spatial widths for reading their lanes: a broad
width to differentiate amplitudes, and a very narrow width through
which we track leading waves for our spot test.
-/

section

open ZoomCalc Spool Pal Wave Fees
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

open Ultra Orbit

theorem gap_act {x} (h : f.c.Gap f.center x) : f.road.Act x :=
  let m := f.toKiosk
  ⟨((Kiosk.Middle.center m).gap h).bed, ((Kiosk.Middle.center m).gap h).range⟩

theorem hol_eval (f : Gateway) (t a) (S : Set K4) :
    Hol (Spool.eval f.c t a) S := by
  unfold Spool.eval
  simp [Chance.place,T.Glide.Ann.pocket,div_eq_mul_inv]
  exact (Hol.const _).pair (((((Hol.id.apply 1).mul (.const _)).mul (.const _)).add
    (.const _)).pair ((((((Hol.id.apply 0).mul (.const _)).mul (.const _)).add
      (.const _)).pair (.const _)).pair ((Hol.id.apply 2).pair (Hol.id.apply 3))))

theorem high_eval (v : f.c.Valid) {r} {p} (hp : High r p) :
    High (r - nick f) (Spool.eval f.c 0 0 p) := by
  simp [Spool.eval,Chance.place,T.Glide.Ann.pocket,div_eq_mul_inv]
  have iu : Price (-nick f) f.c.b.pocketUnit := v.unit_price.mono (by xpay f.c.y.pos [])
  refine High.pair .zero (.pair ?_ (.pair (.pair ?_ .zero) (.pair ?_ ?_)))
  · exact (((hp.apply 1).mul_price iu).mul_price (show Price 0 _ by zprice [])).mono
      (by linarith only)
  · exact (((hp.apply 0).mul_price iu).mul_price v.red_exact.price).mono (by linarith only)
  · exact (hp.apply 2).mono (sub_le_self _ (by xpay f.c.y.pos []))
  · exact (hp.apply 3).mono (sub_le_self _ (by xpay f.c.y.pos []))

theorem local_cyl (v : f.c.Valid) (u : Spot) {x} (hx : x ∈ neighborhood f u) :
    Spool.eval f.c u.1 u.2.1 x ∈ disc f.brush (cyl f u) := by
  nth_rw 1 [show x = u.2.2 + (1 : K) • (x-u.2.2) by simp]
  rw [mem_disc,cyl,Spool.eval_line, add_sub_cancel_left,one_smul]
  exact (high_eval v hx).mono (by xpay f.c.y.pos [])

abbrev span (f : Gateway) := 0.65 * f.c.ω

/-- The primary keys are at middle spots. Here the possibly awkward
Y width is just the core width. -/
theorem hood_velocity (v : f.c.Valid) {p : Place} (m : f.Middle p.2.1)
    (i : Fin 4) {r : K} (hr : High (span f) r) :
    p + r • f.c.velocity i ∈ f.road.hood .regular p := by
  have h0 : Price 0 (Pi.single i 1 : K4) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  have e : eval f.c 0 0 (r • Pi.single i 1) = r • step f.c i := by
    have z : eval f.c 0 0 0 = 0 := by simp [eval,Chance.place,T.Glide.Ann.pocket]
    simpa only [z,zero_add] using eval_step f.c 0 0 0 i r
  have h := high_eval v (hr.smul_price h0)
  rw [e,add_zero] at h
  have vel : High (span f - nick f) (r • f.c.velocity i) := h.snd.snd
  simp [Road.hood,mem_disc,m.transverse.regular,m.yWidth]
  exact ⟨vel.fst.mono (by xpay f.c.y.pos []),
    vel.snd.fst.mono (by eprice [f.c.y.pos, v.annFee_hi]),
    vel.snd.snd.mono (by eprice [f.c.y.pos, v.annFee_hi])⟩

namespace Ink

variable {i : Ink} {p q : Place} (w : f.Usable)
include w

theorem middle {j : i.Carrier f} (hi : i.here f p) (hj : i.sees j p) :
    f.Middle p.2.1 := by
  cases i with
  | gold => exact w.won.good.halo_middle w.valid.room hj
  | red => exact (Kiosk.Middle.center _).gap hi

theorem hood_here (hi : i.here f p) (hq : q ∈ f.road.hood .regular p) :
    i.here f q := by
  cases i with
  | gold => trivial
  | red =>
    have m := (Kiosk.Middle.center _).gap hi
    exact Chance.Gap.trans hi ((Road.hood_radial hq).gap w.valid.room m.transverse)

theorem persists (hq : q ∈ f.road.hood .regular p)
    {j : i.Carrier f} (hj : i.sees j q) : i.sees j p := by
  cases i with
  | gold => exact Chance.Halo.trans hj ((Road.hood_radial hq).halo w.valid.room).symm
  | red =>
    have e := Road.hood_gate (r := f.road) w.valid.room hq
    have a := Chance.gate_symm e
    exact Front.Outer.move hj a

set_option backward.isDefEq.respectTransparency.types false in
theorem space {j : i.Carrier f} (hi : i.here f p) (hj : i.sees j p) :
    HolAt (f.road.space (i.label j)) p.2 := by
  have x := (middle w hi hj).exactPrice.price
  cases i with
  | gold =>
    have e : f.road.space (gold.label j) = (f.road.g j).space := by
      funext z
      simp [label]
    rw [e]
    exact ⟨_,w.won.nails.hol _ _ _ (x.mono (by xpay f.c.y.pos []))⟩
  | red =>
    let sr := w.won.orchestra.valid (.inr j)
    have fp := sr.footprint hj (x.mono (by xpay f.c.y.pos []))
    have e : f.road.space (red.label j) = (f.road.e (.inr j)).space := by
      funext z
      simp [label]
    rw [e]
    exact ⟨_,sr.space_hol fp⟩

end Ink
namespace Page.Issued

variable {P : Page f} (v : P.Issued)
  {d : P.Row} (hd : d.size ≤ P.cap)
  {ℓ : f.register.Label} (ht : f.road.Tickets ℓ)
include v hd ht

theorem lane_hol {p : Place} (hp : p ∈ f.bench) :
    Hol (P.lane d ℓ) (f.road.hood .regular p) :=
  (v.ready.row hd).tunes.wheels.hol _ hp _ ht

theorem lane_holAt {p : Place} (hp : p ∈ f.bench) :
    HolAt (P.lane d ℓ) p :=
  ⟨_,(v.lane_hol hd ht hp).mono (v.bench.brush hp _)⟩

theorem wave_hol {u : Spot} (hu : seat f u ∈ f.bench) :
    Hol (field u (fun z => P.note z d ℓ)) (neighborhood f u) := by
  let e := Spool.eval f.c u.1 u.2.1
  have wide : Set.MapsTo e (neighborhood f u) (disc f.brush (cyl f u)) :=
    fun _ => local_cyl v.usable.valid u
  have close : Set.MapsTo (fun x => (e x).2.2) (neighborhood f u)
      (f.road.hood .regular (seat f u)) :=
    fun x hx => v.bench.brush hu _ (High.snd (High.snd (wide hx)))
  by_cases hl : ℓ ∈ f.road.roll (seat f u)
  · have eh : Hol e (neighborhood f u) := hol_eval ..
    exact ((v.bench.wave hu ℓ hl).comp eh wide).smul'
      ((v.lane_hol hd ht hu).comp eh.snd.snd close)
  · apply (Hol.const 0).congr
    intro x hx
    have hx' := close hx
    have hp := (v.bench.stage .regular).closed _ hu hx'
    have hm := (v.bench.stage .regular).roll_eq hu hx'
    by_contra nz
    have h := Page.note_hit (u := (u.1,u.2.1,x)) hd hp ht (Ne.symm nz)
    apply hl
    rw [← hm]
    exact (v.chamber hp).mem_of (h.live v) (v.ready.row hd).wall

variable [ArcTheory]

theorem normalized_slow {p : Place} (m : f.Middle p.2.1) (a : KC)
    (pr : ∀ y ∈ f.road.hood .regular p,
      Price (-0.01*f.c.ω) (a • P.lane d ℓ y))
    (i) :
    Price (0.34*f.c.ω)
      (a • (pen f : KC) • f.c.dp i (P.lane d ℓ) p) := by
  have hp : p ∈ f.bench := ⟨m.bed,m.range⟩
  have cost := price_difZ
    ((Hol.const a).smul' (v.lane_hol hd ht hp)) pr
    (fun _ => hood_velocity v.usable.valid m i)
  rw [(HolAt.const a).difZ_smul' (v.lane_holAt hd ht hp)] at cost
  simp only [difZ_const,zero_smul,zero_add] at cost
  rw [smul_comm]
  exact ((Price.mon _).ofK.smul cost).mono (by unfold span; linarith only)

end Page.Issued

namespace Stage
variable {P : Page f} {s : Score f.register K} {g h}
  (v : Stage P s g h) {i : Ink} {u : Spot} {t : Finset (i.Carrier f)}
  (hu : u ∈ Fore f) (hi : i.here f (seat f u))
  (ht : ∀ j, j ∈ t ↔ i.sees j (seat f u))
include v hu hi ht

variable [FourierTheory] [IntegrationTheory] [GenericTheory]

theorem through
    (z : K) (x) (hx : x ∈ neighborhood f u) :
    Shows P s g h (u.1, (scanZ u z).2.1,x) t := by
  by_cases e : Fuzzy (depth u) f.c.bedTop
  · let q := seat f (u.1,(scanZ u z).2.1,x)
    have a : seat f u ∈ f.bench := act_of_fore hu e
    have c := local_cyl v.usable.valid (scanZ u z) hx
    have close : q ∈ f.road.hood .regular (seat f u) :=
      v.bench.brush a _ (High.snd (High.snd c))
    exact v.shows ((v.bench.stage .regular).closed _ a close)
      (Ink.hood_here v.usable hi close)
      (fun j hj => (ht j).2 (Ink.persists v.usable close hj))
  cases i with
  | red => exact (e (gap_act hi).1.2).elim
  | gold =>
    have empty : t = ∅ := Finset.eq_empty_of_forall_notMem
      fun j hj => e (Ink.middle v.usable hi ((ht j).1 hj)).bed.2
    rw [empty]
    exact v.shows_aft (neighborhood_fore hu hx) (f.aft_perturb e
      ((High.apply hx 2).mono (by xpay f.c.y.pos [])))

theorem display (U : Level f) (base : U.base = i.base f)
    {d : ℝ} (visible : ∀ j ∈ t, (P.tone s u j).Visible U u d) :
    Display U g h u t (P.tone s u) d where
  visible := visible
  crest z x hx := by rw [base]; exact (v.through hu hi ht z x hx).crest
  kick z x hx := by rw [base]; exact (v.through hu hi ht z x hx).kick
  still x hx := by rw [base]; exact (v.through hu hi ht 0 x hx).mean

end Stage
end

/-!
## Leading waves visible

Lane amounts for Ward observations per ADS `demit`. We need
accurate jets, not just amplitudes themselves. This includes the
metric along a width in a common gap. We can use the E-lane
estimate there because the singleton token has only launch data
on the active set, by the singleton bare calculation.
-/

open ZoomCalc Spool Pal Wave Fees
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

open Ultra Orbit

def lampLevel (f : Gateway) : Level f where
  a := lamp f
  base := f.c.p0
  cheap := (lamp_exact f).price.mono (by xpay f.c.y.pos [])
  valuable := (lamp_exact f).low.mono (by xpay f.c.y.pos [])

def wireLevel (f : Gateway) : Level f where
  a := wire f
  base := f.c.linkCash
  cheap := (Price.mon _).mono (by xpay f.c.y.pos [])
  valuable := (ExactPrice.mon _).low.mono (by xpay f.c.y.pos [])

namespace Page

abbrev pinWave (P : Page f) (j : f.Glider) (p : Place) :=
  P.a.pin j (f.c.slowAngle p.1) • P.q.wave j p.2

abbrev goldLane (P : Page f) (j : f.Glider) :=
  P.lane (P.main .gold) (.primary j 1)

namespace Issued

variable {P : Page f} (v : P.Issued) {p : Place}
include v

/-- The launched pin amount on gold waves, to high price.
We retain this strong estimate for use in the high Ward pairing. -/
theorem pinWave (hp : p ∈ f.bench) (j) :
    Price (candle f + f.c.f * f.c.m.v 234.5)
      (P.goldLane j p - P.pinWave j p) := by
  rw [goldLane,v.band .gold _ hp, main, Ink.token, v.pin j hp]
  exact (v.ready.prepped.ok.pilot.slow j (v.ready.funded.pin j) (flat_full v.flat j)).wave p

theorem gold_amount (hp : p ∈ f.bench) (j) :
    Price (0.4*f.c.ω)
      ((lamp f : KC)⁻¹ • P.goldLane j p - P.target .gold j p) := by
  have a : Price (-candle f) (lamp f : KC)⁻¹ := by zprice [lamp_exact f]
  change Price _ (_ - (((P.a.pin j _) / _) • _))
  rw [div_eq_mul_inv,mul_comm (P.a.pin _ _),mul_smul,← smul_sub]
  exact (a.smul (v.pinWave hp j)).mono (by xpay f.c.y.pos [])

theorem gold_size (hp : p ∈ f.bench) (j) :
    Price (-0.01*f.c.ω) ((lamp f : KC)⁻¹ • P.goldLane j p) := by
  have a : Price (-0.01*f.c.ω) (P.target .gold j p) :=
    ((flat_price v.flat j _).smul (v.bright.wave j p.2)).mono (by xpay f.c.y.pos [])
  simpa using ((v.gold_amount hp j).mono (by xpay f.c.y.pos [])).add a

theorem red_values (hi : Ink.red.here f p) (j : f.Inside) :
    let m := (wire f : KC)⁻¹ • P.lane (P.main .red) (Ink.red.label j) p
    Price (-0.01*f.c.ω) m ∧ Price (0.1*f.c.ω) (m - P.target .red j p) := by
  dsimp only
  let ℓ := Ink.red.label j
  have hp : p ∈ f.bench := gap_act hi
  have hs := (v.ready.row (v.fits .red)).slot (Ink.red.ticket j)
  have he : ℓ.PureE := ⟨_,_,one_ne_zero,rfl⟩
  obtain ⟨b,hb⟩ := hs.ed (Or.inr he.e)
  have ha : P.a.ed (P.main .red) ℓ = P.a.trace j := by
    simp [ℓ,Ink.label, Rail.ed_note,main,Ink.token,Rail.railTrace]
  let r := f.c.linkCash - 0.001*f.c.ω
  have launch : ED.Earn r (P.a.ed (P.main .red) ℓ) := by
    rw [ha]
    exact v.sharp j
  have cheap : ED.Cheap r b (f.c.Gap f.center) := by
    intro z hz
    have az : z ∈ f.bench := gap_act hz
    rw [← hb.source az]
    exact (v.quiet _ az).symm ▸ Price.zero
  have h := v.ready.slate.light hb.input
  have a : Price (-f.c.linkCash) (wire f : KC)⁻¹ := by unfold wire; zprice []
  rw [v.band .red _ hp,hb.get hp]
  constructor
  · exact (a.smul (h.gap he.not_pureD cheap (fun _ => launch) p hi)).mono (by
      unfold r; xpay f.c.y.pos [])
  · have x := h.principal he cheap launch p hi
    change Price _ (_ - (wire f : KC)⁻¹ • (ED.gauge f.c false p).write
      (ED.mom f.road ℓ p) (P.a.trace j _))
    rw [← ha,← smul_sub]
    exact (a.smul x).mono (by unfold r; xpay f.c.y.pos [])

end Issued
end Page

namespace Stage

variable {P : Page f} {s : Score f.register K} {g h}
  (v : Stage P s g h) {u : Spot}
include v

variable [ArcTheory]

theorem visible_gold (hu : u ∈ Fore f) (j : f.Glider) (hj : Ink.gold.sees j (seat f u)) :
    (P.tone s u (i := .gold) j).Visible (lampLevel f) u (0.3*f.c.ω) := by
  have hi : Ink.gold.here f (seat f u) := trivial
  have m := Ink.middle v.usable hi hj
  have hp : seat f u ∈ f.bench := ⟨m.bed,m.range⟩
  have ht := Ink.gold.ticket j
  have hd := v.fits .gold
  exact {
    charge := (v.score_price _).mono (by xpay f.c.y.pos [])
    k := v.bright.pinK _ j hu hj
    phase := Ink.space v.usable hi hj
    lane := v.lane_holAt hd ht hp
    wave := fun z => v.wave_hol hd ht (u := scanZ u z) hp
    amount := (v.gold_amount hp j).mono (by xpay f.c.y.pos [])
    slow := fun i => (v.normalized_slow hd ht m _
      (fun y hy => v.gold_size ((v.bench.stage .regular).closed _ hp hy) j) i).mono
        (by xpay f.c.y.pos []) }

theorem visible_red (hu : depth u = f.center) (j : f.Inside)
    (hj : Ink.red.sees j (seat f u)) :
    (P.tone s u (i := .red) j).Visible (wireLevel f) u (0.09*f.c.ω) := by
  have hi : Ink.red.here f (seat f u) := show f.c.Gap f.center (depth u) by
    rw [hu]; exact .refl
  have hp : seat f u ∈ f.bench := gap_act hi
  have ht := Ink.red.ticket j
  have hd := v.fits .red
  exact {
    charge := (v.score_price _).mono (by xpay f.c.y.pos [])
    k := v.bright.wireK _ j hu hj
    phase := Ink.space v.usable hi hj
    lane := v.lane_holAt hd ht hp
    wave := fun z => v.wave_hol hd ht (u := scanZ u z) hp
    amount := (v.red_values hi j).2.mono (by xpay f.c.y.pos [])
    slow := fun i => (v.normalized_slow hd ht (Ink.middle v.usable hi hj) _
      (fun _ hy => (v.red_values (Ink.hood_here v.usable hi hy) j).1) i).mono
        (by xpay f.c.y.pos []) }

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]
  [FourierTheory]

theorem gold (lift : Lifts s.g) :
    Gold f (jet g) (jet h) P.q s.g P.a.pin where
  variation := lifts_jet v.wide
  read := v.read 0
  lifts := lift
  price := v.gPrice
  localBand u hu := by
    obtain ⟨t,ht⟩ := (Ink.gold.finite v.won v.room (seat f u)).exists_finset_coe
    have m : ∀ j, j ∈ t ↔ Ink.gold.sees j (seat f u) := fun j => Set.ext_iff.mp ht j
    refine ⟨t,m,?_⟩
    have d := v.display (i := .gold) hu trivial m (lampLevel f) rfl
      (fun j hj => v.visible_gold hu j ((m j).mp hj))
    have e : (fun j => gPlane f P.q u j (s.g j) (P.a.pin j)) =
        fun j => (P.tone s u (i := .gold) j).term u := by
      funext j
      simp [Page.tone, Tone.term, Ink.label]
      rfl
    rw [e]
    exact d.sees hu (by xpay f.c.y.pos []) v.calm v.wide

theorem red (lift : Lifts (fun j : f.Inside => s.e (.inr j))) :
    Red f (jet g) (jet h) (fun j => s.e (.inr j)) P.a.trace := by
  have k : slice f.center ⊆ Fore f := fun u hu =>
    show depth u ∈ f.fore from Set.mem_of_eq_of_mem (show depth u = f.center from hu) f.center_fore
  refine {
    variation := (lifts_jet v.wide).mono k
    read := (v.read 2).mono k
    lifts := lift
    price := fun j => v.ePrice _
    localBand := ?_}
  intro u hu
  obtain ⟨t,ht⟩ := (Ink.red.finite v.won v.room (seat f u)).exists_finset_coe
  have m : ∀ j, j ∈ t ↔ Ink.red.sees j (seat f u) := fun j => Set.ext_iff.mp ht j
  refine ⟨t,m,?_⟩
  have hi : Ink.red.here f (seat f u) := show f.c.Gap f.center (depth u) by
    rw [hu]; exact .refl
  have d := v.display (k hu) hi m (wireLevel f) rfl
    (fun j hj => v.visible_red hu j ((m j).mp hj))
  have e : (fun j => ePlane f u j (s.e (.inr j)) (P.a.trace j)) =
      fun j => (P.tone s u (i := .red) j).term u := by
    funext j
    simp [Page.tone, Tone.term, Ink.label]
    rfl
  rw [e]
  exact d.sees (k hu) (by xpay f.c.y.pos []) v.calm v.wide

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.View
