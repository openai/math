module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Billing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Crown
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Eval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Underwriting
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Comparing synthetic calls exactly; cropping comparisons

Use the rotation theorem between eligible calls.
This works exactly where inputs (including apertures) line up.
Where the beds only agree up to a price, use a middle bed,
to reduce to the exact case and the Lipschitz estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
namespace Marshal

open Ultra ZoomCalc Radial Crown Counter

open Rotate hiding Theory
open scoped Matrix

@[expose] public section

/-! ## Motion on the phase region -/

section
variable [Zoom] {U : Set K4}

theorem orth_price (h : Iso) : Price 0 h.m := by
  intro i j
  have h₁ := Matrix.ext_iff.mpr h.orth j j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h₁
  have lt : h.m i j * h.m i j ≤ 1 :=
    (Finset.single_le_sum (f := fun i => h.m i j * h.m i j)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)).trans_eq h₁
  exact Price.one.of_abs_le (by rw [abs_one, abs_le]; constructor <;> nlinarith only [lt])

theorem phase_domain (φ : Map) {a} (ha : ExactPrice 0 a) :
    PhaseDomain φ phase a phase phase where
  ne_zero := ha.ne_zero
  near _ hx := ⟨0, phase_wide _ hx⟩
  sub := .rfl
  mapsTo z hz := by
    change ExactPrice 0 _ at hz
    have k : ExactPrice 0 (φ.iso.m *ᵥ z.2) := by
      refine ⟨by simpa only [zero_add] using (orth_price φ.iso).mulVec hz.price, ?_⟩
      rintro ⟨p, pos, h⟩
      apply hz.low
      have b : Price 0 φ.iso.mᵀ := orth_price φ.iso.symm
      refine ⟨p, pos, ?_⟩
      simpa only [zero_add, Matrix.mulVec_mulVec, φ.iso.orth, Matrix.one_mulVec] using b.mulVec h
    change ExactPrice 0 (a • _)
    simpa only [zero_add] using ha.smul k

theorem areas (φ : Map) :
    Domains φ Set.univ phase 1 phase phase :=
  ⟨fun _ _ => .univ, phase_domain φ .one, fun _ _ => Set.mem_univ _⟩

theorem areas_over (φ : Map) {w} (h : Avg.Wide w U) :
    Domains φ U (over U) 1 phase phase where
  near _ hx := ⟨w, h _ hx⟩
  phase := {
    ne_zero := one_ne_zero
    near := fun _ hz => ((areas φ).phase.near hz.1).inter
      ⟨w, fun _ hy => h _ hz.2 (High.fst hy)⟩
    sub := fun _ hz => hz.1
    mapsTo := fun _ hz => (areas φ).phase.mapsTo hz.1 }
  proj := fun _ hz => hz.2

end

/-! ## A kinship test -/

section
variable [Zoom]

structure Kin (φ : Map) (U : Set K4) (Y : Avg.Port) (a : K)
    (f f' : MF × OH) : Prop where
  estate : FieldMatch φ U f.1 f'.1
  energy : PhaseMatch φ Y a 2 f.2 f'.2

theorem reply_kin {σ : Type} [Finite σ] {t : Tune} {φ U Y a flip π D} {s s' : Score t}
    {k k' : Score.Ink t σ} {d}
    (h : ScoreSync φ U Y a flip π D s s' k k') (hd : ∀ ⦃n⦄, MI.size n ≤ d → n ∈ D) :
    Kin φ U Y a (reply d s k) (reply d s' k') :=
  ⟨(h.eval hd).e Set.univ (.zero _), (h.eval hd).ham isLowerSet_univ (.zero _)⟩

end

variable [Request] [Design] [Forecast] [Zoom]

/-- Significant inputs and outputs for one call. -/
structure Plot where
  stage : Stand → Crown.Stage K
  prog : Program K KC
  lam : K
  bed : MetricSlice K
  film : MF × OH

abbrev Flips := Stand → Year.Cell → Bool

namespace Plot
variable (cs : Cells) (m : Mileage) (p p' : Plot)

def card : Card cs.plan K KC where
  Λ := p.lam
  stage j := p.stage j.stand
  pen j := p.prog j.stand j.cell

variable [Pen.Press] [Pen.Chief]

abbrev code := cs.plan.Badge (cs.plan.menus m)

abbrev stamps := Stamps.badge cs.plan (cs.plan.menus m)

variable {σ β ρ : Type}

structure Credit [Finite σ] (a : Agency cs.plan σ β ρ)
    (u : User a) (f : Screenplay cs.plan β ρ) (c : Score.Cases β ρ) : Prop where
  license : a.Licensed
  mileage : a.m = m
  domain : a.D = {n | n.size ≤ a.cap}
  omega : a.Ω c = phase
  booking : u.Booking
  use : u.Use f.plays
  card : f.card a c = p.card cs
  bed : f.bed c = Crew.complexify p.bed
  film : reply a.cap (u.score c) (u.ink 0 f.plays c) = p.film

def Source (t : Stamps cs.plan (cs.plan.menus m) σ) : Prop :=
  ∃ (_ : Finite σ) (β ρ : Type) (_ : Finite ρ) (a : Agency cs.plan σ β ρ),
    ∃ u f c, ∃ w : p.Credit cs m a u f c,
      restamp (congrArg cs.plan.years w.mileage) a.stamps = t

abbrev Valid := p.Source cs m (stamps cs m)

variable {cs m p p'}

theorem from_badge {t : Stamps cs.plan (cs.plan.menus m) σ} (h : t.Badged)
    (v : p.Source cs m t) : p.Valid cs m := by
  cases h; exact v

theorem Credit.valid [Finite σ] [Finite ρ]
    {a : Agency cs.plan σ β ρ} {u f c} (w : p.Credit cs m a u f c)
    (h : a.stamps.Badged) : p.Valid cs m := by
  obtain rfl := w.mileage
  exact from_badge h ⟨inferInstance, _, _, inferInstance, a, u, f, c, w, rfl⟩

/-- Shared input test, not mentioning the sources. -/
structure Like (cs : Cells) (m : Mileage) (p p' : Plot)
    (φ : Map) (flip full : Flips) (U : Set K4) (Y : Avg.Port) : Prop where
  domains : Domains φ U Y 1 phase phase
  lam : p.lam = p'.lam
  bed : NomMatch φ.iso U p.bed p'.bed
  leaflet (s) : (cs s).Nonempty → (p.stage s).leaflet = (p'.stage s).leaflet
  cell (s) : ∀ a ∈ cs s,
    CellMatch φ U Y 1 (s.year m) (p.stage s).leaflet a (flip s a) (full s a)
      (p.stage s).lobby (p'.stage s).lobby
  pen (s) : ∀ a ∈ cs s,
    InkMatch φ U ((s.year m).pen a 20000) (flip s a) (full s a)
      ((p.stage s).lobby.stave a) ((p'.stage s).lobby.stave a)
      (Pen.Print.staff (s.year m).menu) (p.prog s a) (p'.prog s a)

end Plot

end

open Plot

/-! ### Applying the rotation theorem -/

section
variable [Zoom]

public theorem mat_complex (φ : Map) (g : RM) :
    φ.mat (g.map KC.ofK) = (φ.iso.m * g * φ.iso.mᵀ).map KC.ofK := by
  rw [Map.mat_apply, Iso.mat]
  have mc : (g.map KC.ofK).map φ.scalar = g.map KC.ofK :=
    Matrix.ext fun _ _ => φ.scalar_ofK _
  rw [mc]
  unfold KC.ofK
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  rfl

theorem bed_field {φ : Map} {U} {g g' : MetricSlice K}
    (h : NomMatch φ.iso U g g') :
    FieldMatch φ U (Crew.complexify g) (Crew.complexify g') := by
  intro x hx
  rw [Crew.complexify, Crew.complexify, mat_complex, h hx]

end

variable [Request] [Design] [Forecast] [Zoom]

namespace Plot
variable {cs : Cells} {m : Mileage} {p p' : Plot}
  {φ : Map} {U : Set K4} {Y : Avg.Port} {flip full : Flips}

abbrev sw (cs : Cells) (flip : Flips) : Switch cs.plan :=
  ⟨fun j => flip j.stand j.cell, false, fun _ => false⟩

theorem roll {p : Plan} {σ : Type} {ys ys' zs : p.Leaf → Year}
    (e : ys = zs) (e' : ys' = zs)
    {s : Stamps p (fun j => (ys j).menu) σ}
    {s' : Stamps p (fun j => (ys' j).menu) σ}
    {pg π} (k : TokenMatch φ pg π (restamp e s) (restamp e' s')) :
    TokenMatch φ pg π s (restamp (e'.trans e.symm) s') := by
  cases e; cases e'; exact k

variable [Pen.Press] [Pen.Chief]

namespace Credit
variable {σ β ρ : Type} [Finite σ] {a : Agency cs.plan σ β ρ}
    {u : User a} {f : Screenplay cs.plan β ρ} {c : Score.Cases β ρ}
    (v : p.Credit cs m a u f c)
include v

theorem cap : a.cap = m.y.depth := congrArg (fun z : Mileage => z.y.depth) v.mileage

theorem stage (j) : a.terrain.stage c j = p.stage j.stand :=
  congrFun (congrArg Card.stage v.card) j

theorem leaflet (j) : a.terrain.leaflet j = (p.stage j.stand).leaflet :=
  congrArg Crown.Stage.leaflet (v.stage j)

theorem pen (j θ) : (f.plays (σ := σ)).pen j c θ = p.prog j.stand j.cell :=
  congrFun (congrArg Card.pen v.card) j

theorem lam : a.Λ = p.lam :=
  congrArg Card.Λ v.card

end Credit

public theorem Like.kin [CrownTheory]
    (h : Like cs m p p' φ flip full U Y)
    (v : p.Valid cs m) (v' : p'.Valid cs m) :
    Kin φ U Y 1 p.film p'.film := by
  obtain ⟨_, _, _, _, a, u, f, c, g, stamp⟩ := v
  obtain ⟨_, _, _, _, a', u', f', c', g', stamp'⟩ := v'
  let π : Equiv.Perm (code cs m) := badgePerm φ (Equiv.refl _)
  have r : CrownMatch φ U Y 1 (sw cs flip) (sw cs full).pen (Equiv.refl _) π a.D
      u f.plays c u' f'.plays c' := {
    domains := by rw [g.omega, g'.omega]; exact h.domains
    years := by rw [g.mileage, g'.mileage]
    leaflet := fun j => by
      rw [g.leaflet, g'.leaflet]
      exact (h.leaflet _ ⟨_, Cells.active j⟩).symm
    cell := fun j => by
      rw [g.stage, g'.stage, g.leaflet, g.mileage]
      exact h.cell _ _ (Cells.active j)
    guest := fun t => (cs.no_guest t).elim
    tone := fun t => (cs.no_tone t).elim
    coverage := ⟨g.license.down, .rfl, by
      rw [g.domain, g'.domain, g.cap, g'.cap]
      intro n hx
      change (perm π n).size ≤ _
      rwa [size_perm]⟩
    token := by
      apply roll (congrArg cs.plan.years g.mileage) (congrArg cs.plan.years g'.mileage)
      rw [stamp, stamp']
      exact .badge ..
    lambda := by rw [g.lam, g'.lam, h.lam, Map.scalar_ofK]
    bed := by
      have b : FieldMatch φ U (f.bed c) (f'.bed c') := by
        rw [g.bed, g'.bed]; exact bed_field h.bed
      exact InSync.single 0 b
    pen := fun j _ _ _ => by
      rw [g.stage, g'.stage, g.pen, g'.pen, g.mileage]
      exact h.pen _ _ (Cells.active j)
    guestSeed := fun t => (cs.no_guest t).elim
    toneSeed := fun t => (cs.no_tone t).elim }
  have sync := r.sync g.license g.booking g.use g'.license g'.booking g'.use
  have cap := g'.cap.trans g.cap.symm
  rw [← g.film, ← g'.film, cap]
  exact reply_kin sync (by rw [g.domain]; exact fun _ hn => hn)

end Plot

/-! ## Synthetic and foreign plots -/

variable {d d' : Docket} {i i' : Ink} {g g' : Sheet} {v v' : K}
    {t : Foreign} {U V : Set K4} {z : Year}

section
variable [Pen.Press] [Pen.Chief]

public abbrev Docket.plot (d : Docket) (i : Ink) (g : Sheet) (v : K) : Plot where
  stage s := (d.scene s).stage ((), fun _ => v)
  prog := i v
  lam := d.lam
  bed := slice g v
  film := d.film i g v

public theorem Docket.Ready.validPlot [ReceiptTheory] (h : d.Ready)
    (hi : d.Usable i) (hg : d.Trusted g) (b : d.Bills z) (v) :
    (d.plot i g v).Valid d.cells (d.meter z).m := by
  obtain ⟨u, c⟩ := h.check b
  exact ⟨inferInstance, _, _, inferInstance, _, u, d.screenplay i g, here v, {
    license := c.license
    mileage := rfl
    domain := rfl
    omega := rfl
    booking := c.booking
    use := c.buy hi hg
    card := rfl
    bed := rfl
    film := (film_reply h.toValid b u i g v).symm }, rfl⟩

abbrev Foreign.plot (t : Foreign) : Plot :=
  ⟨t.stage, t.prog, t.lam, t.bed, t.film⟩

theorem Foreign.Holds.validPlot (ht : t.Holds) : t.plot.Valid t.cells t.m := by
  obtain ⟨_, _, _, _, a, u, f, c, _, k⟩ := ht.credit
  refine Plot.Credit.valid (u := u) (f := f) (c := c) {
    license := k.licensed
    mileage := k.mileage
    domain := k.domain
    omega := k.phase
    booking := k.booking
    use := k.use
    card := k.card
    bed := k.bed
    film := ?_ } k.stamps
  rw [← f.screen t.cells.no_tone k.stamps, k.card, k.bed, k.mileage]
  have eq : (u.tape c).guest = fun h => (t.cells.no_guest h).elim :=
    funext fun h => (t.cells.no_guest h).elim
  rw [eq]

namespace Docket

def exportCall (d : Docket) (i : Ink) (g : Sheet) (v : K) (z : Year) : Foreign where
  toCallTicket := d.ticket i v g
  cells := d.cells
  m := (d.meter z).m
  stage := (d.plot i g v).stage
  prog := i v

theorem Ready.exportCall [ReceiptTheory] (h : d.Ready)
    (hi : d.Usable i) (hg : d.Trusted g) (b : d.Bills z) (v) :
    (d.exportCall i g v z).Holds := by
  let t := d.exportCall i g v z
  have eq : t.film = d.film i g v :=
    by
      unfold Foreign.film
      rw [screen_years t.cells.no_tone (m := t.m) (m' := d.m) rfl (b.leaf h.toValid)]
      rfl
  obtain ⟨u, c⟩ := h.check b
  exact {
    credit := ⟨_, _, _, inferInstance, _, u, d.screenplay i g, here v, inferInstance, {
      licensed := c.license
      stamps := .badge
      domain := rfl
      mileage := rfl
      phase := rfl
      booking := c.booking
      use := c.buy hi hg
      card := rfl
      bed := rfl }⟩
    estate := fun x => by rw [eq]; rfl
    energy := fun x => by rw [eq]; rfl
    symm := fun _ => hg.symm _
    width := slice_width hg.width _
    bound := fun _ => hg.bound _
    det_neg := fun _ => hg.det_neg _
    det_low := fun _ => (hg.det_price _).low
    close := fun s ho => by
      rw [show s.year t.m = d.year s from b.year h.toValid ho]
      exact fun _ => hg.close s ho _
    nom := fun _ ho => slice_width (h.nom _ ho) _ }

theorem Crop.exportCall (h : d.Crop d' i i' v v' U) (h' : d'.Valid)
    (b : d.Bills z) (b' : d'.Bills z) (g') :
    d.CropForeign i v U (d'.exportCall i' g' v' z) where
  year := h.peers.year
  bills := b
  lam := h.peers.lam
  wide := h.wide
  cells := h.cells
  stable := h.stable
  alike := by
    refine ⟨_, .rfl, h.wide, fun s a ha => ?_⟩
    have ho : d'.occupied s := ⟨a, h.cells ▸ ha⟩
    rw [show (d'.exportCall i' g' v' z).panel s a = d'.panel i' v' s a from
      Invoice.Panel.ext (b'.year h' ho) rfl rfl rfl]
    exact h.alike _ _ ha

end Docket

end

/-! ## Middle bed

Copy on the comparison region, keeping the width cap globally.
Use that where we want to copy, even the relevant nominals agree.
-/

namespace Bed
omit [Request] [Design] [Forecast]

theorem det_price {g : RM} (h : Price 0 g) : Price 0 g.det := by
  rw [Matrix.det_apply']
  refine Price.sum fun π _ => ?_
  simpa using (Price.intCast _).mul
    (Price.prod (s := Finset.univ) (fun j _ => h.entry (π j) j))

def pack (g : RM) : RM := Matrix.of fun i j => g (min i j) (max i j)

theorem symm (g : RM) : (pack g).IsSymm :=
  Matrix.ext fun i j => by
    simp only [pack, Matrix.transpose_apply, Matrix.of_apply, min_comm j i, max_comm j i]

theorem pack_eq {g : RM} (h : g.IsSymm) : pack g = g :=
  Matrix.ext fun i j => by
    rw [pack, Matrix.of_apply]
    rcases le_total i j with k|k
    · rw [min_eq_left k, max_eq_right k]
    · rw [min_eq_right k, max_eq_left k]; exact h.apply ..

theorem pack_price {g g' : RM} {q} (h : Price q (g' - g)) (s : g.IsSymm) :
    Price q (pack g' - g) := by
  rw [← pack_eq s]; exact fun _ _ => h.entry _ _

end Bed

namespace Docket

theorem most {r : Roster} (h : ∃ s, r.occupied s) :
    ∃ s, r.occupied s ∧ ∀ s', r.occupied s' → (r.year s').tol ≤ (r.year s).tol :=
  Set.exists_max_image {s | r.occupied s} (fun s => (r.year s).tol) (Set.toFinite _) h

variable [Pen.Press]

namespace CropForeign

theorem mil (c : d.CropForeign i v U t) : (d.meter t.m.z).m = t.m := by
  change Mileage.mk d.y _ = _
  rw [c.year]

theorem year_eq (c : d.CropForeign i v U t) (h : d.Valid) {s}
    (ho : d.occupied s) : s.year t.m = d.year s := by
  conv => lhs; rw [← c.mil]
  exact c.bills.year h ho

variable [Pen.Chief]

theorem middle (c : d.CropForeign i v U t)
    (h : d.Ready) (hg : d.Trusted g) (ht : t.Holds)
    (k : ∀ s, ∀ a ∈ d.cells s, Alike (d.panel i v s a) (t.panel s a) V) :
    ∃ g', d.Trusted g' ∧ Set.EqOn (slice g' v) t.bed V := by
  have top : t.m.y.B0 = d.top := congrArg Year.B0 c.year.symm
  have wid : UniformZ d.top t.bed := by rw [← top]; exact ht.width
  by_cases has : ∃ s, d.occupied s
  swap
  · exact ⟨fun x => t.bed x.2, {
      width := wid.pre_snd
      symm := fun _ => ht.symm _
      bound := fun _ => ht.bound _
      det_neg := fun _ => ht.det_neg _
      det_price := fun _ => ⟨Bed.det_price (ht.bound _), ht.det_low _⟩
      close := fun _ ho => (has ⟨_, ho⟩).elim }, fun _ _ => rfl⟩
  obtain ⟨s, ho, hi⟩ := most has
  have ho' : (t.cells s).Nonempty := by rw [← c.cells]; exact ho
  let n := (t.stage s).lobby.base
  have nw : UniformZ d.top n := by rw [← top]; exact ht.nom s ho'
  let u : Sheet := fun x => d.nom s x + (t.bed x.2 - n x.2)
  let p : Sheet := fun x => Bed.pack (u x)
  have near (x) : Price (d.year s).tol (p x - g x) := by
    refine Bed.pack_price (Price.sub_trans ?_ (hg.close s ho x).sub_symm) (hg.symm _)
    rw [← c.year_eq h.toValid ho]
    simpa only [u, add_sub_cancel_left] using! ht.close s ho' x.2
  refine ⟨p, ⟨Bed.fit_near hg.toFit ?_ (fun _ => Bed.symm _) (fun _ =>
      (near _).high (by eprice [(d.year s).pos])), fun r hr x =>
        ((near x).mono (hi r hr)).sub_trans (hg.close r hr x)⟩, ?_⟩
  · have uw : UniformZ d.top u := (h.nom s ho).add' (wid.sub' nw).pre_snd
    exact .matrix fun _ _ => uw.entry _ _
  · intro x hx
    obtain ⟨a, ha⟩ := ho
    have eq : n x = d.nom s (v, x) := by
      simpa using! (k s a ha).cell.nom hx
    change Bed.pack (_ + (_ - n x)) = _
    rw [eq, add_sub_cancel]
    exact Bed.pack_eq (ht.symm _)

theorem like (c : d.CropForeign i v U t)
    (h : d.Valid) (wide : Avg.Wide d.top V)
    (k : ∀ s, ∀ a ∈ d.cells s, Alike (d.panel i v s a) (t.panel s a) V)
    (bed : Set.EqOn (slice g v) t.bed V) :
    Like d.cells t.m (d.plot i g v) t.plot .ident
      (fun _ _ => false) (fun _ _ => false) V (over V) where
  domains := areas_over _ wide
  lam := c.lam
  bed := .ident bed.symm
  leaflet := fun s ⟨a, ha⟩ => (k s a ha).leaflet
  cell s a ha := by rw [c.year_eq h ⟨a, ha⟩]; exact (k s a ha).cell
  pen s a ha := by rw [c.year_eq h ⟨a, ha⟩]; exact (k s a ha).ink

theorem kin [ReceiptTheory] [CrownTheory]
    (c : d.CropForeign i v U t) (ht : t.Holds)
    (h : d.Ready) (hi : d.Usable i) (hg : d.Trusted g) :
    ∃ g', d.Trusted g' ∧ Set.EqOn (slice g' v) t.bed U ∧
      Kin .ident U (over U) 1 (d.film i g' v) t.film := by
  obtain ⟨V, sub, wide, k⟩ := c.alike
  obtain ⟨g', hg', bed⟩ := c.middle h hg ht k
  have l := c.like h.toValid wide k bed
  have y := h.validPlot hi hg' c.bills v
  rw [c.mil] at y
  have j := l.kin y (by rw [c.cells]; exact ht.validPlot)
  exact ⟨g', hg', bed.mono sub,
    ⟨fun _ hx => j.estate (sub hx),
     fun _ hz => j.energy ⟨hz.1, sub hz.2⟩⟩⟩

end CropForeign
end Docket

section
omit [Request] [Design] [Forecast]

theorem Difference.equal [Crew.Theory] {a b : CallTicket} {w}
    (wide : Avg.Wide w U)
    (lam : a.lam = b.lam)
    (bed : Set.EqOn a.bed b.bed U)
    (estate : Set.EqOn a.estate b.estate U)
    (energy : Set.EqOn a.energy b.energy (over U)) {q win tax p} :
    Difference U q win tax p a b where
  load x hx := by
    have near : NearZ x {y | a.bed y = b.bed y} :=
      ⟨w, fun _ hy => bed (wide x hx hy)⟩
    change Price _ ((a.estate x - _) - (b.estate x - _))
    rw [lam, estate hx, Crew.ein_congr _ near, sub_self]; exact Price.zero
  wave z hz := by
    change Price _ ((a.energy z - _) - (b.energy z - _))
    rw [bed hz.2, energy hz, sub_self]; exact Price.zero
  estate x hx := by rw [Pi.sub_apply, estate hx, sub_self]; exact Price.zero
  energy z hz := by rw [Pi.sub_apply, energy hz, sub_self]; exact Price.zero

end

namespace Docket.Ready

variable [Pen.Press] [Pen.Chief] [Crew.Theory] [ReceiptTheory]
  [CrownTheory] [Invoice.Theory] [Invoice.Guarantee] [Crown.Theory] [RawTheory]

theorem exchange (h : d.Ready) (hi : d.Usable i) (ht : t.Holds)
    (c : d.CropForeign i v U t) (hg : d.Trusted g) :
    Compare U d.y.crewCut d.y.crewWin d.y.crewTax (d.ticket i v g) t.toCallTicket := by
  intro p hp
  obtain ⟨g', hg', bed, k⟩ := c.kin ht h hi hg
  refine (h.constant hi c.wide c.stable hg hg' ?_).trans
    (.equal c.wide c.lam bed ?_ ?_)
  · intro x hx
    rw [Pi.sub_apply, bed hx]; exact hp x hx
  · intro x hx
    have e := k.estate hx
    rw [Map.iso_ident, Iso.pos_ident, Map.mat_ident] at e
    rw [ht.estate, e]; rfl
  · intro z hz
    have e := k.energy hz
    rw [Map.lift_ident, Map.scalar_ident, one_pow, one_smul] at e
    rw [ht.energy, e]; rfl

theorem switch (h : d.Ready) (h' : d'.Ready) (hi : d.Usable i) (hi' : d'.Usable i')
    (c : d.Crop d' i i' v v' U) :
    d.Bridges d' i i' v v' U d.y.crewCut := by
  intro g g' p hg hg' hp
  obtain ⟨_, b, b', _⟩ := c.peers.bills h.toValid h'.toValid
  exact h.exchange hi (h'.exportCall hi' hg' b' v') (c.exportCall h'.toValid b b' _) hg hp

end Docket.Ready
end Marshal
end

public theorem coupon
    [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]
    [Crew.Theory] [Marshal.ReceiptTheory] [Marshal.Theory]
    [Rotate.CrownTheory] [Invoice.Theory] [Invoice.Guarantee] [Crown.Theory]
    [RawTheory] [RawTune] [SkipTheory] [Peel.DirtyTheory] :
    CouponTheory where
  snap h := h.prepare
  free h := h.recovery
  cheap h := h.light
  edit h := h.adjust
  advance h := h.step
  crop h := h.switch
  foreign h := h.exchange

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.coupon

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
