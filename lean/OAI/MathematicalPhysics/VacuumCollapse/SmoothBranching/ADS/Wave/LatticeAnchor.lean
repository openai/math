module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTies
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Preset
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spread
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Lace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemBudOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMotifGrid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinPlay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeEven
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMaintain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticePress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar

/-!
# Reference layout

Reflecting proof, initialization of the station construction
(cf. ADS `isynth`).

* Construct the reference state (`Loft`).
* Identify its cells (`LoftLinks`).
* Prove slowness under unrotation (`Site.Awake` and `Site.Tape`).
* Price estimates (`LoftLaws`).

To get exact cell agreement we use the scalar matching law, including
the primary match. We also check ruling widths and lifting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc

namespace Anchor

open WGeo Mem Lock
open Lock.Foundry

variable [Request] [Design] [Block]

section Definition
variable [Book] [Loom] [Prime] [Palette] [Script] [Foundry]

@[expose] public def cell (i : Site) : Stem :=
  if i = 0 then Prime.stem else (Loft.dye i).stem

@[instance_reducible, expose] public def build : Loft where
  o := { (0 : Sh) with
    X := fun i => (cell i).X
    lam := fun i => (cell i).lam
    nu := fun i => (cell i).nu
    W := Prime.stem.W
    D := D }
  tray i := (cell i).can
  beta i := if i = 0 then primaryβ else (Loft.dye i).beta
  tilt i := if i = 0 then 0 else (Loft.dye i).s
  wind i := if i = 0 then Pose.wind else (Loft.dye i).wind
  timeCol i := (cell i).geoCol 1 0
  tiltCol i := (cell i).geoCol 1 2
  phCol i := (cell i).phCol
  room := Script.room
  slice := Prime.slice

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Anchor.build

theorem cell_zero : cell 0 = Prime.stem := ite_eq_left rfl

theorem cell_eq {i : Site} (hi : i ≠ 0) : cell i = (Loft.dye i).stem := ite_eq_right hi

end Definition

section Primary

variable [Book] [Loom] [Prime] [Through] [PoseTheory] [PrimeLaws]

public theorem primary_mass : Prime.stem.σ = Vapor.light := by
  have z : Prime.pose.ears 0 = 0 := PoseTheory.color_off _ _ (by
    rintro ⟨e, h⟩; exact PoseTheory.clr_ne_zero e h)
  let s := Prime.stem
  have h : s.ears 0 = 0 := PrimeLaws.ears.symm ▸ z
  calc
    _ = ∑ i, s.ears i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1:Clr))]
      rw [Stem.ears, ite_eq_left rfl]
      rw [eq_comm, sub_add, sub_eq_self, sub_eq_zero]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Stem.ears, ite_eq_right (Finset.mem_erase.mp hi).1]
      by_cases hi0 : i = 0
      · subst i
        rw [Stem.ears, ite_eq_right (Finset.mem_erase.mp hi).1] at h
        rw [h, mul_zero]
      · rw [ite_eq_right hi0, one_mul]
    _ = _ := by
      unfold s
      rw [PrimeLaws.ears]
      exact PoseTheory.ears_total _

end Primary

public theorem port_width {p : Port} (hp : p.Admits) :
    Low baseTier p.ell := by
  simpa only [inv_inv, neg_neg] using hp.ell_inv.inv (inv_ne_zero hp.ell_pos.ne')

public theorem tenth {x} (h : High 0 x) : |x| ≤ Vapor.light / 10 := by
  have k : ExactPrice 0 (Vapor.light / 10) := by
    have ten : ExactPrice 0 (10 : K) := by
      simpa only [map_ofNat] using (ExactPrice.real (c := 10) (by norm_num))
    simpa using Vapor.light_price.div ten
  have a := h.abs_lt k.low
  rw [abs_of_pos (div_pos Vapor.light_pos (by norm_num))] at a
  exact a.le

public theorem pond_of {σ} (h : |σ - 1| ≤ Vapor.light / 2) : σ ∈ pond := by
  have hl : Vapor.light ≤ 1/4 := by
    simpa only [map_div₀, map_one, map_ofNat] using
      K.real_strictMono.monotone (show p₀ ≤ (1:ℝ)/4 by price [])
  constructor <;> linarith only [abs_le.mp h, hl]

variable [Loom]

public theorem road_mem [Script] (i : Site) : Script.t i ∈ road :=
  ⟨le_trans (by norm_num) (K.smoothTransition.nonneg _),
   le_trans (K.smoothTransition.le_one _) (by norm_num)⟩

public theorem spin_lifts : Lifts Site.spin := .mul (.const _) Site.lifts_val

/-! ## A lifting rule for exceptional primary entry -/

section
variable {X R Y S : Type} [Reps X R] [Reps Y S]

open Ultra in
public theorem lifts_patch {f g h : X → Y} {U V W : Set X} {i : X → Site}
    (hi : LiftsOn i U) (hp : LiftsOn g V) (hs : LiftsOn h W)
    (p : ∀ x ∈ U, i x = 0 → x ∈ V ∧ f x = g x)
    (s : ∀ x ∈ U, i x ≠ 0 → x ∈ W ∧ f x = h x) :
    LiftsOn f U := by
  refine ⟨fun x => if round (hi.model x) = round (rep (0:Site)) then hp.model x else hs.model x, ?_⟩
  intro x hx _ hrep
  have e := Site.eq_ev (hi.models hx hrep) (.rep (0:Site))
  by_cases hz : i x = 0
  · rw [(p x hx hz).2]
    exact (hp.models (p x hx hz).1 hrep).congr ((e.mp hz).mono fun t => (ite_eq_left t).symm)
  · rw [(s x hx hz).2]
    exact (hs.models (s x hx hz).1 hrep).congr
      ((ev_not.mpr (e.not.mp hz)).mono fun t => (ite_eq_right t).symm)

public theorem lifts_patch_zero {f g : Site → Y} (h : LiftsOn g {i | i ≠ 0})
    (s : ∀ i ≠ 0, f i = g i) : Lifts f :=
  lifts_patch .id (.const (U := Set.univ) (f 0)) h (by simp)
    (fun i _ hi => ⟨hi, s i hi⟩)

end

section Level
variable [Book] [Prime] [Through] [Palette] [PaletteOK]

/-- Invariance of local level under azimuth change. -/
public theorem level_eq {p : Port} {t σ} (hp : p.Admits) (ht : t ∈ road) (hσ : σ ∈ pond)
    (α : K) :
    level p t σ =
      (Palette.go p t σ α).stem.b + σ * gasH (Palette.go p t σ α).beta := by
  rw [← zero_add α, PaletteOK.turn hp ht hσ]
  rfl

end Level

/-! ## Ordinary cells -/

variable [Book] [Prime] [Palette] [Script] [Foundry]
variable [Vapor] [Ice] [ScriptOK] [found : FoundryLaw]
include found

theorem triple (i : Site) (hi : i ≠ 0) : (Script.port i).Admits ∧ Script.t i ∈ road ∧ mass i ∈ pond :=
  ⟨ScriptOK.port_admits i, road_mem i, pond_of ((FoundryLaw.bound i hi).trans
    (by linarith only [Vapor.light_pos]))⟩

variable [Through] [paint : PaletteOK]
include paint

public theorem dye_joint : Dye.Joint Loft.dye {i | i ≠ 0} :=
  PaletteOK.joint triple
    (ScriptOK.lifts_port.mono (Set.subset_univ _))
    (ScriptOK.lifts_t.mono (Set.subset_univ _))
    (FoundryLaw.lifts.mono (Set.subset_univ _))
    (spin_lifts.mono (Set.subset_univ _))

theorem run {i : Site} (hi : i ≠ 0) :
    (Loft.dye i).Run Prime.stem.W (Script.port i) (mass i) i.spin :=
  let ⟨p, t, m⟩ := triple i hi
  PaletteOK.run p t m _

variable [primeok : PrimeLaws]
include primeok

omit primeok in
theorem field (i : Site) : (cell i).W = Prime.stem.W := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [cell_zero]
  · rw [cell_eq hi]; exact (run hi).field

theorem cell_joint : Stem.Joint cell Set.univ := by
  have scalar {Y S : Type} [Reps Y S] (f : Stem → Y)
      (h : LiftsOn (fun i => f (Loft.dye i).stem) {i | i ≠ 0}) :
      Lifts (fun i => f (cell i)) :=
    lifts_patch_zero h fun _ hi => congrArg f (cell_eq hi)
  have q := dye_joint.stem
  have r := q.bud
  refine
    { frm := scalar (fun s => s.can.frm) q.frm
      flag := scalar (fun s => s.can.flag) q.flag
      τ := scalar (fun s => s.can.τ) q.τ
      b := scalar (fun s => s.can.b) q.b
      f_lifts := ?_
      bud :=
        { lam := scalar (fun s => s.lam) r.lam
          b := scalar (fun s => s.b) r.b
          w := scalar (fun s => s.w) r.w
          W := ?_
          nu := scalar (fun s => s.nu) r.nu
          X := ?_ } }
  · simp only [field]
    exact PrimeLaws.even.toEvenZ.lifts.comp LiftsOn.id.snd (Set.mapsTo_univ ..)
  · refine lifts_patch LiftsOn.id.fst (PrimeLaws.fits.lifts.joint (U := Set.univ)) r.X
      (fun _ hx hi => ⟨hx, by simp only [hi, cell_zero]⟩)
      (fun _ hx hi => ⟨⟨hi, hx.2⟩, by simp only [cell_eq hi]⟩)
  · refine lifts_patch LiftsOn.id.fst
      (.const (U := Set.univ) (fun j => Prime.pose.can.f j 0)) q.f_lifts ?_
      (fun _ _ hi => ⟨hi, by rw [cell_eq hi]⟩)
    intro x _ hi
    rw [hi, cell_zero, PrimeLaws.can]; exact ⟨trivial, rfl⟩

attribute [local instance] build

theorem rotation (i : Site) : (cell i).w = Loft.beta i • axisZ := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [cell_zero, PrimeLaws.w, show Loft.beta 0 = primaryβ from ite_eq_left rfl]
  rw [cell_eq hi, show Loft.beta i = _ from ite_eq_right hi]
  exact (run hi).w

variable [PoseTheory]

theorem array_mass : Loft.o.σ = mass := by
  funext i
  change (cell i).σ = _
  rcases eq_or_ne i 0 with rfl | hi
  · rw [cell_zero, primary_mass, FoundryLaw.zero]
  rw [cell_eq hi]; exact (run hi).mass

theorem height (i : Site) : Loft.o.b i = (cell i).b := by
  change D - Vapor.pot Loft.o.σ 0 i - Loft.o.σ i * gasH (Loft.beta i) = _
  rw [array_mass, sub_eq_iff_eq_add, sub_eq_iff_eq_add']
  rcases eq_or_ne i 0 with rfl | hi
  · rw [cell_zero, FoundryLaw.zero, show Loft.beta 0 = primaryβ from ite_eq_left rfl]
    exact FoundryLaw.primary
  obtain ⟨p, t, m⟩ := triple i hi
  rw [cell_eq hi, show Loft.beta i = _ from ite_eq_right hi, FoundryLaw.balance i hi,
    level_eq p t m i.spin]
  rfl

theorem stem : Loft.stem = cell := by
  funext i
  exact Stem.ext rfl (height i) (rotation i).symm (field i).symm rfl rfl rfl

variable [kt : PrimeKT]
include kt

theorem perfect {r} (hr : r ∈ acres) (i : Site) :
    (Loft.stem i).Perfect (decide (i = 0)) r := by
  rw [stem]
  rcases eq_or_ne i 0 with rfl | hi
  · simpa only [cell_zero, decide_true] using
      PrimeKT.perfect.up ((by price [] : 1-a₀ ≤ baseTier).trans hr.1) hr.2
  rw [cell_eq hi, decide_eq_false hi]
  exact (run hi).perfect ((port_width (triple i hi).1).mono hr.1) hr.2

public theorem links : LoftLinks where
  primary := by rw [stem, cell_zero]
  ordinary hi := by rw [stem, cell_eq hi]
  σ := array_mass
  joint := by rw [stem]; exact cell_joint
  back_joint hi ha hn hp hf lock := by
    rw [stem]
    refine Aux.Joint.congr
      (PaletteOK.back_joint (fun x hx => triple _ (hn x hx))
        (ScriptOK.lifts_port.comp hi (Set.mapsTo_univ ..))
        (ScriptOK.lifts_t.comp hi (Set.mapsTo_univ ..))
        (FoundryLaw.lifts.comp hi (Set.mapsTo_univ ..))
        (spin_lifts.comp hi (Set.mapsTo_univ ..)) ha hp ?_ lock)
      (fun x hx => by rw [cell_eq (hn x hx)]; rfl)
    exact fun x hx => cell_eq (hn x hx) ▸ (hf x hx)
  perfect := perfect
  script := triple _
  run := run
  wind_zero := ite_eq_left rfl
  tilt_zero := ite_eq_left rfl
  beta_zero := ite_eq_left rfl
  wind hi := ite_eq_right hi
  tilt hi := ite_eq_right hi
  beta hi := ite_eq_right hi
  room := rfl
  slice := rfl
  timeCol i := by rw [stem]; rfl
  tiltCol i := by rw [stem]; rfl
  phCol i := by rw [stem]; rfl
  D := rfl
  W := rfl
  lam := funext fun i => (perfect base_mem_acres i).lam
  f := rfl
  t := rfl
  k := rfl
  ph := rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Anchor.links

end Anchor

/-! ## Traveling on the ordinary cells -/

@[expose] public section
open WGeo Mem Lock

variable [Request] [Design] [Block]

/-- Local blending variables: port, excursion parameter, mass.
Azimuth is kept separate. -/
def Blend := Port × K × K

namespace Blend

def mk (p : Port) (t m : K) : Blend := (p, t, m)
abbrev p (z : Blend) : Port := Prod.fst z
abbrev coords (z : Blend) : K × K := Prod.snd z
abbrev t (z : Blend) : K := z.coords.1
abbrev m (z : Blend) : K := z.coords.2

instance : Reps Blend ((ℝ × ℝ × ℝ × ℝ) × ℝ × ℝ) :=
  inferInstanceAs (Reps (Port × K × K) _)

structure Good (z : Blend) : Prop where
  admits : z.p.Admits
  edge : mon 257 ≤ 1 - z.p.c
  time : z.t ∈ Set.Icc 0 1
  mass : z.m ∈ pond

/-- Small motion at fixed port; note the extra stability near
the vertical. -/
structure Path (z : K → Blend) : Prop where
  good : ∀ x ∈ delta, (z x).Good
  port : ∀ x ∈ delta, (z x).p = (z 0).p
  arc : Arc (coords ∘ z)
  step : ∀ x ∈ delta, Price (c 36) ((z x).coords - (z 0).coords)
  ratio : ∀ x ∈ delta, ∃ u, ExactPrice 0 u ∧ (z x).t = (z 0).t * u

section

variable {X R : Type} [Reps X R] {w : X → Blend} {U : Set X}

theorem lifts_mk {p : X → Port} {t m} (hp : LiftsOn p U) (ht : LiftsOn t U) (hm : LiftsOn m U) :
    LiftsOn (fun x => mk (p x) (t x) (m x)) U :=
  hp.pair (ht.pair hm)

theorem lifts_p (h : LiftsOn w U) : LiftsOn (fun x => (w x).p) U := h.fst

theorem lifts_t (h : LiftsOn w U) : LiftsOn (fun x => (w x).t) U := h.snd.fst

theorem lifts_m (h : LiftsOn w U) : LiftsOn (fun x => (w x).m) U := h.snd.snd

end

variable {z : Blend}

theorem Good.road (h : Good z) : z.t ∈ Mem.road :=
  ⟨le_trans (by norm_num) h.time.1, le_trans h.time.2 (by norm_num)⟩

/-- Even the most vertical port has room at its endpoint. -/
theorem Good.rise (h : Good z) :
    0 < z.p.rise ∧ Price 0 z.p.rise ∧ Low 257 z.p.rise := by
  have hc : 0 ≤ z.p.c := h.admits.pitch.elim
    (fun a => le_trans (by norm_num) a.2.1) (fun a => (mon_pos _).le.trans a.2.1)
  have hd : z.p.c < 1 := sub_pos.mp ((mon_pos _).trans_le h.edge)
  have hp : 0 ≤ z.p.rise := K.sqrt_nonneg _
  have he : z.p.rise^2 = 1 - z.p.c^2 := K.sq_sqrt (by nlinarith)
  have hb : z.p.rise ≤ 1 := by nlinarith
  have ha : mon 257 ≤ z.p.rise := h.edge.trans (by nlinarith)
  refine ⟨(mon_pos _).trans_le ha, Price.one.of_le hp hb, ?_⟩
  apply (ExactPrice.mon _).low.of_abs_le
  rwa [abs_of_pos (mon_pos _), abs_of_nonneg hp]

variable [Loom] [Palette]

def draw (z : Blend) (α : K) : Dye := Palette.go z.p z.t z.m α

abbrev s (z : Blend) : K := (z.draw 0).s

variable [Through] [Book] [Prime] [paint : PaletteOK]
include paint

namespace Good
variable (h : Good z)
include h

theorem run (α) : (z.draw α).Run Prime.stem.W z.p z.m α :=
  PaletteOK.run h.admits h.road h.mass α

theorem perfect (α) {r} (hr : r ∈ acres) : (z.draw α).stem.Perfect false r :=
  (h.run α).perfect ((Anchor.port_width h.admits).mono hr.1) hr.2

theorem turn (α θ) : z.draw (α+θ) = (z.draw α).turn θ :=
  PaletteOK.turn h.admits h.road h.mass α θ

theorem turn_from (α) : z.draw α = (z.draw 0).turn α := by
  simpa only [zero_add] using h.turn 0 α

theorem s_draw (α) : (z.draw α).s = z.s := by rw [h.turn_from]; rfl

theorem taper : ∃ a, 0 < a ∧ ExactPrice 0 a ∧ z.s = z.t * (a * z.p.rise) :=
  let ⟨a, ha, hb, e⟩ := PaletteOK.taper h.admits h.road h.mass 0
  ⟨a, ha, hb, e.trans (by ring)⟩

theorem ratio : ∃ a, 0 < a ∧ Price 0 a ∧ Low 257 a ∧ z.s = z.t * a := by
  obtain ⟨a, ha, hb, e⟩ := h.taper
  obtain ⟨p, u, l⟩ := h.rise
  exact ⟨_, mul_pos ha p, by simpa using hb.price.mul u, by simpa using hb.low.mul l, e⟩

theorem tilt_range : z.s ∈ Set.Icc 0 1 := by
  constructor
  · obtain ⟨a, apos, _, _, e⟩ := h.ratio
    rw [e]
    exact mul_nonneg h.time.1 apos.le
  unfold Blend.s
  nlinarith only [(h.run 0).circle]

theorem wind {z' : Blend} (h' : Good z') (e : z.p = z'.p) (α β) :
    (z.draw α).wind = (z'.draw β).wind := by
  unfold draw
  rw [← e]
  exact PaletteOK.wind h.admits h.road h'.road h.mass h'.mass _ _

theorem lip {z' : Blend} (h' : Good z') (e : z.p = z'.p)
    {r} (d : Price r (z.coords-z'.coords)) (α) :
    Price (r - c 33) ((z.draw α).chart - (z'.draw α).chart) := by
  unfold draw
  rw [← e]
  exact PaletteOK.lip h.admits h.road h'.road h.mass h'.mass
    ⟨d.1, d.2, by rw [sub_self]; exact .zero⟩

theorem sharp [CellarTheory] (α lock) {r} (hr : r ∈ acres) :
    (z.draw α).stem.Sharp false false lock r z.s (z.draw α).wind := by
  let w := Blend.mk z.p 0 z.m
  have hw : w.Good := ⟨h.admits, h.edge, ⟨le_rfl, zero_le_one⟩, h.mass⟩
  refine CellarTheory.sharp (h.perfect α hr) (hw.perfect α hr) ?_ ?_ le_rfl (Bool.le_true _)
  · rw [h.wind hw rfl α α]
    exact PaletteOK.pole h.admits h.mass α
  obtain ⟨x, hx, e⟩ := PaletteOK.tip h.admits h.road h.mass α
  rw [← h.s_draw α]
  exact ⟨_, hx.2.2.1, congrArg (fun v => v.2.2.1) e⟩

end Good

namespace Path

variable {w : K → Blend} (h : Path w) {x : K}
include h

omit paint [Loom] [Palette] [Through] [Book] [Prime] in
theorem zero : (w 0).Good := h.good 0 zero_mem_delta

theorem draw_arc (α) : Arc (fun x => (w x).draw α) :=
  have a := PaletteOK.arc h.zero.admits
    (fun x hx => ⟨(h.good x hx).road, (h.good x hx).mass⟩)
    h.arc.fst h.arc.snd (.const α)
    (fun x hx =>
      let d := (h.step x hx).mono (show (c 32 : ℝ) ≤ c 36 by price [])
      ⟨d.1, d.2, by rw [sub_self]; exact .zero⟩)
  a.congr fun x hx => by simp only [draw, h.port x hx]

theorem draw_step (α) (hx : x ∈ delta) :
    Price (c 35) (((w x).draw α).stem.chart-((w 0).draw α).stem.chart) :=
  let d := (h.good x hx).lip h.zero (h.port x hx) (h.step x hx) α
  d.2.2.1.mono (by price [])

theorem tilt (hx : x ∈ delta) :
    ∃ u, ExactPrice 0 u ∧ (w x).s = (w 0).s * u := by
  obtain ⟨a, _, ha, e⟩ := (h.good x hx).taper
  obtain ⟨b, bpos, hb, e'⟩ := h.zero.taper
  obtain ⟨u, hu, t⟩ := h.ratio x hx
  refine ⟨u*a/b, by simpa using (hu.mul ha).div hb, ?_⟩
  rw [e, e', t, h.port x hx]
  field_simp

end Path

theorem joint {X R : Type} [Reps X R] {w : X → Blend} {α : X → K} {U : Set X}
    (hw : LiftsOn w U) (hα : LiftsOn α U) (h : ∀ x ∈ U, (w x).Good) :
    Dye.Joint (fun x => (w x).draw (α x)) U :=
  PaletteOK.joint (fun x hx => ⟨(h x hx).admits, (h x hx).road, (h x hx).mass⟩)
    (lifts_p hw) (lifts_t hw) (lifts_m hw) hα

end Blend

/-! ## Active halo -/

open Motif Script
variable [Loom] [Script]

namespace Site

/-- In the active part of an excursion. -/
def Awake (i : Site) : Prop := t i ≠ 0

/-- In one sector. -/
structure Next (i j : Site) : Prop where
  ne : j ≠ 0
  lo : lo j = lo i
  hi : hi j = hi i
  scale : scale j = scale i
  port : port j = port i
  room : room j = room i
  chan : chan j = chan i
  node : node j = node i
  copy : copy j = copy i

namespace Awake

variable {i : Site} [ScriptOK] (h : Awake i)
include h

theorem ne : i ≠ 0 := by
  rintro rfl
  exact h (ScriptOK.home _ (Or.inl (mon_pos _).le)).2

theorem depth : mon (-0.7 * Jj) ≤ inset i := by
  have hs := ScriptOK.scale_large i h.ne
  have hi : scale i < inset i := by
    by_contra! g
    exact h (K.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((div_le_one ((mon_pos _).trans_le hs)).mpr g)))
  exact le_trans (mon_strictAnti.antitone (by price [])) (hs.trans hi.le)

theorem next {j : Site} (d : High (-(0.45 * Jj)) ((j : K) - i)) : Next i j := by
  have hj := d.abs_lt (ExactPrice.mon _).low
  have hd := h.depth
  rw [abs_of_pos (mon_pos _), abs_lt] at hj
  rw [inset, le_min_iff, run] at hd
  have b : mon (-(0.45 * Jj)) ≤ mon (-0.7 * Jj) := mon_strictAnti.antitone (by price [])
  have l : lo i ≤ (j : K) := by linarith
  have g : (j : K) ≤ hi i := by linarith
  obtain ⟨a, b, c, d, e, f, g, k⟩ := ScriptOK.sector_fixed i j h.ne l g
  refine ⟨?_, a, b, c, d, e, f, g, k⟩
  rintro rfl
  exact (ScriptOK.sector i h.ne).1.not_ge l

variable [GridLaw]

theorem far :
    mon (-Jj + c 69) ≤ (i : K) ∧ (i : K) + mon (-Jj + c 69) ≤ Loom.N :=
  let f := GridLaw.active_far h
  ⟨f.1, (le_sub_iff_add_le').mp f.2⟩

theorem step {n} (hn : IntK n) (d : High (-(0.45 * Jj)) n) :
    ((i.offset n : Site) : K) = i + n :=
  Site.offset_coe_high h.far.1 h.far.2 hn (d.mono (by price []))

theorem neighbor {n} (hn : IntK n) (d : High (-(0.45 * Jj)) n) :
    Next i (i.offset n) :=
  h.next (by rwa [h.step hn d, add_sub_cancel_left])

end Awake

omit [Script] in
private theorem cool [ArcTheory] {f : Site → K} {i : Site} {p q : ℝ} {g : K → K} {P : K → Prop}
    (h : PlaySamples q (fun n => f (i.offset n)) g) (ha : Arc g) (hp : p ≤ q)
    (hb : ∀ x ∈ delta, Price 0 (g x))
    (hg : ∀ x ∈ delta, P (g x)) :
    ∃ u, PlaySamples p (fun n => f (i.offset n)) u ∧ Arc u ∧ u 0 = f i ∧
      ∀ x ∈ delta, Price (q - p) (u x - f i) ∧ P (u x) := by
  let r := q-p
  let z := fun x => mon r * x
  have high {x} (hx : x ∈ delta) : High r (z x) := by
    simpa using (Price.mon r).mul_high (show High 0 _ from hx)
  have s : Set.MapsTo z delta delta := fun _ hx => (high hx).mono (sub_nonneg.mpr hp)
  have e : g 0 = f i := by simpa using h 0 .zero .zero
  refine ⟨fun x => g (z x), ?_, ha.comp (.mul (.const _) .id) s,
    by simpa [z], fun x hx => ⟨?_, hg _ (s hx)⟩⟩
  · intro n hn hh
    simp only [z, r, ← mul_assoc, ← mon_add, sub_add_cancel]
    exact h _ hn (hh.mono (neg_le_neg hp))
  · simpa [e] using
      ha.price_sub hb (s hx) zero_mem_delta (by simpa using (high hx).price : Price r _)

variable [Foundry]

open Lock.Foundry

def blend (i : Site) : Blend := Blend.mk (port i) (t i) (mass i)

/-- A realization on the analytic clock. -/
structure Tape (p : ℝ) (i : Site) (z : K → Blend) : Prop extends Blend.Path z where
  start : z 0 = i.blend
  read : PlaySamples p (fun n => (i.offset n).blend) z
  tight : ∀ x ∈ delta, |(z x).m - 1| ≤ Vapor.light / 4

variable [Book] [Prime] [Palette] [Vapor] [Ice] [found : FoundryLaw]
include found

theorem margins : Vapor.Margins mass where
  lifts := FoundryLaw.lifts
  primary := by rw [FoundryLaw.zero, sub_self, abs_zero]; linarith only [Vapor.light_pos]
  ordinary i hi := (FoundryLaw.bound i hi).trans (by linarith only [Vapor.light_pos])

variable [ScriptOK]

theorem blend_lifts : Lifts Site.blend :=
  Blend.lifts_mk ScriptOK.lifts_port ScriptOK.lifts_t FoundryLaw.lifts

theorem blend_good {i : Site} (hi : i ≠ 0) : i.blend.Good :=
  ⟨ScriptOK.port_admits i, ScriptOK.port_edge i,
   ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩,
   Anchor.pond_of (margins.ordinary i hi)⟩

theorem Awake.tape [GridLaw] [ArcTheory] [PlayLaw] {p} {i : Site} (h : i.Awake)
    (hp : p ≤ 0.45 * Jj) :
    ∃ z, Tape p i z := by
  obtain ⟨g, ha, hs, hg, hr⟩ := GridLaw.plays_t i
  obtain ⟨u, us, ua, u0, ub⟩ := cool hs ha (hp.trans (by price []))
    (fun x _ => Price.one.of_le (hg x).1 (hg x).2)
    (P := fun v => v ∈ Set.Icc 0 1 ∧ ∃ w, Price (0.009 * Jj) w ∧ v = t i * (1+w))
    (fun x hx => ⟨hg x, hr x hx⟩)
  have m := FoundryLaw.plays i h.ne h.depth
  obtain ⟨v, vs, va, v0, vb⟩ := cool m.samples m.arc (hp.trans (by price []))
    (fun _ hx => m.price (by price []) (fun _ _ _ => (margins.toWeights.price _).price) hx)
    (P := fun _ => True) (by simp)
  have tight (x) (hx : x ∈ delta) : |v x - 1| ≤ Vapor.light / 4 := by
    have a := Anchor.tenth ((vb x hx).1.high (by price [hp]))
    exact (abs_sub_le _ (mass i) _).trans
      ((add_le_add a (FoundryLaw.bound i h.ne)).trans (by linarith only [Vapor.light_pos]))
  refine ⟨fun x => Blend.mk (port i) (u x) (v x),
    { good := fun x hx => ⟨ScriptOK.port_admits i, ScriptOK.port_edge i, (ub x hx).2.1,
        Anchor.pond_of ((tight x hx).trans (by linarith only [Vapor.light_pos]))⟩
      port := fun _ _ => rfl
      arc := ua.pair va
      step := fun x hx => ?_
      ratio := fun x hx => ?_
      start := by rw [u0, v0]; rfl
      read := fun n hn hh => ?_
      tight := tight }⟩
  · rw [u0, v0]
    exact ⟨(ub x hx).1.mono (by price [hp]), (vb x hx).1.mono (by price [hp])⟩
  · obtain ⟨w, hw, e⟩ := (ub x hx).2.2
    rw [u0]
    exact ⟨_, ExactPrice.one.add (hw.high (by price [])), e⟩
  · beta_reduce
    rw [us n hn hh, vs n hn hh,
      ← (h.neighbor hn (hh.mono (neg_le_neg hp))).port]
    rfl

variable [Through] [Loft] [paint : PaletteOK] [links : LoftLinks] {i : Site}
include paint links

theorem tilt (hi : i ≠ 0) : Loft.tilt i = i.blend.s :=
  (LoftLinks.tilt hi).trans ((blend_good hi).s_draw i.spin)

theorem taper (i : Site) :
    ∃ a, 0 < a ∧ Price 0 a ∧ Low 257 a ∧ Loft.tilt i = t i * a := by
  rcases eq_or_ne i 0 with rfl | hi
  · refine ⟨1, zero_lt_one, .one, ExactPrice.one.low.mono (by norm_num), ?_⟩
    rw [LoftLinks.tilt_zero, (ScriptOK.home _ (Or.inl (mon_pos _).le)).2, zero_mul]
  rw [tilt hi]
  exact (blend_good hi).ratio

theorem awake : Awake i ↔ Loft.tilt i ≠ 0 := by
  obtain ⟨a, apos, _, _, e⟩ := taper i
  simp [Awake, e, apos.ne']

omit [Through] [Loft] paint links in
/-- Test an ordinary layout component for slowness. -/
theorem Awake.sample [PlayLaw] [GridLaw] [ArcTheory]
    (h : i.Awake) {p} (hp : p ≤ 0.45 * Jj)
    {Y : Type} [Arcs Y] {g : Site → Y} (f : Blend → Y)
    (he : ∀ j ≠ 0, g j = f j.blend)
    (ha : ∀ z, Blend.Path z → Arc (fun x => f (z x))) :
    PlaysAt p i g := by
  obtain ⟨z, hz⟩ := h.tape hp
  refine ⟨_, ha _ hz.toPath, fun n hn hh => ?_⟩
  beta_reduce
  rw [hz.read n hn hh, he _ (h.neighbor hn (hh.mono (neg_le_neg hp))).ne]

theorem slow [PlayLaw] [GridLaw] [ArcTheory]
    {Y : Type} [Arcs Y] {g : Site → Y} (f : Blend → Y)
    (he : ∀ j ≠ 0, g j = f j.blend)
    (ha : ∀ z, Blend.Path z → Arc (fun x => f (z x))) :
    Slow g :=
  fun _ hi => (awake.mpr hi).sample (by price []) f he ha

omit [Loft] links in
/-- Remove azimuth to recover the cell at zero spin. -/
theorem unspin (hi : i ≠ 0) :
    (Loft.dye i).turn (-i.spin) = i.blend.draw 0 := by
  simpa only [add_neg_cancel] using! ((blend_good hi).turn i.spin (-i.spin)).symm

theorem stem_unspin (hi : i ≠ 0) :
    (Loft.stem i).turn (Loft.wind i) (-i.spin) = (i.blend.draw 0).stem := by
  rw [LoftLinks.ordinary hi, LoftLinks.wind hi]
  exact congrArg Dye.stem (unspin hi)

theorem X_unturn (hi : i ≠ 0) :
    i.unturn (Loft.o.X i) = (i.blend.draw 0).stem.X :=
  congrArg (fun s : Stem => s.X) (stem_unspin hi)

theorem nu (hi : i ≠ 0) :
    Loft.o.nu i = (i.blend.draw 0).stem.nu :=
  congrArg (fun s : Stem => s.nu) (stem_unspin hi)

theorem wind (hi : i ≠ 0) :
    Loft.wind i = (i.blend.draw 0).wind :=
  by rw [← unspin hi]; exact LoftLinks.wind hi

theorem beta (hi : i ≠ 0) :
    Loft.beta i = (i.blend.draw 0).beta :=
  by rw [← unspin hi]; exact LoftLinks.beta hi

end Site

end

/-! ## Layout estimates -/

open WGeo Mem Lock Matrix

public theorem azimuth_neg [Zoom] (θ : K) : KS3.az (-θ) = (KS3.az θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← azimuth_add, neg_add_cancel, azimuth_zero])

public theorem azimuth_still [Zoom] (θ k : K) :
    KS3.rotate (KS3.az θ) *ᵥ (k • axisZ) = k • axisZ := by
  rw [KS3.az_mulVec]
  simp [axisZ]
  ext i
  fin_cases i <;> simp

public theorem still_comp [Zoom] {X : Type*} {f : KS2 → X} (h : KS2.Axial f) (θ : K) :
    f ∘ KS2.rotate (KS3.az θ)⁻¹ = f := by
  rw [← azimuth_neg]
  exact funext (h _)

variable [Request] [Design] [Block]

public theorem gasH_price (β : K) : Price 0 (gasH β) :=
  (Price.log _).sub exactPrice_const0.price

namespace Anchor

section
variable [Book] [Loom] [Prime] [Through] [PrimeLaws]

public theorem primary_pole : Prime.stem.Pole Pose.wind where
  axial θ := Bud.ext rfl rfl
    (by change KS3.rotate _ *ᵥ Prime.stem.w = _; rw [PrimeLaws.w, azimuth_still])
    (still_comp PrimeLaws.axial_W θ) rfl (PrimeLaws.axial θ)
  frm := ⟨0, by rw [PrimeLaws.can, azimuth_zero]; rfl⟩
  const _ φ := by rw [PrimeLaws.can]; rfl

end

public theorem primary_wind [Book] [Loom] [PoseTheory] :
    Price (-3) Pose.wind := by
  intro i
  by_cases hi : i ∈ Set.range Pose.clr
  · obtain ⟨e, rfl⟩ := hi
    rw [Pose.wind, PoseTheory.color_clr, ← PoseTheory.f_eq]
    exact ((PoseTheory.beta_price e).mul ((PoseTheory.f_price e).div
      ((ExactPrice.mon _).pow 2))).price.mono (by price [])
  · rw [Pose.wind, PoseTheory.color_off _ _ hi]
    exact .zero

variable [Loom]

public theorem as_bank {X : Bank} (h : Sheaf.Joint X Set.univ) : Bank.Lifts X :=
  h.mono (fun _ hx => ⟨trivial, hx⟩)

public theorem slow_zero [Loft] {E : Type} [Zero E] [Arcs E] :
    Slow (0 : Site → E) :=
  fun _ _ => Plays.const _

variable [Book] [Prime] [Palette] [Script] [Foundry]
variable [Loft] [Vapor] [Through] [linksOk : LoftLinks]
include linksOk

public theorem ready (i : Site) : (Loft.stem i).Ready (decide (i = 0)) baseTier :=
  (LoftLinks.perfect base_mem_acres i).toReady

theorem valid (i : Site) : (Loft.tray i).Valid (decide (i = 0)) (1 + a₁) :=
  { (ready i).deck.valid with fits := (ready i).full }

theorem βpos (i : Site) : 0 < Loft.beta i := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [LoftLinks.beta_zero]
    exact mon_pos _
  rw [LoftLinks.beta hi]
  exact (LoftLinks.run hi).beta_pos

theorem βprice : Price (-c 40) Loft.beta := by
  intro i
  rcases eq_or_ne i 0 with rfl | hi
  · rw [LoftLinks.beta_zero]
    exact (Price.mon _).mono (by price [])
  rw [LoftLinks.beta hi]
  exact (LoftLinks.run hi).beta.mono (by price [])

section
variable [PoseTheory]

theorem wind_even (i : Site) (j : Clr) : IntK (Loft.wind i j / 2) := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [LoftLinks.wind_zero]
    exact PoseTheory.wind_even j
  rw [LoftLinks.wind hi]
  exact (LoftLinks.run hi).wind j

theorem wind_price : Price (-c 40) Loft.wind := by
  intro i
  suffices Price (-3) (Loft.wind i) from this.mono (by price [])
  rcases eq_or_ne i 0 with rfl | hi
  · rw [LoftLinks.wind_zero]
    exact primary_wind
  rw [LoftLinks.wind hi]
  exact (LoftLinks.run hi).wind_price

end

section
variable [Ice] [found : FoundryLaw]
include found

theorem D_price : Price 0 Loft.o.D := by
  rw [LoftLinks.D]
  exact FoundryLaw.price_D

theorem layout_price : Price (-c 40) Loft.o := by
  have h (i : Site) : Price (-c 40) (Loft.stem i).toBud :=
    (ready i).price.1.mono (by price [])
  rw [Sh.price_iff, LoftLinks.lam, LoftLinks.f, LoftLinks.t, LoftLinks.k, LoftLinks.ph]
  exact ⟨fun i => Bud.eye_X.price (h i), .zero, fun i => Bud.eye_nu.price (h i),
    Bud.eye_W.price (h 0), .zero, D_price.mono (by price []), .zero, .zero, .zero⟩

end

theorem layout_fits [PrimeLaws] : Sh.Fits false baseTier Loft.o where
  X := ⟨fun i => (ready i).fits.X, as_bank LoftLinks.joint.bud.X⟩
  mobile i := (ready i).fits.lam
  W := by rw [LoftLinks.W]; exact PrimeLaws.even.weaken (by price [])
  axial := LoftLinks.W.symm ▸ PrimeLaws.axial_W
  lam := LoftLinks.joint.bud.lam
  nu := LoftLinks.joint.bud.nu
  f := by rw [LoftLinks.f]; exact LiftsOn.const _
  t := by rw [LoftLinks.t]; exact LiftsOn.const _
  k := by rw [LoftLinks.k]; exact LiftsOn.const _
  ph := by rw [LoftLinks.ph]; exact LiftsOn.const _

variable [CellarTheory]

public theorem exam (i : Site) : (Loft.stem i).Exam false baseTier :=
  CellarTheory.exam (ready i) (Bool.false_le _)

theorem col_joint :
    (∀ j k, Bank.Lifts (fun i => (Loft.stem i).geoCol j k)) ∧
    (∀ j, Bank.Lifts (fun i => (Loft.stem i).phCol j)) :=
  let ⟨g, h, _⟩ := CellarTheory.cols_joint (fun i _ => ⟨_, _, ready i⟩) LoftLinks.joint
  ⟨fun _ _ => as_bank (g ..), fun _ => as_bank (h _)⟩

theorem geo_fit (j k) :
    Bank.Fits Loft.tray false baseTier (fun i => (Loft.stem i).geoCol j k) :=
  ⟨fun i => (exam i).geoCol j k, col_joint.1 j k⟩

theorem geo_price (j k) : Price (-c 40) (fun i => (Loft.stem i).geoCol j k) :=
  fun i => ((exam i).price.1 j k).mono (by price [])

variable [Ice] [ScriptOK] [PrimeLaws] [found : FoundryLaw] [paint : PaletteOK]
include found paint

public theorem sharp {r ext lock} (hr : r ∈ acres) (i : Site)
    (he : ext ≤ decide (i = 0)) (hl : lock ≤ !decide (i = 0)) :
    (Loft.stem i).Sharp (decide (i = 0)) ext lock r (Loft.tilt i) (Loft.wind i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · have s := LoftLinks.perfect hr 0
    refine CellarTheory.sharp s s ?_ (by rw [sub_self]; exact .zero) he hl
    rw [LoftLinks.primary, LoftLinks.wind_zero]
    exact primary_pole
  rw [decide_eq_false hi] at he ⊢
  rw [LoftLinks.ordinary hi, Site.tilt hi, LoftLinks.wind hi, le_antisymm he (Bool.false_le _)]
  exact (Site.blend_good hi).sharp i.spin lock hr

public theorem crisp (i : Site) :
    (Loft.stem i).Sharp (decide (i = 0)) false false baseTier (Loft.tilt i) (Loft.wind i) :=
  sharp base_mem_acres i (Bool.false_le _) (Bool.false_le _)

variable [PlayLaw] [Motif.GridLaw] [ArcTheory]

theorem regular : Sh.Regular baseTier (-c 40) Loft.o where
  fits := layout_fits
  price := layout_price
  tip i θ := ((crisp i).tip.X θ).mono (by price [])
  tilt i := by rw [LoftLinks.k]; exact PriceTilt.zero
  vacant _ _ _ := by rw [LoftLinks.ph]; rfl
  primary := by rw [LoftLinks.f, LoftLinks.k]; exact ⟨rfl, rfl⟩
  spin := Site.slow (fun z => (z.draw 0).stem.X)
    (fun _ => Site.X_unturn) (fun _ h => Bud.eye_X.arc (h.draw_arc 0).2.2.1.1)
  nu := Site.slow (fun z => (z.draw 0).stem.nu)
    (fun _ => Site.nu) (fun _ h => Bud.eye_nu.arc (h.draw_arc 0).2.2.1.1)
  lam := by rw [LoftLinks.lam]; exact slow_zero
  f := by rw [LoftLinks.f]; exact slow_zero
  t := by rw [LoftLinks.t]; exact slow_zero
  k := by rw [LoftLinks.k]; exact slow_zero
  ph := by rw [LoftLinks.ph]; exact slow_zero

variable [PoseTheory]

public theorem laws : LoftLaws where
  regular := regular
  f := LoftLinks.f
  lam := LoftLinks.lam
  t := LoftLinks.t
  k := LoftLinks.k
  ph := LoftLinks.ph
  D := D_price
  mass_zero := by rw [LoftLinks.σ, FoundryLaw.zero]
  margins := by rw [LoftLinks.σ]; exact Site.margins
  valid := valid
  drop i := (ready i).deck.drop
  primary := (ready 0).deck.nosat (decide_eq_true rfl)
  tilt_zero := LoftLinks.tilt_zero
  tilt_range i := by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [LoftLinks.tilt_zero]; exact ⟨le_rfl, zero_le_one⟩
    rw [Site.tilt hi]
    exact (Site.blend_good hi).tilt_range
  tilt_lifts := lifts_patch_zero dye_joint.s (fun _ => LoftLinks.tilt)
  wind_even := wind_even
  wind_price := wind_price
  wind_lifts := lifts_patch_zero dye_joint.wind (fun _ => LoftLinks.wind)
  beta_zero := LoftLinks.beta_zero
  beta_pos := βpos
  beta_price := βprice
  beta_inv hi := by
    rw [LoftLinks.beta hi]
    exact (LoftLinks.run hi).beta_inv.mono (by price [])
  beta_lifts := lifts_patch_zero dye_joint.beta (fun _ => LoftLinks.beta)
  H_price _ := gasH_price _
  H_lifts :=
    have h (i) := (mul_pos (mon_pos Vv) (βpos i)).ne'
    have g : Lifts Loft.beta := lifts_patch_zero dye_joint.beta (fun _ => LoftLinks.beta)
    .sub (.log (.div (.const _) (.mul (.const _) g) (fun i _ => h i))
          (fun i _ => div_ne_zero two_ne_zero (h i))) (.const _)
  time_fits := by rw [funext LoftLinks.timeCol]; exact geo_fit _ _
  tilt_fits := by rw [funext LoftLinks.tiltCol]; exact geo_fit _ _
  ph_fits j := by
    rw [funext LoftLinks.phCol]
    exact ⟨fun i => (exam i).phCol j, col_joint.2 j⟩
  time_col := by rw [funext LoftLinks.timeCol]; exact geo_price _ _
  tilt_col := by rw [funext LoftLinks.tiltCol]; exact geo_price _ _
  ph_col i := by
    rw [LoftLinks.phCol]
    exact (exam i).price.2.1.mono (by price [])
  vacant _ _ h := by
    rw [LoftLinks.phCol, Stem.phCol, ite_eq_right]; exact fun t => t h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Anchor.laws

end Anchor

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
