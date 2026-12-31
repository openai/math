module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Health
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Progress
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailWorldTail
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.CodesAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Interface
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Eval
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Low-order locality

Panel for the exterior fields; working with the unconditional
health invariant. Interchanging worlds in low-tick assertions;
particularly `Track.Fits.runs`. See also `Locality` (track-level
API).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

open scoped Accelerate FastAdditive
set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped EvRW

variable {c : Source.Config} {j : Job c} {v : j.Venue} {s : Track j}
variable {K : Scale} {pin : Bool} {b : ℝ}

open Veil ER Rows Set Filter Topology
open Corner hiding Pt

/-! ### Exterior panel -/

namespace World

/-- An internal world satisfying unconditional regularity and rhythm. -/
structure Shape (v : j.Venue) (pin : Bool) (w : World j) : Prop where
  neat : Scroll.Neat v w.scroll
  rhythm : Scroll.Rhythm v pin w.scroll
  ink : (w 0).ink = j.ink
  inkOK : Book.OK w.ink
  smooth (z : Tick) : COn ⊤ (w z).ink j.base.D
  beat (z : Tick) : Rhythm j (pin && z.δ) (w z).ink
  fundamental : Fundamental v (w 0).phase
  echo (z : Tick) : Echoing j (pin && z.δ) (w z).fork

/-- Amp. vanishes even as ambient germ off rays in exterior. -/
def Dark (v : j.Venue) (a : ℝ) (w : World j) : Prop :=
  ∀ x ∈ v.exterior, x ∉ v.rays a → ∀ t : Tone, w.scroll.A t =ᶠ[𝓝 x] 0

namespace Healthy
variable {w : ℋ (World j)} (hw : Healthy v K pin b w)
include hw

lemma shape : Ev (Shape v pin w) := by
  have hs : Ev (∀ z, COn ⊤ (w z).ink j.base.D) :=
    Ev.forall_iff.mpr fun z => (hw.safe z).ink.smooth
  have hb : Ev (∀ z, Rhythm j (pin && z.δ) (w z).ink) :=
    Ev.forall_iff.mpr fun z => (hw.safe z).ink.beat
  have he : Ev (∀ z, Echoing j (pin && z.δ) (w z).fork) :=
    Ev.forall_iff.mpr fun z => (hw.safe z).echo
  evt [hw.neat, hw.rhythm, hw.ink, hw.ink_ok, hw.fundamental, hs, hb, he]
    with hn hr hi ho hf hs hb he
  exact ⟨hn, hr, hi, ho, hs, hb, hf, he⟩

lemma dark {a : ℝ} (ha : b < a) : Ev (Dark v a w) := by
  have h : Ev (∀ t : Tone, ∀ x ∈ v.exterior, x ∉ v.rays a → w.scroll.A t =ᶠ[𝓝 x] 0) :=
    Ev.forall_iff.mpr fun t => (hw.ampFine t).aim a ha
  exact h.mono fun h x hx hn t => h t x hx hn

end Healthy

/-- The panel of exterior fields. -/
def extPanel (w : World j) : Panel where
  g t := (w t.tick).chord.metric
  d t := (w t.tick).ink
  φ t := (w t.tick).phase
  a := w.scroll.A

/-- Inputs to the unit-scaled pencil on the exterior; `World.pen`
is `extSetup.pen`. -/
def extSetup (w : World j) : Panel.SetUp :=
  ⟨w.scroll.G, w.ink.P, w.scroll.phase.sheet, w.scroll.amp⟩

namespace Shape
variable {w : World j} (hw : Shape v pin w) {x : Pt} (hx : x ∈ v.exterior)
include hw

lemma opp (t : Tone) : w.scroll.A t.opp = star (w.scroll.A t) :=
  funext fun y => funext fun l => congrFun (hw.neat.reality l t) y

include hx

lemma actual (z : Tick) : w.extPanel.Actual x z :=
  ⟨⟨fun _ _ => hw.neat.smetric _ _ hx.1,
     fun _ _ => hw.smooth _ _ hx.1.1, fun _ _ => hw.neat.sphase _ _ hx,
     fun _ _ => hw.neat.samp _ _ hx⟩,
    fun t _ _ => .eq (hw.opp t)⟩

lemma compiles (z : Tick) : w.extPanel.Compiles w.extSetup x z := by
  refine ⟨(hw.actual hx z).toSmooth, fun _ _ _ => .rfl, fun _ _ _ => .rfl, fun _ _ => .rfl, ?_⟩
  intro t _ l
  split
  · exact Eventually.of_forall (congrFun (hw.neat.mean l t ‹_›))
  · exact EventuallyEq.rfl

lemma wave_c (t : Tone) (l : IdS) :
    coef t (w.pen.wave l) x = w.extPanel.wave t x l :=
  congrFun ((hw.compiles hx _).wave le_rfl).eq_of_nhds l

lemma eik_c (t : Tone) : coef t w.pen.eik x = w.extPanel.eik t x :=
  ((hw.compiles hx _).eik le_rfl).eq_of_nhds

omit hx

lemma wave (t : Tone) :
    Wave v w t ↔ ∀ x ∈ v.exterior, w.extPanel.wave t x = 0 :=
  ⟨fun h _ hx => funext fun l => (hw.wave_c hx _ l).symm.trans (h l hx),
   fun h l _ hx => (hw.wave_c hx _ _).trans (congrFun (h _ hx) l)⟩

lemma eik (t : Tone) :
    Eik v w t ↔ ∀ x ∈ v.optics, w.extPanel.eik t x = 0 :=
  ⟨fun h _ hx => (hw.eik_c hx.1 _).symm.trans (h hx),
   fun h _ hx => (hw.eik_c hx.1 _).trans (h _ hx)⟩

end Shape

end World

/-! ### Corner predicates and synchronization -/

section
variable {h : Hub} {p q r : ℋ Coil} {z : Tick} {t : Tone} {l : Strand}

lemma strand_refl : Coil.Agrees h p p l t := Ev.all fun _ => rfl

lemma strand_symm (H : Coil.Agrees h p q l t) : Coil.Agrees h q p l t :=
  H.mono fun H => H.symm

lemma strand_trans (H : Coil.Agrees h p q l t) (H' : Coil.Agrees h q r l t) :
    Coil.Agrees h p r l t := by
  evt [H, H']; exact H.trans H'

lemma starts_replace {T : ℋ Tip} (hc : Coil.Starts h p z T)
    (he : ∀ s i, i.tick ≤ z → Coil.Agrees h p q s i) :
    Coil.Starts h q z T := by
  refine ⟨fun s i hi => strand_trans (strand_symm (he s i hi.le)) (hc.lower s i hi),
    fun s hs i hi => strand_trans (strand_symm (he s i hi.le)) (hc.quiet s hs i hi), ?_⟩
  intro l i hi
  have H := he (.front .outer (.amp l)) i hi.le
  have hw := hc.wave l i hi
  evt [H, hw]
  exact fun x hx => (H hx).symm.trans (hw x hx)

lemma works_mono (hc : Coil.Works h K p z) {u : Tick} (hu : u ≤ z) :
    Coil.Works h K p u :=
  hc.mono (fun _ h => le_trans h hu) (fun _ h => le_trans h hu)

/-- Relax inner solve to through *strictly* lower ticks (so the
node is open), keeping outer through this tick. -/
lemma works_open (hc : Coil.Works h K p z) : Coil.Open h K p z :=
  hc.mono Subset.rfl (fun x => le_of_lt (a := x) (b := z))

lemma open_works (hc : Coil.Open h K p z) {u : Tick} (hu : u < z) :
    Coil.Works h K p u :=
  hc.mono (fun _ h => le_trans h hu.le) (fun _ h => lt_of_le_of_lt h hu)

end

namespace World

section
variable {w d : World j} {t : Tone}

lemma coef_phase (w : World j) (t : Tone) :
    coef t w.scroll.phase.sheet = if t.k = 0 then fun x => ((w t.tick).phase x : ℂ) else 0 :=
  rfl

lemma AmpSync.transfer (h : AmpSync v w t)
    (ha : d.scroll.A t = w.scroll.A t)
    (he : ∀ i n l, EqOn (coef t ((w.coil i n).amp .outer l))
      (coef t ((d.coil i n).amp .outer l)) (v.hub i 0).punct) :
    AmpSync v d t := by
  intro i n l x hx
  rw [coef_amp, ha, ← coef_amp, h i n l hx]
  exact congrArg (_ • ·) (he i n l hx.2.2)

lemma PhaseSync.transfer (h : PhaseSync v w t)
    (ha : (d t.tick).phase = (w t.tick).phase)
    (he : ∀ i n B, EqOn (coef t ((w.coil i n).chi .outer B))
      (coef t ((d.coil i n).chi .outer B)) (v.hub i 0).punct) :
    PhaseSync v d t := by
  intro i n x hx
  rw [coef_phase, ha, ← coef_phase, h i n hx]
  simp only [Coil.labΦ, Coil.choice, coef_mk, Coil.coef_mix,
    he i n _ hx.1.2.2]

lemma sync_congr (h : Sync v w t) (he : w t.tick = d t.tick) : Sync v d t := by
  refine ⟨h.1.transfer (by rw [A_eq, A_eq, he]) ?_, h.2.transfer (by rw [he]) ?_⟩
  · exact fun _ _ _ _ _ => congrFun (coil_congr he _ _ _) _
  · exact fun _ _ _ _ _ => congrFun (coil_congr he _ _ _) _

lemma sync_zero (he : w t.tick = 0) (ht : t ≠ 0) : Sync v w t := by
  constructor
  · intro i n l x hx
    simp only [Coil.labA, Coil.amp, coef_mk, coil_front, coef_amp, A_eq, he]
    exact (smul_zero _).symm
  · intro i n x hx
    simp only [Coil.labΦ, Coil.choice, coef_mk, Coil.coef_mix, Coil.chi,
      coil_zero he, coef_phase, he, ite_eq_right ht, Pi.zero_apply, smul_zero, add_zero]
    split; exact Complex.ofReal_zero; rfl

end

section
variable {h : Hub} {p q : ℋ Coil} {t : ℋ Tone}

lemma slim_replace (hp : Coil.Slim h K p t)
    (he : ∀ s, Ev (coef t (q s) = coef t (p s)))
    (ho : ∀ s, Ev (coef t.opp (q s) = coef t.opp (p s))) :
    Coil.Slim h K q t := by
  refine hp.mul_const (Gauge.Dom.const 1) ?_ ?_
  · simpa only [one_smul] using he
  · simpa only [star_one, one_smul] using ho

lemma far_replace (hp : Far h K p t) (he : ∀ s, Ev (coef t (q s) = coef t (p s))) :
    Far h K q t := by
  intro l d hd x hx
  evrw [he (.front .outer l)]
  exact hp l d hd x hx

lemma far_zero (he : ∀ s, Ev (coef t (q s) = 0)) : Far h K q t := by
  intro l d hd x hx
  evrw [he (.front .outer l)]
  exact Gauge.Sym.zero

end

variable {w d : ℋ (World j)} {e : Tick} {u : ℋ (Harp j)}

lemma Lite.replace {t : ℋ Tone} (h : Lite v K b w t)
    (he : Ev (w t.tick = d t.tick)) : Lite v K b d t := by
  have hc (i) (n : ℋ ℤ) (s) : Ev (coef t (d.coil i n s) = coef t (w.coil i n s)) :=
    he.mono fun he => coil_congr he.symm _ _ _
  refine ⟨?_, fun i n => slim_replace (h.slim i n) (hc i n) ?_,
    fun i n => far_replace (h.far i n) (hc i n)⟩
  · evt [h.sync, he] with hs he; exact sync_congr hs he
  · exact fun s => he.mono fun he => coil_congr (by rw [Tone.tick_opp, he]) i n s

lemma Lite.zero {t : ℋ Tone} (hn : Ev (t ≠ 0)) (he : Ev (w t.tick = 0)) :
    Lite v K b w t := by
  refine Lite.replace (w := 0) ?_ (he.mono fun h => h.symm)
  have hz (i) (n : ℋ ℤ) : Ev ((0 : World j).coil i n = 0) :=
    Ev.all (funext fun l => Rows.ext fun _ => coil_zero rfl _ _ l)
  refine ⟨hn.mono (sync_zero rfl), fun i n => ?_, fun i n => ?_⟩
  · evrw [hz i n]; exact Coil.slim_zero ..
  · exact far_zero (fun _ => Ev.all (coil_zero rfl _ _ _))

lemma coil_agrees {t : Tone} (he : Ev (w t.tick = d t.tick))
    (h : Hub) (i) (n : ℋ ℤ) (l) :
    Coil.Agrees h (w.coil i n) (d.coil i n) l t :=
  he.mono fun he => by rw [coil_congr he]; intro x hx; rfl

lemma Opening.replace (h : Opening v K b e u w)
    (he : Agrees e w d) : Opening v K b e u d where
  quiet z hz hne := by evrw [← he z hz]; exact h.quiet z hz hne
  mute t ht := by
    evt [he t.tick ht.le, h.mute t ht] with he h
    rw [A_eq, ← he]; exact h
  enters t ht i n := by
    evt [he t.tick ht.le, h.enters t ht i n] with he h
    rw [A_eq, ← he]; exact h
  tip := h.tip
  starts i n := starts_replace (h.starts i n) fun _ _ ht => coil_agrees (he _ ht) _ i n _

lemma Halt.replace (h : Halt v b w)
    (he : Ev (w ⟨2, false⟩ = d ⟨2, false⟩)) : Halt v b d := by
  intro i n t ht l
  evt [he, h i n t ht l] with he h
  intro x hx
  exact (congrFun (coil_congr (by rw [ht]; exact he.symm) i n _) x).trans (h x hx)

end World

section
variable [c.Ready]

lemma Scene.hub (h : Scene v) (hb : b ∈ Ico 0 (j.w/8)) (i) :
    (v.hub i b).Good :=
  h.sound.hub_good h.ground.deck ⟨hb.1, by linarith only [hb.1, hb.2]⟩ i

lemma Track.Fits.hub (hf : s.Fits) (i) : (s.v.hub i s.b).Good :=
  hf.toScene.hub hf.width i

omit [c.Ready] in
lemma World.far_of_outer {h : Hub} {p : ℋ Coil} {t : Tone} (hh : h.Good)
    (hp : Coil.OuterGood h K p t) : Far h K p t := by
  intro l d hd x hx
  exact ((hp.ph l).away hh hd).1 x
    (hx.mono fun hx => ⟨⟨hx.1, lt_of_lt_of_le hd hx.2⟩, hx.2⟩)

namespace World
variable {w d : ℋ (World j)} {e : Tick} {u : ℋ (Harp j)} {r : ℋ Target}

lemma Runs.toLite (hs : Scene v) (hb : b ∈ Ico 0 (j.w/8)) {t : Tone}
    (h : Runs v K b e u r w t.tick) : Lite v K b w t :=
  ⟨h.sync _ rfl, fun i n => (h.works i n).slim (hs.hub hb i) t (le_refl t.tick),
    fun i n => far_of_outer (hs.hub hb i) ((h.works i n).outer _ (le_refl t.tick))⟩

lemma Runs.retarget (hg : Ground j) (hv : v.Sound)
    (hr : Admissible j K r) (hw : Healthy v K pin b w)
    {z : Tick} (hz : z.δ = false ∨ z.n < 4)
    (h : Runs v K b e u Target.zero w z) : Runs v K b e u r w z :=
  { h with
    reads := by
      evt [h.reads, hw.neat, hr.smooth] with h hw hr
      exact h.trans (hw.codes_target hg hv hr hz).symm }

end World
end

/-! ### Locality of exterior equations -/

namespace World

/-- Through a tick, equality internally. -/
def Same (z : Tick) (w d : World j) : Prop := ∀ t ≤ z, w t = d t

variable {z : Tick}

lemma Agrees.same {w d : ℋ (World j)} (h : Agrees z w d) : Ev (Same z w d) :=
  ev_ticks_le h

section

/-- Equality for the exterior panel at a tick. -/
structure Parallel (w d : World j) (z : Tick) : Prop where
  chord : (w z).chord = (d z).chord
  ink : (w z).ink = (d z).ink
  phase : (w z).phase = (d z).phase
  notes : (w z).notes = (d z).notes

/-- Equality of inputs for the port assignment through a tick. -/
structure ReadSame (z : Tick) (w d : World j) : Prop where
  chord (t : Tick) (_ : t ≤ z) : (w t).chord = (d t).chord
  phase (t : Tick) (_ : t ≤ z) (_ : t.n + 4 ≤ z.n) :
    (w t).phase = (d t).phase
  notes (t : Tick) (_ : t ≤ z) (_ : t.n + 4 ≤ z.n) :
    (w t).notes = (d t).notes

variable {w d : World j} {t : Tone}

lemma Parallel.of_eq (h : w z = d z) : Parallel w d z :=
  ⟨by rw [h], by rw [h], by rw [h], by rw [h]⟩

lemma Parallel.jet (h : Parallel w d t.tick) (x : Pt) :
    w.extPanel.jet x t = d.extPanel.jet x t :=
  Panel.jet_congr (fun _ => .eq (congrArg Chord.metric h.chord)) (fun _ => congrFun h.ink x)
    (fun _ => .eq h.phase) (fun _ => .eq (congrFun h.notes _))

lemma Same.read (h : Same z w d) : ReadSame z w d :=
  ⟨fun _ ht => congrArg Leaf.chord (h _ ht),
   fun _ ht _ => congrArg Leaf.phase (h _ ht), fun _ ht _ => congrArg Leaf.notes (h _ ht)⟩

variable (hw : Shape v pin w) (hd : Shape v pin d)
include hw hd

lemma Wave.replace (h : Wave v w t)
    (he : ∀ t' ≤ t.tick, Parallel w d t') : Wave v d t :=
  (hd.wave t).mpr fun _ hx =>
    (Panel.wave_congr fun _ hi => (he _ hi).jet _).symm.trans ((hw.wave t).mp h _ hx)

lemma Eik.replace (h : Eik v w t)
    (hg : ∀ z ≤ t.tick, (w z).chord = (d z).chord)
    (hp : ∀ z ≤ t.tick, (w z).phase = (d z).phase) : Eik v d t := by
  refine (hd.eik t).mpr fun x hx => ?_
  rw [← Panel.eik_local (P := w.extPanel) (Q := d.extPanel)
    (fun _ hi _ => .eq (congrArg Chord.metric (hg _ hi))) (fun _ hi _ => .eq (hp _ hi))]
  exact (hw.eik t).mp h _ hx

variable [c.Ready] (hs : Scene v) {r : Target} (hr : COn ⊤ r.fields univ)
include hs hr

lemma ReadSame.codes (h : ReadSame z w d) :
    w.scroll.codes j r z = d.scroll.codes j r z := by
  refine hw.neat.codes_congr hs.ground hs.sound hd.neat hr z
    (fun _ ht => congrArg Chord.slots (h.chord _ ht))
    (fun _ ht x _ => congrFun (congrArg Chord.metric (h.chord _ ht)) x)
    (fun _ ht ht' x _ => congrFun (h.phase _ ht ht') x)
    (fun _ ht ht' x _ => congrFun (congrFun (h.notes _ ht ht') _) x)

lemma Reads.replace (h : Reads r w z) (he : ReadSame z w d)
    (hi : (w z).ink = (d z).ink) : Reads r d z :=
  hi.symm.trans (h.trans (he.codes hw hd hs hr))

end
end World

namespace Track.Fits
open World

/-- The solution assertions at a tick depend only on data through
that tick. (On healthy worlds with valid job.) -/
lemma runs [c.Ready] {w d : ℋ (World j)} (hf : s.Fits) (hw : s.Healthy w) (hd : s.Healthy d)
    {z : Tick} (h : s.Runs w z) (he : Agrees z w d) : s.Runs d z := by
  have hc : ∀ t ≤ z, Ev ((d t).chord = (w t).chord) := fun _ ht =>
    (he _ ht).mono fun he => congrArg Leaf.chord he.symm
  constructor
  case reads =>
    evt [h.reads, hw.shape, hd.shape, hf.force.smooth, he.same] with h hw hd hr he
    exact h.replace hw hd hf.toScene hr he.read (congrArg Leaf.ink (he _ le_rfl))
  case dug => exact h.dug.congr hc
  case eik =>
    rintro t rfl
    evt [h.eik t rfl, hw.shape, hd.shape, he.same] with h hw hd he
    exact h.replace hw hd (fun _ ht => congrArg Leaf.chord (he _ ht))
      (fun _ ht => congrArg Leaf.phase (he _ ht))
  case wave =>
    rintro t rfl
    evt [h.wave t rfl, hw.shape, hd.shape, he.same] with h hw hd he
    exact h.replace hw hd (fun _ ht => .of_eq (he _ ht))
  case incident =>
    rintro t rfl
    refine (h.incident t rfl).congr hf.pos (fun _ ht => hc _ ht.le) ?_
    evt [he _ le_rfl] with he
    rw [A_eq, A_eq, he]
  case sync =>
    rintro t rfl
    evt [he _ le_rfl, h.sync t rfl] with he h
    exact sync_congr h he
  case works =>
    intro i n
    exact Coil.Works.congr (h.works i n) (hf.hub i) fun _ _ ht => coil_agrees (he _ ht) _ i n _

end Track.Fits

/-! ### Activation

Starting variations around a primal solution. -/

lemma Job.Venue.incAmp_zero {e : Tick} {u : ℋ (Harp j)} {b : ℋ (Logbook c)} {t : Tone}
    {f : ℋ (Pt → Ten ℂ)} (hf : Ev (f = 0)) (hg : Ev (j.lead e u b t = 0))
    (G : Gauge) (I : Set ℝ) : v.IncAmp G I e u b t f where
  all _ _ _ _ := by evrw [hf]; exact Gauge.Sym.zero
  error _ _ _ _ := by
    evrw [hf, hg]
    simp only [Pi.zero_apply, sub_zero]
    exact Gauge.Sym.zero

namespace World

lemma incident_zero {w : ℋ (World j)} {e : Tick} {u : ℋ (Harp j)} {t : Tone}
    (hf : Ev (w.scroll.A t = 0)) (hg : Ev (j.lead e u w.scroll.toLogbook t = 0)) :
    Incident v K e u w t := by
  refine ⟨Job.Venue.incAmp_zero hf hg _ _, ?_⟩
  evt [hf, hg]
  exact fun _ => Job.Venue.incAmp_zero (Ev.all hf) (Ev.all hg) _ _

variable {w : World j} (hq : w.primal = w)
include hq

lemma var_zero {z : Tick} (hz : z.δ = true) : w z = 0 :=
  (congrFun hq z).symm.trans (ite_eq_left hz)

lemma var_amp {t : Tone} (ht : t.δ = true) : w.scroll.A t = 0 :=
  congrArg (fun x => x.notes t.k) (var_zero hq (z := t.tick) ht)

lemma var_coil (i : j.Id) (n : ℤ) : (w.coil i n).primal = w.coil i n := by
  refine funext fun l => Rows.ext fun t => ?_
  simp only [Coil.primal, coef_mk]
  split; exact (coil_zero (var_zero hq ‹_›) ..).symm; rfl

omit hq in
lemma var_allowed : Panel.Allowed {t | t.δ = false} := by
  refine ⟨rfl, ?_⟩
  intro i j k hm hi hj
  rw [← hm.joint_eq]
  exact Bool.or_eq_false_iff.mpr ⟨hi, hj⟩

omit hq in
lemma jet_var_zero {t : Tone} (ht : t.δ = true) {P : Panel} (x : Pt)
    (hg : Panel.Match x (P.g t) 0) (hd : P.d t x = 0) (hp : Panel.Match x (P.φ t) 0)
    (ha : Panel.Match x (P.a t) 0) : P.jet x t = 0 := by
  have he : Panel.p t = 0 := ite_eq_right (by rintro rfl; contradiction)
  by_cases hm : t.k = 0
  · rw [Panel.jet_mean _ _ hm, Panel.mean, he,
      Panel.cold_congr (d' := 0) 0 hg hd hp, Panel.cold_zero]
    exact funext fun _ => map_zero _
  · exact Panel.jet_silence hm ha

lemma var_ext (hw : Shape v pin w) {t : Tone} (ht : t.δ = true) :
    Eik v w t ∧ Wave v w t ∧ Sync v w t := by
  have hm : t ∉ {s : Tone | s.δ = false} := by simp [ht]
  have h (x) (i : Tone) (_ : i.tick ≤ t.tick) (hi : i.δ ≠ false) : w.extPanel.jet x i = 0 := by
    have hi := Bool.eq_true_of_not_eq_false hi
    apply jet_var_zero hi
    · apply Panel.Match.eq
      exact congrArg (fun a => a.chord.metric) (var_zero hq (z := i.tick) hi)
    · exact congrArg (fun a => a.ink x) (var_zero hq (z := i.tick) hi)
    · exact .eq (congrArg Leaf.phase (var_zero hq (z := i.tick) hi))
    · exact .eq (var_amp hq hi)
  exact ⟨(hw.eik _).mpr fun x _ => var_allowed.eik (h x) hm,
    (hw.wave _).mpr fun x _ => var_allowed.wave (h x) hm,
    sync_zero (var_zero hq ht) (by rintro rfl; contradiction)⟩

end World

open World

/-- In a pin track with zero target, zero variations give a solution
at the variation tick above a solved primal tick. -/
lemma Track.Fits.promote [c.Ready] (hf : s.Fits) (hp : s.pin = true) (hr : Ev (s.r = Target.zero))
    {w : ℋ (World j)} (hw : s.Healthy w) (hq : Ev (w.primal = w))
    {n : ℕ} (h : s.Runs w ⟨n, false⟩) : s.Runs w ⟨n, true⟩ := by
  have hδ (t : Tone) (ht : t.tick = ⟨n, true⟩) : t.δ = true := congrArg Tick.δ ht
  have hc (t : Tick) (ht : t.δ = true) : Ev ((w t).chord = 0) := by
    evt [hq]
    rw [var_zero hq ht]; rfl
  have he (t : Tone) (ht : t.tick = ⟨n, true⟩) :
      Ev (Eik s.v w t ∧ Wave s.v w t ∧ Sync s.v w t) := by
    evt [hw.shape, hq] with hw hq
    exact var_ext hq hw (hδ _ ht)
  constructor
  case reads =>
    evt [hr, hq, hw.shape] with hr hq hw
    rw [Reads, hr, hw.neat.codes_zero_var hf.ground hf.sound ?_ rfl]
    · exact congrArg Leaf.ink (var_zero hq (z := ⟨n, true⟩) rfl)
    · rw [← scroll_primal, hq]
  case dug => exact hw.dug_var hf.ground rfl (fun t _ => hc t)
  case eik => exact fun t ht => (he t ht).mono (·.1)
  case wave => exact fun t ht => (he t ht).mono (·.2.1)
  case sync => exact fun t ht => (he t ht).mono (·.2.2)
  case incident =>
    intro t ht
    exact incident_zero (hq.mono fun hq => var_amp hq (hδ _ ht))
      (hw.lead_var hf.ground (by simpa [Track.pin] using hp) (hδ _ ht) (fun t _ => hc t))
  case works =>
    intro i k
    refine Coil.Works.congr (Coil.Works.primal_spec (h.works i k) (hf.hub i)) (hf.hub i) ?_
    intro l t ht
    evt [hq]; rw [var_coil hq]; intro x hx; rfl

lemma adm_zero (j : Job c) (K : Scale) : Admissible j K Target.zero :=
  ⟨Ev.all (fun _ _ => contDiffAt_const (c := 0)), fun _ => Gauge.Sym.zero,
   Ev.all (fun _ _ => rfl), 1, zero_lt_one, Ev.all (fun _ _ => rfl)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
