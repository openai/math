module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Conductor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Foundation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Panel residual bounds

Unit-scale estimates, as needed in the regular charts.
In particular: transport drivers for the focused recurrence are
smooth and have suitable time behavior on the exterior, boundary included.

In `Panel.Tame` we
have unit estimates even on the wave residual, using polynomiality.
See `Track.Fits.idle_f` and `idle_a` for the drivers. Later, in
`Panel.Tame.force`, the unit estimate even for mean force (after
dividing by the clearing factor), away from the cusp axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

open scoped Accelerate FastAdditive
set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Veil Gauge Rows Set Filter Topology

/-- Symbols to all (standard) orders with unit cost and weight. -/
abbrev UnitSym (G : Gauge) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (Pt → E)) (x : ℋ Pt) : Prop :=
  G.Sym ⊤ f x 1 1

variable {G : Gauge}

namespace UnitSym

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : ℋ Pt} {f : ℋ (Pt → E)}

lemma constant (a : E) : UnitSym G (fun _ => a) x := Sym.const (.const a)

lemma deriv (h : UnitSym G f x) (i : Fin 4) : UnitSym G (pd i f) x := by
  simpa using h.pd (l := ⊤) i le_top

lemma single {f : Pt → E} {x : Pt} : UnitSym G f x ↔ CAt ⊤ f x := by
  constructor
  · exact fun h => contDiffAt_infty.mpr (fun n => Ev.const_iff.mp (h.uc n le_top))
  · exact fun h => (CvJet.fixed h tendsto_const_nhds).sym.of_ordinary

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]

lemma product {a b : ℋ (Pt → R)} (ha : UnitSym G a x) (hb : UnitSym G b x) :
    UnitSym G (fun y => a y * b y) x := by simpa using ha.mul hb

lemma scale [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]
    {a : ℋ (Pt → R)} (ha : UnitSym G a x) (hf : UnitSym G f x) :
    UnitSym G (fun y => a y • f y) x := by simpa using ha.smul hf

end UnitSym

namespace Panel

variable {x : ℋ Pt} {z : Tick} {P : ℋ Panel}

/-- Panel fields through tick z satisfy unit estimates at x. -/
structure Tame (G : Gauge) (P : ℋ Panel) (x : ℋ Pt) (z : Tick) : Prop where
  g (t : Tone) (_ : t.tick ≤ z) : UnitSym G (P.g t) x
  d (t : Tone) (_ : t.tick ≤ z) : UnitSym G (P.d t) x
  φ (t : Tone) (_ : t.tick ≤ z) : UnitSym G (P.φ t) x
  a (t : Tone) (_ : t.tick ≤ z) : UnitSym G (P.a t) x

/-- Polynomial relation for the estimates on a field of series.
Only uses the family input of `PolyRel`. -/
private def energy (G : Gauge) (x : ℋ Pt) (z : Tick) :
    PolyRel (Cur × Pt) (Rows ℂ) ℂ where
  rel _ p _ := ∀ t : Tone, t.tick ≤ z → UnitSym G (fun [u : Cur] y => coef t (p (u, y))) x
  zero _ _ _ := .constant _
  rat _ _ _ := .constant _
  add ha hb t ht := (ha t ht).add (hb t ht)
  mul ha hb t ht := by
    simp only [coef_mul]
    refine Sym.sum _ ?_
    intro p hp
    have m := Tone.mem_splits.mp hp
    exact (ha _ (m.le_left.trans ht)).product (hb _ (m.le_right.trans ht))

namespace Tame
variable (h : Tame G P x z)
include h

lemma low (s : Slot) (t : Tone) (ht : t.tick ≤ z) :
    UnitSym G (fun y => P.mean y t s) x := by
  cases s with
  | port i => exact (h.d t ht).clm (.proj i)
  | G i => exact (h.g t ht).clm (.proj i)
  | G1 k i => exact ((h.g t ht).deriv k).clm (.proj i)
  | G2 k l i => exact (((h.g t ht).deriv l).deriv k).clm (.proj i)
  | q k => exact (h.φ t ht).deriv k
  | q1 k l => exact ((h.φ t ht).deriv l).deriv k
  | _ => simp only [mean, cold]; exact UnitSym.constant _

lemma high (s : Slot) (t : Tone) (ht : t.tick ≤ z) :
    UnitSym G (fun y => hot (P.a t) t.k y s) x := by
  have c := UnitSym.constant (G := G) (x := x) (Complex.I * t.k)
  cases s with
  | A i => exact (h.a t ht).clm (.proj i)
  | A1 k i => exact ((h.a t ht).deriv k).clm (.proj i)
  | A2 k l i => exact (((h.a t ht).deriv l).deriv k).clm (.proj i)
  | dot i => exact c.product ((h.a t ht).clm (.proj i))
  | dot1 k i => exact c.product (((h.a t ht).deriv k).clm (.proj i))
  | ddot i => exact c.product (c.product ((h.a t ht).clm (.proj i)))
  | _ => exact Sym.zero

lemma slot (s : Slot) (t : Tone) (ht : t.tick ≤ z) :
    UnitSym G (fun y => P.jet y t s) x := by
  simp only [jet]; split
  · exact (h.low s t ht).clm Complex.ofRealCLM
  · exact h.high s t ht

lemma wave {t : Tone} (ht : t.tick ≤ z) :
    UnitSym G (P.wave t) x :=
  Sym.pi fun l => Pencil.wave.polyrel (energy G x z)
    (fun p => (@P p.1).pen p.2) 0 h.slot l t ht

lemma eik {t : Tone} (ht : t.tick ≤ z) :
    UnitSym G (P.eik t) x :=
  Pencil.eik.polyrel (energy G x z) (fun p => (@P p.1).pen p.2) 0 h.slot t ht

end Tame

namespace Smooth
variable {x : Pt} {P : Panel} (h : Smooth P x z)
include h

lemma tame : Tame ordinary P x z :=
  ⟨fun _ ht => UnitSym.single.mpr (h.g _ ht),
    fun _ ht => UnitSym.single.mpr (h.d _ ht),
    fun _ ht => UnitSym.single.mpr (h.φ _ ht),
    fun _ ht => UnitSym.single.mpr (h.a _ ht)⟩

lemma wave {t : Tone} (ht : t.tick ≤ z) : CAt ⊤ (P.wave t) x :=
  UnitSym.single.mp (h.tame.wave ht)

lemma eik {t : Tone} (ht : t.tick ≤ z) : CAt ⊤ (P.eik t) x :=
  UnitSym.single.mp (h.tame.eik ht)

end Smooth

end Panel

/-! ### Deck scales -/

variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}

/-- Where depth (extended by one) is bounded below, so unit
derivative costs are affordable. Includes the case outside the
tail strip, without any further distance requirement. -/
def Plain (j : Job c) (x : ℋ Pt) : Prop := ∃ a : ℝ, 0 < a ∧ Ev (a ≤ j.ρ x)

namespace Plain
variable {x : ℋ Pt} (hp : Plain j x)
include hp

lemma weight (m : ℝ) : G.Dom (j.ρ x ^ m) 1 := by
  obtain ⟨a, ha, hp⟩ := hp
  have hx : Ev (j.ρ x ∈ Icc a (max j.D.tail 1)) := by
    evt [hp]
    refine ⟨hp, ?_⟩
    unfold Job.ρ; split
    · next h => exact h.1.trans (le_max_left ..)
    · exact le_max_right ..
  obtain ⟨b, hb, hc⟩ := exists_cv_mem isCompact_Icc hx
  exact (hc.post (continuousAt_id.rpow_const (.inl (ha.trans_le hb.1).ne'))).dom.of_ordinary

lemma cost (l : Fin 4) : G.Dom (j.cost x l) 1 := by
  simp_rw [j.cost_rpow]
  exact hp.weight _

end Plain

namespace World

variable {t : Tone} {b : ℝ} {pin : Bool}

namespace Healthy
variable {w : ℋ (World j)} (hw : Healthy v K pin b w)
include hw

lemma metric_unit [c.Ready] (hg : Ground j) {x : ℋ Pt} (hx : Ev (x ∈ j.arena))
    (hp : Plain j x) (t : Tone) :
    UnitSym K.g (w.extPanel.g t) x :=
  (smooth_metric_deck (j := j) hg.deck (hw.safe t.tick).chord.tame.now.metric
    (hx.mono fun h => ⟨h, trivial⟩)).cost hp.cost

section
variable {x : ℋ Pt} (hx : Ev (x ∈ v.exterior)) (hp : Plain j x)
include hx hp

lemma phase_unit (t : Tone) : UnitSym K.g (w.extPanel.φ t) x :=
  ((hw.safe t.tick).phase.bounds.now x (hx.mono fun h => ⟨h, trivial⟩)).cost hp.cost

lemma amp_unit (t : Tone) : UnitSym K.g (w.extPanel.a t) x :=
  (((hw.ampFine t).bounds.now x (hx.mono fun h => ⟨h, trivial⟩)).cost hp.cost).mono (hp.weight j.m)

lemma tame [c.Ready] (hg : Ground j) (z : Tick) :
    Panel.Tame K.g w.extPanel x z :=
  have ha := hx.mono fun h => h.1
  ⟨fun t _ => hw.metric_unit hg ha hp t,
    fun t _ => hw.inkBound t.tick x ha,
    fun t _ => hw.phase_unit hx hp t,
    fun t _ => hw.amp_unit hx hp t⟩
end

lemma idle_phase (z : Tick) :
    Idle v K (pin && z.δ) (w z).phase where
  smooth := (hw.safe z).phase.smooth
  beat := (hw.safe z).phase.beat
  bound a ha x hx :=
    let hp : Plain j x := ⟨a, ha, hx.mono fun h => h.2⟩
    ((hw.safe z).phase.bounds.now x (hx.mono fun h => ⟨h.1, trivial⟩)).cost hp.cost

lemma idle_amp (t : Tone) :
    Idle v K (pin && t.δ) (w.scroll.A t) where
  smooth := (hw.ampFine t).smooth
  beat := hw.rhythm.mono fun h => h.amp t
  bound a ha _ hx := hw.amp_unit (hx.mono fun h => h.1) ⟨a, ha, hx.mono fun h => h.2⟩ t

end Healthy

/-! ### Transport drivers -/

namespace Shape
variable {w : World j} (hw : Shape v pin w) {x : Pt} (hx : x ∈ v.exterior)
include hw hx

lemma f_germ (t : Tone) :
    w.gapF t =ᶠ[𝓝 x] fun y => -(w.extPanel.eik t y).re :=
  ((hw.compiles hx t.tick).eik le_rfl).fun_comp (fun v => -v.re)

lemma a_germ (t : Tone) :
    w.gapA t =ᶠ[𝓝 x] fun y => (-(Complex.I * t.k)⁻¹) • w.extPanel.wave t y :=
  ((hw.compiles hx t.tick).wave le_rfl).fun_comp _

lemma gap_smooth (t : Tone) : CAt ⊤ (w.gapF t) x ∧ CAt ⊤ (w.gapA t) x :=
  let h := (hw.actual hx t.tick).toSmooth
  ⟨(Complex.reCLM.contDiff.comp_contDiffAt x (h.eik le_rfl)).neg.congr_of_eventuallyEq
      (hw.f_germ hx t),
    (ContDiffAt.const_smul _ (h.wave le_rfl)).congr_of_eventuallyEq (hw.a_germ hx t)⟩

lemma gap_dark (hk : t.k ≠ 0)
    (ha : ∀ i : Tone, w.extPanel.a i =ᶠ[𝓝 x] 0) :
    w.gapA t =ᶠ[𝓝 x] 0 := by
  refine (hw.a_germ hx t).trans ?_
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ t.tick.through, w.extPanel.a i =ᶠ[𝓝 y] 0 :=
    t.tick.through.eventually_all.mpr fun i _ => (ha i).eventuallyEq_nhds
  filter_upwards [h] with y hy
  rw [Panel.silent_wave hk (fun i hi _ => .germ (hy i (Tick.mem_through.mpr hi))), smul_zero]
  rfl

omit hx in
lemma gap_beat (hs : Scene v) (ht : pin = true → v.Seams) (t : Tone) :
    Scroll.Repeat v (pin && t.δ) (w.gapF t) ∧ Scroll.Repeat v (pin && t.δ) (w.gapA t) := by
  unfold Scroll.Repeat; split
  next h =>
    have hm := ht (Bool.and_eq_true_iff.mp h).1
    constructor
    · intro x hx hy; rw [hw.gap_f t hx, (hw.exterior_early hs hx h hm hy).2]; simp
    · intro x hx hy; rw [hw.gap_a t hx, (hw.exterior_early hs hx h hm hy).1, smul_zero]
  next h =>
    constructor <;> intro x hx n <;>
      obtain ⟨wa, ph⟩ := hw.exterior_echo hs hx (t := t) (by simpa using h) n
    · rw [hw.gap_f t (hs.echo_ext.mpr hx), hw.gap_f t hx, ph]
    · rw [hw.gap_a t (hs.echo_ext.mpr hx), hw.gap_a t hx, wa]

end Shape
end World

namespace Track.Fits
variable [c.Ready] {s : Track j} (hf : s.Fits) {w : ℋ (World j)} (hw : s.Healthy w)
include hf hw

lemma idle_f (t : Tone) : Idle s.v s.K (s.pin && t.δ) (w.gapF t) where
  smooth := hw.shape.mono fun h _ hx => (h.gap_smooth hx t).1
  beat := hw.shape.mono fun h => (h.gap_beat hf.toScene hf.seams t).1
  bound a ha x hx := by
    have hy := hx.mono fun h => h.1
    have b := hw.tame hy ⟨a, ha, hx.mono fun h => h.2⟩ hf.ground t.tick
    apply ((b.eik le_rfl).clm Complex.reCLM).neg.congr
    evt [hw.shape, hy] with hw hy
    exact hw.f_germ hy t

lemma idle_a (t : Tone) : Idle s.v s.K (s.pin && t.δ) (w.gapA t) where
  smooth := hw.shape.mono fun h _ hx => (h.gap_smooth hx t).2
  beat := hw.shape.mono fun h => (h.gap_beat hf.toScene hf.seams t).2
  bound a ha x hx := by
    have hy := hx.mono fun h => h.1
    have b := hw.tame hy ⟨a, ha, hx.mono fun h => h.2⟩ hf.ground t.tick
    apply ((UnitSym.constant (-(Complex.I * t.k)⁻¹)).scale (b.wave le_rfl)).congr
    evt [hw.shape, hy] with hw hy
    exact hw.a_germ hy t

end Track.Fits

/-! ### Recenter by whole periods -/

section Echo

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma UnitSym.echo {n : ℋ ℤ} {f : ℋ (Pt → E)} {x : ℋ Pt}
    (h : UnitSym G f (j.echo n x)) :
    UnitSym G (f ∘ j.echo n) x :=
  Gauge.Sym.translate (v := X.cons (n * j.root.L) 0) h

lemma UnitSym.centers {n : ℋ ℤ} {x : ℋ Pt} {y : Pt} (hc : Cv (j.echo n x) y)
    {f : Pt → E} (hf : CAt ⊤ f y) (he : ∀ n x, f (j.echo n x) = f x) :
    UnitSym G f x :=
  ((UnitSym.echo (CvJet.fixed hf hc).sym).of_ordinary).congr
    (Ev.all fun [Cur] => Eventually.of_forall fun _ => (he _ _).symm)

end Echo

namespace Ground
variable (hg : Ground j)
include hg

lemma recenter (x : ℋ Pt) (hx : Ev (x ∈ j.base.D)) :
    ∃ (n : ℋ ℤ) (y : Pt), y ∈ j.base.D ∧ Cv (j.echo n x) y := by
  have hp : 0 < j.root.L := hg.deck.good.bg.geometry.geo.pos
  obtain ⟨δ, h⟩ := hg.deck.nest.sturdy
  have hk : Cyl.PeriodCompact j.root.L j.base.D :=
    (Cyl.PeriodCompact.tube hp 1).subset (fun _ hy => hy.1.1) h.toSound.isClosed_wedge
      (fun y => propext (j.D.wedge_echo y hg.deck.nest.echo))
  obtain ⟨n, -, y, hy, c⟩ := hk.slip_cv hx
  exact ⟨n, y, hy.1, c⟩

variable [c.Ready]

lemma ink_smooth : COn ⊤ j.ink j.base.D := by
  intro x hx
  apply contDiffAt_pi.mpr
  rintro (i | i)
  · exact contDiffAt_pi.mp (hg.deck.ice x hx) i
  · exact contDiffAt_const

lemma ink_apt (K : Scale) : Ink.Apt j K j.ink where
  smooth := Ev.const_iff.mpr hg.ink_smooth
  bound x hx := by
    obtain ⟨n, y, hy, c⟩ := hg.recenter x hx
    exact UnitSym.centers c (hg.ink_smooth y hy) hg.echo_ink

end Ground

/-! ### Unit bounds away from the cusp -/

/-- Can be echoed to the monad of a point of the arena (hence
off the cusp axis). Membership of x itself in the arena not required.
Implies `Plain` (`Land.plain`). Use this stronger assumption when
dividing by the clearing factor. -/
def Land (j : Job c) (x : ℋ Pt) : Prop :=
  ∃ (n : ℋ ℤ) (y : Pt), y ∈ j.arena ∧ Cv (j.echo n x) y

namespace Land
open Wedge

variable {x : ℋ Pt} (hl : Land j x)
include hl

lemma echo (m : ℋ ℤ) : Land j (j.echo m x) := by
  obtain ⟨n, y, hy, h⟩ := hl
  refine ⟨n-m, y, hy, h.congr_ev ?_⟩
  evt []
  rw [← j.echo_add, sub_add_cancel]

lemma plain (hg : Ground j) : Plain j x := by
  obtain ⟨δ, h⟩ := hg.deck.nest.sturdy
  obtain ⟨n, y, hy, hc⟩ := hl
  obtain ⟨b, hb, hρ⟩ := j.ρ_cv h.toSound hy.2 hc
  refine ⟨_, half_pos hb, ?_⟩
  evt [hρ.ev (lt_mem_nhds (half_lt_self hb))] with h
  simpa [Job.ρ, Drum.strip, Drum.band, Drum.ρ, Drum.v, Drum.θ, j.echo_rel] using h.le

end Land

lemma Scene.core_land (hs : Scene v) {x : ℋ Pt} {i : j.Id}
    (hx : Ev (x ∈ (j.beam i).core v.T)) :
    Land j x := by
  obtain ⟨y, hy, h⟩ := exists_cv_mem (hs.sound.core_compact i) hx
  exact ⟨(0 : ℤ), y, interior_subset (hs.sound.core i hy).1,
    h.congr_ev (Ev.all (fun [Cur] => (j.echo_zero x).symm))⟩

variable [c.Ready]

lemma Ground.factor_inv (hg : Ground j) {x : Pt} (hx : x ∈ j.arena) :
    CAt ⊤ (fun y => (j.factor y)⁻¹) x := by
  have h := contDiffAt_pi.mp (hg.deck.pull_smooth x hx)
  have d : CAt ⊤ (fun y => Raw.det (j.base.pull y)) x :=
    Raw.det.polyrel (PolyRel.reg ℝ ⊤ x) j.base.pull 0 h
  have a : CAt ⊤ (fun y => unpack (Raw.adj (j.base.pull y)) 0 0) x :=
    Raw.adj.polyrel (PolyRel.reg ℝ ⊤ x) j.base.pull 0 h _
  have f : CAt ⊤ j.factor x := d.mul (d.mul a)
  exact f.inv (hg.factor hx)

lemma Land.factor_inv {x : ℋ Pt} (hl : Land j x) (hg : Ground j) :
    UnitSym G (fun y => (j.factor y)⁻¹) x :=
  let ⟨_, _, hy, h⟩ := hl
  UnitSym.centers h (hg.factor_inv hy) (by intros; rw [hg.echo_factor])

omit [c.Ready] in
/-- Unit estimate on panel force when division has unit bounds;
see `Land.factor_inv`. -/
lemma Panel.Tame.force {x : ℋ Pt} {z : Tick} {P : ℋ Panel} (hp : Tame G P x z)
    (hi : UnitSym G (fun y => (j.factor y)⁻¹) x) {t : Tone} (ht : t.tick ≤ z) :
    UnitSym G (P.force j t) x := by
  have h : UnitSym G (fun y l => (P.wave t y l).re) x :=
    Sym.pi fun l => (hp.wave ht).clm (Complex.reCLM.comp (.proj l))
  exact hi.scale h.neg

lemma Panel.Smooth.force {x : Pt} {z : Tick} {P : Panel} (hp : Smooth P x z)
    (hg : Ground j) (hx : x ∈ j.arena) {t : Tone} (ht : t.tick ≤ z) :
    CAt ⊤ (P.force j t) x :=
  UnitSym.single.mp (hp.tame.force (UnitSym.single.mpr (hg.factor_inv hx)) ht)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
