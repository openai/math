module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Lantern.Mould
import OAI.NumberTheory.Langlands.BlochKato.Eye.Law.Measurable

/-!
# Vigils

At a fixed venue, integrate or take arbitrary spots; illuminated
on each spot.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

variable {Ω : T.I → Type} [∀ i, MeasurableSpace (Ω i)]

structure Vigil (A : Venue T) (Ω : T.I → Type) [∀ i, MeasurableSpace (Ω i)] where
  e : ∀ i, Eye (T.E i).X (Ω i)
  μ : ∀ i, Measure (Ω i)
  mass : ℝ

namespace Vigil

variable {A : Venue T} (v : Vigil A Ω)

abbrev Spot := T.U.Spot v.μ

abbrev lamp (w : v.Spot) : Lantern T w.u where
  toRig := A.stage.over w
  w := {
    Ω := fun i => Ω i.1
    e := fun i => v.e i.1
    atPhase := fun i => i.2
  }

structure Valid : Prop where
  venue : A.Good
  law (i) : (v.e i).Law (v.μ i)
  prism (i) : (v.e i).Prismatic
  fin i : IsFiniteMeasure (v.μ i)
  full i : (v.μ i).real Set.univ = v.mass
  spot (w) : (v.lamp w).Illuminated

end Vigil

/-- Restrict an optical law to a dominated measure. -/
lemma weaken_optics {G : Geo finiteKit} {Y : Type} [MeasurableSpace Y]
    {e : Eye G Y} {μ ν} (h : e.Law μ) (d : ν ≪ μ) : e.Law ν :=
  { h with meas_D := fun x y => (h.meas_D x y).mono_ac d }

private lemma ac_optics {Y : Type} [MeasurableSpace Y] {μ ν : Measure Y} {b : ℝ}
    (hb : 0 < b) (h : ENNReal.ofReal b • ν ≤ μ) : ν ≪ μ :=
  fun z s => (mul_eq_zero.mp (show _ * ν z = 0 from ((h _).trans_eq s).antisymm bot_le)).resolve_left
    (ENNReal.ofReal_pos.mpr hb).ne'

namespace Venue
variable (A : Venue T)

abbrev sideVigil (o b : Bool) : Vigil A A.Arm where
  e i := (T.view o i).axis b A.p
  μ := A.axisLaw
  mass := 1

abbrev rayVigil (o : Bool) (s : ℝ) (f : T.Camera) : Vigil A A.Face where
  e i := (T.view o i).ray A.p s
  μ := A.rayLaw f
  mass := area f

abbrev legVigil (o : Bool) (r : Ribbon T.music) :
    Vigil A (fun i => TimeGroup (T.Gr i)) where
  e i := (T.view o i).rel
  μ i := (A.light i).clockSlot r
  mass := r.area

variable {A}

lemma Good.sideVigil (h : A.Good) (o b) : (A.sideVigil o b).Valid where
  venue := h
  law i := weaken_optics (h.toRunning.axis o _ b _ h.good).1
    (ac_optics (logPrime_pos _) (A.light i).axis_scale.le)
  prism _ := (h.toRunning.axis o _ b _ h.good).2
  fin i := inferInstanceAs (IsFiniteMeasure (A.axisLaw i))
  full _ := probReal_univ
  spot w := h.resonant.axis _ _ w

lemma Good.rayVigil (h : A.Good) (o) {s} (hs : 0 < s) {f} (fit : A.fits f) :
    (A.rayVigil o s f).Valid where
  venue := h
  law i := weaken_optics (h.toRunning.ray o _ _ _ h.good hs).1
    (ac_optics (A.factor_pos f) ((A.factor_law f i).le.trans Measure.restrict_le_self))
  prism _ := (h.toRunning.ray o _ _ _ h.good hs).2
  fin i := inferInstanceAs (IsFiniteMeasure (A.rayLaw f i))
  full i := by
    simp [Measure.real,A.fold fit,(area_pos f).le]
  spot w := h.resonant.ray _ hs w

lemma leg_mem {o r} (w : (A.legVigil o r).Spot) :
    ∀ᶠ i in w.f, T.blur i.1 i.2 ∈ r.band :=
  w.of_ae (Eventually.of_forall fun i => ae_restrict_mem ((A.light i).meas_times r))

lemma leg_hit {o r} (w : (A.legVigil o r).Spot) :
    Hits T.U (fun i => TimeGroup.kappa (T.Gr i)) w.u Sigma.fst (fun i => i.2) := by
  have s : T.U.Slide (A.legVigil o r).μ (fun i => TimeGroup.kappa (T.Gr i)) (fun _ => id) :=
    UFrame.Slide.of_map_le 1 (Eventually.of_forall fun _ => ⟨measurable_id, by
      rw [Measure.map_id,ENNReal.coe_one,one_smul]; exact Measure.restrict_le_self⟩)
  exact s.2.mono_left w.le_tail

lemma Good.legVigil (h : A.Good) (o r) : (A.legVigil o r).Valid where
  venue := h
  law i := weaken_optics (h.toRunning.rel o i).1 (Measure.restrict_le_self.absolutelyContinuous)
  prism i := (h.toRunning.rel o i).2
  fin i := ⟨by rw [(A.light i).clockSlot_univ]; simp⟩
  full i := by
    simp [Measure.real,(A.light i).clockSlot_univ, r.area_pos.le]
  spot w := (h.stage.over w).legAt o (fun i => i.2) (leg_hit w)
    ⟨max (-r.lo) r.hi,(leg_mem w).mono fun i m => by
      have p : i.2.1.toAdd ∈ Set.Ioo r.lo r.hi := m.1
      rw [abs_le]
      constructor
      · refine le_trans ?_ p.1.le; simpa using neg_le_neg (le_max_left (-r.lo) r.hi)
      · exact p.2.le.trans (le_max_right ..)⟩

end Venue
namespace Vigil

variable {A : Venue T} (v : Vigil A Ω)
    {L : T.I → Lab finiteKit}

/-- Probe field on a vigil. -/
abbrev Banners (L : T.I → Lab finiteKit) (Ω : T.I → Type) :=
  ∀ i, Ω i → Tone (L i)

def stroke (t : Banners L Ω) (i) (x : State (T.E i).X (L i)) (z : Ω i) :=
  (v.e i).J x (t i z) z

structure Flies (t : Banners L Ω) (d : ℝ) : Prop extends v.Valid where
  meas i : Measurable (t i)
  good i : ∀ᵐ z ∂v.μ i, Tone.Good (t i z)
  speed : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ᵐ z ∂v.μ i, dist (Tone.state (T.E i).X (t i z)) 0 ≤ C
  temp i : ∀ᵐ z ∂v.μ i, ∀ x y, t i z x y ∈ Set.Icc 0 d

namespace Flies

variable {v} {t : Banners L Ω} {d : ℝ} (h : v.Flies t d)
include h

lemma stroke (i x) : AEMeasurable (v.stroke t i x) (v.μ i) := by
  have := (h.venue.sound false i).cone
  exact (h.law i).J_aemeasurable aestronglyMeasurable_const (h.meas i).aemeasurable

lemma zero (i z) : v.stroke t i 0 z = 0 := by
  have := (h.venue.sound false i).cone
  exact (h.law i).J_zero_left ..

lemma lip :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ᵐ z ∂v.μ i, ∀ x y,
      |v.stroke t i y z - v.stroke t i x z| ≤ C * dist x y := by
  obtain ⟨C,c,a⟩ := h.speed
  refine ⟨C,c,fun i => (a i).mono fun z hz x y => ?_⟩
  have := (h.venue.sound false i).cone
  rw [mul_comm,dist_comm]
  exact ((h.law i).J_lip ..).trans (mul_le_mul_of_nonneg_left hz dist_nonneg)

lemma tame {x y : ∀ i, State (T.E i).X (L i)} {c}
    (b : ∀ᶠ i in T.U.f, dist (x i) (y i) ≤ c) :
    T.U.Tame v.μ (fun i z => v.stroke t i (y i) z - v.stroke t i (x i) z) := by
  obtain ⟨C,d,a⟩ := h.lip
  exact ⟨⟨Set.Icc (-(C*c)) (C*c),isCompact_Icc,b.mono fun i bi =>
    (a i).mono fun _ w => abs_le.mp ((w _ _).trans (mul_le_mul_of_nonneg_left bi d))⟩,
    Eventually.of_forall fun i => ((h.stroke i _).sub (h.stroke i _)).aestronglyMeasurable⟩

lemma temper (w : v.Spot) :
    ∀ᶠ i in w.f, ∀ x y, t i.1 i.2 x y ∈ Set.Icc 0 d :=
  w.of_ae (Eventually.of_forall h.temp)

lemma moderate (w : v.Spot) :
    Moderate w.f (v.lamp w).X (L := fun i => L i.1) (fun i => t i.1 i.2) := by
  obtain ⟨C,_,a⟩ := h.speed
  exact ⟨w.of_ae (Eventually.of_forall h.good),
    ⟨d,(h.temper w).mono fun i b x y => by rw [abs_of_nonneg (b x y).1]; exact (b x y).2⟩,
    ⟨C,w.of_ae (Eventually.of_forall a)⟩⟩

end Flies

lemma Valid.thick {v : Vigil A Ω} (h : v.Valid) : T.U.Thick v.μ :=
  ⟨v.mass.toNNReal,Eventually.of_forall fun i => by
    have := h.fin i
    rw [←h.full i,ENNReal.coe_nnreal_eq]
    simp⟩

end Vigil
end OAI.NumberTheory.Langlands.BlochKato.SR
