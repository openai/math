module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Show.Triads
public import OAI.NumberTheory.Langlands.BlochKato.SR.Drum
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.Analysis.Langlands.Age.Score.Kernel

/-!
# Acoustic bus (SR §§26,34)

One of the phase eyes over a finite measure (relative clock slot,
phase axis, or face-camera ribbon). Ordinary increments of heat
readings along the screen net; their sky of spots and their total.
Use this vocabulary both on the full-array register and on smaller
registers. Connection to the assay drums.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open Analysis.Langlands

open EN Lab Cal _root_.MeasureTheory Filter
open scoped Topology GroupTheory.Langlands.FastLie

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}


open scoped ENNReal

structure Bus {T : Screen B S} (A : Venue T) where
  Ω : T.I → Type
  [inst : ∀ i, MeasurableSpace (Ω i)]
  μ : ∀ i, Measure (Ω i)
  ν : ∀ i, Measure (Ω i)
  eye : ∀ i, Eye (T.E i).X (Ω i)
  mass : ℝ

attribute [instance] Bus.inst

abbrev TrackState (T : Screen B S) (Y : T.I → Lab finiteKit) :=
  ∀ i, State (T.E i).X (Y i)

/-- Finite separation only; absolute norms need not be bounded. -/
abbrev Apart (T : Screen B S) {Y} (x y : TrackState T Y) (d : ℝ) : Prop :=
  Tendsto (fun i => dist (x i) (y i)) T.U.f (𝓝 d)

namespace Bus

variable {A : Venue T} (b : Bus A) {Y : T.I → Lab finiteKit}

abbrev Probe (Y : T.I → Lab finiteKit) := ∀ i, b.Ω i → Tone (Y i)
abbrev Weight := ∀ i, b.Ω i → ℝ

abbrev Spot := T.U.Spot b.μ
abbrev val (w : b.Spot) (p : b.Weight) := w.eval p
abbrev total (p : b.Weight) := T.U.mean b.μ p
abbrev tame (p : b.Weight) := T.U.Tame b.μ p
abbrev thick := T.U.Thick b.μ

structure Light (p : b.Weight) : Prop where
  meas i : Measurable (p i)
  bound : ∃ C, 0 ≤ C ∧ ∀ i, ∀ᵐ z ∂b.μ i, |p i z| ≤ C

structure Good : Prop where
  venue : A.Good
  fin i : IsFiniteMeasure (b.μ i)
  size i : (b.μ i).real Set.univ = b.mass
  ac i : b.μ i ≪ b.ν i
  law i : (b.eye i).Law (b.ν i)
  prism i : (b.eye i).Prismatic
  basic i : (b.eye i).Basic (b.ν i)


abbrev J (t : b.Probe Y) i (x : State (T.E i).X (Y i)) (z : b.Ω i) : ℝ :=
  (b.eye i).J x (t i z) z

/-- Increment x to y. -/
def strike (t : b.Probe Y) (x y : TrackState T Y) : b.Weight :=
  fun i z => b.J t i (y i) z - b.J t i (x i) z

abbrev heard (t : b.Probe Y) (w : b.Spot) (x y : TrackState T Y) :=
  b.val w (b.strike t x y)

abbrev cost (t : b.Probe Y) (x y : TrackState T Y) :=
  b.total (b.strike t x y)

variable {b}

lemma Light.const (c : ℝ) : b.Light (fun _ _ => c) :=
  ⟨fun _ => measurable_const, _, abs_nonneg c, fun _ => ae_of_all _ fun _ => le_rfl⟩

lemma Light.tame {p : b.Weight} (h : b.Light p) : b.tame p := by
  obtain ⟨C,_,c⟩ := h.bound
  exact ⟨⟨Set.Icc (-C) C,isCompact_Icc,Eventually.of_forall fun i =>
    (c i).mono fun _ => abs_le.mp⟩, Eventually.of_forall fun i => (h.meas i).aestronglyMeasurable⟩

namespace Good

variable (v : b.Good)
include v

lemma thick : b.thick :=
  ⟨b.mass.toNNReal, Eventually.of_forall fun i => by
    have := v.fin i
    rw [← v.size i, ENNReal.coe_nnreal_eq]; simp⟩

lemma const (c : ℝ) : Pic (fun _ : b.Spot => c) (b.mass*c) :=
  Pic.const v.thick (by simp_rw [v.size]; exact tendsto_const_nhds) _

lemma cone i : IsCone (T.E i).X := (v.venue.sound false i).cone


lemma pic {p : b.Weight} (h : b.tame p) : Pic (fun w => b.val w p) (b.total p) :=
  Pic.mean v.thick h fun _ => rfl

lemma zero (t : b.Probe Y) i z : b.J t i 0 z = 0 :=
  (v.basic i).zero_left ..

lemma lip (t : b.Probe Y) i z {c}
    (q : Cool (T.E i).X (t i z) c) x y :
    |b.J t i y z - b.J t i x z| ≤ c * dist x y := by
  have := v.cone i
  refine ((v.law i).J_lip y x ..).trans ?_
  rw [dist_comm y x, mul_comm]
  gcongr
  exact q.speed

variable {t : b.Probe Y} (tt : Tour T t) {p : b.Weight}
include tt

lemma meas i x : AEMeasurable (b.J t i x) (b.μ i) :=
  ((v.basic i).meas x _ (tt.meas i).aemeasurable).mono_ac (v.ac i)

lemma int (h : b.Light p) i x :
    Integrable (fun z => p i z * b.J t i x z) (b.μ i) := by
  obtain ⟨c,_,g⟩ := tt.cool
  obtain ⟨C,C0,m⟩ := h.bound
  have := v.fin i
  refine Integrable.of_bound (((h.meas i).aemeasurable.mul (v.meas tt i x)).aestronglyMeasurable)
    (C * (c * dist 0 x)) ?_
  filter_upwards [m i] with z hz
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul hz (by simpa [v.zero] using v.lip t i z (g i z) 0 x) (abs_nonneg _) C0

lemma integrable i x : Integrable (b.J t i x) (b.μ i) := by
  simpa using v.int tt (Light.const 1) i x


variable {x y : TrackState T Y} {d} (sep : Apart T x y d)
include sep

lemma strike : b.tame (b.strike t x y) := by
  obtain ⟨c,c0,g⟩ := tt.cool
  refine ⟨⟨Set.Icc (-(c*(d+1))) (c*(d+1)), isCompact_Icc, ?_⟩, Eventually.of_forall fun i =>
    ((v.meas tt i (y i)).sub (v.meas tt i (x i))).aestronglyMeasurable⟩
  filter_upwards [sep.eventually (ge_mem_nhds (lt_add_one d))] with i hi
  exact ae_of_all _ fun z => abs_le.mp
    ((v.lip t i z (g i z) (x i) (y i)).trans (mul_le_mul_of_nonneg_left hi c0))

lemma heard (w : b.Spot) :
    Tendsto (fun h => b.strike t x y h.1 h.2) w.f (𝓝 (b.heard t w x y)) :=
  (v.strike tt sep).tendsto w

lemma recover :
    Tendsto (fun i => (∫ z, b.J t i (y i) z ∂b.μ i) - ∫ z, b.J t i (x i) z ∂b.μ i)
      T.U.f (𝓝 (b.cost t x y)) :=
  ((v.strike tt sep).tendsto_mean v.thick).congr fun _ =>
    integral_sub (v.integrable tt ..) (v.integrable tt ..)

lemma cost : Pic (fun w => b.heard t w x y) (b.cost t x y) :=
  v.pic (v.strike tt sep)


lemma paid (h : b.tame p) :
    Pic (fun w => b.val w p * b.heard t w x y)
      (b.total (fun i z => p i z * b.strike t x y i z)) :=
  Pic.mean v.thick (h.mul (v.strike tt sep)) fun w =>
    w.eval_eq ((h.tendsto w).mul (v.heard tt sep w))

lemma weighted (h : b.Light p) :
    Tendsto (fun i =>
      (∫ z, p i z * b.J t i (y i) z ∂b.μ i) - ∫ z, p i z * b.J t i (x i) z ∂b.μ i)
      T.U.f (𝓝 (b.total (fun i z => p i z * b.strike t x y i z))) :=
  ((h.tame.mul (v.strike tt sep)).tendsto_mean v.thick).congr fun i => by
    rw [← integral_sub (v.int tt h ..) (v.int tt h ..)]
    simp [Bus.strike,mul_sub]

lemma heard_le (w : b.Spot) (h : b.tame p)
    (l : ∀ i z, Cool (T.E i).X (t i z) (p i z)) :
    |b.heard t w x y| ≤ b.val w p * d :=
  le_of_tendsto_of_tendsto' (v.heard tt sep w).abs ((h.tendsto w).mul (sep.comp w.fst))
    (fun _ => v.lip t _ _ (l ..) _ _)


end Good

variable {μ : ∀ i, Measure (b.Ω i)} {r : Render a}

/-- A mic integrating this reading. -/
abbrev Has (b : Bus A) {μ : ∀ i, Measure (b.Ω i)} (c : Mic r μ)
    (t : b.Probe fun i => (r.full i).lab) (p : b.Weight) :=
  c.Drum b.μ b.mass p (b.J t)

namespace Good
variable {t : b.Probe fun i => (r.full i).lab} (v : b.Good) (tt : Tour T t) {p : b.Weight}
include v tt

lemma drum (c : Mic r μ) (h : b.Light p)
    (e : ∀ i x, Integrable (c.read i x) (μ i) ∧
      c.total i x = ∫ z, p i z * b.J t i x z ∂b.μ i) : b.Has c t p where
  fin := v.fin
  mass := v.size
  weight := h.meas
  bdd := h.bound
  meas := v.meas tt
  zero := v.zero t
  lip := by
    obtain ⟨L,l,j⟩ := tt.cool
    exact ⟨_, l, fun i => ae_of_all _ fun z => v.lip t i z (j i z)⟩
  eqn i x _ := e i x

lemma has (c : Mic r b.μ) (h : b.Light p)
    (e : ∀ i x, c.read i x = fun z => p i z * b.J t i x z) : b.Has c t p :=
  v.drum tt c h fun i x => by rw [Mic.total,e]; exact ⟨v.int tt h i x,rfl⟩


lemma simple (c : Mic r b.μ) (e : ∀ i x, c.read i x = b.J t i x) :
    b.Has c t (fun _ _ => 1) :=
  v.has tt c (Light.const 1) (fun i x => by simp [e])

end Good
end Bus

/-! ## Three buses -/

section

variable (A : Venue T)

abbrev arm (o side : Bool) : Bus A where
  Ω := A.Arm
  μ := A.axisLaw
  ν i := phaseMeasure (T.Gr i) A.p
  eye i := (T.view o i).axis side A.p
  mass := 1

abbrev tape (o : Bool) (R : Ribbon T.music) : Bus A where
  Ω := Tapes T
  μ i := (A.light i).clockSlot R
  ν i := TimeGroup.kappa (T.Gr i)
  eye i := (T.view o i).rel
  mass := R.area

abbrev face (o : Bool) (s : ℝ) (R : Ribbon T.music) : Bus A where
  Ω := A.Face
  μ := A.film R
  ν i := legMeasure (T.Gr i) A.p
  eye i := (T.view o i).ray A.p s
  mass := R.area

variable {A} (v : A.Good)
include v

lemma arm_good (o side) : (arm A o side).Good where
  venue := v
  fin i := inferInstanceAs (IsFiniteMeasure (A.axisLaw i))
  size i := by change (A.axisLaw i).real _ = 1; simp
  ac i := Measure.AbsolutelyContinuous.refl _ |>.smul_left _
  law i := (v.axis o i side A.p v.good).1
  prism i := (v.axis o i side A.p v.good).2
  basic i := (v.sound o i).axis side A.p


lemma tape_good (o R) : (tape A o R).Good where
  venue := v
  fin i := ⟨by change (A.light i).clockSlot R _ < _; rw [Lightbox.clockSlot_univ]; simp⟩
  size i := by
    change ((A.light i).clockSlot R).real _ = R.area
    rw [Measure.real,Lightbox.clockSlot_univ,ENNReal.toReal_ofReal R.area_pos.le]
  ac _ := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  law i := (v.rel o i).1
  prism i := (v.rel o i).2
  basic i := (v.sound o i).rel

lemma face_good (o) {s R} (hs : 0 < s) (fits : A.fits (some R)) : (face A o s R).Good where
  venue := v
  fin i := inferInstanceAs (IsFiniteMeasure (A.film R i))
  size := A.film_univ fits
  ac _ := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
  law i := (v.ray o i A.p s v.good hs).1
  prism i := (v.ray o i A.p s v.good hs).2
  basic i := (v.sound o i).ray v.good hs

end


/-- Uniform bound on the whole belt of a continuous pickup. -/
lemma ribbon_bound (T : Screen B S) (R : Ribbon T.music)
    {φ : T.music.Time → ℝ} (h : Continuous φ) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ R.band, |φ z| ≤ C := by
  let i := Multiplicative.ofAdd '' Set.Icc R.lo R.hi
  have c : IsCompact (i ×ˢ (Set.univ : Set T.music.G)) :=
    (isCompact_Icc.image (by fun_prop)).prod isCompact_univ
  obtain ⟨b,l⟩ := (c.image h.abs).bddAbove
  exact ⟨max b 0,le_max_right ..,fun z hz => (l (Set.mem_image_of_mem _
    (show z ∈ _ from ⟨⟨_,Set.Ioo_subset_Icc_self hz.1,rfl⟩,trivial⟩))).trans (le_max_left ..)⟩

abbrev patchWeight (T : Screen B S) (φ : T.music.Time → ℝ) (i : T.I) (z : Tapes T i) : ℝ :=
  φ (T.blur i z)

section

variable (A : Venue T) (o : Bool) (R : Ribbon T.music)

lemma patchLight {φ : T.music.Time → ℝ} (h : Continuous φ) :
    (tape A o R).Light (patchWeight T φ) where
  meas _ := h.measurable.comp (B.C.blur _).continuous.measurable
  bound := by
    obtain ⟨C,c,b⟩ := ribbon_bound T R h
    exact ⟨_,c, fun i => (ae_restrict_mem ((A.light i).meas_times R)).mono (fun _ hz => b _ hz)⟩


lemma slotExtend i (g : Tapes T i → ℝ)
    (s : ∀ z, T.blur i z ∉ R.band → g z = 0)
    (h : Integrable g ((tape A o R).μ i)) :
    Integrable g (TimeGroup.kappa (T.Gr i)) ∧
    ∫ z, g z ∂TimeGroup.kappa (T.Gr i) = ∫ z, g z ∂(tape A o R).μ i := by
  have e : ((A.light i).times R).indicator g = g :=
    Set.indicator_eq_self.mpr (fun z hz => not_not.mp (mt (s z) hz))
  have m := (A.light i).meas_times R
  constructor
  · rw [← e]; exact (integrable_indicator_iff m).mpr h
  · nth_rw 1 [← e]
    exact integral_indicator m

/-- Relative leg drum from reading on the coating region. -/
lemma wide_drum (v : A.Good) {r : Render a}
    {t : (tape A o R).Probe (fun i => (r.full i).lab)}
    (tt : Tour T t)
    (s : ∀ i z, T.blur i z ∉ R.band → t i z = 0)
    (c : Mic r (fun i => TimeGroup.kappa (T.Gr i)))
    {p} (h : (tape A o R).Light p)
    (e : ∀ i x, c.read i x = fun z => p i z * (tape A o R).J t i x z) :
    (tape A o R).Has c t p := by
  have q := tape_good v o R
  apply q.drum tt c h
  intro i x
  rw [Mic.total, e]
  refine slotExtend A o R i _ ?_ (q.int tt h ..)
  intro z hz
  rw [Bus.J, s i z hz, (q.basic i).zero_right, mul_zero]

end


/-! ## Drum instances for ordinary and tilted mic readings -/

abbrev chordDrum (r : Render a) b k :=
  (arm r.A r.o b).Has (r.chord b k) (chordTone r b k) (fun _ _ => 1)

lemma shout_drum (r : Render a) (v : r.A.Good)
    {s R} (hs : 0 < s) (fits : r.A.fits (some R)) (t : r.Ray) (tt : Tour T t) :
    (face r.A r.o s R).Has (r.shout R s t) t (fun _ _ => 1) :=
  (face_good v _ hs fits).simple tt _ (fun _ _ => rfl)

abbrev listen (T : Screen B S) (s : ℝ) (z : T.music.Time) :=
  min 1 (s * Age.u z)

abbrev tuneK (T : Screen B S) (f : Age T.music.G) (z : T.music.Time) :=
  Age.rt z * T.music.M.K f z

lemma listen_cont (T : Screen B S) (s) : Continuous (listen T s) :=
  continuous_const.min (continuous_const.mul Age.continuous_u)

lemma tune_cont (T : Screen B S) (f) : Continuous (tuneK T f) :=
  Age.continuous_rt.mul (T.music.M.continuous_K _)

lemma air_cont (T : Screen B S) (b) : Continuous (air (G := T.music.G) b) := by
  cases b
  · exact continuous_const
  exact Age.continuous_u


variable {A : Arena T} {o dir : Bool} {x : ℝ} {h : Harvest T.music dir x}
    {P : Poster A o a h}

lemma note_off (P : Poster A o a h) j i (z : Tapes T i)
    (hz : T.blur i z ∉ (h.pod j).coat.band) :
    noteLeg P j i z = 0 := by
  have n := not_not.mp (mt ((h.pod j).supp _) hz)
  simp [noteLeg, tine, filmAge, n]

lemma leg_off (P : Poster A o a h) N j i (z : Tapes T i)
    (hz : T.blur i z ∉ (h.pod j).coat.band) :
    bigLeg P N j i z = 0 := by rw [bigLeg, expand, note_off P j i z hz]; rfl

namespace Bill

variable (p : Bill P) (v : A.toVenue.Good)
include p v

lemma chord N b k : chordDrum (P.run N) b k :=
  (arm_good v o b).simple (p.tour v N b k) _ (fun _ _ => rfl)

lemma legTour N j : Tour T (bigLeg P N j) :=
  (p.badge j).big v.toRunning ..

lemma echoLeg N s j :
    (tape A.toVenue o (h.core j)).Has
      (P.echoLeg N s j) (bigLeg P N j) (patchWeight T (listen T s)) :=
  (tape_good v o _).has (p.legTour v ..) _ (patchLight _ _ _ (listen_cont T s)) (fun _ _ => rfl)

lemma pitch N b j :
    (tape A.toVenue o (h.pod j).coat).Has
      ((P.run N).pitch b j) (bigLeg P N j) (patchWeight T (air b)) :=
  wide_drum _ _ _ v (p.legTour v ..) (leg_off P N j) _
    (patchLight _ _ _ (air_cont T b)) (fun _ _ => rfl)


lemma song N f j :
    (tape A.toVenue o (h.pod j).coat).Has
      ((P.run N).song f j) (bigLeg P N j) (patchWeight T (tuneK T f)) :=
  wide_drum _ _ _ v (p.legTour v ..) (leg_off P N j) _
    (patchLight _ _ _ (tune_cont T f)) (fun i x => funext fun z =>
      mul_right_comm (Age.rt z) ((P.run N).stem j i x z) _)

end Bill
end OAI.NumberTheory.Langlands.BlochKato.SR.Show
