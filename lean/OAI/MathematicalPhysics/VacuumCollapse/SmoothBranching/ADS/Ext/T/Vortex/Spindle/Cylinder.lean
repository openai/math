module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle.Angular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Profile cylinder

Transverse coordinate x in K and angle θ in turns. We continue to
work with real components, including for Fourier coefficients.

For landmarks and the comparison to ADS `ttorus`'s profile inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

attribute [local instance] Radii.seedSpec

variable [Request] [Design] [Block] [Ridge] [Radii.Seed]
variable [TransferTheory] [RenderIntegrationTheory]
  [ArcTheory] [GenericTheory] [IntegrationTheory] [FilterTheory] [ElemTheory]

-- We use these theories as a package throughout the solver.

set_option linter.unusedSectionVars false

variable {σ : Strip} {p : ℝ}

section

variable [FourierTheory]
open scoped ComplexConjugate

/-- Real component (false: real part, true: imaginary part). -/
def part (b : Bool) (z : KC) := cond b z.im z.re

def twist (b : Bool) : K := cond b (-1) 1

theorem part_zero (b) : part b 0 = 0 := by cases b <;> simp [part]
theorem part_add (b z y) : part b (z+y) = part b z + part b y := by cases b <;> simp [part]
theorem part_sub (b z y) : part b (z-y) = part b z - part b y := by cases b <;> simp [part]
theorem part_scale (b) (a : K) (z) : part b (a • z) = a * part b z := by cases b <;> simp [part]
theorem part_conj (b z) : part b (conj z) = twist b * part b z := by
  cases b <;> simp [part, twist]

def partMap (b : Bool) : KC →ₗ[K] K where
  toFun := part b
  map_add' := part_add b
  map_smul' := part_scale b

theorem part_arc (b) {f} (h : Arc f) : Arc (fun t => part b (f t)) := by
  cases b
  · exact h.re
  · exact h.im

theorem part_price (b) {z} (h : Price p z) : Price p (part b z) := by
  cases b
  · exact h.re
  · exact h.im

theorem part_lifts (b) {A R : Type} [Reps A R] {f : A → KC} {U} (h : LiftsOn f U) :
    LiftsOn (fun a => part b (f a)) U := by
  cases b
  · exact h.re
  · exact h.im

theorem part_ext {z y} (h : ∀ b, part b z = part b y) : z = y :=
  KC.ext (h false) (h true)

abbrev Cylinder := K → K → KC

/-- Ring profiles after stripping carrier wave and half-density. -/
structure Fine (f : Cylinder) : Prop where
  period (x) : PeriodicZ (f x)
  lifts : Lifts (Function.uncurry f)
  hol (x) : Hol (Function.uncurry f) (disc 0 x)
  far {x} : ¬Price 0 x → ∀ θ, f x θ = 0

def Clear (f : Cylinder) : Prop := ∀ x θ, f x (-θ) = conj (f x θ)

/-- Angular Fourier coefficient, as a real profile. -/
@[no_expose] def threadAt (b : Bool) (f : Cylinder) (m : K) : Profile :=
  fun x => part b (fourierCoeffZ (f x) m)

theorem threadAt_eq (b f m x) : threadAt b f m x = part b (fourierCoeffZ (f x) m) := by rfl

theorem threadAt_add (b f g m) :
    threadAt b (f+g) m = threadAt b f m + threadAt b g m := by
  funext x
  simp only [Pi.add_apply, threadAt_eq]
  rw [show f x + g x = (fun θ => f x θ + g x θ) from rfl, fourierCoeffZ_add, part_add]

theorem threadAt_scale (b) (a : K) (f m) : threadAt b (a • f) m = a • threadAt b f m := by
  funext x
  change part _ (fourierCoeffZ (fun θ => a • f x θ) m) = _
  rw [fourierCoeffZ_smul_k, part_scale]
  rfl

namespace Fine
variable {f g : Cylinder}

theorem slice (h : Fine f) (x) : Lifts (f x) :=
  h.lifts.comp ((LiftsOn.const x).pair .id) (fun _ _ => trivial)

theorem angle (h : Fine f) (x θ) : Hol (f x) (disc 0 θ) :=
  fun _ c m => h.hol (x, θ) ((Arc.const x).pair c) (fun _ ht => by rw [disc_prod]; exact ⟨mem_disc_self, m ht⟩)

theorem zero : Fine 0 :=
  ⟨fun _ _ _ _ => rfl, .const _, fun _ => .const _, fun _ _ => rfl⟩

theorem add (h : Fine f) (k : Fine g) : Fine (f+g) where
  period x _ m hm := congrArg₂ (·+·) (h.period x _ m hm) (k.period x _ m hm)
  lifts := h.lifts.add k.lifts
  hol x := (h.hol x).add (k.hol x)
  far e _ := by simp [h.far e, k.far e]

theorem scale (h : Fine f) (a : K) : Fine (a • f) where
  period x _ m hm := congrArg (a • ·) (h.period x _ m hm)
  lifts := (LiftsOn.const a).smul h.lifts
  hol x := (Hol.const a).smul (h.hol x)
  far e _ := by simp [h.far e]

theorem finite (h : Fine f) : ∃ p, Price p f := by
  have a : CompactZ (boxZ (-rim) rim).set := MeasureZ.Finite.compact_set
  have b : CompactZ (unitZ.set : Set K) := MeasureZ.Finite.compact_set
  obtain ⟨p, e⟩ := (a.prod b).exists_price_image (h.lifts.restrict _)
  refine ⟨p, fun x θ => ?_⟩
  by_cases hx : Price 0 x
  · have u : (x, θ-θ.floor) ∈ (boxZ (-rim) rim).set ×ˢ unitZ.set := by
      rw [boxZ_set_k, unitZ_set_k]
      exact ⟨Set.Icc_subset_uIcc (abs_le.mp (rim_far hx).le),
        sub_nonneg.mpr θ.floor_le, (sub_lt_iff_lt_add'.mpr θ.lt_floor_add_one).le⟩
    rw [← sub_add_cancel θ θ.floor, h.period _ _ _ (cartInt_k.mpr (.floor _))]
    exact e _ u
  rw [h.far hx]
  exact .zero

theorem thread_far (h : Fine f) (b) {m} (hm : IntK m) (hfar : ¬Price 0 m) :
    threadAt b f m = 0 := by
  funext x
  have z : fourierCoeffZ (f x) m = 0 := by
    by_contra e
    apply hfar
    simpa using (hol_iff_fourierCoeffZ (h.slice x) (h.period x)).mp
      (h.angle x) m (cartInt_k.mpr hm) e
  rw [threadAt_eq, z, part_zero]
  rfl

theorem thread_lifts (h : Fine f) (b) : Lifts (Function.uncurry (threadAt b f)) := by
  apply part_lifts
  apply liftsOn_fourierCoeffZ (k := Prod.fst) _ LiftsOn.id.fst
  exact h.lifts.comp (LiftsOn.id.fst.snd.pair LiftsOn.id.snd) (fun _ _ => trivial)

theorem thread_price (h : Fine f) (hp : Price p f) (b m) :
    Price p (threadAt b f m) :=
  fun x => part_price b (price_fourierCoeffZ ((h.slice x).restrict _) (fun _ _ => hp x _) m)

theorem thread_fleet (h : Fine f) (b) {m} (hm : IntK m) :
    Fleet (threadAt b f m) where
  lifts := (h.thread_lifts b).comp ((LiftsOn.const m).pair .id) (fun _ _ => trivial)
  hol x := by
    intro c hc g
    have u (θ) : Arc (fun t => f (c t) θ) :=
      h.hol (x, θ) (hc.pair (.const _)) (fun _ ht => by rw [disc_prod]; exact ⟨g ht, mem_disc_self⟩)
    exact part_arc b ((arc_iff_fourierCoeffZ (fun _ _ => h.slice _) (fun _ _ => h.period _)).mp
      u _ (cartInt_k.mpr hm))
  far hx := by rw [threadAt_eq, funext (h.far hx), fourierCoeffZ_zero, part_zero]

theorem clear_iff (h : Fine f) :
    Clear f ↔ ∀ m, IntK m → threadAt true f m = 0 := by
  constructor
  · intro g m hm; funext x
    have z := conj_fourierCoeffZ (f x) m
    rw [← funext (g x), fourierCoeffZ_reflect (h.slice x) (h.period x) (cartInt_k.mpr hm.neg),
      neg_neg] at z
    have e := congrArg KC.im z
    rw [KC.conj_im] at e
    exact neg_eq_self.mp e
  intro g x θ
  suffices (fun y => f x (-y)) = fun y => conj (f x y) from congrFun this θ
  refine fourierCoeffZ_inj ((h.slice x).comp LiftsOn.id.neg (fun _ _ => trivial))
    (fun y k hk => by rw [neg_add, h.period _ _ _ hk.neg]) (h.slice x).conj
    (fun y k hk => by rw [h.period _ _ _ hk]) (fun k hk => ?_)
  have t := conj_fourierCoeffZ (f x) (-k)
  rw [neg_neg] at t
  rw [← t, fourierCoeffZ_reflect (h.slice x) (h.period x) hk]
  have e : (fourierCoeffZ (f x) (-k)).im = 0 := congrFun (g _ (cartInt_k.mp hk.neg)) x
  exact KC.ext (by simp) (by simp [e])

end Fine

/-! ## Synthesis -/

abbrev Spool := Bool → K → Profile

def integerSet : Set K := gridZ.set

theorem int_mem {m} : m ∈ integerSet ↔ IntK m := mem_gridZ_set.trans cartInt_k

structure Band (u : Spool) : Prop where
  fleet (b) {m} : IntK m → Fleet (u b m)
  lifts (b) : LiftsOn (Function.uncurry (u b)) (integerSet ×ˢ Set.univ)
  far (b) {m} : IntK m → ¬Price 0 m → u b m = 0

def shade (u : Spool) (x m : K) := KC.mk (u false m x) (u true m x)
def sew (u : Spool) : Cylinder := fun x => synthZ (shade u x)

namespace Band
variable {u : Spool}

theorem shade_lifts (h : Band u) :
    LiftsOn (Function.uncurry (shade u)) (Set.univ ×ˢ gridZ.set) :=
  ((h.lifts false).mk (h.lifts true)).comp (LiftsOn.id.snd.pair LiftsOn.id.fst)
    (fun _ hz => ⟨hz.2, trivial⟩)

theorem slice (h : Band u) (x) : LiftsOn (shade u x) gridZ.set :=
  h.shade_lifts.comp ((LiftsOn.const _).pair .id) (fun _ hm => ⟨trivial, hm⟩)

theorem supported (h : Band u) (x m) (hm : CartInt m) (g : shade u x m ≠ 0) : Price 0 m := by
  by_contra t; apply g
  exact KC.ext (by simp [shade, h.far false (cartInt_k.mp hm) t])
    (by simp [shade, h.far true (cartInt_k.mp hm) t])

theorem thread_sew (h : Band u) (b) {m} (hm : IntK m) :
    threadAt b (sew u) m = u b m := by
  funext x
  rw [threadAt_eq, sew, fourierCoeffZ_synthZ (h.slice x) ⟨_, h.supported x⟩
    (cartInt_k.mpr hm)]
  cases b <;> simp [shade, part]

theorem price_sew (h : Band u) (hp : ∀ b m, IntK m → Price p (u b m)) :
    Price p (sew u) := by
  intro x θ
  have g (m) (hm : CartInt m) : Price p (shade u x m) := by
    simp only [shade, price_kc_iff, KC.mk_re, KC.mk_im]
    exact ⟨hp _ _ (cartInt_k.mp hm) x, hp _ _ (cartInt_k.mp hm) x⟩
  rw [sew]
  simpa using price_synthZ (h.slice x) (h.supported x) g θ

theorem fine (h : Band u) : Fine (sew u) where
  period _ := periodicZ_synthZ _
  lifts := liftsOn_synthZ (g := fun z : K × K => shade u z.1)
    (h.shade_lifts.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hz => ⟨trivial, hz.2⟩))
    ⟨_, fun _ _ => h.supported _⟩ LiftsOn.id.snd
  far {x} hx θ := by
    rw [sew, synthZ_apply, ← integralZ_zero (gridZ : MeasureZ K)]
    apply integralZ_congr
    intro m hm
    have z : shade u x m = 0 := by
      apply KC.ext <;> simp [shade, (h.fleet _ (int_mem.mp hm)).far hx]
    simp only [z, smul_zero]
  hol z := by
    rw [disc_prod]
    intro c hc g
    change Arc (fun t => synthZ (shade u (c t).1) (c t).2)
    simp only [synthZ_apply, waveZ, pairZ_k, smul_eq_mul]
    apply arc_integralZ
    · intro m hm
      by_cases e : Price 0 m
      · have v b := (h.fleet b (int_mem.mp hm)).hol z.1 hc.fst (fun _ ht => (g ht).1)
        apply Arc.mul _ ((v false).mk (v true))
        apply Arc.wave ((Arc.const m).mul hc.snd)
        intro t ht
        have a : Price 0 ((c t).2 - (c 0).2) :=
          Price.sub_trans (High.price (g ht).2) (Price.sub_symm (High.price (g zero_mem_delta).2))
        rw [← mul_sub]; simpa using e.mul a
      · refine (Arc.const (0 : KC)).congr (fun t _ => ?_)
        have e' : shade u (c t).1 m = 0 :=
          by_contra fun a => e (h.supported _ _ (cartInt_k.mpr (int_mem.mp hm)) a)
        rw [e', mul_zero]
    · intro t _
      exact (((LiftsOn.id.mul (.const _)).wave).mul (h.slice _)).integrable_gridZ
        ⟨_, fun _ hm e => h.supported _ _ hm (right_ne_zero_of_mul e)⟩

end Band

theorem Fine.ext {f g} (hf : Fine f) (hg : Fine g)
    (h : ∀ b m, IntK m → threadAt b f m = threadAt b g m) : f = g :=
  funext fun x => fourierCoeffZ_inj (hf.slice x) (hf.period x) (hg.slice x) (hg.period x)
    (fun m hm => part_ext (fun b => congrFun (h b m (cartInt_k.mp hm)) x))

end

/-!
# Modewise operators on the profile cylinder

We work in blocks: center (separately real part with auxiliaries,
and imaginary part) and sides (a pair m, -m, separately real and
imaginary). Operators may change at m=1.
-/

section

variable [FourierTheory]
open Orbit (Two comb)

abbrev Rack := Hand → Cylinder
abbrev Cache := Rack × Palette

def Ready (y : Cache) := ∀ i, Fine (y.1 i)
def ClearAll (y : Cache) := ∀ i, Clear (y.1 i)

def atMode (y : Cache) (b : Bool) (m : K) : PairProfile :=
  fun i => threadAt b (y.1 i) m

def front (y : Cache) : Target := (atMode y false 0, y.2)
def back (y : Cache) := atMode y true 0
def both (b : Bool) (y : Cache) (m : K) : Two := (atMode y b m, atMode y b (-m))

structure Loom where
  center : Target → Target
  imag : PairProfile → PairProfile
  edge : Bool → Bool → K → Two → Two

structure Loom.Good (w : Loom) (d : ℝ) : Prop where
  center : Gain target target solo d (fun _ => w.center)
  imag : Gain canv canv solo d (fun _ => w.imag)
  edge (b r) : Gain comb comb (belt (Orbit.range r)) d (w.edge b r)

def first (m : K) : Bool := decide (m = 1)

namespace Loom

open Classical in
def patch (w : Loom) (b : Bool) (m : K) (y : Two) :=
  if Price 0 m then w.edge b (first m) m y else 0

def posPair (w : Loom) (b : Bool) (y : Cache) (m : K) :=
  w.patch b m (both b y m)

def centerline (w : Loom) (y : Cache) (b : Bool) :=
  cond b (w.imag (back y)) (w.center (front y)).1

def line (w : Loom) (y : Cache) (b : Bool) (m : K) :=
  if 0 < m then (w.posPair b y m).1
  else if m < 0 then (w.posPair b y (-m)).2
  else w.centerline y b

@[no_expose] def weave (w : Loom) (y : Cache) : Cache :=
  (fun i => sew (fun b m => w.line y b m i), (w.center (front y)).2)

end Loom

theorem to_range {m} (hm : IntK m) (g : 0 < m) : Orbit.range (first m) m := by
  by_cases h : m = 1
  · simp [h, Orbit.range, first]
  · have v : 1 ≤ m := by simpa using IntK.zero.add_one_le hm g
    have t := IntK.one.add_one_le hm (lt_of_le_of_ne v (Ne.symm h))
    rw [one_add_one_eq_two] at t
    simpa [Orbit.range, first, h]

variable {y z : Cache}

namespace Ready

theorem plus (h : Ready y) (g : Ready z) (a : K) :
    Ready (a • y + z) := fun i => ((h i).scale a).add (g i)

theorem finite (h : Ready y) : ∃ p, Price p y := by
  choose p hp using fun i => (h i).finite
  obtain ⟨q, hq⟩ := (Set.finite_range p).bddBelow
  obtain ⟨r, hr⟩ := paints.finite (show paints.nice y.2 from fun _ => trivial)
  exact ⟨min q r, fun i => (hp i).mono ((min_le_left ..).trans (hq (Set.mem_range_self i))),
    hr.mono (min_le_right ..)⟩

theorem nice (h : Ready y) (b) {m} (hm : IntK m) : canv.nice (atMode y b m) :=
  fun i => (h i).thread_fleet b hm

theorem price (h : Ready y) (hp : Price p y) (b m) : Price p (atMode y b m) :=
  fun i => (h i).thread_price (hp.1 i) b m

theorem read (h : Ready y) (b) {f U} (hf : LiftsOn f U) :
    canv.read U (fun a => atMode y b (f a)) :=
  fun i => ((h i).thread_lifts b).comp
    ((hf.comp LiftsOn.id.fst (fun _ hz => hz.1)).pair LiftsOn.id.snd)
    (fun _ _ => trivial)

theorem far (h : Ready y) (b) {m} (hm : IntK m) (e : ¬Price 0 m) : atMode y b m = 0 :=
  funext fun i => (h i).thread_far b hm e

theorem front_nice (h : Ready y) : target.nice (front y) :=
  ⟨h.nice false .zero, fun _ => trivial⟩
theorem back_nice (h : Ready y) : canv.nice (back y) := h.nice _ .zero

theorem both_nice (h : Ready y) (b) {m} (hm : IntK m) : comb.nice (both b y m) :=
  ⟨h.nice b hm, h.nice b hm.neg⟩

theorem both_far (h : Ready y) (b) {m} (hm : IntK m) (e : ¬Price 0 m) : both b y m = 0 :=
  Prod.ext (h.far b hm e) (h.far b hm.neg (fun g => e (by simpa using g.neg)))

theorem both_price (h : Ready y) (hp : Price p y) (b m) : Price p (both b y m) :=
  ⟨h.price hp b m, h.price hp b (-m)⟩

end Ready

section
variable {A B H : Type} [AddCommGroup A] [Prices A] [Module K A]
  [AddCommGroup B] [Prices B] [Module K B] {I : Channel H}
  {S : Screen A} {T : Screen B} {d : ℝ} {f : H → A → B} {m : H}

theorem Gain.nice (g : Gain S T I d f) (hm : I.ok m) {u} (h : S.nice u) : T.nice (f m u) :=
  let ⟨_, p⟩ := S.finite h
  (g.point hm h p).1

theorem Gain.zero (g : Gain S T I d f) (hm : I.ok m) : f m 0 = 0 := by
  simpa using g.line hm S.zero S.zero 0 0

theorem Gain.affine (g : Gain S T I d f) (hm : I.ok m) {u v}
    (h : S.nice u) (k : S.nice v) (a : K) :
    f m (a • u + v) = a • f m u + f m v := by
  simpa using g.line hm h k a 1

end

variable {g : Loom} {d : ℝ}

namespace Loom.Good

theorem patch_gain (h : g.Good d) (b) {m} (hm : IntK m) (pos : 0 < m) :
    Gain comb comb solo d (fun _ => g.patch b m) := by
  intro σ _ p f _ hf
  by_cases t : Price 0 m
  · simp only [patch, ite_eq_left t]
    exact h.edge b (first m) ((belt _).holds σ ⟨t, to_range hm pos⟩) hf
  · simp only [patch, ite_eq_right t]; exact .zero

theorem line_nice (h : g.Good d) (hy : Ready y) (b) {m} (hm : IntK m) :
    canv.nice (g.line y b m) := by
  unfold line
  split_ifs with t t
  · exact ((h.patch_gain b hm t).nice (m := ()) trivial (hy.both_nice b hm)).1
  · exact ((h.patch_gain b hm.neg (neg_pos.mpr t)).nice (m := ()) trivial
      (hy.both_nice b hm.neg)).2
  cases b
  · exact (h.center.nice (m := ()) trivial hy.front_nice).1
  · exact h.imag.nice (m := ()) trivial hy.back_nice

theorem line_price (h : g.Good d) (hy : Ready y) (hp : Price p y) (b) {m} (hm : IntK m) :
    Price (p+d) (g.line y b m) := by
  unfold line
  split_ifs with t t
  · exact ((h.patch_gain b hm t).point (m := ()) trivial
      (hy.both_nice b hm) (hy.both_price hp b m)).2.1
  · exact ((h.patch_gain b hm.neg (neg_pos.mpr t)).point (m := ()) trivial
      (hy.both_nice b hm.neg) (hy.both_price hp b _)).2.2
  cases b
  · exact (h.center.point (m := ()) trivial hy.front_nice ⟨hy.price hp false 0, hp.2⟩).2.1
  · exact (h.imag.point (m := ()) trivial hy.back_nice (hy.price hp _ _)).2

end Loom.Good

/-! ### Liftability through the edge of frequency support

Only apply the solver where Price 0 holds. That's an external cutoff.
To show liftability, run two detections in parallel: the input vanishes
to high price (so we can output zero up to high price error), or the
input is nonzero (so we're in the band). -/

structure Glues {A : Type} [AddCommGroup A] [Prices A] [Module K A]
    (S : Screen A) : Prop where
  mono {U f V} : S.read U f → V ⊆ U → S.read V f
  detects {U f} : (∀ x ∈ U, S.nice (f x)) → S.read U f → DetectOn U (fun x => f x ≠ 0)
  tiny {U f} : (∀ x ∈ U, S.nice (f x)) → S.read U f → ∀ p, ∃ P, DetectOn U P ∧
    ∀ x ∈ U, (f x = 0 → P x) ∧ (P x → Price p (f x))
  assemble {U f} : (∀ p, ∃ P : Bool → K → Prop,
      (∀ b, DetectOn U (P b)) ∧ (∀ x ∈ U, ∃ b, P b x) ∧
      ∀ b, ∃ g, S.read {x | x ∈ U ∧ P b x} g ∧ ∀ x ∈ U, P b x → Price p (g x - f x)) →
    S.read U f

theorem cloth_glues : Glues cloth where
  mono h e := LiftsOn.mono h (fun _ hz => ⟨e hz.1, hz.2⟩)
  detects _ h :=
    ((DetectOn.ne h (.const 0)).exists_cart).congr (fun _ _ => Function.ne_iff.symm)
  tiny {_ f} n h p := by
    refine ⟨fun x => ∀ y ∈ Set.Icc (-rim) rim, High p (f x y), ?_, ?_⟩
    · exact (DetectOn.high (LiftsOn.mono h (fun _ hz => ⟨hz.1, trivial⟩)) _).forall_Icc
    · refine fun x hx => ⟨fun e y _ => by rw [e]; exact High.zero, fun g y => ?_⟩
      by_cases v : Price 0 y
      · exact (g y (abs_le.mp (rim_far v).le)).price
      · rw [Fleet.far (n x hx) v]; exact .zero
  assemble h := by
    apply LiftsOn.glue_approx Bool
    intro p
    obtain ⟨P, d, c, e⟩ := h p
    refine ⟨fun b z => P b z.1, fun b => (d b).comp LiftsOn.id.fst (fun _ hz => hz.1),
      fun _ hz => c _ hz.1, fun b => ?_⟩
    obtain ⟨f, v, t⟩ := e b
    exact ⟨_, LiftsOn.mono v (fun _ hz => ⟨⟨hz.1.1, hz.2⟩, trivial⟩),
      fun _ hz u => t _ hz.1 u _⟩

theorem canv_glues : Glues canv where
  mono h e i := cloth_glues.mono (h i) e
  detects n h :=
    (DetectOn.exists_countable (fun i => cloth_glues.detects (fun x hx => n x hx i) (h i))).congr
      (fun _ _ => Function.ne_iff.symm)
  tiny n h p := by
    choose P d c using fun i => cloth_glues.tiny (fun x hx => n x hx i) (h i) p
    exact ⟨_, .forall_finite d, fun x hx => ⟨fun e i => (c i x hx).1 (congrFun e i),
      fun e i => (c i x hx).2 (e i)⟩⟩
  assemble h i := by
    apply cloth_glues.assemble
    intro p
    obtain ⟨P, d, c, e⟩ := h p
    exact ⟨P, d, c, fun b => let ⟨_, v, t⟩ := e b; ⟨_, v i, fun x hx u => t x hx u i⟩⟩

theorem comb_glues : Glues comb where
  mono h e := ⟨canv_glues.mono h.1 e, canv_glues.mono h.2 e⟩
  detects n h :=
    ((canv_glues.detects (fun x hx => (n x hx).1) h.1).or
      (canv_glues.detects (fun x hx => (n x hx).2) h.2)).congr
        (fun _ _ => by simp [Ne, Prod.ext_iff, imp_iff_not_or])
  tiny n h p := by
    obtain ⟨_, d, c⟩ := canv_glues.tiny (fun x hx => (n x hx).1) h.1 p
    obtain ⟨_, e, v⟩ := canv_glues.tiny (fun x hx => (n x hx).2) h.2 p
    exact ⟨_, d.and e, fun x hx => ⟨fun z =>
      ⟨(c x hx).1 (congrArg Prod.fst z), (v x hx).1 (congrArg Prod.snd z)⟩,
      fun z => ⟨(c x hx).2 z.1, (v x hx).2 z.2⟩⟩⟩
  assemble h := by
    constructor
    · apply canv_glues.assemble
      intro p; obtain ⟨P, d, c, e⟩ := h p
      exact ⟨P, d, c, fun b => let ⟨_, v, t⟩ := e b; ⟨_, v.1, fun x hx u => (t x hx u).1⟩⟩
    · apply canv_glues.assemble
      intro p; obtain ⟨P, d, c, e⟩ := h p
      exact ⟨P, d, c, fun b => let ⟨_, v, t⟩ := e b; ⟨_, v.2, fun x hx u => (t x hx u).2⟩⟩

namespace Glues
variable {A : Type} [AddCommGroup A] [Prices A] [Module K A] [PriceGroup A]
  {S : Screen A} {U : Set K} {P Q : K → Prop} {f j : K → A}

theorem congr (_ : Glues S) (h : S.read U f) (e : ∀ x ∈ U, f x = j x) :
    S.read U j :=
  S.glue (fun _ => h) (fun _ => .of_forall fun _ x hx => by rw [e _ hx, sub_self]; exact .zero)

theorem branch (s : Glues S) (h : DetectOn U P) (k : DetectOn U Q)
    (g : ∀ x ∈ U, P x ∨ Q x)
    (hp : S.read {x | x ∈ U ∧ P x} f) (hq : S.read {x | x ∈ U ∧ Q x} f) :
    S.read U f := by
  apply s.assemble
  intro p
  refine ⟨fun b => cond b Q P, ?_, fun x hx =>
    (g x hx).elim (fun p => ⟨false, p⟩) (fun q => ⟨true, q⟩),
    fun b => ⟨f, ?_, fun _ _ _ => by rw [sub_self]; exact .zero⟩⟩
  · rintro (_|_); exact h; exact k
  · cases b; exact hp; exact hq

end Glues

namespace Loom.Good

def groupTest (U : Set K) : Strip :=
  ⟨U, True, fun _ _ _ => False, fun _ _ => False⟩

variable {U : Set K} {f : K → K}

/-- Positive-side lift within a frequency range. -/
theorem edge_read (h : g.Good d) (b r) (hy : Ready y)
    (hf : LiftsOn f U)
    (hu : ∀ a ∈ U, IntK (f a) ∧ 0 < f a ∧ first (f a) = r) :
    comb.read U (fun a => g.posPair b y (f a)) := by
  let e a := both b y (f a)
  have good (a) (ha : a ∈ U) : comb.nice (e a) := hy.both_nice b (hu a ha).1
  have read : comb.read U e := ⟨hy.read _ hf, hy.read _ hf.neg⟩
  apply comb_glues.assemble
  intro p
  obtain ⟨P, u, k⟩ := comb_glues.tiny good read (p-d)
  refine ⟨fun z a => cond z (e a ≠ 0) (P a), ?_, ?_, ?_⟩
  · rintro (_|_)
    · exact u
    · exact comb_glues.detects good read
  · intro a ha; by_cases t : e a = 0
    · exact ⟨false, (k a ha).1 t⟩
    · exact ⟨true, t⟩
  · rintro (_|_)
    · refine ⟨_, comb.flat comb.zero, fun a ha l => ?_⟩
      have s := ((h.patch_gain b (hu a ha).1 (hu a ha).2.1).point
        (m := ()) trivial (good a ha) ((k a ha).2 l)).2
      rw [sub_add_cancel] at s
      rw [zero_sub]
      exact s.neg
    · let D := {a | a ∈ U ∧ e a ≠ 0}
      have on (a) (ha : a ∈ D) : Price 0 (f a) :=
        by_contra fun t => ha.2 (hy.both_far b (hu a ha.1).1 t)
      have hm : (belt (Orbit.range r)).test (groupTest D).fixed f :=
        ⟨⟨fun _ => trivial, on _, fun _ => hf.mono (fun _ ha => ha.1),
           fun _ _ _ t => False.elim t⟩, fun a ha => by
          obtain ⟨i, p, r⟩ := hu a ha.1
          rw [← r]
          exact to_range i p⟩
      obtain ⟨_, py⟩ := hy.finite
      refine ⟨_, (h.edge b r hm (f := e)
        ⟨fun ha => good _ ha.1, fun _ => hy.both_price py _ _,
         fun _ => comb_glues.mono read (fun _ ha => ha.1), fun _ _ _ t => False.elim t⟩).read trivial,
        fun a ha ne => ?_⟩
      rw [posPair, patch, ite_eq_left (on a ⟨ha, ne⟩), (hu a ha).2.2]
      change Price p (_ - g.edge b r (f a) (e a))
      rw [sub_self]; exact .zero

theorem positive_read (h : g.Good d) (b) (hy : Ready y) (hf : LiftsOn f U)
    (hu : ∀ a ∈ U, IntK (f a) ∧ 0 < f a) :
    comb.read U (fun a => g.posPair b y (f a)) := by
  have lt : (1:K) < 2 := by norm_num
  apply comb_glues.branch (DetectOn.lt hf (.const 2)) (DetectOn.lt (.const 1) hf)
    (fun _ _ => (lt_or_ge _ _).imp_right (lt.trans_le ·))
  · apply h.edge_read b true hy (hf.mono (fun _ ha => ha.1))
    intro a ha
    obtain ⟨i, p⟩ := hu a ha.1
    refine ⟨i, p, ?_⟩
    have u := to_range i p
    cases t : first (f a)
    · rw [t] at u; exact False.elim (not_le_of_gt ha.2 u)
    · rfl
  · apply h.edge_read b false hy (hf.mono (fun _ ha => ha.1))
    intro a ha
    exact ⟨(hu a ha.1).1, (hu a ha.1).2, by simp [first, ne_of_gt ha.2]⟩

theorem line_read (h : g.Good d) (hy : Ready y) (b) :
    canv.read integerSet (g.line y b) := by
  apply canv_glues.branch (DetectOn.lt (.const 0) .id) (DetectOn.lt .id (.const 1))
    (fun _ _ => (lt_or_ge _ _).imp_right (fun v => v.trans_lt zero_lt_one))
  · apply canv_glues.congr (h.positive_read b hy .id
      (fun _ ha => ⟨int_mem.mp ha.1, ha.2⟩)).1
    intro a ha; rw [line, ite_eq_left ha.2]
  · apply canv_glues.branch (DetectOn.lt .id (.const 0)) (DetectOn.lt (.const (-1)) .id)
      (fun _ _ => (lt_or_ge _ _).imp_right (lt_of_lt_of_le (by simp) ·))
    · apply canv_glues.congr (h.positive_read b hy LiftsOn.id.neg
        (fun _ ha => ⟨(int_mem.mp ha.1.1).neg, neg_pos.mpr ha.2⟩)).2
      intro a ha; rw [line, ite_eq_right (asymm ha.2), ite_eq_left ha.2]
    · apply canv_glues.congr (canv.flat (h.line_nice hy b IntK.zero))
      intro a ha
      have t := int_mem.mp ha.1.1
      have l := (IntK.one.neg).add_one_le t ha.2
      have u := t.add_one_le .one ha.1.2
      simp at l u
      rw [le_antisymm u l]

theorem band (h : g.Good d) (hy : Ready y) (i) :
    Band (fun b m => g.line y b m i) where
  fleet b {_} hm := h.line_nice hy b hm i
  lifts b := h.line_read hy b i
  far b {m} _ e := by
    have j : ¬Price 0 (-m) := fun t => e (by simpa using t.neg)
    have ne : m ≠ 0 := by intro t; apply e; rw [t]; exact .zero
    rcases ne.lt_or_gt with l|l
    · rw [line, ite_eq_right (asymm l), ite_eq_left l, posPair, patch, ite_eq_right j]
      rfl
    · rw [line, ite_eq_left l, posPair, patch, ite_eq_right e]
      rfl

/-! ### Properties on the full cylinder -/

theorem ready (h : g.Good d) (hy : Ready y) : Ready (g.weave y) :=
  fun i => (h.band hy i).fine

theorem readback (h : g.Good d) (hy : Ready y) (b) {m} (hm : IntK m) :
    atMode (g.weave y) b m = g.line y b m :=
  funext fun i => (h.band hy i).thread_sew b hm

theorem price (h : g.Good d) (hy : Ready y) (hp : Price p y) :
    Price (p+d) (g.weave y) :=
  ⟨fun i => (h.band hy i).price_sew (fun b _ hm => h.line_price hy hp b hm i),
   (h.center.point (m := ()) trivial hy.front_nice ⟨hy.price hp false 0, hp.2⟩).2.2⟩

theorem front_read (h : g.Good d) (hy : Ready y) :
    front (g.weave y) = g.center (front y) := by
  refine Prod.ext ?_ rfl
  change atMode _ false 0 = _
  simp [h.readback hy false IntK.zero, line, centerline]

theorem back_read (h : g.Good d) (hy : Ready y) :
    back (g.weave y) = g.imag (back y) := by
  rw [back, h.readback hy _ .zero]
  simp [line, centerline]

theorem both_read (h : g.Good d) (hy : Ready y) (b) {m} (hm : IntK m) (pos : 0 < m) :
    both b (g.weave y) m = g.patch b m (both b y m) := by
  rw [both, h.readback hy _ hm, h.readback hy _ hm.neg]
  rw [line, ite_eq_left pos, line, ite_eq_right (asymm (neg_neg_of_pos pos)),
    ite_eq_left (neg_neg_of_pos pos), neg_neg]
  rfl

end Loom.Good

theorem Ready.by_mode (hy : Ready y) (hz : Ready z)
    (h : front y = front z) (k : back y = back z)
    (u : ∀ b m, IntK m → 0 < m → both b y m = both b z m) : y = z := by
  refine Prod.ext (funext fun i => (hy i).ext (hz i) (fun b m hm => ?_)) (congrArg (fun z : Target => z.2) h)
  rcases lt_trichotomy 0 m with g|g|g
  · exact congrFun (congrArg Prod.fst (u b m hm g)) i
  · subst m
    cases b
    · exact congrFun (congrArg Prod.fst h) i
    · exact congrFun k i
  · have e := congrFun (congrArg Prod.snd (u b (-m) hm.neg (neg_pos.mpr g))) i
    simp only [both, neg_neg] at e
    exact e

theorem Ready.clear_iff (hy : Ready y) :
    ClearAll y ↔ back y = 0 ∧ ∀ m, IntK m → 0 < m → both true y m = 0 := by
  constructor
  · intro h
    have e m (hm : IntK m) : atMode y true m = 0 :=
      funext fun i => (hy i).clear_iff.mp (h i) m hm
    exact ⟨e _ .zero, fun _ hm _ => Prod.ext (e _ hm) (e _ hm.neg)⟩
  · rintro ⟨a, b⟩ i
    refine (hy i).clear_iff.mpr fun m hm => ?_
    rcases lt_trichotomy 0 m with g|g|g
    · exact congrFun (congrArg Prod.fst (b m hm g)) i
    · subst m; exact congrFun a i
    · have e := congrFun (congrArg Prod.snd (b (-m) hm.neg (neg_pos.mpr g))) i
      simp only [both, neg_neg] at e
      exact e

theorem atMode_plus (y z : Cache) (a : K) (b m) :
    atMode (a • y + z) b m = a • atMode y b m + atMode z b m := by
  funext i
  change threadAt b (a • y.1 i + _) m = _
  rw [threadAt_add, threadAt_scale]
  rfl

theorem front_plus (y z : Cache) (a : K) :
    front (a • y + z) = a • front y + front z :=
  Prod.ext (atMode_plus y z a false 0) rfl
theorem back_plus (y z : Cache) (a : K) :
    back (a • y + z) = a • back y + back z :=
  atMode_plus ..
theorem both_plus (y z : Cache) (a : K) (b m) :
    both b (a • y + z) m = a • both b y m + both b z m :=
  Prod.ext (atMode_plus ..) (atMode_plus ..)

theorem Loom.Good.linear (h : g.Good d) (hy : Ready y) (hz : Ready z) (a : K) :
    g.weave (a • y + z) = a • g.weave y + g.weave z := by
  apply (h.ready (hy.plus hz a)).by_mode ((h.ready hy).plus (h.ready hz) a)
  · rw [h.front_read (hy.plus hz a), front_plus, front_plus, h.front_read hy, h.front_read hz]
    exact h.center.affine (m := ()) trivial hy.front_nice hz.front_nice a
  · rw [h.back_read (hy.plus hz a), back_plus, back_plus, h.back_read hy, h.back_read hz]
    exact h.imag.affine (m := ()) trivial hy.back_nice hz.back_nice a
  · intro b m hm p
    rw [h.both_read (hy.plus hz a) b hm p, both_plus, both_plus,
      h.both_read hy b hm p, h.both_read hz b hm p]
    exact (h.patch_gain b hm p).affine (m := ()) trivial
      (hy.both_nice b hm) (hz.both_nice b hm) a

theorem Loom.Good.clear (h : g.Good d) (hy : Ready y) (c : ClearAll y) :
    ClearAll (g.weave y) := by
  obtain ⟨a, b⟩ := hy.clear_iff.mp c
  rw [(h.ready hy).clear_iff, h.back_read hy, a]
  refine ⟨h.imag.zero (m := ()) trivial, fun m hm p => ?_⟩
  rw [h.both_read hy _ hm p, b m hm p]
  exact (h.patch_gain true hm p).zero (m := ()) trivial

end

/-!
# Council of cylinder inverses
-/

section
open scoped KArith

variable [FourierTheory]
open Orbit (Two comb)

def loss := -(v+v)

/-! ## Scalar -/

def monoMode (r : Bool) (k : ℕ) (hk : 1 ≤ k) (m : K) (f : PairProfile) : PairProfile :=
  fun i => unspin r i k hk m (f i)

def silent (k : ℕ) (hk : 1 ≤ k) := monoMode true k hk 0

def mono (k : ℕ) (hk : 1 ≤ k) : Loom where
  center x := (silent k hk x.1, 0)
  imag := silent k hk
  edge _ _ m y := (monoMode false k hk m y.1, monoMode false k hk (-m) y.2)

theorem mono_gain (r k hk) : Gain canv canv (belt (side r)) loss (monoMode r k hk) := by
  intro σ m p f hm hf
  exact .pi (fun i => (unspin_gain r i k hk hm (hf.slot i)).lower
    (by unfold loss; karith [vpos]))

theorem zero_ok : (belt (side true)).ok 0 := ⟨.zero, rfl⟩

theorem silent_gain (k hk) : Gain canv canv solo loss (fun _ => silent k hk) := by
  intro σ m p f _ hf
  exact mono_gain true k hk ((belt (side true)).holds σ zero_ok) hf

theorem mono_good (k hk) : (mono k hk).Good loss where
  center := by
    intro σ m p f hm hf
    exact (silent_gain k hk hm hf.fst).pair .zero
  imag := silent_gain ..
  edge _ r := by
    intro σ m p f hm hf
    exact (mono_gain false k hk (m := m)
      ⟨hm.1, fun _ ha => Orbit.lower (hm.2 _ ha)⟩ hf.fst).pair
      (mono_gain false k hk (m := fun a => -m a)
        ⟨hm.1.neg, fun _ ha => (Orbit.lower (hm.2 _ ha)).neg⟩ hf.snd)

variable {y : Cache}

theorem mono_zero (k hk) (hy : Ready y) (b i) :
    ∃ c, spin i k 0 (atMode ((mono k hk).weave y) b 0 i) =
      atMode y b 0 i + (if k = 1 then C c * F true i else 0) := by
  rw [(mono_good k hk).readback hy b .zero, Loom.line]
  simp only [lt_self_iff_false, ite_false]
  obtain ⟨c, e⟩ := unspin_solves true i k hk zero_ok (hy.nice b .zero i)
  simp only [true_and] at e
  exact ⟨c, by cases b <;> exact e⟩

theorem spin_zero (i) {k} (hk : 1 ≤ k) (m) : spin i k m 0 = 0 := by
  rw [spin, (L_gain true i hk).zero (m := ()) trivial]
  simp

theorem mono_ne (k hk) (hy : Ready y) (b) {m} (hm : IntK m) (ne : m ≠ 0) (i) :
    spin i k m (atMode ((mono k hk).weave y) b m i) = atMode y b m i := by
  have h := mono_good k hk
  by_cases pm : Price 0 m
  swap
  · rw [(h.ready hy).far b hm pm, hy.far b hm pm]
    exact spin_zero i hk m
  rw [h.readback hy b hm, Loom.line]
  rcases ne.lt_or_gt with t|t
  · rw [ite_eq_right (asymm t), ite_eq_left t, Loom.posPair, Loom.patch, ite_eq_left pm.neg]
    change spin _ _ _ (unspin false i _ _ (- -m) (atMode y _ (- -m) i)) = _
    rw [neg_neg]
    have low := Orbit.lower (to_range hm.neg (neg_pos.mpr t))
    have l := low.neg
    rw [neg_neg] at l
    obtain ⟨_, e⟩ := unspin_solves false i k hk ⟨pm, l⟩ (hy.nice b hm i)
    simpa using e
  · rw [ite_eq_left t, Loom.posPair, Loom.patch, ite_eq_left pm]
    obtain ⟨_, e⟩ := unspin_solves false i k hk ⟨pm, Orbit.lower (to_range hm t)⟩ (hy.nice b hm i)
    simp at e
    exact e

/-! ## Joint -/

def hub (x : Target) : Target :=
  (fun i => C t⁻¹ * x.1 i, x.2)

def separate (b : Bool) (x : Two) : Two :=
  (fun i => C 2⁻¹ * (x.1 i + C (twist b) * x.2 i),
   fun i => C 2⁻¹ * (x.1 i - C (twist b) * x.2 i))

def join (b : Bool) (x : Two) : Two :=
  (x.1 + x.2, fun i => C (twist b) * (x.1 i - x.2 i))

def joint : Loom where
  center x := axis (hub x)
  imag := silent 1 le_rfl
  edge b r m x := join b (Orbit.invert r m (separate b x))

theorem hub_pass {f} (h : Pass target σ p f) :
    Pass target σ (p-w) (fun a => hub (f a)) :=
  .pair (.pi fun i => ((Pass.scalar tprice.low.inv).wrap.paint (h.fst.slot i)).lower (by karith))
    (h.snd.lower (by karith [wpos]))

theorem twist_pass (b) : Pass coin σ.fixed 0 (fun _ => twist b) := by
  cases b
  · exact .scalar .one
  · exact .scalar Price.one.neg

theorem separate_pass (b) {f} (h : Pass comb σ p f) :
    Pass comb σ p (fun a => separate b (f a)) :=
  let k i := (twist_pass b).applyLeft (h.snd.slot i)
  .pair (.pi fun i => halfPass.applyLeft ((h.fst.slot i).add (k i)))
    (.pi fun i => halfPass.applyLeft ((h.fst.slot i).sub (k i)))

theorem join_pass (b) {f} (h : Pass comb σ p f) :
    Pass comb σ p (fun a => join b (f a)) :=
  .pair (h.fst.add h.snd)
    (.pi fun i => (twist_pass b).applyLeft ((h.fst.sub h.snd).slot i))

theorem joint_good : joint.Good loss where
  center := by
    intro σ m p f _ hf
    exact (axis_pass (hub_pass hf)).lower (by unfold loss; karith [vw, tau_pos])
  imag := silent_gain ..
  edge b r := by
    intro σ m p f hm hf
    exact join_pass b (Orbit.invert_gain r hm (separate_pass b hf))

/-- Jacobian times polarized density in these coordinates. -/
def mixed (z : Cache) (b : Bool) (m : K) (i : Hand) :=
  F true i * (atMode z b m i + C (twist b) * atMode z b (-m) i)

theorem mixed_zero (z i) :
    mixed z false 0 i = C 2 * (F true i * (front z).1 i) := by
  rw [mixed, neg_zero]
  change _ * (_ + C 1 * _) = C 2 * (F true i * atMode z false 0 i)
  rw [Cmul, one_smul, mul_add, Cmul, two_smul]

theorem mixed_imag (z i) : mixed z true 0 i = 0 := by
  simp [mixed, twist, Cmul]

theorem Ready.mixed_fleet (hy : Ready y) (b) {m} (hm : IntK m) (i) :
    Fleet (mixed y b m i) :=
  (F_fleet _ _).mul ((hy.nice b hm i).add ((hy.nice b hm.neg i).scaled _))

theorem joint_center (hy : Ready y) (i) :
    let z := joint.weave y
    spin i 1 0 (atMode z false 0 i) +
      C t * (wall (mixed z false 0 i.rev) - C (z.2 i)) * F true i = atMode y false 0 i ∧
    tot (mixed z false 0 i) = y.2 i := by
  intro z
  have n : target.nice (hub (front y)) :=
    ⟨fun j => (hy.front_nice.1 j).scaled _, hy.front_nice.2⟩
  obtain ⟨e, k⟩ := axis_solves n i
  rw [show axis (hub (front y)) = front z from (joint_good.front_read hy).symm] at e k
  rw [mixed_zero, mixed_zero, spin, shift_zero, Cmul 0, zero_smul, add_zero]
  refine ⟨?_, k⟩
  rw [mul_assoc, ← mul_add]
  change C t * (L _ _ _ ((front z).1 i) + (_ - C ((front z).2 i)) * _) = (front y).1 i
  rw [e]
  funext x
  simp [hub, mul_inv_cancel_left₀ tn]

theorem joint_phase (hy : Ready y) (i) :
    ∃ c, spin i 1 0 (atMode (joint.weave y) true 0 i) =
      atMode y true 0 i + C c * F true i := by
  change ∃ c, spin _ _ _ ((back (joint.weave y)) i) = _
  rw [joint_good.back_read hy]
  obtain ⟨c, e⟩ := unspin_solves true i 1 le_rfl zero_ok (hy.nice true .zero i)
  simp only [and_self, ite_true] at e
  exact ⟨c, e⟩

theorem join_separate (b x) : join b (separate b x) = x := by
  refine Prod.ext (funext fun i => funext fun r => ?_) (funext fun i => funext fun r => ?_)
  · simp [join, separate]; karith
  · cases b <;> simp [join, separate, twist] <;> karith

open Orbit (plusRow applyMix J flag)

theorem odd_neg (i m) : oddPart i 1 (-m) = -oddPart i 1 m := by simp [oddPart, step]
theorem even_neg (i m) : evenPart i 1 (-m) = evenPart i 1 m := by simp [evenPart, oddPart, step]

theorem spin_join (b) {x} (h : comb.nice x) (m i) :
    spin i 1 m ((join b x).1 i) =
      applyMix m x.1 x.2 i + applyMix m x.2 x.1 i ∧
    spin i 1 (-m) ((join b x).2 i) =
      C (twist b) * (applyMix m x.1 x.2 i - applyMix m x.2 x.1 i) := by
  have u : Fleet (x.1 i) := h.1 i
  have z : Fleet (x.2 i) := h.2 i
  simp only [join, spin, shift, odd_neg, even_neg, applyMix, Pi.add_apply,
    L_add _ _ le_rfl u z, L_scale _ _ le_rfl (u.sub z), L_sub _ _ le_rfl u z]
  constructor <;> funext r <;> simp <;> karith

theorem mixed_join (b z m x) (e : both b z m = join b x) (i) :
    mixed z b m i = C 2 * (F true i * x.1 i) ∧
    mixed z b (-m) i = C (twist b) * (C 2 * (F true i * x.1 i)) := by
  unfold mixed
  rw [neg_neg, show atMode z b m = _ from congrArg Prod.fst e,
    show atMode z b (-m) = _ from congrArg Prod.snd e]
  constructor <;> funext r <;> cases b <;> simp [join, twist] <;> karith

def signal (r : Bool) (p : K) (i : Hand) := C (flag r i * p) * fan true 1 * F true i

def send (y z : Cache) (b : Bool) (m p : K) :=
  ∀ i,
    spin i 1 m (atMode z b m i) + J m (mixed z b m i.rev) * F true i =
      atMode y b m i + signal (first m) p i ∧
    spin i 1 (-m) (atMode z b (-m) i) + J m (mixed z b (-m) i.rev) * F true i =
      atMode y b (-m) i + C (twist b) * signal (first m) p i

theorem of_rows (b z m p) {x n} (hx : comb.nice x)
    (e : both b z m = join b x) (g : both b y m = join b n)
    (h : ∀ i, plusRow m x.1 x.2 i = n.1 i + signal (first m) p i ∧
               applyMix m x.2 x.1 i = n.2 i) :
    send y z b m p := by
  intro i
  rw [show atMode z b m = _ from congrArg Prod.fst e,
      show atMode z b (-m) = _ from congrArg Prod.snd e,
      show atMode y b m = _ from congrArg Prod.fst g,
      show atMode y b (-m) = _ from congrArg Prod.snd g,
      (spin_join b hx m i).1, (spin_join b hx m i).2,
      (mixed_join b z m x e i.rev).1, (mixed_join b z m x e i.rev).2,
      Orbit.J_C (a := twist b)]
  obtain ⟨u, v⟩ := h i
  rw [plusRow] at u
  rw [eq_sub_of_add_eq u, v]
  simp only [join, Pi.add_apply]
  constructor <;> ring

theorem joint_side (hy : Ready y) (b) {m} (hm : IntK m) (pos : 0 < m) :
    ∃ p, send y (joint.weave y) b m p := by
  by_cases pm : Price 0 m
  · have ok : (belt (Orbit.range (first m))).ok m := ⟨pm, to_range hm pos⟩
    obtain ⟨_, py⟩ := hy.finite
    have n := (separate_pass b
      (Pass.hold (s := tip) (hy.both_nice b hm) (hy.both_price py b m))).nice tip_zero
    obtain ⟨p, r⟩ := Orbit.invert_solves ok n
    exact ⟨p, of_rows b _ m p ((Orbit.invert_gain _).nice ok n)
      (by rw [joint_good.both_read hy b hm pos, Loom.patch, ite_eq_left pm]; rfl)
      (join_separate ..).symm r⟩
  · have u : ¬Price 0 (-m) := fun h => pm (by simpa using h.neg)
    have hz := joint_good.ready hy
    have zero : J m 0 = 0 := by simpa using Orbit.J_sub m 0 0
    have c : C 0 = 0 := rfl
    refine ⟨0, fun i => ?_⟩
    simp [signal, c, mixed, hz.far b hm pm, hz.far b hm.neg u, hy.far b hm pm,
      hy.far b hm.neg u, zero, spin_zero i le_rfl]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle
