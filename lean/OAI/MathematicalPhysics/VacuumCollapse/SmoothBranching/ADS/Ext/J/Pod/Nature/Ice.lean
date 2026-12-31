module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Cold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Shared
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Nature.Migrations
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawNaturePoly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.RecipeSymphony
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Freezing the raw solution (natural operations)

The remaining naturality of the raw solve (ADS jbelt) is an
exact slow-envelope evaluation law.

* `Ice`: relation of freezing a spectrum by a character, to DC.
* Use for fields with a character varying with spacetime (also
  demodulate); and for readouts with the pure phase.
* Show the operation commutes with the jet and prism calculations
  on a shift-free degree face, through the recursion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Nature

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]

/-! ## Ice algebra -/

/-- Frozen result of transforming a beat spectrum. -/
structure Ice (s : Stage) (χ f g : Beat → KC) : Prop where
  dc (i) : i ≠ 0 → g i = 0
  val : g 0 = ∫ᶻ i, χ i * f i ∂s.beats

variable {s : Stage}

namespace Ice

variable {f g f' g' χ : Beat → KC}

theorem zero : Ice s χ 0 0 where
  dc _ _ := rfl
  val := by simp

theorem add (x : Ice s χ f f') (y : Ice s χ g g') :
    Ice s χ (f + g) (f' + g') where
  dc _ h := by rw [Pi.add_apply, x.dc _ h, y.dc _ h, add_zero]
  val := by simp only [Pi.add_apply, x.val, y.val, mul_add, integralZ_add]

theorem neg (x : Ice s χ f g) : Ice s χ (-f) (-g) where
  dc _ h := by rw [Pi.neg_apply, x.dc _ h, neg_zero]
  val := by simp only [Pi.neg_apply, x.val, mul_neg, integralZ_neg]

theorem sub (x : Ice s χ f f') (y : Ice s χ g g') :
    Ice s χ (f - g) (f' - g') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact x.add y.neg

theorem mul (x : Ice s χ f g) (z : KC) :
    Ice s χ (fun i => z * f i) (fun i => z * g i) where
  dc _ h := by rw [x.dc _ h, mul_zero]
  val := by simp only [x.val, mul_left_comm _ z, integralZ_mul_l]

theorem sum {ι : Type} {u v : ι → Beat → KC} (p : Finset ι)
    (h : ∀ j, Ice s χ (u j) (v j)) :
    Ice s χ (fun i => ∑ j ∈ p, u j i) (fun i => ∑ j ∈ p, v j i) := by
  classical
  induction p using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero
  | insert i p hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem mask {p : Beat → Prop} [DecidablePred p] (x : Ice s χ f g)
    (slow : ∀ i : Beat, i.1 ≠ 0 → f i = 0)
    (iff : ∀ i : Beat, i.1 = 0 → (p i ↔ p 0)) :
    Ice s χ (fun i => if p i then f i else 0) (fun i => if p i then g i else 0) where
  dc i ne := by simp only [x.dc i ne, ite_self]
  val := by
    have eq (i : Beat) : (if p i then f i else 0) = if p 0 then f i else 0 := by
      by_cases h : i.1 = 0
      · simp only [iff i h]
      · simp only [slow i h, ite_self]
    simp only [eq]
    split
    · exact x.val
    · simp

variable [GenericTheory]

theorem same (one : χ 0 = 1) (dc : ∀ i, i ≠ 0 → f i = 0) :
    Ice s χ f f where
  dc := dc
  val := by
    rw [s.counts_beats.single (zero_mem_beats s), one, one_mul]
    exact fun _ _ ne => mul_eq_zero_of_right _ (dc _ ne)

theorem held (t : K) (hf : Lifts f) (hs : ∀ i, f i ≠ 0 → i.1 = 0) :
    Ice s (spin t) f (hold s t f) where
  dc _ h := of_not_not fun ne => h (hold_dc t hs ne)
  val := hold_zero t hf hs

theorem combo (x : Ice s χ f f') (y : Ice s χ g g')
    (hl : Lifts χ) (hm : ∀ i j, χ (i+j) = χ i * χ j)
    (lf : Lifts f) (lg : Lifts g)
    (hf : ∀ i, f i ≠ 0 → s.Allows s.fullWidth i)
    (hg : ∀ i, g i ≠ 0 → s.Allows s.fullWidth i) :
    Ice s χ
      (fun i => ∫ᶻ j, f j * g (i-j) ∂s.beats)
      (fun i => ∫ᶻ j, f' j * g' (i-j) ∂s.beats) := by
  have z (i) : (∫ᶻ j, f' j * g' (i-j) ∂s.beats) = f' 0 * g' i := by
    rw [s.counts_beats.single (zero_mem_beats s), sub_zero]
    exact fun j _ ne => mul_eq_zero_of_left (x.dc j ne) _
  exact {
    dc := fun i ne => (z i).trans (mul_eq_zero_of_right _ (y.dc i ne))
    val := by rw [character_combo hl hm lf lg hf hg, z, x.val, y.val] }

end Ice

/-- Phase for freezing spectral fields. -/
def glaze (s : Stage) (t : K) (X : K4) (i : Beat) :=
  spin t i * pulse s (-i) X

section
variable (s) (t : K) (X : K4)

theorem glaze_zero : glaze s t X 0 = 1 := by simp [glaze, spin_zero, pulse_zero]

theorem glaze_add (i j) : glaze s t X (i+j) = glaze s t X i * glaze s t X j := by
  simp only [glaze, spin_add, neg_add, pulse_add]; ring

theorem lifts_glaze : Lifts (glaze s t X) :=
  (lifts_spin _).mul (LiftsOn.post (p := Function.uncurry (pulse s)) (.pair (.neg .id) (.const X)) (lifts_pulse _))

theorem Ice.pulsed {f g} (x : Ice s (spin t) f g) :
    Ice s (glaze s t X) (fun i => f i * pulse s i X) (fun i => g i * pulse s i X) where
  dc _ ne := mul_eq_zero_of_left (x.dc _ ne) _
  val := by
    rw [pulse_zero, mul_one, x.val]
    apply integralZ_congr
    intro i _
    unfold glaze
    symm
    calc
      _ = spin t i * f i * (pulse s (-i) X * pulse s i X) := by ring
      _ = _ := by rw [← pulse_add, neg_add_cancel, pulse_zero, mul_one]

end

variable {t : K}

/-- Scalar field spectrum. -/
def Glass (s : Stage) (t : K) (f g : Bin) : Prop :=
  ∀ X, Ice s (glaze s t X) (fun i => f i X) (fun i => g i X)

/-- Matrix field spectrum. -/
def Lake (s : Stage) (t : K) (f g : Beat → MF) : Prop :=
  ∀ X j k, Ice s (glaze s t X) (fun i => f i X j k) (fun i => g i X j k)

namespace Lake

theorem zero : Lake s t 0 0 := fun _ _ _ => .zero

variable {f g f' g' : Beat → MF}

theorem add (x : Lake s t f f') (y : Lake s t g g') : Lake s t (f+g) (f'+g') :=
  fun X j k => (x X j k).add (y X j k)

theorem sub (x : Lake s t f f') (y : Lake s t g g') : Lake s t (f-g) (f'-g') :=
  fun X j k => (x X j k).sub (y X j k)

theorem same [GenericTheory] (dc : ∀ i, i ≠ 0 → f i = 0) :
    Lake s t f f :=
  fun X j k => .same (glaze_zero ..) fun i ne => congrArg (fun m : MF => m X j k) (dc i ne)

theorem dc (x : Lake s t f g) (i) (ne : i ≠ 0) : g i = 0 :=
  funext fun X => Matrix.ext fun j k => (x X j k).dc i ne

end Lake

theorem Glass.dc [GenericTheory] (h : K4 → KC) :
    Glass s t (dc h) (dc h) :=
  fun X => .same (glaze_zero ..) fun _ ne => congrFun (dc_ne _ ne) X

theorem Glass.fuse [GenericTheory] {f g f' g'}
    (x : Glass s t f f') (y : Glass s t g g')
    (hf : Binned s f) (hg : Binned s g) :
    Glass s t (fuse s f g) (fuse s f' g') :=
  fun X => (x X).combo (y X) (lifts_glaze ..) (glaze_add _ _ _)
    (.post (.pair .id (.const X)) hf.lifts)
    (.post (.pair .id (.const X)) hg.lifts)
    (fun _ h => hf.width (fun z => h (congrFun z X)))
    (fun _ h => hg.width (fun z => h (congrFun z X)))

def pane (s : Stage) : Set (Degree Empty) :=
  {d | d.size ≤ s.shelves ∧ d.grade .shift = 0}

theorem pane_down : MI.Down (pane s) where
  zero := ⟨(MI.down_size _).zero, rfl⟩
  mem h le :=
    ⟨(MI.down_size _).mem h.1 le, Nat.eq_zero_of_le_zero ((le _).trans_eq h.2)⟩

variable {b : Book}

/-- The route for encoded density and current: test freezing at
each shiftless cell. -/
def tray [GenericTheory] (hs : s.Valid) (t : K) : Route s Empty Empty b b where
  face := Face.refl _
  φ := id
  U := pane s
  q _ _ _ := Glass s t
  stage := hs
  inj := Function.injective_id
  customs := {
    down := pane_down
    cap h := h.1
    zero _ _ := .zero
    one := Glass.dc _
    half := Glass.dc _
    add _ h g X := (h X).add (g X)
    neg _ h X := (h X).neg
    mono _ h _ := h
    merge _ := fun h g _ _ x y _ _ => Glass.fuse h g x y }

def Bottles (s : Stage) (t : K) (f g : Wick Empty b) :=
  ∀ d, d ∈ pane s → ∀ m, Glass s t (f d m) (g d m)

theorem trades [GenericTheory] (hs : s.Valid) {p} {f g : Wick Empty b} :
    (tray hs t).Trades p f g ↔ Bottles s t f g := by
  change (∀ d, d ∈ pane s → ∀ m, Glass s t (f d m) (g d (m.map id))) ↔ _
  simp only [Multiset.map_id]
  rfl

/-! ## Differentiate a frozen spectrum -/

variable {d : Degree Empty} {m : Ink b.Wave} {i : Beat}

theorem lens_dry : (lens s d).dry := Degree.dry_empty _

section

variable [ElemTheory] {R : Drive s b}

private theorem glass_diff [GenericTheory] [IntegrationTheory] (hs : s.Valid) (j)
    {f g} (x : Glass s t f g)
    (lf : Lifts (Function.uncurry f)) (u : ∀ i, UniformZ (era s) (f i)) (X) :
    Cal.D j (g 0) X =
      ∫ᶻ i, Cal.D j (fun Y => glaze s t Y i * f i Y) X ∂s.beats := by
  rw [show g 0 = _ from funext fun Y => (x Y).val]
  exact (hasDifZ_integralZ_finite_hol
    (fun i hi =>
      ((Hol.const _).mul ((uniform_pulse hs (Beat.neg_mem_box.mpr hi)).hol X)).mul
        ((u i).hol X))
    (fun Y _ => ((lifts_glaze s t Y).mul
      (.post (.pair .id (.const Y)) lf)).mono (Set.subset_univ _))
    (NearZ.disc _ X) (Pi.single j 1)).difZ

variable [ArcTheory]

private theorem glazed (laws : R.toPrism.Laws) (hs : s.Valid)
    (hi : i ∈ s.beats.set) (j) (X) {f : K4 → KC} (uf : HolAt f X)
    (slow : f X ≠ 0 → i.1 = 0) :
    Cal.D j (fun Y => glaze s t Y i * f Y) X +
        dt s j * KC.I * (R.damp (lens s d) m 0 * (glaze s t X i * f X)) =
      glaze s t X i * R.diagonal j d m i f X := by
  have phase : HasDifZ (pulse s (-i)) X (Pi.single j 1) _ :=
    (((uniform_pulse hs (Beat.neg_mem_box.mpr hi)).holAt X).hasDifZ _).congr_value
      (D_pulse s (-i) X j)
  rw [show Cal.D j (fun Y => glaze s t Y i * f Y) X = _ from
    (((HasDifZ.const (spin t i)).mul phase).mul
      (show HasDifZ f X _ (Cal.D j f X) from uf.hasDifZ _)).difZ]
  unfold Drive.diagonal glaze
  obtain h | h := eq_or_ne (f X) 0
  · rw [h]; ring
  have damp := laws.damp_hold (L := lens s d) lens_dry m i
  rw [show still i = 0 from Prod.ext (slow h) rfl, s.sound_zero, sub_zero] at damp
  rw [damp, KC.ofK_add, s.sound_neg, KC.ofK_neg]
  ring

theorem Glass.diagonal [GenericTheory] [IntegrationTheory] (laws : R.toPrism.Laws)
    (hs : s.Valid) (j) {f g} (x : Glass s t f g)
    (lf : Lifts (Function.uncurry f)) (u : ∀ i, UniformZ (era s) (f i))
    (slow : ∀ i, f i ≠ 0 → i.1 = 0) :
    Glass s t (fun i => R.diagonal j d m i (f i)) (fun i => R.diagonal j d m i (g i)) :=
  fun X => {
    dc := by
      intro i ne
      dsimp only
      rw [show g i = fun _ => 0 from funext fun Y => (x Y).dc i ne, Drive.diagonal]
      rw [show Cal.D j (fun _ => (0 : KC)) X = 0 from difZ_const .., mul_zero, mul_zero, add_zero]
    val := by
      dsimp only
      rw [Drive.diagonal, glass_diff hs j x lf u, (x X).val,
        ← integralZ_mul_l, ← integralZ_mul_l, ← integralZ_add]
      exact integralZ_congr (fun i hi => glazed laws hs hi j X ((u i).holAt X) fun nz =>
        slow i (fun z => nz (congrFun z X))) }

end

/-! ## The two runs -/

def frost (R : Drive s b) (t : K) := Drive.mk R.toPrism (R.row.freeze s t)

structure Pair (R : Drive s b) (t : K) (w : ℝ) : Prop where
  free : Cold.Freezable R.row
  live : R.kiln.Built w s.shelves
  iced : (frost R t).kiln.Built w s.shelves
  laws : R.Laws

omit [Request] [Design] [Forecast] in
private theorem slice {A B R T : Type} [Reps A R] [Reps B T] {f : A → Beat → B}
    (h : Lifts (Function.uncurry f)) (a) : Lifts (f a) :=
  LiftsOn.post (p := Function.uncurry f) (.pair (.const a) .id) h

namespace Pair

variable {w : ℝ} {R : Drive s b} {e : ℤˣ} (h : Pair R t w)
include h

theorem valid : R.Valid w := h.live.valid

theorem slow : R.row.Slow := Nature.slow h.free

section

variable [GenericTheory]

theorem strikes (a) : Ice s (spin t) (R.row.strike a) ((frost R t).row.strike a) :=
  .held t (slice h.valid.row.lifts_strike a)
    (fun _ ne => (h.valid.row.strike _ _ ne).2)

theorem pace (k) : Ice s (spin t) (R.row.pace k) ((frost R t).row.pace k) :=
  .held t (slice h.valid.row.lifts_pace k)
    (fun _ ne => (h.valid.row.pace _ _ ne).2)

theorem goal : Ice s (spin t) (R.goal e d m) ((frost R t).goal e d m) := by
  unfold Drive.goal
  split
  · exact h.strikes _
  · exact .zero

theorem velocity : Ice s (spin t) (R.velocity e m) ((frost R t).velocity e m) := by
  unfold Drive.velocity
  simp only [Word.dot_word]
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero]
    exact .zero
  | @cons a m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine Ice.add ?_ ih
    split
    · simp only [zsmul_eq_mul]
      exact (h.pace _).mul _
    · simp only [smul_zero]
      exact .zero

theorem propel (j m) {f g} (x : Glass s t f g) (hf : Binned s f) :
    Glass s t (R.propel j m f) ((frost R t).propel j m g) := by
  intro X
  have pl : Lifts (fun i => pulse s i X) :=
    LiftsOn.post (p := Function.uncurry (pulse s)) (.pair .id (.const X)) (lifts_pulse _)
  exact (h.velocity.pulsed s t X).combo (x X)
    (lifts_glaze ..) (glaze_add _ _ _)
    ((slice (h.valid.lifts_velocity _) _).mul pl)
    (.post (.pair .id (.const X)) hf.lifts)
    (fun i ne => (h.valid.velocity_support (left_ne_zero_of_mul ne)).1.mono h.valid.row.width.full)
    (fun _ ne => hf.width (fun e => ne (congrFun e X)))

variable [CargoTheory]

theorem fringe {f g} (x : Bottles s t f g) (p : Paint s R.row w e f) :
    Bottles s t (R.fringe f) ((frost R t).fringe g) := by
  intro d hd m X
  have ns : ¬ Degree.ofToken .shift ≤ d := by
    intro le
    have nz := (le _).trans_eq hd.2
    simp [Degree.ofToken] at nz
  simp only [Drive.fringe, tag, Pi.add_apply, Pi.zero_apply, ns, ↓reduceIte, zero_add, Finset.sum_apply]
  apply Ice.sum
  intro j
  split
  · have hd' := pane_down.mem hd (tsub_le_self (a := d) (b := Degree.ofToken (.pace j)))
    exact h.propel _ _ (x _ hd' m)
      ((h.valid.cargo.ship p _ hd'.1).binned _) X
  · exact .zero

variable [ArcTheory] [ElemTheory] [IntegrationTheory]

theorem D (j) {f g} (x : Bottles s t f g) (p : Paint s R.row w e f) :
    Bottles s t (R.D j f) ((frost R t).D j g) := by
  intro d hd m X
  have c := p d hd.1
  have binned := (h.valid.cargo.ship p d hd.1).binned m
  exact ((x d hd m).diagonal h.laws h.valid.stage j binned.lifts (c.uniform m)
    (fun _ ne => (c.stock m _ ne).slow (Degree.dry_empty _) (.inr h.slow)) X).add
      ((h.fringe x p d hd m X).mul _)

theorem DD (j k) {f g} (x : Bottles s t f g) (p : Paint s R.row w e f) :
    Bottles s t (R.DD j k f) ((frost R t).DD j k g) :=
  fun d hd m X =>
    ((h.D _ (h.D _ x p) (h.valid.cargo.D p _) d hd m X).add
      (h.D _ (h.D _ x p) (h.valid.cargo.D p _) d hd m X)).mul _

end

/-! ## The slate -/

def Floes (s : Stage) (t : K) (f g : Shelf Empty b MF) :=
  ∀ d, d ∈ pane s → ∀ m, Lake s t (f d m) (g d m)

section

variable [GenericTheory]

omit h in
theorem fixed (y) : Bottles s t (unit b y) (unit b y) :=
  fun _ _ _ X => .same (glaze_zero ..) (fun _ ne =>
    congrFun (ite_eq_right (fun h : Resting _ _ _ _ => ne h.2.2)) X)

variable {f g : Shelf Empty b MF} (l : R.Manifest w e f) (x : Floes s t f g)
variable [CargoTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
include l x

theorem slate :
    (R.slate f).Pairs ((tray h.valid.stage t).Trades 0) ((frost R t).slate g) := by
  have a (j k) : Bottles s t (cord f j k) (cord g j k) := fun _ hd m X => x _ hd m X j k
  exact {
    g := fun j k => (trades _).mpr (a j k)
    dg := fun _ j k => (trades _).mpr (h.D _ (a j k) (l.paint.g j k))
    ddg := fun _ _ j k => (trades _).mpr (h.DD _ _ (a j k) (l.paint.g j k))
    di := (trades _).mpr (fixed _)
    base := (trades _).mpr (fixed _)
    lam := (trades _).mpr (fixed _) }

theorem turn (p) :
    (R.turn p f).Pairs ((tray h.valid.stage t).Trades 0) ((frost R t).turn p g) := by
  let P := (tray (b := b) h.valid.stage t).Trades 0
  have r {a b} (ha : P a b) : P (roll p a) (roll p b) :=
    (trades _).mpr fun d hd m X => ((trades _).mp ha d hd m X).mul _
  have q := h.slate l x
  exact ⟨fun _ _ => r (q.g _ _), fun _ _ _ => r (q.dg _ _ _), fun _ _ _ _ => r (q.ddg _ _ _ _)⟩

variable (r : (frost R t).Manifest w e g) [RecipeTheory]
include r

theorem den : Floes s t (R.den f) ((frost R t).den g) :=
  let z := tray (b := b) h.valid.stage t
  fun d hd m X j k =>
    (trades _).mp (z.den l.toStamped r.toStamped z.zero (h.slate l x) j k) d hd m X

theorem bare {p} (hp : Rot s b p) (j) :
    Bottles s t
      ((R.slate f).decodeTheta s (R.turn p f) j)
      (((frost R t).slate g).decodeTheta s ((frost R t).turn p g) j) :=
  let z := tray (b := b) h.valid.stage t
  (trades _).mp (z.theta l.toStamped r.toStamped z.zero (h.slate l x)
    (h.valid.turn l hp) (h.iced.valid.turn r hp) (h.turn l x p) j)

end

end Pair

/-! ## Interchanging with the prism -/

/-- Weight a field before summing it to DC. -/
def glint (s : Stage) (t : K) (i : Beat) (f : MF) : MF :=
  fun X => glaze s t X i • f X

theorem glint_demod (hi : still i = 0) (f : MF) :
    glint s t i f = spin t i • Prism.demod s i f := by
  funext X
  simp only [glint, glaze, pulse, Pi.smul_apply, Prism.demod, Frame.modulate, hi,
    s.sound_zero, s.sound_neg, zero_sub, mul_smul]

theorem glint_zero : glint s t i 0 = 0 :=
  funext fun _ => smul_zero _

theorem glint_entry (f : Beat → MF) (X j k) :
    (∫ᶻ i, glint s t i (f i) X ∂s.beats) j k =
      ∫ᶻ i, glaze s t X i * f i X j k ∂s.beats :=
  map_integralZ _ (fun i => glint s t i (f i) X) (Matrix.entryLinearMap K KC j k)

theorem Lake.val {f g} (x : Lake s t f g) :
    g 0 = fun X => ∫ᶻ i, glint s t i (f i) X ∂s.beats :=
  funext fun X => Matrix.ext fun j k => ((x X j k).val.trans (glint_entry ..).symm)

theorem Lake.of_val {f g}
    (val : g 0 = fun X => ∫ᶻ i, glint s t i (f i) X ∂s.beats)
    (dc : ∀ i, i ≠ 0 → g i = 0) : Lake s t f g :=
  fun X j k =>
    ⟨fun i h => congrArg (fun f => f X j k) (dc i h),
      (congrArg (fun f => f X j k) val).trans (glint_entry ..)⟩

/-- s.beats is a tabulation on a square. -/
def corner (s : Stage) (p : s.topBeat.set × s.topBeat.set) : Beat :=
  (p.1,p.2)

theorem lifts_corner : Lifts (corner s) :=
  .pair (.val (.fst .id)) (.val (.snd .id))

theorem lifts_glint {f : Beat → MF} (hf : Lifts (Function.uncurry f)) :
    Lifts (Function.uncurry fun p => glint s t (corner s p) (f (corner s p))) := by
  have L := lifts_corner (s := s)
  have j : Lifts (fun z : _ × K4 => corner s z.1) := .post (.fst .id) L
  exact ((j.post (lifts_spin t)).mul ((j.neg.pair (.snd .id)).post (lifts_pulse s))).smul
    ((j.pair (.snd .id)).post hf)

section

variable {L : Lens} (hL : L.Valid s) (dry : L.dry)
  (B : b.Bark s) {π : Prism s b} (laws : π.Laws)
variable (e : ℤˣ)
include B laws hL dry

theorem cast_glint {f a} (entry : Entry s b L m i f a)
    (slow : still i = 0 ∨ f = 0 ∧ a = 0) :
    Entry s b L m 0 (glint s t i f) (spin t i * a) ∧
    π.cast L e m 0 (glint s t i f) (spin t i * a) =
      (glint s t i (π.cast L e m i f a).1, spin t i * (π.cast L e m i f a).2) := by
  have C := laws.casting hL
  rcases slow with h | ⟨rfl,rfl⟩
  · rw [glint_demod h, glint_demod h, ← h]
    have g := laws.entry_demod entry
    rw [C.cast_smul _ _ g, laws.cast_demod hL dry _ entry]
    exact ⟨.smul B _ g, rfl⟩
  · rw [glint_zero, mul_zero, C.cast_zero, C.cast_zero]
    simp only [Prod.fst_zero, Prod.snd_zero, glint_zero, mul_zero]
    exact ⟨.zero B, rfl⟩

theorem freeze_cast [IntegrationTheory] [GenericTheory]
    {f g} (x : Lake s t f g) {a z} (y : Ice s (spin t) a z)
    (lf : Lifts (Function.uncurry f)) (la : Lifts a)
    (entry : ∀ i, Entry s b L m i (f i) (a i))
    (slow : ∀ i, still i = 0 ∨ f i = 0 ∧ a i = 0) :
    Lake s t (fun i => (π.cast L e m i (f i) (a i)).1)
        (fun i => (π.cast L e m i (g i) (z i)).1) ∧
      Ice s (spin t) (fun i => (π.cast L e m i (f i) (a i)).2)
        (fun i => (π.cast L e m i (g i) (z i)).2) := by
  have C := laws.casting hL
  have w i := cast_glint (t := t) hL dry B laws e (entry i) (slow i)
  let c (i) := π.cast L e m 0 (glint s t i (f i)) (spin t i * a i)
  have val : π.cast L e m 0 (g 0) (z 0) =
      ((fun X => ∫ᶻ i, (c i).1 X ∂s.beats), ∫ᶻ i, (c i).2 ∂s.beats) := by
    rw [x.val,y.val]
    exact C.cast_tabInt B e (lifts_glint lf)
      ((lifts_corner (s := s)).post ((lifts_spin t).mul la))
      (fun _ => (w _).1)
  simp only [c, (w _).2] at val
  have dc i (h : i ≠ 0) : π.cast L e m i (g i) (z i) = 0 := by
    rw [x.dc _ h, y.dc _ h, C.cast_zero]
  exact ⟨.of_val (congrArg Prod.fst val) (fun _ h => congrArg Prod.fst (dc _ h)),
    fun _ h => congrArg Prod.snd (dc _ h), congrArg Prod.snd val⟩

omit hL

theorem tine_glint {f} (tine : Tine s b m i f) (slow : still i = 0 ∨ f = 0)
    (reg : SoftInk b m → ∀ X : K4, X 2 = 0 → ∀ j, f X 2 j = 0) :
    Tine s b m 0 (glint s t i f) ∧
    π.bind L m 0 (glint s t i f) = glint s t i (π.bind L m i f) ∧
    π.mark m 0 (glint s t i f) = spin t i • π.mark m i f := by
  rcases slow with h | rfl
  · rw [glint_demod h, glint_demod h, ← h]
    have g := laws.tine_demod tine
    rw [laws.bind_smul _ _ g, laws.bind_demod dry tine reg, laws.mark_smul _ g,
      laws.mark_demod tine reg]
    exact ⟨.smul B _ g, rfl, rfl⟩
  · simp only [glint_zero, laws.bind_zero, laws.mark_zero, smul_zero]
    exact ⟨.zero B, trivial, trivial⟩

theorem freeze_tine [IntegrationTheory] [GenericTheory]
    {f g} (x : Lake s t f g) (lf : Lifts (Function.uncurry f))
    (tine : ∀ i, Tine s b m i (f i)) (slow : ∀ i, still i = 0 ∨ f i = 0)
    (reg : ∀ i, SoftInk b m → ∀ X : K4, X 2 = 0 → ∀ j, f i X 2 j = 0) :
    Lake s t (fun i => π.bind L m i (f i)) (fun i => π.bind L m i (g i)) ∧
      ∀ j, Ice s (spin t) (fun i => π.mark m i (f i) j) (fun i => π.mark m i (g i) j) := by
  have w i := tine_glint (t := t) dry B laws (tine i) (slow i) (reg i)
  have bind : π.bind L m 0 (g 0) =
      fun X => ∫ᶻ i, π.bind L m 0 (glint s t i (f i)) X ∂s.beats := by
    rw [x.val]
    exact laws.toBindLaw.bind_tabInt B L (lifts_glint lf) (fun _ => (w _).1)
  have mark : π.mark m 0 (g 0) =
      fun j => ∫ᶻ i, π.mark m 0 (glint s t i (f i)) j ∂s.beats := by
    rw [x.val]
    exact laws.toMarkLaw.mark_tabInt B (lifts_glint lf) (fun _ => (w _).1)
  simp only [(w _).2.1] at bind
  simp only [(w _).2.2] at mark
  refine ⟨.of_val bind ?_, fun j => ⟨?_, congrFun mark j⟩⟩
  · intro i ne
    simp only [x.dc _ ne, laws.bind_zero]
  · intro i ne
    simp only [x.dc _ ne, laws.mark_zero]
    rfl

end

/-! ## Moment commutation -/

section
variable {X : K4} {e : ℤˣ}

theorem Ice.with_pulse {f g} (x : Ice s (glaze s t X) f g) :
    Ice s (spin t)
      (fun i => pulse s (-(tone b m i)) X * f i)
      (fun i => pulse s (-(tone b m i)) X * g i) where
  dc _ ne := mul_eq_zero_of_right _ (x.dc _ ne)
  val := by
    rw [x.val, ← integralZ_mul_l]
    refine integralZ_congr (fun _ _ => ?_)
    simp only [glaze, tone, zero_add, neg_add, pulse_add]
    ring

theorem ice_chirp {f g : Beat → Fin 4 → KC}
    (x : ∀ j, Ice s (glaze s t X) (fun i => f i j) (fun i => g i j)) :
    Ice s (spin t)
      (fun i => Drive.chirp s (tone b m i) e X (f i))
      (fun i => Drive.chirp s (tone b m i) e X (g i)) := by
  simp only [Drive.chirp, KC.smul_def]
  exact ((((x 0).mul _).mul _).add (((x 3).mul _).mul _)).with_pulse

end

theorem ice_pave [IntegrationTheory] [GenericTheory]
    {f g : Beat → K4 → KC} (lf : Lifts (Function.uncurry f))
    {p : ℝ} (hf : ∀ i X, f i X ≠ 0 → Price p (X 2))
    (x : ∀ X, Ice s (spin t) (fun i => f i X) (fun i => g i X)) :
    Ice s (spin t) (fun i => pave (f i)) (fun i => pave (g i)) where
  dc i ne := by rw [show g i = _ from funext fun X => (x X).dc i ne, pave_zero]
  val := by
    rw [show g 0 = _ from funext fun X => (x X).val, ← integralZ_pave (p := p) (f := fun i X => spin t i * f i X)]
    · exact integralZ_congr (fun i _ => pave_smul (f i) (spin t i))
    · exact (.mul (.post (.fst .id) (lifts_spin t)) (lf.mono (Set.subset_univ _)))
    · exact fun i _ X ne => hf i X (right_ne_zero_of_mul ne)

/-! ## Freezing through a run -/

namespace Pair
variable {w : ℝ} {R : Drive s b} {e : ℤˣ}
  (h : Pair R t w)

local notation "R'" => frost R t

theorem stub_eq (z : R.row.thru = 0) :
    R.stub e d = R.through e d := by
  simp [Drive.stub, Drive.exterior, z]
  rfl

theorem rows {r : Row b} {f} (p : Plate s r w e d f) (m) :
    Lifts (Function.uncurry (f m)) :=
  p.lifts.comp (.pair (.const m) .id) (fun _ _ => trivial)

include h

theorem still_of_stock (q : Stock s R.row w d m i) :
    still i = 0 :=
  Prod.ext (q.slow (Degree.dry_empty _) (.inr h.slow)) rfl

variable [GenericTheory]

theorem through : Lake s t (R.through e d m) ((R').through e d m) := by
  simp only [Drive.through, Pi.add_apply]
  exact ((Lake.same (fun i hi => by simp [Drive.constant_def, hi])).add
    (Lake.same (fun i hi => by simp [Drive.active_def, hi]))).add (by
      simp only [Drive.exterior, h.free.1, show (R').row.thru = 0 from rfl, Pi.zero_apply, ite_self]
      exact .zero)

theorem stub : Lake s t (R.stub e d m) ((R').stub e d m) := by
  rw [stub_eq h.free.1, stub_eq (R := R') rfl]
  exact h.through

theorem stitch : Lake s t (R.stitch e d m) ((R').stitch e d m) := by
  unfold Drive.stitch
  rw [show (R').row.needle = _ from needle_freeze (s := s) t h.free]
  exact Lake.same (fun i hi => by
    rw [show R.row.needle i = 0 from of_not_not fun ne => hi (h.free.2 _ ne)]
    rw [h.laws.needle_zero, ite_self])

def Runs (R : Drive s b) (t : K) (n : ℕ) :=
  ∀ e, Floes s t (R.kiln.run n e) ((frost R t).kiln.run n e)

variable [RecipeTheory] [ArcTheory] [ElemTheory] [CargoTheory] [IntegrationTheory]
variable (hd : d ∈ pane s)
variable (ih : Runs R t (d.size-1))
include hd ih

theorem source : Lake s t (R.kiln.source e d m) ((R').kiln.source e d m) :=
  have l := (h.live.cut _ ((Nat.sub_le d.size 1).trans hd.1)).manifest h.live.valid
  have r := (h.iced.cut _ ((Nat.sub_le d.size 1).trans hd.1)).manifest h.iced.valid
  ((h.den (l e) (ih e) (r e) d hd m).sub
    (h.den (h.valid.through_manifest e) (fun _ _ _ => h.through)
      (h.iced.valid.through_manifest e) d hd m)).add Lake.zero

variable [BarkTheory]

theorem casted :
    Lake s t (fun i => (R.kiln.casted e d m i).1) (fun i => ((R').kiln.casted e d m i).1) ∧
      Ice s (spin t) (fun i => (R.kiln.casted e d m i).2) (fun i => ((R').kiln.casted e d m i).2) := by
  have k := h.live.barrel d hd.1
  refine freeze_cast (lens_valid ..) lens_dry (BarkTheory.cane h.valid.stage h.valid.book)
    h.laws e (h.source hd ih) h.goal (rows (k.source e) m)
    (slice (h.valid.lifts_goal e d) m) (k.entry e m) ?_
  intro i
  exact or_iff_not_imp_left.mpr (fun ne =>
    ⟨of_not_not (fun nz => ne (h.still_of_stock ((k.source e).stock _ _ nz).toStock)),
      of_not_not (fun nz => ne (h.still_of_stock (h.valid.goal_inventory nz).toStock))⟩)

theorem fill :
    Lake s t (R.kiln.fill (R.kiln.prior d) e d m) ((R').kiln.fill ((R').kiln.prior d) e d m) := by
  refine h.stub.add (Lake.add ?_ h.stitch)
  have k := h.live.barrel d hd.1
  have q := k.draft e
  rw [k.dry _ (Degree.dry_empty _)] at q ⊢
  rw [(h.iced.barrel _ hd.1).dry _ (Degree.dry_empty _)]
  exact (freeze_tine lens_dry (BarkTheory.cane h.valid.stage h.valid.book) h.laws
    (h.casted hd ih).1 (rows q m)
    (fun i => (k.exit e m i).toTine)
    (fun _ => or_iff_not_imp_right.mpr (fun nz => h.still_of_stock (q.stock _ _ nz).toStock))
    (fun i hm X _ => ((k.exit e m i).balsa hm).1.row X)).1

omit hd ih

theorem runs (n) : Runs R t n := by
  induction n with
  | zero =>
    intro e d hd m
    rw [Engine.run, Engine.run]
    exact h.stub
  | succ n ih =>
    intro e d hd m
    rw [Engine.run_step, Engine.run_step]
    split
    · next he =>
      rw [show n = d.size-1 by omega] at ih ⊢
      exact h.fill hd ih
    · exact ih e d hd m

/-! ## Reading outputs -/

include hd
local notation "N" => s.shelves

theorem theta {p} (hp : Rot s b p) (X j) :
    Ice s (glaze s t X)
      (fun i => (R.kiln.solve N).theta p e d m i X j)
      (fun i => ((R').kiln.solve N).theta p e d m i X j) :=
  (h.bare ((h.live.cut _ le_rfl).manifest h.live.valid e) (h.runs N e)
    ((h.iced.cut _ le_rfl).manifest h.iced.valid e) hp j d hd m X).add Ice.zero

theorem jump [PrismTheory] (j) :
    Ice s (spin t)
      (fun i => (R.kiln.solve N).jump d m i j)
      (fun i => ((R').kiln.solve N).jump d m i j) := by
  change Ice _ _
    (fun i => R.jump (R.kiln.run N) d m i j)
    (fun i => (R').jump ((R').kiln.run N) d m i j)
  unfold Drive.jump
  split
  swap
  · exact Ice.zero
  have p (e) := (h.live.cut _ le_rfl).fine e d
  have y e := (p e).tine h.valid.row.width hd.1 m
  have x e := h.runs N e d hd m
  have B := BarkTheory.cane h.valid.stage h.valid.book
  refine (freeze_tine (L := lens s d) lens_dry B h.laws
    ((x 1).sub (x (-1))) ((rows (p 1) m).sub (rows (p (-1)) m))
    (fun i => Tine.sub B (y 1 i) (y (-1) i)) ?_ ?_).2 j
  · intro i
    apply or_iff_not_imp_left.mpr
    intro ne
    have z (e) : R.kiln.run N e d m i = 0 :=
      of_not_not (fun nz => ne (h.still_of_stock ((p e).stock m i nz).toStock))
    simp only [Pi.sub_apply, z, sub_self]
  · intro i hh X hx
    exact (h.live.barrel _ hd.1).equal_normal h.live.valid hh i
      (by rw [Soft.lane, hx, zero_div, abs_zero]; norm_num)

section
variable [BookTheory]

theorem sec :
    Ice s (spin t) ((R.kiln.solve N).sec d m) (((R').kiln.solve N).sec d m) := by
  have edge (e) := (h.casted hd (h.runs _) (e := e) (m := m)).2
  have resp := h.live.barrel _ hd.1
  have q (e i) (ne : (R.kiln.casted e d m i).2 ≠ 0) :
      reader s b m i = reader s b m 0 := by
    have live := ((resp.exit e m i).sec ne).1
    have fr := resp.residual e m i ne
    have sl := (h.valid.book.laws h.valid.stage).slot_slow
      (live.ink.trans_lt (shelves_lt_storeCap s)) live.sector
      (fr.allows.mono h.valid.row.width.full) .zero
      (fr.slow (Degree.dry_empty _) (.inr h.slow))
    unfold reader slot freq
    rw [sl]
    cases b.slot s (b.charge m.word + (s.sound i,0)) <;> rfl
  exact {
    dc := fun i ne => (edge _).dc i ne
    val := (edge (reader s b m 0)).val.trans (integralZ_congr fun i _ => by
      change _ * (R.kiln.casted _ _ _ _).2 = _ * (R.kiln.casted _ _ _ _).2
      obtain he | he := eq_or_ne (reader s b m i) (reader s b m 0)
      · rw [he]
      have z e := not_not.mp (mt (q e i) he)
      rw [z,z]) }

theorem pay (a) :
    Ice s (spin t)
      (fun i => (R.kiln.solve N).pay d m i a)
      (fun i => ((R').kiln.solve N).pay d m i a) := by
  classical
  change Ice _ _ (R.pay (R.kiln.solve N).sec a d m) ((R').pay ((R').kiln.solve N).sec a d m)
  unfold Drive.pay
  let k := d - toll b a
  have hk : k ∈ pane s := pane_down.mem hd tsub_le_self
  have br := h.live.barrel _ hk.1
  let y := (R.kiln.solve N).sec k (m - {a})
  have width := h.valid.row.width.full
  have stock (i) (ne : y i ≠ 0) := br.residual _ _ _ ne
  let : Decidable (toll b a ≤ d) := Classical.propDecidable _
  refine Ice.mask ((h.strikes a).combo (h.sec hk)
    (lifts_spin _) (spin_add _)
    (slice h.valid.row.lifts_strike a) (slice br.lifts_sec _)
    (fun _ ne => (h.valid.row.strike a _ ne).1.mono width)
    (fun _ ne => (stock _ ne).allows.mono width)) ?_ ?_
  · intro i ne
    refine Eq.trans (integralZ_congr ?_) (integralZ_zero _)
    intro j _
    by_contra nz
    have hj := (h.valid.row.strike a j (left_ne_zero_of_mul nz)).2
    have hj' := (stock (i-j) (right_ne_zero_of_mul nz)).slow
      (Degree.dry_empty _) (.inr h.slow)
    simp [hj, ne] at hj'
  · intro i hz; simp [tone,hz]

end

theorem ww {p} (hp : Rot s b p) :
    Ice s (spin t)
      (fun i => (R.kiln.solve N).ww d m i p)
      (fun i => ((R').kiln.solve N).ww d m i p) := by
  change Ice _ _
    (fun i => Drive.meter s b m i (fun e => (R.kiln.solve N).theta p e d m i))
    (fun i => Drive.meter s b m i (fun e => ((R').kiln.solve N).theta p e d m i))
  have c e := (h.live.barrel _ hd.1).theta p e hp
  unfold Drive.meter
  classical
  apply Ice.mask
  · refine Ice.sum _ fun e => ice_pave ?_ (fun _ _ => Drive.chirp_support)
      (fun X => ice_chirp (h.theta hd hp X))
    exact Drive.liftsOn_chirp _
      ((LiftsOn.fst .id).add (.const _)) (.snd .id)
      ((c e).lifts.comp (.pair (.const m) .id) (fun _ _ => trivial)) e
  · intro i ne
    refine Finset.sum_eq_zero (fun e _ => ?_)
    have z : (R.kiln.solve N).theta p e d m i = 0 := of_not_not (fun nz =>
      ne (((c e).stock _ _ nz).slow (Degree.dry_empty _) (.inr h.slow)))
    simp [z, Drive.chirp, pave_zero]
  · intro i hi; simp [tone, hi]

variable [PrismTheory] [BookTheory]

theorem freeze {j : Path b} (hj : j.Allowed s) (i) :
    ((R').kiln.solve N).read d m i j =
      hold s t (fun k => (R.kiln.solve N).read d m k j) i := by
  have br := h.live.barrel d hd.1
  have lf : Lifts (fun k => (R.kiln.solve N).read d m k j) := by
    cases j with
    | pay a =>
      exact br.lifts_pay.comp (.pair (.const m) (.pair .id (.const a))) (fun _ _ => trivial)
    | jump a =>
      exact br.lifts_jump.comp (.pair (.const m) (.pair .id (.const a))) (fun _ _ => trivial)
    | ww l =>
      exact (br.lifts_ww l hj).comp (.pair (.const m) .id) (fun _ _ => trivial)
  have x : Ice s (spin t) (fun k => (R.kiln.solve N).read d m k j)
      (fun k => ((R').kiln.solve N).read d m k j) := by
    cases j with
    | pay a => exact h.pay hd a
    | jump a => exact h.jump hd a
    | ww _ => exact h.ww hd hj
  have y := Ice.held (s := s) t lf (fun k ne =>
    (br.support m k j hj ne).slow (Degree.dry_empty _) (.inr h.slow))
  obtain rfl | ne := eq_or_ne i 0
  · exact x.val.trans y.val.symm
  · exact (x.dc _ ne).trans (y.dc _ ne).symm

end Pair

end

/-! ## Naturality theorem -/

public section
section
open ZoomCalc

theorem provider [Request] [Design] [Forecast]
    [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    [BookTheory] [BarkTheory] [PrismTheory] [CargoTheory] [VaultTheory]
    [∀ [Zoom], RecipeTheory] : NatureTheory where
  actions := actions
  twists := twists
  customs _ cap hw := customs hw cap
  natural {_ _ _ π r w} v hr _ m i hd :=
    let act := actions v.stage v.book
    { reverse := reversal v hr hd act i
      conjugate := mirror v hr hd act i
      scale := fun _ hk => scale v hr hd act hk i
      polynomial := fun hr' x _ => polynomial act v hr hr' hd m i x
      freeze := fun free shift t _ hx =>
        have h : Pair (Drive.mk π r) t w :=
          ⟨free, VaultTheory.built ⟨v, hr⟩,
            VaultTheory.built ⟨v, act.freeze hr free t⟩, v.laws⟩
        h.freeze ⟨hd, shift⟩ hx i
      same := fun _ _ _ _ v' hr' like => same v hr hd v' hr' like i }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Pod.Nature.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Nature
