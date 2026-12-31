module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraWeatherLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GRatesFares
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeRates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory

/-!
# Horizontal analysis of screened operators

For the closure arguments of the era rig, one has several kinds of
horizontal operators, i.e. operators acting mode by mode on the
clock. The admissibility grammars are not kept horizontal; in
particular one can't just project an E-wave to a single mode.
The horizontal analysis allows checking closure separately on
suitable blocks. We also use this to apply matrix-valued kernels
via scalar criteria.
Later in the file we split certification into sectors and treat
the legacy echoes and the gating of the transition part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Horizontal

open ZoomCalc
open scoped ArrayFast
attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom] [Request] [Design] [Forecast] [Size] {m : Menu}

abbrev Wall (m : Menu) := Site (Fin (G.dim m))
abbrev Panel (m : Menu) := Space (Wall m)
abbrev Frames (m : Menu) := Wall m → KM

/-- Clock first for joint Fourier calculus. -/
def joint {B : Type} (f : Wall m → B) : Spool m × Air × K4 → B :=
  fun z => f (z.2.1, z.1, z.2.2)

/-- Partial Fourier transform in clock. -/
def line (f : Film m) (k : Spool m) (a : Air) : K4 → KC :=
  Clock.mode (fun s => f (a,s)) k

/-- Lifted film with frequencies up to the width. -/
def Band (w : ℝ) : Panel m := fun f =>
  Clock.Band {k | Price (-w) k} (joint f)

variable {w : ℝ} {f g : Film m} {X : Frames m} {P : Panel m}

theorem band_frames : (Band w).Matrix X ↔ Clock.Band {k | Price (-w) k} (joint X) :=
  Clock.band_matrix.symm

theorem Band.zero : Band (m := m) w 0 := Clock.band_zero

theorem Band.clock (hf : Band w f) : Clock.Band {k | Price (-w) k} (joint f) := hf

theorem Band.lifts (hf : Band w f) : Lifts f :=
  (LiftsOn.id.snd.fst.pair (LiftsOn.id.fst.pair LiftsOn.id.snd.snd)).post hf.clock.lifts

theorem Band.per (hf : Band w f) (a x) : PeriodicZ (fun k => f (a,k,x)) :=
  hf.clock.periodic (a,x)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Film.Regular.band [FourierTheory]
    (hf : Film.Regular w f) : Band w f := by
  refine ⟨(LiftsOn.id.snd.fst.pair (LiftsOn.id.fst.pair LiftsOn.id.snd.snd)).post
    hf.width.lifts, fun p => hf.loop p.1 p.2, ?_⟩
  intro k hk ho
  funext p
  exact not_ne_iff.mp (mt (hf.freq (a := p.1) (x := p.2) hk) ho)

theorem Band.eq [ClockTheory] (hf : Band w f) (hg : Band w g)
    (h : ∀ k, CartInt k → ∀ a, line f k a = line g k a) : f = g :=
  let e := Clock.ext_mode hf.clock.lifts hf.clock.periodic hg.clock.lifts hg.clock.periodic
    fun k hk => funext fun p => congrFun (h k hk p.1) p.2
  funext fun p => congrFun e (p.2.1, p.1, p.2.2)

section
variable [Place.Socket]

abbrev tag (k : Spool m) : Label m := (eh k, gh k)

theorem int_tag {k : Spool m} (hk : CartInt k) : CartInt (tag k) :=
  let h := cartInt_decode.mp hk
  cartInt_prod.mpr ⟨h.1,h.2.1⟩

theorem tag_enc (l : Label m) (η) : tag (enc l.1 l.2 η) = l := by
  simp only [tag, eh_enc, gh_enc]

theorem int_enc {l : Label m} (hl : CartInt l) {η} (hη : IntK η) : CartInt (enc l.1 l.2 η) :=
  cartInt_enc.mpr ⟨(cartInt_prod.mp hl).1, (cartInt_prod.mp hl).2, hη⟩

theorem Band.confined [FourierTheory] [IntegrationTheory] (hf : Band w f)
    {reg : Label m → Prop} :
    Confined reg f ↔ ∀ k, CartInt k → ¬ reg (tag k) → ∀ a, line f k a = 0 := by
  constructor
  · intro h k hk hn a
    funext x
    by_contra hx
    obtain ⟨θ,hθ⟩ := exists_seat_of_mode hf.lifts (a := a) (k := k) (x := x) hx
    exact hn (h (int_tag hk) hθ)
  rintro h ⟨a,θ,x⟩ l hl hm
  by_contra hn
  refine hm ((seat_zero_iff hf.lifts hf.per _).mpr ?_ θ)
  exact fun η hη => congrFun (h _ (int_enc hl hη) (by rw [tag_enc]; exact hn) a) x

end

/-- The film of a single mode. -/
def sound (k : Spool m) (y : Air → K4 → KC) : Film m :=
  fun z => waveZ k z.2.1 * y z.1 z.2.2

theorem Band.of_lines [ClockTheory] [IntegrationTheory] (hf : Band w f)
    (hp : P.Stable) (h : ∀ k, CartInt k → P (sound k (line f k))) : P f := by
  let b : Spool m := fun _ => mon (-w-1)
  let F k := sound k (line f k)
  have hl : Lifts (Function.uncurry F) :=
    (LiftsOn.pairZ LiftsOn.id.fst LiftsOn.id.snd.snd.fst).wave.mul
      ((LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.snd)).post
        (Clock.lifts_modes hf.clock.lifts))
  have eq : f = fun x => ∫ᶻ k, F k x ∂gridBoxZ (-b) b := by
    funext x
    refine (congrFun (Clock.paint_mode hf.clock (Clock.bounded_price _)).symm
      (x.2.1, x.1, x.2.2)).trans ?_
    rw [Clock.paint_apply, synthZ_apply]
    refine gridZ_eq_gridBoxZ (f := fun k => F k x)
      ((LiftsOn.id.pair (.const x)).post hl) ?_
    intro k hk hn
    have hw : Price (-w) k := by
      by_contra h
      apply hn
      unfold F sound
      exact mul_eq_zero_of_right _ (congrFun (hf.clock.spectrum k hk h) (x.1,x.2.2))
    exact mem_gridBoxZ_set_pi.mpr fun i => mem_gridBoxZ_set_k.mpr
      ⟨cartInt_k.mp (cartInt_pi.mp hk i), abs_le.mp
        (price_mon_all_iff.mp (hw.apply i) _ (sub_lt_self _ zero_lt_one)).le⟩
  rw [eq]
  exact Hull.Stable.integral hp (F := fun k _ => F k)
    (fun _ => hl.mono (Set.subset_univ _))
    (fun k hk => h k (mem_gridBoxZ_set.mp hk).1)

/-! ## Scalar horizontal operators -/

/-- Operators with a horizontal representation on scalar fields. -/
structure Op (m : Menu) where
  run : Film m → Film m
  row : Spool m → Air → (K4 → KC) → K4 → KC

namespace Op

structure Valid (T : Op m) : Prop where
  linear : IsLinearMap KC T.run
  row_linear {k} : CartInt k → ∀ a, IsLinearMap KC (T.row k a)
  band {w : ℝ} {f : Film m} : Band w f → Band w (T.run f)
  mode {w : ℝ} {f : Film m} : Band w f → ∀ {k}, CartInt k → ∀ a,
    line (T.run f) k a = T.row k a (line f k a)

variable {T : Op m}

theorem Valid.confined [Place.Socket] [FourierTheory] [IntegrationTheory]
    (h : T.Valid) (hb : Band w f)
    {reg} (hr : Confined reg f) : Confined reg (T.run f) := by
  refine ((h.band hb).confined (reg := reg)).mpr ?_
  intro k hk hn a
  rw [h.mode hb hk, hb.confined.mp hr k hk hn, (h.row_linear hk _).map_zero]

theorem Valid.of_lines [ClockTheory] [IntegrationTheory]
    (h : T.Valid) (hp : P.Stable) (hb : Band w f)
    (hf : ∀ k, CartInt k → line f k ≠ 0 →
      P (sound k (fun a => T.row k a (line f k a)))) : P (T.run f) := by
  refine (h.band hb).of_lines hp fun k hk => ?_
  rw [funext (h.mode hb hk)]
  by_cases hz : line f k = 0
  · simp only [hz, Pi.zero_apply]
    rw [show sound k (fun a => T.row k a (0 : K4 → KC)) = 0 from
      funext fun z => by simp [sound, (h.row_linear hk _).map_zero]]
    exact Hull.Stable.zero hp
  exact hf k hk hz

end Op

/-! ## Matrix-valued operators reduced to scalar tests -/

/-- Operators acting on matrix fields. The horizontal symbol
doesn't have to know the sky. -/
structure Device (m : Menu) where
  run : Frames m → Frames m
  row : Spool m → MF → MF

def lines (X : Frames m) (k : Spool m) (a : Air) : MF :=
  Clock.mode (fun s => X (a,s)) k

structure Device.Valid (D : Device m) : Prop where
  linear : IsLinearMap KC D.run
  row_linear {k} : CartInt k → IsLinearMap KC (D.row k)
  band {w : ℝ} {X : Frames m} : (Band w).Matrix X → (Band w).Matrix (D.run X)
  mode {w : ℝ} {X : Frames m} : (Band w).Matrix X → ∀ {k}, CartInt k → ∀ a,
    lines (D.run X) k a = D.row k (lines X k a)

abbrev Cell := Fin 4 × Fin 4

section
variable {I : Type}

def pick (c : Cell) : (I → KM) →ₗ[KC] I → KC :=
  (Matrix.entryLinearMap KC KC c.1 c.2).compLeft _

def plug (c : Cell) : (I → KC) →ₗ[KC] I → KM :=
  (Matrix.singleLinearMap KC c.1 c.2).compLeft _

omit [Request] [Design] [Forecast] [Size] in
theorem circuit (A : I → KM) : ∑ c, plug c (pick c A) = A := by
  rw [Fintype.sum_prod_type]
  funext x
  simp only [Finset.sum_apply]
  exact (Matrix.matrix_eq_sum_single (A x)).symm

omit [Request] [Design] [Forecast] [Size] in
theorem plugged {Q : Space I} (hz : Q 0) {F} (hf : Q F) (c) :
    Q.Matrix (plug c F) := by
  intro i j
  change Q (fun x => Matrix.single c.1 c.2 (F x) i j)
  by_cases h : c.1 = i ∧ c.2 = j
  · simpa only [Matrix.single_apply, ite_eq_left h] using hf
  · simp only [Matrix.single_apply, ite_eq_right h]
    exact hz

end

namespace Device

/-- Matrix component of an operator, input cell to output cell. -/
def wire (D : Device m) (c d : Cell) : Op m where
  run f := pick d (D.run (plug c f))
  row k _ f := pick d (D.row k (plug c f))

theorem pick_lines (X : Frames m) (c k a) :
    pick c (lines X k a) = line (pick c X) k a :=
  funext fun x => Clock.mode_entry (fun s => X (a,s)) k x c.1 c.2

theorem plug_line (f : Film m) (c k a) :
    plug c (line f k a) = lines (plug c f) k a :=
  funext fun x => Clock.map_mode (Matrix.singleLinearMap KC c.1 c.2)
    (fun s => f (a,s)) k x

variable {D : Device m}

theorem Valid.wire (h : D.Valid) (c d) : (D.wire c d).Valid where
  linear := ((pick d).comp ((h.linear.mk' _).comp (plug c))).isLinear
  row_linear hk _ := ((pick d).comp (((h.row_linear hk).mk' _).comp (plug c))).isLinear
  band hf := h.band (plugged Band.zero hf c) d.1 d.2
  mode hf _ hk a := by
    simp only [Device.wire, ← pick_lines, plug_line]
    rw [h.mode (plugged Band.zero hf c) hk]

theorem Valid.sum (h : D.Valid) (X : Frames m) (d) :
    pick d (D.run X) = ∑ c, (D.wire c d).run (pick c X) := by
  have e := map_sum ((pick d).comp (h.linear.mk' _)) (fun c => plug c (pick c X)) Finset.univ
  rw [circuit] at e
  exact e

end Device

section
variable {I R : Type} [Reps I R] [Prices I] {Q : Space I}

omit [Request] [Design] [Forecast] [Size]

theorem zeroIn (h : Q.Stable) : Q 0 :=
  Hull.Stable.zero h

theorem addIn (h : Q.Stable) {Y Z} (hy : Q Y) (hz : Q Z) : Q (Y + Z) :=
  Hull.Stable.add h (f := fun _ => Y) (g := fun _ => Z) hy hz

theorem subIn (h : Q.Stable) {Y Z} (hy : Q Y) (hz : Q Z) : Q (Y - Z) :=
  Hull.Stable.sub h (f := fun _ => Y) (g := fun _ => Z) hy hz

theorem sumIn (h : Q.Stable) {ι : Type} [Fintype ι] {Y : ι → I → KC}
    (hy : ∀ i, Q (Y i)) : Q (∑ i, Y i) := by
  have hh := Hull.Stable.sum h (F := fun i _ => Y i)
    (u := Finset.univ) fun i _ => hy i
  simpa only [Space.unit, Finset.sum_apply] using hh

theorem integralIn (h : Q.Stable) {A B : Type} [Reps A B] {μ : MeasureZ A} [μ.Finite]
    {Y : A → I → KC} (hl : LiftsOn (Function.uncurry Y) (μ.set ×ˢ Set.univ))
    (hy : ∀ a ∈ μ.set, Q (Y a)) : Q (fun x => ∫ᶻ a, Y a x ∂μ) :=
  Hull.Stable.integral h (F := fun a _ => Y a) (fun _ => hl) hy

end

theorem Device.Valid.kit {D : Device m} (h : D.Valid) (hp : P.Stable)
    (hw : ∀ c d, P ((D.wire c d).run (pick c X))) :
    P.Matrix (D.run X) := by
  intro i j
  change P (pick (i,j) _)
  rw [h.sum]
  exact sumIn hp fun c => hw c (i,j)

/-! ## Horizontal kernels -/

namespace Device
open Axis G.Lyre

/-- Plain kernel play. -/
def play (u : Kernel (Fin (G.dim m))) : Device m where
  run X z := u.play (fun t => X (z.1, t)) z.2
  row := u

/-- Oscillatory projection. -/
def osc : Device m where
  run X z := Clock.osc (fun t => X (z.1, t)) z.2
  row k F := by classical exact if k = 0 then 0 else F

theorem valid_play [ClockTheory] {u : Kernel (Fin (G.dim m))} (h : Nylon u) :
    (play u).Valid where
  linear := by
    have hl := Kernel.play_linear h.linear
    constructor
    · intro X Y
      exact funext fun z => congrFun
        (hl.map_add (fun t => X (z.1, t)) (fun t => Y (z.1, t))) _
    · intro c X
      exact funext fun z => congrFun (hl.map_smul c (fun t => X (z.1, t))) _
  row_linear := h.linear _
  band hx := band_frames.mpr (h.band (band_frames.mp hx) (Clock.bounded_price _))
  mode hx _ hk a := funext fun x =>
    congrFun (h.mode (band_frames.mp hx) (Clock.bounded_price _) hk) (a,x)

theorem valid_osc [ClockTheory] [FourierTheory] : (osc (m := m)).Valid := by
  classical
  have h0 (Y : Spool m × Air × K4 → KM) {k} (hk : CartInt k) (p) :
      Clock.mode (Clock.osc Y) k p =
        if k = 0 then 0 else Clock.mode Y k p := by
    rw [Clock.osc, ← Clock.mode_DC, Clock.mode_sub, Pi.sub_apply, Pi.sub_apply]
    have h := fourierCoeffZ_const (Clock.mode Y 0 p) hk
    change Clock.mode (inert (Clock.mode Y 0)) k p = _ at h
    rw [h]
    split
    · subst k; simp
    · simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro X Y
      exact funext fun z => congrFun (Clock.osc_add (joint X) (joint Y))
        (z.2.1,z.1,z.2.2)
    intro c X
    have e : Clock.osc (c • joint X) = c • Clock.osc (joint X) := by
      simp only [Clock.osc, ← Clock.mode_DC, Clock.mode_smul, smul_sub]
      rfl
    exact funext fun z => congrFun e (z.2.1,z.1,z.2.2)
  · intro k _
    by_cases hz : k = 0 <;> simp only [osc, hz, ite_true, ite_false]
    · exact (0 : MF →ₗ[KC] MF).isLinear
    · exact LinearMap.id.isLinear
  · intro w X hx
    rw [band_frames] at hx ⊢
    change Clock.Band _ (Clock.osc (joint X))
    refine ⟨?_, hx.periodic.sub (fun _ _ _ _ => rfl), ?_⟩
    · rw [Clock.osc, ← Clock.mode_DC]
      exact hx.lifts.sub (LiftsOn.id.snd.post (Clock.lifts_mode hx.lifts 0))
    intro k hk hn
    funext p
    rw [h0 _ hk, hx.spectrum k hk hn]
    simp
  · intro w X _ k hk a
    funext x
    have h := h0 (joint X) hk (a,x)
    by_cases hz : k = 0 <;> simp only [osc, hz, ite_true, ite_false] at h ⊢ <;> exact h

def comp (D E : Device m) : Device m where
  run := D.run ∘ E.run
  row k := D.row k ∘ E.row k

def sub (D E : Device m) : Device m where
  run := D.run - E.run
  row k := D.row k - E.row k

theorem Valid.comp {D E : Device m} (h : D.Valid) (i : E.Valid) : (D.comp E).Valid where
  linear := ((h.linear.mk' _).comp (i.linear.mk' _)).isLinear
  row_linear hk := (((h.row_linear hk).mk' _).comp ((i.row_linear hk).mk' _)).isLinear
  band hx := h.band (i.band hx)
  mode hx _ hk a := (h.mode (i.band hx) hk a).trans (by rw [i.mode hx hk]; rfl)

theorem Valid.sub {D E : Device m} (h : D.Valid) (i : E.Valid) : (D.sub E).Valid where
  linear := ((h.linear.mk' _) - (i.linear.mk' _)).isLinear
  row_linear hk := (((h.row_linear hk).mk' _) - ((i.row_linear hk).mk' _)).isLinear
  band hx := band_frames.mpr
    ((band_frames.mp (h.band hx)).sub (band_frames.mp (i.band hx)))
  mode := by
    intro w X hx k hk a
    have e : lines ((D.sub E).run X) k a = lines (D.run X) k a - lines (E.run X) k a :=
      congrFun (Clock.mode_sub (fun t => D.run X (a,t)) (fun t => E.run X (a,t))) _
    rw [e, h.mode hx hk, i.mode hx hk]
    rfl

end Device

/-- Operator choices for vacuum elimination. -/
inductive Key
  | buzz
  | C
  | T

section
variable (d : Dock (Fin (G.dim m))) (r : Ret)

/-- After removing the mean. -/
def keyRaw : Key → Device m :=
  let b := Device.play (d.buzz r)
  fun
    | .buzz => b
    | .C =>
      let k := Device.play d.horn.C
      k.sub (b.comp k)
    | .T =>
      let k := Device.play d.horn.T
      k.sub (b.comp k)

/-- Including the oscillatory projection. -/
def key (s : Key) : Device m :=
  (keyRaw d r s).comp .osc

open Device in
theorem validKeyRaw [ClockTheory] (h : d.Safe) (s : Key) : (keyRaw d r s).Valid := by
  have b := valid_play (h.buzz r)
  have c := valid_play h.C
  have t := valid_play h.T
  cases s
  · exact b
  · exact c.sub (b.comp c)
  · exact t.sub (b.comp t)

theorem validKey [ClockTheory] [FourierTheory] (h : d.Safe) (s : Key) :
    (key d r s).Valid :=
  (validKeyRaw d r h s).comp Device.valid_osc

open scoped Classical in
theorem row_key (s : Key) (k F) :
    (key d r s).row k F = (keyRaw d r s).row k (if k = 0 then 0 else F) :=
  rfl

end

/-- Scalar microscope paint. -/
def paint (R : Spool m → K4 → KC) : Op m where
  run f z := Lucid.Scope.paint R (fun p => f (z.1,p)) z.2
  row k _ u := R k * u

theorem validPaint [ClockTheory] {R : Spool m → K4 → KC} (h : Clock.LiftsSeq R) :
    (paint R).Valid := by
  let r : Spool m → Air × K4 → KC := fun k y => R k y.2
  have hl {w} {f : Film m} (hf : Band w f) :
      Clock.LiftsSeq (r * Clock.mode (joint f)) :=
    (h.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.snd) (fun _ hk => hk)).mul
      (Clock.lifts_mode_seq hf.clock.lifts)
  have hs {w} {f : Film m} (hf : Band w f) :
      Clock.Supported {k | Price (-w) k} (r * Clock.mode (joint f)) := by
    intro k hk hn
    rw [Pi.mul_apply, hf.clock.spectrum k hk hn, mul_zero]
  refine ⟨?_, fun {k} _ _ => (LinearMap.mulLeft KC (R k)).isLinear, ?_, ?_⟩
  · let e := Clock.paintLinear.comp ((LinearMap.mulLeft KC r).comp Clock.modeLinear)
    constructor
    · exact fun f g => funext fun z =>
        congrFun (e.map_add (joint f) (joint g)) (z.2.1,z.1,z.2.2)
    · exact fun c f => funext fun z =>
        congrFun (e.map_smul c (joint f)) (z.2.1,z.1,z.2.2)
  · exact fun hf => Clock.band_paint (hl hf) (Clock.bounded_price _) (hs hf)
  · exact fun hf _ hk a => funext fun x =>
      congrFun (Clock.mode_paint (hl hf) (Clock.bounded_price _) (hs hf) hk) (a,x)

/-- Action on spacetime fibers. -/
def echo (E : Air → (K4 → KC) → K4 → KC) : Op m where
  run f z := E z.1 (fun x => f (z.1,z.2.1,x)) z.2.2
  row _ := E

open DSL in
omit [Request] [Design] [Forecast] [Size] in
theorem linear_move (n : Move) (r : Ruling) : IsLinearMap KC (n.op r) := by
  constructor
  · intro f g; funext x
    simp only [Pi.add_apply, Move.op, Chart.push, Move.onChart, Move.slope, ChirpPair.edge,
      mul_add, integralZ_add, Finset.sum_add_distrib]
  intro z f; funext x
  have sm (y : K → KC) : z * integralZ volumeZ y = ∫ᶻ x, z * y x :=
    map_integralZ _ y (LinearMap.mulLeft K z)
  simp only [Pi.smul_apply, Move.op, Chart.push, Move.onChart, Move.slope, ChirpPair.edge,
    smul_eq_mul]
  rw [mul_left_comm z, Finset.mul_sum _ _ z]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm z, sm]
  simp only [mul_left_comm z]

theorem validEcho [ClockTheory] [IntegrationTheory] {r : Oracle} {l : Load} (hr : r.Valid)
    {E} (he : E ∈ (r.cue l).move) (lin : ∀ a, IsLinearMap KC (E a)) :
    (echo (m := m) E).Valid := by
  have norm := hr.normal (i := Fin (G.dim m)) (ρ := Unit) he
  have mode {w} {f : Film m} (hf : Band w f) (k a) :
      line ((echo E).run f) k a = E a (line f k a) := by
    let F : Spool m → Unit → Aux Unit × Wall m → KC :=
      fun t _ z => waveZ (-k) t • f (z.2.1,t,z.2.2.2)
    have lf : Hull.Joint unitZ F := fun _ =>
      (LiftsOn.pairZ (.const _) LiftsOn.id.fst).wave.mul
        ((LiftsOn.id.snd.snd.fst.pair (LiftsOn.id.fst.pair
          LiftsOn.id.snd.snd.snd.snd)).post hf.lifts)
    have eq : Hull.bary unitZ F = fun _ z => line f k z.2.1 z.2.2.2 := by
      funext _ z
      exact (fourierCoeffZ_apply _ _).symm
    have bg : Hull.Good (Hull.bary unitZ F) := by
      rw [eq]
      exact fun _ => (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.snd).post
        (Clock.lifts_mode hf.clock.lifts k)
    have h := (norm.map_bary lf (fun t ht u => (lf u).comp
      ((LiftsOn.const t).pair .id) fun _ _ => ⟨ht, Set.mem_univ _⟩) bg).2
    rw [eq] at h
    funext x
    symm
    refine (congrFun (congrFun h ()) (0,a,0,x)).trans ?_
    rw [line, Clock.mode_apply, fourierCoeffZ_apply, Hull.bary]
    exact integralZ_congr fun t _ => congrFun
      ((lin a).map_smul (waveZ (-k) t) (fun y => f (a,t,y))) x
  refine ⟨?_, fun _ a => lin a, ?_, fun hf k _ a => mode hf k a⟩
  · constructor
    · intro f g
      exact funext fun (a,t,x) =>
        congrFun ((lin a).map_add (fun y => f (a,t,y)) (fun y => g (a,t,y))) x
    · intro c f
      exact funext fun (a,t,x) =>
        congrFun ((lin a).map_smul c (fun y => f (a,t,y))) x
  intro w f hf
  refine ⟨?_, ?_, ?_⟩
  · exact ((LiftsOn.const 0).pair
      (LiftsOn.id.snd.fst.pair (LiftsOn.id.fst.pair LiftsOn.id.snd.snd))).post
      (norm.good (f := fun _ z => f z.2) (fun _ => LiftsOn.id.snd.post hf.lifts) ())
  · intro p t u hu
    exact congrFun (congrArg (E p.1)
      (funext fun y => hf.per p.1 y t u hu)) p.2
  · intro k hk hn
    funext p
    have e : line f k p.1 = 0 := funext fun x =>
      congrFun (hf.clock.spectrum k hk hn) (p.1,x)
    change line ((echo E).run f) k p.1 p.2 = 0
    rw [mode hf, e, (lin _).map_zero]
    rfl

/-! ## The gate on G modes

There is one sector in which we want to check the gate horizontally
instead of slot by slot: the G-only frequencies, where the gate has
a stable band condition.
-/

section Quiet

/-- Mode criterion for being quiet at a point. -/
theorem quiet_iff [FourierTheory] (hf : Band w f) {a : Air} {x : K4} :
    (∀ t, f (a,t,x) = f (a,0,x)) ↔
      ∀ k, CartInt k → k ≠ 0 → line f k a x = 0 := by
  classical
  constructor
  · intro h k hk hn
    rw [line, Clock.mode_apply, funext h, fourierCoeffZ_const _ hk, ite_eq_right hn]
  intro h
  have e : (fun t => f (a,t,x)) = fun _ => line f 0 a x := by
    refine fourierCoeffZ_inj ?_ (hf.per _ _) (.const _) (fun _ _ _ => rfl) ?_
    · exact ((LiftsOn.const _).pair (LiftsOn.id.pair (.const _))).post hf.lifts
    intro k hk
    rw [fourierCoeffZ_const _ hk]
    split
    · subst k; rfl
    · exact h k hk ‹_›
  exact fun t => (congrFun e t).trans (congrFun e 0).symm

end Quiet

section
open Place Aurora
variable [Socket] {b : Book} {j : Jar b} {s : Show j} {G : Gate b.page} {l : Load}

structure Due (G : Gate m) (k : Spool m) (z : Air → K4 → KC) : Prop where
  ok {a θ x} : z a x ≠ 0 → G.ok (a,θ,x) (tag k)
  axis {x} : x ∈ G.focus → ∀ a θ u,
    z (a + Pi.single 1 u) x = G.weight u (a,θ,x) (tag k) * z a x
  quiet {x} : x ∈ G.quiet → k ≠ 0 → ∀ a, z a x = 0

theorem Due.zero {G : Gate m} {k} : Due G k 0 where
  ok h := (h rfl).elim
  axis _ _ _ _ := (mul_zero _).symm
  quiet _ _ _ := rfl

theorem Band.of_due [FourierTheory] [IntegrationTheory] {f : Film b.page} (hf : Band w f)
    (h : G.Tile s l)
    (hd : ∀ k, CartInt k → Due G k (line f k)) : G.Holds f where
  ok := by
    rintro ⟨a,θ,x⟩ k hk ne
    by_contra hn
    apply ne
    refine (seat_zero_iff hf.lifts hf.per _).mpr ?_ θ
    intro η hη
    by_contra he
    have ok := (hd _ (int_enc hk hη)).ok (a := a) (x := x) (θ := θ) he
    rw [tag_enc] at ok
    exact hn ok
  axis := by
    rintro ⟨a,θ,x⟩ k hk ha u
    let c := G.weight u (a,θ,x) k
    refine (seat_eq_iff hf.lifts hf.per
      (u := fun t => c • seat f (a,t,x) k) ?_ ?_).mpr ?_ θ
    · exact (LiftsOn.const c).mul (lifts_seat_angle hf.lifts _ _ _)
    · intro t v hv
      exact congrArg (c * ·) (periodic_seat hf.per a x k t v hv)
    intro η hη
    rw [fourierCoeffZ_smul, ← mode_enc hf.lifts]
    have hy := (hd _ (int_enc hk hη)).axis (h.axis.mp ha) a θ u
    rw [tag_enc] at hy
    exact hy
  quiet hx a := (quiet_iff hf).mpr fun k hk hn => (hd _ hk).quiet hx hn a

omit [Socket] [Size] in
theorem tile_matches (h : G.Tile s l) {L} (hg : groupG L) {x y}
    (hp : Price (101 * b.d) (y-x)) (a θ θ') : G.Matches (a,θ,x) (a,θ',y) L := by
  simpa only [← hg.1] using h.band hp a θ θ' L.2

variable {f : Film b.page}

theorem Band.due [FourierTheory] [IntegrationTheory]
    (hf : Band w f) (h : G.Tile s l) (hf' : G.Holds f)
    {k} (hk : CartInt k) (hg : groupG (tag k)) :
    Due G k (line f k) := by
  have hm (a x θ θ') := tile_matches h hg (x := x) (y := x) (by
    rw [sub_self]; exact .zero) a θ θ'
  refine ⟨?_, ?_, fun hx hn a => (quiet_iff hf).mp (hf'.quiet hx a) k hk hn⟩
  · intro a θ x he
    obtain ⟨t,ht⟩ := exists_seat_of_mode hf.lifts he
    exact (hm a x t θ).1.mp (hf'.ok (int_tag hk) ht)
  intro x hx a θ u
  let c := G.weight u (a,θ,x) (tag k)
  have e (t) : seat f (a + Pi.single 1 u,t,x) (tag k) =
      c • seat f (a,t,x) (tag k) := by
    have ha : G.axis (a,t,x) := h.axis.mpr hx
    refine (hf'.axis (int_tag hk) ha u).trans ?_
    by_cases hz : seat f (a,t,x) (tag k) = 0
    · rw [hz, mul_zero, smul_zero]
    rw [(hm a x t θ).2 ha (hf'.ok (int_tag hk) hz) u]; rfl
  rw [line, mode_seat hf.lifts]
  change fourierCoeffZ (fun θ => seat f (_,θ,x) (tag k)) _ = _
  rw [funext e, fourierCoeffZ_smul]
  exact congrArg (c * ·) (mode_seat hf.lifts a k x).symm

variable [FourierTheory] [IntegrationTheory] {T : Op b.page}

theorem Op.Valid.gate_local (ht : T.Valid)
    (hf : Band w f) (h : G.Tile s l) (hg : G.Holds f)
    (hc : Confined groupG f)
    (qa : ∀ k, CartInt k → groupG (tag k) → line f k ≠ 0 →
      ∀ a a' x c, (∀ y, Price (101 * b.d) (y-x) → line f k a' y = c * line f k a y) →
        T.row k a' (line f k a') x = c * T.row k a (line f k a) x) :
    G.Holds (T.run f) := by
  refine (ht.band hf).of_due h ?_
  intro k hk
  rw [funext (ht.mode hf hk)]
  by_cases hz : line f k = 0
  · have e : (fun a => T.row k a (line f k a)) = 0 := by
      funext a
      rw [hz, Pi.zero_apply, (ht.row_linear hk a).map_zero]
    rw [e]; exact .zero
  have hk' : groupG (tag k) := by
    by_contra hn
    exact hz (funext (hf.confined.mp hc k hk hn))
  have hd := hf.due h hg hk hk'
  have qo := qa k hk hk' hz
  have qz (a x) (hf : ∀ y, Price (101 * b.d) (y-x) → line f k a y = 0) :
      T.row k a (line f k a) x = 0 :=
    (qo a a x 0 (fun y hy => by rw [hf y hy, zero_mul])).trans (zero_mul _)
  refine ⟨?_, ?_, fun hx hn a =>
    qz a _ fun _ hy => hd.quiet (h.still hy hx) hn a⟩
  · intro a θ x he
    by_contra hn
    refine he (qz a x fun y hy => ?_)
    by_contra hne
    exact hn ((tile_matches h hk' hy a θ θ).1.mpr (hd.ok hne))
  intro x hx a θ u
  apply qo
  intro y hy
  rw [hd.axis (h.plate hy hx) a θ u]
  by_cases z : line f k a y = 0
  · rw [z, mul_zero, mul_zero]
  have hr := tile_matches h hk' hy a θ θ
  rw [hr.2 (h.axis.mpr hx) (hr.1.mpr (hd.ok z))]

theorem Op.Valid.gate_full (ht : T.Valid)
    (hf : Band w f) (h : G.Tile s l) (hg : G.Holds f)
    (hc : Confined groupG f)
    {U} (hr : G.Rail s .full U) :
    G.Holds (T.run f) := by
  refine (ht.band hf).of_due h fun k hk => ⟨?_, ?_, ?_⟩
  · intro a θ x he
    have hz : line f k a ≠ 0 := by
      intro hz
      rw [ht.mode hf hk, hz, (ht.row_linear hk a).map_zero] at he
      exact he rfl
    have hk' : groupG (tag k) := by
      by_contra hn
      exact hz (hf.confined.mp hc k hk hn a)
    obtain ⟨y,hy⟩ := Function.ne_iff.mp hz
    have ok := (hf.due h hg hk hk').ok (θ := θ) hy
    have e : tag k = (0,(tag k).2) := Prod.ext hk'.1 rfl
    rw [e] at ok ⊢
    exact hr.global rfl _ _ _ ok
  · rw [hr.focus rfl]
    exact fun hx => False.elim hx
  · rw [hr.quiet rfl]
    exact fun hx => False.elim hx

end

/-! ## Paths over E slots

Another useful feature of the horizontal representation is to
recognize when an operator acts diagonally already by seat. Here
are tools extracting that on E slots, given angle-independent path
formulas. They also express the action via scalar hops; these
formulas are used to check compatibility with the gate, slot and
ceremony tests.
-/

section
open G.Lyre Axis
variable [Place.Socket]

abbrev Road (m : Menu) := G.Lyre.Path (Fin (G.dim m))

def nail (L : Label m) : Spool m := enc L.1 L.2 0

theorem int_nail {L : Label m} (h : CartInt L) : CartInt (nail L) :=
  int_enc h (cartInt_k.mp .zero)

/-- Candidate paths at E slots, with a representation at every
angular frequency. -/
def Device.Roads {I : Type} [Fintype I] (D : Device m) (p : I → Road m) : Prop :=
  ∀ L, CartInt L → groupE L → ∀ η, IntK η → ∀ F, Lifts F →
    D.row (enc L.1 L.2 η) F = ∑ i, (p i).op (nail L) F

variable [GenericTheory] [IntegrationTheory]

omit [Place.Socket] in
private theorem coeff_op (p : Road m) {k} (hk : CartInt k) (x) {g : K → MF}
    (hg : Lifts (Function.uncurry g)) (η) :
    fourierCoeffZ (fun θ => p.op k (g θ) x) η =
      p.op k (fun y => fourierCoeffZ (fun θ => g θ y) η) x := by
  refine (coeff_integral (μ := boxZ 0 1) (g :=
    fun t θ => p.b k x t (g θ (p.move k x t))) ?_ _).trans ?_
  · exact p.field.comp ((LiftsOn.const k).pair ((LiftsOn.const x).pair
      (LiftsOn.id.fst.pair ((LiftsOn.id.snd.pair (p.lifts.comp
        ((LiftsOn.const k).pair ((LiftsOn.const x).pair LiftsOn.id.fst))
        (fun _ _ => hk))).post hg)))) (fun _ _ => hk)
  · exact integralZ_congr (fun t _ => (map_fourierCoeffZ ((p.lin k hk x t).mk' _)
      (fun θ => g θ (p.move k x t)) η).symm)

variable [ClockTheory] [FourierTheory]
variable {D : Device m} {I : Type} [Fintype I] {p : I → Road m}

theorem Device.Roads.seat_run (hp : D.Roads p)
    (hv : D.Valid) (hx : (Band w).Matrix X)
    {L} (hl : CartInt L) (he : groupE L) (a θ x) :
    seat (D.run X) (a,θ,x) L =
      ∑ i, (p i).op (nail L) (fun y => seat X (a,θ,y) L) x := by
  have hk := int_nail hl
  have hb := band_frames.mp hx
  have hz := band_frames.mp (hv.band hx)
  have hy : Lifts X :=
    (LiftsOn.id.snd.fst.pair (LiftsOn.id.fst.pair LiftsOn.id.snd.snd)).post hb.lifts
  let g : K → MF := fun θ y => seat X (a,θ,y) L
  have lg : Lifts (Function.uncurry g) :=
    (((LiftsOn.const a).pair LiftsOn.id).pair (.const L)).post (lifts_seat hy)
  refine seat_of_mode_op
    ((LiftsOn.id.pair (.const (a,x))).post hz.lifts) (hz.periodic (a,x))
    hy (fun a x => hb.periodic (a,x)) (l := L)
    (U := fun F => ∑ i, (p i).op (nail L) F x)
    (.sum fun i _ => (p i).lifts_op (f := g) (.const _) (fun _ _ => hk)
      (.const _) (lg.mono (Set.subset_univ _))) ?_ ?_ θ
  · intro η _
    classical
    generalize (Finset.univ : Finset I) = s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, fourierCoeffZ_zero]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, fourierCoeffZ_add, ih]
      exact congrArg₂ _ (coeff_op _ hk _ lg _) rfl
  · intro η hη
    have hf : Lifts (lines X (enc L.1 L.2 η) a) :=
      ((LiftsOn.const a).pair .id).post (Clock.lifts_mode hb.lifts _)
    refine (congrFun (hv.mode hx (int_enc hl hη) a) x).trans ?_
    rw [hp L hl he η hη _ hf, Finset.sum_apply]
    rfl

theorem Device.Roads.pin (hp : D.Roads p) (hv : D.Valid)
    (hx : (Band w).Matrix X) {L} (hl : CartInt L) (he : groupE L) (a θ) :
    (fun x => seat (D.run X) (a,θ,x) L) =
      D.row (nail L) (fun x => seat X (a,θ,x) L) := by
  have hy : Lifts X :=
    (LiftsOn.id.snd.fst.pair (LiftsOn.id.fst.pair LiftsOn.id.snd.snd)).post
      (band_frames.mp hx).lifts
  rw [nail, hp L hl he 0 (cartInt_k.mp .zero) (fun x => seat X (a,θ,x) L)
    ((((LiftsOn.const a).pair ((LiftsOn.const θ).pair .id)).pair
      (.const L)).post (lifts_seat hy))]
  funext x
  rw [Finset.sum_apply, hp.seat_run hv hx hl he]

def step (p : Road m) (c d : Cell) (t : K) : Hop m where
  back u L := (u.1,u.2.1,p.move (nail L) u.2.2 t)
  mul u L := p.b (nail L) u.2.2 t (Matrix.single c.1 c.2 1) d.1 d.2

theorem Device.Roads.wire (hp : D.Roads p)
    (hv : D.Valid) (hf : Band w f) (c d : Cell)
    {L} (hl : CartInt L) (he : groupE L) (u) :
    seat ((D.wire c d).run f) u L =
      ∑ i, ∫ᶻ t in (0 : K)..1, (step (p i) c d t).run (seat f) u L := by
  have ex (y) : seat (plug c f) y L =
      seat f y L • Matrix.single c.1 c.2 (1 : KC) := by
    let M : KC →ₗ[KC] KM := Matrix.singleLinearMap KC c.1 c.2
    refine (map_seat f M _ _).symm.trans ?_
    change _ = _ • M 1
    rw [← map_smul, smul_eq_mul, mul_one]
  obtain ⟨a,θ,x⟩ := u
  refine (seat_entry (D.run (plug c f)) _ _ d.1 d.2).symm.trans ?_
  rw [hp.seat_run hv (plugged Band.zero hf _) hl he, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [G.Lyre.Path.op, Axis.Kernel.path]
  refine (map_integralZ _ _
    ((Matrix.entryLinearMap KC KC d.1 d.2).restrictScalars K)).trans
      (integralZ_congr fun t _ => ?_)
  rw [ex, ((p i).lin _ (int_nail hl) _ _).map_smul]
  exact mul_comm _ _

omit [GenericTheory] [IntegrationTheory] [ClockTheory] in
theorem step_joint (p : Road m) (c d : Cell) (hf : Band w f) (U : Set K) :
    LiftsOn (fun z : K × PixelSite × Label m =>
      (step p c d z.1).run (seat f) z.2.1 z.2.2)
      (U ×ˢ {y | CartInt y.2}) := by
  have ht : LiftsOn id (U ×ˢ {y : PixelSite × Label m | CartInt y.2}) := .id
  have hx := ht.snd.fst.snd.snd
  have hk := liftsOn_enc ht.snd.snd.fst ht.snd.snd.snd (.const 0)
  have hy := p.lifts.comp (hk.pair (hx.pair ht.fst)) fun _ h => int_nail h.2
  have hb := p.field.comp
    (hk.pair (hx.pair (ht.fst.pair (.const (Matrix.single c.1 c.2 1))))) fun _ h =>
      int_nail h.2
  exact (hb.entry d.1 d.2).mul
    (((ht.snd.fst.fst.pair (ht.snd.fst.snd.fst.pair hy)).pair ht.snd.snd).post
      (lifts_seat hf.lifts))

section
attribute [local irreducible] step Hop.run

omit [GenericTheory] [IntegrationTheory] [ClockTheory] in
theorem step_lifts (p : Road m) (c d : Cell) (hf : Band w f) (t) :
    LiftsOn (Function.uncurry ((step p c d t).run (seat f))) {y | CartInt y.2} :=
  (step_joint p c d hf Set.univ).comp ((LiftsOn.const t).pair .id)
    fun _ h => ⟨Set.mem_univ _, h⟩

end

omit [GenericTheory] [IntegrationTheory] [ClockTheory] [FourierTheory] in
theorem step_loop (p : Road m) (c d : Cell) (hf : Band w f) (t a x L) :
    PeriodicZ (fun θ => (step p c d t).run (seat f) (a,θ,x) L) :=
  fun θ v h => congrArg (_ * ·) (periodic_seat hf.per a (p.move _ x t) L θ v h)

omit [GenericTheory] in
theorem Band.seat_eq (hf : Band w f) (hg : Band w g)
    (h : ∀ u L, CartInt L → seat f u L = seat g u L) : f = g := by
  apply hf.eq hg
  intro k hk a
  funext x
  rw [line, line, mode_seat hf.lifts, mode_seat hg.lifts]
  exact congrArg (fun F => fourierCoeffZ F (chi k))
    (funext fun θ => h (a,θ,x) _ (int_tag hk))

/-- On E inputs, for preservation it suffices to test hops. -/
theorem Device.Roads.stable (hp : D.Roads p) (hv : D.Valid)
    (hs : P.Stable) (hr : ∀ {y}, P y → Film.Regular w y)
    (hf : Band w f) (hc : Confined groupE f) (c d)
    (h : ∀ i t, ∃ g, P g ∧ ∀ u L, CartInt L →
      seat g u L = (step (p i) c d t).run (seat f) u L) :
    P ((D.wire c d).run f) := by
  choose g hg eq using h
  let U := (boxZ 0 (1 : K)).set
  have hl (i) : LiftsOn (Function.uncurry (g i)) (U ×ˢ Set.univ) := by
    refine (liftsOn_printFilm_joint (s := fun t => seat (g i t))
      ((step_joint (p i) c d hf U).congr fun z hz => (eq _ _ _ _ hz.2).symm)
      (p := -w) (fun t _ _ _ => (hr (hg i t)).seats.price)).congr ?_
    exact fun z _ => congrFun (hr (hg i z.1)).print_seat z.2
  let y := ∑ i, (fun x => ∫ᶻ t in (0 : K)..1, g i t x)
  have hy : P y := sumIn hs fun i => integralIn hs (hl i) fun t _ => hg i t
  have hw := hv.wire c d
  suffices e : (D.wire c d).run f = y from e.symm ▸ hy
  refine (hw.band hf).seat_eq (hr hy).band fun u L hk => ?_
  calc
    _ = ∑ i, ∫ᶻ t in (0 : K)..1, (step (p i) c d t).run (seat f) u L := by
      by_cases he : groupE L
      · exact hp.wire hv hf c d hk he u
      rw [not_ne_iff.mp (mt (hw.confined hf hc (d := u) hk) he)]
      have e (z) : seat f z L = 0 := not_ne_iff.mp (mt (hc hk) he)
      simp only [Hop.run, e, mul_zero, integralZ_zero, Finset.sum_const_zero]
    _ = _ := by
      rw [show y = _ from rfl, seat_sum, Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [seat_integral (hl i)]
      exact integralZ_congr fun t _ => (eq i t u L hk).symm

end

/-! ## Ticket criterion for hops -/

section
open Place Aurora
variable [Socket]
variable {G : Gate m} {H : Hop m}

def Supported (U : Set K4) : Panel m :=
  fun f => ∀ a k x, x ∉ U → f (a,k,x) = 0

theorem seat_of_zero {d : PixelSite} (h : ∀ t, f (d.1,t,d.2.2) = 0) (L) :
    seat f d L = 0 := by
  unfold seat
  simp only [h, fourierCoeffZ_zero]

theorem Supported.mem {U} (h : Supported U f) {d L} (he : seat f d L ≠ 0) :
    d.2.2 ∈ U := by
  by_contra hn
  exact he (seat_of_zero (fun _ => h _ _ _ hn) _)

variable [FourierTheory]

theorem Band.zero_of_seat (hf : Band w f) {a x}
    (h : ∀ t L, CartInt L → seat f (a,t,x) L = 0) (k) :
    f (a,k,x) = 0 := by
  have e : slice f (a, chi k, x) = fun _ => 0 := by
    refine fourierCoeffZ_inj (lifts_slice hf.lifts _) (periodic_slice hf.per _)
      (.const _) (fun _ _ _ => rfl) fun L hl => ?_
    rw [← seat_slice, fourierCoeffZ_zero]
    exact h _ L hl
  simpa only [slice, atSlot, enc_decode] using congrFun e (eh k, gh k)

theorem silent (hf : G.Holds f) {d L} (hl : CartInt L) (hne : L ≠ 0)
    (hq : d.2.2 ∈ G.quiet) :
    seat f d L = 0 := by
  classical
  rw [seat]
  have hc : (fun z : Label m => f (d.1,enc z.1 z.2 d.2.1,d.2.2)) =
      fun _ => f (d.1,0,d.2.2) := funext fun _ => hf.quiet hq _ _
  rw [hc, fourierCoeffZ_const _ hl, ite_eq_right hne]

theorem hop_gate (hg : Band w g)
    (eq : ∀ d L, CartInt L → seat g d L = H.run (seat f) d L)
    (hf : G.Holds f)
    (hz : ∀ d, seat g d 0 = 0)
    (ha : ∀ d, G.axis d ↔ d.2.2 ∈ G.focus)
    (back : ∀ d L u, H.back (d.shift u) L = (H.back d L).shift u)
    (ht : ∀ d L, CartInt L → H.mul d L ≠ 0 → seat f (H.back d L) L ≠ 0 →
      G.Ticketed d (H.back d L) L ∧ ∀ u, H.mul (d.shift u) L = H.mul d L) :
    G.Holds g := by
  have rev (d : PixelSite) (u) : (d.shift u).shift (-u) = d := by
    simp [PixelSite.shift, Pi.single_neg]
  have step {d L} (hl : CartInt L) (he : seat g d L ≠ 0) :
      G.ok d L ∧ d.2.2 ∉ G.quiet ∧
        (G.axis d → ∀ u, seat g (d.shift u) L ≠ 0) ∧
        (G.axis d → ∀ u,
          seat g (d.shift u) L = G.weight u d L * seat g d L) := by
    have hn : L ≠ 0 := by rintro rfl; exact he (hz _)
    rw [eq _ _ hl, Hop.run] at he
    obtain ⟨hm,hc⟩ := mul_ne_zero_iff.mp he
    obtain ⟨tk,sm⟩ := ht d L hl hm hc
    refine ⟨tk.ok, fun h => hc (silent hf hl hn (tk.quiet h)), ?_, ?_⟩
    · intro hx u
      rw [eq _ _ hl, Hop.run, sm, back]
      refine mul_ne_zero hm fun hy => hc ?_
      have hw : G.axis ((H.back d L).shift u) :=
        (ha _).mpr ((ha (H.back d L)).mp (tk.fee hx).1)
      have e := hf.axis hl hw (-u)
      rwa [rev, hy, mul_zero] at e
    intro hx u
    rw [eq _ _ hl, Hop.run, sm, back, eq _ _ hl, Hop.run,
      hf.axis hl (tk.fee hx).1, (tk.fee hx).2 u, mul_left_comm]
  refine ⟨fun hl he => (step hl he).1, ?_, ?_⟩
  · intro d L hl hx u
    by_cases he : seat g d L ≠ 0
    · exact (step hl he).2.2.2 hx u
    rw [not_ne_iff.mp he, mul_zero]
    by_contra hy
    have e := (step hl hy).2.2.1 ((ha _).mpr ((ha d).mp hx)) (-u)
    rw [rev] at e
    exact he e
  intro x hx a
  have hh := hg.zero_of_seat (x := x) (a := a) fun _ _ hl =>
    not_ne_iff.mp (fun he => (step hl he).2.1 hx)
  exact fun _ => (hh _).trans (hh 0).symm

end

/-! ## Mac operators with trivial action on the pulse angle -/

section

/-- At zero label, every angle frequency has the same action
(a scalar multiplier or zero on each wire). -/
def Device.Rest [Place.Socket] (D : Device m) : Prop :=
  ∀ c d, ∃ z : KC, ∀ η a F, (D.wire c d).row (enc 0 0 η) a F = z • F

variable [Place.Socket] [FourierTheory] [IntegrationTheory]
  {D : Device m} {I : Type} [Fintype I] {p : I → Road m}

theorem Device.Rest.seat (hr : D.Rest) (hv : D.Valid) (c d) :
    ∃ z : KC, ∀ f : Film m, Band w f → ∀ u,
      Engine.seat ((D.wire c d).run f) u 0 = z * Engine.seat f u 0 := by
  obtain ⟨z,hz⟩ := hr c d
  refine ⟨z, ?_⟩
  rintro f hf ⟨a,θ,x⟩
  have ht := hv.wire c d
  have hg := ht.band hf
  refine (seat_eq_iff hg.lifts hg.per (l := 0)
    (u := fun t => z • Engine.seat f (a,t,x) 0) ?_ ?_).mpr ?_ θ
  · exact (LiftsOn.const z).mul (lifts_seat_angle hf.lifts ..)
  · exact fun _ _ h => congrArg (z • ·) (periodic_seat hf.per _ _ _ _ _ h)
  intro η hη
  rw [fourierCoeffZ_smul, ← mode_enc hf.lifts]
  change line _ (enc 0 0 η) a x = _
  rw [ht.mode hf (cartInt_enc.mpr ⟨.zero,.zero,hη⟩), hz]
  rfl

variable [ClockTheory] [GenericTheory]

theorem Device.Roads.nonzero (hp : D.Roads p) (hv : D.Valid) (hf : Band w f)
    (hh : hushed m f) (c d) {L} (hl : CartInt L) (hne : L ≠ 0) (u) :
    seat ((D.wire c d).run f) u L =
      ∑ i, ∫ᶻ t in (0 : K)..1, (step (p i) c d t).run (seat f) u L := by
  by_cases he : L.1 ≠ 0
  · exact hp.wire hv hf c d hl he u
  have e := not_ne_iff.mp he
  have hg : groupG L := ⟨e, fun en => hne (Prod.ext e en)⟩
  have z : seat ((D.wire c d).run f) u L = 0 :=
    not_ne_iff.mp fun hz => (hv.wire c d).confined hf hh hl hz hg
  have eq (v) : seat f v L = 0 :=
    not_ne_iff.mp fun hz => hh hl hz hg
  simp only [z, Hop.run, eq, mul_zero, integralZ_zero, Finset.sum_const_zero]

section
attribute [local irreducible] step Hop.run Device.wire

theorem Device.Roads.tunes [ArcTheory] [RailTheory] (hp : D.Roads p) (hv : D.Valid) (hr : D.Rest)
    {σ : Scan m} (hs : σ.Valid) {Y : K → Frames m}
    (hb : ∀ t ∈ σ.wash.set, (Band w).Matrix (Y t))
    (hh : ∀ t ∈ σ.wash.set, (hushed m).Matrix (Y t))
    (hy : ∀ c, σ.Tunes fun t => seat (pick c (Y t)))
    (ht : ∀ i c d v, σ.Tunes fun t => (step (p i) c d v).run (seat (pick c (Y t)))) (d) :
    σ.Tunes fun t => seat (pick d (D.run (Y t))) := by
  simp only [hv.sum, seat_sum]
  refine Scan.Tunes.sum fun c _ => ?_
  let F t := pick c (Y t)
  have bf (t) (h : t ∈ σ.wash.set) : Band w (F t) := hb t h _ _
  intro L hl
  by_cases he : L = 0
  · subst L
    obtain ⟨z,hz⟩ := hr.seat (w := w) hv c d
    refine ((hy c).smul (.const z) 0 hl).congr fun t h => ?_
    simp only [hs.turn_zero h, Pi.smul_apply, smul_eq_mul]
    exact congrArg (_ * ·) (hz _ (bf t h) _).symm
  have tune : σ.Tunes (fun t => ∑ i, fun u L =>
      ∫ᶻ v in (0 : K)..1, (step (p i) c d v).run (seat (F t)) u L) := by
    refine Scan.Tunes.sum fun i _ => Scan.Tunes.integral_finite (fun v _ => ht i c d v)
      (fun t h k hk => ?_)
    exact (step_joint (p i) c d (bf t h) (boxZ 0 1).set).comp
      (LiftsOn.id.pair (.const (σ.path t, σ.turn t k))) fun v h' => ⟨h',(hs.lat h k).mpr hk⟩
  refine (tune L hl).congr fun t h => ?_
  have hne : σ.turn t L ≠ 0 := by
    obtain ⟨r,e⟩ := hs.rev h
    rw [e]
    exact (map_ne_zero_iff r r.injective).mpr he
  simp only [Finset.sum_apply]
  exact congrArg (_ * ·) (hp.nonzero hv (bf t h) (hh t h _ _) c d
    ((hs.lat h L).mpr hl) hne _).symm

end

omit [ClockTheory] [GenericTheory] [IntegrationTheory] in
theorem slice_eq_iff (hf : Band w f) (hg : Band w g) {u u' : PixelSite} {z : Label m} :
    (∀ v, slice f u v = slice g u' (v + z)) ↔
      ∀ L, CartInt L → seat f u L = waveZ L z * seat g u' L := by
  have he (L) (h : CartInt L) :
      waveZ L z * seat g u' L = fourierCoeffZ (fun v => slice g u' (v+z)) L :=
    (fourierCoeffZ_translate (lifts_slice hg.lifts _) (periodic_slice hg.per _) z h).symm
  constructor
  · intro h L hl
    rw [seat_slice, he L hl, funext h]
  intro h
  refine congrFun (fourierCoeffZ_inj (lifts_slice hf.lifts _) (periodic_slice hf.per _)
    ((LiftsOn.id.add (.const z)).post (lifts_slice hg.lifts _)) ?_
    (fun L hl => (h L hl).trans (he L hl)))
  intro t v hv
  dsimp only
  rw [add_right_comm]
  exact periodic_slice hg.per _ _ _ hv

/-- Hushed inputs with no effective hop. -/
def Spot (p : I → Road m) : Panel m := fun f =>
  hushed m f ∧ ∀ i c d v u L, CartInt L →
    (step (p i) c d v).run (seat f) u L ≠ 0 →
    (step (p i) c d v).back u L = u

theorem Device.Roads.factor (hp : D.Roads p) (hv : D.Valid) (hr : D.Rest)
    (c d) {L} (hl : CartInt L) (x) :
    ∃ z : KC, ∀ f, Band w f → Spot p f → ∀ a θ,
      seat ((D.wire c d).run f) (a,θ,x) L = z * seat f (a,θ,x) L := by
  classical
  by_cases hn : L = 0
  · subst L
    obtain ⟨z,hz⟩ := hr.seat (w := w) hv c d
    exact ⟨z, fun f hf _ _ _ => hz f hf _⟩
  let r i v : KC := if (p i).move (nail L) x v = x then
    (step (p i) c d v).mul (0,0,x) L else 0
  refine ⟨∑ i, ∫ᶻ v in (0 : K)..1, r i v, ?_⟩
  intro f hf h a θ
  rw [hp.nonzero hv hf h.1 c d hl hn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (map_integralZ (boxZ 0 1) (r i)
    (LinearMap.mulRight K (seat f (a,θ,x) L))).symm
  refine integralZ_congr fun v _ => ?_
  change _ = r i v * _
  dsimp only [r]
  split
  · next he =>
    have ee : (step (p i) c d v).back (a,θ,x) L = (a,θ,x) := by
      simp only [step, he]
    rw [Hop.run, ee]
    rfl
  · next he =>
    rw [zero_mul]
    by_contra ha
    exact he (congrArg (fun z => z.2.2) (h.2 _ _ _ _ _ _ hl ha))

theorem Device.Roads.slice (hp : D.Roads p) (hv : D.Valid) (hr : D.Rest)
    {Y : Frames m} (bx : (Band w).Matrix X) (by_ : (Band w).Matrix Y)
    (hx : (Spot p).Matrix X) (hy : (Spot p).Matrix Y)
    {U a a' θ θ' z}
    (e : Slice U a a' θ θ' z (Function.curry X) (Function.curry Y)) :
    Slice U a a' θ θ' z (Function.curry (D.run X)) (Function.curry (D.run Y)) := by
  intro x xm v
  refine Matrix.ext fun i j => ?_
  let d := (i,j)
  have bd : Band w (pick d (D.run X)) := hv.band bx i j
  refine (slice_eq_iff (u := (a,θ,x)) (u' := (a',θ',x)) (z := z) bd
    (g := pick d (D.run Y)) (hv.band by_ i j)).mpr ?_ v
  intro L hl
  simp only [hv.sum, seat_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨ζ,hζ⟩ := hp.factor (w := w) hv hr c d hl x
  have eh := (slice_eq_iff (f := pick c X) (g := pick c Y)
    (u := (a,θ,x)) (u' := (a',θ',x)) (z := z)
    (bx _ _) (by_ _ _)).mp (fun v => congrArg (· c.1 c.2) (e xm v)) L hl
  rw [hζ (pick c X) (bx _ _) (hx _ _), hζ (pick c Y) (by_ _ _) (hy _ _), eh, mul_left_comm]

end

end Horizontal
end

/-!
# Echoes in a calibrated year

Here we collect the legacy echo properties needed in assembling
the world, in particular

* availability of all palette coefficients and probes,
* preservation of the inert part,
* a locality test for gating the transition part.
-/

section
namespace Worlds

open ZoomCalc Campaign Place Aurora
open DSL T.Glide D.Geo DSL.Geo Geo.Echo

variable [Request] [Design] [Forecast] [Zoom]

/-- Echo with two presentations: one as an oracle move, one as an external
palette. The pulse tests use the latter. -/
structure Report (b : Book) (r : Oracle) (l : Load)
    (E : Air → (K4 → KC) → K4 → KC) (p : Facing) (m : DSL.Move) : Prop where
  action : E = fun a => m.op (p.rule () a)
  live : E ∈ (r.cue l).move
  valid : r.Valid
  legal : m.Legal p.band
  gust : Weather.Gust b p
  pulse : ∃ q η c P W, p.Quality q η c ∧ BasisSet P ∧ p.Installed W P ∧ p.band ≤ W ∧
    ∀ f, P f → (fun a x => f () (a,x)) ∈ (r.cue l).cue
  short : ¬ Low (b.d * c 7) m.scale → ∀ a x f g,
    (∀ y, Price (101 * b.d) (y-x) → f y = g y) → E a f x = E a g x

structure Mild (b : Book) (scopes : Set G.Wx.Scope) (w : ℝ)
    (f : Air → K4 → KC) : Prop where
  test : G.Wx.Test b.ann scopes f
  width : UniformZ w (Function.uncurry f)

/-- Broadcast suitability with the given scopes. -/
structure Airing (b : Book) (r : Oracle) (scopes : Set G.Wx.Scope) (w : ℝ)
    (offers : Facing → Prop) : Prop where
  cue {l f} : f ∈ (r.cue l).cue → Mild b scopes w f
  focus {l f} : f ∈ (r.cue l).cue →
    ∀ a a' x, Fuzzy |b.ann.level x| (2 * b.dial.Hdiam) → f a x = f a' x
  echo {l E f} : E ∈ (r.cue l).move → Mild b scopes w f →
    Mild b scopes w (fun a => E a (f a))
  report {l E} : E ∈ (r.cue l).move → ∃ p m, offers p ∧ Report b r l E p m

open Horizontal

variable {b : Book} {r : Oracle} {l : Load} {E : Air → (K4 → KC) → K4 → KC}
  {p : Facing} {m : DSL.Move}

theorem Report.linear (h : Report b r l E p m) (a) : IsLinearMap KC (E a) := by
  rw [h.action]; exact linear_move _ _

theorem Report.run [Size] (h : Report b r l E p m) (f : Film b.page) :
    (echo E).run f = play p m f := by
  rw [h.action]; rfl

theorem Report.op [Size] [ClockTheory] [IntegrationTheory]
    (h : Report b r l E p m) : (echo (m := b.page) E).Valid :=
  validEcho h.valid h.live h.linear

/-! ## Short edges -/

omit [Request] [Design] [Forecast] in
private theorem short [ChartTheory] {q η cost : ℝ}
    (hp : p.Quality q η cost) (hm : m.Legal p.band)
    (hs : High (q + η + q) m.scale) (a x) {f g}
    (he : Set.EqOn f g (disc q x)) :
    m.op (p.rule () a) f x = m.op (p.rule () a) g x := by
  let C := p.chart () a
  have hv := hp.vision
  have hg := (hp.chart ()).legal a
  apply mul_eq_mul_left_iff.mpr
  refine or_iff_not_imp_right.mpr fun hx => Finset.sum_congr rfl fun j _ => ?_
  have hx : Visible (C.pad x) := ⟨_, hx⟩
  apply mul_eq_mul_left_iff.mpr
  refine or_iff_not_imp_right.mpr fun hj => ?_
  have hu : 0 < C.share j x :=
    lt_of_le_of_ne (hg.share j x).1 (fun e => hj (by erw [← e]; simp))
  let u := C.back j x
  have vl : Visible (C.light u) := by
    rw [show _ = C.pad x from hg.light_back hx.pos hu]
    exact hx
  let w := p.warp () a
  let t := w.bend u
  apply ChirpPair.edge_congr
  intro y hy
  apply congrArg
  apply he
  have h : y ∈ disc (q + η + q) t.2 := by
    apply mem_disc.mpr
    refine (hs.add hs).of_abs_le ((hm.disk.bound hm.scale hy).trans ?_)
    rw [two_mul]
    exact le_abs_self _
  have hu' := (hv.warp ()).maps_unbend (add_nonneg hp.nonneg hp.fee) (a,t)
    (show (a,t.1,y) ∈ _ by rw [disc_prod,disc_prod]; exact ⟨mem_disc_self, mem_disc_self, h⟩)
  change (a, w.unbend (t.1,y)) ∈ disc (q+η) (a, w.unbend t) at hu'
  rw [show w.unbend t = u from ((hp.warp ()).legal a).unbend_bend _] at hu'
  have j := (hv.chart ()).maps_embark le_rfl vl hu'
  rw [disc_prod] at j
  have h := j.2
  change C.pos (w.unbend (t.1,y)) ∈ disc q (C.pos u) at h
  rwa [show C.pos u = x from hg.pos_back hx.pos hu] at h

/-! ## Airing the legacy -/

section

abbrev song (wing : Air → Wing K) (band : ℝ) : Facing :=
  ⟨band, fun _ a => Silo.Tabs.ruling (wing a)⟩

def offers (i : G.Issue) (z : Slip) (p : Facing) : Prop :=
  ∃ l t wing m band σ, Campaign.Ride i z l t wing m band σ ∧ p = song wing band

variable {i : G.Issue} {z : Slip} {t : Skein} {wing : Air → Wing K} {band σ : ℝ}
variable (ride : Campaign.Ride i z l t wing m band σ)

include ride in
private theorem limit : band ≤ t.ζ / 10 :=
  ride.span.trans (by linarith only [ride.funded.yaw, ride.funded.limit])

include ride in
private theorem installed [Pair] [Silo.Tabs.Theory] :
    (song wing band).Installed (z.year.η * c 60) (Silo.Tabs.Air (weather i)) :=
  (Pair.ready ride.funded).installed ride.funded.standard ride.funded.valid band

include ride in
private theorem edge :
    G.Wx.Edge t (Echo.rideOp (fun v => Silo.Tabs.ruling (wing v)) m) :=
  ⟨wing, m, band, rfl, ride.legal, ride.quality.band, limit ride,
    ride.funded.holds, ride.made⟩

private theorem cue_of (h : Legacy i z r) (l) {f}
    (hf : Silo.Tabs.Air (weather i) f) :
    (fun a x => f () (a,x)) ∈ (r.cue l).cue := by
  rw [h.signal]
  exact hf

private theorem safe_of {y : Slip} {X}
    (hl : PoseLegit y X) (hp : Price (2 * y.nextDialPrices.δ) (X 0 2)) :
    PoseSafe y X := by
  have s := y.nextScale
  refine ⟨hl, Fuzzy.of_le ?_⟩
  have h := (hp.high (by linarith only [y.nextLadder.W_pos, y.nextLadder.W_δ])).abs_lt
    s.Hdiam.low
  rw [abs_of_pos s.Hdiam_pos] at h
  linarith only [h, s.Hdiam_pos]

include ride in
private theorem gust [Pair] [Silo.Tabs.Theory] (h : Legacy i z r)
    (basis : BasisSet (Silo.Tabs.Air (weather i))) :
    Weather.Gust (.openSet i.y i.h) (song wing band) where
  shape := ⟨t, ride.earlier, fun v => ⟨_, ride.funded.holds v, rfl⟩⟩
  band := by
    change band < over i.y
    apply (limit ride).trans_lt
    rw [ride.earlier.zeta]
    eprice [i.y.pos]
  weather := ⟨_, _, _, _, _, ride.quality, basis, installed ride,
    fun _ hf _ hl hp => h.arc_cue (cue_of h l hf) (safe_of hl hp)⟩

private theorem mkcue [RawTheory] {scopes}
    (h : Legacy i z r)
    (plan : ∀ s ∈ scopes, G.Wx.Plan i.y i.ann s)
    {f} (hf : f ∈ (r.cue l).cue) :
    Mild (.openSet i.y i.h) scopes (width i.y) f where
  width := (h.width_cue hf).mono (by eprice [i.y.pos])
  test := by
    intro s hs a p hp
    apply h.arc_cue hf
    obtain h := plan s hs
    refine ⟨h.pose hp, ?_⟩
    exact Fuzzy.trans_right (h.field hp.zone)
      (by linarith only [i.y.nextScale.Hdiam_pos])

private theorem mildecho [G.Fares] {scopes}
    (h : Legacy i z r)
    (plan : ∀ s ∈ scopes, G.Wx.Plan i.y i.ann s)
    (he : E ∈ (r.cue l).move) {f}
    (hf : Mild (.openSet i.y i.h) scopes (width i.y) f) :
    Mild (.openSet i.y i.h) scopes (width i.y) (fun a => E a (f a)) := by
  obtain ⟨t, et, ee⟩ : ∃ t, Earlier i.ann i.y t ∧ G.Wx.Edge t E := by
    obtain ⟨_, _, _, _, _, rfl, ride⟩ := h.echo he
    exact ⟨_, ride.earlier, edge ride⟩
  have lf (a) : Lifts (f a) := ((LiftsOn.const a).pair .id).post hf.width.lifts
  constructor
  · intro s hs a p hp
    simpa only [one_mul] using! (et.hops.hears ee).arc_mul a (fun _ => 1)
      (f := fun t => f (a t)) (plan s hs) hp.trip
      (fun _ _ => lf _) (fun _ hz _ => by simpa only [one_mul] using hf.test.trip hs hz)
  constructor
  · have H := h.valid.normal (i := Unit) (ρ := Unit) he
    exact ((LiftsOn.const 0).pair (LiftsOn.id.fst.pair ((LiftsOn.const 0).pair
      LiftsOn.id.snd))).post (H.good
        (f := fun _ z => f z.2.1 z.2.2.2)
        (fun _ => (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.snd).post hf.width.lifts) ())
  intro x p hp hm
  have cw : 2 * t.cut ≤ width i.y := by
    rw [et.cut]
    change 2 * (2 * (i.y.f * db i.y.page)) ≤ _
    eprice [i.y.pos]
  rw [← disc_eq (hm zero_mem_delta), disc_prod] at hm
  simpa only [one_mul] using! (G.Fares.width et.spun ee).arc_mul
    (fun t => (p t).1) (fun _ => 1)
    (f := fun t => f (p t).1) cw hp.snd (fun _ ht => (hm ht).2)
    (fun _ _ => lf _)
    (fun z hz hZ _ => by
      simpa only [one_mul] using! hf.width.hol ((p 0).1, z 0) (hp.fst.pair hz)
        (by rw [disc_prod]; exact fun _ ht => ⟨(hm ht).1, hZ ht⟩))

theorem airing [Pair] [Silo.Tabs.Theory] [G.Fares] [ChartTheory] [RawTheory] {scopes}
    (h : Legacy i z r)
    (plan : ∀ s ∈ scopes, G.Wx.Plan i.y i.ann s)
    (basis : BasisSet (Silo.Tabs.Air (weather i))) :
    Airing (.openSet i.y i.h) r scopes (width i.y) (offers i z) where
  cue := mkcue h plan
  focus hf _ _ x hx := h.sky_cue hf x
    (hx.trans_right (show 2 * i.y.nextDial.Hdiam ≤ _ from
      by linarith only [i.y.nextScale.Hdiam_pos])) _ _
  echo he := mildecho h plan he
  report {l E} he := by
    obtain ⟨_, _, _, _, _, rfl, ride⟩ := h.echo he
    refine ⟨_, _, ⟨_, _, _, _, _, _, ride, rfl⟩, rfl, he, h.valid, ride.legal,
      gust ride h basis, ⟨_, _, _, _, _, ride.quality, basis, installed ride,
        ride.span, fun _ hf => cue_of h _ hf⟩, ?_⟩
    intro hs a x f g eq
    change ¬ ¬ High (i.y.f * db i.y.page * c 7) _ at hs
    refine short ride.quality ride.legal ((not_not.mp hs).mono ?_) a x ?_
    · eprice [i.y.pos]
    intro y hy
    refine eq y ((mem_disc.mp hy).price.mono ?_)
    change 101 * (i.y.f * db i.y.page) ≤ _
    eprice [i.y.pos]

end

end Worlds
end

section
namespace Worlds

/-! ## A certification by sectors

The solve runs all sectors together. Its grammar closure checks, even
when inputs contain mixed-sector products, can be done by projecting to
the three sectors and checking separately.
-/

open ZoomCalc Place Aurora Horizontal Axis
open Horizontal renaming line → tone

variable [Request] [Design] [Forecast] [Zoom] [Size] [Socket]
variable {b : Book} (o : Office b) (s : Show o.toJar) (τ : Season)
  (G : Gate b.page) (offers : Facing → Prop)

def idle {m : Menu} (f : Air → K4 → KC) : Film m :=
  fun z => f z.1 z.2.2

/-- A retention and a vacuum operator key in use. -/
def Called (r : Ret) (k : Key) (U : Set K4) : Prop :=
  k = .buzz ∨ ((r = .full → s.program.stage ≠ .late) ∧ G.Rail s r U)

/-- Space material and inert criterion, before checking operators. -/
structure Checked (l : Load) : Prop where
  rig : o.rig.Sound
  tour : o.Tour
  tile : G.Tile s l
  full : (o.booth s τ G).Full o.oracle.w
  translating : (o.booth s τ G).Translating
  dx {f} : o.booth s τ G f → ∀ j, o.booth s τ G (Site.dx j f)
  regular {f} : o.booth s τ G f → Film.Regular o.oracle.w f
  soft {f} : o.booth s τ G (idle f) ↔ Mild b (o.scopes s τ) o.wide f ∧
    ∀ x, x ∈ G.focus → ∀ (a : Air) u, f (a + Pi.single 1 u) x = f a x
  airing : Airing b o.oracle (o.scopes s τ) o.wide offers

/-- Optical tests (apart from painting). -/
structure Optical : Prop where
  fluid : o.ether.Fluid
  covers : o.ether.Covers o.oracle.Ω o.oracle.w
  ether (l) : o.oracle.ether l ≤ o.ether
  clear : o.rig.beacon.Clear o.oracle.Ω o.ether
  pass {f} : o.space s τ f → ∀ a, o.rig.beacon.scope.Pass o.oracle.Ω
    (fun k z => Clock.mode (fun t => f (a,t)) k z.1)

/-- Operator, admission checks in one sector. Echoes from a load
cleared at this gate. -/
structure Seatbelt (reg : Label b.page → Prop) : Prop where
  fine {f} : o.booth s τ G f → Confined reg f → ∀ a,
    o.plan.Fine (Clock.osc (fun t => f (a,t)))
  paint {f} : o.booth s τ G f → Confined reg f → o.booth s τ G (o.paint f)
  echo {l E p m} : G.Tile s l → offers p → Report b o.oracle l E p m →
    ∀ {f}, o.booth s τ G f → Confined reg f → o.booth s τ G ((echo E).run f)
  act {r k U} : Called o s G r k U → ∀ {f}, o.booth s τ G f → Confined reg f →
    Supported U f → ∀ c d, o.booth s τ G (((key o.rig.dock r k).wire c d).run f)

/-- Stability of the space under mean projection and splitting. -/
structure Split : Prop where
  mean {f} : o.booth s τ G f → o.booth s τ G (idle (tone f 0))
  split {f U} : o.booth s τ G f → Supported U f →
    ∃ g e a, f = g + e + a ∧
      (o.booth s τ G g ∧ Confined groupG g ∧ Supported U g) ∧
      (o.booth s τ G e ∧ Confined groupE e ∧ Supported U e) ∧
      (o.booth s τ G a ∧ Confined groupAngle a ∧ Supported U a)

variable {o s τ G offers} {l : Load} {f : Film b.page}

theorem Checked.cue (h : Checked o s τ G offers l) {c l'}
    (hc : c ∈ (o.oracle.cue l').cue) :
    o.booth s τ G (idle c) :=
  h.soft.mpr ⟨h.airing.cue hc,
    fun _ hx _ _ => h.airing.focus hc _ _ _ (h.tile.halo hx)⟩

theorem Checked.inert_echo (h : Checked o s τ G offers l)
    {c l' E} (ht : G.Tile s l') (he : E ∈ (o.oracle.cue l').move)
    (hc : o.booth s τ G (idle c)) :
    o.booth s τ G (idle (fun a => E a (c a))) := by
  obtain ⟨m,u⟩ := h.soft.mp hc
  refine h.soft.mpr ⟨h.airing.echo he m, fun x hx a v => ?_⟩
  have lift (a) : Lifts (c a) := ((LiftsOn.const a).pair .id).post m.width.lifts
  exact h.tour.echo he _ _ (lift _) (lift _) (fun y hy => u y (ht.closed hx hy) a v)

omit [Socket] in
theorem everywhere : Supported Set.univ f := fun _ _ _ hn => (hn trivial).elim

theorem Split.cases (h : Split o s τ G)
    (ug : Seatbelt o s τ G offers groupG) (ue : Seatbelt o s τ G offers groupE)
    (ua : Seatbelt o s τ G offers groupAngle) {U}
    (P : Film b.page → Prop) (add : ∀ x y, P x → P y → P (x+y))
    (step : ∀ reg, Seatbelt o s τ G offers reg →
      ∀ y, o.booth s τ G y → Confined reg y → Supported U y → P y)
    {x} (hx : o.booth s τ G x) (hh : Supported U x) : P x := by
  obtain ⟨_, _, _, rfl, ⟨h₁,c₁,s₁⟩, ⟨h₂,c₂,s₂⟩, ⟨h₃,c₃,s₃⟩⟩ := h.split hx hh
  exact add _ _ (add _ _ (step _ ug _ h₁ c₁ s₁) (step _ ue _ h₂ c₂ s₂)) (step _ ua _ h₃ c₃ s₃)

variable [Axis.Theory]

omit [Request] [Design] [Forecast] [Size] [Socket] in
private theorem fine_add {i : Type} [Finite i] {d : Dock i} (hd : d.Safe) {f g}
    (hf : d.plan.Fine f) (hg : d.plan.Fine g) : d.plan.Fine (f+g) := by
  have neg : d.plan.Fine (-g) := by
    simpa using Theory.fine_smul (fun _ h c => hd.extra_smul c h.extra) hg (-1)
  rw [← sub_neg_eq_add]
  have matrix {x} (h : d.plan.Fine x) : d.plan.FineM (fun z _ _ => x z) := fun _ _ => h
  exact Theory.fineM_sub hd.calibrated (matrix hf) (matrix neg) 0 0

theorem Checked.join_fine
    (h : Checked o s τ G offers l) (hs : Split o s τ G)
    (ug : Seatbelt o s τ G offers groupG) (ue : Seatbelt o s τ G offers groupE)
    (ua : Seatbelt o s τ G offers groupAngle)
    (hf : o.booth s τ G f) (a) : o.plan.Fine (Clock.osc (fun t => f (a,t))) := by
  refine hs.cases ug ue ua
    (fun y => o.plan.Fine (Clock.osc (fun t => y (a,t)))) ?_
    (fun _ u _ h c _ => u.fine h c a) hf everywhere
  intro x y hx hy
  rw [show (fun t => (x+y) (a,t)) = (fun t => x (a,t)) + (fun t => y (a,t)) from rfl,
    Clock.osc_add]
  exact fine_add h.rig.safe hx hy

variable [ClockTheory] [FourierTheory] [IntegrationTheory]

theorem Checked.join
    (h : Checked o s τ G offers l) (optical : Optical o s τ)
    (hs : Split o s τ G)
    (ug : Seatbelt o s τ G offers groupG) (ue : Seatbelt o s τ G offers groupE)
    (ua : Seatbelt o s τ G offers groupAngle) :
    o.Corner s τ G l := by
  let V := o.booth s τ G
  have stable : V.Stable := h.full.stable
  have safe := h.rig.safe
  have applyOp {T : Op b.page} (ht : T.Valid) {x U} (hx : V x) (hh : Supported U x)
      (step : ∀ reg, Seatbelt o s τ G offers reg →
        ∀ y, V y → Confined reg y → Supported U y → V (T.run y)) : V (T.run x) :=
    hs.cases ug ue ua (fun y => V (T.run y))
      (fun _ _ hf hg => by rw [ht.linear.map_add]; exact addIn stable hf hg) step hx hh
  have heard {l'} (ht : G.Tile s l') : V.Heard (o.oracle.cue l') := by
    refine ⟨fun hf => h.cue hf, ?_⟩
    intro E f he hf
    obtain ⟨_, _, hp, hr⟩ := h.airing.report he
    exact applyOp hr.op hf everywhere (fun _ u _ h c _ => u.echo ht hp hr h c)
  have room : o.rig.Room l o.ether V := {
    optical with
    ether := optical.ether l
    ether_bare := optical.ether .bare
    full := h.full
    translate := h.translating
    dx := h.dx
    heard := heard h.tile
    heard_bare := heard h.tile.bare
    periodic hf := (h.regular hf).loop
    mean hf := by simp_rw [← Clock.mode_DC]; exact hs.mean hf
    reads := ⟨fun hf => optical.pass hf.1,
      fun hf => applyOp (validPaint h.rig.per) hf everywhere
        (fun _ u _ h c _ => u.paint h c)⟩ }
  have act {r k U} (call : Called o s G r k U) {f} (hf : V.Matrix f)
      (hu : ∀ a t x, x ∉ U → f (a,t,x) = 0) :
      V.Matrix ((key o.rig.dock r k).run f) := by
    have d := validKey _ r safe k
    apply d.kit stable
    intro x z
    refine applyOp (d.wire x z) (hf x.1 x.2) ?_
      (fun _ u _ h c he => u.act call h c he x z)
    exact fun _ _ _ hh => congrArg (fun t => t x.1 x.2) (hu _ _ _ hh)
  have all {r k} (call : Called o s G r k Set.univ) {f} (hf : V.Matrix f) :=
    act call hf (fun _ _ _ hn => (hn trivial).elim)
  refine {
    room := room
    buzz t _ hf := all (k := .buzz) (r := t) (.inl rfl) hf
    small_CT hr ht _ hf hu :=
      ⟨act (k := .C) (.inr ⟨hr, ht⟩) hf hu, act (k := .T) (.inr ⟨hr, ht⟩) hf hu⟩
    place hr ht := {
      toRoom := room
      C := all (k := .C) (.inr ⟨hr, ht⟩)
      T := all (k := .T) (.inr ⟨hr, ht⟩)
      fine := h.join_fine hs ug ue ua
    }
  }

end Worlds
end

namespace Worlds

/-! ## Gating the transition sector

When these modes are through the aperture, all filtered response
matrices act locally. For echoes there is a long/short dichotomy:
the long ones already annihilate this sector and the short ones
look local to the gate.
-/

open ZoomCalc Place Aurora Horizontal Axis
open Horizontal renaming line → tone

variable [Request] [Design] [Forecast] [Zoom] [Size]
variable {m : Menu} {d : Dock (Fin (G.dim m))} {t : Ret} {j : Key} {k : Spool m}

/-- The key acts locally on this mode. -/
def Point (d : Dock (Fin (G.dim m))) (t : Ret) (j : Key) (k : Spool m) : Prop :=
  d.plan.Has k → ∀ X, ∃ L : KM →ₗ[KC] KM,
    ∀ y, d.plan.OnFace k y → Lifts y →
      (keyRaw d t j).row k y X = L (y X)

/-- Local action for Buzz. -/
theorem point_buzz (h : d.Safe) : Point d t .buzz k :=
  fun hk X =>
    ⟨(LinearMap.proj X).comp (((h.buzz t).linear k hk.1).mk' _ |>.comp LinearMap.const),
      fun y _ _ => h.local_eq _ _ hk _ y (fun _ => y X) rfl⟩

def Fine (d : Dock (Fin (G.dim m))) (f : Film m) : Prop :=
  ∀ a, d.plan.Fine (Clock.osc (fun t => f (a,t)))

variable [ClockTheory] [FourierTheory]

omit [ClockTheory] in
theorem mode_osc (hk : CartInt k) (hne : k ≠ 0) (f : Film m) (a) :
    Clock.mode (Clock.osc (fun t => f (a,t))) k = tone f k a := by
  funext x
  rw [Clock.osc, Clock.mode_sub, Pi.sub_apply, Pi.sub_apply, Clock.mode_apply (inert _)]
  simp only [inert, fourierCoeffZ_const _ hk, ite_eq_right hne, sub_zero, tone]

omit [ClockTheory] in
theorem Fine.no {f : Film m} (hf : Fine d f) (hk : CartInt k) (hne : k ≠ 0)
    (hn : ¬ d.plan.Has k) (a) : tone f k a = 0 := by
  rw [← mode_osc hk hne]
  exact (hf a).band.spectrum k hk (fun h => hn ⟨hk, h⟩)

theorem Point.channel (hp : Point d t j k) (h : d.Safe) (hk : CartInt k)
    (hne : k ≠ 0) (X) :
    ∃ L : KM →ₗ[KC] KM, ∀ c f, Fine d f → ∀ a,
      (key d t j).row k (plug c (tone f k a)) X =
        L (Matrix.single c.1 c.2 (tone f k a X)) := by
  by_cases hn : d.plan.Has k
  · obtain ⟨L,hl⟩ := hp hn X
    refine ⟨L, fun c f hf a => ?_⟩
    rw [row_key, ite_eq_right hne, ← mode_osc hk hne]
    exact hl _
      (fun _ hx => ((hf a).face k hn _ hx).mono (by
        intro x e
        change Matrix.single c.1 c.2 _ = _
        rw [Set.mem_ofPred_eq] at e
        rw [e, Matrix.single_zero]))
      ((Clock.lifts_mode (hf a).band.lifts k).linear
        (Matrix.singleLinearMap K c.1 c.2))
  · exact ⟨0, fun c f hf a => by
      rw [hf.no hk hne hn, map_zero, ((validKey _ _ h _).row_linear hk).map_zero]; rfl⟩

/-- Locality at a mode, all skies. -/
theorem Point.matrix (hp : Point d t j k) (h : d.Safe) (hk : CartInt k)
    (hne : k ≠ 0) (X) :
    ∃ L : KM →ₗ[KC] KM, ∀ w Y, (Band w).Matrix Y → Space.Matrix (Fine d) Y → ∀ a,
      lines ((key d t j).run Y) k a X = L (lines Y k a X) := by
  obtain ⟨L,hl⟩ := hp.channel h hk hne X
  refine ⟨L, fun w Y hw hy a => ?_⟩
  have v := validKey _ t h j
  let row := (v.row_linear hk).mk' _
  rw [v.mode hw hk, ← circuit (lines Y k a)]
  change row _ X = _
  rw [map_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Device.pick_lines]
  exact hl c _ (hy c.1 c.2) _

variable [Socket] [IntegrationTheory]

/-- Away from DC, group G requires locality gating except on the untrimmed
response operators. -/
def PointG (d : Dock (Fin (G.dim m))) : Prop :=
  ∀ t j, t ≠ .full → ∀ k, groupG (tag k) → Point d t j k

variable {b : Book} {o : Office b} {s : Show o.toJar} {τ : Season} {G : Gate b.page}
  {l : Load} {offers : Facing → Prop}

theorem Checked.transition (h : Checked o s τ G offers l)
    (sold : o.Sold s τ (s.program.stage ≠ .late) offers)
    (hp : PointG o.rig.dock) :
    Seatbelt o s τ G offers groupG where
  fine hf := sold.fine hf.1
  paint hf hg := ⟨sold.paint hf.1 hg,
    (validPaint h.rig.per).gate_local (h.regular hf).band h.tile hf.2 hg
      (fun _ _ _ _ _ _ x c e => by
        change _ * _ = c * (_ * _)
        rw [e x (by rw [sub_self]; exact .zero)]
        exact mul_left_comm _ _ _)⟩
  echo {l E p m} ht hp hr _ hf hg := by
    refine ⟨?_, ?_⟩
    · rw [hr.run]; exact sold.echo hp hr.legal hf.1 hg
    by_cases hm : Low (b.d * c 7) m.scale
    · rw [hr.run, sold.long hp hr.legal hm hf.1 hg]
      exact (zeroIn h.full.stable).2
    have hb := (h.regular hf).band
    refine hr.op.gate_local hb ht hf.2 hg ?_
    intro k hk _ _ a a' X c e
    have ly : Lifts (tone _ k a') :=
      ((LiftsOn.const a').pair .id).post (Clock.lifts_mode hb.clock.lifts k)
    refine (h.tour.echo hr.live a' a ly ly (fun _ _ => rfl)).trans ?_
    exact (hr.short hm a X _ (c • tone _ k a) e).trans
      (congrFun ((hr.linear a).map_smul _ _) X)
  act {r j U} call f hf hg _ c d := by
    have v := (validKey _ r h.rig.safe j).wire c d
    have hb := (h.regular hf).band
    constructor
    · have px := plugged (zeroIn h.full.stable).1 hf.1 c
      have pg := plugged ((Band.zero (w := 0)).confined.mpr
        (fun k _ _ _ => congrFun Clock.mode_zero k)) hg c
      · cases j with
        | buzz => exact sold.buzz r px pg d.1 d.2
        | C => exact sold.C r (call.resolve_left (by simp)).1 px pg d.1 d.2
        | T => exact sold.T r (call.resolve_left (by simp)).1 px pg d.1 d.2
    by_cases hu : j ≠ .buzz ∧ r = .full
    · obtain ⟨ne,rfl⟩ := hu
      exact v.gate_full hb h.tile hf.2 hg (call.resolve_left ne).2
    refine v.gate_local hb h.tile hf.2 hg ?_
    intro k hk g _ a a' x z e
    have ne : k ≠ 0 := by rintro rfl; apply g.2; simp
    have on : Point o.rig.dock r j k := by
      by_cases b : j = .buzz
      · subst j; exact point_buzz h.rig.safe
      exact hp _ _ (fun hr => hu ⟨b, hr⟩) _ g
    obtain ⟨L,hl⟩ := on.channel h.rig.safe hk ne x
    let single := Matrix.singleLinearMap (α := KC) KC c.1 c.2
    have hff := hl c f (sold.fine hf.1 hg)
    change (key ..).row k _ x d.1 d.2 = z * ((key ..).row k _ x d.1 d.2)
    rw [hff, hff, e x (by rw [sub_self]; exact .zero)]
    change L (single (z • _)) d.1 d.2 = _
    rw [map_smul, map_smul]
    rfl

end Worlds

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
