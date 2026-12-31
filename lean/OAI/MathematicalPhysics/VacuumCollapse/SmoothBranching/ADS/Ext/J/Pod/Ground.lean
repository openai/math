module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Cargo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.PrismShape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Sheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysRollCall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Stability of spectral support

Helpers for the raw junction solver (ADS jbelt).

* Scalar strands and threads: profile control and support flags.
  Multiplication with selection rules, preserved even on fusing beats.
* As a result we can propagate these properties through all spectral
  recipes, using a `Stencil` (a flag assignment).
* Rules with fuller spectral structure (`Canvas`), and treatment
  of the inputs.
* Families of rotation currents: joint liftability even with an
  extra parameter in the rotation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

variable {s : Stage} {b : Book}

/-! ## Spectral carrier -/

/-- Common scalar strand of spectral support: width about the pitches
and also an (easy) global width. -/
structure Strand (s : Stage) (b : Book) (m : Ink b.Wave) (i : Beat)
    (f : K4 → KC) : Prop where
  cane : b.Cane s m (s.sound i) f
  uniform : UniformZ (era s) f

namespace Strand

variable {m n : Ink b.Wave} {i j : Beat} {f g : K4 → KC}

variable (B : b.Bark s)
include B

theorem zero : Strand s b m i 0 :=
  ⟨B.zero .., UniformZ.const _⟩

theorem add (hf : Strand s b m i f) (hg : Strand s b m i g) :
    Strand s b m i (f + g) :=
  ⟨B.add hf.cane hg.cane, hf.uniform.add' hg.uniform⟩

theorem smul (z : KC) (hf : Strand s b m i f) : Strand s b m i (z • f) :=
  ⟨B.smul z hf.cane, (UniformZ.const z).smul hf.uniform⟩

theorem const (z : KC) : Strand s b 0 0 (fun _ => z) := by
  refine ⟨?_, UniformZ.const _⟩
  rw [Stage.sound_zero]
  simpa only [zero_mul, KC.phase_zero, mul_one] using B.smul z (B.wave (δ := 0) Price.zero)

theorem diff [ArcTheory] [TransferTheory] [FilterTheory]
    (hf : Strand s b m i f) (k) :
    Strand s b m i (Cal.D k f) :=
  ⟨B.diff _ hf.cane, hf.uniform.difZ_dir _⟩

omit B in
theorem seed (hs : s.Valid) (hi : s.Allows s.fullWidth i) : s.seed (s.sound i) :=
  (hs.price_sound hi.2).mono (by xpay s.weight_pos [])

theorem mul (hs : s.Valid) (hf : Strand s b m i f) (hg : Strand s b n j g)
    (hi : s.Allows s.fullWidth i) (hj : s.Allows s.fullWidth j)
    (hc : (m + n).card ≤ s.shelves) :
    Strand s b (m + n) (i + j) (f * g) := by
  refine ⟨?_, hf.uniform.smul hg.uniform⟩
  rw [Stage.sound_add]
  exact B.mul hf.cane hg.cane (seed hs hi) (seed hs hj) hc

theorem integral [GenericTheory] [IntegrationTheory]
    {I T : Type} [Reps I T] {μ : MeasureZ I} [μ.Finite] {f : I → K4 → KC}
    (h : Soft.Rows f μ.set) (hf : ∀ x ∈ μ.set, Strand s b m i (f x)) :
    Strand s b m i (fun X => ∫ᶻ x, f x X ∂μ) :=
  let u := Prism.uniform_integral h (fun x hx => (hf x hx).uniform)
  ⟨B.integral h ⟨_, u⟩ (fun x hx => (hf x hx).cane), u⟩

end Strand

/-- Same strand, with a mask for spectral support. -/
structure StrandBit (s : Stage) (b : Book) (m : Ink b.Wave) (i : Beat)
    (P : Prop) (f : K4 → KC) : Prop extends Strand s b m i f where
  support : f ≠ 0 → P

namespace StrandBit

variable {m n : Ink b.Wave} {i j : Beat} {P Q S : Prop} {f g : K4 → KC}

theorem mono (hf : StrandBit s b m i P f) (e : P → Q) : StrandBit s b m i Q f :=
  ⟨hf.toStrand, e ∘ hf.support⟩

variable (B : b.Bark s)
include B

theorem zero : StrandBit s b m i P 0 :=
  ⟨.zero B, fun h => (h rfl).elim⟩

theorem add (hf : StrandBit s b m i P f) (hg : StrandBit s b m i P g) :
    StrandBit s b m i P (f + g) := by
  by_cases h : f = 0
  · rwa [h, zero_add]
  exact ⟨hf.toStrand.add B hg.toStrand, fun _ => hf.support h⟩

theorem smul (z : KC) (hf : StrandBit s b m i P f) : StrandBit s b m i P (z • f) :=
  ⟨hf.toStrand.smul B _, fun h => hf.support fun e => h (by rw [e, smul_zero])⟩

theorem neg (hf : StrandBit s b m i P f) : StrandBit s b m i P (-f) := by
  simpa using hf.smul B (-1)

theorem diff [ArcTheory] [TransferTheory] [FilterTheory]
    (hf : StrandBit s b m i P f) (k) :
    StrandBit s b m i P (Cal.D k f) := by
  refine ⟨hf.toStrand.diff B _, fun h => hf.support (fun e => h ?_)⟩
  funext X
  rw [e]
  exact difZ_const ..

theorem mul (hs : s.Valid) (hf : StrandBit s b m i P f) (hg : StrandBit s b n j Q g)
    (h : f ≠ 0 → g ≠ 0 → P → Q →
      s.Allows s.fullWidth i ∧ s.Allows s.fullWidth j ∧ (m + n).card ≤ s.shelves ∧ S) :
    StrandBit s b (m + n) (i + j) S (f * g) := by
  by_cases e : f = 0
  · rw [e, zero_mul]
    exact .zero B
  by_cases e' : g = 0
  · rw [e', mul_zero]
    exact .zero B
  obtain ⟨hi, hj, hc, hS⟩ := h e e' (hf.support e) (hg.support e')
  exact ⟨hf.toStrand.mul B hs hg.toStrand hi hj hc, fun _ => hS⟩

theorem integral [GenericTheory] [IntegrationTheory]
    {I T : Type} [Reps I T] {μ : MeasureZ I} [μ.Finite] {f : I → K4 → KC}
    (h : Soft.Rows f μ.set) (hf : ∀ x ∈ μ.set, StrandBit s b m i P (f x)) :
    StrandBit s b m i P (fun X => ∫ᶻ x, f x X ∂μ) := by
  refine ⟨.integral B h (fun x hx => (hf x hx).toStrand), ?_⟩
  contrapose!
  intro hn
  funext X
  exact (integralZ_congr fun x hx =>
    congrFun (not_ne_iff.mp (mt (hf x hx).support hn)) X).trans (integralZ_zero μ)

/-- Fusion over the beats, with support information.
Also usable for charges with pace insertions: the callbacks
for the mask can use the two factors being nonzero. -/
theorem fused [GenericTheory] [IntegrationTheory] (hs : s.Valid)
    {F G : Bin} {P Q : Beat → Prop} (a : Binned s F) (c : Binned s G)
    (hf : ∀ j, StrandBit s b m j (P j) (F j))
    (hg : ∀ j, StrandBit s b n j (Q j) (G j))
    (hc : (m + n).card ≤ s.shelves)
    (h : ∀ j k, j + k = i → F j ≠ 0 → G k ≠ 0 → P j → Q k → S) :
    StrandBit s b (m + n) i S (fuse s F G i) := by
  refine integral B ?_ (fun j _ => ?_)
  · exact (a.lifts.mul (LiftsOn.post
      (((LiftsOn.const i).sub LiftsOn.id.fst).pair LiftsOn.id.snd) c.lifts)).mono
      (Set.subset_univ _)
  · convert mul B hs (hf j) (hg (i - j))
      (S := S) (fun x y p q =>
        ⟨a.width x, c.width y, hc, h _ _ (by abel) x y p q⟩) using 1
    · abel

end StrandBit

variable {σ : Type}

/-- Width inheritance along the spectral recipes.
We require joint lifting only at a fixed degree, just as for encoding.
The mask keeps track e.g. of whether the terms are specific to one side. -/
structure Stencil (σ : Type) (b : Book) where
  mask : Degree σ → Ink b.Wave → Beat → Prop
  zero : mask 0 0 0
  add {d d' m n i j} : mask d m i → mask d' n j → mask (d + d') (m + n) (i + j)

namespace Stencil

variable [Finite σ] (P : Stencil σ b)

def Colored (s : Stage) (f : Wick σ b) : Prop :=
  ∀ d, d.size ≤ s.shelves → ∀ m i, StrandBit s b m i (P.mask d m i) (f d m i)

variable [GenericTheory] [IntegrationTheory] (B : b.Bark s) (hs : s.Valid)

def route : Route s σ σ b b where
  face := Face.refl _
  φ := id
  U := {d | d.size ≤ s.shelves}
  q _ d m F _ := ∀ i, StrandBit s b m i (P.mask d m i) (F i)
  stage := hs
  inj := Function.injective_id
  customs :=
    { down := MI.down_size _
      cap h := h
      zero _ _ := .zero B
      add _ f g i := .add B (f i) (g i)
      neg _ f i := .neg B (f i)
      mono _ f _ := f
      one := by
        intro i
        unfold dc
        split
        · subst i
          exact ⟨.const B _, fun _ => P.zero⟩
        · exact .zero B
      half := by
        intro i
        unfold dc
        split
        · subst i
          exact ⟨.const B _, fun _ => P.zero⟩
        · exact .zero B
      merge := by
        intro k l d d' hd m n F G F' G' f g hc hc' a c _ _ i
        refine StrandBit.fused B hs a c f g ?_ ?_
        · rw [Multiset.card_add]
          exact (add_le_add hc hc').trans ((MI.size_add ..).symm.trans_le hd)
        · rintro j k rfl _ _ x y
          exact P.add x y }

example (f : Wick σ b) : P.Colored s f ↔ (P.route B hs).Trades 0 f f :=
  Iff.rfl

theorem jet {v : MJ (Wick σ b)} (h : v.Every (P.Colored s)) :
    v.Pairs ((P.route B hs).Trades 0) v :=
  ⟨h.g, h.dg, h.ddg⟩

theorem page {a : Sheet (Wick σ b)} (h : a.Every (P.Colored s)) :
    a.Pairs ((P.route B hs).Trades 0) a :=
  ⟨P.jet B hs h.toMJEvery, h.di, h.base, h.lam⟩

variable [RecipeTheory]
variable {a : Sheet (Wick σ b)} {v : MJ (Wick σ b)}
include B hs

theorem den (ha : a.Stamped s) (h : a.Every (P.Colored s)) (i j) :
    P.Colored s (a.decodeDen s i j) :=
  (P.route B hs).den ha ha (P.route B hs).zero (P.page B hs h) i j

theorem theta (ha : a.Stamped s) (h : a.Every (P.Colored s))
    (hv : v.Every (ReadyToShip s)) (g : v.Every (P.Colored s)) (i) :
    P.Colored s (a.decodeTheta s v i) :=
  (P.route B hs).theta ha ha (P.route B hs).zero (P.page B hs h) hv hv (P.jet B hs g) i

end Stencil

/-! ## Canvas operations -/

variable {r : Row b} {w : ℝ} {e : ℤˣ} {d : Degree σ}

namespace Canvas

variable {f g : Cellar b}

theorem thread (h : Canvas s r w e d f) (m i) :
    StrandBit s b m i (Inventory s r w e d m i) (f m i) :=
  ⟨⟨h.cane m i, h.uniform m i⟩, h.stock m i⟩

theorem of_thread (lift : Lifts (fun z : Ink b.Wave × Beat × K4 => f z.1 z.2.1 z.2.2))
    (h : ∀ m i, StrandBit s b m i (Inventory s r w e d m i) (f m i)) :
    Canvas s r w e d f :=
  ⟨lift, fun m i => (h m i).support, fun m i => (h m i).cane, fun m i => (h m i).uniform⟩

theorem stocked [Finite σ] (hw : w ≤ s.fullWidth) (h : Canvas s r w e d f) :
    Stocked s b d.size f where
  lifts := h.lifts
  width hn := (h.stock _ _ hn).allows.mono hw
  card hn := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact (h.stock _ i hi).count.card_le

variable (B : b.Bark s)
include B

theorem zero : Canvas s r w e d (0 : Cellar b) :=
  of_thread (LiftsOn.const _) fun _ _ => .zero B

theorem add (hf : Canvas s r w e d f) (hg : Canvas s r w e d g) :
    Canvas s r w e d (f + g) :=
  of_thread (hf.lifts.add hg.lifts) fun m i =>
    .add B (hf.thread m i) (hg.thread m i)

theorem neg (hf : Canvas s r w e d f) : Canvas s r w e d (-f) :=
  of_thread hf.lifts.neg fun m i => .neg B (hf.thread m i)

theorem sub (hf : Canvas s r w e d f) (hg : Canvas s r w e d g) :
    Canvas s r w e d (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add B (hg.neg B)

theorem smul (z : KC) (hf : Canvas s r w e d f) :
    Canvas s r w e d (z • f) :=
  of_thread ((LiftsOn.const z).mul hf.lifts) fun m i =>
    .smul B _ (hf.thread m i)

variable {ι κ : Type}

theorem sum {u : Finset ι} {f : ι → Cellar b}
    (h : ∀ i ∈ u, Canvas s r w e d (f i)) :
    Canvas s r w e d (∑ i ∈ u, f i) :=
  Finset.sum_induction f _ (fun _ _ => add B) (zero B) h

variable [Finite ι] [Finite κ]
variable {f : Ink b.Wave → Beat → K4 → Matrix ι κ KC}

theorem entry (h : Canvas s r w e d f) (j k) :
    Canvas s r w e d (fun m i X => f m i X j k) where
  lifts := h.lifts.entry j k
  stock m i hn := h.stock m i fun he => hn (by rw [he]; rfl)
  cane m i := B.matrix.mp (h.cane m i) j k
  uniform m i := (h.uniform m i).entry j k

theorem matrix (h : ∀ j k, Canvas s r w e d (fun m i X => f m i X j k)) :
    Canvas s r w e d f where
  lifts := .matrix fun j k => (h j k).lifts
  stock m i := by
    contrapose!
    intro ne
    funext X
    refine Matrix.ext fun j k => ?_
    exact congrFun (not_ne_iff.mp (mt ((h j k).stock m i) ne)) X
  cane m i := B.matrix.mpr fun j k => (h j k).cane m i
  uniform m i := .matrix fun j k => (h j k).uniform m i

end Canvas

namespace Plate

variable {f g : Ink b.Wave → Beat → MF}

variable (B : b.Bark s)
include B

theorem zero : Plate s r w e d 0 :=
  ⟨.matrix B (fun _ _ => .zero B), fun _ _ => .zero⟩

theorem add (hf : Plate s r w e d f) (hg : Plate s r w e d g) :
    Plate s r w e d (f + g) :=
  ⟨.matrix B (fun j k => .add B (hf.entry B j k) (hg.entry B j k)),
    fun m i => (hf.sym m i).add (hg.sym m i)⟩

theorem sub (hf : Plate s r w e d f) (hg : Plate s r w e d g) :
    Plate s r w e d (f - g) :=
  ⟨.matrix B (fun j k => .sub B (hf.entry B j k) (hg.entry B j k)),
    fun m i => (hf.sym m i).sub (hg.sym m i)⟩

end Plate

/-! ## Inputs with no waves -/

open Classical

theorem Inventory.empty : Inventory s r w e (0 : Degree σ) 0 0 where
  count := .zero
  allows := .zero
  slow _ _ := rfl
  dc _ _ := rfl
  venue _ := rfl
  side _ := ⟨by simp, by simp, by simp⟩

theorem Canvas.head (B : b.Bark s) {F : Cellar b} {f : Bin}
    (eq : ∀ m, F m = if m = 0 then f else 0)
    (lift : Lifts (Function.uncurry f))
    (h : ∀ i, StrandBit s b 0 i (Inventory s r w e d 0 i) (f i)) :
    Canvas s r w e d F := by
  refine of_thread ?_ (fun m i => ?_)
  · simp only [eq, ite_apply, Pi.zero_apply]
    exact (LiftsOn.id.fst.eq (.const 0)).if_then_else (LiftsOn.id.snd.post lift)
      (.const _)
  · rw [eq]
    split
    · subst m
      exact h i
    · exact .zero B

theorem Canvas.single (B : b.Bark s) {F : Cellar b} {f : K4 → KC}
    (eq : ∀ m i, F m i = if m = 0 ∧ i = 0 then f else 0)
    (stock : Inventory s r w e d 0 0) (h : Strand s b 0 0 f) :
    Canvas s r w e d F := by
  refine head B (f := dc f) ?_ ?_ ?_
  · intro m
    funext i
    rw [eq]
    split_ifs with a m0
    · rw [dc, ite_eq_left a.2]
    · exact (m0 a.1).elim
    · rw [dc, ite_eq_right fun i0 => a ⟨by assumption, i0⟩]
    · rfl
  · change Lifts (fun z : Beat × K4 => dc f z.1 z.2)
    simp only [dc, ite_apply, Pi.zero_apply]
    exact (LiftsOn.id.fst.eq (.const 0)).if_then_else (LiftsOn.id.snd.post h.uniform.lifts)
      (.const _)
  · intro i
    unfold dc
    split
    · subst i
      exact ⟨h, fun _ => stock⟩
    · exact .zero B

theorem paint_unit [Finite σ] (B : b.Bark s) {f : K4 → KC} (h : Strand s b 0 0 f) :
    Paint s r w e (unit b f : Wick σ b) := by
  intro d _
  by_cases hd : d = 0
  · subst d
    exact .single B (fun m i => by simp only [unit, Resting, true_and]) .empty h
  · have eq : unit b f d = 0 := by
      funext m i
      simp [unit, Resting, hd]
    rw [eq]
    exact .zero B

namespace Plate

variable (B : b.Bark s)
include B

theorem single {F : Ink b.Wave → Beat → MF} {f : MF}
    (eq : ∀ m i, F m i = if m = 0 ∧ i = 0 then f else 0)
    (stock : Inventory s r w e d 0 0)
    (cane : b.Cane s 0 (s.sound 0) f)
    (uniform : UniformZ (era s) f) (sym : SymF f) :
    Plate s r w e d F := by
  refine ⟨.matrix B (fun j k => .single B ?_ stock
    ⟨B.matrix.mp cane j k, uniform.entry j k⟩), ?_⟩
  · intro m i
    simp only [eq]
    split <;> rfl
  · intro m i
    rw [eq]
    split
    · exact sym
    · exact .zero

theorem noink {F : Ink b.Wave → Beat → MF} {f : Beat → MF}
    (eq : ∀ m, F m = if m = 0 then f else 0)
    (lift : Lifts (Function.uncurry f))
    (stock : ∀ i, f i ≠ 0 → Inventory s r w e d 0 i)
    (tine : ∀ i, Tine s b 0 i (f i)) :
    Plate s r w e d F := by
  refine ⟨.matrix B (fun j k =>
    .head B (f := fun i X => f i X j k) ?_ (lift.entry j k) ?_), ?_⟩
  · intro m
    simp only [eq]
    split <;> rfl
  · intro i
    exact ⟨⟨B.matrix.mp (tine i).toCane j k, (tine i).uniform.entry j k⟩,
      fun h => stock i fun he => h (by rw [he]; rfl)⟩
  · intro m i
    rw [eq]
    split
    · exact (tine i).sym
    · exact .zero

end Plate

theorem Inventory.again :
    Inventory s r w (-1) (Degree.ofToken .reset : Degree σ) 0 0 where
  count := .token _ (by simp)
  allows := .zero
  slow _ _ := rfl
  dc _ _ := rfl
  venue _ := by simp [MI.basis]
  side _ := ⟨by simp, by simp [MI.basis], by simp⟩

theorem Row.Valid.thru_stock (h : r.Valid s w) (i) (ne : r.thru e i ≠ 0) :
    Inventory s r w e (Degree.ofToken .thru : Degree σ) 0 i where
  count := .token _ (by simp)
  allows := h.thru e i ne
  slow _ slow := by
    rcases slow with u|u
    · simpa using u.1
    · exact u.thru e i ne
  dc _ dc := dc.thru e i ne
  venue _ := by simp [MI.basis]
  side _ := ⟨by simp, by simp [MI.basis], by simp [MI.basis]⟩

theorem Row.Valid.needle_stock (h : r.Valid s w) (i) (ne : r.needle i ≠ 0) :
    Inventory s r w e (Degree.ofToken .needle : Degree σ) 0 i where
  count := .token _ (by simp)
  allows := h.needle i ne
  slow _ slow := by
    rcases slow with u|u
    · simpa using u.2
    · exact u.needle i ne
  dc _ dc := dc.needle i ne
  venue _ := by simp [MI.basis]
  side _ := ⟨by simp, by simp [MI.basis], by simp [MI.basis]⟩

namespace Drive.Valid

variable [BarkTheory]
variable {R : Drive s b} (h : R.Valid w) (e d)
include h

theorem bark : b.Bark s := h.book.bark h.stage

theorem constant_plate [PrismTheory] :
    Plate s R.row w e d (R.constant e d) := by
  have g := h.laws
  by_cases hd : d = 0
  · subst d
    refine .single h.bark (fun m i => by simp only [constant_def, true_and]) .empty
      (by rw [Stage.sound_zero]; exact g.gc.cane) g.gc.uniform ?_
    exact g.valid_pen.sym.map _
  · have eq : R.constant e d = 0 := by
      funext m i
      simp [constant_def, hd]
    rw [eq]
    exact .zero h.bark

theorem active_plate :
    Plate s R.row w e d (R.active e d) := by
  by_cases a : e = -1 ∧ d = Degree.ofToken .reset
  · rcases a with ⟨rfl, rfl⟩
    exact .single h.bark (fun m i => by simp only [active_def, true_and]) .again
      h.row.reset.toCane h.row.reset.uniform h.row.reset.sym
  · have eq : R.active e d = 0 := by
      funext m i
      rw [active_def, ite_eq_right fun k => a ⟨k.1, k.2.1⟩]
      rfl
    rw [eq]
    exact .zero h.bark

theorem exterior_plate :
    Plate s R.row w e d (R.exterior e d) := by
  by_cases a : d = Degree.ofToken .thru
  · subst d
    exact .noink h.bark (fun m => by simp only [exterior, true_and]) (h.row.lifts_thru e)
      (h.row.thru_stock) (h.row.tine e)
  · have eq : R.exterior e d = 0 := by funext m; simp [exterior, a]
    rw [eq]
    exact .zero h.bark

variable [PrismTheory]

theorem through_plate :
    Plate s R.row w e d (R.through e d) :=
  ((h.constant_plate e d).add h.bark (h.active_plate e d)).add h.bark
    (h.exterior_plate e d)

private theorem thru_collared (i) :
    Tine s b 0 i (fun X => collar s X • R.row.thru e i X) := by
  have L := h.laws
  have ti := h.row.tine e i
  by_cases a : R.row.thru e i = 0
  · simp only [a, Pi.zero_apply, smul_zero]
    exact .zero h.bark
  have full := (h.row.thru e i a).mono
    (show w ≤ s.fullWidth from h.row.width.2.trans (by xpay s.weight_pos []))
  refine {
    toCane := h.bark.matrix.mpr fun j k => ?_
    uniform := L.collar_uniform.smul ti.uniform
    sym := ti.sym.smul _
    live := fun _ => ti.live a }
  have := h.bark.mul L.collar_cane (h.bark.matrix.mp ti.toCane j k) Price.zero
    (Strand.seed h.stage full) (by simp)
  simpa only [zero_add, Matrix.smul_apply, KC.smul_def] using this

theorem stub_plate : Plate s R.row w e d (R.stub e d) := by
  unfold stub
  refine (h.through_plate e d).sub h.bark ?_
  by_cases a : d = Degree.ofToken .thru
  · subst d
    refine .noink h.bark ?_ ?_ ?_ (h.thru_collared e)
    · intro m
      simp only [exterior, true_and]
      split
      · rfl
      · funext i X
        exact smul_zero _
    · exact (LiftsOn.id.snd.post h.laws.collar_uniform.lifts).smul (h.row.lifts_thru e)
    · exact fun i ne => h.row.thru_stock i (fun hy => ne (by
        funext X
        rw [hy]
        exact smul_zero _))
  · simp only [exterior, a, false_and, ite_false, Pi.zero_apply, smul_zero]
    exact .zero h.bark

end Drive.Valid

/-! ## Families of currents

Computing the rotations of one jet for many choices at once, use as
base ring for series a product of rings of encoded coefficients.
This lets us track joint liftability by a simple coefficient circuit.
-/

section
omit [Request] [Design] [Forecast]

variable {I T : Type} [Reps I T]

theorem rollBy_lifts {L : I → b.Wave → K} (h : Lifts (Function.uncurry L))
    {a : I → Ink b.Wave} (ha : Lifts a) :
    Lifts (fun i => rollBy b (L i) (a i)) :=
  (LiftsOn.const KC.I).mul (ha.ink_word.word_dot (h.mono (Set.subset_univ _))).ofK

variable {l : b.Wave → K}

theorem lifts_rollBy (h : Lifts l) : Lifts (rollBy b l) :=
  rollBy_lifts (L := fun _ => l) (LiftsOn.id.snd.post h) .id

end

variable [Finite σ] {l : b.Wave → K} {f : Wick σ b}

theorem ReadyToShip.rolling (h : ReadyToShip s f) (hl : Lifts l) :
    ReadyToShip s (roll l f) := fun d hd =>
  { lifts := (LiftsOn.id.fst.post (lifts_rollBy hl)).mul (h d hd).lifts
    width := fun {m i} hn => (h d hd).width (m := m) fun hh => hn (by simp [roll, hh])
    card := fun hn => (h d hd).card fun hh => hn (by simp [roll, hh]) }

theorem Paint.rolling (h : Paint s r w e f) (B : b.Bark s) (hl : Lifts l) :
    Paint s r w e (roll l f) := fun d hd =>
  .of_thread ((LiftsOn.id.fst.post (lifts_rollBy hl)).mul (h d hd).lifts)
    (fun m i => ((h d hd).thread m i).smul B _)

namespace Spindle

variable {I T : Type} [Reps I T]

/-- Joint liftability of an indexed coefficient. -/
private abbrev gate (s : Stage) (_ : ℕ) (d : Degree σ) (f _ : I → Coil) :=
  d.size ≤ s.shelves →
    Lifts (fun z : I × Dials × K4 => f z.1 z.2.1 z.2.2)

private theorem open_gate (s : Stage) : Circuit (gate (σ := σ) (I := I) s) where
  zero _ := LiftsOn.const 0
  one _ := LiftsOn.const 1
  half _ := LiftsOn.const EE.half
  mono h _ := h
  add h g hd := (h hd).add (g hd)
  neg h hd := (h hd).neg
  mul h g hd := by
    rw [MI.size_add] at hd
    exact (h (by omega)).mul (g (by omega))

variable [RecipeTheory]

private abbrev rich (s : Stage) (x : Series (Tag σ) (I → Coil)) :=
  ∀ d, gate s 0 d (x d) (x d)

private def reel (s : Stage) (L : I → b.Wave → K) (f : Wick σ b) :
    Series (Tag σ) (I → Coil) :=
  ⟨fun d i => send s (roll (L i) f) d⟩

open Series

variable {a : Sheet (Wick σ b)} {L : I → b.Wave → K}

attribute [local irreducible] spool rollBy

private theorem rich_reel (h : ReadyToShip s f) (hl : Lifts (Function.uncurry L)) :
    rich s (reel s L f) := fun d hd => by
  refine RecipeTheory.lifts_spool (f := fun i => roll (L i) f d) ?_
  exact (rollBy_lifts (L := fun z => L z.1)
      ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post hl) LiftsOn.id.snd.fst).mul
    (LiftsOn.id.snd.post (h d hd).lifts)

private theorem rich_send (h : ReadyToShip s f) :
    rich s (mapRing (Pi.constRingHom I Coil) (send s f)) := fun d hd =>
  RecipeTheory.lifts_spool (f := fun _ => f d)
    (LiftsOn.id.snd.post (h d hd).lifts)

attribute [local irreducible] Matrix.det

omit [RecipeTheory] [Zoom] [Request] [Design] [Forecast] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Sheet.Good.recode
    {R S : Type} [CommRing R] [CommRing S] {a : Sheet (Series σ R)}
    (h : a.Good) (φ : R →+* S) : (a.recode φ).Good := by
  change φ (a.di 0) * ((mapRing φ).mapMatrix a.g).det 0 = 1
  rw [← RingHom.map_det, mapRing_apply, ← map_mul, h, map_one]

private abbrev cage (s : Stage) (a : Sheet (Wick σ b)) (I : Type) :=
  (a.encode s).recode (Pi.constRingHom I Coil)

private theorem cage_booklet (h : a.Stamped s) :
    Trench.Booklet ((open_gate s).rel (Face.refl _)) 0 (cage s a I) (cage s a I) where
  ga := h.good.recode _
  gb := h.good.recode _
  di := rich_send h.di
  base := rich_send h.base
  lam := rich_send h.lam
  g i j := rich_send (h.g i j)
  dg k i j := rich_send (h.dg k i j)
  ddg k l i j := rich_send (h.ddg k l i j)

private theorem rich_bar (h : a.Stamped s) (hl : Lifts (Function.uncurry L)) (j) :
    rich s ((cage s a I).current (a.toMJ.map (reel s L)) j) := by
  rw [Sheet.current_eq]
  exact Trench.theta (v := a.toMJ.map (reel s L)) (w := a.toMJ.map (reel s L))
    ((open_gate s).trench (Face.refl _)) (rebate_zero _) (cage_booklet h)
    (fun i j => rich_reel (h.g i j) hl)
    (fun k i j => rich_reel (h.dg k i j) hl) j

omit [RecipeTheory] [Reps I T] in
private theorem wire_bar (d) (j) :
    (fun i => (a.encode s).current ((a.toMJ.map (roll (L i))).map (send s)) j d)
      = (cage s a I).current (a.toMJ.map (reel s L)) j d := by
  funext i
  have eq : mapRing (Pi.evalRingHom (fun _ => Coil) i)
      ((cage s a I).current (a.toMJ.map (reel s L)) j) =
      (a.encode s).current ((a.toMJ.map (roll (L i))).map (send s)) j := by
    rw [Sheet.current_eq, Sheet.current_eq, Sheet.recode_theta]
    rfl
  exact congrArg (fun z : Wire σ => z d) eq.symm

theorem winding (h : a.Stamped s) (hl : Lifts (Function.uncurry L)) (j)
    {d : Degree σ} (hd : d.size ≤ s.shelves) :
    Lifts (fun z : I × Ink b.Wave × Beat × K4 =>
      a.decodeTheta s (a.toMJ.map (roll (L z.1))) j d z.2.1 z.2.2.1 z.2.2.2) := by
  refine RecipeTheory.lifts_monitor
    (f := fun i => (a.encode s).current ((a.toMJ.map (roll (L i))).map (send s)) j d) ?_
  exact Eq.mpr (congrArg (gate (σ := σ) s 0 d · _) (wire_bar d j))
    (rich_bar h hl j d) hd

end Spindle

theorem Drive.Manifest.lifts_bare [RecipeTheory] {R : Drive s b} {g : Spool σ b}
    (h : R.Manifest w e (g e)) {I T : Type} [Reps I T] {L : I → b.Wave → K}
    (hl : Lifts (Function.uncurry L)) (hd : d.size ≤ s.shelves) :
    Lifts (fun z : I × Ink b.Wave × Beat × K4 =>
      R.bare g (L z.1) e d z.2.1 z.2.2.1 z.2.2.2) :=
  LiftsOn.pi fun j => Spindle.winding h.toStamped hl j hd

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
