module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Physics.Momentum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Fittings for the inversion windows

Here we assemble pointwise model data: metric matrices, momenta,
gauges, reciprocal and polarization matrices. We fit them together
with the plate geometry for use in building the actual windows.

* Compute in the two modes: single ray (secular); virtual.
* Provide prices, lifting properties (including with a scalar cutoff
  away from the used labels), and arc properties. The latter can in
  particular be used with a varying carrier label through a tag shear,
  not just at varying patch position.

See also `D.Pane` for conversion and application to window rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Physics

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc Place T.Glide
variable [Request] [Design] [Forecast] [Zoom]
open scoped FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast
variable {b : Book} {a : Atlas b} {j : Jar b}

open Showtime Pane
open scoped Matrix Classical

/-!
## Plates in the atlas

Liftability in particular has to hold jointly over the cell table.
-/

def panel (a : Atlas b) (c : a.Cell) : Plate :=
  ⟨b.ann, a.lamp, a.lensAt c, b.d, b.w⟩

theorem ink (h : Rig a) (c : a.Cell) : (panel a c).Ink :=
  ⟨h.regular, h.clear, h.lit c,
   h.view.port.comp ((LiftsOn.const c).pair LiftsOn.id) (fun _ m => ⟨trivial, m⟩)⟩

theorem panel_law [Factory] (h : Rig a) (c : a.Cell) : (panel a c).Law :=
  Factory.plate (ink h c)

omit [Request] [Design] [Forecast] in
theorem det_of_plate {P : Plate} (h : P.Law) {q} (m : q ∈ Glass.patch) :
    ExactPrice 0 (P.M q).det := by
  have e : -(P.vol q)^2 = (P.M q).det := by
    rw [h.vol m, mul_pow, K.sq_sqrt (neg_nonneg.mpr (h.det_M m).le)]
    rw [Plate.sign]
    split <;> simp
  rw [← e]
  simpa only [mul_zero] using ((h.price_vol m).pow 2).neg

theorem lampRig [FrameTheory] [Factory] {r} {s : Sprite b r} {o tests}
    (h : a.Credential s o tests) : LampRig a :=
  have g := Rig.of_record h.toRecord
  { g, h with
    det := fun c _ m => det_of_plate (panel_law g c) m }

section
omit [Request] [Design] [Forecast]
variable {A R : Type} [Reps A R] {U : Set A} {M : A → KMat 4 4}

theorem lift_det (l : LiftsOn M U) : LiftsOn (fun t => (M t).det) U :=
  let ⟨f, h⟩ := l
  ⟨fun t => (f t).det, fun _ m _ r => (h m r).det⟩

theorem lift_inv (l : LiftsOn M U) (n : ∀ t ∈ U, (M t).det ≠ 0) :
    LiftsOn (fun t => (M t)⁻¹) U :=
  let ⟨f, h⟩ := l
  ⟨fun t => (f t)⁻¹, fun _ m _ r => (h m r).inv_mat (n _ m)⟩

theorem patch_disc {q : KV 4} (m : q ∈ Glass.patch) : disc 0 q ⊆ Glass.patch := by
  intro q' h
  have d : Price 0 (q'-q) := High.price h
  exact ⟨pay m.1 (d 2) le_rfl, pay m.2 (d 3) le_rfl⟩

end

theorem screen_eq (a : Atlas b) : (fun c => (panel a c).chart) = a.screen := by
  simp only [Plate.chart, panel, Function.comp_def]
  rfl

omit [Request] [Design] [Forecast] [Zoom] in
theorem pair_lift {A B C D R S T V : Type} [Reps A R] [Reps B S] [Reps C T] [Reps D V]
    {U : Set D} {x : D → A} {y : D → B} {f : A → B → C} {W : Set (A × B)}
    (l : LiftsOn (Function.uncurry f) W) (a : LiftsOn x U) (b : LiftsOn y U)
    (m : Set.MapsTo (fun t => (x t, y t)) U W) :
    LiftsOn (fun t => f (x t) (y t)) U := l.comp (a.pair b) m

theorem screen_lift (h : Rig a) :
    LiftsOn (Function.uncurry fun c => (panel a c).chart) (Set.univ ×ˢ Glass.patch) := by
  rw [screen_eq]; exact h.seating.lifts_screen

section
variable [Factory] [TransferTheory] [FilterTheory]
    {A R : Type} [Reps A R] {U : Set A} {c : A → a.Cell} {q : A → KV 4}

/-- Through varying cells and patch points. -/
structure Panels (c : A → a.Cell) (q : A → KV 4) (U : Set A) : Prop where
  cell : LiftsOn c U
  pos : LiftsOn q U
  patch : Set.MapsTo q U Glass.patch

omit [Factory] [TransferTheory] [FilterTheory] in
theorem Panels.mono (p : Panels c q U) {V} (i : V ⊆ U) : Panels c q V :=
  ⟨p.cell.mono i, p.pos.mono i, fun _ m => p.patch (i m)⟩

namespace Panels
variable (p : Panels c q U) (h : Rig a)
include p h

omit [Factory] [TransferTheory] [FilterTheory] in
theorem unit : LiftsOn (fun t => (panel a (c t)).unit) U :=
  ((p.cell.post h.view.ratio).mul (.const b.ann.pocketUnit)).mul (.const (a.lamp.D^2))

theorem jac : LiftsOn (fun t => (panel a (c t)).jac (q t)) U := by
  refine .matrix fun i j => LiftsOn.difZ_family
    (f := fun t v => (panel a (c t)).chart v i) (r := 0) ?_ ?_ p.pos (.const _)
  · exact (h.seating.lifts_screen.comp
      ((p.cell.comp (.fst .id) (fun _ m => m.1)).pair (.snd .id))
      (fun _ m => ⟨trivial, patch_disc (p.patch m.1) m.2⟩)).apply i
  · exact fun t m => ((panel_law h _).chart.hol _ (p.patch m)).apply i

omit [TransferTheory] [FilterTheory] in
theorem cart : LiftsOn (fun t => b.ann.gCart ((panel a (c t)).chart (q t))) U :=
  have screen : LiftsOn (fun t => (panel a (c t)).chart (q t)) U :=
    pair_lift (f := fun c => (panel a c).chart) (screen_lift h) p.cell p.pos
      (fun _ m => ⟨trivial, p.patch m⟩)
  h.regular.cart_reg.lifts.comp screen (fun t m => (panel_law h (c t)).into (p.patch m))

theorem gram_lifts : LiftsOn (fun t => gram a (c t) (q t)) U := by
  have tr : LiftsOn (fun t => ((panel a (c t)).jac (q t))ᵀ) U :=
    .matrix fun i j => (p.jac h).entry j i
  exact ((((p.unit h).pow 2).inv (fun _ _ => pow_ne_zero _ (panel_law h _).unit_pos.ne')).smul
    ((tr.matMul (p.cart h)).matMul (p.jac h))).congr
    fun _ m => ((panel_law h _).metric (p.patch m)).symm

theorem vol : LiftsOn (fun t => (panel a (c t)).vol (q t)) U :=
  ((((p.unit h).pow 4).inv (fun _ _ => pow_ne_zero _ (panel_law h _).unit_pos.ne')).mul
    (lift_det (p.jac h))).mul (lift_det (p.cart h)).neg.sqrt

end Panels
end

variable {c : a.Cell} {q : KV 4}

theorem screen_jac (h : Rig a) {q' : KV 4}
    (m : q ∈ Glass.patch) (m' : q' ∈ Glass.patch) (e : a.screen c q = a.screen c q') :
    (panel a c).jac q = (panel a c).jac q' := by
  obtain ⟨z, _, rfl, k⟩ := h.same_screen m m' e
  refine Matrix.ext fun i j =>
    difZ_congr_line (((limZ_line q (Pi.single j 1)).high 0).mono fun t hm => ?_)
  apply congrFun _ i
  rw [Atlas.tram, T.Glide.slide, add_right_comm]
  exact k _ (patch_disc m hm)

theorem vol_slide [Factory] (h : Rig a) (m : q ∈ Glass.patch) (t z : K) :
    (panel a c).vol (slide t z q) = (panel a c).vol q := by
  have mv : (panel a c).M (slide t z q) = (panel a c).M q :=
    (h.lit c).slide_metric m t z
  rw [(panel_law h _).vol ((slide_patch ..).mpr m), mv, (panel_law h _).vol m]

/-!
## Local model data

Collect the small matrices and vectors that depend on the label, as
well as on position. Grouping them as one chip means we can use one
type with prices, lifts and arcs. All entries are real (the polarization
matrices too, kept complex as they are already cast).
-/

open Elastic.Taylor.Oven (Bench)

/-- Metric pair, momentum and gauge; inverse square (0 for secular),
inverse frequency and polarization matrices. -/
abbrev Chip :=
  ((KMat 4 4 × KMat 4 4) × (KV 4 × KV 4)) ×
  (K × K × (Fin 2 → KM))

namespace Chip
variable (d : Chip)
abbrev m := d.1.1.1
abbrev u := d.1.1.2
abbrev p := d.1.2.1
abbrev v := d.1.2.2
abbrev iq := d.2.1
abbrev freq := d.2.2.1
abbrev h := d.2.2.2
end Chip

def axle : KV 4 := Pi.single 0 1

def secular (f : Bench) (i : K) : Chip :=
  (((f.u⁻¹, f.u), (f.p, axle)), (0, i, f.h))

/-- Gauge in the virtual case. -/
def jaw (pole : Prop) (M : KMat 4 4) (v : KV 4) : KV 4 :=
  if pole then (square M⁻¹ v)⁻¹ • (M⁻¹ *ᵥ v)
  else (v 0)⁻¹ • axle

def virtual (pole : Prop) (f : Bench) (i : K) : Chip :=
  (((f.g, f.g⁻¹), (f.p, jaw pole f.g f.p)), ((square f.g⁻¹ f.p)⁻¹, i, 0))

section
variable (a : Atlas b) (c : a.Cell) (e : Code b.page K) (q : KV 4)

def lab : Bench :=
  ⟨gram a c q, wave a c e q⟩

def chip : Chip :=
  let f := lab a c e q
  let i := (hz a c e)⁻¹
  if e.Single then secular f i else virtual e.Pole f i

def vice : KV 4 := jaw e.Pole (gram a c q) (wave a c e q)

end

theorem chip_slide (h : LampRig a) (e : Code b.page K)
    (m : q ∈ Glass.patch) (t z : K) :
    chip a c e (slide t z q) = chip a c e q := by
  have eg : gram a c (slide t z q) = gram a c q := (h.lit c).slide_metric m t z
  simp only [chip, lab, eg, wave, h.slide_bell]

/-! ## Validity and prices -/

omit [Request] [Design] [Forecast] in
theorem axle_price : Price 0 axle := by
  intro i
  rw [axle, Pi.single_apply]
  split
  · exact Price.one
  exact Price.zero

abbrev clipFee (b : Book) := 4*b.i 21

variable {e : Code b.page K}

namespace Flash
variable (g : Flash a c e) (h : LampRig a)
include g h

theorem grip (v : ¬e.Single) (m : q ∈ Glass.patch) :
    wave a c e q ⬝ᵥ vice a c e q = 1 := by
  rw [vice, jaw]; split
  · rw [dotProduct_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (g.virtual_square h v m).ne_zero
  · rw [dotProduct_smul, smul_eq_mul, axle, dotProduct_single_one]
    exact inv_mul_cancel₀ (g.virtual_long h v ‹_› m).ne_zero

theorem grip_price (v : ¬e.Single) (m : q ∈ Glass.patch) :
    Price (-clipFee b) (vice a c e q) := by
  rw [vice, jaw]; split
  · exact ((g.virtual_square h v m).inv.smul ((h.price_inv m).mulVec (g.virtual h v m))).mono
      (by unfold padq clipFee; karith [gaps b])
  · exact ((g.virtual_long h v ‹_› m).inv.smul axle_price).mono
      (by unfold padq clipFee; karith [gaps b])

variable [Wire]

theorem cheap_inv : Price 0 (hz a c e)⁻¹ :=
  (g.hz_low h).inv.mono (by unfold padq; karith [gaps b])

theorem normalized (s : e.Single) : (lab a c e q).q = wave a c e q := by
  change (wave a c e q 0)⁻¹ • wave a c e q = _
  rw [g.leading h s, inv_one, one_smul]

variable [Factory]

theorem straight (s : e.Single) (m : q ∈ Glass.patch) : Straight (lab a c e q) where
  symm := (panel_law h.toRig c).symm m
  flat := (h.flat m).high (by karith [gaps b])
  ne := ne_zero_of_eq_one (g.leading h s)
  q := by rw [g.normalized h s]; exact g.secular h s m
  sq := by
    rw [g.normalized h s]
    exact (g.secular_square h s m).high (by karith [gaps b])

theorem cheap_secular (s : e.Single) (m : q ∈ Glass.patch) :
    Price 0 (chip a c e q) := by
  have k := Factory.bench (g.straight h s m)
  simp only [chip, ite_eq_left s]
  exact ⟨⟨⟨k.m, k.u⟩, g.secular h s m, axle_price⟩, Price.zero, g.cheap_inv h, k.h⟩

theorem chip_price (m : q ∈ Glass.patch) : Price (-clipFee b) (chip a c e q) := by
  have l : -clipFee b ≤ 0 := by unfold clipFee; karith [gaps b]
  by_cases v : e.Single
  · exact (g.cheap_secular h v m).mono l
  simp only [chip, ite_eq_right v]
  have p := (g.virtual h v m).mono (q := -clipFee b) (by unfold clipFee; karith [gaps b])
  have i := (g.virtual_square h v m).inv.mono (q := -clipFee b)
    (by unfold padq clipFee; karith [gaps b])
  exact ⟨⟨⟨(h.price_gram m).mono l, (h.price_inv m).mono l⟩, p, g.grip_price h v m⟩,
    i, (g.cheap_inv h).mono l, Price.zero⟩

end Flash

/-! ## Liftability

Lift cells and patch points, and codes on the lattice. Thus we have
lifts for the discrete choices of how to run the model. Through a
flash all denominators in the appropriate formulas are nonzero.
-/

section
variable {A R : Type} [Reps A R] {U : Set A}

section
omit [Request] [Design] [Forecast]

omit [Zoom] in
theorem lift_choice {B S : Type} [Reps B S] {p : A → Prop} [DecidablePred p]
    {f g : A → B} (l : LiftsOn p U)
    (lf : ∀ {V}, V ⊆ U → (∀ x ∈ V, p x) → LiftsOn f V)
    (lg : ∀ {V}, V ⊆ U → (∀ x ∈ V, ¬p x) → LiftsOn g V) :
    LiftsOn (fun x => if p x then f x else g x) U := by
  apply l.split
  · exact (lf (fun _ m => m.1) (fun _ m => m.2)).congr (fun _ m => (ite_eq_left m.2).symm)
  · exact (lg (fun _ m => m.1) (fun _ m => m.2)).congr (fun _ m => (ite_eq_right m.2).symm)

variable {f : A → Bench} {i : A → K}

theorem lift_secular [Factory] (g : LiftsOn (fun t => (f t).g) U)
    (k : LiftsOn (fun t => (f t).q) U) (v : LiftsOn (fun t => (f t).p) U)
    (l : LiftsOn i U) (d : ∀ t ∈ U, Straight (f t)) :
    LiftsOn (fun t => secular (f t) (i t)) U :=
  let ⟨u, m, _, h⟩ := Factory.lifts_bench d g k
  ((m.pair u).pair (v.pair (.const axle))).pair ((LiftsOn.const 0).pair (l.pair h))

theorem lift_virtual {pole : A → Prop} (lp : LiftsOn pole U)
    (g : LiftsOn (fun t => (f t).g) U)
    (k : LiftsOn (fun t => (f t).p) U)
    (l : LiftsOn i U) (d : ∀ t ∈ U, (f t).g.det ≠ 0)
    (s : ∀ t ∈ U, square (f t).g⁻¹ (f t).p ≠ 0)
    (b : ∀ t ∈ U, ¬pole t → (f t).p 0 ≠ 0) :
    LiftsOn (fun t => virtual (pole t) (f t) (i t)) U := by
  have u := lift_inv g d
  have w := u.mulVec k
  have r : LiftsOn (fun t => square (f t).g⁻¹ (f t).p) U :=
    .sum (s := Finset.univ) fun j _ => (k.apply j).mul (w.apply j)
  have q := r.inv s
  have v : LiftsOn (fun t => jaw (pole t) (f t).g (f t).p) U :=
    lift_choice lp (fun le _ => (q.smul w).mono le) (fun le np =>
      (((k.mono le).apply 0).inv (fun t m => b t (le m) (np t m))).smul (.const axle))
  exact ((g.pair u).pair (k.pair v)).pair (q.pair (l.pair (.const 0)))

end

variable [Wire] [Factory] [TransferTheory] [FilterTheory]
    {c : A → a.Cell} {q : A → KV 4} {e : A → Code b.page K}

theorem lift_chip (p : Panels c q U) (h : LampRig a)
    (l : LiftsOn e U) (lat : ∀ t ∈ U, CartInt (e t))
    (g : ∀ t ∈ U, Flash a (c t) (e t)) :
    LiftsOn (fun t => chip a (c t) (e t) (q t)) U := by
  have sec := Wire.law.lifts_single.comp l lat
  have y := paper_lift.comp l lat
  have n : LiftsOn (fun t => hz a (c t) (e t)) U :=
    sec.if_then_else (((p.cell.pair (y.pair (.const 0))).post h.bell).apply 0)
      (.const a.base)
  have i := n.inv (fun t m => (g t m).nonzero h)
  have k : LiftsOn (fun t => wave a (c t) (e t) (q t)) U :=
    i.smul ((p.cell.pair (y.pair p.pos)).post h.bell)
  have M := p.gram_lifts h.toRig
  dsimp only [chip]
  refine lift_choice sec (fun le s => ?_) (fun le v => ?_)
  · exact lift_secular (M.mono le)
      ((k.mono le).congr (fun t m => ((g t (le m)).normalized h (s t m)).symm))
      (k.mono le) (i.mono le)
      (fun t m => (g t (le m)).straight h (s t m) (p.patch (le m)))
  · exact lift_virtual ((Wire.law.lifts_pole.comp l lat).mono le) (M.mono le)
      (k.mono le) (i.mono le) (fun t m => (h.det _ (p.patch (le m))).ne_zero)
      (fun t m => ((g t (le m)).virtual_square h (v t m) (p.patch (le m))).ne_zero)
      (fun t m np => ((g t (le m)).virtual_long h (v t m) np (p.patch (le m))).ne_zero)

end

/-! ## Arc regularity

A cell, and the mode decisions, will now be stationary. But the code
itself can vary. Exact prices are stable for our divisions via the
tuning criterion.
-/

section
omit [Request] [Design] [Forecast]
variable {f : K → Bench} {i : K → K}

theorem arc_secular [Factory] (g : Arc (fun t => (f t).g))
    (k : Arc (fun t => (f t).q)) (v : Arc (fun t => (f t).p))
    (l : Arc i) (d : ∀ t ∈ delta, Straight (f t)) :
    Arc (fun t => secular (f t) (i t)) :=
  let ⟨u, m, _, h⟩ := Factory.arc_bench d g k
  ((m.pair u).pair (v.pair (.const axle))).pair ((Arc.const 0).pair (l.pair h))

variable [ArcTheory]

theorem inv_arc {p : ℝ} (l : Arc i) (e : ∀ t ∈ delta, ExactPrice p (i t)) :
    Arc (fun t => (i t)⁻¹) :=
  l.inv (fun t m => (e t m).price) (e 0 zero_mem_delta).low

theorem arc_virtual {x z : ℝ} (pole : Prop) (g : Arc (fun t => (f t).g))
    (k : Arc (fun t => (f t).p)) (l : Arc i)
    (d : ∀ t ∈ delta, ExactPrice 0 (f t).g.det)
    (s : ∀ t ∈ delta, ExactPrice z (square (f t).g⁻¹ (f t).p))
    (b : ¬pole → ∀ t ∈ delta, ExactPrice x ((f t).p 0)) :
    Arc (fun t => virtual pole (f t) (i t)) := by
  have u := g.matrix_invZ (fun t m => (d t m).price) (d 0 zero_mem_delta).low
  have w := u.mulVecZ k
  have r : Arc (fun t => square (f t).g⁻¹ (f t).p) := by
    unfold square dotProduct
    exact .sum fun j _ => (k.apply j).mul (w.apply j)
  have q := inv_arc r s
  have v : Arc (fun t => jaw pole (f t).g (f t).p) := by
    unfold jaw
    split
    · exact q.smul w
    · exact (inv_arc (k.apply 0) (b ‹_›)).smul (.const axle)
  exact ((g.pair u).pair (k.pair v)).pair (q.pair (l.pair (.const 0)))

end

omit [Request] [Design] [Forecast] in
theorem pair_arc {A B C : Type} [Arcs A] [Arcs B] [Arcs C]
    {f : A → B → C} (h : Hol (Function.uncurry f) Set.univ)
    {x : K → A} {y : K → B} (a : Arc x) (b : Arc y) :
    Arc (fun t => f (x t) (y t)) :=
  h (a.pair b) (Set.mapsTo_univ ..)

section
variable [ArcTheory] [Factory] [Wire] {q : K → KV 4} {e : K → Code b.page K}

theorem arc_chip (h : LampRig a)
    (g : ∀ t ∈ delta, Flash a c (e t))
    (l : Arc q) (m : Set.MapsTo q delta Glass.patch)
    (y : Arc (fun t => paper (e t)))
    {sec pole : Prop} (s : ∀ t, (e t).Single ↔ sec) (o : ∀ t, (e t).Pole ↔ pole)
    {x z : ℝ} (r : ∀ t ∈ delta, Tune a c (e t) x z) :
    Arc (fun t => chip a c (e t) (q t)) := by
  have i : Arc (fun t => (hz a c (e t))⁻¹) := by
    by_cases v : sec
    · refine inv_arc ?_ (fun t u => (r t u).secular h (g t u) ((s t).mpr v))
      simp only [hz, s, ite_eq_left v]
      exact (pair_arc (h.hol_bell c) y (.const 0)).apply 0
    · simp only [hz, s, ite_eq_right v]; exact .const _
  have k : Arc (fun t => wave a c (e t) (q t)) :=
    i.smul (pair_arc (h.hol_bell c) y l)
  have M := (h.lit c).hol_metric.arc l m
  simp only [chip, s, o]
  split
  · have t u := (s u).mpr ‹sec›
    exact arc_secular M (k.congr (fun j w => ((g j w).normalized h (t j)).symm)) k i
      (fun j w => (g j w).straight h (t j) (m w))
  · have v u := mt (s u).mp ‹_›
    exact arc_virtual pole M k i (fun _ w => h.det c (m w))
      (fun j w => (r j w).virtual_square h (g j w) (v j) (m w))
      (fun n j w => (r j w).virtual_long h (g j w) (v j) (mt (o j).mp n) (m w))

end

section
variable [ArcTheory] [Factory] [Wire]

theorem chip_hol (h : LampRig a) (g : Flash a c e) : Hol (chip a c e) Glass.patch := by
  obtain ⟨_, _, r⟩ := g.tune
  exact fun _ l m => arc_chip h (fun _ _ => g) l m (.const _)
    (fun _ => .rfl) (fun _ => .rfl) (fun _ _ => r)

end

/-! ## Symmetry under code negation

Through a negation, secular wave vectors are even and the
frequency is odd; for virtual waves it's the opposite. -/

open scoped ComplexConjugate

omit [Request] [Design] [Forecast] in
theorem square_neg (M : KMat 4 4) (v : KV 4) :
    square M (-v) = square M v := by
  rw [square, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  rfl

omit [Request] [Design] [Forecast] in
theorem jaw_neg (pole : Prop) (M : KMat 4 4) (v : KV 4) :
    jaw pole M (-v) = -jaw pole M v := by
  rw [jaw, jaw]; split
  · rw [square_neg, Matrix.mulVec_neg, smul_neg]
  · rw [Pi.neg_apply, inv_neg, neg_smul]

section
variable [Wire]

theorem paper_neg {m : Menu} (e : Code m K) : paper (-e) = -paper e := by
  simp only [paper, Wire.law.single_neg]
  split
  · rw [Wire.law.point_neg, Wire.law.phrase_neg, map_neg]
  rfl

variable (a : Atlas b) (c : a.Cell) (e : Code b.page K) (q : KV 4)

theorem bell_neg : a.bell c (paper (-e)) q = -a.bell c (paper e) q := by
  rw [paper_neg]
  exact (linear_bell a c q).map_neg _

theorem hz_neg : hz a c (-e) = if e.Single then -hz a c e else hz a c e := by
  simp only [hz, Wire.law.single_neg, bell_neg, Pi.neg_apply]; split <;> rfl

theorem wave_neg :
    wave a c (-e) q = if e.Single then wave a c e q else -wave a c e q := by
  simp only [wave, hz_neg, bell_neg]; split
  · rw [inv_neg, neg_smul, smul_neg, neg_neg]
  · rw [smul_neg]

def Chip.flip (d : Chip) (sec : Prop) : Chip :=
  if sec then (d.1, (d.iq, -d.freq, d.h))
  else ((d.1.1, (-d.p, -d.v)), d.2)

theorem chip_neg : chip a c (-e) q = (chip a c e q).flip e.Single := by
  simp only [chip, lab, Wire.law.single_neg, Wire.law.pole_neg, wave_neg, hz_neg, Chip.flip]
  split
  · rw [inv_neg]; rfl
  · simp only [virtual, square_neg, jaw_neg]

end

theorem chip_real (a : Atlas b) (c : a.Cell) (e : Code b.page K) (q : KV 4) (t i j) :
    conj ((chip a c e q).h t i j) = (chip a c e q).h t i j := by
  dsimp only [chip]; split
  · exact KC.conj_ofK _
  · exact map_zero _

/-! ## Clipped model

We also give a clipped version lifted across the entire lattice.
It still gives the same model through relevant shears.
-/

namespace Dimmer
variable (d : Dimmer a)

def cut (c : a.Cell) (e : Code b.page K) (q : KV 4) := d.χ c e • chip a c e q

theorem slide (h : LampRig a) (m : q ∈ Glass.patch) (t z : K) :
    d.cut c e (T.Glide.slide t z q) = d.cut c e q := by
  rw [cut, cut, chip_slide h e m]

theorem full_chip (g : Focus a c e) : d.cut c e q = chip a c e q := by
  rw [cut, d.one g, one_smul]

variable [Factory] [Wire]

theorem cut_price (h : LampRig a) (m : q ∈ Glass.patch) :
    Price (-clipFee b) (d.cut c e q) := by
  by_cases z : d.χ c e = 0
  · rw [cut, z, zero_smul]
    exact Price.zero
  simpa only [zero_add, cut] using (d.price c e).smul ((d.flash z).chip_price h m)

theorem lifting [TransferTheory] [FilterTheory]
    {A R : Type} [Reps A R] {U : Set A}
    {c : A → a.Cell} {q : A → KV 4} {e : A → Code b.page K}
    (p : Panels c q U) (h : LampRig a) (l : LiftsOn e U)
    (lat : ∀ t ∈ U, CartInt (e t)) :
    LiftsOn (fun t => d.cut (c t) (e t) (q t)) U :=
  d.clip p.cell l lat (lift_chip (p.mono (fun _ m => m.1)) h (l.mono (fun _ m => m.1))
    (fun _ m => lat _ m.1) (fun _ m => m.2))

end Dimmer

/-!
## Remaining pixel data

This part depends only on patch position (not label). Pay attention
to large fiber displacements: through patch arcs a Jacobian need not
vary analytically if longitude moves too far. We show it suffices to
control the pocket axial change.
-/

/-- Jacobian pair, scale pair, determinant-to-volume ratio. -/
abbrev Trim := (KMat 4 4 × KMat 4 4) × (K × K) × K

def trim (a : Atlas b) (c : a.Cell) (q : KV 4) : Trim :=
  let P := panel a c
  ((P.jac q, (P.jac q)⁻¹), ((P.unit^2)⁻¹, P.unit^2), (P.jac q).det / P.vol q)

def Trim.spin (d : Trim) (θ : K) : Trim :=
  ((AxK.rotM θ * d.1.1, d.1.2 * AxK.rotM (-θ)), d.2)

section
omit [Request] [Design] [Forecast]
open Rotate.Iso

theorem rot_det (θ : K) : (AxK.rotM θ).det = 1 := by
  rw [← azMat_eq_rotM]
  have k := congrArg Matrix.det (az 0 (θ/2)).orth
  rw [m_az, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at k
  rwa [← add_halves θ, azMat_add, Matrix.det_mul]

theorem rot_inv (θ : K) : (AxK.rotM θ)⁻¹ = AxK.rotM (-θ) := by
  rw [← azMat_eq_rotM, ← azMat_eq_rotM]
  exact Matrix.inv_eq_left_inv (by rw [← azMat_add, neg_add_cancel, azMat_zero])

theorem rot_arc [ElemTheory] {θ : K → K} (l : Arc θ)
    (p : ∀ t ∈ delta, Price 0 (θ t - θ 0)) : Arc (fun t => AxK.rotM (θ t)) := by
  change ∀ i j, Arc (fun t => AxK.rotM (θ t) i j)
  have z := Arc.const (0:K)
  have u := Arc.const (1:K)
  have s := l.sin p
  have c := l.cos p
  exact quad (quad u z z z) (quad z c s.neg z) (quad z s c z) (quad z z z u)

theorem spin_arc [ElemTheory] {f : K → Trim} (r : Arc f)
    {θ : K → K} (l : Arc θ) (p : ∀ t ∈ delta, Price 0 (θ t - θ 0)) :
    Arc (fun t => (f t).spin (θ t)) :=
  have n : ∀ t ∈ delta, Price 0 (-θ t - -θ 0) :=
    fun t m => by simpa only [neg_sub_neg] using (p t m).sub_symm
  (((rot_arc l p).mul r.fst.fst).pair (r.fst.snd.mul (rot_arc l.neg n))).pair r.snd

end

section
variable [Factory] (h : Rig a)
include h

theorem trim_slide (m : q ∈ Glass.patch) (t z : K) :
    trim a c (slide t z q) = (trim a c q).spin ((panel a c).angle t z) := by
  simp only [trim, (panel_law h c).jac_slide m, Matrix.mul_inv_rev, rot_inv,
    Matrix.det_mul, rot_det, one_mul, vol_slide h m, Trim.spin]

theorem trim_deck {q' : KV 4} (m : q ∈ Glass.patch) (m' : q' ∈ Glass.patch)
    (e : a.screen c q = a.screen c q') : trim a c q = trim a c q' := by
  have jac := screen_jac h m m' e
  have vol : (panel a c).vol q' = (panel a c).vol q := by
    obtain ⟨_, _, rfl, _⟩ := h.same_screen m m' e
    exact vol_slide h m _ _
  simp only [trim, jac, vol]

theorem trim_lift [TransferTheory] [FilterTheory] {A R : Type} [Reps A R]
    {U : Set A} {c : A → a.Cell} {q : A → KV 4} (p : Panels c q U) :
    LiftsOn (fun t => trim a (c t) (q t)) U :=
  have j := p.jac h
  have s := (p.unit h).pow 2
  have k := s.inv (fun _ _ => pow_ne_zero _ (panel_law h _).unit_pos.ne')
  (j.pair (lift_inv j (fun _ m => (panel_law h _).det (p.patch m)))).pair
    ((k.pair s).pair ((lift_det j).div (p.vol h)
      (fun _ m => ((panel_law h _).price_vol (p.patch m)).ne_zero)))

theorem trim_price (m : q ∈ Glass.patch) :
    Price (-(100*b.d)) (trim a c q) := by
  have l := panel_law h c
  have j : Price (0.9*b.d) ((panel a c).jac q) := l.price_jac q m
  have d := j.detZ
  have k := (l.unit_low.pow 2).inv
  have s := l.unit.pow 2
  norm_num [panel] at d k s
  exact ⟨⟨j.mono (by karith [h.d]), l.price_inv_jac q m⟩,
    ⟨k.mono (by karith [h.d]), s.mono (by karith [h.d])⟩,
    (d.div (l.price_vol m).low).mono (by karith [h.d])⟩

theorem trim_hol [ArcTheory] (m : q ∈ Glass.patch) :
    Hol (trim a c) (disc 0 q) := by
  intro p k d
  have f := panel_law h c
  have j := f.jac.hol q m k d
  have i := f.inv_jac.hol q m k d
  have m' := d.mono_right (patch_disc m)
  have v := inv_arc (f.hol_vol k m') (fun _ w => f.price_vol (m' w))
  simp only [trim, div_eq_mul_inv]
  exact (j.pair i).pair ((Arc.const _).pair (j.detZ.mul v))

end

def hem (q : KV 4) : KV 4 := ![0, 0, q 2, q 3]

section
omit [Request] [Design] [Forecast]

theorem hem_slide (q : KV 4) : slide (q 0) (q 1) (hem q) = q := by
  funext i; fin_cases i <;> simp [T.Glide.slide, hem]

theorem hem_patch (m : q ∈ Glass.patch) : hem q ∈ Glass.patch := m

theorem hem_price (m : q ∈ Glass.patch) : Price 0 (hem q) :=
  quad Price.zero Price.zero m.1 m.2

end

/-- Longitude sweep on the fibers. -/
def swing (a : Atlas b) (c : a.Cell) (q : KV 4) :=
  (panel a c).angle (q 0) (q 1)

/-- Change, in angular units. -/
def advance (a : Atlas b) (c : a.Cell) (q q' : KV 4) :=
  ((a.lensAt c).port q 1 - (a.lensAt c).port q' 1) * (b.ann.pocketUnit / 3)

section
variable (h : Rig a)
include h

theorem angle (q : KV 4) (t z : K) :
    (panel a c).angle t z = advance a c (slide t z q) q := by
  rw [advance, (h.lit c).slide_eq, slideZ, add_sub_cancel_left, ← mul_div_assoc]
  rfl

theorem swing_eq (q : KV 4) : swing a c q = advance a c q (hem q) := by
  rw [swing, angle h (hem q), hem_slide]

theorem unit_price : Price (-(2*b.w)) (b.ann.pocketUnit / 3) := by
  have p : Low 0 (3 : K) := ExactPrice.one.low.of_abs_le (by norm_num)
  simpa only [sub_zero] using h.tariff.unit_price.div p

theorem hem_advance (m : q ∈ Glass.patch) {q' : KV 4} (m' : q' ∈ Glass.patch) :
    Price 0 (advance a c (hem q) (hem q')) := by
  have l := (h.lit c).drift (hem_price m)
  have r := (h.lit c).drift (hem_price m')
  exact ((l.sub_trans r.sub_symm).apply 1 |>.mul (unit_price h)).mono
    (by karith [h.small_w, h.d])

theorem swing_price (m : q ∈ Glass.patch) {q' : KV 4} (m' : q' ∈ Glass.patch)
    (p : Price 0 (advance a c q q')) :
    Price 0 (swing a c q - swing a c q') := by
  have d := p.sub (hem_advance (c := c) h m m')
  rw [swing_eq h, swing_eq h, advance, advance, ← sub_mul, sub_sub_sub_comm, sub_mul]
  exact d

theorem trim_arc [ArcTheory] [Factory] [ElemTheory]
    {r : K → KV 4} (k : Arc r) (m : Set.MapsTo r delta Glass.patch)
    (p : ∀ t ∈ delta, Price 0 (advance a c (r t) (r 0))) :
    Arc (fun t => trim a c (r t)) := by
  have e : Arc (fun t => hem (r t)) := quad (.const 0) (.const 0) (k.apply 2) (k.apply 3)
  have w t ht := hem_patch (m (x := t) ht)
  have θ : Arc (fun t => swing a c (r t)) := by
    simp only [swing_eq h, advance]
    have o := (h.lit c).hol
    exact (((o k m).apply 1).sub ((o e (fun x => w x)).apply 1)).mul (.const _)
  have t := (trim_hol (c := c) h (w 0 zero_mem_delta)) e
    (fun _ ht => e.high_sub (fun _ h => hem_price (m h)) ht zero_mem_delta)
  refine (spin_arc t θ (fun _ ht => swing_price h (m ht) (m zero_mem_delta) (p _ ht))).congr
    fun i hi => ?_
  dsimp only
  rw [swing, ← trim_slide h (w i hi), hem_slide]

end

/-! ## Assembling pixels -/

def printPixel (r : Trim) (d : Chip) : Axis.Pixel KC where
  jac := cm r.1.1
  ijac := cm r.1.2
  scale := r.2.1.1
  iscale := r.2.1.2
  m := cm d.m
  u := cm d.u
  p := cv d.p
  v := cv d.v
  iq := d.iq
  h := d.h
  amp := 1
  iamp := 1
  b := -1
  factor := r.2.2
  n1 := KC.I * d.freq
  n2 := (d.freq : KC)^2

structure Refraction (a : Atlas b) (c : a.Cell) (e : Code b.page K)
    (s : Pane.Scene) : Prop where
  sec : s.sec = true ↔ e.Single
  n : s.n = hz a c e
  k : s.k = wave a c e
  v : ¬e.Single → s.gauge = vice a c e

namespace Refraction
variable {s : Pane.Scene} (r : Refraction a c e s)
include r

theorem bench : (panel a c).bench s q = lab a c e q := by
  rw [Plate.bench, r.k]
  rfl

theorem model :
    let w := (panel a c).window s
    let d := chip a c e q
    d.p = wave a c e q ∧
    w.p q = cv d.p ∧ w.m q = cm d.m ∧ w.u q = cm d.u ∧ w.h q = d.h ∧
    w.v q = cv d.v ∧ d.freq = s.n⁻¹ := by
  simp only [Plate.window, r.bench, r.k, r.n, r.sec, chip]
  split
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    funext i
    change _ = (((Pi.single 0 1 : KV 4) i : K) : KC)
    simp only [Pi.single_apply]
    split <;> simp
  · rw [r.v ‹_›]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit r [Request] [Design] [Forecast] in
theorem sq_cast (M : KMat 4 4) (v : KV 4) :
    SW.sq (cm M) (cv v) = (square M v : KC) := by
  rw [square, KC.c_dotProduct, KC.cvec_mulVec]
  rfl

theorem reciprocal [Wire] [Factory] (h : LampRig a) (g : Flash a c e)
    (m : q ∈ Glass.patch) :
    (((panel a c).window s).q q)⁻¹ = ((chip a c e q).iq : KC) := by
  obtain ⟨p, k, _, u, _⟩ := r.model (q := q)
  rw [Axis.Window.q, k, u, p]
  dsimp only [chip]
  split
  · rename_i sec
    rw [← g.normalized h sec]
    change (SW.sq (lab a c e q).complexU (lab a c e q).complexQ)⁻¹ = ((0:K):KC)
    rw [(Factory.bench (g.straight h sec m)).setup.null, inv_zero, KC.ofK_zero]
  · rw [sq_cast, ← KC.ofK_inv]
    rfl

theorem pixel [Wire] [Factory] (h : LampRig a) (g : Flash a c e)
    (m : q ∈ Glass.patch) :
    ((panel a c).window s).pixel q = printPixel (trim a c q) (chip a c e q) := by
  obtain ⟨_, k, M, u, H, v, N⟩ := r.model (q := q)
  have jac : ((panel a c).window s).jac q = KC.cmat ((panel a c).jac q) := by rfl
  rw [Axis.Window.pixel, jac, k, M, u, H, v, r.reciprocal h g m, ← KC.cmat_inv, ← KC.c_det]
  simp only [Plate.window, printPixel, trim, N, KC.ofK_mul, KC.ofK_inv, inv_inv, inv_one, one_mul,
    div_eq_mul_inv, inv_pow]
  rfl

theorem layers [ArcTheory] [Wire] [Factory] (h : LampRig a) (g : Flash a c e) :
    Hol ((panel a c).window s).u Glass.patch ∧ Hol ((panel a c).window s).h Glass.patch := by
  have l := chip_hol h g
  constructor
  · exact l.fst.fst.snd.cmat.congr (fun _ _ => r.model.2.2.2.1.symm)
  · exact l.snd.snd.snd.congr (fun _ _ => r.model.2.2.2.2.1.symm)

end Refraction

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Physics
