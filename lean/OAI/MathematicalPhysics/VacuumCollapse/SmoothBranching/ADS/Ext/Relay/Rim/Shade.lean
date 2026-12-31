module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Socket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Paint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Width accounting for the cap recipe

The width issues are mostly in the underlying geodesic shots.
Here we get some of their inputs and propagate their widths.
We use an elementary relative notion of width (`Shade`), to
accommodate the unbounded directions, such as the unwrapped longitude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Ultra ZoomCalc Geod T.Glide

variable [Zoom]

/-! ### Relative widths -/

variable {p q : ℝ} {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  {x : X}

section
variable {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {f : X → A}

/-- Holomorphic on a disc and mapping to a unit disc. -/
structure Shade (p : ℝ) (x : X) (f : X → A) : Prop where
  nonneg : 0 ≤ p
  hol : Hol f (disc p x)
  small {y} : y ∈ disc p x → High 0 (f y - f x)

namespace Shade

-- Keep section parameters for uniformity of the width tools.

set_option linter.unusedSectionVars false

theorem mono (h : Shade p x f) (hp : p ≤ q) : Shade q x f :=
  ⟨h.nonneg.trans hp, h.hol.mono (disc_anti hp), fun hy => h.small (disc_anti hp hy)⟩

theorem congr {g : X → A} (h : Shade p x f) (e : Set.EqOn f g (disc p x)) :
    Shade p x g :=
  ⟨h.nonneg, h.hol.congr e, fun hy => by
    rw [← e hy, ← e mem_disc_self]; exact h.small hy⟩

theorem center (h : Shade p x f) {y} (hy : y ∈ disc p x) : Shade p y f :=
  ⟨h.nonneg, h.hol.center hy,
    fun hz => by simpa using (h.small (disc_subset hy hz)).sub (h.small hy)⟩

theorem const (hp : 0 ≤ p) (a : A) : Shade p x (fun _ => a) :=
  ⟨hp, .const _, fun _ => by rw [sub_self]; exact .zero⟩

theorem id (x : X) : Shade 0 x (fun y => y) :=
  ⟨le_rfl, .id, fun h => h⟩

theorem pair {g : X → B} (h : Shade p x f) (k : Shade p x g) :
    Shade p x (fun y => (f y, g y)) :=
  ⟨h.nonneg, h.hol.pair k.hol, fun hy => (h.small hy).pair (k.small hy)⟩

theorem fst {f : X → A × B} (h : Shade p x f) : Shade p x (fun y => (f y).fst) :=
  ⟨h.nonneg, h.hol.fst, fun hy => (h.small hy).fst⟩

theorem snd {f : X → A × B} (h : Shade p x f) : Shade p x (fun y => (f y).snd) :=
  ⟨h.nonneg, h.hol.snd, fun hy => (h.small hy).snd⟩

theorem apply {ι : Type} {f : X → ι → A} (h : Shade p x f) (i : ι) :
    Shade p x (fun y => f y i) :=
  ⟨h.nonneg, h.hol.apply i, fun hy => (h.small hy).apply i⟩

theorem pi {ι : Type} [Finite ι] [Nonempty ι] {f : X → ι → A}
    (h : ∀ i, Shade p x (fun y => f y i)) : Shade p x f :=
  ⟨(h (Classical.arbitrary ι)).nonneg, hol_pi_iff.mpr fun i => (h i).hol,
    fun hy => high_pi_iff.mpr fun i => (h i).small hy⟩

theorem add {g : X → A} (h : Shade p x f) (k : Shade p x g) :
    Shade p x (fun y => f y + g y) :=
  ⟨h.nonneg, h.hol.add k.hol, fun hy => by
    rw [add_sub_add_comm]; exact (h.small hy).add (k.small hy)⟩

theorem neg (h : Shade p x f) : Shade p x (fun y => -f y) :=
  ⟨h.nonneg, h.hol.neg, fun hy => by simpa [sub_eq_add_neg, add_comm] using (h.small hy).neg⟩

theorem sub {g : X → A} (h : Shade p x f) (k : Shade p x g) :
    Shade p x (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem plus {g : X → A} (h : Shade p x f) (k : Shade q x g) :
    Shade (p+q) x (fun y => f y + g y) :=
  (h.mono (le_add_of_nonneg_right k.nonneg)).add (k.mono (le_add_of_nonneg_left h.nonneg))

theorem fair (h : Shade p x f) (v : Price (-p) (f x)) : FairZ p x f :=
  ⟨h.nonneg, h.hol, fun y hy => by
    simpa using ((h.small hy).price.mono (neg_nonpos.mpr h.nonneg)).add v⟩

variable [ArcTheory]

theorem rate (h : Shade p x f) {v} (hv : Price 0 v) : Price (-p) (difZ f x v) := by
  have t := (h.hol.sub (.const (f x))).price_difZ_disc
    (fun _ hy => (h.small hy).price) mem_disc_self hv
  rwa [(h.hol.atZ (.disc ..)).difZ_sub (.const _), difZ_const, sub_zero,
    zero_add, zero_sub] at t

theorem maps (h : Shade p x f) (hq : 0 ≤ q) :
    Set.MapsTo f (disc (p+q) x) (disc q (f x)) := by
  intro y hy
  have t := (h.hol.sub (.const (f x))).high_sub_disc
    (fun _ hy => (h.small hy).price)
    (disc_anti (le_add_of_nonneg_right hq) hy) mem_disc_self (mem_disc.mp hy)
  rwa [sub_self, sub_zero, zero_add, add_sub_cancel_left] at t

theorem of_fair (h : FairZ p x f) : Shade (2*p) x f :=
  ⟨by price [h.nonneg], (h.mono (by price [h.nonneg])).hol,
    fun hy => h.mapsTo (neg_nonpos.mpr h.nonneg) (by simpa using hy)⟩

theorem comp {g : A → B} (k : Shade q (f x) g) (h : Shade p x f) :
    Shade (p+q) x (fun y => g (f y)) :=
  ⟨add_nonneg h.nonneg k.nonneg,
    k.hol.comp (h.mono (le_add_of_nonneg_right k.nonneg)).hol (h.maps k.nonneg),
    fun hy => k.small (h.maps k.nonneg hy)⟩

theorem then_fair {g : A → B} (h : Shade p x f) (k : FairZ q (f x) g) :
    FairZ (p+q) x (fun y => g (f y)) :=
  ⟨add_nonneg h.nonneg k.nonneg,
    k.hol.comp (h.mono (le_add_of_nonneg_right k.nonneg)).hol (h.maps k.nonneg),
    fun _ hy => (k.bound _ (h.maps k.nonneg hy)).mono (by price [h.nonneg])⟩

theorem mul {f : X → K} (h : Shade p x f) (hq : 0 ≤ q) {a : K} (ha : Price (-q) a) :
    Shade (p+q) x (fun y => f y * a) :=
  ⟨add_nonneg h.nonneg hq, (h.mono (le_add_of_nonneg_right hq)).hol.mul (.const _),
    fun hy => by
      rw [← sub_mul]
      zprice [ha,h.maps hq hy]⟩

theorem left {f : X → K} (h : Shade p x f) {a : K} (ha : Price 0 a) :
    Shade p x (fun y => a * f y) := by
  simp_rw [mul_comm a]
  exact (h.mul le_rfl (by rwa [neg_zero])).mono (by price [])

theorem div {f : X → K} (h : Shade p x f) (hq : 0 ≤ q) {a : K} (ha : Price (-q) a⁻¹) :
    Shade (p+q) x (fun y => f y / a) := by
  simpa only [div_eq_mul_inv] using h.mul hq ha

end Shade

end

/-! ### Compressions -/

theorem band_support {a b y : K} (ab : a < b) (h : pen.band a b y ≠ 0) :
    |y| < b := by
  have test (z : K) (e : pen.rise b a z ≠ 0) : z < b := by
    by_contra! g
    exact e (K.smoothTransition.zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr g) (sub_nonpos.mpr ab.le)))
  unfold Kit.band at h
  exact abs_lt.mpr ⟨neg_lt.mp (test _ (right_ne_zero_of_mul h)), test _ (left_ne_zero_of_mul h)⟩

variable [ArcTheory] [ElemTheory]

theorem Shade.rise {f : X → K} (h : Shade p x f)
    {a b : K} (e : Price 0 (b-a)⁻¹) :
    FairZ p x (fun y => pen.rise a b (f y)) := by
  have r := (h.sub (.const h.nonneg a)).div le_rfl (by rwa [neg_zero])
  have k : FairZ 0 ((f x - a)/(b-a)) K.smoothTransition :=
    ⟨le_rfl, hol_smoothTransition _, fun z _ => by rw [neg_zero]; exact Price.smoothTransition z⟩
  exact (r.then_fair k).mono (by price [])

theorem Shade.band {f : X → K} (h : Shade p x f)
    {a b : K} (e : Price 0 (a-b)⁻¹) :
    FairZ (2*p) x (fun y => pen.band a b (f y)) :=
  ((h.rise e).mul (h.neg.rise e)).mono (by price [])

/-- Multiplying by a compressed variable. -/
theorem Shade.clip {f : X → K} (h : Shade p x f)
    {a b : K} (ab : a < b) (e : Price 0 (a-b)⁻¹) (hb : Price 0 b) :
    FairZ (2*p) x (fun y => pen.band a b (f y) * f y) := by
  have t := h.band e
  refine ⟨t.nonneg, t.hol.mul (h.mono (by price [h.nonneg])).hol, fun y hy => ?_⟩
  by_cases hz : pen.band a b (f y) = 0
  · rw [hz, zero_mul]; exact .zero

  zprice +sign [t.bound y hy, (band_support ab hz).le, hb]

/-! ### Launch widths

Estimates through arbitrary inputs with a unit displacement
width. We use `b` for the fee of elementary ingredients. -/

namespace Stone
variable {m : Stone K} {b : ℝ}

/-- Cheap ingredients. -/
structure Cheap (m : Stone K) (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  L : Price 0 m.L
  L_low : Low b m.L
  unit : Price (-b) m.b.pocketUnit
  H : Price (-b) m.H

namespace Cheap
variable (h : m.Cheap b)
include h

omit [ElemTheory] in
theorem time {t : X → K} (ht : Shade 0 x t) :
    Shade b x (fun y => t y / m.L) :=
  (ht.div h.nonneg (by zprice [h.L_low])).mono (by price [])

omit [ElemTheory] in
theorem depth {l : X → Launch K} (hl : Shade 0 x l) :
    Shade (2*b) x (fun y => l y 2 / m.L^2) :=
  ((hl.apply 2).div (by price [h.nonneg] : 0 ≤ 2*b) (by zprice [h.L_low])).mono (by price [])

theorem cropped {l : X → Launch K} (hl : Shade 0 x l) {s t : K}
    (st : s < t) (e : Price 0 (s-t)⁻¹) (ht : Price 0 t) :
    FairZ (4*b) x (fun y => m.crop pen s t (l y) 2) := by
  refine ((((h.depth hl).clip st e ht).mul (.const₀ (by zprice [h.L] : Price 0 (m.L^2)))).mono
    (by price [])).congr (fun y _ => ?_)
  beta_reduce
  rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ h.L_low.ne_zero), crop, Function.update_self]

theorem crop_width {l : X → Launch K} (hl : Shade 0 x l) {s t : K}
    (st : s < t) (e : Price 0 (s-t)⁻¹) (ht : Price 0 t) :
    Shade (8*b) x (fun y => m.crop pen s t (l y)) := by
  refine .pi fun j => ?_
  by_cases k : j = 2
  · subst j
    exact (Shade.of_fair (h.cropped hl st e ht)).mono (by price [])
  · simp only [crop, Function.update_of_ne k]
    exact (hl.apply j).mono (by price [h.nonneg])

theorem embed {l : X → Launch K} (hl : Shade 0 x l) (i : Seat) :
    Shade (8*b) x (fun y => m.embed pen i (l y)) := by
  refine .pi (Fin.lastCases ?_ (fun j => ?_))
  · simp only [Stone.embed, pack, Fin.snoc_last]
    exact .const (by price [h.nonneg]) _
  · simp only [Stone.embed, pack, Fin.snoc_castSucc]
    exact (h.crop_width hl (by norm_num) (by norm_num; zprice []) (by zprice [])).apply j

end Cheap

structure Start (m : Stone K) (b : ℝ) (i : Seat) (t : K) : Prop extends m.Cheap b where
  aim : Price 0 (m.aim pen i t)
  chart (l) : Shade b (m.embed pen i l) (m.chart i.south)

namespace Start

variable {i : Seat} {t : K} (h : m.Start b i t) {l : X → Launch K} (hl : Shade 0 x l)
include h hl

theorem position : Shade (9*b) x (fun y => m.q pen i (l y)) :=
  ((h.chart (l x)).comp (f := fun y => m.embed pen i (l y)) (h.embed hl i)).mono (by price [])

/-- Price width of chart Jacobian. -/
theorem J :
    FairZ (10*b) x (fun y => m.J i.south (m.embed pen i (l y))) := by
  refine ((h.embed hl i).then_fair (q := 2*b) ?_).mono (by price [])
  let z := m.embed pen i (l x)
  change FairZ _ z (T.Glide.jac _)
  have k : Shade b z (m.chart i.south) := h.chart _
  suffices ∀ j, FairZ (2*b) z (fun u => difZ (m.chart i.south) u (Pi.single j 1)) by
    change FairZ _ _ (fun u a j => difZ (fun v => m.chart i.south v a) u (Pi.single j 1))
    refine .pi' fun a => .pi' fun j => ((this j).apply a).congr fun u hu => ?_
    have g := k.hol.center (disc_anti (by price [h.nonneg]) hu)
    exact ((g.atZ (.disc ..)).difZ_apply ..).symm

  intro j
  have v : Price 0 (Pi.single j 1 : K4) := by
    rw [price_pi_iff]
    intro r
    by_cases e : r = j
    · subst r; rw [Pi.single_eq_same]; exact .one
    · rw [Pi.single_eq_of_ne e]; exact .zero
  refine FairZ.mono (p := b) ⟨h.nonneg, k.hol.hol_difZ_const (.disc ..) _,
    fun u hu => (k.center hu).rate v⟩ (by price [h.nonneg])

theorem lead (g : Background K) :
    FairZ (10*b) x (fun y => (m.guide pen i t g).lead (l y)) := by
  have v : Price 0 (m.transverse pen i t) := by
    unfold transverse
    zprice [h.aim]
  exact ((h.J hl).mulVec (.const₀ v)).mono (by price [])

omit [ArcTheory] [ElemTheory] in
theorem restricted (g : Background K) (hx : Price 0 (l x 2)) :
    FairZ (3*b) x (fun y => (m.guide pen i t g).j (l y)) := by
  have a : FairZ b x (fun y => m.trial pen i t (l y)) := by
    refine .pi' fun j => ?_
    fin_cases j
    · exact FairZ.one.mono h.nonneg
    · exact (FairZ.const₀ (h.aim.apply 1)).mono h.nonneg
    · exact ((FairZ.const₀ (h.aim.apply 2)).plus
        ((FairZ.const h.nonneg h.H).mul ((hl.apply 2).fair (by rwa [neg_zero])))).mono (by price [])
    · exact (FairZ.const₀ (h.aim.apply 3)).mono h.nonneg
  have u : Price (-(2*b)) (m.b.pocketUnit^2) := by zprice [h.unit]
  exact .pi' fun j => ((FairZ.const (by price [h.nonneg]) u).mul (a.apply j.castSucc)).mono
    (by price [])

theorem probe (g : Background K) (hx : Price 0 (l x 2)) :
    FairZ (10*b) x (fun y => (m.guide pen i t g).probe (m.q pen i (l x)) (l y)) := by
  have z := ((h.position hl).sub (.const (by price [h.nonneg]) (m.q pen i (l x)))).fair
    (by rw [sub_self]; exact .zero)
  exact (z.mono (by price [h.nonneg])).pair ((h.lead hl g).pair
    ((h.restricted hl g hx).mono (by price [h.nonneg])))

theorem scalar : Shade (40*b) x
    (fun y => m.phase pen i t (m.crop pen 90 100 (l y))) := by
  have a := h.crop_width hl (s := 90) (t := 100) (by norm_num) (by norm_num; zprice []) (by zprice [])
  have v := h.cropped hl (s := 90) (t := 100) (by norm_num) (by norm_num; zprice []) (by zprice [])
  have u : Price (-(2*b)) (m.b.pocketUnit^2) := by zprice [h.unit]
  have j := ((a.apply 0).add ((a.apply 1).left (h.aim.apply 1))).add
    ((a.apply 2).left (h.aim.apply 2))
  have k := (Shade.of_fair ((FairZ.const h.nonneg h.H).mul (v.pow 2))).div
    (a := 2) le_rfl (by zprice [])
  simp only [phase, mul_comm (m.b.pocketUnit^2)]
  exact ((j.plus k).mul (by price [h.nonneg]) u).mono (by price [h.nonneg])

end Start
end Stone

/-! ### Painting costs -/

/-- All ingredients but the nominee metric. This lets us vary
spectators or just fix a snapshot. -/
structure Easel where
  m : Stone K
  i : Seat
  t : K
  tau : K
  h : K
  gap : K
  tide : K

namespace Easel
variable (d : Easel)

def pane (g : Background K) : Pane K := ⟨d.m, paint, d.i, d.t, g, d.tau⟩

def inkpot (g : Background K) : Piece K := ⟨d.pane g, d.h, d.gap, d.tide⟩

/-- Bundle the elementary ingredients at a fraction of
the incoming geodesic cost. -/
structure Ready (w : ℝ) : Prop extends d.m.Start (w/100) d.i d.t

/-- Extra budget for painting. -/
structure Colors (e : ℝ) : Prop where
  gap : Low e d.gap
  tide : Low e d.tide
  nonneg : 0 ≤ e
  level (x : K4) : x ∈ d.m.b.tube → Shade e x d.m.b.level

variable {d} {w e : ℝ}

namespace Ready
variable (h : d.Ready w) (g : X → Background K)
  {a : X → Coord K} (ha : Shade 0 x a)
include h

omit [ArcTheory] [ElemTheory] in
theorem valid : 0 ≤ w := by price [h.toStart.nonneg]

include ha

theorem fit : Shade w x (fun y => (d.pane (g y)).fit (a y)) := by
  have r := (h.crop_width ha.fst (s := 90) (t := 100)
    (by norm_num) (by norm_num; zprice []) (by zprice []))

  have k := (Shade.of_fair ((h.time ha.snd).clip (a := 9) (b := 10)
    (by norm_num) (by norm_num; zprice []) (by zprice []))).mul le_rfl (by rw [neg_zero]; exact h.L)
  refine .pair (r.mono (by price [h.nonneg])) ((k.mono (by price [h.nonneg])).congr (fun y _ => ?_))
  beta_reduce
  rw [mul_assoc, div_mul_cancel₀ _ h.L_low.ne_zero]
  rfl

theorem rect {r s u v : K} (hr : Price 0 (r-s)⁻¹) (hu : Price 0 (u-v)⁻¹) :
    FairZ w x (fun y => (d.pane (g y)).rect r s u v (a y)) :=
  (((h.depth ha.fst).band hr).mul ((h.time ha.snd).band hu)).mono (by price [h.nonneg])

local macro "rise_price" : tactic => `(tactic| (norm_num; zprice []))

theorem tag (j : Branch) :
    FairZ w x (fun y => (d.pane (g y)).tag j (a y)) := by
  let c : K := if j = 0 then 1.5 else -1.5
  have k := (((ha.fst.apply 1).mul h.nonneg h.unit).div
    (a := 3) le_rfl (by zprice [])).sub (.const (by price [h.nonneg]) c)
  exact ((((h.depth ha.fst).band (by rise_price)).mul ((h.time ha.snd).band (by rise_price))).mul
    (k.band (by rise_price))).mono (by price [h.nonneg])

theorem ink : FairZ w x (fun y => (d.pane (g y)).ink (a y)) :=
  h.rect g ha (by rise_price) (by rise_price)

theorem readout : Hol (fun y => (d.pane (g y)).readout (a y)) (disc w x) := by
  have k := (h.depth ha.fst).mono (by price [h.nonneg] : _ ≤ w)
  exact (h.rect g ha (by rise_price) (by rise_price)).hol.mul
    ((k.hol.add (.const _)).div (.const _) (fun _ _ => (by zprice [] : ExactPrice 0 _)))

omit [ElemTheory] in
private theorem knob : Shade w x (fun y => (a y).2 / d.m.L / d.m.L) :=
  ((h.time ha.snd).div h.nonneg (by zprice [h.L_low])).mono (by price [h.nonneg])

theorem hinge : FairZ w x (fun y => (d.pane (g y)).hinge (a y)) :=
  (knob h ha).rise (by rise_price)

theorem plus : FairZ w x (fun y => (d.pane (g y)).plus (a y)) :=
  (knob h ha).rise (by rise_price)

theorem minus : FairZ w x (fun y => (d.pane (g y)).minus (a y)) :=
  (knob h ha).neg.rise (by rise_price)

omit ha
variable {l : X → Launch K} (hl : Shade 0 x l)
include hl

theorem fringe : Shade w x (fun y => (d.pane (g y)).fringe.base (l y)) :=
  (h.scalar hl).mono (by price [h.nonneg])

omit hl
variable (c : d.Colors e)
include c

omit [ElemTheory] h in
theorem U {f : X → K} (hf : Shade p x f) :
    Shade (p+e) x (fun y => (d.inkpot (g y)).U (f y)) :=
  (((Shade.const hf.nonneg d.h).sub hf).div c.nonneg (by zprice [c.gap] : Price _ d.gap⁻¹)).sub
    (.const (add_nonneg hf.nonneg c.nonneg) _)

omit [ElemTheory] h in
theorem ratio {f : X → K4} (hf : Shade p x f) (ht : f x ∈ d.m.b.tube) :
    Shade (p+e+e) x (fun y => (d.inkpot (g y)).ratio (f y)) :=
  ((c.level _ ht).comp hf).div c.nonneg (by zprice [c.tide] : Price _ d.tide⁻¹)

include hl

theorem base {r s u v : K} (f : Price 0 (s-r)⁻¹) (k : Price 0 (v-u)⁻¹) :
    FairZ (w+e) x (fun y => (d.inkpot (g y)).base r s u v (l y)) :=
  (((h.depth hl).rise f).mul ((U g c (h.depth hl)).rise k)).mono (by price [h.nonneg])

theorem shine : FairZ (w+e) x (fun y => (d.inkpot (g y)).shine (l y)) :=
  h.base g hl c (by rise_price) (by rise_price)

omit hl
include ha

variable (hp : Shade (1e11*w) x (fun y => (d.pane (g y)).pos (a y)))
variable (ht : (d.pane (g x)).pos (a x) ∈ d.m.b.tube)
include hp ht

theorem coat {r s u v j k : K}
    (f : Price 0 (s-r)⁻¹) (i : Price 0 (v-u)⁻¹) (m : Price 0 (k-j)⁻¹) :
    FairZ (1e12*w+3*e) x (fun y => (d.inkpot (g y)).coat r s u v j k (a y)) :=
  (((h.base g ha.fst c f i).mul ((h.time ha.snd).band (by rise_price))).mul
    ((ratio g c hp ht).rise m)).mono (by price [h.nonneg])

theorem canvas : FairZ (1e12*w+3*e) x (fun y => (d.inkpot (g y)).canvas (a y)) :=
  h.coat g ha c hp ht (by rise_price) (by rise_price) (by rise_price)

theorem light : FairZ (1e12*w+3*e) x (fun y => (d.inkpot (g y)).light (a y)) :=
  h.coat g ha c hp ht (by rise_price) (by rise_price) (by rise_price)

theorem haze : FairZ (1e12*w+3*e) x (fun y => (d.inkpot (g y)).haze (a y)) :=
  h.coat g ha c hp ht (by rise_price) (by rise_price) (by rise_price)

omit c hp ht

open scoped Matrix

/-- Joint position width from the joint shot input, with
arbitrary zero-cost spectator and ruling inputs. -/
theorem pos [ShootAPI]
    {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
    (g : V → Background K) {v : X → V} (hv : Shade 0 x v)
    {W : Scale}
    (r : (d.pane (g (v x))).guide.Ready w W ((d.pane (g (v x))).fit (a x)))
    (j : Guide.Joint w (fun u => (d.pane (g u)).guide) (v x)
      ((d.pane (g (v x))).fit (a x))) :
    Shade (1e11*w) x (fun y => (d.pane (g (v y))).pos (a y)) := by
  have go := ((hv.mono h.valid).pair (h.fit (g ∘ v) ha)).then_fair
    (r.ride_joint (d := fun u => (d.pane (g u)).guide) j)
  have q := (Shade.of_fair go.fst.fst).mono (q := 1e11*w) (by unfold fee; price [h.valid])
  let u := (d.pane (g (v x))).pos (a x)
  exact (q.add (.const q.nonneg u)).congr (fun y _ => sub_add_cancel _ u)

end Ready

end Easel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
