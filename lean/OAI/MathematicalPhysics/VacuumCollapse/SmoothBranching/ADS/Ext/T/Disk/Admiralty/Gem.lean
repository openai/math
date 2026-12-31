module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Tower.Wire
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Flat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Screen brilliance

* Impact and label brilliance, including positional derivatives
* Screen and rate brilliance, including spin
* Transported angle and calibration primitives
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KBnd KArith

/-!
## Brilliance of pencil geometry

The Jacobian of the trail at stage points (rays to belt) is
brilliant, as is the metric. This includes the chord variation
control needed for matrix inversion and nonlinear functions.

-/

section

open ZoomCalc Luma Split Bow Duhamel
open scoped Matrix

variable [Request] [Design] [Block]

namespace Tower

variable {b : Tower} {U U' a : K4} {z z' : Here} {v v' : Param} {t s : K}

open Silo Silo.Tabs

def width (b : Tower) := max εVal (10^30 * b.w)

theorem width_ring (b : Tower) : εVal ≤ b.width := le_max_left ..

theorem width_trail (b : Tower) : 10^30 * b.w ≤ b.width := le_max_right ..

section
variable [ArcTheory]

theorem back_stable (b : Tower) {z z'} {r} (k : b.width ≤ r) (d : High r (z'-z)) :
    High r (b.astern z' - b.astern z) := by
  simpa only [zero_add] using (b.law.path.back.hol z).high_sub_of_difZ
    (fun u _ _ => b.law.path.back_rate u)
    (mem_disc.mpr (d.mono (b.width_trail.trans k))) mem_disc_self d

theorem trail_stable (b : Tower) {z z'} {r} (k : b.width ≤ r) (d : High r (z'-z)) :
    High r (b.skies z' - b.skies z) := by
  simpa only [zero_add] using (b.law.path.trail.hol z).high_sub_of_difZ
    (fun u _ _ => b.law.path.trail_rate u)
    (mem_disc.mpr (d.mono (b.width_trail.trans k))) mem_disc_self d

theorem On.step (h : b.On z) (d : z' ∈ disc b.width z) : b.On z' :=
  h.lineup.move ((b.back_stable le_rfl d).mono b.width_ring)

end

structure Gleam (b : Tower) (f : Fn) : Prop where
  lift : LiftsOn f b.stage
  hol {z : Here} : b.On z → Hol f (disc b.width z)
  lum : b.Luminous true f

structure Gem (b : Tower) (f : Fn) : Prop extends b.Gleam f where
  bright : b.Brilliant true f

variable {f g : Fn}

theorem Gem.price (x : b.Gem f) (h : b.On z) : Price 0 (f z) :=
  x.bright.price h

theorem Gleam.holAt (x : b.Gleam f) (h : b.On z) : HolAt f z := ⟨_,x.hol h⟩

section
variable [ArcTheory] [IntegrationTheory] [FourierTheory]

theorem Gleam.const (c : K) : b.Gleam (fun _ => c) := ⟨.const _,fun _ => .const _,.const _⟩
theorem Gem.const {c} (p : Price 0 c) : b.Gem (fun _ => c) := ⟨.const _,.const p⟩

theorem Gem.one : b.Gem (fun _ => 1) := .const .one
theorem Gem.zero : b.Gem (fun _ => 0) := .const .zero

theorem Gleam.congr (x : b.Gleam f) (e : ∀ z, b.On z → f z = g z) : b.Gleam g :=
  ⟨x.lift.congr e,fun h => (x.hol h).congr (fun y k => e y (h.step k)),x.lum.congr e⟩

theorem Gem.congr (x : b.Gem f) (e : ∀ z, b.On z → f z = g z) : b.Gem g :=
  ⟨x.toGleam.congr e,x.bright.congr e⟩

theorem Gleam.add (x : b.Gleam f) (y : b.Gleam g) :
    b.Gleam (fun z => f z + g z) :=
  ⟨x.lift.add y.lift,fun h => (x.hol h).add (y.hol h),x.lum.add y.lum⟩

theorem Gleam.sub (x : b.Gleam f) (y : b.Gleam g) :
    b.Gleam (fun z => f z - g z) :=
  ⟨x.lift.sub y.lift,fun h => (x.hol h).sub (y.hol h),x.lum.sub y.lum⟩

theorem Gleam.mul (x : b.Gleam f) (y : b.Gleam g) :
    b.Gleam (fun z => f z * g z) :=
  ⟨x.lift.mul y.lift,fun h => (x.hol h).mul (y.hol h),x.lum.mul y.lum⟩

theorem Gem.add (x : b.Gem f) (y : b.Gem g) :
    b.Gem (fun z => f z + g z) :=
  ⟨x.toGleam.add y.toGleam,x.bright.add y.bright⟩

theorem Gem.sub (x : b.Gem f) (y : b.Gem g) :
    b.Gem (fun z => f z - g z) :=
  ⟨x.toGleam.sub y.toGleam,x.bright.sub y.bright⟩

theorem Gem.mul (x : b.Gem f) (y : b.Gem g) :
    b.Gem (fun z => f z * g z) :=
  ⟨x.toGleam.mul y.toGleam,x.bright.mul y.bright⟩

theorem Gem.neg (x : b.Gem f) : b.Gem (fun z => -f z) := by
  simpa only [zero_sub] using Gem.zero.sub x

theorem Gem.sq (x : b.Gem f) : b.Gem (fun z => f z ^ 2) := by
  simpa only [pow_two] using x.mul x

theorem Gem.inv (x : b.Gem f) (k : ∀ z, b.On z → Low 0 (f z)) :
    b.Gem (fun z => (f z)⁻¹) := by
  have l := x.bright.inv k
  exact ⟨⟨x.lift.inv (fun z h => (k z h).ne_zero),fun h =>
    (x.hol h).inv (fun z d => ⟨x.price (h.step d), k z (h.step d)⟩), l.luminous⟩, l⟩

theorem Gem.div (x : b.Gem f) (y : b.Gem g) (k : ∀ z, b.On z → Low 0 (g z)) :
    b.Gem (fun z => f z / g z) := by
  simpa only [div_eq_mul_inv] using x.mul (y.inv k)

theorem Gem.sqrt [ElemTheory] (x : b.Gem f) (k : ∀ z, b.On z → Low 0 (f z)) :
    b.Gem (fun z => K.sqrt (f z)) := by
  have l := x.bright.sqrt k
  exact ⟨⟨x.lift.sqrt, fun h => (hol_sqrt (k _ h)).comp (x.hol h)
    ((x.hol h).mapsTo_disc (fun _ d => x.price (h.step d))), l.luminous⟩, l⟩

variable {ι : Type} {I : Finset ι} {p : ι → Fn}

theorem Gleam.sum (h : ∀ i ∈ I, b.Gleam (p i)) :
    b.Gleam (fun z => ∑ i ∈ I, p i z) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Gleam.const (b := b) 0)
  | @insert i s k ih =>
    simp only [Finset.sum_insert k]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun j d => h j (Finset.mem_insert_of_mem d)))

theorem Gem.sum (h : ∀ i ∈ I, b.Gem (p i)) :
    b.Gem (fun z => ∑ i ∈ I, p i z) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Gem.zero (b := b))
  | @insert i s k ih =>
    simp only [Finset.sum_insert k]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun j d => h j (Finset.mem_insert_of_mem d)))

theorem Gem.prod (h : ∀ i ∈ I, b.Gem (p i)) :
    b.Gem (fun z => ∏ i ∈ I, p i z) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (Gem.one (b := b))
  | @insert i s k ih =>
    simp only [Finset.prod_insert k]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih (fun j d => h j (Finset.mem_insert_of_mem d)))

variable [Fintype ι]

theorem Gem.dot {v w : Here → ι → K}
    (x : ∀ i, b.Gem (fun z => v z i)) (y : ∀ i, b.Gem (fun z => w z i)) :
    b.Gem (fun z => v z ⬝ᵥ w z) :=
  Gem.sum (fun i _ => (x i).mul (y i))

variable [DecidableEq ι] {M : Here → Matrix ι ι K}

theorem Gem.det (h : ∀ i j, b.Gem (fun z => M z i j)) :
    b.Gem (fun z => (M z).det) := by
  simp only [Matrix.det_apply']
  refine Gem.sum (fun _ _ => (Gem.const ?_).mul (Gem.prod (fun _ _ => h _ _)))
  exact Price.intCast _

theorem Gem.inverse (h : ∀ i j, b.Gem (fun z => M z i j))
    (k : ∀ z, b.On z → Low 0 (M z).det) (i j) :
    b.Gem (fun z => (M z)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((Gem.det h).inv k).mul
  refine Gem.det (fun x y => ?_)
  by_cases e : x = j
  · subst x
    by_cases m : y = i
    · subst y
      simpa using Gem.one (b := b)
    · simpa [m] using Gem.zero (b := b)
  · simpa [e] using h x y

end

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory]

theorem Gleam.gem (x : b.Gleam f) (cost : ∀ z, b.On z → Price 0 (f z))
    (small : ∀ z z', b.Emerald z → b.Emerald z' → High 0 (f z' - f z)) :
    b.Gem f :=
  ⟨x,x.lum.brilliant cost (fun z z' h h' _ _ => small z z' h h')⟩

theorem Gleam.gem_base (x : b.Gleam f) (cost : ∀ z, b.On z → Price 0 (f z))
    (c : K) (small : ∀ z, b.Emerald z → High 0 (f z - c)) : b.Gem f :=
  x.gem cost (fun z z' h h' => by simpa using (small z' h').sub (small z h))

omit [GenericTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] in
theorem partial_total {f : Fn} (h : HolAt f z) (i) :
    partialU f i z = difZ f z (0,Pi.single i 1) :=
  (((HasDifZ.const z.1).pair (HasDifZ.id (x := z.2))).comp h).difZ

theorem Gem.diff [TransferTheory] [FilterTheory] (x : b.Gem f) (i) : b.Gleam (partialU f i) where
  lift := by
    have k := x.lift.difZ_local (fun _ h => ⟨fun _ => On.step h, x.hol h⟩)
    exact (k.comp (.pair .id (.const (0,Pi.single i 1))) (fun _ h => ⟨h,trivial⟩)).congr
      (fun _ h => (partial_total (x.holAt h) i).symm)
  hol h := ((x.hol h).hol_difZ_const (.disc ..) _).congr
    (fun _ d => (partial_total (x.holAt (h.step d)) i).symm)
  lum := Paint.partial_lum
    ⟨x.lum,x.lift.mono (fun _ e => Emerald.on e),fun e => x.price e.on⟩ i

end

/-! ## Back labels -/

def anchor (i : Fin 4) : K := if i.val < 2 then 1 else 0

/-- Ray label verticalized against position. -/
def fieldLabel (b : Tower) (i) (z) := b.astern z i - anchor i * z.2 i

theorem pitch_price (b : Tower) : Price 0 b.m.b := b.pitch ▸ b.c.jprice

theorem anchor_price (i) : Price 0 (anchor i) := by unfold anchor; split; exact .one; exact .zero

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory]

theorem impact_lum (b : Tower) : b.Luminous true (fun z => b.astern z 2) :=
  (((Luminous.const b.c.ℓ).mul b.Y_lum).sub (b.drift_lum 3)).congr (fun z _ => by
    show _ - (z.2 3 - b.astern z 2) = _
    rw [b.y_mer, sub_sub_cancel])

theorem field_gleam (b : Tower) (i) : b.Gleam (b.fieldLabel i) where
  lift := ((b.law.path.back.lifts.apply i).restrict _).sub
    ((LiftsOn.const _).mul (LiftsOn.id.snd.apply i))
  hol h := (((b.law.path.back.hol _).mono (disc_anti b.width_trail)).apply i).sub
    ((Hol.const _).mul (Hol.id.snd.apply i))
  lum := by
    unfold fieldLabel
    fin_cases i <;> norm_num [anchor]
    · exact (b.drift_lum 0).neg.congr (fun _ _ => neg_sub _ _)
    · exact (b.drift_lum 1).neg.congr (fun _ _ => neg_sub _ _)
    · exact b.impact_lum
    · exact b.time_lum

end

theorem On.impact_bound (h : b.On z) : |b.astern z 2| ≤ 0.79 := by
  cases i : b.m.inner
  · have ⟨lo,hi⟩ := (h.lineup.outer i).range
    rw [abs_le]; constructor <;> karith [lo,hi,b.pos]
  · have k := (h.lineup.inner i).lt
    rw [abs_div,abs_of_pos b.pos,div_lt_iff₀ b.pos] at k
    karith [k, show b.l ≤ 0.001 from b.ready.radius]

theorem On.impact_price (h : b.On z) : Price 0 (b.astern z 2) :=
  Price.of_abs_le (show Price 0 0.79 by zprice []) (h.impact_bound.trans (le_abs_self _))

private theorem field_cost [GenericTheory] (h : b.On z) (i)
    {p} (w : p ≤ εVal) (t : Price p (b.time z)) (y : Price p (b.astern z 2)) :
    Price p (b.fieldLabel i z) := by
  unfold fieldLabel
  fin_cases i <;> norm_num [anchor]
  · have n : Price (100*εVal) (z.2 0 - (b.astern z 0 + b.time z*1)) := h.near_flat.apply 0
    rw [show b.astern z 0 - z.2 0 = -(z.2 0 - (b.astern z 0 + b.time z*1)) - b.time z by karith []]
    zprice [n,t,w]
  · have n : Price (100*εVal) (z.2 1 - (b.astern z 1 + b.time z*b.m.b)) := h.near_flat.apply 1
    rw [show b.astern z 1 - z.2 1 =
      -(z.2 1 - (b.astern z 1 + b.time z*b.m.b)) - b.time z*b.m.b by karith []]
    zprice [n,t,w,b.pitch_price]
  · exact y
  · exact t

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory]

theorem field_gem (b : Tower) (i) : b.Gem (b.fieldLabel i) :=
  (b.field_gleam i).gem_base
    (fun _ h => field_cost h i (by zprice []) h.time_price h.impact_price)
    0 (fun _ e => by
      rw [sub_zero]
      exact ⟨_, by zprice [], field_cost e.on i le_rfl e.time_price e.short.impact_price⟩)

theorem impact_gem (b : Tower) : b.Gem (fun z => b.astern z 2) :=
  (b.field_gem 2).congr (fun _ _ => by unfold fieldLabel; rw [show anchor 2=0 by rfl]; simp)

theorem time_gem (b : Tower) : b.Gem b.time :=
  (b.field_gem 3).congr (fun _ _ => by unfold fieldLabel; rw [show anchor 3=0 by rfl,zero_mul,sub_zero])

end

/-- Jacobian of the Back map. -/
def aft (b : Tower) (z : Here) := Bow.jac (b.back z.1) z.2

/-- Jacobian of trail at ray point. -/
def fore (b : Tower) (z : Here) := Bow.jac (b.trail z.1) (b.astern z)

theorem aft_low (b : Tower) (z) : Low 0 (b.aft z).det :=
  (b.slice _).back_low _

section
variable [ArcTheory]

theorem back_at_point (b : Tower) (v U) : HolAt (b.back v) U :=
  (b.astern_at (v,U)).comp (.pair (.const v) .id)

theorem fore_aft (b : Tower) (z) : b.fore z * b.aft z = 1 := by
  have e : (fun u => b.trail z.1 (b.back z.1 u)) = id := funext (b.right z.1)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Matrix.one_mulVec, ←Matrix.mulVec_mulVec]
  have k := (Boat.tangent (b.back_at_point z.1 z.2) (Pi.single i 1)).comp
    (b.trail_at z.1 _)
  rw [← jac_vec (b.trail_at z.1 _),e] at k
  exact k.difZ.symm.trans HasDifZ.id.difZ

theorem aft_fore (b : Tower) (z) : b.aft z * b.fore z = 1 :=
  mul_eq_one_comm.mp (b.fore_aft _)

theorem aft_price (b : Tower) (z) : Price 0 (b.aft z) := by
  refine price_matrix_iff.mpr fun i j => ?_
  have k := ((HasDifZ.const z.1).pair (HasDifZ.id (x := z.2) (v := Pi.single j 1))).comp
    (b.astern_at _)
  show Price 0 (Bow.pd j (fun u => b.astern (z.1,u)) _ i)
  rw [Bow.pd,k.difZ]
  exact (b.law.path.back_rate _ (.pair .zero (Chart.single_price _))).apply _

end

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem aft_gleam (b : Tower) (i j) : b.Gleam (fun z => b.aft z i j) := by
  let e : K4 := Pi.single j (1 : K)
  let k := anchor i * e i
  apply (((b.field_gem i).diff j).add (.const k)).congr
  intro z _
  have d := ((has_pd (b.back_at_point z.1 z.2) j).apply i).sub
    ((HasDifZ.const (anchor i)).mul ((HasDifZ.id (x := z.2) (v := e)).apply i))
  rw [zero_mul,zero_add] at d
  exact (congrArg (· + k) d.difZ).trans (sub_add_cancel _ k)

end

/-- Limiting Jacobian column action in the ring. -/
def advance (b : Tower) (v : K4) := launch v + v 3 • b.c.aim

theorem vel_close (p : Price εVal (a 2)) : Price εVal (b.m.vel a - b.c.aim) := by
  have k : b.m.speed = b.c.m := by unfold Mount.speed Chart.m; rw [b.pitch]
  refine price_pi_iff.mpr fun i => ?_
  fin_cases i
  · show Price _ ((1:K)-1)
    rw [sub_self]; exact .zero
  · show Price _ (b.m.b - b.c.j)
    rw [b.pitch,sub_self]; exact .zero
  · show Price _ (_ - b.c.m)
    rw [← k]
    exact (vel_initial p).1
  · show Price _ (_ - (0:K))
    rw [sub_zero]
    exact (vel_initial p).2

private theorem spread_price (b : Tower) (y : K) (p : Price 0 y) :
    Price 0 (b.m.spread y) := by
  unfold Mount.spread
  refine price_pi_iff.mpr fun i => ?_
  fin_cases i <;> simp <;> zprice [p,b.speed_exact,radius_low y]

section
variable [GenericTheory] [ElemTheory]

private theorem Emerald.flat_diff (h : b.Emerald z) {v : K4} (p : Price 0 v) :
    Price εVal (difZ b.m.flat (b.astern z) v - b.advance v) := by
  rw [(b.m.has_flat _ _).difZ,advance,add_sub_add_left_eq_sub,
    add_sub_right_comm, ← smul_sub]
  zprice [p,vel_close (b := b) h.short.impact_price,
    show Price εVal (b.astern z 3) from h.time_price,
    spread_price b _ h.on.impact_price]

theorem Emerald.fore_close (h : b.Emerald z) (i j) :
    Price εVal (b.fore z i j - b.advance (Pi.single j 1) i) := by
  have k := price_log ((b.ray z.1 h.on.line).near_pd j)
  have p : Price εVal (Bow.pd j (b.trail z.1) (b.astern z) - b.advance (Pi.single j 1)) := by
    simpa only [Bow.pd, sub_add_sub_cancel] using
      (k.mono (show εVal ≤ _ by zprice [])).add (h.flat_diff (Chart.single_price j))
  exact p.apply i

theorem Emerald.fore_delta (h : b.Emerald z) (h' : b.Emerald z') :
    High 0 (b.fore z' - b.fore z) := by
  refine ⟨εVal,by zprice [],price_matrix_iff.mpr fun i j => ?_⟩
  simpa using (h'.fore_close i j).sub (h.fore_close i j)

variable [ArcTheory]

theorem Emerald.aft_delta (h : b.Emerald z) (h' : b.Emerald z') :
    High 0 (b.aft z' - b.aft z) := by
  rw [show b.aft z' - b.aft z = b.aft z' * (b.fore z - b.fore z') * b.aft z from by
    rw [mul_sub,sub_mul,mul_assoc,b.fore_aft,b.aft_fore,mul_one,one_mul]]
  zprice [h'.fore_delta h,b.aft_price z',b.aft_price z]

end

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem aft_gem (b : Tower) (i j) : b.Gem (fun z => b.aft z i j) :=
  (b.aft_gleam i j).gem
    (fun z _ => price_matrix_iff.mp (b.aft_price z) i j)
    (fun _ _ h h' => high_matrix_iff.mp (h.aft_delta h') i j)

theorem fore_gem (b : Tower) (i j) : b.Gem (fun z => b.fore z i j) :=
  (Gem.inverse b.aft_gem (fun z _ => b.aft_low z) i j).congr (fun z _ => by
    rw [Matrix.inv_eq_left_inv (b.fore_aft z)])

end

end Tower
end

section
namespace Temper

open ZoomCalc Silo Silo.Tabs

variable [Zoom] {s : Scale} {ι : Type}

theorem prod (h : Fair s) {I : Finset ι} {p : ι → s.I → K}
    (k : ∀ i ∈ I, Temper s (p i)) : Temper s (fun z => ∏ i ∈ I, p i z) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using one h
  | @insert i I n ih =>
    simp only [Finset.prod_insert n]
    exact (k _ (Finset.mem_insert_self ..)).mul h (ih (fun j d => k j (Finset.mem_insert_of_mem d)))

variable [Fintype ι] [DecidableEq ι] {M : s.I → Matrix ι ι K}

theorem det (h : Fair s) (k : ∀ i j, Temper s (fun z => M z i j)) :
    Temper s (fun z => (M z).det) := by
  simp only [Matrix.det_apply']
  exact sum h (fun _ _ => (const h (.intCast _)).mul h (prod h (fun _ _ => k _ _)))

theorem inverse [ArcTheory] (h : Fair s) (k : ∀ i j, Temper s (fun z => M z i j))
    (d : Low 0 (M s.o).det) (i j) : Temper s (fun z => (M z)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((det h k).inv h d).mul h
  refine det h (fun x y => ?_)
  by_cases e : x = j
  · subst x
    by_cases m : y = i
    · subst y; simpa using one h
    · simpa [m] using zero h
  · simpa [e] using k x y

end Temper
end

section

open ZoomCalc Luma Split Bow Duhamel
open scoped Matrix
variable [Request] [Design] [Block]

namespace Tower
variable {b : Tower} {U U' a : K4} {z z' : Here} {v v' : Param} {t s : K}

/-! ## The metric -/

theorem width_w (b : Tower) : b.w ≤ b.width := by
  apply le_trans _ b.width_trail
  linarith [b.d_nonneg,b.le]

theorem stitch_metric (h : b.On z) (e : b.Stitch z z') :
    b.γ z.1 z.2 = b.γ z'.1 z'.2 := by
  by_cases k : Luma.Ring (b.Z z.2)
  · exact b.reel.rigid h.fits e.mer _ _ (e.phase k)
  · let v := Lamp.addSeat 0 (b.ψ z' - b.c.phase z.2)
    rw [b.reel.soft h.fits k _ v]
    exact b.reel.rigid h.fits e.mer _ _ (by simp [v,ψ])

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory]

theorem brilliant_W (b : Tower) (i j) : b.Brilliant true (fun z => b.W z.1 z.2 i j) := by
  have p := b.reel.metric
  have x := p.field i j
  have film : b.Filmed (fun z => b.W z.1 z.2 i j) :=
    ⟨_,_,x.toRich,x.rigid,fun z h => congrArg (fun m => m i j) (h.on.couple 0).symm⟩
  have lum := film.luminous (fun z z' h _ e => by unfold W; rw [stitch_metric h e])
  refine lum.brilliant (fun z h => price_matrix_iff.mp h.W_price i j) ?_
  have n {z} (h : b.Emerald z) : High 0 (b.W z.1 z.2 i j - Chart.mink i j) := by
    rw [←h.on.couple 0]
    exact ⟨_,by zprice [],(p.rich i j).price _ (h.mem _)⟩
  intro z z' h h' _ _
  simpa using (n h').sub (n h)

omit [Solver] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] in
theorem On.detW_low (h : b.On z) : Low 0 (b.W z.1 z.2).det := by
  rw [W,Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  zprice [h.low,show Price 0 (b.γ z.1 z.2).det by simpa using h.metric_price.detZ]

theorem metric_gem (b : Tower) (i j) : b.Gem (fun z => b.γ z.1 z.2 i j) := by
  have k : b.Brilliant true (fun z => b.γ z.1 z.2 i j) := by
    intro s u l
    exact (Temper.inverse l.fair (fun i j => b.brilliant_W i j l)
      l.origin.detW_low i j).congr l.fair (fun _ d => by
        dsimp only; rw [W,Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (l.on _ d).low.ne_zero)])
  have w := b.law.warm
  exact ⟨⟨((w.lifts.apply i).apply j).restrict _,
    fun h => (((w.hol (h.small.trans (by kbnd [])) _).apply i).apply j).mono
      (disc_anti b.width_w),
    k.luminous⟩,k⟩

end

/-! ## Moving along the rulings -/

open Set

theorem at_uncurry (b : Tower) : Lifts (Function.uncurry b.atTime) := by
  have k : Lifts (fun p : Here × K => b.astern p.1) :=
    b.law.path.back.lifts.comp LiftsOn.id.fst (fun _ _ => trivial)
  refine .pair LiftsOn.id.fst.fst (b.law.path.trail.lifts.comp
    (.pair LiftsOn.id.fst.fst (show Lifts (fun p : Here × K => setTime (b.astern p.1) p.2) from ?_)) (fun _ _ => trivial))
  apply LiftsOn.pi; intro i
  fin_cases i
  · exact k.apply 0
  · exact k.apply 1
  · exact k.apply 2
  · exact LiftsOn.id.snd

section
variable [ArcTheory]

private theorem reset_close {r : ℝ} (k : b.width ≤ r)
    (d : High r (z'-z)) (e : High r (s-t)) :
    High r ((z'.1,setTime (b.astern z') s) - (z.1,setTime (b.astern z) t)) := by
  refine .pair d.fst (high_pi_iff.mpr (fun i => ?_))
  have h := b.back_stable k d
  fin_cases i
  · exact h.apply 0
  · exact h.apply 1
  · exact h.apply 2
  · exact e

theorem at_close {r : ℝ} (k : b.width ≤ r)
    (d : High r (z'-z)) (e : High r (s-t)) :
    High r (b.atTime z' s - b.atTime z t) :=
  .pair d.fst (b.trail_stable k (reset_close k d e))

omit [ArcTheory] in
theorem astern_hol (b : Tower) (z : Here) : Hol b.astern (disc b.width z) :=
  (b.law.path.back.hol z).mono (disc_anti b.width_trail)

theorem at_hol (b : Tower) (z : Here) (t : K) :
    Hol (Function.uncurry b.atTime) (disc b.width (z,t)) := by
  have k : Hol (fun p => b.astern p.1) (disc b.width (z,t)) :=
    (b.astern_hol z).comp Hol.id.fst (fun _ h => (mem_disc.mp h).fst)
  refine .pair Hol.id.fst.fst ((b.law.path.trail.hol (z.1,setTime (b.astern z) t)).comp
    (.pair Hol.id.fst.fst ?_) (fun _ h =>
      (reset_close (b := b) le_rfl (mem_disc.mp h).fst (mem_disc.mp h).snd).mono b.width_trail))
  apply hol_pi_iff.mpr; intro i
  fin_cases i
  · exact k.apply 0
  · exact k.apply 1
  · exact k.apply 2
  · exact Hol.id.snd

end

variable {f : Fn}
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory]

theorem Gem.primitive (x : b.Gem f) : b.Gem (b.primitive f) := by
  have bright := x.lum.primitive_brilliant x.lift (fun _ => x.price)
  refine ⟨⟨?_, ?_, bright.luminous⟩, bright⟩
  · exact liftsOn_boxZ (.const _) ((b.law.path.back.lifts.apply 3).restrict _)
      (x.lift.comp (b.at_uncurry.restrict _) (fun _ p =>
        On.before p.1 (by rw [← boxZ_set_k]; exact p.2)))
  intro z h g a k
  apply arc_boxZ (Arc.const _) (((b.astern_hol z).apply 3) a k)
  · intro i d
    rw [boxZ_set_k]
    exact x.lift.comp ((b.at_lifts _).restrict _) (fun _ => (h.step (k d)).before)
  · intro y d
    have p := Cart.mapsTo_boxMap 0 (b.time z) d
    rw [boxZ_set_k] at p
    have py : Price 0 y :=
      .of_le Price.one ((unitZ_set_k ▸ d : y ∈ Icc 0 1).1)
        ((unitZ_set_k ▸ d : y ∈ Icc 0 1).2)
    have m : MapsTo (fun i => (g i, Cart.boxMap 0 (b.time (g i)) y)) delta
        (disc b.width (z, Cart.boxMap 0 (b.time z) y)) := by
      intro i u
      apply High.pair (k u)
      show High _ (0 + (b.time (g i) - 0)*y - (0 + (b.time z - 0)*y))
      rw [zero_add,zero_add,sub_zero,sub_zero, ← sub_mul]
      have p' : High b.width (b.time (g i) - b.time z) := (b.back_stable le_rfl (k u)).apply 3
      simpa using p'.mul_price py
    exact x.hol (h.before p)
      (b.at_hol _ _ (a.pair ((Arc.const _).add
        ((((b.astern_hol z).apply 3) a k).sub (.const 0) |>.mul (.const y)))) m)
      (fun _ e => at_close le_rfl (k e) (mem_disc.mp (m e)).snd)

def along (b : Tower) (f : Fn) (z) :=
  ∑ i, b.velocity z i * partialU f i z

variable [TransferTheory] [FilterTheory]

theorem velocity_gem (b : Tower) (i) : b.Gem (fun z => b.velocity z i) :=
  b.fore_gem i 3

theorem Gem.along (x : b.Gem f) : b.Gleam (b.along f) :=
  Gleam.sum (fun i _ => (b.velocity_gem i).toGleam.mul (x.diff i))

omit [GenericTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory] in
theorem Gleam.has_along (x : b.Gleam f) (h : b.On (b.atTime z t)) :
    HasDifZ (fun s => f (b.atTime z s)) t 1 (b.along f (b.atTime z t)) := by
  have k := x.holAt h
  let v := b.velocity (b.atTime z t)
  have e : ((0,v) : Here) = ∑ i, v i • ((0,Pi.single i 1) : Here) := by
    ext <;> simp [Prod.fst_sum,Prod.snd_sum,Pi.single_apply]
  have d := (b.has_run z t).comp k
  rw [e,k.difZ_dir_sum] at d
  simp_rw [k.difZ_dir_smul,smul_eq_mul,← partial_total k] at d
  exact d

end Tower
end

/-!
## Screen geometry, polarization and calibration on the stage

We write the intrinsic quantities in belt variables. We prove
brilliance via the screen formula and the luminosity calculus,
and apply Duhamel closure to the primitives.

-/

open ZoomCalc Luma Split Bow Duhamel
open scoped Matrix

variable [Request] [Design] [Block]

namespace Tower

variable {b : Tower} {U U' a : K4} {z z' : Here} {v v' : Param} {t s : K}

open Silo Silo.Tabs

open Relay.Lens DSL Stave

variable (b)

/-- Lens address on the stage. -/
def addr (z) := b.cfg.out (b.astern z)

abbrev shot (v) := b.cfg.shot (b.load v)

abbrev step := b.cfg.len

theorem pos_step : 0 < b.step := b.warm.len_pos

theorem step_price : Price 0 b.step := b.len.price.mono b.d_nonneg

theorem addr_step (z) : (b.addr z).2 = b.step * b.time z := rfl

theorem addr_at (z t) : b.addr (b.atTime z t) = ((b.addr z).1,b.step*t) := by
  unfold addr; rw [back_at]
  exact Prod.ext (funext (fun i => by fin_cases i <;> rfl)) rfl

/-- The screen and some calibrations. -/
def plate (z) := (b.shot z.1).screen 0 (b.addr z)
def charge (z) := (b.shot z.1).charge (b.addr z)
def tilt (z) := (b.shot z.1).tilt (b.addr z)
def rate (z) := (b.shot z.1).rate (b.addr z)

def pole (z) := b.m.opt (b.astern z)
def frame (z) (i) (j) :=
  b.fore z j (Wing.ys i) - b.pole z (Wing.ys i) * b.fore z j 0

theorem screen_eq (v μ u) : (b.shot v).screen μ u = (b.shot v).screen 0 u := by
  -- Both Lens screen uses hit, Jacobian via varying μ-direction. Need formula via out surj.
  obtain ⟨a,rfl⟩ : ∃ a, u = b.cfg.out a := by
    refine ⟨b.cfg.into u, Eq.symm (Prod.ext (funext (fun i => ?_)) ?_)⟩
    · fin_cases i <;> exact mul_inv_cancel_left₀ b.pos_step.ne' _
    · exact mul_inv_cancel_left₀ b.pos_step.ne' _
  exact (b.law.formulas v μ a).screen_eq.trans (b.law.formulas v 0 a).screen_eq.symm

theorem plate_eq (z i j) : b.plate z i j =
    b.frame z i ⬝ᵥ (b.γ z.1 z.2 *ᵥ b.frame z j) := by
  unfold plate shot addr
  rw [(b.law.formulas _ _ _).screen_eq]
  show _ ⬝ᵥ (b.γ _ (b.trail _ _) *ᵥ _) = _
  rw [b.apply_back]
  rfl

variable {b}

theorem On.est (h : b.On z) : Estimates b.ε b.cfg (b.load z.1) (b.astern z) :=
  b.law.estimates _ h.line

theorem On.rate (h : b.On z) : b.rate z ∈ Set.Icc 0.001 0.004 := h.est.rate

theorem On.charge (h : b.On z) : b.charge z ∈ Set.Icc 0.4 0.6 := h.est.charge

theorem On.diagonal (h : b.On z) : b.plate z 0 0 ∈ Set.Icc 0.9 1.1 := h.est.diagonal
theorem On.det (h : b.On z) : (b.plate z).det ∈ Set.Icc 0.9 1.1 := h.est.det

private theorem shiny {c : K} (h : c ∈ Set.Icc 0.001 3) : ExactPrice 0 c := by
  constructor
  · exact Price.of_le (show Price 0 3 by zprice []) (by kbnd [h.1]) h.2
  · exact Low.of_abs_le (show Low 0 0.001 by zprice []) (by kbnd [h.1])

theorem On.diagonal_low (h : b.On z) : Low 0 (b.plate z 0 0) :=
  (shiny ⟨by kbnd [h.diagonal.1], by kbnd [h.diagonal.2]⟩).low

theorem On.det_low (h : b.On z) : Low 0 (b.plate z).det :=
  (shiny ⟨by kbnd [h.det.1], by kbnd [h.det.2]⟩).low

theorem On.charge_low (h : b.On z) : Low 0 (b.charge z) :=
  (shiny ⟨by kbnd [h.charge.1], by kbnd [h.charge.2]⟩).low

theorem On.exact_rate (h : b.On z) : ExactPrice 0 (b.rate z) :=
  shiny ⟨h.rate.1, by kbnd [h.rate.2]⟩

section
variable (b)
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory]

theorem pole_gem (i) : b.Gem (fun z => b.pole z i) := by
  fin_cases i
  · exact .one
  · exact (Gem.const b.pitch_price).neg
  · show b.Gem (fun z => -(b.m.speed * b.astern z 2 / Bow.radius (b.astern z 2)))
    have r : b.Gem (fun z => Bow.radius (b.astern z 2)) :=
      ((Gem.const (show Price 0 (1000^2) by zprice [])).add b.impact_gem.sq).sqrt
        (fun z _ => by rw [←radius_sq]; zprice [radius_low (b.astern z 2)])
    exact (((Gem.const b.speed_exact.price).mul b.impact_gem).div r
      (fun _ _ => radius_low _)).neg
  · exact .zero

variable [TransferTheory] [FilterTheory]

theorem frame_gem (i j) : b.Gem (fun z => b.frame z i j) :=
  (b.fore_gem _ _).sub ((b.pole_gem _).mul (b.fore_gem _ _))

theorem plate_gem (i j) : b.Gem (fun z => b.plate z i j) := by
  simp_rw [plate_eq]
  exact .dot (b.frame_gem i) (fun k => .dot (b.metric_gem k) (b.frame_gem j))

theorem face_gem (i j) : b.Gem (fun z => (b.plate z)⁻¹ i j) :=
  Gem.inverse b.plate_gem (fun _ h => h.det_low) i j

end

theorem pair_q (b : Tower) (v l M) : Wing.pair M ((b.shot v).q l) = M 0 0 := by
  show Wing.pair M (Matrix.single 0 0 1) = _
  simp [Wing.pair,Fin.sum_univ_two]

theorem pair_p (b : Tower) (v l M) : Wing.pair M ((b.shot v).p l) = M 1 1 * (-b.step) := by
  show Wing.pair M (Matrix.single 1 1 (-b.step)) = _
  simp [Wing.pair,Fin.sum_univ_two]

theorem charge_eq (b : Tower) (z) : b.charge z = (b.plate z)⁻¹ 0 0 / 2 := by
  rw [charge,Shot.charge,pair_q]; rfl

theorem tilt_eq (b : Tower) (z) : b.tilt z =
    (b.plate z)⁻¹ 1 1 * (-b.step) / ((b.charge z)*2) := by
  rw [tilt,Shot.tilt,pair_q,pair_p,charge_eq,div_mul_cancel₀ _ (by kbnd [])]
  rfl

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem charge_gem (b : Tower) : b.Gem b.charge :=
  ((b.face_gem 0 0).div (Gem.const (show Price 0 2 by zprice [])) (fun _ _ => by zprice [])).congr
    (fun _ _ => (b.charge_eq _).symm)

theorem tilt_gem (b : Tower) : b.Gem b.tilt :=
  (((b.face_gem 1 1).mul (Gem.const b.step_price).neg).div
    (b.charge_gem.mul (Gem.const (show Price 0 2 by zprice [])))
    (fun z h => by zprice [h.charge_low])).congr (fun _ _ => (b.tilt_eq _).symm)

end

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {f : Coord K → A} {d : A}

theorem addr_more (b : Tower) (z) (s : K) :
    b.addr (b.atTime z (b.time z + s • (1 : K))) =
      b.addr z + s • b.step • ((0,1) : Coord K) := by
  rw [b.addr_at]
  apply Prod.ext
  · simp
  · show _ = (b.addr z).2 + s * (b.step * 1)
    rw [addr_step,smul_eq_mul]; dsimp only; karith []

theorem addr_belt (b : Tower) (z) (s : K) :
    b.addr (b.atTime z (b.time z + s • (1 : K))) =
      b.cfg.out (b.astern z + s • (Pi.single 3 1 : K4)) := by
  rw [addr,back_at]
  congr 1
  ext i
  fin_cases i <;> simp [setTime,time]

theorem record
    (h : HasDifZ (fun t => f (b.addr (b.atTime z t))) (b.time z) 1 d) :
    difZ f (b.addr z) (0,1) = b.step⁻¹ • d := by
  have k : HasDifZ f (b.addr z) (b.step • ((0,1) : Coord K)) d :=
    h.congr_line (Filter.Eventually.of_forall (fun s => congrArg _ (b.addr_more z s)))
  have w := k.dir_smul b.step⁻¹
  rw [inv_smul_smul₀ b.pos_step.ne'] at w
  exact w.difZ

end

theorem Gleam.now [ArcTheory] {f : Fn} (x : b.Gleam f) (h : b.On z) :
    HasDifZ (fun s => f (b.atTime z s)) (b.time z) 1 (b.along f z) := by
  simpa only [Tower.now] using x.has_along (z := z) (t := b.time z) (by simpa only [Tower.now])

def dotPlate (b : Tower) (z) := Matrix.of fun i j => b.along (fun u => b.plate u i j) z

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem On.rate_eq (h : b.On z) :
    b.rate z = b.step⁻¹ * b.along b.tilt z :=
  record (b.tilt_gem.now h)

theorem rate_gleam (b : Tower) : b.Gleam b.rate :=
  ((Gleam.const b.step⁻¹).mul b.tilt_gem.along).congr (fun _ h => h.rate_eq.symm)

theorem dotPlate_gleam (b : Tower) (i j) : b.Gleam (fun z => b.dotPlate z i j) :=
  (b.plate_gem i j).along

theorem On.hasPlate (h : b.On z) :
    HasDifZ (fun t => (b.shot z.1).screen 0 (b.addr (b.atTime z t)))
      (b.time z) 1 (b.dotPlate z) :=
  hasDifZ_pi_iff.mpr (fun i => hasDifZ_pi_iff.mpr (fun j => (b.plate_gem i j).now h))

theorem On.plate_belt (h : b.On z) :
    Bow.pd 3 (fun u => (b.shot z.1).screen 0 (b.cfg.out u)) (b.astern z) =
      b.dotPlate z :=
  HasDifZ.difZ (h.hasPlate.congr_line
    (Filter.Eventually.of_forall (fun s => congrArg _ (b.addr_belt z s))))

end

/-! ## Calibration in ring

We need a definite error price on pointing rates in the core.
Use the estimates of the warm pencil there, reducing its flat
comparison expressions to axial values. -/

def rate0 (b : Tower) := b.m.speed ^ 2 * (2 * 1 * (b.m.speed / 1000))
def charge0 (b : Tower) := 1 / (2*b.m.speed^2)

theorem rate0_exact (b : Tower) : ExactPrice 0 b.rate0 := by
  unfold rate0; zprice [b.speed_exact]

theorem rate0_pos (b : Tower) : 0 < b.rate0 := by unfold rate0; kbnd [b.speed.1,b.speed.2]

theorem charge0_exact (b : Tower) : ExactPrice 0 b.charge0 := by
  unfold charge0; zprice [b.speed_exact]

private theorem On.scale_price (h : b.On z) : Price 0 (b.m.scale (b.astern z)) := by
  unfold Mount.scale; dsimp only
  zprice [show Price 0 (b.astern z 3) from h.time_price,b.speed_exact,radius_low (b.astern z 2)]

private theorem dotScale_price (b : Tower) (a) : Price 0 (b.m.dotScale a) := by
  unfold Mount.dotScale; zprice [b.speed_exact,radius_low (a 2)]

private structure Hint (x y : K) : Prop where
  small : Price 0 y
  cost : Price εVal (x-y)

private theorem Hint.same (p : Price 0 t) : Hint t t := ⟨p, by rw [sub_self]; exact .zero⟩

private theorem Hint.zero (p : Price εVal t) : Hint t 0 := ⟨.zero, by simpa⟩

private theorem Hint.add {u v} (h : Hint s t) (k : Hint u v) : Hint (s+u) (t+v) :=
  ⟨h.small.add k.small, by rw [add_sub_add_comm]; exact h.cost.add k.cost⟩

private theorem Hint.left (h : Hint s t) : Price 0 s := by zprice [h.small,h.cost]

private theorem Hint.mul {u v} (h : Hint s t) (k : Hint u v) : Hint (s*u) (t*v) :=
  ⟨by zprice [h.small,k.small], by
    rw [show s*u - t*v = (s-t)*u + t*(u-v) by karith []]
    zprice [h.small,k.left,h.cost,k.cost]⟩

private theorem Hint.sq (h : Hint s t) : Hint (s^2) (t^2) := by rw [pow_two,pow_two]; exact h.mul h

private theorem Hint.inv (h : Hint s t) (l : Low 0 t) : Hint s⁻¹ t⁻¹ := by
  have p : Low 0 s := by zprice [l,h.cost]
  constructor
  · zprice [l]
  rw [inv_sub_inv' p.ne_zero l.ne_zero]
  zprice [l,p,h.cost.sub_symm]

private theorem Hint.div {u v} (h : Hint s t) (k : Hint u v) (l : Low 0 v) :
    Hint (s/u) (t/v) := by simpa only [div_eq_mul_inv] using h.mul (k.inv l)

private theorem thou : Hint 1000 1000 := .same (by zprice [])
private theorem twice : Hint 2 2 := .same (by zprice [])

private theorem steady (b : Tower) : Hint b.m.speed b.m.speed := .same b.speed_exact.price

section
variable [GenericTheory]

namespace Emerald

variable (h : b.Emerald z)
include h

private theorem radius_cost : Price εVal (Bow.radius (b.astern z 2) - 1000) := by
  let y := b.astern z 2
  have p : Price εVal y := h.short.impact_price
  have l : Low 0 (Bow.radius y + 1000) :=
    Low.of_abs_le (show Low 0 1 by zprice []) (by kbnd [radius_min y])
  have e : Bow.radius y - 1000 = y^2 / (Bow.radius y + 1000) :=
    (eq_div_iff l.ne_zero).mpr (by karith [radius_sq y])
  rw [e]
  zprice [p,l]

private theorem proj_cost : Price εVal (b.m.proj (b.astern z)) := by
  unfold Mount.proj
  zprice [h.short.impact_price,b.pitch_price,radius_low (b.astern z 2)]

private theorem range_hint : Hint (Bow.radius (b.astern z 2)) 1000 := ⟨thou.small,h.radius_cost⟩

private theorem scale_hint : Hint (b.m.scale (b.astern z)) 1 := by
  have l : Low 0 (1000:K) := by zprice []
  have e := (thou.div h.range_hint l).mul ((Hint.same Price.one).add
    (((Hint.zero h.time_price).mul b.steady).div h.range_hint l))
  simpa [Mount.scale,time] using e

private theorem axis_hint :
    Hint ((b.m.proj (b.astern z))^2 + (b.m.scale (b.astern z))^2) 1 := by
  simpa using (Hint.zero h.proj_cost).sq.add h.scale_hint.sq

private theorem dot_hint : Hint (b.m.dotScale (b.astern z)) (b.m.speed / 1000) := by
  have p := (thou.mul b.steady).div h.range_hint.sq (by zprice [])
  rw [show 1000 * b.m.speed / 1000 ^ 2 = b.m.speed / 1000 by karith []] at p
  exact p

omit h [GenericTheory] in
private theorem price_ten (b : Tower) {x : K} (p : |x| ≤ b.ε^10) : Price εVal x :=
  Price.of_abs_le (show Price εVal (b.ε^10) by zprice [b.ε_price]) (p.trans (le_abs_self _))

theorem rate_cost : Price εVal (b.rate z - b.rate0) := by
  apply (price_ten b h.on.est.near_rate).sub_trans
  have q := b.steady.sq.mul ((twice.mul h.scale_hint).mul h.dot_hint)
  simpa [Mount.rate,rate0] using (q.div h.axis_hint.sq (by zprice [])).cost

theorem charge_cost : Price εVal (b.charge z - b.charge0) := by
  apply (price_ten b h.on.est.near_charge).sub_trans
  have q := (twice.mul b.steady.sq).mul h.scale_hint.sq
  simpa [Mount.charge,charge0] using (h.axis_hint.div q (by zprice [b.speed_exact])).cost

end Emerald
end

/-- Core dotted screen. -/
private def dotted (b : Tower) : Wing.M2 :=
  Matrix.single 1 1 (2 * 1 * (b.m.speed/1000))

private theorem single_price {p} {x : K} (k : Price p x) (i j : Fin 2) :
    Price p (Matrix.single 1 1 x i j) := by
  rw [Matrix.single,Matrix.of_apply]; split; exact k; exact .zero

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem rate_gem (b : Tower) : b.Gem b.rate :=
  b.rate_gleam.gem_base (fun _ h => h.exact_rate.price) b.rate0
    (fun _ h => ⟨_,by zprice [],h.rate_cost⟩)

private theorem On.dotted (h : b.On z) (i j) :
    Price εVal (b.dotPlate z i j - b.m.dotGram (b.astern z) i j) := by
  rw [← h.plate_belt]
  exact (price_matrix_iff.mp (price_log h.est.near_deriv) i j).mono (by zprice [])

theorem dotPlate_gem (b : Tower) (i j) : b.Gem (fun z => b.dotPlate z i j) := by
  apply (b.dotPlate_gleam i j).gem_base _ (dotted b i j)
  · intro z h
    refine ⟨_, by zprice [], (h.on.dotted i j).sub_trans ?_⟩
    simp only [Mount.dotGram,dotted,Matrix.single,Matrix.of_apply]
    split
    · exact ((twice.mul h.scale_hint).mul h.dot_hint).cost
    · rw [sub_zero]; exact .zero
  · intro z h
    have p : Price 0 (b.m.dotGram (b.astern z) i j) :=
      single_price (by zprice [h.scale_price,dotScale_price b (b.astern z)]) i j
    zprice [h.dotted i j,p]

end

/-! ## Angle and matrix primitive -/

open Set

def twist (b : Tower) (z : Here) :=
  b.step * (b.shot z.1).spin 0 (b.addr z)

def angle (b : Tower) := b.primitive b.twist

def stream (b : Tower) (i j) (z) :=
  b.step * ((1/2) * (b.plate z)⁻¹ i j)

def cache (b : Tower) (z : Here) : Wing.M2 := Matrix.of fun i j => b.primitive (b.stream i j) z

/-- Second slope signature in memory. -/
def abscissa (b : Tower) (z) := b.cache z 0 0

theorem interval_scale {c} (pos : 0 < c) {a d x : K} (h : x ∈ uIcc a d) :
    c*x ∈ uIcc (c*a) (c*d) := by
  rw [mem_uIcc] at *
  exact h.imp (And.imp (mul_le_mul_of_nonneg_left · pos.le) (mul_le_mul_of_nonneg_left · pos.le))
    (And.imp (mul_le_mul_of_nonneg_left · pos.le) (mul_le_mul_of_nonneg_left · pos.le))

theorem integral_scale [IntegrationTheory] {c : K} {f g : K → K} (pos : 0 < c)
    (l : LiftsOn f (uIcc s t)) (e : ∀ x ∈ uIcc s t, f x = c * g (c*x)) :
    integralZ (boxZ (c*s) (c*t)) g = integralZ (boxZ s t) f := by
  have k := boxZ_scale (a := c*s) (b := c*t) (c := c⁻¹) (f := f)
  simp only [smul_eq_mul, inv_mul_cancel_left₀ pos.ne',boxZ_set_k] at k
  have card : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = _; simp
  rw [card,pow_one] at k
  rw [← k l, ← smul_eq_mul c⁻¹, ←integralZ_smul]
  apply box_congr
  intro x h
  have p := interval_scale (inv_pos.mpr pos) h
  rw [inv_mul_cancel_left₀ pos.ne',inv_mul_cancel_left₀ pos.ne'] at p
  rw [e _ p,mul_inv_cancel_left₀ pos.ne',smul_eq_mul,inv_mul_cancel_left₀ pos.ne']

theorem primitive_physical [IntegrationTheory] {f : Fn} (x : b.Gleam f) (h : b.On z)
    (g : Coord K → K) (e : ∀ t, let y := b.atTime z t; f y = b.step * g (b.addr y)) :
    integralZ (boxZ 0 (b.addr z).2) (fun s => g ((b.addr z).1,s)) = b.primitive f z := by
  have k := integral_scale (g := fun s => g ((b.addr z).1,s)) b.pos_step
    (x.lift.comp ((b.at_lifts z).restrict _) (fun _ => h.before))
    (fun t _ => by simpa only [addr_at] using e t)
  simpa only [mul_zero,addr_step,primitive] using k

theorem On.sqrt_diag (h : b.On z) : Low 0 (K.sqrt (b.plate z 0 0)) := by
  simpa using h.diagonal_low.sqrt (by kbnd [h.diagonal.1])

theorem On.sqrt_det (h : b.On z) : Low 0 (K.sqrt (b.plate z).det) := by
  simpa using h.det_low.sqrt (by kbnd [h.det.1])

variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem On.twist_eq (h : b.On z) :
    b.twist z = omega (b.plate z) (b.dotPlate z) := by
  rw [twist,Shot.spin,record h.hasPlate]
  change b.step * omega (b.plate z) _ = _
  simp only [omega, Matrix.smul_apply, smul_eq_mul]
  rw [←mul_div_assoc,mul_sub,mul_inv_cancel_left₀ b.pos_step.ne',←mul_assoc,←mul_div_assoc,
    mul_inv_cancel_left₀ b.pos_step.ne']

theorem twist_gem (b : Tower) : b.Gem b.twist := by
  have n := (b.dotPlate_gem 0 1).sub
    (((b.dotPlate_gem 0 0).div (b.plate_gem 0 0) (fun _ h => h.diagonal_low)).mul
      (b.plate_gem 0 1))
  exact (n.div ((Gem.const (show Price 0 2 by zprice [])).mul
    ((Gem.det b.plate_gem).sqrt (fun _ h => h.det_low)))
    (fun _ h => by zprice [h.sqrt_det])).congr (fun _ h => h.twist_eq.symm)

theorem stream_gem (b : Tower) (i j) : b.Gem (b.stream i j) :=
  (Gem.const b.step_price).mul
    ((Gem.const (show Price 0 (1/2) by zprice [])).mul (b.face_gem i j))

theorem angle_gem (b : Tower) : b.Gem b.angle := b.twist_gem.primitive

theorem cache_gem (b : Tower) (i j) : b.Gem (fun z => b.cache z i j) :=
  (b.stream_gem i j).primitive

theorem On.angle_eq (h : b.On z) (μ) :
    (b.shot z.1).angle μ (b.addr z) = b.angle z :=
  primitive_physical b.twist_gem.toGleam h _ (fun t => by
    let y := b.atTime z t
    show b.step * (b.shot z.1).spin 0 _ = _
    rw [Shot.spin,Shot.spin,funext (b.screen_eq z.1 μ)])

theorem On.cache_eq (h : b.On z) (μ) :
    integralZ (boxZ 0 (b.addr z).2) (fun s =>
      (1/2 : K) • ((b.shot z.1).screen μ ((b.addr z).1,s))⁻¹) = b.cache z := by
  ext i j
  erw [integralZ_apply,integralZ_apply]
  exact primitive_physical (b.stream_gem i j).toGleam h
    (fun a => (1/2)*((b.shot z.1).screen μ a)⁻¹ i j) (fun _ => by dsimp; rw [screen_eq]; rfl)

/-- Polarization dyad in terms of stage data. -/
def polarization (b : Tower) (z) :=
  root (b.plate z) * rot (-b.angle z)

omit [GenericTheory] [Solver] [TransferTheory] [FilterTheory] in
section

theorem Gem.sin {f} (x : b.Gem f) : b.Gem (fun z => K.sin (f z)) :=
  ⟨⟨x.lift.sin, fun h => (hol_sin _).comp (x.hol h)
    ((x.hol h).mapsTo_disc (fun _ d => x.price (h.step d))),
    x.bright.sin.luminous⟩, x.bright.sin⟩

theorem Gem.cos {f} (x : b.Gem f) : b.Gem (fun z => K.cos (f z)) :=
  ⟨⟨x.lift.cos, fun h => (hol_cos _).comp (x.hol h)
    ((x.hol h).mapsTo_disc (fun _ d => x.price (h.step d))),
    x.bright.cos.luminous⟩, x.bright.cos⟩

end

theorem polarization_gem (b : Tower) (i j) :
    b.Gem (fun z => b.polarization z i j) := by
  refine Gem.dot (v := fun z => root (b.plate z) i)
    (w := fun z k => rot (-b.angle z) k j) ?_ ?_
  · intro k
    have p := (b.plate_gem 0 0).sqrt (fun _ h => h.diagonal_low)
    have q := (Gem.det b.plate_gem).sqrt (fun _ h => h.det_low)
    fin_cases i <;> fin_cases k
    · exact p.inv (fun _ h => h.sqrt_diag)
    · exact (b.plate_gem 0 1).neg.div (p.mul q)
        (fun _ h => by zprice [h.sqrt_diag,h.sqrt_det])
    · exact .zero
    · exact p.div q (fun _ h => h.sqrt_det)
  · intro k
    have a := b.angle_gem.neg
    fin_cases k <;> fin_cases j
    · exact a.cos
    · exact a.sin.neg
    · exact a.sin
    · exact a.cos

theorem abscissa_gem (b : Tower) : b.Gem b.abscissa := b.cache_gem 0 0

theorem On.has_tilt (h : b.On z) (v : t ∈ slot) :
    HasDifZ (fun s => b.tilt (b.atTime z s)) t 1 (b.step * b.rate (b.atTime z t)) := by
  rw [(h.atTime v).rate_eq,mul_inv_cancel_left₀ b.pos_step.ne']
  exact b.tilt_gem.has_along (h.atTime v)

omit [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory] in
section

theorem slot_zero : 0 ∈ slot := slot_of (by kbnd [])

theorem Gleam.slot_lift {f} (x : b.Gleam f) (h : b.On z) :
    LiftsOn (fun t => f (b.atTime z t)) slot :=
  x.lift.comp ((b.at_lifts z).restrict _) (fun _ => h.atTime)

end

theorem On.has_abscissa (h : b.On z) (v : t ∈ slot) :
    HasDifZ (fun s => b.abscissa (b.atTime z s)) t 1
      (b.step * b.charge (b.atTime z t)) := by
  change HasDifZ (fun s => b.primitive (b.stream 0 0) (b.atTime z s)) ..
  simp only [primitive, time_at, at_at]
  rw [charge_eq, show b.step * ((b.plate (b.atTime z t))⁻¹ 0 0 / 2)
    = b.stream 0 0 (b.atTime z t) by unfold stream; karith []]
  exact hasDifZ_primitive ((b.stream_gem 0 0).slot_lift h)
    (slot_sub slot_zero v) ⟨0, fun _ => slot_move v⟩

end Tower

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty
