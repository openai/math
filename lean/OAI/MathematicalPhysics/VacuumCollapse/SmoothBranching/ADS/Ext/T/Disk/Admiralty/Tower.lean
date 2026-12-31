module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Split.Boat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Reel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Smooth

/-!
# Core geometry and exit invariance

* Stage geometry (`Lineup`, `Emerald`)
* Matching the velocity field
* Exit invariance and stitching (`Stitch`)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KBnd KArith

/-!
## Inner and outer corridors of the shimmering camera

Consider a boat (warm pencil) in a private birth year, with Reel.
Prepare a stage region for the shimmer verification; it contains
all our lit rays and needed precursors. In the inner corridor it
includes an impact band through the ring, cut on standard part of the
normalized impact parameter.

Owing to near-flatness we can trade this condition for the corresponding
condition on spatial position in the core.

-/

section

open ZoomCalc Luma Split Bow Duhamel
open scoped Matrix

variable [Request] [Design] [Block]

structure Clip (c : Duhamel.Chart) (γ : Param → Metric K) : Prop where
  deriv (v) {U} : mer U ≤ 3.6 → ∀ i, Price (0.62*hVal) (Bow.pd i (γ v) U)
  metric : c.Metric (fun p => (couple γ p)⁻¹)
  rigid {U U'} : mer U ≤ 3.6 → c.mer U = c.mer U' →
    ∀ v v', Lamp.hue v + c.phase U = Lamp.hue v' + c.phase U' → γ v U = γ v' U'
  soft {U} : mer U ≤ 3.6 → ¬ Luma.Ring (c.mer U) → ∀ v v', γ v U = γ v' U

structure Tower extends Boat where
  c : Duhamel.Chart
  radius : c.ℓ = toBoat.l
  pitch : c.j = toBoat.m.b
  reel : Clip c toBoat.γ

namespace Tower
variable (b : Tower)

abbrev X := b.c.x
abbrev Y := b.c.y
abbrev Z := b.c.mer
abbrev ψ (z : Here) := Lamp.hue z.1 + b.c.phase z.2
def az (z : Here) := b.c.α * z.2 1

theorem cpos : 0 < b.c.ℓ := b.radius.symm ▸ b.toBoat.pos

theorem ypos (U) : b.Y U = U 3 / b.l := by unfold Y Chart.y; rw [b.radius]

theorem l_exact : ExactPrice εVal b.l := b.radius ▸ b.c.ringSize

theorem ε_price : Price εVal b.ε :=
  b.l_exact.price.of_le b.ready.pos.le b.ready.small

theorem x_mer (U) : b.c.ℓ * b.X U = U 2 := mul_div_cancel₀ _ b.cpos.ne'
theorem y_mer (U) : b.c.ℓ * b.Y U = U 3 := mul_div_cancel₀ _ b.cpos.ne'

theorem pyth (U) : b.Z U ⬝ᵥ b.Z U = b.X U ^ 2 + b.Y U ^ 2 := by
  conv_lhs => lhs; unfold Z Chart.mer
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, c_dot, y_dot, smul_eq_mul,
      smul_eq_mul, sq, sq]
where
  c_dot : b.c.a ⬝ᵥ b.Z U = b.X U := b.c.a_mer _
  y_dot : b.c.b ⬝ᵥ b.Z U = b.Y U := b.c.b_mer _

theorem polar (U) : mer U ^ 2 = b.l ^ 2 * (b.Z U ⬝ᵥ b.Z U) := by
  rw [Boat.mer_sq, b.pyth, mul_add, ← b.radius, ← mul_pow, ← mul_pow, b.x_mer, b.y_mer]

variable {b} {U U' a : K4} {z z' : Here} {v v' : Param} {t s : K}

def Slim (x : K) : Prop := ∃ r, Shadows x r ∧ |r| < 0.529

theorem Slim.lt (h : Slim s) : |s| < 0.529 := by
  obtain ⟨r,hs,k⟩ := h
  exact (hs.abs.lt (.real _) k).trans_eq (by norm_num [map_ofNat])

theorem Slim.move (h : Slim s) (d : High 0 (t-s)) : Slim t := by
  obtain ⟨r,hs,k⟩ := h
  exact ⟨_, by simpa using d.shadows.add hs, k⟩

theorem slim_of (h : |s| ≤ 0.528) : Slim s := by
  have r : Shadows (0.528 : K) 0.528 :=
    (show K.real 0.528 = 0.528 by norm_num [map_ofNat]) ▸ Shadows.real _
  obtain ⟨q,a⟩ := r.limited.of_abs_le (h.trans (le_abs_self _))
  exact ⟨_, a, (a.abs.le r h).trans_lt (by norm_num)⟩

def slot : Set K := {t | ∃ d, High 0 d ∧ |t| ≤ 1.54 + d}

theorem slot_bound (h : t ∈ slot) : |t| < 1.55 := by
  obtain ⟨d,p,k⟩ := h
  exact k.trans_lt (by kbnd [Boat.dust p])

theorem slot_of (k : |t| ≤ 1.54) : t ∈ slot := ⟨0,.zero,by simpa⟩

theorem slot_shrink (h : s ∈ slot) (k : |t| ≤ |s|) : t ∈ slot :=
  h.imp fun _ p => ⟨p.1,k.trans p.2⟩

theorem slot_move (h : s ∈ slot) (k : High 0 (t-s)) : t ∈ slot := by
  obtain ⟨d,p,w⟩ := h
  exact ⟨d + |t-s|, p.add k.abs, by karith [w, abs_sub_abs_le_abs_sub t s]⟩

theorem short_start (k : |t| ≤ 1.28*b.l) : t ∈ slot :=
  slot_of (k.trans (by karith [show b.l ≤ 0.001 from b.ready.radius]))

def Farther (b : Tower) (y : K) : Prop :=
  ∀ x, High εVal (x-y) → -x ∈ Set.Ioo (1.63*b.l) 0.79

theorem Farther.range (h : b.Farther t) : -t ∈ Set.Ioo (1.63*b.l) 0.79 :=
  h _ (by rw [sub_self]; exact .zero)

structure Lineup (b : Tower) (a : K4) : Prop where
  inner : b.m.inner = true → Slim (a 2 / b.l)
  outer : b.m.inner = false → b.Farther (a 2)
  time : a 3 ∈ slot

theorem Lineup.line (h : b.Lineup a) : b.Line a := by
  refine ⟨?_, by kbnd [slot_bound h.time]⟩
  change (if b.m.inner then |a 2| ≤ 0.558 * b.l else -a 2 ∈ Set.Icc (1.59 * b.l) 0.82)
  split
  · rw [← div_le_iff₀ b.pos, ← abs_of_pos b.pos, ← abs_div]
    kbnd [(h.inner ‹_›).lt]
  next n =>
    obtain ⟨x,y⟩ := (h.outer (by simpa using n)).range
    exact ⟨by karith [x,b.pos], by kbnd [y]⟩

theorem Lineup.set (h : b.Lineup a) (k : t ∈ slot) :
    b.Lineup (setTime a t) := ⟨h.inner,h.outer,k⟩

def stage (b : Tower) : Set Here := {z | b.Lineup (b.astern z)}

abbrev On (b : Tower) (z) := z ∈ b.stage

abbrev time (b : Tower) (z) := b.astern z 3

def run (b : Tower) (v : Param) (a : K4) : Here := (v,b.trail v a)

/-- Same ruling at a different affine parameter. -/
def atTime (b : Tower) (z) (t) := b.run z.1 (setTime (b.astern z) t)

theorem On.lineup (h : b.On z) : b.Lineup (b.astern z) := h

theorem On.line (h : b.On z) : b.Line (b.astern z) := h.lineup.line

theorem On.time (h : b.On z) : b.time z ∈ slot := h.lineup.time

theorem set_self (a : K4) : setTime a (a 3) = a := by ext i; fin_cases i <;> rfl

variable (b)

theorem apply_back (z) : b.trail z.1 (b.astern z) = z.2 := b.right ..

theorem back_run (v a) : b.astern (b.run v a) = a := b.left ..

theorem run_back (z) : b.run z.1 (b.astern z) = z :=
  Prod.ext rfl (b.apply_back _)

theorem back_at (z t) : b.astern (b.atTime z t) = setTime (b.astern z) t := b.back_run ..

theorem time_at (z t) : b.time (b.atTime z t) = t :=
  congrFun (b.back_at _ _) 3

theorem at_at (z s t) : b.atTime (b.atTime z s) t = b.atTime z t := by
  rw [atTime,b.back_at]; rfl

theorem now (z) : b.atTime z (b.time z) = z := by rw [atTime,time,set_self,run_back]

variable {b}

theorem Lineup.run (h : b.Lineup a) (v) : b.On (b.run v a) := by
  change b.Lineup (b.astern _); rw [b.back_run]; exact h

theorem On.atTime (h : b.On z) (k : t ∈ slot) : b.On (b.atTime z t) :=
  (h.lineup.set k).run _

theorem On.bound (h : b.On z) : mer z.2 ≤ 2.8 := by
  simpa only [b.apply_back] using (b.ray z.1 h.line).bound

theorem On.small (h : b.On z) : mer z.2 ≤ 3 := by kbnd [h.bound]

theorem On.fits (h : b.On z) : mer z.2 ≤ 3.6 := by kbnd [h.bound]

open Filter

theorem open_pair {x i j : K} (h : x ∈ Set.Ioo i j) :
    ∀ᶠ y in nhdsZ x, y ∈ Set.Ioo i j := by
  have d := sub_pos.mpr h.1
  have e := sub_pos.mpr h.2
  obtain ⟨p,u⟩ := exists_low d.ne'
  obtain ⟨q,v⟩ := exists_low e.ne'
  filter_upwards [eventually_high_nhdsZ p,eventually_high_nhdsZ q] with y l r
  have k := l.abs_lt u; have s := r.abs_lt v
  rw [abs_of_pos d, abs_lt] at k
  rw [abs_of_pos e, abs_lt] at s
  exact ⟨by karith [k.1], by karith [s.2]⟩

theorem astern_at (b : Tower) (z) : HolAt b.astern z :=
  ⟨_, b.law.path.back.hol _⟩

theorem Lineup.move (h : b.Lineup a) {a' : K4} (k : High εVal (a'-a)) : b.Lineup a' where
  inner i := (h.inner i).move (by
    rw [← sub_div]
    zprice [show High εVal (a' 2 - a 2) from k.apply _,b.l_exact])
  outer i x d := h.outer i x (by
    have p : High εVal (a' 2 - a 2) := k.apply _
    simpa using d.add p)
  time := slot_move h.time ((k.apply _).mono (by zprice []))

theorem On.near [ArcTheory] (h : b.On z) : ∀ᶠ u in nhdsZ z, b.On u := by
  filter_upwards [(b.astern_at z).contAtZ.tendsto.eventually (eventually_high_nhdsZ εVal)]
    with _ d
  exact h.lineup.move d

/-! ## Inserting the core -/

structure Emerald (b : Tower) (z : Here) : Prop where
  core : Core (b.Z z.2)
  on : b.On z

/-- Predicted longitudinal position, in ring units. -/
def lead (b : Tower) (z) := b.m.speed * (b.time z / b.l)

/-- Impact in ring units. -/
def aim (b : Tower) (z) := b.astern z 2 / b.l

private theorem core_bounds (h : Core (b.Z U)) : b.X U ^ 2 + b.Y U ^ 2 < 1.4 ^ 2 := by
  rcases h with ⟨_,e,k⟩
  rw [← b.pyth]
  exact (e.lt (.real _) k).trans_eq (by norm_num [map_ofNat])

theorem core_x (h : Core (b.Z U)) : |b.X U| < 1.4 := by
  rw [← sq_lt_sq₀ (abs_nonneg _) (by kbnd []), sq_abs]
  karith [core_bounds h, sq_nonneg (b.Y U)]

theorem core_y (h : Core (b.Z U)) : |b.Y U| < 1.4 := by
  rw [← sq_lt_sq₀ (abs_nonneg _) (by kbnd []), sq_abs]
  karith [core_bounds h, sq_nonneg (b.X U)]

theorem core_two (h : Core (b.Z U)) : Price εVal (U 2) := by
  rw [← b.x_mer U, X, ← b.c.a_mer]
  zprice [show Price 0 (b.c.mer U) from h.price, b.c.aPrice, b.c.ringSize]

theorem core_three (h : Core (b.Z U)) : Price εVal (U 3) := by
  rw [← b.y_mer U, Y, ← b.c.b_mer]
  zprice [show Price 0 (b.c.mer U) from h.price, b.c.bPrice, b.c.ringSize]

theorem core_mer (h : Core (b.Z U)) : mer U < 1.4*b.l := by
  rw [← sq_lt_sq₀ (show 0 ≤ mer U from K.sqrt_nonneg _) (mul_nonneg (by kbnd []) b.pos.le),
    b.polar U, b.pyth, mul_comm 1.4, mul_pow]
  exact mul_lt_mul_of_pos_left (core_bounds h) (pow_pos b.pos _)

theorem radius_sq (y : K) : Bow.radius y ^ 2 = 1000 ^ 2 + y ^ 2 :=
  K.sq_sqrt (by positivity)

theorem radius_min (y : K) : 1000 ≤ Bow.radius y := by
  rw [← sq_le_sq₀ (by kbnd []) (show 0 ≤ Bow.radius y from K.sqrt_nonneg _), radius_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem radius_low (y : K) : Low 0 (Bow.radius y) := by
  exact (show Low 0 (1 : K) by zprice []).of_abs_le (by kbnd [radius_min y])

theorem speed_exact (b : Tower) : ExactPrice 0 b.m.speed := by
  change ExactPrice _ (K.sqrt (1-b.m.b^2))
  rw [← b.pitch]; exact b.c.mprice

private theorem flat_impact (h : Core (b.Z U)) :
    High εVal (b.m.flatBack U 2 - U 3) := by
  have l : Low 0 (1000 + U 2) := by zprice [core_two h]
  change High _ (1000 * U 3 / (1000 + U 2) - U 3)
  rw [div_sub' l.ne_zero]
  rw [show 1000 * U 3 - (1000 + U 2) * U 3 = -(U 2 * U 3) by karith []]
  zprice [l, core_two h, core_three h]

private theorem flat_y (h : Core (b.Z U)) :
    High 0 (b.m.flatBack U 2 / b.l - b.Y U) := by
  rw [b.ypos, ← sub_div]
  zprice [flat_impact h,b.l_exact]

private theorem flat_time (h : Core (b.Z U)) :
    Price εVal (b.m.flatBack U 3) := by
  change Price _ (U 2 * Bow.radius (b.m.flatBack U 2) / (b.m.speed * 1000))
  zprice [b.speed_exact, radius_sq (b.m.flatBack U 2), core_two h, core_three h, flat_impact h]

variable [GenericAPI.SizeTheory]

theorem price_log {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {n : ℕ} {x : A} (h : Cart.size x ≤ b.ε^n) : Price (n * εVal) x :=
  Cart.price_size.mp ((b.ε_price.pow n).of_le (Cart.size_nonneg _) h)

theorem back_close (l : b.Line (b.astern z)) (i) :
    High εVal (b.astern z i - b.m.flatBack z.2 i) := by
  have p := price_log ((b.slice _).near_back l)
  exact (p.apply i).high (by norm_num; zprice [])

theorem time_price (h : Core (b.Z z.2)) (l : b.Line (b.astern z)) :
    Price εVal (b.time z) := by
  unfold time; zprice [flat_time h, back_close l 3]

theorem aim_close (h : Core (b.Z z.2)) (l : b.Line (b.astern z)) :
    High 0 (b.aim z - b.Y z.2) := by
  rw [aim, b.ypos, ← sub_div]
  have k := (back_close l 2).add (flat_impact h)
  rw [sub_add_sub_cancel] at k
  zprice [k,b.l_exact]

namespace Emerald

variable (h : b.Emerald z)
include h

theorem aim_close : High 0 (b.aim z - b.Y z.2) := Tower.aim_close h.core h.on.line

theorem inner : b.m.inner = true := by
  by_contra! e
  have k : b.aim z < -1.63 :=
    (div_lt_iff₀ b.pos).mpr (by karith [(h.on.lineup.outer (by simpa using e)).range.1])
  karith [k, abs_le.mp (Boat.dust h.aim_close), abs_lt.mp (core_y h.core)]

theorem slim : Slim (b.Y z.2) :=
  (h.on.lineup.inner h.inner).move (by simpa [aim] using h.aim_close.neg)

theorem strip : b.Z z.2 ∈ b.c.Strip := by
  refine ⟨h.core, ?_⟩
  obtain ⟨r,s,t⟩ := h.slim
  exact ⟨_, (b.c.b_mer z.2).symm ▸ (show Shadows (b.c.y _) r from s), t.trans (by norm_num)⟩

theorem time_price : Price εVal (b.time z) := Tower.time_price h.core h.on.line

end Emerald

theorem emerald_of (i : b.m.inner = true) (h : Core (b.Z z.2)) (y : Slim (b.Y z.2)) :
    b.Emerald z := by
  have scene : b.m.Scene z.2 := by
    refine ⟨?_, by karith [core_mer h, show b.l ≤ 0.001 from b.ready.radius]⟩
    rw [Mount.Band, ite_eq_left i]
    have k := (y.move (flat_y h)).lt
    change |_| ≤ _ * b.l
    rw [abs_div, abs_of_pos b.pos] at k
    exact (div_le_iff₀ b.pos).mp (by kbnd [k])
  have l : b.Line (b.astern z) := (b.slice _).scene scene
  have t : High 0 (b.time z) := by zprice [time_price h l]
  exact ⟨h, fun _ => y.move (aim_close h l), by simp [i],
    slot_of (show |b.time z| ≤ _ by kbnd [Boat.dust t])⟩

omit [GenericAPI.SizeTheory] in
theorem y_close (d : High 0 (b.Z U' - b.Z U)) : High 0 (b.Y U' - b.Y U) := by
  have e : ∀ U, b.c.b ⬝ᵥ b.Z U = b.Y U := b.c.b_mer
  rw [← e, ← e, ← dotProduct_sub]
  zprice [d,b.c.bPrice]

theorem Emerald.move (h : b.Emerald z) (d : High 0 (b.Z z'.2 - b.Z z.2)) :
    b.Emerald z' :=
  emerald_of h.inner (h.core.move d) (h.slim.move (y_close d))

/-! ## Following rays through the core -/

theorem On.near_flat (h : b.On z) :
    Price (100*εVal) (z.2 - b.m.flat (b.astern z)) := by
  have k := price_log (b.ray z.1 h.line).near
  rw [b.apply_back] at k
  exact_mod_cast k

omit [GenericAPI.SizeTheory] in
section

structure Short (b : Tower) (z : Here) : Prop where
  on : b.On z
  inner : b.m.inner = true
  time_price : Price εVal (b.time z)

variable (h : b.Short z)
include h

theorem Short.slim : Slim (b.aim z) := h.on.lineup.inner h.inner

theorem Short.lead_price : Price 0 (b.lead z) := by
  unfold lead; zprice [h.time_price, b.l_exact, b.speed_exact]

theorem Short.aim_price : Price 0 (b.aim z) :=
  let ⟨_,p,_⟩ := h.slim
  p.price

theorem Short.impact_price : Price εVal (b.astern z 2) := by
  zprice [show Price 0 (b.astern z 2 / b.l) from h.aim_price, b.l_exact]

omit h in
theorem vel_initial {a : K4} (p : Price εVal (a 2)) :
    Price εVal (b.m.vel a 2 - b.m.speed) ∧ Price εVal (b.m.vel a 3) := by
  change Price _ (b.m.speed * 1000 / Bow.radius _ - _) ∧ Price _ (_ * _ / Bow.radius _)
  let r := Bow.radius (a 2)
  have lo : Low 0 (1000 + r) :=
    (show Low 0 (1:K) by zprice []).of_abs_le (by kbnd [show 1000 ≤ r from radius_min _])
  have low : Low 0 r := radius_low _
  have e : (1000 + r) * (1000 - r) = -(a 2 ^ 2) := by unfold r; karith [radius_sq (a 2)]
  have m : Price εVal (1000 - r) := by zprice [p,e,lo]
  constructor
  · rw [div_sub' low.ne_zero, mul_comm r, ← mul_sub]
    zprice [b.speed_exact,m,low]
  · zprice [b.speed_exact,p,radius_low (a 2)]

end

namespace Short
variable (h : b.Short z)
include h

theorem x : High 0 (b.X z.2 - b.lead z) := by
  have n : Price (100*εVal) (z.2 2 - (0 + b.time z * b.m.vel (b.astern z) 2)) :=
    h.on.near_flat.apply 2
  unfold lead X Chart.x
  rw [b.radius, ← mul_div_assoc, ← sub_div, show
    z.2 2 - b.m.speed * b.time z =
      z.2 2 - (0 + b.time z * b.m.vel (b.astern z) 2) +
      b.time z * (b.m.vel (b.astern z) 2 - b.m.speed) by karith []]
  zprice [n,h.time_price,b.l_exact,(vel_initial (b := b) h.impact_price).1]

theorem y : High 0 (b.Y z.2 - b.aim z) := by
  have n : Price (100*εVal)
      (z.2 3 - (b.astern z 2 + b.time z * b.m.vel (b.astern z) 3)) :=
    h.on.near_flat.apply 3
  rw [b.ypos, aim, ← sub_div, show
    z.2 3 - b.astern z 2 =
      z.2 3 - (b.astern z 2 + b.time z * b.m.vel (b.astern z) 3) +
      b.time z * b.m.vel (b.astern z) 3 by karith []]
  zprice [n,h.time_price,b.l_exact,(vel_initial (b := b) h.impact_price).2]

theorem sq_close :
    High 0 (b.Z z.2 ⬝ᵥ b.Z z.2 - (b.lead z ^ 2 + b.aim z ^ 2)) := by
  rw [b.pyth, add_sub_add_comm, sq_sub_sq, sq_sub_sq]
  have px : Price 0 (b.X z.2) := by zprice [h.x,h.lead_price]
  have py : Price 0 (b.Y z.2) := by zprice [h.y,h.aim_price]
  zprice [h.x,h.y,h.lead_price,h.aim_price,px,py]

end Short

theorem Emerald.short (h : b.Emerald z) : b.Short z :=
  ⟨h.on,h.inner,h.time_price⟩

omit [GenericAPI.SizeTheory] in
section

private def Inside (x : K) : Prop := ∃ r, Shadows x r ∧ r < (7 / 5) ^ 2

private theorem Inside.move (h : Inside s) (d : High 0 (t-s)) : Inside t := by
  obtain ⟨_,p,q⟩ := h
  exact ⟨_,by simpa using d.shadows.add p,q⟩

private theorem Inside.mono (h : Inside s) (k : t ≤ s) (pos : 0 ≤ t) : Inside t := by
  obtain ⟨_,p,q⟩ := h
  obtain ⟨_,r⟩ := p.limited.of_le pos k
  exact ⟨_,r,(r.le p k).trans_lt q⟩

private theorem inside_num : Inside 1.95 :=
  ⟨_, (show K.real 1.95 = 1.95 by norm_num [map_ofNat]) ▸ Shadows.real _, by norm_num⟩

end

private theorem Short.emerald (h : b.Short z)
    (e : Inside (b.lead z ^ 2 + b.aim z ^ 2)) : b.Emerald z :=
  ⟨e.move h.sq_close,h.on⟩

omit [GenericAPI.SizeTheory] in
section

theorem abs_between (t : K) {x y : K} (h : t ∈ Set.uIcc x y) :
    |t| ≤ |x| ∨ |t| ≤ |y| := by
  rcases le_total t 0 with n|n
  · rw [abs_of_nonpos n]
    exact (Set.mem_uIcc.mp h).imp
      (fun p => (neg_le_neg p.1).trans (neg_le_abs _))
      (fun p => (neg_le_neg p.1).trans (neg_le_abs _))
  · rw [abs_of_nonneg n]
    exact (Set.mem_uIcc.mp h).symm.imp
      (fun p => p.2.trans (le_abs_self _))
      (fun p => p.2.trans (le_abs_self _))

theorem abs_before {t x : K} (h : t ∈ Set.uIcc 0 x) : |t| ≤ |x| :=
  (abs_between _ h).elim (fun k => k.trans (by rw [abs_zero]; exact abs_nonneg _)) id

theorem aim_at (b : Tower) (z t) : b.aim (b.atTime z t) = b.aim z := by
  rw [aim,b.back_at]; rfl

end

theorem Emerald.shrink (h : b.Emerald z) (k : |t| ≤ |b.time z|) :
    b.Emerald (b.atTime z t) := by
  have s : b.Short (b.atTime z t) :=
    ⟨h.on.atTime (slot_shrink h.on.time k), h.inner,
      by rw [b.time_at]; exact h.time_price.of_abs_le k⟩
  have a : Inside (b.lead z ^ 2 + b.aim z ^ 2) :=
    Inside.move h.core (by simpa using h.short.sq_close.neg)
  apply s.emerald
  rw [b.aim_at]
  apply a.mono _ (by positivity)
  unfold lead
  rw [b.time_at, mul_pow, mul_pow, div_pow, div_pow]
  gcongr 3
  exact sq_le_sq.mpr k

theorem Emerald.before (h : b.Emerald z) (k : t ∈ Set.uIcc 0 (b.time z)) :
    b.Emerald (b.atTime z t) := h.shrink (abs_before k)

theorem On.emerald (h : b.On z) (i : b.m.inner = true) (k : |b.time z| ≤ 1.28*b.l) :
    b.Emerald z := by
  have s : b.Short z := by
    have p : Price εVal (1.28*b.l) := by zprice [b.l_exact]
    exact ⟨h,i,p.of_abs_le (k.trans (le_abs_self _))⟩
  apply s.emerald
  apply inside_num.mono _ (by positivity)
  have q : |b.time z / b.l| ≤ 1.28 := by
    rwa [abs_div, abs_of_pos b.pos, div_le_iff₀ b.pos]
  unfold lead; kbnd [q,b.speed.1,b.speed.2,s.slim.lt]

theorem On.at_core (h : b.On z) (i : b.m.inner = true) (k : |t| ≤ 1.28*b.l) :
    b.Emerald (b.atTime z t) :=
  (h.atTime (short_start k)).emerald i
    (by rwa [b.time_at])

theorem Emerald.interval (h : b.Emerald z) (s₀ : |s| ≤ 1.28*b.l)
    (k : t ∈ Set.uIcc s (b.time z)) : b.Emerald (b.atTime z t) :=
  (abs_between _ k).elim (fun p => h.on.at_core h.inner (p.trans s₀)) h.shrink

/-! ## The exterior -/

/-- Stop in the overlap if inner (independent of spectator phases
once we fix the ray label). Outer pencils use launch itself. -/
def stop (b : Tower) (t : K) : K :=
  if b.m.inner then if t < 0 then -(1.28*b.l) else 1.28*b.l else 0

def Out (b : Tower) (t : K) := b.m.inner = true → 1.28*b.l ≤ |t|

theorem On.outside (h : b.On z) (n : ¬ Core (b.Z z.2)) : b.Out (b.time z) :=
  fun i => le_of_not_gt fun k => n (h.emerald i k.le).core

omit [GenericAPI.SizeTheory] in
section

theorem stop_size (b : Tower) (t) : |b.stop t| ≤ 1.28*b.l := by
  rw [abs_le]
  unfold stop; split_ifs <;> constructor <;> karith [b.pos]

theorem Out.stop_mem (h : b.Out t) : b.stop t ∈ Set.uIcc 0 t := by
  unfold stop
  split
  next i =>
    have e := h i
    rw [Set.mem_uIcc]
    split
    next n =>
      rw [abs_of_neg n] at e
      right; constructor <;> karith [b.pos,e]
    next n =>
      rw [abs_of_nonneg (not_lt.mp n)] at e
      exact Or.inl ⟨by karith [b.pos],e⟩
  · exact Set.left_mem_uIcc

theorem interval_split {a b c d : K} (h : b ∈ Set.uIcc a d) (k : c ∈ Set.uIcc b d) :
    b ∈ Set.uIcc a c := by
  rcases Set.mem_uIcc.mp h with ⟨e,u⟩|⟨u,e⟩
  · rw [Set.uIcc_of_le u] at k; exact Set.mem_uIcc.mpr (.inl ⟨e,k.1⟩)
  · rw [Set.uIcc_of_ge u] at k; exact Set.mem_uIcc.mpr (.inr ⟨k.2,e⟩)

theorem Out.child (h : b.Out t) (k : s ∈ Set.uIcc (b.stop t) t) : b.Out s := by
  intro i
  apply le_trans (b := |b.stop t|) _ (abs_before ?_)
  · rw [stop, ite_eq_left i]
    split <;> simp only [abs_neg, le_abs_self]
  · exact interval_split h.stop_mem k

theorem On.before (h : b.On z) (k : t ∈ Set.uIcc 0 (b.time z)) : b.On (b.atTime z t) :=
  h.atTime (slot_shrink h.time (abs_before k))

theorem no_ring (h : 1.25*b.l ≤ mer U) : ¬ Luma.Ring (b.Z U) := by
  intro r
  have q := pow_le_pow_left₀ (by karith [b.pos]) h 2
  rw [mul_comm, mul_pow,b.polar] at q
  have k := (le_of_mul_le_mul_left q (pow_pos b.pos _))
  have n := (Shadows.real (1.25^2)).le r.shadows_dot
    ((show K.real (1.25^2) = 1.25^2 by norm_num [map_ofNat]).le.trans k)
  norm_num at n

end

theorem Out.far (out : b.Out (b.time z)) (h : b.On z) : 1.26*b.l ≤ mer z.2 := by
  by_contra! n
  have k := pow_le_pow_left₀ (show 0 ≤ mer z.2 from K.sqrt_nonneg _) n.le 2
  rw [b.polar, mul_comm 1.26, mul_pow] at k
  have q := le_of_mul_le_mul_left k (pow_pos b.pos _)
  have e : b.Emerald z :=
    ⟨inside_num.mono (q.trans (by kbnd [])) (by rw [b.pyth]; positivity), h⟩
  have x : |b.X z.2| ≤ 1.26 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by kbnd []), sq_abs]
    rw [b.pyth] at q
    karith [q,sq_nonneg (b.Y z.2)]
  have y := abs_sub_abs_le_abs_sub (b.lead z) (b.X z.2)
  rw [abs_sub_comm] at y
  have t : 0.99 * 1.28 ≤ |b.lead z| := by
    rw [lead, abs_mul, abs_div, abs_of_pos b.pos]
    exact mul_le_mul (b.speed.1.trans (le_abs_self _))
      ((le_div_iff₀ b.pos).mpr (out e.inner)) (by kbnd []) (abs_nonneg _)
  karith [t,x,y,Boat.dust e.short.x]

theorem Out.soft (out : b.Out (b.time z)) (h : b.On z) : ¬ Luma.Ring (b.Z z.2) :=
  no_ring (by karith [out.far h,b.pos])

end Tower
end

/-!
## Matching through the ring

Prove that the optical solution given by the core solver agrees
in gradient with the warm pencil momentum in the core. We do this
directly at the level of characteristics and do not require any
identification with a gauge used to certify the warmth of the pencil.

The comparison solves an ODE along the ray. There is a hierarchy gain
in this ODE: the time is short (ring units), the coefficients have
price zero as we know good Hessian control, and exactness follows by
indefinite improvement.
-/

section

open ZoomCalc Luma Split Bow Duhamel
open scoped Matrix

variable [Request] [Design] [Block]

namespace Tower

variable {b : Tower} {U U' a : K4} {z z' : Here} {v v' : Param} {t s : K}

/-! ## Derivatives along a flow -/

open Filter

private theorem open_interval (s t x : K) (h : x ∈ Set.uIoo s t) :
    Set.uIcc s t ∈ nhdsZ x :=
  mem_of_superset (open_pair h) Set.Ioo_subset_Icc_self

section
variable [IntegrationTheory] {B S : Type} [AddCommGroup B]
  [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S] [AddCommGroup S]
  [Module ℝ S] [RepsCart B S]

private theorem has_solves {F : K → B → B} {y : K → B}
    (h : SolvesZ F y (Set.uIcc s t)) {x} (m : x ∈ Set.uIoo s t) :
    HasDifZ y x 1 (F x (y x)) := by
  have k := open_interval s t x m
  have a := hasDifZ_primitive h.lifts_rhs
    (Set.uIcc_subset_uIcc_left (Set.uIoo_subset_uIcc_self m)) (mem_nhdsZ.mp k)
  have b := a.add (.const (y s))
  rw [add_zero] at b
  apply b.congr
  filter_upwards [k] with _ z
  rw [← h.sub (Set.uIcc_subset_uIcc_left z), sub_add_cancel]

private theorem gain {p q : ℝ} {f g : K → K}
    (l : LiftsOn f (Set.uIcc s t)) (d : ∀ x ∈ Set.uIoo s t, HasDifZ f x 1 (g x))
    (h : Price q (t-s)) (b : ∀ x ∈ Set.uIoo s t, Price p (g x)) :
    Price (p+q) (f t - f s) := by
  rcases lt_trichotomy s t with k|e|k
  · rw [Set.uIoo_of_lt k] at d b
    obtain ⟨x,m,v⟩ := mean_valueZ k (by rwa [Set.uIcc_of_le k.le] at l) d
    exact v.symm ▸ (b x m).mul h
  · rw [e,sub_self]; exact .zero
  · rw [Set.uIoo_of_gt k] at d b
    obtain ⟨x,m,v⟩ := mean_valueZ k (by rwa [Set.uIcc_of_ge k.le] at l) d
    rw [← neg_sub, v, ← mul_neg, neg_sub]
    exact (b x m).mul h

end

/-! ## Along one line -/

variable (b)

def velocity (z : Here) := Bow.pd 3 (b.trail z.1) (b.astern z)
def mom (z : Here) := -(b.γ z.1 z.2 *ᵥ b.velocity z)
/-- Inverse metric in belt coordinates. -/
def W (v) (U) := (b.γ v U)⁻¹
def pair (z) := (z.2, b.mom z)

theorem pair_at (z t) :
    b.pair (b.atTime z t) =
      lifted (b.γ z.1) (b.trail z.1) (setTime (b.astern z) t) := by
  rw [pair,mom,velocity,b.back_at]; rfl

theorem has_run [ArcTheory] (z t) : HasDifZ (b.atTime z) t 1 (0,b.velocity (b.atTime z t)) := by
  rw [velocity,b.back_at]
  have h : HasDifZ (setTime (b.astern z)) t 1 (Pi.single 3 1) := by
    apply hasDifZ_pi_iff.mpr
    intro i; fin_cases i
    · exact .const _
    · exact .const _
    · exact .const _
    · exact HasDifZ.id
  exact (HasDifZ.const z.1).pair (h.comp (b.trail_at _ _))

variable {b}

theorem On.flow (h : b.On z) :
    FlowZ (fun _ => field (b.γ z.1))
      (fun s => b.pair (b.atTime z s)) (Set.uIcc 0 (b.time z)) := by
  simp_rw [b.pair_at]; exact (b.ray z.1 h.line).flow

theorem On.launch_eq (h : b.On z) :
    b.pair (b.atTime z 0) = (launch (b.astern z), b.m.momentum (b.γ z.1) (b.astern z)) := by
  rw [b.pair_at]; exact (b.ray z.1 h.line).launch_eq

theorem On.x₀ (h : b.On z) : b.X (b.atTime z 0).2 = 0 := by
  rw [show (b.atTime z 0).2 = _ from congrArg Prod.fst h.launch_eq]
  exact zero_div _

variable [GenericTheory]

private theorem On.medium (h : b.On z) : Medium b.w (disc b.w z.2) (b.γ z.1) := by
  have d {u} (m : u ∈ disc b.w z.2) : mer u ≤ 3.5 :=
    (Boat.mer_near (by kbnd [h.bound]) (disc_anti b.nonneg m)).trans (by kbnd [h.bound])
  refine
    { reg := {
        pad := fun _ k => disc_subset k
        lifts := b.law.warm.lifts.comp (f := fun x => (z.1,x))
          ((LiftsOn.const z.1).pair .id) (fun _ _ => trivial)
        hol := fun k => (b.law.warm.hol (d k) z.1).comp (f := fun x => (z.1,x))
          ((Hol.const z.1).pair .id)
          (fun _ n => ?_)
      }
      sound := ?_
      symm := fun k => b.law.warm.symm (d k) z.1 }
  · rw [disc_prod]; exact ⟨mem_disc_self,n⟩
  · intro x k
    have a := (b.law.warm.slice z.1).metric (d k)
    exact sound_of_near (a.trans ((b.tiny_pow (show 2 ≤ 5500 by decide)).trans (by karith [b.ready.radius])))

theorem On.low (h : b.On z) : Low 0 (b.γ z.1 z.2).det :=
  (h.medium.sound mem_disc_self).det.low

theorem On.metric_price (h : b.On z) : Price 0 (b.γ z.1 z.2) :=
  (h.medium.sound mem_disc_self).price

theorem On.W_price (h : b.On z) : Price 0 (b.W z.1 z.2) := by
  simpa only [W, mul_zero, add_zero, neg_zero] using h.metric_price.matrix_invZ h.low

theorem On.vel (h : b.On z) : -(b.W z.1 z.2 *ᵥ b.mom z) = b.velocity z := by
  rw [mom,W,Matrix.mulVec_neg,neg_neg,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ h.low.ne_zero.isUnit, Matrix.one_mulVec]

omit [GenericTheory] in
section

theorem On.null (h : b.On z) : b.mom z ⬝ᵥ b.velocity z = 0 := by
  rw [dotProduct_comm,mom,dotProduct_neg]
  have k := (b.ray z.1 h.line).dual 3
  rw [b.apply_back] at k
  rw [velocity,k,neg_neg]; rfl

/-! ## Solve the eikonal in the chamber -/

abbrev G (b : Tower) (p) := (couple b.γ p)⁻¹

def pt (z : Here) (q : KV 2) : Duhamel.Point := (Lamp.hue z.1,z.2,q)

theorem On.couple (h : b.On z) (q) : b.G (pt z q) = b.W z.1 z.2 := by
  unfold G Disk.couple W
  congr 1
  exact b.reel.rigid h.fits rfl _ _ (by simp [pt])

theorem Emerald.mem [GenericAPI.SizeTheory] (e : b.Emerald z) (q) :
    pt z q ∈ b.c.D false :=
  (Chart.D_free _).mpr e.strip

variable [Solver]

@[no_expose] def R (b : Tower) := (Solver.optic b.reel.metric).choose

theorem optic (b : Tower) : b.c.Optic b.G b.R := (Solver.optic b.reel.metric).choose_spec

def cov (b : Tower) (z : Here) := b.c.covector b.R (pt z 0)

def V (b : Tower) (z : Here) := b.c.V b.G b.R (pt z 0)

theorem On.V_def (h : b.On z) : b.V z = -(b.W z.1 z.2 *ᵥ b.cov z) := by
  rw [V, cov, Chart.V, h.couple]

def Hess (b : Tower) (z : Here) := Bow.jac (fun u => b.cov (z.1,u)) z.2

end

variable [Solver] [ArcTheory] [ElemTheory] [FourierTheory]

omit [Solver] [GenericTheory] [ElemTheory] [FourierTheory] in
theorem Emerald.near (h : b.Emerald z) : ∀ᶠ u in nhdsZ z, b.Emerald u := by
  have f : HolAt (fun z : Here => b.Z z.2) z :=
    ((((HolAt.id.snd.apply 2).div (.const _) b.cpos.ne').smul (.const _)).add
      (((HolAt.id.snd.apply 3).div (.const _) b.cpos.ne').smul (.const _)))
  filter_upwards [h.on.near, f.contAtZ.tendsto.eventually (eventually_high_nhdsZ 0)]
    with _ o d using ⟨h.core.move d,o⟩

def fixPt (v : Param) (q : KV 2) (u : K4) := pt (v,u) q

omit [Solver] [GenericTheory] [ElemTheory] [FourierTheory] [ArcTheory] in
section

theorem fix_at (v q u) : HolAt (fixPt v q) u := by
  unfold fixPt pt
  exact (HolAt.const (Lamp.hue v)).pair (HolAt.id.pair (.const q))

theorem has_fix (v q u w) : HasDifZ (fixPt v q) u w (0,w,0) :=
  (HasDifZ.const (Lamp.hue v)).pair (HasDifZ.id.pair (.const q))

end

namespace Emerald

variable (h : b.Emerald z)
include h

theorem cov_at : HolAt (fun u => b.cov (z.1,u)) z.2 :=
  holAt_pi_iff.mpr fun i =>
    ((b.optic.covector_field i).atPoint (h.mem 0)).comp
      (f := fixPt z.1 0) (fix_at ..)

theorem has_cov (w) :
    HasDifZ (fun u => b.cov (z.1,u)) z.2 w (b.Hess z *ᵥ w) :=
  Boat.tangent h.cov_at w

theorem cov_price : Price 0 (b.cov z) :=
  price_pi_iff.mpr fun i => (b.optic.covector_field i).price _ (h.mem 0)

theorem V_price : Price 0 (b.V z) :=
  price_pi_iff.mpr fun i => (b.optic.velocity b.reel.metric i).price _ (h.mem 0)

private theorem Hess_symm : (b.Hess z).IsSymm := by
  let f := b.c.phaseFn b.R ∘ fixPt z.1 0
  have t {u} (e : b.Emerald (z.1,u)) : HolAt (b.c.phaseFn b.R) (fixPt z.1 0 u) :=
    ⟨_, b.optic.phase_hol (e.mem 0)⟩
  have a : HolAt f z.2 := (t h).comp (fix_at ..)
  have eq : (fun u => b.cov (z.1,u)) =ᶠ[nhdsZ z.2] Bow.grad f := by
    filter_upwards [((HolAt.const z.1).pair HolAt.id).contAtZ.tendsto.eventually h.near]
      with u e
    ext i
    symm
    exact ((has_fix z.1 0 u (Pi.single i 1)).comp (t e)).difZ.trans
      ((b.optic.phase_dif (e.mem 0) _).difZ.trans (by rw [single_dotProduct,one_mul]; rfl))
  have j : b.Hess z = Bow.jac (Bow.grad f) z.2 := by
    ext i j
    exact congrFun (difZ_congr eq _) i
  rw [j]
  exact symmetric_hessian a

omit [Solver] [FourierTheory] in
private theorem fair_plain (i) : FairZ 0 z.2 (fun u => b.c.plain u i) := by
  have f j (k : Price εVal (z.2 j)) : FairZ 0 z.2 (fun u => u j) := by
    refine ⟨le_rfl, Hol.id.apply j, fun y hy => ?_⟩
    zprice [k, show High 0 (y j - z.2 j) from (mem_disc.mp hy).apply j]
  have x : FairZ 0 z.2 (fun u => u 2 + 1000) :=
    (f _ (core_two h.core)).add (.const₀ (by zprice []))
  have y := f _ (core_three h.core)
  have p : ExactPrice 0 (Chart.radius z.2) := Chart.radius_price (h.mem 0)
  have r : FairZ 0 z.2 Chart.radius :=
    (((x.pow 2).add (y.pow 2)).sqrt
      (show Low 0 _ from by rw [← Chart.radius_sq]; zprice [p])).mono (by simp)
  have m : FairZ 0 z.2 (fun _ => -b.c.m) := .const₀ b.c.mprice.price.neg
  fin_cases i
  · exact FairZ.one
  · exact FairZ.const₀ b.c.jprice.neg
  · exact (m.mul (x.div r p.low)).mono (by simp)
  · exact (m.mul (y.div r p.low)).mono (by simp)

theorem Hess_price : Price 0 (b.Hess z) := by
  rw [price_matrix_iff]
  intro i j
  let e : K4 := Pi.single j 1
  have a := ((h.cov_at.hasDifZ e).apply i)
  have x := ((h.fair_plain i).holAt.hasDifZ e)
  have r := (has_fix z.1 0 z.2 e).comp
    ((b.optic.first i).atPoint (h.mem 0))
  have eq : b.Hess z i j = Bow.pd j (fun u => b.c.plain u i) z.2 +
      Chart.grad (fun p => Chart.grad b.R p i) (pt z 0) j :=
    a.difZ.symm.trans (x.add r).difZ
  rw [eq]; apply Price.add
  · have p := ((h.fair_plain i).dif (Chart.single_price j)).bound _ mem_disc_self
    rwa [mul_zero, neg_zero] at p
  · exact ((b.optic.second i j).price _ (h.mem 0)).mono (by zprice [])

omit [ArcTheory] [ElemTheory] [FourierTheory] in
theorem null : b.cov z ⬝ᵥ b.V z = 0 := by
  rw [cov,V,Chart.V,dotProduct_neg,b.optic.null _ (h.mem 0),neg_zero]

private theorem vector_field :
    field (b.γ z.1) (z.2,b.cov z) = (b.V z,b.Hess z *ᵥ b.V z) := by
  have vel : (field (b.γ z.1) (z.2,b.cov z)).1 = b.V z := h.on.V_def.symm
  refine Prod.ext vel ?_
  have m := h.on.medium
  have en := m.reg_energy.atZ (x := (z.2,b.cov z)) ⟨mem_disc_self,trivial⟩
  ext i
  let e : K4 := Pi.single i 1
  have d := (HasDifZ.id.pair (h.has_cov e)).comp en
  rw [m.dif_energy mem_disc_self, vel, dot_vec h.Hess_symm] at d
  have d₀ := d.congr (g := fun _ => 0) (by
    filter_upwards [((HolAt.const z.1).pair HolAt.id).contAtZ.tendsto.eventually h.near]
      with u e
    change energy (b.γ z.1) (u,b.cov (z.1,u)) = 0
    have n := e.null
    rw [e.on.V_def,dotProduct_neg] at n
    exact div_eq_zero_iff.mpr (.inl n))
  have p := sub_eq_zero.mp (d₀.difZ.symm.trans (HasDifZ.const _).difZ)
  simpa [e] using p.symm

theorem V_high (i) : High 0 (b.V z i - b.c.aim i) :=
  ((b.optic.deflection b.reel.metric i).price _ (h.mem 0)).high (by zprice [])

omit [Solver] [ArcTheory] [ElemTheory] [FourierTheory] in
theorem vel_high : High 0 (b.velocity z - b.c.aim) := by
  have k : High 0 (b.velocity z - b.m.vel (b.astern z)) :=
    (price_log (b.ray z.1 h.on.line).near_vel).high (by norm_num; zprice [])
  have p := vel_initial (b := b) h.short.impact_price
  have aim : b.c.aim = ![1,b.m.b,b.m.speed,0] := by
    unfold Chart.aim Chart.m Mount.speed
    rw [b.pitch]
    ext i; fin_cases i <;> rfl
  have d : High 0 (b.m.vel (b.astern z) - b.c.aim) := by
    rw [aim, high_pi_iff]
    intro i; fin_cases i
    · change High 0 ((1:K) - 1); zprice []
    · change High 0 (b.m.b - b.m.b); zprice []
    · exact p.1.high (by zprice [])
    · change High 0 (b.m.vel _ 3 - 0); zprice [p.2]
  simpa using k.add d

omit [Solver] [ArcTheory] [ElemTheory] [FourierTheory] in
section

theorem vel_price : Price 0 (b.velocity z) := by
  have p : Price 0 b.c.aim := price_pi_iff.mpr b.c.aim_price
  zprice [p,h.vel_high]

theorem mom_price : Price 0 (b.mom z) := by
  unfold mom; zprice [h.on.metric_price,h.vel_price]

end

omit [ArcTheory] [ElemTheory] [FourierTheory] in
theorem launch_side (l : b.time z = 0) (i) (ne : i ≠ 2) : b.mom z i = b.cov z i := by
  have e := h.on.launch_eq
  rw [← l,b.now] at e
  have u : z.2 = launch (b.astern z) := congrArg Prod.fst e
  have p : b.mom z = _ := congrArg Prod.snd e
  have g : Chart.grad b.R (pt z 0) i = 0 := by
    let t := pt z 0
    refine (difZ_congr_line (g := fun _ : Point => 0) (y := t) (w := 0) ?_).trans
      (HasDifZ.const _).difZ
    filter_upwards [Chart.D_line (h.mem 0) (Chart.part i)] with s d
    apply b.optic.launch _ d
    change (z.2 2 + s * (Pi.single i 1 : K4) 2) / b.c.ℓ = 0
    rw [Pi.single_eq_of_ne ne.symm, mul_zero, add_zero,u]
    exact zero_div _
  change _ = b.c.plain z.2 i + Chart.grad b.R _ i
  rw [g,add_zero,p,u, Mount.momentum]
  simp only [Pi.add_apply,Pi.single_eq_of_ne ne,add_zero]
  have r (a) : Chart.radius (launch a) = Bow.radius (a 2) := by
    change K.sqrt ((0 + 1000)^2 + _) = _
    rw [zero_add]; rfl
  rw [Chart.plain,Chart.m,r,b.pitch]
  fin_cases i
  · rfl
  · rfl
  · exact False.elim (ne rfl)
  · exact (show ∀ x y r : K, -(x*y/r) = -x*(y/r) from
      fun x y r => by rw [neg_mul,mul_div_assoc]) _ _ _

theorem launch_match (l : b.time z = 0) : b.mom z = b.cov z := by
  have e : b.mom z ⬝ᵥ b.V z = b.cov z ⬝ᵥ b.velocity z := by
    have s : (b.W z.1 z.2).IsSymm := (h.on.medium.symm mem_disc_self).inv
    rw [h.on.V_def,← h.on.vel,dotProduct_neg,dotProduct_neg,dot_vec s,dotProduct_comm]
  have d : (b.mom z - b.cov z) ⬝ᵥ (b.velocity z + b.V z) = 0 := by
    rw [sub_dotProduct,dotProduct_add,dotProduct_add,h.on.null,h.null,e]
    abel
  ext i; by_cases k : i = 2
  · subst i
    rw [dotProduct,Finset.sum_eq_single 2] at d
    · apply sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_right_eq_zero ?_ d)
      have a := Boat.dust (h.vel_high.apply 2)
      rw [Pi.sub_apply] at a
      have m : b.c.aim 2 = b.m.speed := by change b.c.m = _; rw [Chart.m,b.pitch]; rfl
      rw [Pi.add_apply]
      exact ne_of_gt (by karith [abs_le.mp a,abs_le.mp (Boat.dust (h.V_high 2)),m,b.speed.1])
    · intro i _ n
      rw [Pi.sub_apply,h.launch_side l _ n,sub_self,zero_mul]
    · simp
  · exact h.launch_side l _ k

omit [ArcTheory] [ElemTheory] [FourierTheory] in
theorem δvel : b.velocity z - b.V z = -(b.W z.1 z.2 *ᵥ (b.mom z - b.cov z)) := by
  rw [h.on.V_def, ← h.on.vel, Matrix.mulVec_sub]; abel

end Emerald

/-- Derivative of momentum error on a ray. -/
def rhs (b : Tower) (z : Here) :=
  (field (b.γ z.1) (b.pair z)).2 - b.Hess z *ᵥ b.velocity z

namespace Emerald

variable (h : b.Emerald z)
include h

private theorem cost {p} (q : Price p (b.mom z - b.cov z)) : Price p (b.rhs z) := by
  have k : Price p (b.velocity z - b.V z) := by
    rw [h.δvel]; zprice [q,h.on.W_price]
  have e : Price p ((field (b.γ z.1) (b.pair z)).2 -
      (field (b.γ z.1) (z.2,b.cov z)).2) := by
    refine price_pi_iff.mpr fun i => ?_
    have m := h.on.medium
    rw [Pi.sub_apply,m.field_snd mem_disc_self,m.field_snd mem_disc_self,h.vector_field]
    rw [show (field (b.γ z.1) (b.pair z)).1 = b.velocity z from h.on.vel]
    dsimp only [pair]
    have eq (x y : K4) (M : Square K) : -(x ⬝ᵥ M *ᵥ x / 2) - -(y ⬝ᵥ M *ᵥ y / 2) =
        -(((x-y) ⬝ᵥ M *ᵥ x + y ⬝ᵥ M *ᵥ (x-y))/2) := by
      rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]; karith []
    rw [eq]
    zprice [k,h.V_price,h.vel_price,b.reel.deriv z.1 h.on.fits i]
  rw [h.vector_field] at e
  dsimp only at e
  have x : Price p (b.Hess z *ᵥ (b.velocity z - b.V z)) := by zprice [k,h.Hess_price]
  rw [Matrix.mulVec_sub] at x
  simpa only [sub_sub_sub_cancel_right,rhs] using e.sub x

variable [IntegrationTheory]

private theorem improve {p}
    (q : ∀ u, b.Emerald u → Price p (b.mom u - b.cov u)) :
    Price (p + εVal) (b.mom z - b.cov z) := by
  let f := fun t => b.atTime z t
  let I := Set.uIcc 0 (b.time z)
  refine price_pi_iff.mpr fun i => ?_
  have l : LiftsOn (fun t => b.cov (f t) i) I :=
    (b.optic.covector_field i).lift.comp
      (f := fun t => pt (f t) 0)
      ((LiftsOn.const (Lamp.hue z.1)).pair (h.on.flow.lifts.fst.pair (.const _)))
      (fun _ k => (h.before k).mem 0)
  have d t (m : t ∈ Set.uIoo 0 (b.time z)) :
      HasDifZ (fun t => b.mom (f t) i - b.cov (f t) i) t 1 (b.rhs (f t) i) := by
    have e := h.before (Set.uIoo_subset_uIcc_self m)
    have pm := (has_solves h.on.flow.toSolvesZ m).snd.apply i
    have pv := (b.has_run z t).snd.comp e.cov_at
    rw [(e.has_cov _).difZ] at pv
    exact pm.sub (pv.apply i)
  have r := gain ((h.on.flow.lifts.snd.apply i).sub l) d
    (by rw [sub_zero]; exact h.time_price)
    (fun _ n => let e := h.before (Set.uIoo_subset_uIcc_self n)
                (e.cost (q _ e)).apply i)
  have zero := (h.before Set.left_mem_uIcc).launch_match (b.time_at _ _)
  simpa only [Pi.sub_apply,f,pair,b.now,zero,sub_self,sub_zero] using r

theorem momentum : b.mom z = b.cov z := by
  by_contra n
  obtain ⟨p,l⟩ := exists_low (sub_ne_zero.mpr n)
  obtain ⟨j,e⟩ := exists_nat_gt (p / εVal)
  have g (i : ℕ) : Price (i * εVal) (b.mom z - b.cov z) := by
    clear n l
    induction i generalizing z with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact h.mom_price.sub h.cov_price
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact h.improve (fun _ k => ih k)
  exact l ((g j).high ((div_lt_iff₀ (show 0 < εVal by zprice [])).mp e))

theorem velocity_eq : b.velocity z = b.V z := by
  rw [← h.on.vel,h.momentum,h.on.V_def]

theorem ray_field (q : KV 2) :
    b.c.V b.G b.R (pt z q) = b.velocity z := by
  ext i
  rw [h.velocity_eq]
  exact ((b.optic.velocity b.reel.metric i).pure _ (h.mem q)) 0

end Emerald

end Tower
end

/-!
## Returning to the exterior

From matching velocities and core transport we capture position
labels of the rays themselves in the sharp class. In particular these
labels agree under arbitrary changes of spectator phases off the thin
ring in the core. Resume the ray at an overlap here to recover invariance
in the exterior as well.

-/

open ZoomCalc Luma Split Bow Duhamel
open scoped Matrix

variable [Request] [Design] [Block]

namespace Tower

variable {b : Tower} {U U' a : K4} {z z' : Here} {v v' : Param} {t s : K}

/-- Read a solution of the PDE on a curve whose tangent times k
is the PDE direction. -/
theorem solution_curve [ArcTheory] {u : Point → K} {g : K → Point} {v : Point}
    {k r : K} (h : HolAt u (g t))
    (d : HasDifZ u (g t) (k • v) r) (path : HasDifZ g t 1 v) :
    HasDifZ (fun s => k * u (g s)) t 1 r := by
  have e := d.difZ
  rw [h.difZ_dir_smul, smul_eq_mul] at e
  simpa only [zero_mul,zero_add,e] using (HasDifZ.const k).mul (path.comp h)

/-- Representation of a scalar field without memory. -/
def Filmed (b : Tower) (f : Fn) : Prop :=
  ∃ p g, b.c.Rich false p g ∧ b.c.Rigid false g ∧
    ∀ z, b.Emerald z → f z = g (pt z 0)

variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver]
  [IntegrationTheory]

private theorem film_primitive {f : Fn} {g : Point → K}
    (rg : b.c.Rich false 0 g) (rig : b.c.Rigid false g)
    (zero : ∀ z, b.Emerald z → f (b.atTime z 0) = 0)
    (lift : ∀ z, b.Emerald z → LiftsOn (fun s => f (b.atTime z s))
      (Set.uIcc 0 (b.time z)))
    (der : ∀ z s, b.Emerald (b.atTime z s) →
      HasDifZ (fun r => f (b.atTime z r)) s 1 (g (pt (b.atTime z s) 0))) :
    b.Filmed f := by
  have dc : b.c.Drift (Chart.straight false) (fun _ => 0) :=
    ⟨fun _ => by simp only [Chart.straight,sub_self]; exact .zero⟩
  obtain ⟨u,r,start,d,rigid⟩ :=
    Solver.transport b.reel.metric b.optic dc (rg.source _)
  refine ⟨_, _, (Chart.Rich.const b.c.scalePrice.price).mul r.toRich,
    (Chart.Rigid.const _).mul (rigid rig (fun _ => Chart.Rigid.const _)), fun z h => ?_⟩
  let path := fun s => pt (b.atTime z s) 0
  let D := Set.uIcc 0 (b.time z)
  have l : LiftsOn (fun s => u (path s)) D :=
    r.lift.comp
      (f := path)
      ((LiftsOn.const (Lamp.hue z.1)).pair (h.on.flow.lifts.fst.pair (.const 0)))
      (fun _ m => (h.before m).mem 0)
  have x := start rfl _ ((h.before Set.left_mem_uIcc).mem 0) h.on.x₀
  have eq : f (b.atTime z (b.time z)) - b.c.scale * u (path (b.time z)) =
      f (b.atTime z 0) - b.c.scale * u (path 0) := by
    apply eq_of_hasDifZ_zero ((lift z h).sub ((LiftsOn.const _).mul l))
    intro s k
    have hs := h.before (Set.uIoo_subset_uIcc_self k)
    have p : HasDifZ path s 1 (0,b.velocity (b.atTime z s),0) :=
      (HasDifZ.const (Lamp.hue z.1)).pair ((b.has_run z s).snd.pair (.const 0))
    have dy := d _ (hs.mem 0)
    rw [Chart.path,hs.ray_field] at dy
    have sol := solution_curve (k := b.c.scale) (g := path) (t := s)
      (r := g (pt (b.atTime z s) 0))
      (r.atPoint (hs.mem 0)) (by simpa [Chart.straight] using dy) p
    simpa only [sub_self] using (der z s hs).sub sol
  simpa only [path,zero z h,x,mul_zero,sub_zero,b.now,sub_eq_zero] using eq

theorem film_time (b : Tower) : b.Filmed b.time := by
  refine film_primitive (.const (c := 1) .one) (.const _)
    (fun _ _ => b.time_at ..) ?_ ?_
  · simp_rw [b.time_at]; exact fun _ _ => .id
  · simp_rw [b.time_at]; exact fun _ _ _ => HasDifZ.id

def drift (b : Tower) (z : Here) := z.2 - launch (b.astern z)

omit [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver]
  [IntegrationTheory] in
theorem drift_at (b : Tower) (z s i) :
    b.drift (b.atTime z s) i = (b.atTime z s).2 i - launch (b.astern z) i := by
  rw [drift,b.back_at]; rfl

theorem film_drift (b : Tower) (i) : b.Filmed (fun z => b.drift z i) := by
  have v := b.optic.velocity b.reel.metric i
  apply film_primitive v.toRich v.rigid
  · intro z h
    have l : (b.atTime z 0).2 = launch (b.astern z) := congrArg Prod.fst h.on.launch_eq
    rw [drift_at,l,sub_self]
  · simp_rw [drift_at]
    exact fun z h => (h.on.flow.lifts.fst.apply i).sub (.const _)
  · simp_rw [drift_at]
    intro z s h
    rw [h.ray_field]
    simpa only [sub_zero] using
      ((b.has_run z s).snd.apply i).sub (.const (launch (b.astern z) i))

theorem film_momentum (b : Tower) (i) :
    b.Filmed (fun z => b.mom z i) :=
  let p := b.optic.covector_field i
  ⟨_,_,p.toRich,p.rigid,fun _ h => congrFun h.momentum i⟩

omit [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] in
theorem Filmed.soft {f : Fn} (h : b.Filmed f) (e : b.Emerald z)
    (n : ¬ Luma.Ring (b.Z z.2)) (v) :
    f (v,z.2) = f z := by
  have s := e.move (z' := (v,z.2)) (by simp)
  obtain ⟨p,g,r,_,eq⟩ := h
  rw [eq _ e,eq _ s,r.still _ (e.mem 0),r.still _ (s.mem 0)]
  exact (r.soft _ ((b.c.state_region false _).mpr (e.mem 0)) n
    (b.ψ (v,z.2))).trans
      (r.soft _ ((b.c.state_region false _).mpr (e.mem 0)) n (b.ψ z)).symm

theorem Emerald.back (e : b.Emerald z)
    (n : ¬ Luma.Ring (b.Z z.2)) (v) :
    b.astern (v,z.2) = b.astern z := by
  have d : b.drift (v,z.2) = b.drift z :=
    funext fun i => (b.film_drift i).soft e n v
  have k : launch (b.astern (v,z.2)) = launch (b.astern z) := sub_right_inj.mp d
  ext i
  fin_cases i
  · exact congrFun k 0
  · exact congrFun k 1
  · exact congrFun k 3
  · exact b.film_time.soft e n v

/-! ## Resuming at the stop -/

open Filter

omit [GenericTheory] [Solver] [IntegrationTheory] [ElemTheory] [FourierTheory] in
section

theorem Z_at (b : Tower) (U) : HolAt b.Z U :=
  (((HolAt.id.apply 2).div (.const _) b.cpos.ne').smul (.const _)).add
    (((HolAt.id.apply 3).div (.const _) b.cpos.ne').smul (.const _))

theorem off_near (n : ¬ Luma.Ring (b.Z U)) :
    ∀ᶠ u in nhdsZ U, ¬ Luma.Ring (b.Z u) := by
  filter_upwards [(b.Z_at U).contAtZ.tendsto.eventually
    (eventually_high_nhdsZ (2*τVal))] with u d r
  exact n (r.move (by simpa using d.neg))

theorem On.field_soft (h : b.On z) (n : ¬ Luma.Ring (b.Z z.2)) (v v' p) :
    field (b.γ v) (z.2,p) = field (b.γ v') (z.2,p) := by
  have e : (ham (b.γ v) · p) =ᶠ[nhdsZ z.2] (ham (b.γ v') · p) := by
    filter_upwards [off_near n, eventually_high_nhdsZ 0] with u m d
    have r := Boat.mer_near (by kbnd [h.bound]) d
    unfold ham
    rw [b.reel.soft (r.trans (by kbnd [h.bound])) m v v']
  unfold field
  simp only
  rw [b.reel.soft h.fits n v v',
    show Bow.grad _ _ = Bow.grad _ _ from funext (fun _ => difZ_congr e _)]

end

private theorem pair_stop (h : b.On z) (k : b.On z')
    (e : b.astern z' = b.astern z) (out : b.Out (b.time z)) :
    let s := b.stop (b.time z)
    b.pair (b.atTime z' s) = b.pair (b.atTime z s) := by
  intro s
  have t : s ∈ Set.uIcc 0 (b.time z) := out.stop_mem
  have o : b.Out (b.time (b.atTime z s)) := by
    rw [b.time_at]; exact out.child Set.left_mem_uIcc
  have p := h.before t
  have n := o.soft p
  cases i : b.m.inner
  · have m := b.reel.soft p.fits n z'.1 z.1
    have w : s = 0 := ite_eq_right (by simp [i])
    have x : (b.atTime z s).2 = launch (b.astern z) := by
      rw [w]; exact congrArg Prod.fst h.launch_eq
    rw [x] at m
    rw [w,k.launch_eq,h.launch_eq,e,Mount.momentum,Mount.momentum,m]
  · have em := h.at_core i (b.stop_size (b.time z))
    have d := em.back n z'.1
    have x := b.run_back (z'.1,(b.atTime z s).2)
    rw [d,b.back_at,← e] at x
    change b.atTime z' s = _ at x
    rw [x]
    exact Prod.ext rfl (funext fun j => (b.film_momentum j).soft em n z'.1)

private theorem pair_out (h : b.On z) (k : b.On z')
    (e : b.astern z' = b.astern z) (out : b.Out (b.time z)) :
    b.pair z = b.pair z' := by
  have t : b.time z' = b.time z := congrFun e 3
  have sub := Set.uIcc_subset_uIcc_right out.stop_mem
  have fl := k.flow
  rw [t] at fl
  have sol : SolvesZ (fun _ => field (b.γ z'.1)) (fun s => b.pair (b.atTime z s))
      (Set.uIcc (b.stop (b.time z)) (b.time z)) := by
    refine (h.flow.toSolvesZ.mono sub).congr_field (fun s m => ?_)
    have o : b.Out (b.time (b.atTime z s)) := by rw [b.time_at]; exact out.child m
    have p := h.before (sub m)
    exact p.field_soft (o.soft p) ..
  have x := fl.unique sub sol (pair_stop h k e out).symm
  rwa [b.now,← t,b.now] at x

/-- Off the ring, labels are recovered unchanged in any spectator phases. -/
theorem On.back_soft (h : b.On z) (n : ¬ Luma.Ring (b.Z z.2)) (v) :
    b.astern (v,z.2) = b.astern z := by
  by_cases k : Core (b.Z z.2)
  · exact Emerald.back ⟨k,h⟩ n v
  have x := pair_out h (h.lineup.run v) (b.back_run ..) (h.outside k)
  have eq : z.2 = b.trail v (b.astern z) := congrArg Prod.fst x
  rw [eq]; exact b.left ..

/-! ## Stitching rays -/

/-- Agreement of core phases, only required on-ring. -/
structure Stitch (b : Tower) (z z' : Here) : Prop where
  mer : b.Z z.2 = b.Z z'.2
  phase : Luma.Ring (b.Z z.2) → b.ψ z = b.ψ z'

omit [GenericTheory] [Solver] [IntegrationTheory] [ElemTheory] [FourierTheory]
  [ArcTheory] in
section

theorem Stitch.self (b : Tower) (z) : b.Stitch z z := ⟨rfl,fun _ => rfl⟩

theorem Stitch.symm (e : b.Stitch z z') : b.Stitch z' z :=
  ⟨e.mer.symm, fun h => (e.phase (e.mer.symm ▸ h)).symm⟩

theorem Stitch.trans {z''} (e : b.Stitch z z') (f : b.Stitch z' z'') : b.Stitch z z'' :=
  ⟨e.mer.trans f.mer, fun h => (e.phase h).trans (f.phase (e.mer ▸ h))⟩

theorem z_shift (b : Tower) (U t s) : b.Z (U + shift t s) = b.Z U := by
  unfold Z Chart.mer Chart.x Chart.y
  simp [shift]

theorem of_Z (m : b.Z U = b.Z U') :
    U 2 = U' 2 ∧ U 3 = U' 3 := by
  unfold Z at m
  rw [← b.c.recover₂ U,← b.c.recover₂ U',← b.c.recover₃ U,← b.c.recover₃ U',m]
  exact ⟨rfl,rfl⟩

theorem Stitch.two (e : b.Stitch z z') : z.2 2 = z'.2 2 := (of_Z e.mer).1
theorem Stitch.three (e : b.Stitch z z') : z.2 3 = z'.2 3 := (of_Z e.mer).2

theorem Stitch.offset (e : b.Stitch z z') : ∃ t s, z'.2 - z.2 = shift t s := by
  refine ⟨(z'.2 - z.2) 0,(z'.2-z.2) 1,funext fun i => ?_⟩
  fin_cases i
  · rfl
  · rfl
  · exact sub_eq_zero.mpr e.two.symm
  · exact sub_eq_zero.mpr e.three.symm

theorem phase_add (b : Tower) (U V) :
    b.c.phase (U+V) = b.c.phase U + b.c.phase V := by
  simp only [Chart.phase,Pi.add_apply,add_smul]
  abel

theorem path_shift (b : Tower) (p : Lamp.hue v = Lamp.hue v' + b.c.phase (shift t s)) :
    Charting.Shift t s (b.path v) (b.path v') :=
  b.law.works.shift v b.law.warm b.cut v' t s (fun U m =>
    (b.reel.rigid (m.le.trans (by kbnd [])) (b.z_shift U t s).symm v v'
      (by rw [phase_add,p]; abel)).symm)

theorem row₂ (e : b.Stitch z z') : (z'.2 - z.2) 2 = 0 := sub_eq_zero.mpr e.two.symm

theorem row₃ (e : b.Stitch z z') : (z'.2 - z.2) 3 = 0 := sub_eq_zero.mpr e.three.symm

end

theorem Stitch.back (e : b.Stitch z z') (h : b.On z) :
    b.astern z' = b.astern z + (z'.2-z.2) := by
  obtain ⟨t,s,d⟩ := e.offset
  have u : z'.2 = z.2 + shift t s := by rw [← d]; abel
  have ex : ∃ v, Lamp.hue v = Lamp.hue z'.1 + b.c.phase (shift t s) ∧
      b.astern (v,z.2) = b.astern z := by
    by_cases n : Luma.Ring (b.Z z.2)
    · refine ⟨z.1, add_right_cancel (b := b.c.phase z.2) ?_, rfl⟩
      have p := e.phase n
      rw [ψ,ψ,u,phase_add] at p
      rw [p]
      abel
    · exact ⟨Lamp.addSeat 0 (Lamp.hue z'.1 + b.c.phase (shift t s)),by simp,h.back_soft n _⟩
  obtain ⟨v,p,m⟩ := ex
  rw [d,← m]
  change b.back z'.1 z'.2 = _
  rw [u]
  exact (b.path_shift p).back _

theorem Stitch.clock (e : b.Stitch z z') (h : b.On z) : b.time z' = b.time z := by
  rw [time,time,e.back h,Pi.add_apply,row₃ e,add_zero]

theorem Stitch.impact (e : b.Stitch z z') (h : b.On z) :
    b.astern z' 2 = b.astern z 2 := by
  rw [e.back h,Pi.add_apply,row₂ e,add_zero]

theorem Stitch.next (e : b.Stitch z z') (h : b.On z) : b.On z' :=
  ⟨fun i => by rw [e.impact h]; exact h.lineup.inner i,
    fun i => by rw [e.impact h]; exact h.lineup.outer i, show b.time z' ∈ slot by
      rw [e.clock h]; exact h.time⟩

/-- Matching persists at off-ring children. -/
theorem Stitch.child (e : b.Stitch z z') (h : b.On z)
    (p : b.On (b.atTime z t)) (n : ¬ Luma.Ring (b.Z (b.atTime z t).2)) :
    b.Stitch (b.atTime z t) (b.atTime z' t) ∧
      (b.atTime z' t).2 - (b.atTime z t).2 = z'.2-z.2 := by
  obtain ⟨r,s,d⟩ := e.offset
  let u := b.atTime z t
  let v : Here := (z'.1,u.2 + shift r s)
  have f : b.Stitch u v := ⟨(b.z_shift ..).symm, fun k => False.elim (n k)⟩
  have a : v.2 - u.2 = z'.2-z.2 := by rw [d]; exact add_sub_cancel_left ..
  have q := f.back p
  rw [a,b.back_at] at q
  have r : b.astern v = setTime (b.astern z') t := by
    rw [e.back h,q,d]
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact add_zero _
  have k : b.atTime z' t = v := by rw [atTime,← r]; exact b.run_back v
  rw [k]; exact ⟨f,a⟩

end Tower

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty
