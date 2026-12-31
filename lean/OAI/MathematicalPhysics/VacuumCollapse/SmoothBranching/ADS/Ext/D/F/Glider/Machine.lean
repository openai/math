module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderRescue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory

/-!
# Two-clock sidebands of a pocket line; solution of glider slots

A skew two-periodic time cell carries the inherited clock and the slow
angle. Here is Fourier bookkeeping for this cell.

* Coefficient transform `coef` and synthesis `sumTime`.
* Uniform holomorphy detected by support at the *sharp dual width*.
  No loss of width due to the lattice spacing.
* On lines through a stop: the `Reel` package in physical and
  frequency space.
* Combining a line with a scalar waveform on the slow angle (`Pairing`).

Do the pocket solve at each two-clock sideband, with a correction
factor to move from the original glider carrier to the shifted one.
Assemble and prove the paired solver laws. The response is by a
single linear operator (`machine`), also with a mode for making
the residual density.

Lifting families: glue over a detectable cover of the spectral
indices. Use that if both incoming line and scalar vanish in a
sector, linearity suffices and the pitch can be arbitrarily bad.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped XPay ZoomCalc.ZMove

/-! ## Sidebands of a pocket line -/

section
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open Set Classical

section
namespace Time

variable (c : Chance)

local notation "τ" => (2 * K.pi)
local notation "μ" => c.y.time.slow
local notation "s" => c.y.time.inherited
local notation "η" => c.η

/-- Clocked coordinates. -/
def dial (p : Pair) : Pair :=
  (s * p.1 / τ, c.slowAngle p / τ)

/-- Convert from clock coordinates. -/
def wind (p : Pair) : Pair :=
  let t := τ / s * p.1
  (t, τ * p.2 - μ * t)

def sideband (n : Pair) : K := s * n.1 + μ * n.2

def Plays (n : Pair) : Prop :=
  Price (-η) (sideband c n) ∧ Price (-η) n.2

variable {V S : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Module KC V]

def coef (f : Pair → V) : Pair → V :=
  fourierCoeffZ (f ∘ wind c)

def sumTime (g : Pair → V) (p : Pair) : V :=
  synthZ g (dial c p)

section
variable [Reps V S]

structure Clocked (f : Pair → V) : Prop extends UniformZ η f where
  deck {p} : c.Loop p → ∀ q, f (q + p) = f q

structure Sheet (g : Pair → V) : Prop where
  lift : LiftsOn g gridZ.set
  data {n} : CartInt n → g n ≠ 0 → Plays c n

end

variable {c}
local notation "B" => c.y.pos

omit [Request] [Design] [Forecast] in
lemma tau_price : ExactPrice 0 (2 * K.pi) := by
  simpa only [K.pi, map_mul, map_ofNat] using ExactPrice.real (show (2 * Real.pi) ≠ 0 from by positivity)

section Dial
variable (h : c.Valid)
include h

lemma speed_pos : 0 < s := h.time.choose_spec.inherited_pos

lemma slow_price : Price 0 μ := h.time.choose_spec.slow_price.mono (by xpay B [])

lemma dial_wind (p : Pair) : dial c (wind c p) = p := by
  simp only [dial, wind, Chance.slowAngle, sub_add_cancel]
  have n := (speed_pos h).ne'
  have m := K.pi_pos.ne'
  ext <;> dsimp <;> field_simp

lemma wind_dial (p : Pair) : wind c (dial c p) = p := by
  have n := (speed_pos h).ne'
  have m := K.pi_pos.ne'
  ext <;> simp only [dial, wind, Chance.slowAngle] <;> field_simp

  rw [add_sub_cancel_right]

end Dial

lemma dial_add (p q : Pair) : dial c (p + q) = dial c p + dial c q := by
  ext <;> simp only [dial, Chance.slowAngle, Prod.fst_add, Prod.snd_add] <;> ring

lemma wind_add (p q : Pair) : wind c (p + q) = wind c p + wind c q := by
  ext <;> simp only [wind, Prod.fst_add, Prod.snd_add] <;> ring

lemma wind_smul (t : K) (p : Pair) : wind c (t • p) = t • wind c p := by
  ext <;> simp only [wind, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma dial_loop (p : Pair) : CartInt (dial c p) ↔ c.Loop p := by
  rw [cartInt_prod, cartInt_k, cartInt_k]
  exact ⟨fun e => ⟨e.1, e.2⟩, fun e => ⟨e.fast, e.slow⟩⟩

lemma lift_dial : Lifts (dial c) := by
  unfold dial Chance.slowAngle
  zmove

lemma lift_wind : Lifts (wind c) := by
  unfold wind
  zmove

lemma dial_dual (n p : Pair) :
    pairZ n (dial c p) = (sideband c n * p.1 + n.2 * p.2) / τ := by
  simp only [pairZ_prod, pairZ_k, dial, Chance.slowAngle, sideband]
  ring

lemma plays_iff (n : Pair) :
    Plays c n ↔ ∀ p, Price η p → Price 0 (pairZ n (dial c p)) := by
  simp only [dial_dual, div_eq_inv_mul, Planted.scale_iff tau_price.inv, neg_zero, sub_zero]
  constructor
  · exact fun g p e => by simpa using (g.1.mul e.fst).add (g.2.mul e.snd)
  · intro g
    have one := Price.mon η
    have z : Price η (0 : K) := .zero
    have v (x : K) (e : Price 0 (x * mon η)) : Price (-η) x := by
      rwa [mul_comm, Planted.scale_iff (ExactPrice.mon _), zero_sub] at e
    refine ⟨v _ ?_, v _ ?_⟩
    · simpa using g _ (one.pair z)
    · simpa using g _ (z.pair one)

abbrev fee (c : Chance) := c.ω * 1e-10

lemma Plays.price (h : c.Valid) {n} (g : Plays c n) : Price (-fee c) n := by
  have t := h.time.choose_spec
  have u := (slow_price h).mul g.2
  rw [zero_add] at u
  have r := g.1.sub u
  rw [sideband, add_sub_cancel_right] at r
  have v := r.div t.inherited_low
  rw [mul_div_cancel_left₀ _ (speed_pos h).ne'] at v
  exact (v.mono (by xpay B [])).pair (g.2.mono (by xpay B []))

section Fourier

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Reps V S] {f g : Pair → V} (h : c.Valid)

omit [AddCommGroup V] [Module K V] [Prices V] [Cart V] [Module KC V] in
lemma Clocked.spin (e : Clocked c f) : Lifts (f ∘ wind c) := lift_wind.post e.lifts

include h

omit [AddCommGroup V] [Module K V] [Prices V] [Cart V] [Module KC V] in
lemma Clocked.loop (e : Clocked c f) : PeriodicZ (f ∘ wind c) := by
  intro x y m
  simp only [Function.comp_apply, wind_add]
  exact e.deck ((dial_loop _).mp (by rwa [dial_wind h])) _

omit [Module K V] [Prices V] [Arcs V] [Cart V] [Module KC V] in
lemma Sheet.grid (e : Sheet c g) : GridSupportZ g :=
  ⟨_, fun _ m n => (e.data m n).price h⟩

variable [IsScalarTower K KC V] [AddCommGroup S] [Module ℝ S] [RepsCart V S] [FourierTheory]

lemma Clocked.sheet (e : Clocked c f) : Sheet c (coef c f) where
  lift := (lifts_fourierCoeffZ e.spin).mono (subset_univ _)
  data {n} m z := by
    apply (plays_iff n).mpr
    intro p r
    refine (arc_line_iff_fourierCoeffZ e.spin (e.loop h)).mp ?_ n m z
    simp only [Function.comp_apply, wind_add, wind_smul, wind_dial h]
    exact fun x => (e.hol _).line r

lemma Clocked.sum_coef (e : Clocked c f) : sumTime c (coef c f) = f := by
  funext p
  simp only [sumTime, coef, synthZ_fourierCoeffZ e.spin (e.loop h) ((e.sheet h).grid h),
    Function.comp_apply, wind_dial h]

lemma Clocked.ext (e : Clocked c f) (u : Clocked c g)
    (r : ∀ n, CartInt n → coef c f n = coef c g n) : f = g := by
  rw [← e.sum_coef h, ← u.sum_coef h]
  funext x
  exact congrFun (synthZ_congr r) _

lemma Sheet.coef_sum (e : Sheet c g) {n} (m : CartInt n) :
    coef c (sumTime c g) n = g n := by
  have r : sumTime c g ∘ wind c = synthZ g := by
    funext x
    rw [Function.comp_apply, sumTime, dial_wind h]
  rw [coef, r]
  exact fourierCoeffZ_synthZ e.lift (e.grid h) m

lemma Sheet.sum [ArcTheory] (e : Sheet c g) : Clocked c (sumTime c g) where
  deck m x := by
    rw [sumTime, dial_add]
    exact periodicZ_synthZ _ _ _ ((dial_loop _).mpr m)
  lifts := lift_dial.post (lifts_synthZ e.lift (e.grid h))
  hol x := by
    apply hol_of_line
    intro y _ v r
    have t (u : K) : dial c (u • v) = u • dial c v := by
      ext <;> simp only [dial, Chance.slowAngle, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    simp only [sumTime, dial_add, t]
    refine (arc_line_iff_fourierCoeffZ (lifts_synthZ e.lift (e.grid h))
      (periodicZ_synthZ g)).mpr ?_ _
    intro n m
    rw [fourierCoeffZ_synthZ e.lift (e.grid h) m]
    exact fun z => (plays_iff n).mp (e.data m z) v r

lemma arcs_iff {j : K → Pair → V} (e : ∀ t ∈ delta, Clocked c (j t)) :
    (∀ x, Arc fun t => j t x) ↔ ∀ n, CartInt n → Arc fun t => coef c (j t) n := by
  refine Iff.trans ?_ (arc_iff_fourierCoeffZ
    (fun t m => (e t m).spin) (fun t m => (e t m).loop h))
  refine ⟨fun u x => u _, fun v x => ?_⟩
  simpa only [Function.comp_apply, wind_dial h] using v (dial c x)

variable {U R : Type} [Reps U R] {S' : Set U} {j : U → Pair → V}

omit h in
lemma lift_coef (e : LiftsOn (Function.uncurry j) (S' ×ˢ univ)) {n : U → Pair}
    (r : LiftsOn n S') : LiftsOn (fun x => coef c (j x) (n x)) S' :=
  liftsOn_fourierCoeffZ (e.comp (.pair (.fst .id) ((LiftsOn.id.snd).post lift_wind))
    (fun _ w => ⟨w.1, trivial⟩)) r

lemma lift_sum (l : LiftsOn (Function.uncurry j) (S' ×ˢ gridZ.set))
    (e : ∀ x ∈ S', Sheet c (j x)) {y : U → Pair} (r : LiftsOn y S') :
    LiftsOn (fun x => sumTime c (j x) (y x)) S' :=
  liftsOn_synthZ l ⟨_, fun x w _ m z => ((e x w).data m z).price h⟩ (r.post lift_dial)

variable [PriceSMul KC V] {q : ℝ}

omit h in
lemma Clocked.price_coef (e : Clocked c f) (r : Price q f) (n) : Price q (coef c f n) :=
  price_fourierCoeffZ (e.spin.mono (subset_univ _)) (fun _ _ => r _) _

lemma Sheet.price_sum (e : Sheet c g) (r : ∀ n, CartInt n → Price q (g n)) :
    Price (q - 2 * fee c) (sumTime c g) := by
  have t := price_synthZ e.lift (fun _ m z => (e.data m z).price h) r
  have d : Nat.card (Cart.Index Pair) = 2 := by
    change Nat.card (Unit ⊕ Unit) = _
    simp
  rw [min_eq_left (by xpay B []), d, Nat.cast_ofNat, mul_neg, ← sub_eq_add_neg] at t
  exact fun _ => t _

lemma Clocked.price_of_coef (e : Clocked c f) (r : ∀ n, CartInt n → Price q (coef c f n)) :
    Price (q - 2 * fee c) f :=
  e.sum_coef h ▸ (e.sheet h).price_sum h r

end Fourier

lemma coef_add (f g : Pair → V) (n) :
    coef c (f + g) n = coef c f n + coef c g n := fourierCoeffZ_add ..

lemma coef_sub (f g : Pair → V) (n) :
    coef c (f - g) n = coef c f n - coef c g n := fourierCoeffZ_sub ..

lemma coef_smul [IsScalarTower K KC V] (z : KC) (f : Pair → V) (n) :
    coef c (z • f) n = z • coef c f n := fourierCoeffZ_smul ..

section Star
variable [StarAddMonoid V] [StarModule K V] [StarModule KC V]

lemma coef_star (f : Pair → V) (n) :
    coef c (star f) n = star (coef c f (-n)) := by
  simp only [coef, fourierCoeffZ_apply, Function.comp_apply, neg_neg, Pi.star_apply]
  refine (integralZ_congr (fun p _ => ?_)).trans
    (map_integralZ unitZ _ (starLinearEquiv K (A := V)).toLinearMap).symm
  change _ = star (_ • f _)
  rw [star_smul, ← conj_waveZ]
  rfl

end Star

/-! ## The slow row -/

variable (c)

/-- A rhythm as a function of time. -/
def slow (a : Rhythm) : Pair → KC := a ∘ c.slowAngle

variable {c} (h : c.Valid)

lemma angle_add (p q : Pair) : c.slowAngle (p + q) = c.slowAngle p + c.slowAngle q := by
  simp only [Chance.slowAngle, Prod.fst_add, Prod.snd_add]
  ring

lemma angle_lift : Lifts c.slowAngle := by
  unfold Chance.slowAngle
  zmove

include h in
lemma slow_clock {a : Rhythm} (e : Beats c a) : Clocked c (slow c a) where
  deck m x := by
    rw [slow, Function.comp_apply, angle_add]
    exact e.deck m.slow _
  lifts := angle_lift.post e.regular.lifts
  hol x := by
    refine (e.regular.hol (c.slowAngle x)).comp ?_ ?_
    · exact Hol.id.snd.add ((Hol.const _).mul Hol.id.fst)
    · intro y m
      have d := mem_disc.mp m
      have t := (slow_price h).mul_high d.fst
      rw [zero_add] at t
      have v := d.snd.add t
      refine mem_disc.mpr ?_
      simpa only [Chance.slowAngle, Prod.fst_sub, Prod.snd_sub, mul_sub,
        sub_add_sub_comm] using v

lemma clock_rest {f : Pair → KC} (e : Clocked c f) : Beats c (fun x => f (0, x)) where
  deck {d} t y := by
    have m : c.Loop (0, d) := by
      constructor
      · simp
      · simpa [Turn] using t
    simpa using e.deck m (0, y)
  regular := ⟨(LiftsOn.const 0 |>.pair .id).post e.lifts,
    fun x => (e.hol (0, x)).comp ((Hol.const 0).pair .id)
      (fun _ m => mem_disc.mpr (.pair (by simp) (mem_disc.mp m)))⟩

lemma angle_wind (p : Pair) : c.slowAngle (wind c p) = τ * p.2 :=
  sub_add_cancel _ _

lemma slow_zero (a : Rhythm) (x : K) : slow c a (0, x) = a x := by
  simp [slow, Chance.slowAngle]

lemma coef_slow [FourierTheory] {a : Rhythm} (e : Beats c a) {n} (m : CartInt n) :
    coef c (slow c a) n =
      if n.1 = 0 then fourierCoeffZ (fun x => a (τ * x)) n.2 else 0 := by
  rw [coef, fourierCoeffZ_prod]
  · simp only [Function.comp_apply, slow, angle_wind]
    rw [fourierCoeffZ_const _ (cartInt_prod.mp m).1]
    split_ifs <;> rfl
  · exact (((lift_wind.post angle_lift).post e.regular.lifts).mono (subset_univ _))

lemma sum_slow {g : Pair → KC} (d : ∀ n, CartInt n → g n ≠ 0 → n.1 = 0) :
    slow c (fun x => sumTime c g (0, x)) = sumTime c g := by
  funext p
  simp only [slow, Function.comp_apply, sumTime, synthZ_apply]
  refine integralZ_congr (fun n m => ?_)
  by_cases a : g n = 0
  · simp [a]
  · simp only [waveZ_prod, dial, Chance.slowAngle, d n m a,
      waveZ_zero_left, mul_zero, add_zero]

end Time
end

/-! ## Paired transforms -/

open Time

variable {k : Kiosk}
local notation "c" => k.c
local notation "η" => k.c.η
local notation "r" => k.c.haloRate

def slice (b : GLine) (p : Pair) : Cloth := fun z => b (p, z)
def spun (b : GLine) (z : K × K) (p : Pair) := slice b p z

/-- A spooled pocket line at this stop. Space and time regularities. -/
structure Reel (k : Kiosk) (i : k.Stop) (b : GLine) : Prop where
  lift : Lifts b
  sleeve (p) : Draped k i k.c.haloRate (slice b p)
  clock (z) : Clocked k.c (spun b z)

abbrev Pairing := GLine × Rhythm
abbrev Sector := Cloth × KC

structure Legal (k : Kiosk) (i : k.Stop) (pin : Bool) (b : Pairing) : Prop where
  reel : Reel k i b.1
  beats : Beats k.c b.2
  muted : pin = false → b.2 = 0

def hold (pin : Bool) (n : Pair) := pin && decide (n.1 = 0)

structure Allowed (k : Kiosk) (i : k.Stop) (on : Bool) (g : Sector) : Prop where
  sleeve : Draped k i k.c.haloRate g.1
  muted : on = false → g.2 = 0

structure Series (k : Kiosk) (i : k.Stop) (pin : Bool) (g : Pair → Sector) : Prop where
  entries {n} : CartInt n → Allowed k i (hold pin n) (g n)
  plays {n} : CartInt n → g n ≠ 0 → Plays k.c n
  lift : LiftsOn (fun z => (g z.1).1 z.2) (gridZ.set ×ˢ univ)
  ring : LiftsOn (fun n => (g n).2) gridZ.set

def pieces (d : Chance) (n : Pair) : Pairing →ₗ[KC] Sector where
  toFun b :=
    (fun z => coef d (spun b.1 z) n, coef d (slow d b.2) n)
  map_add' b b' := Prod.ext
    (funext fun z => coef_add (spun b.1 z) (spun b'.1 z) n)
    (coef_add (slow d b.2) (slow d b'.2) n)
  map_smul' a b := Prod.ext
    (funext fun z => coef_smul a (spun b.1 z) n)
    (coef_smul a (slow d b.2) n)

def buildUp (d : Chance) : (Pair → Sector) →ₗ[KC] Pairing where
  toFun g :=
    (fun z => sumTime d (fun n => (g n).1 z.2) z.1,
     fun x => sumTime d (fun n => (g n).2) (0, x))
  map_add' g g' := Prod.ext
    (funext fun z => synthZ_add (fun n => (g n).1 z.2) (fun n => (g' n).1 z.2) _)
    (funext fun _ => synthZ_add (fun n => (g n).2) (fun n => (g' n).2) _)
  map_smul' a g := Prod.ext
    (funext fun z => synthZ_smul a (fun n => (g n).1 z.2) _)
    (funext fun _ => synthZ_smul a (fun n => (g n).2) _)

lemma pieces_star (d : Chance) (n) (b) : pieces d n (star b) = star (pieces d (-n) b) :=
  Prod.ext (funext fun z => coef_star (spun b.1 z) n) (coef_star (slow d b.2) n)

variable {i : k.Stop} {pin : Bool} {b : Pairing} {g : Pair → Sector}

lemma Series.left (t : Series k i pin g) (z) :
    Sheet c (fun n => (g n).1 z) where
  lift := t.lift.comp (.pair .id (.const z)) (fun _ m => ⟨m, trivial⟩)
  data m n := t.plays m (fun h => n (by rw [h]; rfl))

lemma Series.right (t : Series k i pin g) : Sheet c (fun n => (g n).2) where
  lift := t.ring
  data m n := t.plays m (fun h => n (by rw [h]; rfl))

section Family
variable {U V : Type} [Reps U V] {s : Set U}

/-- Family liftability. -/
structure Weave (s : Set U) (b : U → Pairing) : Prop where
  left : LiftsOn (fun z => (b z.1).1 z.2) (s ×ˢ univ)
  right : LiftsOn (fun z => (b z.1).2 z.2) (s ×ˢ univ)

/-- Family liftability on the frequency side. -/
structure Warp (s : Set U) (g : U → Sector) : Prop where
  left : LiftsOn (fun z => (g z.1).1 z.2) (s ×ˢ univ)
  right : LiftsOn (fun u => (g u).2) s

omit [Request] [Design] [Forecast] in
lemma Weave.comp {b : U → Pairing} (e : Weave s b) {Y Z : Type} [Reps Y Z]
    {u : Y → U} {t} (l : LiftsOn u t) (f : MapsTo u t s) :
    Weave t (fun y => b (u y)) := by
  constructor
  · refine e.left.comp (.pair (l.comp (.fst .id) (fun _ m => m.1)) (.snd .id)) ?_
    exact fun _ m => ⟨f m.1, m.2⟩
  · exact e.right.comp (.pair (l.comp (.fst .id) (fun _ m => m.1)) (.snd .id))
      (fun _ m => ⟨f m.1, m.2⟩)

lemma Legal.weave (e : Legal k i pin b) (s : Set U) : Weave s (fun _ => b) where
  left := LiftsOn.id.snd.post e.reel.lift
  right := LiftsOn.id.snd.post e.beats.regular.lifts

variable [FourierTheory]

lemma Weave.warp {b : U → Pairing} (e : Weave s b) (d : Chance)
    {n : U → Pair} (l : LiftsOn n s) : Warp s (fun x => pieces d (n x) (b x)) where
  left := lift_coef
    (e.left.comp (.pair (.fst (.fst .id)) (.pair (.snd .id) (.snd (.fst .id))))
      (fun _ m => ⟨m.1.1, trivial⟩))
    (l.comp (.fst .id) (fun _ m => m.1))
  right := lift_coef
    (e.right.comp (.pair (.fst .id) (LiftsOn.id.snd.post angle_lift)) (fun _ m => ⟨m.1, trivial⟩)) l

lemma weave_build (h : k.c.Valid) {g : U → Pair → Sector}
    (t : ∀ u ∈ s, ∃ i pin, Series k i pin (g u))
    (e : Warp (s ×ˢ gridZ.set) (Function.uncurry g)) :
    Weave s (fun u => buildUp c (g u)) where
  left := lift_sum (j := fun z n => (g z.1 n).1 z.2.2) h
    (e.left.comp (.pair (.pair (.fst (.fst .id)) (.snd .id)) (.snd (.snd (.fst .id))))
      (fun _ m => ⟨⟨m.1.1, m.2⟩, trivial⟩))
    (fun _ m => by obtain ⟨_, _, e⟩ := t _ m.1; exact e.left _) (.fst (.snd .id))
  right := lift_sum (j := fun z n => (g z.1 n).2) h
    (e.right.comp (.pair (.fst (.fst .id)) (.snd .id)) (fun _ m => ⟨m.1.1, m.2⟩))
    (fun _ m => by obtain ⟨_, _, e⟩ := t _ m.1; exact e.right) (.pair (.const 0) (.snd .id))

end Family

variable [FourierTheory] (h : k.c.Valid)
include h

namespace Legal
variable (e : Legal k i pin b)
include e

lemma roundtrip : buildUp c (fun n => pieces c n b) = b := by
  refine Prod.ext (funext fun z => ?_) (funext fun x => ?_)
  · exact congrFun ((e.reel.clock z.2).sum_coef h) z.1
  · exact (congrFun ((slow_clock h e.beats).sum_coef h) (0, x)).trans (slow_zero ..)

lemma price_pieces {q} (t : Price q b) (n) : Price q (pieces c n b) :=
  Price.pair (fun z => (e.reel.clock z).price_coef (fun _ => t.fst _) _)
    ((slow_clock h e.beats).price_coef (fun _ => t.snd _) _)

lemma series : Series k i pin (fun n => pieces c n b) := by
  have l := (e.weave gridZ.set).warp c .id
  refine ⟨fun {n} m => ?_, fun {n} m z => ?_, l.left, l.right⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact l.left.comp (.pair (.const n) .id) (fun _ _ => ⟨m, trivial⟩)
    · intro z
      refine (map_fourierCoeffZ (Matrix.transposeLinearEquiv _ _ KC KC).toLinearMap
        (spun b.1 z ∘ wind c) n).trans ?_
      change fourierCoeffZ _ n = fourierCoeffZ _ n
      congr 2
      exact funext fun _ => (e.reel.sleeve _).symm z
    · intro z v
      by_contra no
      have zero (p) : spun b.1 z p = 0 :=
        by_contra fun u => no ((e.reel.sleeve p).core u)
      refine v ?_
      change coef c (spun b.1 z) n = 0
      simp only [coef, Function.comp_def, zero, fourierCoeffZ_zero]
    · intro d w x y
      have a : spun b.1 (x, y + d) = spun b.1 (x, y) :=
        funext fun p => (e.reel.sleeve p).deck w x y
      exact congrArg (fun f => coef c f n) a
    · intro x y u a m'
      exact (arcs_iff h (fun t _ => e.reel.clock (u t))).mp
        (fun p => (e.reel.sleeve p).hol x y a m') n m
    · intro w
      change coef c (slow c b.2) n = 0
      rw [coef_slow e.beats m]
      split
      · rename_i z
        rw [e.muted (by simpa [hold, z] using w)]
        exact fourierCoeffZ_zero _
      · rfl
  · by_contra no
    refine z (Prod.ext (funext fun u => ?_) ?_)
    · exact by_contra fun w => no (((e.reel.clock u).sheet h).data m w)
    · exact by_contra fun w => no (((slow_clock h e.beats).sheet h).data m w)

end Legal

namespace Series
variable (t : Series k i pin g)
include t

omit h [FourierTheory] in
lemma slow_build : slow c (buildUp c g).2 = sumTime c (fun n => (g n).2) :=
  sum_slow (fun n m z => by_contra fun u => z ((t.entries m).muted (by simp [hold, u])))

lemma roundtrip {n} (m : CartInt n) : pieces c n (buildUp c g) = g n :=
  Prod.ext (funext fun z => (t.left z).coef_sum h m)
    ((congrArg (fun f => coef c f n) t.slow_build).trans (t.right.coef_sum h m))

lemma price_build {q} (a : ∀ n, CartInt n → Price q (g n)) :
    Price (q - 2 * fee c) (buildUp c g) :=
  Price.pair (fun z => (t.left z.2).price_sum h (fun _ m => (a _ m).fst _) z.1)
    (fun x => t.right.price_sum h (fun _ m => (a _ m).snd) (0, x))

lemma lift_field : Lifts (buildUp c g).1 :=
  lift_sum (j := fun z n => (g n).1 z.2) h
    (t.lift.comp (.pair (.snd .id) (.snd (.fst .id))) (fun _ m => ⟨m.2, trivial⟩))
    (fun _ _ => t.left _) (.fst .id)

omit h [FourierTheory] t in
lemma zero_at (z : Place) (d : ∀ n, CartInt n → (g n).1 z.2 = 0) :
    (buildUp c g).1 z = 0 :=
  (congrFun (synthZ_congr d) _).trans (synthZ_zero _)

lemma legal [ArcTheory] : Legal k i pin (buildUp c g) where
  beats := clock_rest (t.right.sum h)
  muted y := funext fun _ => by
    have d n (m : CartInt n) : (g n).2 = 0 := (t.entries m).muted (by simp [hold, y])
    exact (congrFun (synthZ_congr d) _).trans (synthZ_zero _)
  reel := by
    refine ⟨t.lift_field h, fun p => ⟨?_, ?_, ?_, ?_, ?_⟩, fun z => (t.left z).sum h⟩
    · exact (LiftsOn.pair (.const p) .id).post (t.lift_field h)
    · intro z
      exact (map_synthZ (Matrix.transposeLinearEquiv _ _ KC KC).toLinearMap
        (fun n => (g n).1 z) _).trans
          (congrFun (synthZ_congr (fun n m => (t.entries m).sleeve.symm z)) _)
    · intro z v
      by_contra no
      exact v (zero_at (g := g) (p, z) (fun _ m => by_contra fun w => no ((t.entries m).sleeve.core w)))
    · intro d w x y
      exact congrFun (synthZ_congr (fun _ m => (t.entries m).sleeve.deck w x y)) _
    · intro x y u a m'
      exact (arc_synthZ_iff
        (fun v _ => (t.left (u v)).lift) (fun v _ => (t.left (u v)).grid h)).mpr
          (fun _ m => (t.entries m).sleeve.hol x y a m') (dial c p)

end Series

omit h [FourierTheory]

/-! ## Basic linearity -/

namespace Draped
variable {P : ℝ} {v w : Cloth}

lemma zero : Draped k i P 0 where
  lift := .const 0
  symm _ := Matrix.isSymm_zero
  core t := (t rfl).elim
  deck _ _ _ := rfl
  hol _ _ := .const _

lemma sub (e : Draped k i P v) (t : Draped k i P w) : Draped k i P (v - w) where
  lift := e.lift.sub t.lift
  symm z := (e.symm z).sub (t.symm z)
  core {z} m := by
    by_cases y : v z = 0
    · exact t.core (z := z) (fun x => m (by simp [x, y]))
    · exact e.core y
  deck a x y := congrArg₂ (· - ·) (e.deck a x y) (t.deck a x y)
  hol x y := (e.hol x y).sub (t.hol x y)

lemma smul (e : Draped k i P v) (z : KC) : Draped k i P (z • v) where
  lift := (LiftsOn.const z).smul e.lift
  symm _ := (e.symm _).smul z
  core m := e.core (fun w => m (by simp [w]))
  deck a x y := congrArg (z • ·) (e.deck a x y)
  hol x y := (Hol.const z).smul' (e.hol x y)

lemma conj (e : Draped k i P v) : Draped k i P (star v) where
  lift := e.lift.linear (starLinearEquiv K (A := KM)).toLinearMap
  symm _ := (e.symm _).conjTranspose
  core m := e.core (fun w => m (by simp [w]))
  deck a x y := congrArg star (e.deck a x y)
  hol x y := (e.hol x y).linear (starLinearEquiv K (A := KM)).toLinearMap

end Draped

namespace Legal

local notation "sc" => LinearEquiv.toLinearMap (starLinearEquiv K (A := KC))
local notation "sm" => LinearEquiv.toLinearMap (starLinearEquiv K (A := KM))

lemma zero : Legal k i pin 0 where
  reel := ⟨.const 0, fun _ => .zero, fun _ =>
    ⟨⟨.const 0, fun _ => .const _⟩, fun _ _ => rfl⟩⟩
  beats := ⟨⟨.const 0, fun _ => .const _⟩, fun _ _ => rfl⟩
  muted _ := rfl

lemma conj (e : Legal k i pin b) : Legal k i pin (star b) where
  reel := ⟨e.reel.lift.linear sm, fun p => (e.reel.sleeve p).conj, fun z =>
    ⟨⟨(e.reel.clock z).lifts.linear sm, fun x => ((e.reel.clock z).hol x).linear sm⟩,
      fun t x => congrArg star ((e.reel.clock z).deck t x)⟩⟩
  beats := ⟨⟨e.beats.regular.lifts.linear sc, fun x => (e.beats.regular.hol x).linear sc⟩,
    fun t x => congrArg star (e.beats.deck t x)⟩
  muted t := by rw [Prod.snd_star, e.muted t, star_zero]

lemma sub (e : Legal k i pin b) {b'} (d : Legal k i pin b') : Legal k i pin (b - b') where
  reel :=
    ⟨e.reel.lift.sub d.reel.lift, fun p => (e.reel.sleeve p).sub (d.reel.sleeve p), fun z =>
      let a := e.reel.clock z
      let w := d.reel.clock z
      ⟨⟨a.lifts.sub w.lifts, fun x => (a.hol x).sub (w.hol x)⟩,
       fun t x => congrArg₂ (· - ·) (a.deck t x) (w.deck t x)⟩⟩
  beats := ⟨⟨e.beats.regular.lifts.sub d.beats.regular.lifts,
      fun x => (e.beats.regular.hol x).sub (d.beats.regular.hol x)⟩,
    fun t x => congrArg₂ (· - ·) (e.beats.deck t x) (d.beats.deck t x)⟩
  muted t := by rw [Prod.snd_sub, e.muted t, d.muted t, sub_self]

lemma smul (e : Legal k i pin b) (a : KC) : Legal k i pin (a • b) where
  reel :=
    ⟨(LiftsOn.const a).smul e.reel.lift, fun p => (e.reel.sleeve p).smul a, fun z =>
      let v := e.reel.clock z
      ⟨⟨(LiftsOn.const a).smul v.lifts, fun x => (Hol.const a).smul' (v.hol x)⟩,
       fun t x => congrArg (a • ·) (v.deck t x)⟩⟩
  beats := ⟨⟨(LiftsOn.const a).smul e.beats.regular.lifts,
      fun x => (Hol.const a).smul' (e.beats.regular.hol x)⟩,
    fun t x => congrArg (a • ·) (e.beats.deck t x)⟩
  muted t := by rw [Prod.smul_snd, e.muted t, smul_zero]

lemma add (e : Legal k i pin b) {b'} (d : Legal k i pin b') : Legal k i pin (b + b') := by
  simpa using e.sub (zero.sub d)

lemma smul_k (e : Legal k i pin b) (a : K) : Legal k i pin (a • b) := by
  simpa only [IsScalarTower.algebraMap_smul] using e.smul (algebraMap K KC a)

section

local notation "τ" => (2 * K.pi)
omit [Request] [Design] [Forecast] in
lemma turn_found (x : K) : ∃ y ∈ Icc 0 τ, Turn (x - y) := by
  obtain ⟨z, i, m, n⟩ := IntK.exists_floor (x / τ)
  have t := mul_pos zero_lt_two K.pi_pos
  rw [le_div_iff₀ t] at m
  rw [div_lt_iff₀ t, add_mul, one_mul] at n
  refine ⟨x - z * τ, ⟨sub_nonneg.mpr m, sub_le_iff_le_add'.mpr n.le⟩, ?_⟩
  rwa [Turn, sub_sub_cancel, mul_div_cancel_right₀ _ t.ne']

variable [IntegrationTheory]
omit [Request] [Design] [Forecast] in
lemma box_compact (x y : K) : CompactZ (uIcc x y) :=
  boxZ_set_k x y ▸ (boxZ x y).compact_set

variable [GenericTheory]

lemma rhythm_bound (e : Legal k i pin b) : ∃ q, Price q b.2 := by
  obtain ⟨q, t⟩ := (box_compact 0 τ).exists_price_image (e.beats.regular.lifts.mono (subset_univ _))
  refine ⟨q, fun x => ?_⟩
  obtain ⟨y, m, d⟩ := turn_found x
  rw [← add_sub_cancel y x, e.beats.deck d]
  exact t y (Icc_subset_uIcc m)

include h
lemma field_bound (e : Legal k i pin b) : ∃ q, Price q b.1 := by
  let f (z : Place) := b.1 (z.1, k.xSlot i + z.2.1 * (k.c.b.a * k.c.penScale), k.c.b.a * z.2.2)
  have lf : Lifts f := by
    unfold f
    zmove [e.reel.lift]
    exact fun _ _ => trivial
  let M := mon (-r - 1)
  let T := K.pi / k.c.y.time.inherited
  obtain ⟨q, t⟩ := (((box_compact (-T) T).prod (box_compact (-K.pi) K.pi)).prod
    ((box_compact (-M) M).prod (box_compact 0 τ))).exists_price_image
      (lf.mono (subset_univ _))
  use q
  rintro ⟨p, x, y⟩
  change Price q (spun b.1 (x, y) p)
  obtain ⟨v, w, d, u, m⟩ := Round.reduce (speed_pos h) k.c.y.time.slow p.2 p.1
  let s : Pair := (w, v)
  rw [← add_sub_cancel s p, (e.reel.clock _).deck (p := p - s) d]
  have a := h.regular.a.pos.ne'
  obtain ⟨y', my, D⟩ := turn_found (y / k.c.b.a)
  have Y : k.c.DeckY (y - k.c.b.a * y') := ⟨_, D, by rw [mul_sub, mul_div_cancel₀ _ a]⟩
  change Price q (slice b.1 s (x, y))
  rw [← add_sub_cancel (k.c.b.a * y') y, (e.reel.sleeve _).deck Y]
  by_cases n : slice b.1 s (x, k.c.b.a * y') = 0
  · rw [n]
    exact .zero
  have core := ((e.reel.sleeve _).core n).high (sub_one_lt _)
  have mx : |k.across i x| ≤ M := core.abs_lt_mon.le
  have a0 := t (s, k.across i x, y') ⟨⟨Icc_subset_uIcc (abs_le.mp m), Icc_subset_uIcc (abs_le.mp u)⟩,
    Icc_subset_uIcc (abs_le.mp mx), Icc_subset_uIcc my⟩
  have v0 : k.c.b.a * k.c.penScale ≠ 0 := mul_ne_zero a (mon_pos _).ne'
  simp only [f, Kiosk.across, div_mul_cancel₀ _ v0, add_sub_cancel] at a0
  exact a0

lemma bound (e : Legal k i pin b) : ∃ q, Price q b := by
  obtain ⟨_, u⟩ := e.field_bound h
  obtain ⟨_, v⟩ := e.rhythm_bound
  exact ⟨_, (u.mono (min_le_left _ _)).pair (v.mono (min_le_right _ _))⟩

end

/-- Pointwise arc, input or output. -/
def Runs (u : K → Pairing) : Prop :=
  (∀ z, Arc fun t => (u t).1 z) ∧ (∀ x, Arc fun t => (u t).2 x)

def tap (z : Place × K) : Pairing →ₗ[K] KM × KC where
  toFun y := (y.1 z.1, y.2 z.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Request] [Design] [Forecast] in
lemma tap_price (p : ℝ) (y : Pairing) : Price p y ↔ ∀ z, Price p (tap z y) :=
  ⟨fun d _ => (d.fst _).pair (d.snd _),
   fun d => Price.pair (fun z => (d (z, 0)).fst) (fun x => (d (0, x)).snd)⟩

include h in
lemma runs [ArcTheory] [GenericTheory] [IntegrationTheory]
    {u : K → Pairing} (e : ∀ t ∈ delta, Legal k i pin (u t)) (a : Runs u)
    (L : Pairing →ₗ[KC] Pairing) (δ : ℝ)
    (pay : ∀ y, Legal k i pin y → ∀ q, Price q y → Price (q - δ) (L y)) :
    Runs (fun t => L (u t)) := by
  suffices r' : ∀ z, Arc (fun t => tap z (L (u t))) from
    ⟨fun z => (r' (z, 0)).fst, fun x => (r' (0, x)).snd⟩
  intro z
  apply arc_of_linear (f := fun j t => tap j (u t))
  · exact fun j => (a.1 _).pair (a.2 _)
  · intro t m
    obtain ⟨q, w⟩ := (e t m).bound h
    exact ⟨_, (tap_price ..).mp w⟩
  · intro p
    use p + δ
    intro n t v d m m' _ q
    have w : Legal k i pin (u t - ∑ j, d j • u (v j)) :=
      (e t m).sub (Finset.sum_induction _ _ (fun _ _ x y => add x y) zero
        (fun _ _ => smul_k (e _ (m' _)) _))
    have t' := pay _ w (p + δ) (by simpa only [tap_price _ (u t - _), map_sub, map_sum, map_smul])
    have v' := (tap_price ..).mp t' z
    simpa only [add_sub_cancel_right, map_sub, map_sum, L.map_smul_of_tower,
      map_smul] using v'

end Legal

end
/-! ## Pocket line solver -/

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J Set Time
variable {k : Kiosk}
local notation "ω" => k.c.ω
local notation "μ" => k.c.y.time.slow
local notation "B" => k.c.y.pos
local notation "r" => k.c.haloRate

variable {i : k.Stop} {l : Label}

section
variable (i)

/-- Slide in computational frequency, abbreviating the use of the station frame. -/
abbrev pushTone (l : Label) (d : K) := shift (k.slope i) l d

/-- Pitch at this sideband. -/
abbrev pitch (l : Label) (n : Pair) := pushTone i l (sideband k.c n)

/-- Correction to use when returning to the pocket chirp. -/
def catchUp (d : K) (z : K × K) :=
  KC.phase (d * k.refrain i z)

def bias (d : K) : Cloth →ₗ[KC] Cloth where
  toFun b z := catchUp i d z • b z
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' a b := funext fun z => smul_comm _ a (b z)

end

section
variable (i) (d : K) (b : Cloth)

lemma bias_apply (z) : bias i d b z = catchUp i d z • b z := rfl

lemma bias_star : bias i (-d) (star b) = star (bias i d b) := by
  funext z
  rw [bias_apply, Pi.star_apply, Pi.star_apply, bias_apply, star_smul,
      catchUp, catchUp, neg_mul, ← KC.conj_phase]
  rfl

lemma bias_cancel : bias i (-d) (bias i d b) = b := by
  funext z
  rw [bias_apply, bias_apply, catchUp, catchUp, neg_mul, KC.phase_neg,
    inv_smul_smul₀ (KC.phase_ne_zero _)]

lemma bias_zero : bias i 0 b = b := by
  funext z
  rw [bias_apply, catchUp, zero_mul, KC.phase_zero, one_smul]

lemma price_bias {b : Cloth} {p} (t : Price p b) : Price p (bias i d b) := by
  intro z
  rw [bias_apply, catchUp]
  simpa using (Price.phase _).smul (t z)

lemma pushTone_eq (l : Label) :
    pushTone i l d =
      l + ((k.c.penScale * ((k.slope i).ct * d), 0), (k.slope i).τ * d) := by
  simp only [pushTone, shift, J.Frame.lab, mul_zero, add_zero]; rfl

lemma pushTone_zero (l : Label) : pushTone i l 0 = l := by
  simp only [pushTone_eq, mul_zero]
  exact add_zero _

lemma pushTone_q (l : Label) : (pushTone i l d).q = l.q := by
  simp only [pushTone_eq, Label.q, Prod.fst_add, Prod.snd_add, add_zero]

end

abbrev cap (c : Chance) := c.ω * 1e-9

omit [Request] [Design] [Forecast] in
lemma hold_neg (pin : Bool) (n : Pair) : hold pin (-n) = hold pin n := by simp [hold]

lemma sideband_neg (c : Chance) (n : Pair) : sideband c (-n) = - sideband c n := by
  simp only [sideband, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_add]

lemma pitch_neg (i : k.Stop) (l) (n) : pitch i (-l) (-n) = - pitch i l n := by
  rw [pitch, pitch, sideband_neg, pushTone_eq, pushTone_eq, neg_add]
  simp

namespace Planted

variable (h : Planted k)
include h

lemma side_price {n} (p : Price (-cap k.c) n) : Price (-cap k.c) (sideband k.c n) := by
  simpa [sideband] using (h.time.choose_spec.inherited_price.mul p.fst).add
    ((slow_price h.toValid).mul p.snd)

lemma catch_deck (i : k.Stop) (d) {a} (m : k.c.DeckY a) (x y) :
    catchUp i d (x, y + a) = catchUp i d (x, y) := by
  obtain ⟨t, ht, rfl⟩ := m
  simp only [catchUp, Kiosk.refrain, h.apron_deck i ht, Pi.add_apply,
    Plane.getFour, add_zero]

section
variable [ArcTheory] [ElemTheory]

lemma hol_catch (i : k.Stop) {d} (p : Price (-cap k.c) d) {x y} (m : Price k.c.dfee x) :
    Hol (catchUp i d) (disc (0.01 * ω) (x, y)) := by
  have g := ((h.refrain_reg i).const_smul p (by xpay B [])).mono (v := 0.01 * ω) (by xpay B [])
  intro u a w
  refine (g.hol (x, y) m a w).phase (fun t t' => ?_)
  simpa only [sub_sub_sub_cancel_right] using
    ((g.diff (x, y) m _ (w t')).sub (g.diff _ m _ (w zero_mem_delta))).price

lemma drape_bias {d b} (p : Price (-cap k.c) d) (e : Draped k i r b) :
    Draped k i r (bias i d b) where
  lift := ((LiftsOn.const d).mul ((LiftsOn.pair (.const i) .id).post h.lift_refrain)).phase.smul e.lift
  symm _ := (e.symm _).smul _
  core m := e.core (fun w => m (by rw [bias_apply, w, smul_zero]))
  deck m x y := by rw [bias_apply, bias_apply, h.catch_deck i d m, e.deck m]
  hol x y := by
    by_cases m : Price k.c.dfee x
    · refine ((h.hol_catch i p (y := y) m).mono ?_).smul' (e.hol ..)
      intro z w
      exact mem_disc.mpr (((mem_disc.mp w.1).mono (by xpay B [h.fee_bounds])).pair
        ((mem_disc.mp w.2).mono (by xpay B [h.fee_bounds])))
    refine (Hol.const 0).congr ?_
    intro z w
    have n : b z = 0 := by
      by_contra n
      have g : Price k.c.dfee z.1 :=
        (h.across_near i ((e.core n).mono (by xpay B []))).mono (by xpay B [])
      apply m
      simpa using g.sub ((mem_disc.mp w.1).price.mono (by xpay B [h.fee_bounds]))
    rw [bias_apply, n, smul_zero]

end

lemma lift_pitch :
    Lifts (fun z : k.Stop × Label × Pair => pitch z.1 z.2.1 z.2.2) := by
  simp only [pitch, pushTone_eq, sideband]
  zmove [h.lift_ct, h.lift_τ]

  exact fun _ _ => trivial

end Planted

/-! ## Gliding sector -/

/-- Sector pitches over a glider label. -/
def Rows (k : Kiosk) (Λ : K) (i : k.Stop) (l : Label) (pin : Bool) : Prop :=
  ∀ ⦃n⦄, CartInt n → Price (-cap k.c) n →
    k.Slot i Λ (pitch i l n) (hold pin n) k.c.haloRate

lemma Planted.rows (h : Planted k) {Λ} (ar : Arsenal k Λ) {w} (e : Ringable k i w l)
    {pin} (g : pin = true ↔ OnePin k w) : Rows k Λ i l pin := by
  intro n m p
  have t : Tight k (pitch i l n) := by
    refine ⟨?_, ?_⟩
    · rw [pitch, pushTone_q]
      exact (bright_app.mp e.bright).exactPrice
    · rw [pitch, pushTone_eq]
      exact (e.key.mono (by xpay B [])).add
        (((h.drift i).τ_price.mul (h.side_price p)).mono (by xpay B []))
  have d : Price ω (μ * n.2) :=
    (h.time.choose_spec.slow_price.mul p.snd).mono (by xpay B [])
  obtain ⟨a, b, c⟩ := e.shifted (cartInt_k.mp (cartInt_prod.mp m).1) p.fst d
  by_cases z : OnePin k w ∧ n.1 = 0
  · rw [show hold pin n = true by simpa [hold, g]]
    exact ar.touched t (b z)
  · rw [show hold pin n = false by simpa [hold, ← Bool.not_eq_true, g] using z]
    exact ar.untouched t a (c z)

section
variable (k) (Λ : K) (i : k.Stop) (l : Label) (pin : Bool) (n : Pair) (j : Bool)

/-- Strip the correction from a pocket harmonic. -/
def strip : Sector →ₗ[KC] Sector :=
  (bias i (-sideband k.c n)).prodMap LinearMap.id

/-- Pocket wave and reading. -/
def waveReply : Sector →ₗ[KC] Sector :=
  let l' := pitch i l n
  let on := hold pin n
  (((bias i (sideband k.c n)).comp (k.castNet i Λ l' on j)).prod (k.ring i Λ l' on)).comp
    (strip k i n)

/-- Mark for that reading. -/
def beacon : Cloth := bias i (sideband k.c n) (k.mark i Λ (pitch i l n) (hold pin n) j)

/-- Two modes of the machine: solve, or simply produce density for a signal. -/
inductive Task | solve | send

def mill : Task → Sector →ₗ[KC] Sector
  | .solve => waveReply k Λ i l pin n j
  | .send => (LinearMap.toSpanSingleton KC Sector (beacon k Λ i l pin n j, 0)).comp
      (LinearMap.snd ..)

lemma mill_send (x) :
    mill k Λ i l pin n j .send x = (x.2 • beacon k Λ i l pin n j, 0) :=
  Prod.ext rfl (smul_zero x.2)

lemma mill_solve (x) :
    mill k Λ i l pin n j .solve x =
      (bias i (sideband k.c n) (k.castNet i Λ (pitch i l n) (hold pin n) j (strip k i n x)),
        k.ring i Λ (pitch i l n) (hold pin n) (strip k i n x)) := rfl

end

structure Setup (k : Kiosk) (Λ : K) : Prop extends Planted k, Arsenal k Λ

namespace Setup
variable {Λ : K} (h : Setup k Λ)
include h

variable {pin : Bool} {n : Pair} (s : Rows k Λ i l pin)
    (m : CartInt n) (p : Price (-cap k.c) n) (j : Bool) (task : Task)

include p

variable [ArcTheory] [ElemTheory] {x : Sector} (e : Allowed k i (hold pin n) x)
include e

lemma drape_strip : Draped k i r (strip k i n x).1 :=
  h.drape_bias (h.side_price p).neg e.sleeve

include s m

lemma reap :
    k.Reply i Λ (pitch i l n) (hold pin n) j r (strip k i n x).1 x.2 :=
  h.reply (s m p) j (h.drape_strip p e) e.muted

lemma grind : Allowed k i (hold pin n) (mill k Λ i l pin n j task x) := by
  cases task
  · exact ⟨h.drape_bias (h.side_price p) (h.reap s m p j e).draped, (h.reap s m p j e).none⟩
  · rw [mill_send]
    exact ⟨(h.drape_bias (h.side_price p) (h.sign (s m p) j).draped).smul _, fun _ => rfl⟩

lemma mill_price {q} (a : Price q x) : Price (q - 60 * ω) (mill k Λ i l pin n j task x) := by
  cases task
  · obtain ⟨d, w⟩ := (h.reap s m p j e).price (price_bias _ _ a.fst) a.snd
    exact (price_bias _ _ d).pair w
  · rw [mill_send]
    have d := a.snd.smul (price_bias i (sideband k.c n) (h.sign (s m p) j).price)
    have b : 0 < ω := by xpay B []
    exact (d.mono (by linarith only [b])).pair .zero

lemma mill_star :
    mill k Λ i (-l) pin (-n) j task (star x) = star (mill k Λ i l pin n j task x) := by
  cases task
  · have z := (h.reap s m p j e).conj
    have d : strip k i (-n) (star x) = (star (strip k i n x).1, star x.2) := by
      refine Prod.ext ?_ rfl
      change bias _ (-sideband k.c (-n)) (star x.1) = _
      rw [sideband_neg, bias_star]
      rfl
    rw [mill_solve, mill_solve, d, pitch_neg, sideband_neg, hold_neg, z.1, z.2, bias_star]
    rfl
  · rw [mill_send, mill_send]
    have d : beacon k Λ i (-l) pin (-n) j = star (beacon k Λ i l pin n j) := by
      rw [beacon, beacon, pitch_neg, hold_neg, sideband_neg, (h.sign (s m p) j).conj, bias_star]
    rw [d, Prod.snd_star, ← star_smul]
    exact Prod.ext rfl (star_zero _).symm

end Setup

/-! ## Family lifting -/

section
variable {U V : Type} [Reps U V] {s : Set U}

lemma Planted.lift_bias [ArcTheory] (h : Planted k) {b : U → Cloth} {i : U → k.Stop} {d : U → K}
    (li : LiftsOn i s) (ld : LiftsOn d s)
    (lb : LiftsOn (fun z => b z.1 z.2) (s ×ˢ univ)) :
    LiftsOn (fun z => bias (i z.1) (d z.1) (b z.1) z.2) (s ×ˢ univ) :=
  ((ld.comp (.fst .id) (fun _ m => m.1)).mul
    (((li.comp (.fst .id) (fun _ m => m.1)).pair (.snd .id)).post h.lift_refrain)).phase.smul lb

namespace Warp
variable {g f : U → Sector}

omit [Request] [Design] [Forecast]

lemma zero : Warp s (fun _ => 0) :=
  ⟨.const 0, .const 0⟩

lemma mono (h : Warp s g) {t} (m : t ⊆ s) : Warp t g :=
  ⟨h.left.mono (fun _ v => ⟨m v.1, v.2⟩), h.right.mono m⟩

lemma congr (h : Warp s g) (w : EqOn g f s) : Warp s f :=
  ⟨h.left.congr (fun _ m => by rw [← w m.1]), h.right.congr (fun _ m => by rw [← w m])⟩

lemma glue {P Q : U → Prop} (hp : DetectOn s P) (hq : DetectOn s Q)
    (hc : ∀ a ∈ s, P a ∨ Q a)
    (h : Warp {a ∈ s | P a} g) (w : Warp {a ∈ s | Q a} g) : Warp s g := by
  refine ⟨?_, LiftsOn.glue₂ hp hq hc h.right w.right⟩
  exact LiftsOn.glue₂ (hp.comp (.fst .id) (fun _ m => m.1))
    (hq.comp (.fst .id) (fun _ m => m.1)) (fun _ m => hc _ m.1)
    (h.left.mono (fun _ m => ⟨⟨m.1.1, m.2⟩, m.1.2⟩))
    (w.left.mono (fun _ m => ⟨⟨m.1.1, m.2⟩, m.1.2⟩))

end Warp

namespace Setup
variable {Λ : K} (h : Setup k Λ)
include h

variable [ArcTheory] [ElemTheory] {pin : Bool} (j : Bool) (task : Task)
    {i : U → k.Stop} {l : U → Label} {n : U → Pair} {x : U → Sector}

lemma warp_mill_aux
    (rws : ∀ u ∈ s, Rows k Λ (i u) (l u) pin)
    (m : ∀ u ∈ s, CartInt (n u))
    (p : ∀ u ∈ s, Price (-cap k.c) (n u))
    (e : ∀ u ∈ s, Allowed k (i u) (hold pin (n u)) (x u))
    (li : LiftsOn i s) (ll : LiftsOn l s) (ln : LiftsOn n s) (lx : Warp s x)
    {a} (eq : ∀ u ∈ s, hold pin (n u) = a) :
    Warp s (fun u => mill k Λ (i u) (l u) pin (n u) j task (x u)) := by
  let b u := (strip k (i u) (n u) (x u)).1
  have d u v : Draped k (i u) r (b u) := h.drape_strip (p u v) (e u v)
  have ls : LiftsOn (fun u => sideband k.c (n u)) s :=
    ((LiftsOn.const _).mul ln.fst).add ((LiftsOn.const _).mul ln.snd)
  have lb : LiftsOn (Function.uncurry b) (s ×ˢ univ) := h.lift_bias (b := fun u => (x u).1) li ls.neg lx.left
  have lt := (li.pair (ll.pair ln)).post h.lift_pitch
  have slots u (v : u ∈ s) : k.Slot (i u) Λ (pitch (i u) (l u) (n u)) a r := by
    rw [← eq u v]
    exact rws u v (m u v) (p u v)
  obtain ⟨lf, lg, lt'⟩ := h.lift slots j d (a := fun u => (x u).2)
    (fun u v q => (e u v).muted ((eq u v).trans q)) li lt lb lx.right
  cases task
  · simp only [mill_solve]
    exact ⟨(h.lift_bias li ls
      (b := fun u => k.castNet (i u) Λ (pitch (i u) (l u) (n u)) a j (b u, (x u).2)) lf).congr
        (fun _ v => by rw [eq _ v.1]; rfl),
      lg.congr (fun _ v => by rw [eq _ v]; rfl)⟩
  · simp only [mill_send, beacon]
    refine ⟨(lx.right.comp (.fst .id) (fun _ m => m.1)).smul
      ((h.lift_bias li ls
        (b := fun u => k.mark (i u) Λ (pitch (i u) (l u) (n u)) a j) lt').congr
          (fun _ v => by rw [eq _ v.1])), .const 0⟩

lemma warp_mill (rws : ∀ u ∈ s, Rows k Λ (i u) (l u) pin)
    (m : ∀ u ∈ s, CartInt (n u))
    (p : ∀ u ∈ s, x u ≠ 0 → Plays k.c (n u))
    (e : ∀ u ∈ s, Allowed k (i u) (hold pin (n u)) (x u))
    (li : LiftsOn i s) (ll : LiftsOn l s) (ln : LiftsOn n s) (lx : Warp s x) :
    Warp s (fun u => mill k Λ (i u) (l u) pin (n u) j task (x u)) := by
  let R u := mill k Λ (i u) (l u) pin (n u) j task (x u)
  have aux (t) (sub : t ⊆ s) (q : ∀ u ∈ t, Price (-cap k.c) (n u)) (a : Bool)
      (eq : ∀ u ∈ t, hold pin (n u) = a) : Warp t R :=
    h.warp_mill_aux j task (fun _ v => rws _ (sub v)) (fun _ v => m _ (sub v)) q
      (fun _ v => e _ (sub v)) (li.mono sub) (ll.mono sub) (ln.mono sub) (lx.mono sub) eq
  let t := {u ∈ s | High (-cap k.c) (n u)}
  have lt : -cap k.c < -fee k.c := by xpay B []
  refine Warp.glue (DetectOn.high ln (-cap k.c)) (DetectOn.not_price ln (-fee k.c))
    (fun _ _ => or_iff_not_imp_right.mpr (fun d => (not_not.mp d).high lt)) ?_ ?_
  · have lz : LiftsOn (fun u => (n u).1) t := ln.fst.mono (fun _ v => v.1)
    have dz : DetectOn t (fun u => (n u).1 = 0) := by
      refine (DetectOn.lt lz.abs (.const 1)).congr (fun u v => ?_)
      have w := cartInt_k.mp (cartInt_prod.mp (m u v.1)).1
      refine ⟨fun d => ?_, fun d => by rw [d, abs_zero]; exact zero_lt_one⟩
      obtain ⟨d₁, d₂⟩ := abs_lt.mp d
      rcases lt_trichotomy (n u).1 0 with a | a | a
      · linarith only [d₁, w.add_one_le .zero a]
      · exact a
      · linarith only [d₂, IntK.zero.add_one_le w a]
    refine Warp.glue dz (DetectOn.neK lz (.const 0)) (fun _ _ => em _) ?_ ?_
    · exact aux _ (fun _ v => v.1.1) (fun _ v => v.1.2.price) pin
        (fun _ v => by simp [hold, v.2])
    · exact aux _ (fun _ v => v.1.1) (fun _ v => v.1.2.price) false
        (fun _ v => by simp [hold, v.2])
  · refine Warp.zero.congr (fun u v => ?_)
    have z : x u = 0 := by_contra fun no => v.2 ((p u v.1 no).price h.toValid)
    dsimp only
    rw [z, map_zero]

end Setup
end

/-! ## Line machine -/

section
variable (k) (Λ : K) (i : k.Stop) (l : Label) (pin j : Bool) (task : Task)

def stock : Pairing →ₗ[KC] (Pair → Sector) :=
  LinearMap.pi fun n => (mill k Λ i l pin n j task).comp (pieces k.c n)

lemma stock_apply (b n) :
    stock k Λ i l pin j task b n = mill k Λ i l pin n j task (pieces k.c n b) := rfl

/-- Complete line solve. -/
def machine : Pairing →ₗ[KC] Pairing :=
  (buildUp k.c).comp (stock k Λ i l pin j task)

lemma machine_send (b a) :
    machine k Λ i l pin j .send (b, a) = machine k Λ i l pin j .send (0, a) := by
  have e : stock k Λ i l pin j .send (b, a) = stock k Λ i l pin j .send (0, a) := by
    funext n
    rw [stock_apply, stock_apply, mill_send, mill_send]
    rfl
  exact congrArg (buildUp k.c) e

end

lemma Legal.ext [FourierTheory] (h : k.c.Valid)
    {pin b b'} (e : Legal k i pin b) (e' : Legal k i pin b')
    (d : ∀ n, CartInt n → pieces k.c n b = pieces k.c n b') : b = b' := by
  refine Prod.ext (funext fun z => ?_) (funext fun x => ?_)
  · exact congrFun ((e.reel.clock z.2).ext h (e'.reel.clock z.2)
      (fun n m => congrArg (fun g => g.1 z.2) (d n m))) z.1
  · rw [← slow_zero (c := k.c) b.2, ← slow_zero (c := k.c) b'.2]
    exact congrFun ((slow_clock h e.beats).ext h (slow_clock h e'.beats)
      (fun n m => congrArg Prod.snd (d n m))) _

namespace Setup
variable {Λ : K} (h : Setup k Λ)
include h

variable [ArcTheory] [ElemTheory] [FourierTheory] {pin : Bool} (j : Bool) (task : Task)

section
variable (s : Rows k Λ i l pin) {b : Pairing} (e : Legal k i pin b)
include e

omit [ArcTheory] [ElemTheory] in
lemma quiet {n} (m : CartInt n) (quiet : ¬ Price (-cap k.c) n) : pieces k.c n b = 0 :=
  by_contra fun z => quiet ((((e.series h.toValid).plays m z).price h.toValid).mono
    (by xpay B []))

include s

lemma stock_series : Series k i pin (stock k Λ i l pin j task b) := by
  have v := e.series h.toValid
  have w := h.warp_mill j task (s := gridZ.set) (x := fun n => pieces k.c n b)
    (fun _ _ => s) (fun _ m => m) (fun _ m => v.plays m)
    (fun _ m => v.entries m) (.const _) (.const _) .id ⟨v.lift, v.ring⟩
  refine ⟨?_, ?_, w.left, w.right⟩
  · intro n m
    by_cases p : Price (-cap k.c) n
    · exact h.grind s m p j task (v.entries m)
    · rw [stock_apply, h.quiet e m p, map_zero]
      exact ⟨.zero, fun _ => rfl⟩
  · intro n m z
    exact v.plays m (fun a => z (by rw [stock_apply, a, map_zero]))

lemma legal : Legal k i pin (machine k Λ i l pin j task b) :=
  (h.stock_series j task s e).legal h.toValid

lemma formula {n} (m : CartInt n) :
    pieces k.c n (machine k Λ i l pin j task b) =
      mill k Λ i l pin n j task (pieces k.c n b) :=
  (h.stock_series j task s e).roundtrip h.toValid m

lemma price {q} (t : Price q b) :
    Price (q - 100 * ω) (machine k Λ i l pin j task b) := by
  have w : q - 100 * ω ≤ (q - 60 * ω) - 2 * fee k.c := by
    rw [sub_sub, sub_le_sub_iff_left]
    xpay B []
  refine ((h.stock_series j task s e).price_build h.toValid ?_).mono w
  intro n m
  rw [stock_apply]
  by_cases p : Price (-cap k.c) n
  · exact h.mill_price s m p j task ((e.series h.toValid).entries m) (e.price_pieces h.toValid t n)
  · rw [h.quiet e m p, map_zero]
    exact .zero

lemma conjugation (s' : Rows k Λ i (-l) pin) :
    machine k Λ i (-l) pin j task (star b) = star (machine k Λ i l pin j task b) := by
  refine Legal.ext h.toValid (h.legal j task s' e.conj) (h.legal j task s e).conj (fun n m => ?_)
  rw [h.formula j task s' e.conj m, pieces_star, pieces_star, h.formula j task s e m.neg]
  by_cases p : Price (-cap k.c) (-n)
  · simpa only [neg_neg] using
      h.mill_star s m.neg p j task ((e.series h.toValid).entries m.neg)
  · rw [h.quiet e m.neg p, star_zero, map_zero, map_zero, star_zero]

end

lemma run [GenericTheory] [IntegrationTheory] (s : Rows k Λ i l pin)
    {u : K → Pairing} (e : ∀ t ∈ delta, Legal k i pin (u t)) (a : Legal.Runs u) :
    Legal.Runs (fun t => machine k Λ i l pin j task (u t)) :=
  Legal.runs h.toValid e a _ _ (fun _ d _ => h.price j task s d)

lemma weave {U V : Type} [Reps U V] {s : Set U} {b : U → Pairing} {i : U → k.Stop} {l : U → Label}
    (rws : ∀ u ∈ s, Rows k Λ (i u) (l u) pin)
    (e : ∀ u ∈ s, Legal k (i u) pin (b u))
    (li : LiftsOn i s) (ll : LiftsOn l s) (lb : Weave s b) :
    Weave s (fun u => machine k Λ (i u) (l u) pin j task (b u)) := by
  refine weave_build h.toValid (fun u w => ⟨_, _, h.stock_series j task (rws u w) (e u w)⟩) ?_
  exact h.warp_mill j task (fun _ w => rws _ w.1) (fun _ w => w.2)
    (fun _ w => ((e _ w.1).series h.toValid).plays w.2)
    (fun _ w => ((e _ w.1).series h.toValid).entries w.2)
    (li.comp (.fst .id) (fun _ w => w.1)) (ll.comp (.fst .id) (fun _ w => w.1))
    (.snd .id) ((lb.comp (.fst .id) (fun _ w => w.1)).warp _ (.snd .id))

end Setup

/-- Corrected harmonic demand. -/
def linFrame (k : Kiosk) (i : k.Stop) (n : Pair) (b : Pairing) : Cloth :=
  (strip k i n (pieces k.c n b)).1

def linSong (k : Kiosk) (i : k.Stop) (l : Label) (n : Pair) (b : Pairing) :=
  k.singing i (pitch i l n) (linFrame k i n b)

namespace Setup
variable {Λ : K} (h : Setup k Λ)
include h

variable [ArcTheory] [ElemTheory] [FourierTheory] {pin : Bool}
    (j : Bool) (s : Rows k Λ i l pin)
    {b : Pairing} (e : Legal k i pin b)

include s e

lemma light (z) : Light ((machine k Λ i l pin j .solve b).1 z) := by
  have sym := ((h.legal j .solve s e).reel.sleeve z.1).symm z.2
  let g := stock k Λ i l pin j .solve b
  refine ⟨sym, fun a => ?_⟩
  have w n (m : CartInt n) : (g n).1 z.2 1 a = 0 := by
    simp only [g, stock_apply]
    by_cases p : Price (-cap k.c) n
    · have v := h.reap s m p j ((e.series h.toValid).entries m)
      rw [mill_solve]
      change (bias _ _ (k.castNet _ _ _ _ _ ((strip _ _ _ _).1, (pieces _ _ _).2))) z.2 1 a = 0
      rw [bias_apply, Matrix.smul_apply, (v.light _).axial, smul_zero]
    · rw [h.quiet e m p, map_zero]; rfl
  exact (map_synthZ (Matrix.entryLinearMap KC KC 1 a) (fun n => (g n).1 z.2) _).trans
    ((congrFun (synthZ_congr w) _).trans (synthZ_zero _))

omit [ArcTheory] [ElemTheory] in
lemma rescue (z) (a : (machine k Λ i l pin true .send b).1 z ≠ 0) :
    k.c.d.Ap k.c.b 510 z.2.2 := by
  by_contra no
  exact a (Series.zero_at (g := stock k Λ i l pin true .send b) z (fun n m => by
    rw [stock_apply]
    by_cases p : Price (-cap k.c) n
    · have v := (h.sign (s m p) true).rescue rfl z.2
      rw [mill_send]
      simp [beacon, bias_apply, not_ne_iff.mp (mt v no)]
    · rw [h.quiet e m p, map_zero]; rfl))

lemma frame_solve {n} (m : CartInt n) :
    linFrame k i n (machine k Λ i l pin j .solve b) =
      k.castNet i Λ (pitch i l n) (hold pin n) j (linFrame k i n b, (pieces k.c n b).2) := by
  rw [linFrame, h.formula j .solve s e m, mill_solve]
  exact bias_cancel i _ _

lemma frame_send {n} (m : CartInt n) :
    linFrame k i n (machine k Λ i l pin j .send b) =
      (pieces k.c n b).2 • k.mark i Λ (pitch i l n) (hold pin n) j := by
  rw [linFrame, h.formula j .send s e m, mill_send]
  change bias _ _ ((_ : KC) • bias _ _ _) = _
  rw [map_smul, bias_cancel]

lemma ring {n} (m : CartInt n) :
    (pieces k.c n (machine k Λ i l pin j .solve b)).2 =
      k.ring i Λ (pitch i l n) (hold pin n) (linFrame k i n b, (pieces k.c n b).2) := by
  rw [h.formula j .solve s e m]; rfl

lemma equation {n} (m : CartInt n) (p : Plays k.c n) {u} (d : k.c.Halo (k.xSlot i) (u 2)) :
    let a := machine k Λ i l pin j .solve b
    let v := machine k Λ i l pin j .send a
    lightTest ((k.studio Λ).L (linSong k i l n a) u + linSong k i l n b u) =
      lightTest (linSong k i l n v u) := by
  dsimp only [linSong]
  rw [h.frame_solve j s e m, h.frame_send j s (h.legal j .solve s e) m, h.ring j s e m]
  exact (h.reap s m ((p.price h.toValid).mono (by xpay B [])) j
    ((e.series h.toValid).entries m)).equation d

/-! Independence of the reading from the rescue flag. -/

lemma bill :
    (machine k Λ i l pin j .solve b).2 = (machine k Λ i l pin false .solve b).2 := by
  let a j := (machine k Λ i l pin j .solve b).2
  have g j : Clocked k.c (slow k.c (a j)) :=
    slow_clock h.toValid (h.legal j .solve s e).beats
  have w := (g j).ext h.toValid (g false)
    (fun n m => (h.ring j s e m).trans (h.ring false s e m).symm)
  exact funext fun x => (slow_zero (c := k.c) (a j) x).symm.trans
    ((congrFun w (0, x)).trans (slow_zero ..))

end Setup

/-! ## Slow response at a primary -/

def Steady (k : Kiosk) (i : k.Stop) (l : Label) : Prop :=
  ∀ d : K, Price k.c.ω d → Trial k i (pushTone i l d)

lemma Steady.trial (e : Steady k i l) : Trial k i l := pushTone_zero i l ▸ e _ .zero

lemma Planted.steady (h : Planted k) {w} (e : Ringable k i w l) (t : OnePin k w)
    (pos : 0 < l.q) : Steady k i l := by
  intro d p
  have z := (e.shifted IntK.zero .zero p).2.1 ⟨t, rfl⟩
  rw [mul_zero, zero_add] at z
  refine ⟨by rwa [pushTone_q], by rw [pushTone_q]; exact e.bright, ?_, z.ground⟩
  rw [pushTone_eq]
  exact e.key.add (((h.drift i).τ_price.mul p).mono (by xpay B []))

section
variable (k) (Λ : K) (i : k.Stop) (l : Label)

def headlamp : Task → Sector
  | .solve => (k.leader i Λ l, k.ohm i Λ l)
  | .send => (k.mark i Λ l true false, 0)

def pulse (task : Task) (d : K) : Sector :=
  let v := headlamp k Λ i (pushTone i l d) task
  (bias i d v.1, v.2)

lemma pulse_zero (task : Task) :
    pulse k Λ i l task 0 = headlamp k Λ i l task := by
  simp only [pulse, pushTone_zero, bias_zero]

end

def chase (c : Chance) (v : Sector) (a : Rhythm) : Pairing :=
  (fun z => slow c a z.1 • v.1 z.2, fun x => a x * v.2)

lemma pieces_chase (c : Chance) (v : Sector) (a : Rhythm) (n : Pair) :
    pieces c n (chase c v a) = coef c (slow c a) n • v := by
  refine Prod.ext (funext fun z => ?_) ?_
  · exact (map_fourierCoeffZ (LinearMap.toSpanSingleton KC KM (v.1 z))
      (slow c a ∘ wind c) n).symm
  · exact (map_fourierCoeffZ (LinearMap.toSpanSingleton KC KC v.2) (slow c a ∘ wind c) n).symm

lemma pieces_call (c : Chance) (a : Rhythm) (n : Pair) :
    pieces c n (0, a) = coef c (slow c a) n • (0, 1) := by
  have w : chase c (0, 1) a = (0, a) :=
    Prod.ext (funext fun _ => smul_zero _) (funext fun _ => mul_one _)
  rw [← w, pieces_chase]

lemma Legal.call {a} (t : Beats k.c a) : Legal k i true (0, a) :=
  ⟨(Legal.zero (i := i) (pin := true)).reel, t, by simp⟩

lemma Legal.chasing (h : k.c.Valid) {a} {v : Sector} (t : Beats k.c a)
    (w : Draped k i r v.1) : Legal k i true (chase k.c v a) := by
  have g := slow_clock h t
  refine ⟨⟨(LiftsOn.id.fst.post g.lifts).smul (LiftsOn.id.snd.post w.lift),
    fun x => w.smul (slow k.c a x), fun z => ?_⟩, ?_, by simp⟩
  · exact ⟨⟨g.lifts.smul (.const (v.1 z)), fun x => (g.hol x).smul' (.const (v.1 z))⟩,
      fun m x => congrArg (· • v.1 z) (g.deck m x)⟩
  · exact ⟨⟨t.regular.lifts.mul (.const _), fun x => (t.regular.hol x).mul (.const _)⟩,
      fun m x => congrArg (· * v.2) (t.deck m x)⟩

abbrev save (c : Chance) := c.f * c.m.v 234.7
abbrev gain (c : Chance) := c.f * c.m.v 234.5
abbrev shiftPrice (c : Chance) := c.f * c.m.v 234.75

lemma Time.Plays.shift {c : Chance} (h : c.Valid) {n} (e : Plays c n) (z : n.1 = 0) :
    Price (shiftPrice c) (sideband c n) := by
  rw [sideband, z, mul_zero, zero_add]
  exact (h.time.choose_spec.slow_price.mul e.2).mono (by xpay c.y.pos [])

namespace Setup
variable {Λ : K} (h : Setup k Λ)
include h

lemma lamp_solve {P} (s : k.Slot i Λ l true P) :
    headlamp k Λ i l .solve =
      (k.castNet i Λ l true false (0, 1), k.ring i Λ l true (0, 1)) := by
  rw [(h.held s).column, (h.held s).scalar]; rfl

lemma lamp_drape {P} (s : k.Slot i Λ l true P) (task) :
    Draped k i P (headlamp k Λ i l task).1 := by
  cases task with
  | solve =>
    rw [h.lamp_solve s]
    exact (h.reply s false .zero (a := 1) (by simp)).draped
  | send => exact (h.sign s false).draped

lemma lamp_price (t : Trial k i l) (task) :
    Price (-60 * ω) (headlamp k Λ i l task) := by
  have s := h.trial t
  cases task with
  | solve =>
    rw [h.lamp_solve s]
    obtain ⟨w, v⟩ := (h.reply s false .zero (a := 1) (by simp)).price .zero .one
    simpa using w.pair v
  | send => exact ((h.sign s false).price.mono (by xpay B [])).pair .zero

lemma lamp_arc {l : K → Label} (t : ∀ d ∈ delta, Trial k i (l d)) (a : Arc l) (task) (z) :
    Arc (fun d => ((headlamp k Λ i (l d) task).1 z, (headlamp k Λ i (l d) task).2)) := by
  obtain ⟨w, v, u⟩ := h.arc (a := fun _ => 1) t (fun _ _ => .zero) (fun _ _ => ⟨.zero, .one⟩)
    a (fun _ => .const _) (.const _)
  cases task with
  | solve =>
    exact ((w z).pair v).congr (fun d m => by rw [h.lamp_solve (h.trial (t d m))])
  | send => exact (u z).pair (.const 0)

section Drift
variable (t : Steady k i l) (task : Task)
include t

lemma pulse_price {d} (p : Price ω d) :
    Price (-60 * ω) (pulse k Λ i l task d) :=
  let w := h.lamp_price (t d p) task
  (price_bias _ d w.fst).pair w.snd

lemma pulse_arc [ElemTheory] {d : K → K} (a : Arc d) (p : ∀ x ∈ delta, Price ω (d x)) (z) :
    Arc (fun x => ((pulse k Λ i l task (d x)).1 z, (pulse k Λ i l task (d x)).2)) := by
  have v : Arc (fun x => pushTone i l (d x)) := by
    simp only [pushTone_eq]
    zmove [a]
  have w := h.lamp_arc (fun x m => t _ (p x m)) v task z
  have q x (m : x ∈ delta) : Price 0 (d x * k.refrain i z) :=
    ((p x m).mul (h.refrain_price i z)).mono (by xpay B [])
  have g : Arc (fun x => catchUp i (d x) z) :=
    (a.mul (.const _)).phase (fun x m => (q x m).sub (q _ zero_mem_delta))
  exact (g.smul' w.fst).pair w.snd

lemma pulse_delta [ArcTheory] [ElemTheory] {d} (p : Price (shiftPrice k.c) d) :
    Price (save k.c) (pulse k Λ i l task d - headlamp k Λ i l task) := by
  let y := d / mon ω
  have py : Price (shiftPrice k.c - ω) y := p.div (ExactPrice.mon _).low
  have my : y ∈ delta := py.high (by xpay B [])
  let D (x : K) := x * mon ω
  have a : Arc D := Arc.id.mul (.const _)
  have q x (m : x ∈ delta) : Price ω (D x) := by
    simpa [D] using (show High 0 x from m).price.mul (Price.mon ω)
  have g z := (h.pulse_arc t task a q z).price_sub (fun x m =>
    let v := h.pulse_price t task (q x m)
    (v.fst z).pair v.snd) my zero_mem_delta (q := shiftPrice k.c - ω) (by rwa [sub_zero])
  have d0 : D y = d := div_mul_cancel₀ _ (mon_pos _).ne'
  have z : D 0 = 0 := zero_mul _
  simp only [d0, z, pulse_zero] at g
  refine Price.mono (Price.pair (fun z => (g z).fst) (g 0).snd) ?_
  xpay B []

end Drift

variable (s : Rows k Λ i l true)
include s

omit h in
lemma slot_base : k.Slot i Λ l true r := by
  have a := s (n := 0) (.zero) .zero
  simpa [hold, pitch, sideband, pushTone_zero] using a

variable (task : Task)

lemma mill_call {n} (m : CartInt n) (p : Plays k.c n) (z : n.1 = 0) :
    mill k Λ i l true n false task (0, 1) = pulse k Λ i l task (sideband k.c n) := by
  have eq : hold true n = true := by simp [hold, z]
  cases task
  · have sn := s m ((p.price h.toValid).mono (by xpay B []))
    have w : strip k i n (0, 1) = (0, 1) := Prod.ext (map_zero (bias _ _)) rfl
    rw [eq] at sn
    rw [mill_solve, w, eq, pulse, ← pitch, h.lamp_solve sn]
  · rw [mill_send, beacon, eq]
    simp only [one_smul]
    rfl

variable [ArcTheory] [ElemTheory] [FourierTheory] {a : Rhythm} (t : Beats k.c a)
include t

lemma formula_call {n} (m : CartInt n) :
    pieces k.c n (machine k Λ i l true false task (0, a)) =
      coef k.c (slow k.c a) n • pulse k Λ i l task (sideband k.c n) := by
  rw [h.formula false task s (.call t) m, pieces_call, map_smul]
  by_cases v : coef k.c (slow k.c a) n = 0
  · rw [v, zero_smul, zero_smul]
  have p := ((slow_clock h.toValid t).sheet h.toValid).data m v
  have z : n.1 = 0 := by
    by_contra w
    exact v (by rw [coef_slow t m, ite_eq_right w])
  rw [h.mill_call s task m p z]

lemma chasing (st : Steady k i l) {q} (d : Price q a) :
    Price (q + gain k.c) (machine k Λ i l true false task (0, a) -
      chase k.c (headlamp k Λ i l task) a) := by
  have e := (h.legal false task s (.call t)).sub (Legal.chasing h.toValid t
    (h.lamp_drape (slot_base s) task))
  rw [← e.roundtrip h.toValid]
  have v : q + gain k.c ≤ (q + save k.c) - 2 * fee k.c := by
    rw [add_sub_assoc, add_le_add_iff_left]
    xpay B []
  refine ((e.series h.toValid).price_build h.toValid ?_).mono v
  intro n m
  rw [map_sub, h.formula_call s task t m, pieces_chase, ← smul_sub]
  by_cases z : coef k.c (slow k.c a) n = 0
  · rw [z, zero_smul]
    exact .zero
  have w := slow_clock h.toValid t
  have p := (w.sheet h.toValid).data m z
  exact (w.price_coef (fun _ => d _) n).smul
    (h.pulse_delta st task (p.shift h.toValid (by
      by_contra r'
      exact z (by rw [coef_slow t m, ite_eq_right r']))))

omit t in
lemma first :
    machine k Λ i l true false task (0, 1) = chase k.c (headlamp k Λ i l task) 1 := by
  have t : Beats k.c 1 := ⟨⟨.const 1, fun _ => .const 1⟩, fun _ _ => rfl⟩
  refine (h.legal false task s (.call t)).ext h.toValid
    (Legal.chasing h.toValid t (h.lamp_drape (slot_base s) task)) (fun n m => ?_)
  rw [h.formula_call s task t m, pieces_chase]
  by_cases z : n = 0
  · subst n
    simp only [sideband, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, pulse_zero]
  · have v : coef k.c (slow k.c 1) n = 0 :=
      (fourierCoeffZ_const (1 : KC) m).trans (ite_eq_right z)
    rw [v, zero_smul, zero_smul]

end Setup

/-! ## Listening

The yard pairing at the ground sideband reads out the residual on
the slow angle, with a small loss. Fourier transform the reading,
then use shift stability of the column (only the narrow column, not
a broad-forcing response).
-/

namespace Reception
variable (c : Chance)
local notation "τ" => (2 * K.pi)

abbrev period := τ / c.y.time.inherited

/-- Unnormalized spatial pairing. -/
def field (w v : Cloth) : KC :=
  ∫ᶻ y in (0 : K)..c.circuit, ∫ᶻ x in (-1 : K)..1,
    contract (star (w (x, y))) (v (x, y))

/-- Full unnormalized reading, including the inner clock integral. -/
def aerial (w : Cloth) (b : GLine) (s : K) : KC :=
  ∫ᶻ y in (0 : K)..c.circuit, ∫ᶻ x in (-1 : K)..1, ∫ᶻ t in (0 : K)..period c,
    contract (star (w (x, y))) (b ((t, s - c.y.time.slow * t), x, y))

section
omit [Request] [Design] [Forecast]
def cell (w : KM) : KM →ₗ[KC] KC where
  toFun v := contract (star w) v
  map_add' v u := by simp [contract, mul_add, Finset.sum_add_distrib]
  map_smul' a v := by simp [contract, mul_left_comm _ a, ← Finset.mul_sum]

lemma cell_sub (a b v) : cell (a - b) v = cell a v - cell b v := by
  simp [cell, contract, sub_mul, Finset.sum_sub_distrib]

lemma cell_lift {U V : Type} [Reps U V] {w v : U → KM} (h : Lifts w) (g : Lifts v) :
    Lifts (fun u => cell (w u) (v u)) := by
  change Lifts (fun u => contract (star (w u)) (v u))
  have s : Lifts (fun u => star (w u)) := h.linear (starLinearEquiv K (A := KM)).toLinearMap
  unfold contract
  zmove [s, g]

lemma cell_price {p q} {w v} (h : Price p w) (g : Price q v) : Price (p + q) (cell w v) := by
  change Price _ (contract (star w) v)
  unfold contract
  refine .sum (fun _ _ => .sum (fun _ _ => ?_))
  exact (h _ _).conj.mul (g _ _)

lemma mul_int (m : MeasureZ K) (z : KC) (f : K → KC) :
    z * integralZ m f = ∫ᶻ x, z * f x ∂m :=
  map_integralZ m f ((z • (LinearMap.id : KC →ₗ[K] KC)))

variable [GenericTheory]

lemma lift_int {U V : Type} [Reps U V] {m : MeasureZ K} [m.Finite]
    {f : U → K → KC} (h : Lifts (Function.uncurry f)) :
    Lifts (fun u => integralZ m (f u)) :=
  (h.mono (subset_univ _)).integralZ_finite

lemma coeff_int [IntegrationTheory] {m : MeasureZ K} [m.Finite] {f : K → K → KC}
    (h : Lifts (Function.uncurry f)) (n : K) :
    fourierCoeffZ (fun s => integralZ m (f s)) n =
      ∫ᶻ x, fourierCoeffZ (fun s => f s x) n ∂m := by
  simp only [fourierCoeffZ_apply, smul_eq_mul, mul_int]
  refine integralZ_swap_finite ?_
  have t : Lifts (waveZ (-n)) := by
    unfold waveZ KC.wave
    simp only [pairZ_k]
    zmove
  exact (LiftsOn.id.fst.post t).mul (h.mono (subset_univ _))

end

lemma field_sub (a b v) : field c (a - b) v = field c a v - field c b v := by
  unfold field
  simp only [Pi.sub_apply]
  change (∫ᶻ y in (0 : K).._, ∫ᶻ x in (-1 : K)..1, cell (_ - _) (v (x, y))) = _
  simp only [cell_sub, integralZ_sub]; rfl

variable [IntegrationTheory] [GenericTheory]
variable {w : Cloth} {b : GLine}

omit [GenericTheory] in
lemma single [FourierTheory] (w : KM) {f : Pair → KM} (g : Lifts f) (n : K) :
    fourierCoeffZ (fun s => ∫ᶻ t in (0 : K)..period c,
      cell w (f (t, τ * s - c.y.time.slow * t))) n =
      (period c) * cell w (coef c f (0, n)) := by
  have v s : (∫ᶻ t in (0 : K)..period c, cell w (f (t, τ * s - c.y.time.slow * t))) =
      (period c : KC) • fourierCoeffZ (fun t => cell w (f (wind c (t, s)))) 0 := by
    rw [boxZ_eq_unitZ, Cart.content_k, sub_zero, KC.smul_def, smul_eq_mul,
      fourierCoeffZ_zero_index]
    · refine congrArg _ (integralZ_congr (fun t _ => ?_))
      have eq : Cart.boxMap 0 (period c) t = period c * t := by
        change 0 + (period c - 0) * t = _
        rw [zero_add, sub_zero]
      rw [eq]
      rfl
    · refine (cell_lift (.const w) ((LiftsOn.id.pair
        ((LiftsOn.const _).sub ((LiftsOn.const _).mul .id))).post g)).mono (subset_univ _)
  rw [coef, map_fourierCoeffZ, fourierCoeffZ_prod']
  · simp only [v, fourierCoeffZ_smul]
    rfl
  · exact (cell_lift (.const w) (lift_wind.post g)).mono (subset_univ _)

section
variable (h : Lifts w) (g : Lifts b)
include h g

def amp (w : Cloth) (b : GLine) (s y x : K) :=
  ∫ᶻ t in (0 : K)..period c,
    cell (w (x, y)) (b ((t, s - c.y.time.slow * t), x, y))

lemma amp_lift {U V : Type} [Reps U V] {s y x : U → K}
    (ls : Lifts s) (ly : Lifts y) (lx : Lifts x) :
    Lifts (fun z => amp c w b (s z) (y z) (x z)) := by
  refine lift_int (cell_lift
    ((LiftsOn.id.fst.post (lx.pair ly)).post h)
    (((LiftsOn.id.snd.pair ((LiftsOn.id.fst.post ls).sub
      ((LiftsOn.const _).mul (.snd .id)))).pair (LiftsOn.id.fst.post (lx.pair ly))).post g))

lemma lift_aerial : Lifts (aerial c w b) :=
  lift_int (lift_int (amp_lift c h g (.fst (.fst .id)) (.snd (.fst .id)) (.snd .id)))

lemma aerial_coefficient [FourierTheory] (n) :
    fourierCoeffZ (fun s => aerial c w b (τ * s)) n =
      (period c) * field c w (fun z => coef c (spun b z) (0, n)) := by
  unfold aerial field
  rw [coeff_int, mul_int]
  · refine integralZ_congr (fun y _ => ?_)
    rw [coeff_int, mul_int]
    · refine integralZ_congr (fun x _ => ?_)
      exact single c _ ((LiftsOn.id.pair (.const (x, y))).post g) _
    · exact amp_lift c h g ((LiftsOn.const _).mul (.fst .id)) (.const _) (.snd .id)
  · exact lift_int (amp_lift c h g ((LiftsOn.const _).mul (.fst (.fst .id)))
      (.snd (.fst .id)) (.snd .id))

end

lemma field_price {w v : Cloth} (h : Lifts w) (g : Lifts v)
    {p q a} (ann : Price a c.circuit) (u : Price p w) (t : Price q v) :
    Price (a + (p + q)) (field c w v) := by
  refine price_integralZ_finite (by simpa only [boxZ_mass_k, sub_zero])
    ((lift_int (cell_lift ((LiftsOn.id.snd.pair (.fst .id)).post h)
      ((LiftsOn.id.snd.pair (.fst .id)).post g))).mono (subset_univ _)) (fun y _ => ?_)
  rw [← zero_add (p + q)]
  exact price_integralZ_finite (by rw [boxZ_mass_k]; exact Price.one.sub Price.one.neg)
    ((cell_lift ((LiftsOn.id.pair (.const y)).post h)
      ((LiftsOn.id.pair (.const y)).post g)).mono (subset_univ _))
    (fun _ _ => cell_price (u _) (t _))

omit [IntegrationTheory] [GenericTheory] in
lemma aerial_turn (w : Cloth) {b : GLine} (g : ∀ z, Clocked c (spun b z)) {y} (t : Turn y) (s) :
    aerial c w b (s + y) = aerial c w b s := by
  have m : c.Loop (0, y) := by
    constructor
    · simp
    · simpa [Turn] using t
  unfold aerial
  refine integralZ_congr (fun v _ => integralZ_congr (fun x _ => integralZ_congr (fun u _ => ?_)))
  have w := (g (x, v)).deck m (u, s - c.y.time.slow * u)
  simp only [Prod.mk_add_mk, add_zero, sub_add_eq_add_sub, spun, slice] at w
  rw [w]

omit [IntegrationTheory] [GenericTheory] in
lemma wave_move (i : k.Stop) (d w v) :
    field k.c (bias i d w) v = field k.c w (bias i (-d) v) := by
  have a (z) : star (catchUp i d z) = catchUp i (-d) z := by
    rw [catchUp, catchUp, neg_mul, ← KC.conj_phase]; rfl
  refine integralZ_congr (fun y _ => integralZ_congr (fun x _ => ?_))
  simp only [bias_apply, star_smul, a, contract, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

end Reception

/-- Scalar angular coefficients. -/
def beat (a : Rhythm) := fourierCoeffZ (fun s => a (2 * K.pi * s))

lemma piece_snd [FourierTheory] {c : Chance} {b : Pairing} (e : Beats c b.2) {n} (m : CartInt n) :
    (pieces c (0, n) b).2 = beat b.2 n := by
  change coef c (slow c _) _ = _
  rw [coef_slow e (cartInt_prod.mpr ⟨.zero, m⟩), ite_eq_left rfl]; rfl

omit [Request] [Design] [Forecast] in
lemma rhythm_price [FourierTheory] {a : Rhythm} (l : Lifts a)
    (d : ∀ y, Turn y → ∀ x, a (x + y) = a x)
    {p q} (q' : 0 ≤ q)
    (h : ∀ n, CartInt n → beat a n ≠ 0 → Price (-q) n ∧ Price p (beat a n)) :
    Price (p - q) a := by
  have v := tau_price.ne_zero
  let f x := a (2 * K.pi * x)
  have L : Lifts f := ((LiftsOn.const _).mul .id).post l
  have D : PeriodicZ f := by
    intro x y m
    dsimp only [f]
    rw [mul_add, d]
    rw [Turn, mul_div_cancel_left₀ _ v]
    exact cartInt_k.mp m
  have t n m (z : fourierCoeffZ f n ≠ 0) := (h n m z).1
  have z n (m : CartInt n) : Price p (fourierCoeffZ f n) := by
    by_cases w : fourierCoeffZ f n = 0
    · rw [w]; exact .zero
    · exact (h n m w).2
  intro x
  have w := price_synthZ ((lifts_fourierCoeffZ L).mono (subset_univ _)) t z (x / (2 * K.pi))
  have one : Nat.card (Cart.Index K) = 1 := show Nat.card Unit = 1 by simp
  rw [min_eq_left (neg_nonpos.mpr q'), one, Nat.cast_one, one_mul,
    synthZ_fourierCoeffZ L D ⟨_, t⟩] at w
  simpa only [f, mul_div_cancel₀ _ v, ← sub_eq_add_neg] using w

namespace Setup
variable {Λ : K} (h : Setup k Λ)
include h

open Reception
variable [ArcTheory] [ElemTheory] [FourierTheory]
    (s : Rows k Λ i l true)
    {b : GLine} (e : Legal k i true (b, 0))

local notation "R" => Prod.snd (machine k Λ i l true false Task.solve (b, 0))
local notation "W" => k.leader i Λ l
local notation "M" => k.mass i
local notation "C" => k.c.circuit

include s e

lemma read_beat {n} (m : CartInt n) :
    C * (M * beat R n : KC) =
      field k.c (pulse k Λ i l .solve (sideband k.c (0, n))).1 (pieces k.c (0, n) (b, 0)).1 := by
  have m' : CartInt ((0, n) : Pair) := cartInt_prod.mpr ⟨.zero, m⟩
  rw [← piece_snd (h.legal false _ s e).beats m, h.ring false s e m']
  by_cases p : Price (-cap k.c) ((0, n) : Pair)
  · have sn := s m' p
    have on : hold true (0, n) = true := by simp [hold]
    have d := h.drape_strip p ((e.series h.toValid).entries m')
    rw [on] at sn
    have z : (pieces k.c (0, n) (b, 0)).2 = 0 := fourierCoeffZ_zero _
    simp only [z, on, pulse, headlamp]
    rw [wave_move]
    exact ((h.held sn).read d).symm
  · rw [linFrame, h.quiet e m' p, map_zero]
    change C * (M * (k.ring _ _ _ _ 0) : KC) = field _ _ 0
    rw [map_zero, mul_zero, mul_zero]
    simp [field, contract]

lemma hears [IntegrationTheory] [GenericTheory] (t : Steady k i l)
    {p} (v : Price p b) (x : K) :
    Price (p + gain k.c)
      (M * R x - aerial k.c W b x / C / period k.c) := by
  have D : ExactPrice k.c.annFee C := by simpa [Chance.circuit] using h.ann.mul tau_price
  have d : (C : KC) ≠ 0 := D.low.ofK.ne_zero
  have nz : period k.c ≠ 0 := div_ne_zero tau_price.ne_zero (speed_pos h.toValid).ne'
  have nz' : (period k.c : KC) ≠ 0 := by simpa using nz
  let z : KC := (period k.c : KC)⁻¹ * (C : KC)⁻¹
  have w : Draped k i r W := h.lamp_drape (slot_base s) .solve
  have r' := (h.legal false .solve s e).beats
  let err u := (M : KC) • R u - z • aerial k.c W b u
  have target : M * R x - aerial k.c W b x / C / period k.c = err x := by
    simp only [err, z, smul_eq_mul]; ring
  rw [target]
  have cost : p + gain k.c ≤ (save k.c + p) - k.c.η := by
    rw [add_comm (save _), add_sub_assoc, add_le_add_iff_left]
    xpay B []
  refine (rhythm_price (a := err) ?_ ?_ (by xpay B []) ?_ x).mono cost
  · exact ((LiftsOn.const _).smul r'.regular.lifts).sub ((LiftsOn.const _).smul
      (lift_aerial k.c w.lift e.reel.lift))
  · intro y a u
    simp only [err, r'.deck a, aerial_turn k.c W e.reel.clock a]
  · intro n m
    let N : Pair := (0, n)
    let y := pieces k.c N (b, 0)
    let a := sideband k.c N
    let V := (pulse k Λ i l .solve a).1
    have eq : beat err n = field k.c (V - W) y.1 / C := by
      rw [field_sub, show field k.c V y.1 = _ from (h.read_beat s e m).symm]
      simp only [beat, err, fourierCoeffZ_sub, fourierCoeffZ_smul,
        aerial_coefficient k.c w.lift e.reel.lift]
      change M * beat R n - z * (period k.c * field k.c W y.1 : KC) = _
      dsimp only [z]
      unfold beat
      field_simp
    rw [eq]
    intro ne
    have m' : CartInt N := cartInt_prod.mpr ⟨.zero, m⟩
    have yn : y ≠ 0 := by
      intro q
      apply ne
      rw [q]
      change field k.c _ 0 / _ = 0
      simp [field, contract]
    have g := e.series h.toValid
    have p' := g.plays m' yn
    have py : Price p y.1 := (e.price_pieces h.toValid (v.pair .zero) N).fst
    have box := (p'.price h.toValid).mono (q := -cap k.c) (by xpay B [])
    have sn := s m' box
    rw [show hold true N = true by simp [N, hold]] at sn
    have lv : Draped k i r V :=
      h.drape_bias (h.side_price box) (h.lamp_drape sn .solve)
    have pv : Price (save k.c) (V - W) := (h.pulse_delta t .solve (p'.shift h.toValid rfl)).fst
    refine ⟨p'.2, ?_⟩
    have fee := field_price k.c (lv.sub w).lift (g.entries m').sleeve.lift D.price pv py
    simpa using fee.div D.low.ofK

end Setup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider
