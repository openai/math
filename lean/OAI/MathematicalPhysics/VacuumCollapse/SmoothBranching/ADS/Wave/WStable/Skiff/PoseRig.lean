module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWStablePoseLoad

/-!
# Pose variations

Reflecting proof (ADS hstable). Rigging our four charts.

* `Deck.gates`: the excision for these sectors (axially invariant
  sector has two extra gates per chamber, first harmonic has one;
  both also gate the two amplitude rows per ruling).
* `Cast`: an explicit ruling variation in terms of two screen
  profiles; `Float`: testing one ruling on ordinary scale,
  orthogonal to amplitude columns. Sums characterize multi-ruling
  variations (`staves`, `floating`).
* `Rib`: pose motions at ruling (`oar`), chamber (`mast`),
  fleet (`yard`) scale. Their explicit variations;
  identifying the translations (`cueT`, `cueZ`, `cueZc`);
  pole decomposition and phase contrast. Interactions on the
  signature side (`bell`) are diagonal in the ruling;
  Hessian side (`chord`) has the full pair coupling.
* `Shuttle`: the two amplitude columns used in three of our charts;
  scaled detuning estimates for these columns, in particular for
  vertical spins. The horizontal first harmonic has its own choice,
  later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack Mem WGeo Fan Ward
open scoped ComplexConjugate
open WGeo.Pose (major minor)
open scoped Gen

open scoped ZoomCalc.FPrice

-- Internal; same ambient toolkit throughout.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Book] [Block] [Loom] [Through] [WGeo.Prime] [Rotor]
  [Preset] [UniformPair] [MastKit]

namespace Deck
open scoped ZoomCalc.KGrow ZoomCalc.KRing
variable (d : Deck)

def R : Side → pins.V := Pale.R d.k d.b
def P : Side → pins.V := Pale.P d.k d.b
def Free : pins.V → Prop := Pale.Trans d.k d.b

lemma R_thin (i) : Thin (d.R i) := Pale.Theory.thin_R d.ok d.b i
lemma P_thin (i) : Thin (d.P i) := Pale.Theory.thin_P d.ok d.b i

lemma J_R (i) : J (d.R i) = d.P i := rfl
lemma J_P (i) : J (d.P i) = d.R i := Pale.Theory.J_P d.ok d.b i

lemma sharp_R (hz : d.k = 0) (i) : sharp (d.R i) = d.R i := by
  rw [R, Pale.Theory.sharp_R d.ok, hz, neg_zero]
lemma sharp_P (hz : d.k = 0) (i) : sharp (d.P i) = - d.P i := by
  rw [P, Pale.Theory.sharp_P d.ok, hz, neg_zero]

lemma free_def (v) : d.Free v ↔ ∀ i, (d.R i).ip v = 0 ∧ (d.P i).ip v = 0 := Iff.rfl

lemma free_sharp (hz : d.k = 0) (v) (h : d.Free v) : d.Free (sharp v) := by
  rw [d.free_def] at *
  intro i
  have a := FanTheory.ip_sharp (d.R i) v
  have b := FanTheory.ip_sharp (d.P i) v
  rw [d.sharp_R hz, (h i).1, map_zero] at a
  rw [d.sharp_P hz, (h i).2, map_zero, Pins.V.neg_ip, neg_eq_zero] at b
  exact ⟨a,b⟩

variable {ι : Type}

/-- Small-codimension excision with heat bound. -/
structure Gate (U : ι → pins.V) : Prop where
  thin (a) : Thin (U a)
  free (v) : pins.row U v = 0 → d.Free v
  sharp (hz : d.k = 0) (v) : pins.row U v = 0 → pins.row U (sharp v) = 0
  heat (v) (h : pins.row U v = 0) (hv : Thin v) :
    (v.ip (d.play v)).re ≤ 0 ∧ Pale.heat d.k d.b v ≲ₖ[haze] (v.ip (d.play v)).re

lemma Gate.negative {d : Deck} {U : ι → pins.V} (g : d.Gate U)
    (v) (h : pins.row U v = 0) (hv : Thin v) (lv : Low 0 v) :
    TrackBand.Negative d.play v := by
  have hs : Low 0 v.size := by
    rintro ⟨p,hp,hq⟩
    exact lv ⟨p,hp,Pins.V.price_size_iff.mp hq⟩
  obtain ⟨n,b⟩ := g.heat v h hv
  have lo : Low 0 (v.ip (d.play v)).re := by
    kgrow [hs, (Pale.Theory.heat_law d.ok d.b v).2, b, haze_le_thin]
  exact ⟨n.lt_of_ne lo.ne_zero, lo⟩

def count : ℕ := if d.k = 0 then 6 * book.n else 5 * book.n

theorem gates [Fintype ι] (size : Fintype.card ι = d.count) :
    ∃ U : ι → pins.V, d.Gate U := by
  let e : ι ≃ (Side ⊕ Side) ⊕ Chamber × Fin (Pale.holes d.k) :=
    Fintype.equivOfCardEq (by
      simp only [size, Side, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin]
      cases d <;> simp [count, Pale.holes, k] <;> omega)
  obtain ⟨r,t,s,h⟩ := Pale.Theory.confine d.ok d.b
  let w := Sum.elim (Sum.elim d.R d.P) r
  have eye (v) : pins.row (w ∘ e) v = 0 ↔ d.Free v ∧ ∀ a, (r a).ip v = 0 := by
    change (fun a => (w (e a)).ip v) = (fun _ => 0) ↔ _
    rw [funext_iff, e.forall_congr_right (q := fun i => (w i).ip v = 0)]
    rw [Sum.forall, Sum.forall, free_def, forall_and]
    rfl
  refine ⟨w ∘ e, ?_, fun v hv => ((eye _).mp hv).1, ?_, ?_⟩
  · intro a; rw [Function.comp_apply]
    rcases e a with (i|i)|i
    · exact d.R_thin i
    · exact d.P_thin i
    · exact t i
  · intro hz v hv
    obtain ⟨a,b⟩ := (eye _).mp hv
    exact (eye _).mpr ⟨d.free_sharp hz v a, s hz v b⟩
  · intro v hv th
    obtain ⟨a,b⟩ := (eye _).mp hv
    exact h 0 Price.zero v th a b

/-! ## Single-ruling profiles -/

structure Cast (i : Side) (v : pins.V) (x y : Screen) : Prop where
  solo : d.Solo v i
  thin : Thin v
  left : Band 0 x
  right : Band 0 y
  fore : d.fore v i = Pale.ray i d.k d.b x
  rear : d.rear v i = Pale.ray i (-d.k) d.b y

def hoist (i : Side) (x y : Screen) :=
  Pale.liftPair d.k d.b (Pi.single i x) (Pi.single i y)

open Pale (ray)
variable {v w : pins.V} {i j : Side} {x y r s : Screen}

lemma ext (hf : d.fore v = d.fore w) (hr : d.rear v = d.rear w) : v = w := by
  apply Pins.V.ext_ip
  intro t; rw [d.ip, d.ip, hf, hr]

lemma singleBand (i) (hx : Band 0 x) (j : Side) : Band 0 ((Pi.single i x : Side → Screen) j) := by
  by_cases h : j = i
  · rwa [h, Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h]
  exact PhaseBand.zero

lemma ray_zero (i k b) : ray i k b 0 = 0 := by
  have h : packet i k b 0 = 0 := map_zero (packetMap i k b)
  rw [ray_eq, h, smul_zero]

lemma ray_smul (i k b) (a : KC) (x) : ray i k b (a • x) = a • ray i k b x := by
  rw [ray_eq, packet_smul, ray_eq, smul_comm]

lemma ray_ksmul (i k b) (a : K) (x) : ray i k b (a • x) = a • ray i k b x := by
  rw [ray_eq, packet_k, ray_eq, smul_comm]

lemma hoist_ok (i) (hx : Band 0 x) (hy : Band 0 y) :
    d.Cast i (d.hoist i x y) x y := by
  unfold hoist
  obtain ⟨t,e,r,_⟩ := Pale.Theory.lift_law d.ok d.b (singleBand i hx) (singleBand i hy)
  refine ⟨fun j h => ?_, t, hx, hy, ?_, ?_⟩
  · simp only [fore, rear, e, r, Pi.single_eq_of_ne h, ray_zero, and_self]
  · simp only [fore, e, Pi.single_eq_same]
  · simp only [rear, r, Pi.single_eq_same]

namespace Cast
variable {d}

lemma ip (h : d.Cast i v x y) (g : d.Cast i w r s) :
    v.ip w = kip2 x r + kip2 s y := by
  rw [h.solo.ip, h.fore, h.rear, g.fore, g.rear,
    Pale.Theory.kip2_ray i d.ok d.b h.left g.left,
    Pale.Theory.kip2_ray i d.ok.neg d.b g.right h.right]

lemma size (h : d.Cast i v x y) :
    v.size^2 = (knorm2 x)^2 + (knorm2 y)^2 := by
  have e := h.ip h
  rw [v.ip_self, h.left.integrableZ.kip2_self, h.right.integrableZ.kip2_self,
    ← KC.ofK_add, ← KC.ofK_pow] at e
  exact KC.ofK_injective e

lemma cost (h : d.Cast i v x y) {p} (hx : Price p x) (hy : Price p y) : Price p v := by
  rw [← norm_price h.left] at hx
  rw [← norm_price h.right] at hy
  rw [← Pins.V.price_size_iff]
  kgrow [h.size,hx,hy]

lemma budget (h : d.Cast i v x y) {p} (hv : Price p v) : Price p x ∧ Price p y := by
  rw [← Pins.V.price_size_iff] at hv
  rw [← norm_price h.left, ← norm_price h.right]
  constructor <;> kgrow [hv,h.size]

lemma add (h : d.Cast i v x y) (g : d.Cast i w r s) : d.Cast i (v+w) (x+r) (y+s) := by
  refine ⟨fun j hz => ?_, Supported.add h.thin g.thin, h.left.add g.left, h.right.add g.right,
    ?_, ?_⟩
  · simp only [fore_add, rear_add, (h.solo j hz).1, (h.solo j hz).2, (g.solo j hz).1,
      (g.solo j hz).2, add_zero, and_self]
  · rw [fore_add, h.fore, g.fore]
    simp only [ray_eq, packet_add, smul_add]
  · rw [rear_add, h.rear, g.rear]
    simp only [ray_eq, packet_add, smul_add]

lemma smul (h : d.Cast i v x y) (a : KC) :
    d.Cast i (a • v) (a • x) (conj a • y) := by
  refine ⟨fun j hz => ?_, Supported.smul h.thin _, h.left.const_smul a,
    h.right.const_smul (conj a),
    ?_, ?_⟩
  · simp only [fore_smul, rear_smul, (h.solo j hz).1, (h.solo j hz).2, smul_zero, and_self]
  · rw [fore_smul, h.fore, ray_smul]
  · rw [rear_smul, h.rear, ray_smul]

lemma ksmul (h : d.Cast i v x y) (a : K) : d.Cast i (a • v) (a • x) (a • y) := by
  have e : conj (algebraMap K KC a) = algebraMap K KC a := KC.conj_ofK _
  simpa only [e, IsScalarTower.algebraMap_smul] using h.smul (algebraMap K KC a)

lemma neg (h : d.Cast i v x y) : d.Cast i (-v) (-x) (-y) := by
  simpa using h.ksmul (-1)

lemma sub (h : d.Cast i v x y) (g : d.Cast i w r s) : d.Cast i (v-w) (x-r) (y-s) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma spark (h : d.Cast i v x y) : d.Cast i (J v) x (-y) := by
  refine ⟨fun j hz => ?_, h.thin.J, h.left, h.right.neg, ?_, ?_⟩
  · simp only [fore_J, rear_J, (h.solo j hz).1, (h.solo j hz).2, neg_zero, and_self]
  · rw [fore_J, h.fore]
  · rw [rear_J, h.rear]
    simpa using (ray_smul i _ _ (-1) y).symm

lemma hoist_eq (h : d.Cast i v x y) : v = d.hoist i x y := by
  have g := d.hoist_ok i h.left h.right
  apply d.ext <;> funext j <;> by_cases hj : j = i
  · rw [hj, h.fore, g.fore]
  · rw [(h.solo j hj).1, (g.solo j hj).1]
  · rw [hj, h.rear, g.rear]
  · rw [(h.solo j hj).2, (g.solo j hj).2]

lemma real (h : d.Cast i v x x) (hz : d.k = 0) : sharp v = v := by
  rw [h.hoist_eq]
  have a := singleBand i h.left
  rw [hoist, (Pale.Theory.lift_law d.ok d.b a a).2.2.2.2.1, hz, neg_zero]

lemma dipole (h : d.Cast i v x y) (hz : d.b = false)
    (hv : Price 0 v) (hx : Price 0.9 (x ∘ yflip + x)) (hy : Price 0.9 (y ∘ yflip + y)) :
    Pale.Dipole d.k v := by
  rw [h.hoist_eq, hoist, hz]
  refine ⟨_, _, rfl, fun j => ?_⟩
  by_cases e : j = i
  · obtain ⟨px,py⟩ := h.budget hv
    rw [e, Pi.single_eq_same, Pi.single_eq_same]
    exact ⟨⟨h.left,px⟩,⟨h.right,py⟩,hx,hy⟩
  · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e]
    rw [show (0 : Screen) ∘ yflip = 0 from rfl, add_zero]
    exact ⟨⟨PhaseBand.zero, .zero⟩,⟨PhaseBand.zero, .zero⟩,.zero,.zero⟩

end Cast

/-! ## Basic amplitudes -/

lemma cast_R (i) : d.Cast i (d.R i) (half • Pale.seed i) (half • Pale.seed i) :=
  d.hoist_ok i ((seed_band i).const_smul half) ((seed_band i).const_smul half)

lemma cast_P (i) : d.Cast i (d.P i) (half • Pale.seed i) (-(half • Pale.seed i)) :=
  (d.cast_R i).spark

lemma R_R (i j) : (d.R i).ip (d.R j) = if i = j then 1 else 0 :=
  Pale.Theory.ip_R d.ok d.b i j

lemma P_P (i j) : (d.P i).ip (d.P j) = if i = j then 1 else 0 :=
  Pale.Theory.ip_P d.ok d.b i j

lemma R_P (i j) : (d.R i).ip (d.P j) = 0 :=
  Pale.Theory.ip_R_P d.ok d.b i j

lemma P_R (i j) : (d.P i).ip (d.R j) = 0 := by rw [← Pins.V.conj_ip, d.R_P, map_zero]

lemma bell_R (i) (v) : bell (d.R i) v = (d.P i).ip v := by
  rw [bell_def, ← bellHerm.ip, d.J_R]

lemma bell_P (i) (v) : bell (d.P i) v = (d.R i).ip v := by
  rw [bell_def, ← bellHerm.ip, d.J_P]

@[scoped fprice] lemma R_cost (i) : Price 0 (d.R i) :=
  (d.cast_R i).cost (by fprice) (by fprice)

@[scoped fprice] lemma P_cost (i) : Price 0 (d.P i) := J_cost (d.R_cost i)

variable {d}

lemma Solo.ip_zero (h : d.Solo v i) (g : d.Solo w j) (hne : i ≠ j) : v.ip w = 0 := by
  rw [h.ip, (g i hne).1, (g i hne).2, kip2_zero_right, kip2_zero_left, add_zero]

lemma Solo.free_iff (h : d.Solo v i) :
    d.Free v ↔ (d.R i).ip v = 0 ∧ (d.P i).ip v = 0 := by
  rw [free_def]
  refine ⟨fun hv => hv i, fun hv j => ?_⟩
  by_cases e : j = i
  · exact e.symm ▸ hv
  exact ⟨(d.cast_R j).solo.ip_zero h e, (d.cast_P j).solo.ip_zero h e⟩

lemma Cast.ip_R (h : d.Cast i v x y) :
    (d.R i).ip v = ↑half * (kip2 (Pale.seed i) x + kip2 y (Pale.seed i)) := by
  rw [(d.cast_R i).ip h, kipK_left, kipK_right, mul_add]

lemma Cast.ip_P (h : d.Cast i v x y) :
    (d.P i).ip v = ↑half * (kip2 (Pale.seed i) x - kip2 y (Pale.seed i)) := by
  rw [(d.cast_P i).ip h, kipK_left, kip2_neg_right, kipK_right, mul_sub, sub_eq_add_neg]

lemma Cast.free (h : d.Cast i v x y) (hv : d.Free v) :
    kip2 (Pale.seed i) x = 0 ∧ kip2 y (Pale.seed i) = 0 := by
  obtain ⟨a,b⟩ := h.solo.free_iff.mp hv
  rw [h.ip_R] at a
  rw [h.ip_P] at b
  constructor <;> kring [a, b, half_sq]

lemma Solo.ksmul (h : d.Solo v i) (c : K) : d.Solo (c • v) i := by
  intro j hj
  simp only [fore_ksmul, rear_ksmul, (h j hj).1, (h j hj).2, smul_zero, and_self]

lemma profiles (d : Deck) (hv : Thin v) :
    ∃ x y : Side → Screen, (∀ i, Band 0 (x i)) ∧ (∀ i, Band 0 (y i)) ∧
      (∀ i, d.fore v i = ray i d.k d.b (x i)) ∧
      (∀ i, d.rear v i = ray i (-d.k) d.b (y i)) := by
  obtain ⟨x,y,hx,hy,rfl⟩ := Pale.Theory.rays d.ok d.b v hv
  obtain ⟨_,f,r,_⟩ := Pale.Theory.lift_law d.ok d.b hx hy
  exact ⟨x,y,hx,hy,congrFun f,congrFun r⟩

lemma Solo.cast (h : d.Solo v i) (hv : Thin v) : ∃ x y, d.Cast i v x y := by
  obtain ⟨_, _, hx, hy, hf, hr⟩ := d.profiles hv
  exact ⟨_, _, h, hv, hx i, hy i, hf i, hr i⟩

lemma Solo.ip_sum {W : Side → pins.V} (h : d.Solo v i) (g : ∀ j, d.Solo (W j) j) :
    v.ip (∑ j, W j) = v.ip (W i) := by
  rw [Pins.V.ip_sum, Fintype.sum_eq_single i]
  exact fun j hj => h.ip_zero (g j) hj.symm

theorem staves (d : Deck) (hv : Thin v) {p} (pv : Price p v) :
    ∃ W : Side → pins.V, v = ∑ i, W i ∧ ∀ i,
      d.Solo (W i) i ∧ Thin (W i) ∧ Price p (W i) := by
  obtain ⟨x,y,hx,hy,f,r⟩ := d.profiles hv
  let W (i) := d.hoist i (x i) (y i)
  have g (i) : d.Cast i (W i) (x i) (y i) := d.hoist_ok _ (hx i) (hy i)
  have e : v = ∑ i, W i := by
    apply d.ext <;> funext i
    · rw [fore_sum, Fintype.sum_eq_single i, (g i).fore, f]
      exact fun j h => ((g j).solo i h.symm).1
    · rw [rear_sum, Fintype.sum_eq_single i, (g i).rear, r]
      exact fun j h => ((g j).solo i h.symm).2
  refine ⟨W, e, fun i => ⟨(g i).solo, (g i).thin, ?_⟩⟩
  have h : (W i).ip v = (W i).ip (W i) := e.symm ▸ (g i).solo.ip_sum (fun j => (g j).solo)
  have g := (W i).cs v
  rw [h, Pins.V.ip_self] at g
  rw [← Pins.V.price_size_iff] at pv ⊢
  kgrow [pv, g]

/-- Test of one transverse ruling on unit scale. -/
structure Float (d : Deck) (i : Side) (v : pins.V) : Prop where
  solo : d.Solo v i
  thin : Thin v
  price : Price 0 v
  free : d.Free v

lemma floating (h : d.Free v) (hv : Thin v) (pv : Price 0 v) :
    ∃ W : Side → pins.V, v = ∑ i, W i ∧ ∀ i, d.Float i (W i) := by
  obtain ⟨W,rfl,g⟩ := d.staves hv pv
  refine ⟨W,rfl,fun i => ⟨(g i).1, (g i).2.1, (g i).2.2, (g i).1.free_iff.mpr ?_⟩⟩
  rw [← (d.cast_R i).solo.ip_sum (fun j => (g j).1), ← (d.cast_P i).solo.ip_sum (fun j => (g j).1)]
  exact (d.free_def _).mp h i

/-- A test using just one ruling suffices. -/
lemma floating_cost (h : d.Free v) (hv : Thin v) (pv : Price 0 v) (t : Tap) {p}
    (g : ∀ i x, d.Float i x → Price p (t.tone w x)) : Price p (t.tone w v) := by
  obtain ⟨_,rfl,e⟩ := floating h hv pv
  rw [Tap.sumR]
  exact Price.sum (fun i _ => g i _ (e i))

lemma Float.profiles (h : d.Float i v) :
    ∃ x y, d.Cast i v x y ∧ Sideband.Fit x ∧ Sideband.Fit y := by
  obtain ⟨_, _, c⟩ := h.solo.cast h.thin
  obtain ⟨px,py⟩ := c.budget h.price
  exact ⟨_, _, c, ⟨c.left, px⟩, ⟨c.right, py⟩⟩

end Deck

open Deck

/-! ## Pose motions -/

/-- Ruling and chamber motion tags, assigned to their decks. -/
inductive Rib : Deck → Type where
  | T : Rib still
  | D : Rib still
  | Zc : Rib reach
  | Bc : Rib reach
  | Z : Rib list
  | B : Rib list
  | Tilt : Rib shear

namespace Rib

variable {m : Deck}

def gen : {m : Deck} → Rib m → Gen
  | _, T => .time
  | _, D => .dilation
  | _, Zc => .x true
  | _, Bc => .heel true
  | _, Z => .z
  | _, B => .boost
  | _, Tilt => .tilt true

variable (q : Rib m)

lemma step : q.gen.step = m.k := by cases q <;> rfl
lemma parity : q.gen.change true = m.b := by cases q <;> rfl

/-- Generator on a single ruling. -/
def oar (i : Side) := m.hoist i (spar i q.gen) (spar i q.gen.twin)

/-- Generator on a chamber. -/
def mast (i : Chamber) := q.oar (major i) + q.oar (minor i)

/-- Generator on the fleet. -/
def yard := ∑ i, q.mast i

lemma cast (i) : m.Cast i (q.oar i) (spar i q.gen) (spar i q.gen.twin) :=
  m.hoist_ok i (spar_band ..) (spar_band ..)

lemma solo (i) : m.Solo (q.oar i) i := (q.cast i).solo

lemma thin (i) : Thin (q.oar i) := (q.cast i).thin
lemma mast_thin (i) : Thin (q.mast i) := Supported.add (q.thin _) (q.thin _)

@[scoped fprice] lemma oar_cost (i) : Price (-pitch) (q.oar i) :=
  (q.cast i).cost (spar_price i _) (spar_price i _)
@[scoped fprice] lemma mast_cost (i) : Price (-pitch) (q.mast i) := by
  unfold mast
  fprice

lemma fore (i) : m.fore (q.oar i) i = motion i q.gen := by
  rw [(q.cast i).fore]
  simpa only [step, parity] using spar_ray i q.gen
lemma rear (i) : m.rear (q.oar i) i = motion i q.gen.twin := by
  rw [(q.cast i).rear]
  simpa only [Gen.twin_step, Gen.twin_change, step, parity] using spar_ray i q.gen.twin

lemma yard_sum : q.yard = ∑ i, q.oar i := (ruling_sum _).symm

lemma fore_yard (i) : m.fore q.yard i = motion i q.gen := by
  rw [yard_sum, fore_sum, Fintype.sum_eq_single i, fore]
  exact fun j h => ((q.solo j) i h.symm).1

lemma rear_yard (i) : m.rear q.yard i = motion i q.gen.twin := by
  rw [yard_sum, rear_sum, Fintype.sum_eq_single i, rear]
  exact fun j h => ((q.solo j) i h.symm).2

lemma cueT : still.Cue T.yard := by
  simp only [Cue, notch]
  exact ⟨funext T.fore_yard, funext T.rear_yard⟩

lemma cueZ : list.Cue Z.yard := by
  simp only [Cue, notch]
  exact ⟨funext Z.fore_yard, funext Z.rear_yard⟩

lemma cueZc : reach.Cue Zc.yard := by
  simp only [Cue, notch]
  exact ⟨funext Zc.fore_yard, funext Zc.rear_yard⟩

variable {i j : Side} {v : pins.V}

lemma cross (hv : m.Solo v j) (hne : i ≠ j) :
    chord m (q.oar i) v =
      twine 0 (X j) (m.fore v j) (m.rear v j) (X i) (motion i q.gen.twin) (motion i q.gen) := by
  rw [(q.solo i).cross hv hne, fore, rear]

lemma paired (q' : Rib m) (hne : i ≠ j) :
    chord m (q.oar i) (q'.oar j) =
      twine 0 (X j) (motion j q'.gen) (motion j q'.gen.twin)
        (X i) (motion i q.gen.twin) (motion i q.gen) := by
  rw [q.cross (q'.solo j) hne, fore, rear]

lemma row (i) (v) :
    bell (q.oar i) v =
      kip2 (motion i q.gen) (m.fore v i) - kip2 (m.rear v i) (motion i q.gen.twin) := by
  rw [(q.solo i).ring, fore, rear]

lemma t_row (i) (v) : bell (T.oar i) v = -KC.I *
    vary (field 1) (X i) (still.fore v i) (still.rear v i) := by
  rw [row, ← KC.conj_I]
  exact Bolt.t.measure ..

lemma z_row (i) (v) : bell (Z.oar i) v = KC.I *
    vary (field (flag liftZ)) (X i) (list.fore v i) (list.rear v i) := by
  rw [row]
  have e := Bolt.z.measure (X i) (list.fore v i) (list.rear v i)
  simp only [Bolt.hum, map_neg, KC.conj_I, neg_neg] at e
  exact e

lemma zc_row (i) (v) : bell (Zc.oar i) v = KC.I *
    vary (field (flag (circ false))) (X i) (reach.fore v i) (reach.rear v i) := by
  rw [row]
  have e := (Bolt.x true).measure (X i) (reach.fore v i) (reach.rear v i)
  simp only [Bolt.hum, map_neg, KC.conj_I, neg_neg] at e
  exact e

lemma zc_null (i) : bell (Zc.oar i) (Zc.oar i) = 0 := by
  rw [zc_row, fore, rear]
  exact mul_eq_zero_of_right _ ((Bolt.x true).empty ..)

lemma sharp_oar (hz : m.k = 0) (i) :
    sharp (q.oar i) = q.oar i := by
  have h : q.gen.twin = q.gen := by
    cases q <;> first | rfl | exact False.elim (one_ne_zero hz)
  have e := q.cast i
  rw [h] at e
  exact e.real hz

lemma sharp_mast (hz : m.k = 0) (i) : sharp (q.mast i) = q.mast i := by
  rw [mast, FanTheory.sharp_add, q.sharp_oar hz, q.sharp_oar hz]

lemma self_zero (hz : m.k = 0) (i) :
    bell (q.oar i) (q.oar i) = 0 := by
  have h : q.gen.twin = q.gen := by
    cases q <;> first | rfl | exact False.elim (one_ne_zero hz)
  rw [row, fore, rear, h, sub_self]

lemma mast_bell (hv : m.Solo v i) (j : Chamber) :
    bell (q.mast j) v = if j = i.1 then bell (q.oar i) v else 0 := by
  rw [mast, Tap.addL]
  split
  · subst j
    rcases i with ⟨i,_|_⟩
    · rw [(q.solo (minor i)).bell_zero hv (by simp [minor]), add_zero]; rfl
    · rw [(q.solo (major i)).bell_zero hv (by simp [major]), zero_add]; rfl
  · rename_i e
    have h : major j ≠ i := fun h => e (congrArg Prod.fst h)
    have g : minor j ≠ i := fun h => e (congrArg Prod.fst h)
    rw [(q.solo _).bell_zero hv h, (q.solo _).bell_zero hv g, zero_add]

lemma mast_pair (q' : Rib m) (i j) :
    bell (q.mast i) (q'.mast j) = if i = j then
      bell (q.oar (major j)) (q'.oar (major j)) + bell (q.oar (minor j)) (q'.oar (minor j))
      else 0 := by
  rw [show q'.mast j = _ + _ from rfl, Tap.addR, mast_bell _ (q'.solo _), mast_bell _ (q'.solo _)]
  by_cases e : i = j <;> simp only [major, minor, e, ↓reduceIte, add_zero]

/-- Coefficient of the phase column in the pole term. -/
def lead (i : Side) : KC :=
  plume * q.gen.pole i * freq i 0 * gain i / half

def wake (i : Side) : pins.V := q.oar i - q.lead i • m.P i

lemma twin_pole (g : Gen) (i) : g.twin.pole i = -conj (g.pole i) := by
  cases g <;> simp [Gen.pole, Gen.twin, shade_not]

lemma twin_loss (g : Gen) : g.twin.loss = g.loss := by cases g <;> rfl

def ripple (g : Gen) (i : Side) : Screen :=
  spar i g - (plume * g.pole i * freq i 0) • stock i

lemma cast_wake (i) : m.Cast i (q.wake i) (ripple q.gen i) (ripple q.gen.twin i) := by
  apply (q.cast i).sub
  rw [stock, ← IsScalarTower.algebraMap_smul KC (gain i), KC.algebraMap_apply,
    smul_smul, smul_smul]
  let s := (m.cast_P i).smul (q.lead i)
  rw [← IsScalarTower.algebraMap_smul KC half, KC.algebraMap_apply, ← neg_smul,
    smul_smul, smul_smul] at s
  have e : q.lead i * ↑half = plume * q.gen.pole i * freq i 0 * gain i :=
    div_mul_cancel₀ _ half_cost.ofK.ne_zero
  have e' : conj (q.lead i) * -↑half = plume * q.gen.twin.pole i * freq i 0 * gain i := by
    rw [mul_neg, ← KC.conj_ofK half, ← map_mul, e, twin_pole]
    simp
  rwa [e, e'] at s

lemma wake_cost (i) : Price (pitch - q.gen.loss) (q.wake i) :=
  (q.cast_wake i).cost (spar_braid i q.gen)
    (by simpa only [twin_loss, ripple] using spar_braid i q.gen.twin)

@[scoped fprice] lemma wake_price (i) : Price 0 (q.wake i) :=
  (q.wake_cost i).mono (sub_nonneg.mpr q.gen.loss_range.2)

lemma wake_oar (i) : q.oar i = q.wake i + q.lead i • m.P i :=
  (sub_add_cancel ..).symm

lemma mast_bell_cost (h : m.Free v) (pv : Price 0 v) (i) :
    Price 0 (bell (q.mast i) v) := by
  have g (j) : Price 0 (bell (q.oar j) v) := by
    rw [wake_oar, Tap.addL, Tap.sL, Deck.bell_P, ((m.free_def _).mp h j).1, mul_zero, add_zero]
    fprice [pv]
  rw [mast, Tap.addL]
  exact (g _).add (g _)

lemma R_contrast (i) :
    Price (3*pitch - q.gen.loss) ((m.R i).ip (q.oar i) -
      half * (plume * (q.gen.pole i * q.gen.step) * gain i)) := by
  rw [(q.cast i).ip_R, ← mul_sub]
  fprice [spar_contrast i q.gen]

lemma R_contrast_price (i) : Price pitch ((m.R i).ip (q.oar i)) := by
  rw [← sub_add_cancel ((m.R i).ip _) _]
  apply Price.add ((q.R_contrast i).mono (by linarith [pitch_pos,q.gen.loss_range.2]))
  fprice [step_price q.gen]

lemma oar_vertical (h : m.b = false) (i) : Price 0 (q.oar i) := by
  have a : q.gen.Vertical := (parity q).trans h
  have e : q.lead i = 0 := by simp [lead, Gen.vertical_pole a]
  rw [wake_oar, e, zero_smul, add_zero]
  exact q.wake_price i

lemma dipole (hv : q.gen.Vertical) (i) : Pale.Dipole m.k (q.oar i) := by
  have a : m.b = false := by
    rw [← parity q]
    exact hv
  have g : q.gen.twin.Vertical := by unfold Gen.Vertical; rw [Gen.twin_change]; exact hv
  exact (q.cast i).dipole a (q.oar_vertical a i) ((spar_parity i hv).mono slack.le)
    ((spar_parity i g).mono slack.le)

/-! ## Using chamber sums -/

lemma tap_mast_left (t : Tap) (i v) :
    t.tone (q.mast i) v =
      t.tone (q.oar (major i)) v + t.tone (q.oar (minor i)) v :=
  Tap.addL ..

lemma tap_mast_right (t : Tap) (i v) :
    t.tone v (q.mast i) =
      t.tone v (q.oar (major i)) + t.tone v (q.oar (minor i)) :=
  Tap.addR ..

lemma backhaul (i v) :
    chord m (q.mast i) v = chord m q.yard v -
      ∑ j ∈ Finset.univ.erase i, chord m (q.mast j) v := by
  rw [yard, Tap.sumL, eq_sub_iff_add_eq]
  exact Finset.add_sum_erase _ (fun j => chord m (q.mast j) v) (Finset.mem_univ i)

lemma back_cost (i) {p}
    (tot : Price p (chord m q.yard v))
    (off : ∀ j ≠ i, Price p (chord m (q.mast j) v))
    (j) : Price p (chord m (q.mast j) v) := by
  by_cases e : j = i
  · rw [e, backhaul]
    exact tot.sub (Price.sum fun j h => off j (Finset.mem_erase.mp h).1)
  exact off _ e

end Rib

/-! ## The two scales of the amplitude columns -/

namespace Shuttle
open Sum (inl inr)
open Matrix

abbrev Zip := Side ⊕ Side

lemma card : Fintype.card Zip = 4*book.n := by simp [Zip, Side]; omega

/-- Signature matrix on the extra columns. -/
def snap : Matrix Zip Zip ℂ :=
  fromBlocks 0 (diagonal fun _ => Complex.I) (diagonal fun _ => -Complex.I) 0

lemma snap_det : snap.det ≠ 0 := by
  have h : snap * snap = 1 := by
    simp [snap, fromBlocks_multiply, diagonal_mul_diagonal]
  intro e
  have g := congrArg det h
  simp [det_mul, e] at g

variable (d : Deck) (s : ℝ)

def amp : Zip → pins.V :=
  Sum.elim
    (fun i => mon s • d.R i)
    (fun i => KC.I • (mon (-s) • d.P i))

lemma thin (i) : Thin (amp d s i) := by
  cases i with
  | inl i => exact Supported.ksmul (d.R_thin i) _
  | inr i => exact Supported.smul (Supported.ksmul (d.P_thin i) _) _

lemma price (hs : |s| ≤ 10) (i) : Price (-10) (amp d s i) := by
  cases i <;> simp only [amp, Sum.elim_inl, Sum.elim_inr] <;> fprice with [hs]

lemma sharp_amp (hz : d.k = 0) (i) : sharp (amp d s i) = amp d s i := by
  rcases i with i|i
  · simp [amp, sharp_ksmul, d.sharp_R hz]
  · simp [amp, FanTheory.sharp_smul, sharp_ksmul, d.sharp_P hz]

lemma off {v} (hv : d.Free v) (i) : bell (amp d s i) v = 0 := by
  rcases i with i|i <;> obtain ⟨a,b⟩ := (d.free_def _).mp hv i <;>
    simp [amp, Tap.kL, Tap.sL, d.bell_R, d.bell_P, a, b]

lemma sig_shadow (i j) : Shadows (bell (amp d s i) (amp d s j)) (snap i j) := by
  rcases i with i|i <;> rcases j with j|j <;>
    simp [amp, Tap.kL, Tap.kR, Tap.sL, Tap.sR, d.bell_R, d.bell_P, d.R_P, d.P_R, d.R_R, d.P_P,
      mon_neg, snap, diagonal_apply]

  · exact .zero
  · rw [inv_mul_cancel₀ (ExactPrice.mon s).ofK.ne_zero, mul_one]
    split
    · exact .I
    · exact .zero
  · rw [mul_left_comm, mul_inv_cancel₀ (ExactPrice.mon s).ofK.ne_zero, mul_one]
    split
    · exact .neg .I
    · exact .zero
  · exact .zero

/-! ### Vertical scales -/

abbrev spin := amp d 0.62

lemma spin_cost (i) : Price (-10) (spin d i) := price d _ (by norm_num) i

variable {d} (h : d.b = false)
include h

lemma p_oar (q : Rib d) (i j) : Price (2*pitch) (bell (d.P i) (q.oar j)) := by
  by_cases e : i = j
  · subst j
    rw [d.bell_P]
    have a : q.gen.Vertical := (q.parity).trans h
    have g := q.R_contrast i
    rw [Gen.vertical_pole a, zero_mul, mul_zero, zero_mul, mul_zero, sub_zero] at g
    exact g.mono (by linarith [q.gen.loss_range.2])
  rw [(d.cast_P i).solo.bell_zero (q.solo j) e]
  exact Price.zero

lemma spin_oar (q : Rib d) (i j) : Price 0.62 (bell (spin d i) (q.oar j)) := by
  rcases i with i|i
  · rw [spin, amp, Sum.elim_inl, Tap.kL]
    fprice [q.oar_vertical h j]
  · rw [spin, amp, Sum.elim_inr, Tap.sL, Tap.kL]
    fprice [p_oar h q i j] with [range.1]

lemma spin_mast (q : Rib d) (i j) : Price 0.62 (bell (spin d i) (q.mast j)) := by
  rw [q.tap_mast_right]
  exact (spin_oar h q i _).add (spin_oar h q i _)

omit h in
private lemma rotation (d : Deck) : Pale.Spin 0 d.k :=
  Pale.Theory.spin Price.zero d.ok (by cases d <;> simp [k])

lemma spin_mixed {v} (hv : d.Free v) (tv : Thin v) (pv : Price 0 v) (i) :
    Price 1.2 ((spin d i).ip (d.play v)) := by
  unfold Free at hv
  rw [h] at hv
  rcases i with i|i
  · rw [spin, amp, Sum.elim_inl, Pins.V.ksmul_ip, R, play, h]
    fprice [((rotation d).cross i v tv hv pv).1]
  · rw [spin, amp, Sum.elim_inr, Pins.V.smul_ip, Pins.V.ksmul_ip, P, play, h]
    have g : Price (2*pitch) _ := ((rotation d).cross i v tv hv pv).2
    fprice [g] with [range.1]

lemma dipole_spin (q : Rib d) (j i) :
    High (1.5*pitch) ((q.mast j).ip (d.play (spin d i))) := by
  have g (l) : High (1.5*pitch) ((q.oar l).ip (d.play (spin d i))) := by
    have dip := q.dipole (q.parity.trans h) l
    rw [← d.herm.conj_ip]
    rcases i with i|i
    · rw [spin, amp, Sum.elim_inl, Pins.V.ksmul_ip, R, play, h]
      fprice [((rotation d).dipole i _ dip).2.2.1] with [range.2]
    · rw [spin, amp, Sum.elim_inr, Pins.V.smul_ip, Pins.V.ksmul_ip, P, play, h]
      have e : Price (2*pitch+0.9) _ := ((rotation d).dipole i _ dip).2.2.2
      fprice [e] with [pitch_pos]
  rw [Rib.mast, Pins.V.add_ip]
  exact (g _).add (g _)

omit h
private def drag (d : Deck) (c : K) (x y : pins.V) := x.ip (d.play y) - c * bell x y

private lemma drag_flip (c x y) : conj (drag d c x y) = drag d c y x := by
  simp only [drag, map_sub, map_mul, d.herm.conj_ip, Tap.flip, KC.conj_ofK]

private lemma drag_mul (c a x y) :
    drag d c (a • x) y = conj a * drag d c x y := by
  rw [drag, Pins.V.smul_ip, Tap.sL, drag, mul_sub, mul_left_comm]

private lemma drag_right (c a x y) :
    drag d c x (a • y) = a * drag d c x y := by
  rw [← drag_flip, drag_mul, map_mul, starRingEnd_self_apply, drag_flip]

private lemma drag_k (c a : K) (x y) : drag d c (a • x) y = a * drag d c x y := by
  rw [← IsScalarTower.algebraMap_smul KC, drag_mul, KC.algebraMap_apply, KC.conj_ofK]

private lemma drag_k' (c a : K) (x y) : drag d c x (a • y) = a * drag d c x y := by
  rw [← IsScalarTower.algebraMap_smul KC, drag_right, KC.algebraMap_apply]

include h

lemma spin_speed (i) : ∃ c : K, Price (2*pitch) c ∧ ∀ j,
    High (2*pitch) ((spin d i).ip (d.play (spin d j)) - c * bell (spin d i) (spin d j)) := by
  obtain ⟨w,g,r⟩ := (rotation d).rp
  let a i := plank * d.k * w i
  have cost (i) : Price (2*pitch) (a i) := by
    have k0 : Price 0 d.k := by cases d <;> simp only [k] <;> fprice
    unfold a; fprice [k0, Drifting.cost g i]
  have rp (i j k) (hk : i = j → k = i) :
      Price (2*pitch+0.9) (drag d (a k) (d.R i) (d.P j)) := by
    rw [drag, bell_R, P_P, R, P, play, h]
    split
    · rename_i e; rw [mul_one, hk e]
      simpa only [ite_eq_left e] using r i j
    · rename_i e
      simpa only [ite_eq_right e, KC.ofK_zero, mul_zero] using r i j
  refine ⟨_, cost (Sum.elim id id i), fun j => ?_⟩
  rw [← drag]
  rcases i with i|i <;> rcases j with j|j <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, spin, amp]
  · have g : Price 0.9 (drag d (a i) (d.R i) (d.R j)) := by
      rw [drag, bell_R, P_R, mul_zero, sub_zero, R, play, h]
      exact (rotation d).rr i j
    rw [drag_k, drag_k']
    fprice [g] with [range.2]
  · rw [drag_k, drag_right, drag_k']
    fprice [rp i j i (fun _ => rfl)]
  · rw [drag_mul, drag_k, drag_k', ← drag_flip]
    fprice [rp j i i Eq.symm]
  · have g : Price (4*pitch) (drag d (a i) (d.P i) (d.P j)) := by
      rw [drag, bell_P, R_P, mul_zero, sub_zero, P, play, h]
      exact (rotation d).pp i j
    rw [drag_mul, drag_right, drag_k, drag_k']
    fprice [g] with [range.1]

omit h

/-! ### Still-deck scales -/

abbrev phase := amp still 6

private def coeff (i : Side) : K := half * (knorm2 (X i))⁻¹

private lemma Pslots (i : Side) :
    still.fore (still.P i) i = coeff i • X i ∧
    still.rear (still.P i) i = -(coeff i • X i) := by
  have r := Pale.Theory.ray_seed i
  rw [(still.cast_P i).fore, (still.cast_P i).rear, k, b, neg_zero,
    ← neg_smul, ray_ksmul, ray_ksmul, r, neg_smul, smul_smul]
  exact ⟨rfl,rfl⟩

lemma phase_silent (i v) : chord still (still.P i) v = 0 := by
  apply still.hush _ _ (fun j => (if j = i then (coeff i : KC) else 0))
  · funext j
    split
    · subst j
      rw [(Pslots i).1, ← KC.algebraMap_apply, IsScalarTower.algebraMap_smul]
    · rename_i e
      rw [((still.cast_P i).solo j e).1, zero_smul]
  · funext j
    split
    · subst j
      rw [(Pslots i).2, KC.conj_ofK, neg_smul, ← KC.algebraMap_apply,
        IsScalarTower.algebraMap_smul]
    · rename_i e
      rw [((still.cast_P i).solo j e).2, map_zero, neg_zero, zero_smul]

lemma phase_bell_oar (q : Rib still) (i j) : bell (still.P i) (q.oar j) = 0 := by
  by_cases e : i = j
  · subst j
    rw [(still.cast_P i).solo.ring, (Pslots i).1, (Pslots i).2, q.fore, q.rear, kipK_left,
      kip2_neg_right, kipK_right]
    rw [motion, Gen.skew (Xsoft i) (Xsoft i), motion, mul_neg, sub_self]
  exact (still.cast_P i).solo.bell_zero (q.solo j) e

lemma phase_quiet (i) {v} (hv : Price (-1) v) :
    Price 2 (chord still (phase i) v) := by
  rcases i with i|i
  · rw [phase, amp, Sum.elim_inl, Tap.kL]
    fprice [hv] with [range.2]
  · rw [phase, amp, Sum.elim_inr, Tap.sL, Tap.kL, phase_silent, mul_zero, mul_zero]
    exact Price.zero

lemma phase_pair (i j) : Price 2 (chord still (phase i) (phase j)) := by
  rcases j with j|j
  · exact phase_quiet i (by rw [phase, amp, Sum.elim_inl]; fprice)
  · rw [← Tap.flip]
    have z (v) : chord still (phase (inr j)) v = 0 := by
      rw [phase, amp, Sum.elim_inr, Tap.sL, Tap.kL, phase_silent, mul_zero, mul_zero]
    rw [z, map_zero]
    exact Price.zero

lemma phase_cross (q : Rib still) (i j) : Price 2 (bell (phase i) (q.mast j)) := by
  rcases i with i|i
  · rw [phase, amp, Sum.elim_inl, Tap.kL]
    fprice [q.mast_cost j] with [range.2]
  · rw [phase, amp, Sum.elim_inr, Tap.sL, Tap.kL, q.tap_mast_right, phase_bell_oar,
      phase_bell_oar, zero_add, mul_zero, mul_zero]
    exact Price.zero

end Shuttle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff
