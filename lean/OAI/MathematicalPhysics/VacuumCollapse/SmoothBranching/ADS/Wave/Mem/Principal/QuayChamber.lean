module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Duo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Dimple

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude

/-!
# Chamber applications: responses of principal membranes

Reflecting proof (ADS hcell). Here we

* Set up the probes in the chamber language, estimating inputs
  using the same angular and transverse calculus (`Spot`, `Gem`, `Orb`).
  This will give sharp costs of response in ordinary membranes.
  See `Lyric.invert`, `Stride.calm`.
* Estimate activation (switching on satellite) by the same means,
  but with care for the rougher transverse regularity.
* For the time probe, identify the detuning response up to
  a transverse exchange tail in the flat case. Read displacement for
  spatial probes via a Ward identity on the chamber transverse
  equation.
* Specialize to primary chambers; deliver `SealTheory`.

Further specialization to ordinary membranes, in particular the
study of differences from flat references, will come later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Pack Hart Ultra

-- Internal lemmas have a common background context throughout,
-- for readability and flexibility in changing the order of proofs.

set_option linter.unusedSectionVars false

open scoped ZoomCalc.KGrow

section

open Classical
variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [FourierTheory] [ModeTheory] [Tied] [LinChangeTheory]
variable {T : Troupe}

/-!
## 1. Conducting chamber responses

Our forces can be written with identical entries on both helicity slots.
Recording parity, sharp sliding cost on these entries, and angular
bandwidth suffices: the chamber inversion then delivers even/odd
responses obeying the same structure and bounds.
-/

section

namespace Camp
variable {p : Camp T} {s : Seat} {i : Clr}

theorem Layout.abs_radius (a : p.Layout s) (hi : T.Play i) :
    |s.β i| = T.R (T.room i) := by
  have v : |T.σ i| = 1 := by rw [T.σ_role, Species.σ]; split <;> simp
  rw [a.beta hi, abs_mul, v, abs_of_pos (a.std.Rpos _), one_mul]

theorem Layout.bowl_width (a : p.Layout s) (hi : T.Play i) (j) :
    (s.bowl s.base i j).width = p.width i := by
  funext ψ
  simp only [Bowl.width, Bowl.D, Menu.bowl, a.abs_radius hi, a.f hi]; rfl

theorem Layout.hit (a : p.Layout s) (hi : T.Play i) (k) :
    (s.Active k ∧ |s.flag k| = |s.flag i|) ↔
      T.Play k ∧ T.room k = T.room i := by
  rw [a.play]
  exact and_congr_right fun hk => a.chamber hk hi

theorem Layout.bowlD (a : p.Layout s) (hi : T.Play i) (j) :
    (s.bowl s.base i j).D = p.D i := by
  funext ψ
  simp only [Bowl.D, Menu.bowl, a.abs_radius hi, a.f hi]; rfl

theorem Layout.bowl_sign (a : p.Layout s) (hi : T.Play i) (j) :
    (s.bowl s.base i j).sign = T.σ i := by
  simp only [Bowl.sign, Menu.bowl, a.abs_radius hi]
  rw [a.beta hi, mul_div_cancel_right₀ _ (a.std.Rpos _).ne']

end Camp

/-! ### Sliding estimates from flashes -/

section
variable {b : Budget} [Wispy b] {hb : haze ≤ b} {q : ℝ} {M : K} {u : K → Orbital}
def Skiff (hb : haze ≤ b) (q : ℝ) (M : K) (u : K → Orbital) :=
  ∀ k : Slide b, k.Pays 1 → Orb (k.test hb) q M (fun _ => u)

namespace Skiff
variable (h : Skiff hb q M u) {j : ℕ}
include h

theorem band (x) : Band q (u x) := (h _ flat_pays).band 0 x

theorem start (x) (r : Permits b 5 j) : sob j (u x) ≲ₖ[b] M :=
  Orb.start (k := (flat b).skid hb) (h _ flat_pays) x r

theorem sub (x y) (r : Permits b 3 j) : sob j (u x - u y) ≲ₖ[b] M*(x-y) := by
  rw [mul_comm]
  by_cases c : x-y ≲ₖ[b] 1
  · let k : Slide b := ⟨x-y, _, c⟩
    have v := Orb.change (k := k.skid hb) (h k (by rw [Slide.Pays, one_mul])) y r
    change sob j (u (y+(x-y)) - u y) ≲ₖ[b] _ at v
    rwa [add_sub_cancel] at v
  rw [sub_eq_add_neg (u x)]
  refine (KBound.of_le (sob_nonneg ..) (sob_add_le (v := -u y) (h.band x).softZ
    (h.band y).neg.softZ j)).trans ?_
  rw [show sob j (-u y) = sob j (u y) from by simpa using sob_smulK j (-1) (u y)]
  have r' : Permits b 5 j := fun e => (r e).trans (by decide)
  kgrow [KStrict.bound c, h.start x r', h.start y r']
end Skiff

structure Buoy (hb : haze ≤ b) (q : ℝ) (M : K) (z : Vars) (i : Clr) : Prop where
  m (j) : Sliding hb 1 M (z.m i j)
  f (j) : Sliding hb 1 M (z.f i j)
  u (j) : Skiff hb q M (z.u i j)

theorem Buoy.off {z : Vars} {i} (a : z.m i = 0) (c : z.f i = 0) (d : z.u i = 0) :
    Buoy hb q M z i where
  m _ := a ▸ fun _ _ => Gem.zero
  f _ := c ▸ fun _ _ => Gem.zero
  u _ := d ▸ fun _ _ => Orb.zero

theorem Sliding.val_sub {f : K → K} (h : Sliding hb 1 M f) (x y) :
    f x - f y ≲ₖ[b] M*(x-y) := by
  have v := h.sub x y
  rw [Cart.size_k, one_mul, mul_comm] at v
  kgrow [v]

end

theorem permits_haze {n j} : Permits haze n j := by
  intro e
  exfalso
  apply haze_logSize
  rw [e]
  kgrow []

theorem Buoy.calm {M N : K} {z i} (h : Buoy le_rfl 0 M z i) (e : M ≲ₖ[haze] N) :
    Reel.Calm z i N N 1 where
  m j ψ := ((h.m j).val ψ).trans e
  f j ψ := by rw [mul_one]; exact ((h.f j).val ψ).trans e
  u j ψ := schwartzCap_iff_sob.mpr
    ⟨(h.u j).band ψ, fun _ => ((h.u j).start ψ permits_haze).trans e⟩
  m_sub j x y := ((h.m j).val_sub x y).trans (e.mul .rfl)
  f_sub j x y := by rw [mul_one]; exact ((h.f j).val_sub x y).trans (e.mul .rfl)
  u_sub j x y := schwartzCap_iff_sob.mpr
    ⟨((h.u j).band x).sub ((h.u j).band y), fun _ =>
      ((h.u j).sub x y permits_haze).trans (e.mul .rfl)⟩

private theorem thin_price {x} (h : x ≲ₖ[thin] 1) : Price 0 x := by
  rwa [price_iff_kbound, mon_zero]

private theorem thin_lip {x y} (h : x ≲ₖ[thin] (1*y)) : Price 0 (x/y) := by
  apply thin_price
  kgrow [h]

theorem spill_of_buoy {z q} (h : ∀ i, i ≠ 0 → Buoy haze_le_thin q 1 z i) :
    Reel.Spill z where
  m i hi j x := thin_price (((h i hi).m j).val x)
  f i hi j x := thin_price (((h i hi).f j).val x)
  u i hi j x := thin_price (((h i hi).u j).start x fun _ => le_rfl)
  m_lip i hi j x y := thin_lip (((h i hi).m j).val_sub x y)
  f_lip i hi j x y := thin_lip (((h i hi).f j).val_sub x y)
  u_lip i hi j x y := thin_lip (((h i hi).u j).sub x y fun _ => le_rfl)

/-- One sliding test suffices for the sup bound; testing at every
short angle also gives the desired Lipschitz estimate. -/
theorem Tray.Answer.buoy [LinearTheory] {b : Budget} [Wispy b] {hb : haze ≤ b}
    {p : Camp T} {l : Bool} {y z} (h : T.all.Answer p l y z)
    (ord : T.primary = false) (a : p.Pace 1)
    {q} (w : Bandwidth q) (e : b ≠ thin → q = 0) {M}
    (v : ∀ k : Slide b, k.Pays 1 → Flash T.castOnly (k.test hb) q M (tax M) (fun _ => y))
    (i) (hi : i ≠ 0) : Buoy hb q M z i := by
  by_cases g : T.Play i
  · have x : T.castOnly.has i := ⟨g, hi⟩
    have F k hk := LinearTheory.flash ord a hk w e h (v k hk)
    exact ⟨fun j k hk => (F k hk).m x j, fun j k hk => (F k hk).f x j,
      fun j k hk => (F k hk).u x j⟩
  · obtain ⟨m, f, u, _⟩ := h.room.off g
    exact .off m f u

/-! ### Conducting helicity-independent responses -/

/-- Input of the chamber system on carrier lanes, before masking,
with helicity-independent entries. -/
structure Baton where
  m : Clr → K → K := 0
  f : Clr → K → K := 0
  u : Clr → K → Orbital := 0
  nu : Word := 0

/-- Structural properties of these inputs. -/
structure Baton.Grip (c : Baton) (p : Camp T) (o : Bool) : Prop where
  m {i : Clr} : T.Play i → ∀ ψ, c.m i (ψ+K.pi) = c.m i ψ
  f {i : Clr} : T.Play i → ∀ ψ, c.f i (ψ+K.pi) = c.f i ψ
  mean {i : Clr} : T.Play i → integralZ circleZ (c.f i) = 0
  flip {i : Clr} : T.Play i → ∀ ψ, Wing 1 (T.role i).parity (c.u i ψ) (c.u i (ψ+K.pi))
  wave {i : Clr} : T.Play i → ∀ ψ y,
    let b := (T.role i).parity
    c.u i ψ (-y) = (if o then -b else b) • c.u i ψ y
  tangent {i : Clr} : T.Play i → ∀ ψ, kip2 (p.u i ψ) (c.u i ψ) = 0
  odd : o = true → c.m = 0 ∧ c.f = 0 ∧ c.nu = 0

def Baton.knock (c : Baton) (T : Troupe) : Vars where
  m := T.mask fun i _ => c.m i
  f := T.mask fun i _ => c.f i
  u := T.mask fun i _ => c.u i
  nu := T.mask c.nu
  b := 0
  geo := 0
  harm := 0

/-- Structural properties for carrier inputs and solutions. -/
structure Matched (p : Camp T) (o : Bool) (z : Vars) : Prop where
  twist : T.all.Twist z
  twin : Twin z
  parity : Parity T o z
  across : p.Across z

variable {p : Camp T} {o : Bool} {i : Clr}

namespace Baton

variable (c : Baton)

local notation "y" => c.knock T

theorem m_on (hi : T.Play i) (j) : (y).m i j = c.m i := by simp [knock, Troupe.mask, hi]
theorem f_on (hi : T.Play i) (j) : (y).f i j = c.f i := by simp [knock, Troupe.mask, hi]
theorem u_on (hi : T.Play i) (j) : (y).u i j = c.u i := by simp [knock, Troupe.mask, hi]
theorem nu_on (hi : T.Play i) : (y).nu i = c.nu i := ite_eq_left hi

theorem holds : T.all.Holds y where
  off hi := by
    change ¬ T.Play _ at hi
    simp [knock, Troupe.mask, hi]
  harm := rfl
  geo_off _ := rfl

theorem nu_zero (e : c.nu = 0) : (y).nu = 0 := by funext; simp [knock, Troupe.mask, e]

theorem twin : Twin y := by
  constructor <;> intro i j k <;> by_cases hi : T.Play i <;> simp [knock, Troupe.mask, hi]

variable {c}

theorem Grip.matched (h : c.Grip p o) : Matched p o y where
  twist := by
    refine Tray.twist_of c.holds ?_ ?_ ?_ ?_
    · intro i hi j ψ; rw [c.m_on hi, c.m_on hi, h.m hi]
    · intro i hi j ψ; rw [c.f_on hi, c.f_on hi, h.f hi]
    · intro i hi j ψ; rw [c.u_on hi, c.u_on hi]; exact h.flip hi ψ
    · intro i hi j; rw [c.f_on hi, h.mean hi]
  twin := c.twin
  parity := {
    geo := fun _ => rfl
    wave := fun hi j ψ => by rw [c.u_on hi]; exact h.wave hi ψ
    scalar := fun e => by
      obtain ⟨m, f, n⟩ := h.odd e
      refine ⟨?_, ?_, c.nu_zero n, rfl⟩
      · funext i j; by_cases hi : T.Play i <;> simp [knock, Troupe.mask, hi, m]
      · funext i j; by_cases hi : T.Play i <;> simp [knock, Troupe.mask, hi, f] }
  across i hi j ψ := by rw [c.u_on hi, h.tangent hi]

end Baton

variable {y z : Vars} {l : Bool} {A B : K}

theorem Tray.Answer.matched [LinearTheory] {D k}
    (h : T.all.Answer p l y z) (e : Matched p o y)
    (a : p.Pace D) (g : p.RegularStatic k) (b : l ≤ !T.primary) :
    Matched p o z where
  twist := h.room.toTwist
  twin := h.twin a g b e.twin
  parity := LinearTheory.parity a g b h e.parity
  across := h.across a.toStandard e.across

/-! ### Sharp volume -/

section
variable {P R : Type} [Reps P R] {s : Spot P}

structure Volume (T : Troupe) (s : Spot P) (A B : K) (c : P → Baton) : Prop where
  m {i : Clr} : T.Play i → Gem s A (fun x => (c x).m i)
  f {i : Clr} : T.Play i → Gem s A (fun x => (c x).f i)
  u {i : Clr} : T.Play i → Orb s 0 A (fun x => (c x).u i)
  nu {i : Clr} : T.Play i → Token s B (fun x => (c x).nu i)

theorem Volume.flash {c : P → Baton} (v : Volume T s A B c) :
    Flash T.all s 0 A B (fun x => (c x).knock T) where
  m hi j := by simp only [Baton.m_on _ hi]; exact v.m hi
  f hi j := by simp only [Baton.f_on _ hi]; exact v.f hi
  u hi j := by simp only [Baton.u_on _ hi]; exact v.u hi
  nu hi := by simp only [Baton.nu_on _ hi]; exact v.nu hi
  b := Gem.zero
  geo _ _ := Gem.zero

theorem Flash.live {q} {Y : P → Vars} (h : Flash T.all s q A B Y) :
    Flash T.castOnly s q A B Y where
  m hi := h.m (T.castOnly.play hi)
  f hi := h.f (T.castOnly.play hi)
  u hi := h.u (T.castOnly.play hi)
  nu hi := h.nu (T.castOnly.play hi)
  geo := h.geo
  b := h.b
end

namespace Tilt

abbrev glasses {r} (a : Tilt r) : Spot Dial :=
  Camp.screen a.fn (KBound.rfl (x := 1))

theorem glasses_ribbon {r} {f : K → K}
    (h : ∀ a : Tilt r, Gem a.glasses A (fun _ => f)) :
    Ribbon r f :=
  ⟨(h (zero r)).per (tick false 0), (h (zero r)).left (tick false 0),
    hol (fun a ψ => ((h a).fog ψ true).arc)⟩

theorem glasses_web {r q} {f : K → Orbital}
    (h : ∀ a : Tilt r, Orb a.glasses q A (fun _ => f)) :
    Web r q q f :=
  let g := h (zero r)
  web_intro (of_clear (g.left (tick false 0)) (g.per (tick false 0)))
    (hol (fun a ψ => (((h a).curl ψ).tr true).arc))

end Tilt

open Camp
variable {M : Meter} {s : Seat}

/-- Structural properties with angular bandwidth. -/
structure Lyric (p : Camp T) (M : Meter) (o : Bool) (y : Vars) : Prop
    extends Matched p o y where
  band (i : Clr) : Reel.BandOK y i (beam M) 0

/-- Probe hypotheses: structural properties, bandwidth, and sharp cost. -/
structure Stride (p : Camp T) (M : Meter) (o : Bool) (A : K) (y : Vars) : Prop
    extends Lyric p M o y where
  beat : ∀ k : Slide haze, k.Pays 1 →
    Flash T.all (k.test le_rfl) 0 A (tax A) (fun _ => y)

theorem Baton.Grip.stride {c : Baton} (g : c.Grip p o)
    (v : ∀ k : Slide haze, k.Pays 1 →
      Volume T (k.test le_rfl) A (tax A) (fun _ => c))
    (a : ∀ t : Tilt (beam M),
      Volume T t.glasses A (tax A) (fun _ => c)) :
    Stride p M o A (c.knock T) where
  beat k hk := (v k hk).flash
  toMatched := g.matched
  band i := by
    by_cases hi : T.Play i
    · exact
        ⟨fun j => Tilt.glasses_ribbon (fun t => (a t).flash.m hi j),
         fun j => Tilt.glasses_ribbon (fun t => (a t).flash.f hi j),
         fun j => Tilt.glasses_web (fun t => (a t).flash.u hi j)⟩
    · obtain ⟨m, f, u, _⟩ := c.holds.off hi
      constructor
      · intro; rw [m]; exact .zero
      · intro; rw [f]; exact .zero
      · intro; rw [u]; exact .zero

theorem Baton.Grip.stride_of_shade {c : Baton} (g : c.Grip p o) (a : p.Accord s M)
    (v : ∀ {P R : Type} [Reps P R] {w : Spot P},
      Shade w (fun _ => p) → Volume T w A (tax A) (fun _ => c)) :
    Stride p M o A (c.knock T) :=
  g.stride
    (fun k hk => v ((joint_const _ _ a.std).skid (k.skid le_rfl) a.pace hk).toShade)
    (fun t => v (a.picture t.arc t.range (by kgrow [M.H_pos]) KBound.rfl).toShade)

/-! ### Seat solution -/

theorem Lyric.page (h : Lyric p M o y) (d : Dress) (e : M = d.M) :
    Page d T y where
  toTwist := h.twist
  band i := by
    subst M
    have b := h.band i
    have g := d.nonneg (tag i)
    exact ⟨b.m, b.f, fun j => (b.u j).mono le_rfl g g⟩

theorem Lyric.pool (h : Lyric p M o y) (a : p.Accord s M) :
    s.Pool M auxTop false y :=
  ⟨(h.page ⟨M, auxTop, a.sturdy.good, a.sturdy.good.top⟩ rfl).fit a.toLayout, by simp⟩

/-- Inversion on matched inputs, retaining the stronger angular bandwidth. -/
theorem Lyric.invert [LinearTheory]
    (h : Lyric p M o y) (a : p.Licensed s M)
    (n : T.noise = true) (b : l ≤ !T.primary) :
    let z := s.resolvent l y
    T.all.Answer p l y z ∧ Lyric p M o z := by
  let d : Dress := ⟨M, M.r, a.sturdy.good, a.sturdy.good.r⟩
  have f : ∀ i, d.band i = 0 := by
    rintro (_|_)
    · exact sub_self _
    · exact sub_eq_zero.mpr (max_eq_right a.sturdy.good.sat.1)
  obtain ⟨r, e⟩ := LinearTheory.page (d := d) a n b (h.page d rfl)
  obtain ⟨_, g⟩ := a.green
  refine ⟨e, e.matched h.toMatched a.pace g b, fun i => ?_⟩
  have w := r.band i
  rwa [f] at w

theorem Stride.calm [LinearTheory]
    (h : Stride p M o A y) (a : p.Accord s M) (ord : T.primary = false)
    (e : T.all.Answer p l y z) (ab : A ≲ₖ[haze] B) (i) (hi : i ≠ 0) :
    Reel.Calm z i B B 1 :=
  (e.buoy ord a.pace ⟨le_rfl, by norm_num⟩ (fun _ => rfl)
    (fun k hk => (h.beat k hk).live) i hi).calm ab

theorem Stride.detuning [LinearTheory]
    (h : Stride p M o A y) (a : p.Accord s M) (ord : T.primary = false)
    (e : T.all.Answer p l y z) (hi : T.Play i) :
    z.nu i / p.F i ≲ₖ[haze] A := by
  have g := LinearTheory.detune ord a.pace e (h.beat stillSkid.run (by
    erw [Slide.Pays, one_mul]; exact .zero)) hi
  kgrow [g, a.std.Fpos hi]

theorem Lyric.actors (h : Lyric p M o z) (e : T.all.Answer p l y z) (c j) :
    ActiveWave T.primary 0 (T.actors c z.u j) :=
  { e.actors_wave h.twin c j with band := fun _ _ => ((h.band _).u _).band }

theorem Matched.centered (h : Matched p false z) (r : z.Rest) (hi : T.Play i) (j ψ) :
    Centered (T.role i) (z.u i j ψ) := by
  have g := h.twist.u i j ψ
  rw [h.twin.u _ j.rev j, r.u i j (ψ+K.pi), ← r.u i j ψ] at g
  have f := Wing.flip_iff.mp g
  intro x
  refine ⟨?_, f x⟩
  rw [show arr2 (-x 0) (x 1) = -(yflip x) from by
    funext k; fin_cases k <;> simp [yflip], h.parity.wave hi, f]
  simp only [Bool.false_eq_true, ↓reduceIte, smul_smul, ← sq, T.parity, one_smul]

end

/-!
## 2. Switching on the satellite

Occupation response in an ordinary camp.
Use the chamber estimates at full aperture; for the Lipschitz
estimate, insert more precise `Surf` estimates on the narrow
source term from activating the passive species.
-/

section

variable [TrapTheory]

/-! ### Narrow-source interaction estimate -/

namespace Surf

section
variable {d : List TrapD} {σ : K} {q : ℝ} {x y ψ φ : K}
variable {b : K → K} {v : K → Orbital}
variable (S : SpillSource v) (W : SpillWidth b) (sign : σ^2 = 1) (short : TrapD.angle ∉ d)
include S W sign short

local notation "P(" a "," t ")" => spillLinear σ d a b v v t

theorem pay (hx : x ≠ 0) {u : Orbital} (h : Band 0 u) :
    sob 5 (P(x, ψ) u) ≲ₖ[thin] sob 0 u := by
  by_cases g : u = 0
  · rw [g, map_zero]
    rw [(sob_eq_zero (u := 0) SoftZ.zero _).mpr rfl]; exact .zero
  have nz := mt (sob_eq_zero h.softZ 0).mp g
  let c := sob 0 u
  have a : Band 0 (c⁻¹ • u) := by
    rw [← algebraMap_smul KC]
    exact h.const_smul (algebraMap K KC c⁻¹)
  have w : Price 0 (knorm2 (c⁻¹ • u)) := by
    rw [← sob_zero a.softZ, sob_smulK]
    kgrow [nz]
  have k : Price 0 (sob 5 (P(x, ψ) (c⁻¹ • u))) :=
    price_spill S S a hx W w sign short _
  rw [map_smul, sob_smulK] at k
  kgrow [k, nz]

theorem move (hx : x ≠ 0) {u : Orbital} (h : Band 0 u)
    (hu : sob 0 u ≲ₖ[thin] 1) (close : |y / x - 1| ≤ 1/2) :
    sob 3 (P(y, φ) u - P(x, ψ) u) ≲ₖ[thin] (|y/x-1| + |φ-ψ|) := by
  by_cases nz : |y/x-1| + |φ-ψ| = 0
  · obtain ⟨f, g⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp nz
    rw [(div_eq_one_iff_eq hx).mp (sub_eq_zero.mp (abs_eq_zero.mp f)),
      sub_eq_zero.mp (abs_eq_zero.mp g), sub_self]
    rw [(sob_eq_zero (u := 0) SoftZ.zero _).mpr rfl]; exact .zero
  have w : Price 0 (knorm2 u) := by
    rwa [← sob_zero h.softZ, price_iff_kbound, mon_zero]
  have k : Price 0 (sob 3 (P(y, φ) u - P(x, ψ) u) / (|y/x-1| + |φ-ψ|)) :=
    price_spill_sub S S h hx W w sign short close ψ φ
  kgrow [k, nz]

theorem ride (hx : x ≠ 0) (hy : y ≠ 0) {u u' : Orbital} (h : Band 0 u) (h' : Band 0 u')
    (start : ∀ {u : Orbital}, Band 0 u → Band q (P(x, ψ) u))
    (finish : ∀ {u : Orbital}, Band 0 u → Band q (P(y, φ) u))
    (hu : sob 0 u ≲ₖ[thin] 1) (hu' : sob 0 u' ≲ₖ[thin] 1)
    {E} (eu : sob 0 (u'-u) ≲ₖ[thin] E)
    (ew : y/x-1 ≲ₖ[thin] E) (ep : φ-ψ ≲ₖ[thin] E) :
    sob 3 (P(y, φ) u' - P(x, ψ) u) ≲ₖ[thin] E := by
  have fromDiff {a b : Orbital} (ha : Band q a) (hb : Band q b)
      (p : sob 5 a ≲ₖ[thin] E) (t : sob 3 b ≲ₖ[thin] E) :
      sob 3 (a + b) ≲ₖ[thin] E :=
    (KBound.of_le (sob_nonneg ..) (sob_add_le ha.softZ hb.softZ 3)).trans
      (KBound.add ((KBound.of_le (sob_nonneg ..) (sob_mono ha.softZ (by decide : 3 ≤ 5))).trans p) t)
  by_cases c : |y/x-1| ≤ 1/2
  · rw [← sub_add_sub_cancel _ (P(y, φ) u), ← map_sub]
    exact fromDiff (finish (h'.sub h)) ((finish h).sub (start h))
      ((pay S W sign short hy (h'.sub h)).trans eu)
      ((move S W sign short hx h hu c).trans (ew.abs.add ep.abs))
  have high : 1 ≲ₖ[thin] E := by
    kgrow [(KBound.of_le (by norm_num) (not_le.mp c).le).trans ew.abs]
  rw [sub_eq_add_neg]
  refine fromDiff (finish h') (start h).neg
    ((pay S W sign short hy h').trans (hu'.trans high)) ?_
  rw [← neg_one_smul K, sob_smulK, abs_neg, abs_one, one_mul]
  exact (KBound.of_le (sob_nonneg ..) (sob_mono (start h).softZ (by decide : 3 ≤ 5))).trans
    ((pay S W sign short hx h).trans (hu.trans high))

end

variable {d : List TrapD} {σ : K} {q : ℝ}
variable {a b m : K → K} {u v : K → Orbital}
variable {k : Slide thin}
local notation "p" => k.skid haze_le_thin
local notation "s" => k.test haze_le_thin

theorem send_eq (pos : ∀ ψ, 0 < m ψ) (x ψ w) :
    send d σ x b m v v ψ w =
      let v' φ := K.sqrt (m φ) • v φ
      spillLinear σ d x b v' v' ψ w := by
  calc
    _ = send d σ x b (fun _ => 1) (fun φ => K.sqrt (m φ) • v φ)
        (fun φ => K.sqrt (m φ) • v φ) ψ w := by
      rw [send_wmul, send_vmul]; simp only [one_mul, ← sq, K.sq_sqrt (pos _).le]
    _ = _ := by
      unfold send chip
      simp only [mul_one]
      rfl

theorem send_orb {A E} (g : Gate s 0 q E (fun _ => a) (fun _ => b))
    (pos : ∀ ψ, 0 < m ψ)
    (S : SpillSource (fun φ => K.sqrt (m φ) • v φ))
    (W : SpillWidth b)
    (sign : σ^2 = 1) (short : Short d)
    (angle : TrapD.angle ∉ d)
    (ha : Rich s A (fun _ => a))
    (hm : Gem s 1 (fun _ => m))
    (hu : Orb s 0 1 (fun _ => u))
    (hv : Orb s 0 1 (fun _ => v))
    (small : k.a ≲ₖ[thin] k.e) :
    Orb s q 1 (fun _ ψ => send d σ (a ψ) b m v v ψ (u ψ)) := by
  let op ψ := spillLinear σ d (a ψ) b (fun φ => K.sqrt (m φ) • v φ)
    (fun φ => K.sqrt (m φ) • v φ) ψ
  have claim : Orb s q 1 (fun _ ψ => op ψ (u ψ)) := by
    have gg := g
    obtain ⟨_, _, _, _, r, qp, _⟩ := gg
    have band (ψ) {w : Orbital} (bw : Band 0 w) : Band q (op ψ w) :=
      band_spill S S bw (ha.nz 0 ψ) W qp
        (fun φ => by simpa using r 0 ψ φ) _ _ _
    have bulk := (g.cross hm hv hv (hu.widen qp) short σ).congr (v := fun _ ψ => op ψ (u ψ))
      (fun _ _ => send_eq pos _ _ _)
    have bu ψ := hu.band 0 ψ
    have bu' ψ : sob 0 (u ψ) ≲ₖ[thin] 1 :=
      Orb.start (k := p) hu ψ (fun _ => by decide)
    refine skid_orb p (fun e => (e rfl).elim) bulk.clear bulk.per ?_ ?_
    · intro ψ j hj
      exact (KBound.of_le (sob_nonneg ..) (sob_mono (bulk.band 0 ψ).softZ (hj rfl))).trans
        ((pay S W sign angle (ha.nz 0 ψ) (bu ψ)).trans (bu' ψ))
    · intro ψ j hj
      let φ := ψ + k.a
      have o := ((bulk.band 0 φ).sub (bulk.band 0 ψ)).softZ
      rw [mul_one]
      refine (KBound.of_le (sob_nonneg ..) (sob_mono o (hj rfl))).trans
        (ride S W sign angle (ha.nz 0 ψ) (ha.nz 0 φ) (bu ψ) (bu φ) (band ψ) (band φ)
          (bu' _) (bu' _) ?_ ?_ ?_)
      · have x := Orb.change (k := p) hu ψ (j := 0) (fun _ => by decide)
        rw [mul_one] at x
        exact x
      · have d' := (ha.streak ψ).diff.zero_val
        change a φ - a (ψ+0) ≲ₖ[thin] k.e*A at d'
        rw [add_zero] at d'
        change a φ / a ψ - 1 ≲ₖ[thin] k.e
        rw [div_sub_one (ha.nz 0 ψ)]
        have c : A ≲ₖ[thin] a ψ := ha.cover false ψ
        kgrow [d', c, ha.nz 0 ψ]
      · unfold φ
        rw [add_sub_cancel_left]
        exact small
  exact claim.congr fun _ _ => (send_eq pos _ _ _).symm

end Surf
/-! ### Sudden occupation -/

namespace Camp

variable {p : Camp T} {k : Slide thin} {q : ℝ}
local notation "s" => k.test haze_le_thin

structure Burst (p : Camp T) (q : ℝ) : Prop where
  ord : T.primary = false
  pace : p.Pace 1
  source : SpillSource (fun φ => K.sqrt (p.m 0 φ) • p.u 0 φ)
  width : SpillWidth (p.width 0)
  nonneg : 0 ≤ q
  ratio {i} : T.Live i → ∀ ψ φ, Price (-q) (p.width i ψ / p.width 0 φ)

namespace Burst
variable (h : p.Burst q) (c : k.Pays 1)
include h c

theorem scene : Scene s (fun _ => p) :=
  (joint_const _ _ h.pace.toStandard).skid (k.skid haze_le_thin) h.pace c

theorem u {i} (hi : T.Play i) : Orb s q 1 (fun _ => p.u i) :=
  ((scene h c).u hi).widen h.nonneg

theorem m {i} (hi : T.Play i) : Gem s 1 (fun _ => p.m i) :=
  ((scene h c).m_gem hi).mono (T.mat_small _).up

theorem transducer {i z d} (hi : T.Live i) (hz : T.Play z) (dc : Short d) :
    Orb s q 1 (fun _ ψ =>
      send d (T.σ i) (p.width i ψ) (p.width z) (p.m z) (p.u z) (p.u z) ψ (p.u i ψ)) := by
  have a := h.scene c
  have m := h.m c hz
  have u := a.u hi.play
  have v := a.u hz
  by_cases ze : z ≠ 0
  · simpa using (((a.gate hi.play ⟨hz, ze⟩).cross m v v u dc (T.σ i)).widen h.nonneg)
  obtain rfl : z = 0 := not_not.mp ze
  let f := tix (max (0:ℝ) q)
  have pos {i} (hi : T.Play i) ψ : 0 < p.width i ψ :=
    div_pos (h.pace.Rpos _) (h.pace.Dpos hi ψ)
  have g : Gate s 0 q f (fun _ => p.width i) (fun _ => p.width 0) :=
    ⟨_, _, (a.width hi.play).belt (fun _ => pos hi.play), (a.width hz).belt (fun _ => pos hz),
      fun _ ψ φ => by simpa using h.ratio hi ψ φ, h.nonneg, .rfl, fun ne => (ne rfl).elim⟩
  exact Surf.send_orb g (h.pace.m_pos hz) h.source h.width (T.σ_sq _) dc dc.width
    (a.width hi.play) m u v (by simpa [Slide.Pays] using c)

theorem sea {i d} (hi : T.Live i) (dc : Short d) {S}
    (w : ∀ z ∈ S, T.Play z) :
    Orb s q 1 (fun _ ψ =>
      T.massOp S d p.ww p.mm p.uu p.uu (T.line i) (p.width i ψ) ψ (p.u i ψ)) :=
  Orb.sum fun z hz => Orb.sum fun _ _ => h.transducer c hi (w z (Finset.mem_filter.mp hz).1) dc

theorem expect {i d} (hi : T.Live i) (dc : Short d) :
    Gem s 1 (fun _ => p.expect d i) := by
  have e := ((h.u c hi.play).ip (h.sea c hi dc (fun z hz => ((T.mem_live z).mp hz).play))).re
  rw [one_mul] at e; exact e

end Burst
namespace Burst

private theorem wave0 (p : Camp T) :
    p.wave 0 = p.uu := by
  funext i j ψ
  simp [wave, tangent, across, alongside]

private theorem load0 (p : Camp T) :
    p.load 0 = p.mm := add_zero _

private theorem note0 (p : Camp T) :
    p.note 0 = p.ff := add_zero _

private theorem span0 (p : Camp T) : p.spanW 0 = p.ww := by
  funext i j ψ
  rw [spanW, note0]; rfl

private theorem poke0 (p : Camp T) : p.poke 0 = 0 := by
  funext i j ψ
  simp [poke, Troupe.press]

private theorem poise0 (p : Camp T) : p.poise 0 = 0 := by
  funext i j ψ
  simp [poise, poke0]

private theorem error0 (p : Camp T) : p.errorNu 0 = 0 := by
  funext i j ψ
  simp [errorNu, discord]

private theorem member {z} (w : z ∈ T.added) : T.Play z :=
  (T.mem_plays z).mp (Finset.mem_sdiff.mp w).1

variable (h : p.Burst q) (c : k.Pays 1)
include h c

theorem wavelet {i d} (hi : T.Live i) (dc : Short d) (j) :
    Orb s q 1 (fun _ => p.call 1 0 d i j) := by
  unfold call sky cloud
  simp only [one_smul, span0, wave0, load0]
  exact (h.sea c hi dc (fun z hz => ((T.mem_live z).mp hz).play)).add
    (h.sea c hi dc (fun _ => member))

theorem packet {i d} (hi : T.Live i) (dc : Short d) (j) :
    Gem s 1 (fun _ => p.invoice 1 0 d i j) := by
  unfold invoice
  rw [wave0]
  have u := ((h.u c hi.play).ip (h.wavelet c hi dc j)).re
  rw [one_mul] at u; exact u

theorem classicGem (l r) {v} (u : Gem s 1 v) :
    Gem s 1 (fun x => p.classic l r (v x)) :=
  ((h.scene c).classic l r u).mono (show K.logSize*1 ≲ₖ[thin] 1 by
    rw [mul_one, ← mon_zero, ← price_iff_kbound]
    exact ExactPrice.logSize.price)

theorem wake (l) : Gem s 1 (fun _ => p.noiseDelta 1 0 l) := by
  unfold noiseDelta chorus
  rw [load0]
  simp only [one_mul]
  exact (Gem.sum fun _ _ => Gem.sum fun _ _ => h.classicGem c _ _ Gem.zero).add
    (Gem.sum fun _ hz => Gem.sum fun _ _ => h.classicGem c _ _ (h.m c (member hz)))

theorem fee {i} (hi : T.Live i) (j) : Gem s 1 (fun _ => p.fee 1 0 i j) := by
  unfold Camp.fee raise
  simp only [poise0, error0, Pi.zero_apply, add_zero]
  exact (((h.wake c _).add (h.expect c hi .nil)).sub (h.packet c hi .nil j)).sub Gem.zero

theorem pulse {i} (hi : T.Live i) (j) : Gem s 1 (fun _ => p.pulse 1 0 i j) := by
  have f : Rich s 1 (fun _ => p.f i) :=
    ((h.scene c).toShade.f hi.play).mono ((h.pace.F_live hi).mono haze_le_thin)
  unfold Camp.pulse bumpAt bump
  simp only [load0, note0, error0, poise0, Vars.zero_m, Vars.zero_f, Pi.zero_apply,
    sub_zero, mul_zero, zero_div, zero_mul, add_zero]
  have g := f.inv.toGem
  rw [inv_one] at g
  simp only [div_eq_mul_inv]
  refine ((h.m c hi.play).mulR g).mulR ?_
  simp only [← div_eq_mul_inv]
  exact (h.packet c hi .s1 j).half.sub (h.expect c hi .s1).half

theorem station {i} (hi : T.Live i) (j) : Orb s q 1 (fun _ => p.station 1 0 i j) := by
  have d : p.parallel 0 = 0 := by funext; simp [parallel, alongside]
  have u := h.u c hi.play
  unfold Camp.station
  simp only [wave0, poke0, Vars.zero_u, d, Pi.zero_apply, add_zero]
  exact u.across (u.across (Orb.zero.sub ((h.wavelet c hi .nil j).sub
    (u.smulL (h.expect c hi .nil)))))

end Burst
end Camp

/-! ### Chamber response -/

namespace Camp

variable {p : Camp T} {s : Seat} {M : Meter} {i : Clr}

abbrev wet (h : M.Good) : Dress := ⟨M, auxTop, h, h.top⟩

theorem Accord.surge (a : p.Accord s M) (g : s.Active 0) (v : Reel.Spills s) :
    p.Burst (auxTop - M.r) := by
  have hp := (a.play _).mp g
  have vu := v 0
  unfold Vars.bright at vu
  rw [a.bowl_width hp, a.m hp, a.u hp] at vu
  refine ⟨hp.ord, a.pace, vu.1, vu.2, sub_nonneg.mpr a.sturdy.good.top.1, fun {i} hi ψ φ => ?_⟩
  have f := (a.dressed (d := wet a.sturdy.good)).f_price hp
  rw [tag_zero] at f
  change ExactPrice (-2 * (M.sat-M.r)) _ at f
  kgrow [a.std.width hi.play ψ, a.std.width hp φ, a.std.F_live hi, f, a.sturdy.good.sat.2]

theorem Overture.tremble_zero (o : p.Overture s M) : s.jdose.harm = 0 := by
  funext w j ψ
  rw [o.eq]
  simp [Camp.opera, Troupe.script, tremble, sky, cloud, T.mass_zero_u]

theorem Overture.page (o : p.Overture s M) (a : p.Accord s M) :
    Page (wet a.sturdy.good) T (-s.jdose) := by
  let d := wet a.sturdy.good
  refine page_of_fit o.dose.1.neg a.toLayout (by simp [o.tremble_zero]) (fun i => ?_)
  have b := o.broad i
  change Reel.BandOK _ _ _ (auxTop - (d.venue s).ec i) at b
  rw [Dress.band, d.span_open d.good.sat.2]
  rw [d.ec] at b
  exact ⟨fun j => (b.m j).neg, fun j => (b.f j).neg, fun j => (b.u j).neg⟩

theorem Overture.flash (o : p.Overture s M) {q} (h : p.Burst q)
    {k : Slide thin} (c : k.Pays 1) :
    Flash T.castOnly (k.test haze_le_thin) q 1 (tax 1) (fun _ => -s.jdose) := by
  constructor
  · intro i hi j
    have u : T.Live i := hi
    simp only [o.eq, opera, Troupe.script, Vars.neg_m, Pi.neg_apply, Troupe.mask, ite_eq_left u.play]
    exact (h.fee c u j).neg
  · intro i hi j
    have u : T.Live i := hi
    simp only [o.eq, opera, Troupe.script, Vars.neg_f, Pi.neg_apply, Troupe.mask, ite_eq_left u.play]
    exact (h.pulse c u j).nc.neg
  · intro i hi j
    have u : T.Live i := hi
    simp only [o.eq, opera, Troupe.script, Vars.neg_u, Pi.neg_apply, Troupe.mask, ite_eq_left u.play]
    exact (h.station c u j).neg
  · have e : s.jdose.nu = 0 := sub_self _
    intro i _
    simp only [Vars.neg_nu, e, neg_zero]
    exact Gem.zero
  · have e : s.jdose.geo = 0 := sub_self _
    intro i _ j
    simp only [Vars.neg_geo, e, neg_zero]
    exact Gem.zero
  · have e : s.jdose.b = 0 := sub_self _
    simp only [Vars.neg_b, e, neg_zero]
    exact Gem.zero

variable [OperaTheory] [LinearTheory]

/-- Ordinary activation column. -/
theorem Licensed.activation {r : Reel} (a : p.Licensed s r.meter)
    (n : T.noise = true) (g : s.Active 0) :
    let z := s.resolvent false (-s.jdose)
    r.Broad z ∧ (Reel.Spills s → Reel.Spill z) := by
  let d := wet a.sturdy.good
  have o := OperaTheory.overture a.toAccord rfl g
  obtain ⟨page, h⟩ :=
    LinearTheory.page (d := d) a n (Bool.false_le _) (o.page a.toAccord)
  refine ⟨⟨page.harm, fun i hi => ?_⟩, fun v => ?_⟩
  · have u := page.band i
    rw [show tag i = false from by simp [tag, hi]] at u; exact u
  · have b := a.surge g v
    exact spill_of_buoy
      (h.buoy b.ord a.pace (d.bandwidth false) (fun ne => (ne rfl).elim)
        (fun _ => o.flash b))

end Camp

end

/-!
## 3. Bending the wave

Odd chamber probes.
-/

section

section
variable {u : Orbital} {i : Species}
variable (h : Centered i u) (hu : SoftZ u) (σ d ψ : K) (j : Fin 4)
include h hu

local notation "v" => pinLead 1 σ d ψ j u

theorem pin_mirror (k) :
    mirror k v = (axisSign k (pinAxis j) * i.axisParity k) • v := by
  rw [mirror_pinLead _ _ _ _ _ _ hu, h.mirror_eq, pinLead_smul _ _ _ _ _ hu, smul_smul]

theorem pin_parity (y) : (v) (-y) = (-i.parity) • (v) y := by
  have e : -y = axis 0 (axis 1 y) := by rw [axis0, axis1]; funext k; fin_cases k <;> simp
  rw [e, ← mirror_apply (u := v), pin_mirror h hu, Pi.smul_apply,
    ← mirror_apply (u := v), pin_mirror h hu, Pi.smul_apply, smul_smul]
  generalize pinAxis j = k
  fin_cases k <;> simp [axisSign]

theorem pin_zero : kip2 u v = 0 :=
  h.kip_zero hu (soft_pinLead _ _ _ _ _ hu) (j := pinAxis j) (by rw [pin_mirror h hu]; simp [axisSign])

theorem pin_wing : Wing 1 i.parity v (pinLead 1 σ d (ψ+K.pi) j u) := by
  rw [Wing, ← pinLead_half _ _ _ _ _ hu, h.mirror1, pinLead_smul _ _ _ _ _ hu,
    smul_smul, show i.parity*i.parity = 1 from i.axisParity_mul 1, one_smul]
end

namespace Camp
variable (p : Camp T)

/-- Bend the wave by one position/momentum combination, with
coefficient `a`; both our odd probes are of this form. -/
def bend (d : K) (j : Fin 4) (a : Word) : Baton where
  u i ψ := a i • pinLead 1 (d * T.σ i) (p.D i ψ) ψ j (p.u i ψ)

variable {p} {i : Clr}

theorem Standard.bend_grip (g : p.Standard) (d j a) :
    (p.bend d j a).Grip p true where
  m _ _ := rfl
  f _ _ := rfl
  mean _ := circleZ_const 0
  flip hi ψ := by
    simp only [bend, g.D_free T.pi hi, g.u_half hi]
    exact (pin_wing (g.centered hi ψ) (g.soft hi ψ) ..).smul _
  wave hi ψ y := by
    simp only [bend, ↓reduceIte, Pi.smul_apply]
    rw [pin_parity (g.centered hi ψ) (g.soft hi ψ), smul_comm]
  tangent hi ψ := by
    simp only [bend, kip2_real_right, pin_zero (g.centered hi ψ) (g.soft hi ψ), smul_zero]
  odd _ := ⟨rfl, rfl, rfl⟩

end Camp

theorem Shade.bend_volume {P R : Type} [Reps P R] {s : Spot P} {p : P → Camp T}
    (h : Shade s p) {d} (hd : d ≲ₖ[haze] 1) {a : P → Word}
    (ha : ∀ i, T.Play i → Token s 1 (fun x => a x i)) (j B) :
    Volume T s 1 B (fun x => (p x).bend d j (a x)) where
  m _ := Gem.zero
  f _ := Gem.zero
  nu _ := Gem.zero
  u {i} hi := by
    have u := h.u hi
    have m (L : Orbital → Orbital) (l : Arrow L) :
        Orb s 0 1 (fun x ψ => L ((p x).u i ψ)) := by
      simpa [tix] using l.orb le_rfl u
    have y k := m _ (Arrow.y k)
    have w k := m _ (Arrow.momentum k)
    have d' : Gem s 1 (fun _ _ => d * T.σ i) := .constK (by kgrow [hd, s.hb, T.σ_sq i])
    simp only [Camp.bend, pinLead]
    refine Orb.smulL ?_ (ha i hi)
    refine Orb.smulL ?_ ((h.D hi).inv.toGem.mono (by kgrow [h.eye.F_lo hi, s.hb]))
    fin_cases j
    · exact (y _).smulL Gem.one.neg
    · exact (w _).neg
    · exact ((y _).smulL h.sin).add ((w _).smulL (d'.mulL h.cos))
    · exact ((y _).smulL h.cos.neg).add ((w _).smulL (d'.mulL h.sin))

namespace Camp
variable {p : Camp T} {s : Seat} {M : Meter} {i : Clr}

theorem Accord.bend_stride (a : p.Accord s M)
    {d} (hd : d ≲ₖ[haze] 1) {w : Word}
    (hw : ∀ i, T.Play i → w i ≲ₖ[haze] 1) (j) :
    Stride p M true 1 ((p.bend d j w).knock T) :=
  (a.std.bend_grip ..).stride_of_shade a
    (fun {_ _ _ s} h => h.bend_volume hd (a := fun _ => w)
      (fun i hi => Gem.constK ((hw i hi).mono s.hb)) _ _)

def finger (T : Troupe) (j : Fin 4) (c : T.C) : K :=
  if j = 1 then T.R c else 1

/-- Spatial probe in one chamber. -/
def pluck (p : Camp T) (c : T.C) (j : Fin 4) :=
  (p.bend 2 j (fun i => if T.room i = c then finger T j (T.room i) else 0)).knock T

theorem Accord.pluck_stride (a : p.Accord s M) (c j) :
    Stride p M true 1 (p.pluck c j) := by
  refine a.bend_stride (by kgrow []) (fun i _ => ?_) _
  unfold finger
  split
  · split; exact (a.std.R _).1; exact .rfl
  · exact .zero

def plunk (p : Camp T) (i ψ j u) :=
  finger T j (T.room i) • pinLead 1 (2*T.σ i) (p.D i ψ) ψ j u

theorem pluck_u (hi : T.Play i) (c j k ψ) :
    (p.pluck c j).u i k ψ =
     if T.room i = c then p.plunk i ψ j (p.u i ψ) else 0 := by
  rw [pluck, Baton.u_on _ hi]
  simp only [bend]
  split; rfl; rw [zero_smul]

theorem Layout.bowed (a : p.Layout s) (hi : T.Play i) (ψ j k u) :
    -Piper.bowed j (s.bowl s.base i k) ψ u = p.plunk i ψ j u := by
  funext x
  have f : (arr2 0 1 : Y) = Pi.single 1 1 := by funext l; fin_cases l <;> simp
  have g : (arr2 1 0 : Y) = Pi.single 0 1 := by funext l; fin_cases l <;> simp
  simp only [Pi.neg_apply, Piper.bowed, a.bowl_sign hi, a.bowlD hi, a.bowl_width hi, f, g]
  change -arr4 _ ((T.R (T.room i) / p.D i ψ) • _) _ _ j = _
  fin_cases j <;>
    simp [plunk, finger, pinLead, yOp, pOp, div_eq_mul_inv] <;> module

theorem Layout.odd_eq (a : p.Layout s) (hi : T.Play i) (j) :
    s.strike (.odd i j) = p.pluck (T.room i) j := by
  refine Vars.ext ?_ ?_ ?_ (Baton.nu_zero _ rfl).symm rfl rfl rfl
  · funext; simp only [pluck, Baton.knock, Troupe.mask]; split <;> rfl
  · funext; simp only [pluck, Baton.knock, Troupe.mask]; split <;> rfl
  · funext k l ψ
    simp only [Seat.strike, Seat.bow, a.hit hi, ite_and]
    split
    · next hk =>
      rw [pluck_u hk]
      split; beta_reduce; rw [a.bowed hk, a.u hk]; rfl
    · next hk => simp [pluck, Baton.knock, Troupe.mask, hk]

theorem Standard.bowedPair (a : p.Standard) (i ψ j u) :
    -(p.pair (T.room i)).bowed (T.role i) ψ j u = p.plunk i ψ j u := by
  have d : (p.pair (T.room i)).D (T.role i) ψ = p.D i ψ := by
    rw [Pairing.D, a.radius]; rfl
  rw [Pairing.bowed, d, a.radius, ← T.σ_role]
  fin_cases j <;> simp [plunk, finger, pinLead] <;> module

/-! ### Ward test of an odd probe response -/

theorem Layout.energy (a : p.Layout s) (hi : T.Play i) :
    s.base.energy i = 2 * p.M i := by
  rw [Vars.energy, Fin.sum_univ_two, a.m hi, a.m hi, two_mul, Camp.M]

abbrev sides (p : Camp T) (c : T.C) := fun b => p.share (c, b)

namespace Standard
variable (a : p.Standard) {x : Species}
include a

theorem mean_cast (c) (hx : x ∈ active T.primary) :
    p.M (T.cast c x) = p.share (c, x.side) / 2 * integralZ circleZ ((p.pair c).m x) := by
  rw [Camp.M, funext (a.m_cast c hx)]
  exact integralZ_smul ..

theorem weight (c) (hx : x ∈ active T.primary) :
    (p.pair c).weight (p.sides c) x = 2 * p.M (T.cast c x) := by
  rw [a.mean_cast c hx, Pairing.weight, sides]; ring

theorem energy_pair (c) :
    ∑ x ∈ active T.primary, (p.pair c).weight (p.sides c) x = p.chamberEnergy c := by
  refine Finset.sum_bij (fun x _ => T.cast c x) ?_ ?_ ?_ (fun _ hx => a.weight _ hx)
  · simp only [Finset.mem_filter, T.mem_live]
    exact fun _ hx => ⟨T.live_cast c hx, T.room_cast _ (T.lo hx)⟩
  · exact fun _ hx _ hy e => (T.inj (T.lo hx) (T.lo hy) e).2
  · simp only [Finset.mem_filter, T.mem_live]
    rintro _ ⟨hi, rfl⟩
    exact ⟨_, hi.role, hi.play.cast⟩

theorem feature (c) :
    (p.pair c).feature T.primary (p.sides c) = p.reed.factor (T.pin c) := by
  simp only [Pairing.feature, a.energy_pair, a.radius, reed, T.room_pin]

theorem dimple (c) : (p.pair c).Dimple T.primary (p.sides c) where
  ne _ := (a.share_pos _).ne'
  bound _ := ((a.share _).1.trans (T.scale_small _).up)
  flat {x} hx ψ := by
    have h := a.m_dev (T.live_cast c hx).play ψ
    rw [a.mean_cast c hx, a.m_cast c hx, ← mul_sub, Troupe.mat, T.line_cast _ (T.lo hx)] at h
    kgrow [h, a.share (c, x.side), a.share_pos (c, x.side), a.eps]
end Standard

def pluckForce (p : Camp T) (b c : T.C) (j : Fin 4) : States :=
  fun x ψ => (p.sides c (!x.side))⁻¹ •
    (if c = b then (p.pair c).bowed x ψ j (p.states c x ψ) else 0)

theorem Standard.pluckForce_eq (a : p.Standard) (b c j) {x}
    (hx : x ∈ active T.primary) (ψ) :
    let i := T.cast c x;
    -(p.pluck b j).u i 0 ψ = p.hop i • p.pluckForce b c j x ψ := by
  have u := T.lo hx
  dsimp only
  rw [pluckForce, Camp.hop, T.line_cast c u, Troupe.opp, sides,
    smul_inv_smul₀ (a.share_pos _).ne', pluck_u (T.play_cast _ u), T.room_cast c u]
  split
  · rw [← a.bowedPair, T.room_cast _ u, T.role_cast _ u, p.u_cast _ u, neg_neg]
  · rw [neg_zero]

theorem bolt_pinOp (p : Camp T) (c x ψ g u) :
    (p.pair c).pinOp x ψ (p.bolt c g) u =
      -((p.sides c (!x.side))⁻¹ • (p.pair c).pinOp x ψ (g (T.pin c)) u) := by
  unfold Pairing.pinOp
  split
  · next e =>
    subst x
    rw [bolt, hop, T.line_pin, ← neg_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]
    rfl
  · simp

/-- Read displacement with the Ward identity in each chamber. Parity
eliminates the longitudinal rows, so the transverse rows have precisely
the form to which the identity applies, after undoing the opposite-side
weight absorbed in going from the chamber to the normalized pairing. -/
theorem ward_pluck [DimpleLaw] (a : p.Layout s) {b : T.C} {j : Fin 4}
    {z : Vars} (h : T.all.Answer p false (p.pluck b j) z)
    (m : Lyric p M true z) (c k) :
    s.base.energy (T.pin c) * z.geo (T.pin c) k -
      (if c = b ∧ k = j then p.reed.factor (T.pin c) k else 0) ≺ₖ 1 := by
  have ay : p.Across (p.pluck b j) := (a.std.bend_grip ..).matched.across
  obtain ⟨e, f, _⟩ := m.parity.scalar rfl
  have q : (p.pair c).Solves T.primary (p.states c) (p.pluckForce b c j) 0
      (T.actors c z.u 0) (p.bolt c z.geo) := by
    refine h.together a.std m.twin m.across e f rfl ?_
    intro x hx ψ
    dsimp only
    rw [← perp_smul, ← a.std.pluckForce_eq b c j hx ψ, perp, kip2_neg_right,
      ay _ (T.live_cast c hx).play, neg_zero, zero_smul, sub_zero]
  rw [a.energy (T.pinned c).live.play, ← a.std.feature,
    Troupe.pin, ← a.std.weight c (narrow_active _)]
  rw [show (if c = b ∧ k = j then _ else _) =
    (if decide (c = b) = true ∧ k = j then (p.pair c).feature T.primary (p.sides c) k else 0)
    from by simp]
  refine DimpleLaw.ward (a.std.allowed c) (a.std.dimple c) (m.actors h c 0) ?_ k
  intro x hx ψ
  refine ⟨q.tangent x hx ψ, ?_⟩
  dsimp only
  rw [q.station x hx ψ, bolt_pinOp, pluckForce, smul_add, sub_neg_eq_add,
    add_comm (_ - _), ← add_sub_assoc]
  simp only [decide_eq_true_eq]; rfl

theorem notes_odd [DimpleLaw] (a : p.Layout s) (hi : s.Pin i) {j}
    {z : Vars} (h : T.all.Answer p false (s.strike (.odd i j)) z)
    (m : Lyric p M true z) {r : Piper.Reed}
    (f : ∀ c, r.factor (T.pin c) = p.reed.factor (T.pin c)) :
    r.notes s (.odd i j) z := by
  obtain ⟨b, rfl⟩ := (a.pin _).mp hi
  rw [a.odd_eq (T.pinned b).live.play, T.room_pin] at h
  constructor
  · intro i _
    rw [(m.parity.scalar rfl).2.2.1]
    change High 0 (0 / r.freq i)
    rw [zero_div]; exact .zero
  · intro i hi k
    obtain ⟨c, rfl⟩ := (a.pin _).mp hi
    have e : T.pin c = T.pin b ↔ c = b :=
      ⟨fun h => by simpa using congrArg T.room h, congrArg _⟩
    simp only [e, f]
    exact ward_pluck a h m c k

end Camp

end

end

/-!
## 4. Time probe

Even chamber forcing from time tests,
including their reading in a flat camp. First a lens on the time
probe multiplier: it has form reciprocal of a positive quadratic
in one plane coordinate. This lets us pass sharp analytic estimates
to it including spatial derivatives using just a recurrence, even
when the quadratic degenerates.
-/

/-! ### A lens on the time probe multiplier -/

namespace Lens
open scoped OClear

variable [Zoom]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [FourierTheory] [ModeTheory]

def mask (a : K) (x : Y) : K := (1 + a^2 * (x 0)^2)⁻¹

def filter (a : K) (n : ℕ) (u : Orbital) : Orbital :=
  fun x => mask a x ^ n • u x

theorem lens_arc {a : K} (ha : Price 0 a) (x : Y) : Hol (mask a) (disc 0 x) := by
  intro u hu hd
  unfold mask
  have hx : 1 + a^2 * ((u 0) 0)^2 ≠ 0 := by positivity
  obtain ⟨q, hq⟩ := exists_exact hx
  refine Arc.inv ((Arc.const _).add ((Arc.const _).mul ((hu 0).pow 2))) ?_ hq.low
  intro t ht
  have dd : High 0 ((u t) 0 - (u 0) 0) := by
    rw [← sub_sub_sub_cancel_right ((u t) 0) ((u 0) 0) (x 0)]
    exact (High.apply (hd ht) 0).sub (High.apply (hd zero_mem_delta) 0)
  rw [← mul_pow]
  rw [← mul_pow] at hq
  have dp : a * ((u t) 0) = a * ((u 0) 0) + a*(((u t) 0) - ((u 0) 0)) := by ring
  rw [dp]
  kgrow [ha, hq, dd]

theorem band {a : K} (ha : Price 0 a) {u} (hu : Band 0 u) (n) :
    Band 0 (filter a n u) :=
  hu.smul_of_right ((LiftsOn.inv (by oclear) (fun _ _ => by positivity)).pow n)
    (fun x _ _ _ => (lens_arc ha x ‹_› ‹_›).pow n)

theorem dif {a : K} {u} {x : Y} (h : HolAt u x) (n v) :
    difZ (filter a n u) x v =
      filter a n (fun y => difZ u y v) x -
        (n * 2 * v 0 * a^2 : K) • filter a (n+1) (yOp 0 u) x := by
  have hy : HolAt (fun y : Y => y 0) x := HolAt.id.apply 0
  have hy2 := (HolAt.const (a^2)).mul (hy.pow 2)
  have hy3 := (HolAt.const (1:K)).add hy2
  have hm : HolAt (mask a) x := hy3.inv (by positivity)
  have hd : difZ (mask a) x v = -(a^2*(2*x 0*v 0)) * (mask a x)^2 := by
    unfold mask
    rw [hy3.difZ_inv (by positivity), (HolAt.const (1:K)).difZ_add hy2,
      (HolAt.const (a^2)).difZ_mul (hy.pow 2), hy.difZ_pow, HolAt.id.difZ_apply]
    simp [div_eq_mul_inv]
  unfold filter
  rw [(hm.pow n).difZ_smul h, hm.difZ_pow, hd, yOp]
  cases n <;> simp
  module

variable {b : Budget} [Wispy b] {k : ℕ} {a : K → K} {A M : K} {u : K → Orbital}

private theorem fog_cap
    (hu : ∀ t ∈ delta, Band 0 (u t))
    (fields : ∀ m n x v, (∀ i, Cart.size (v i) ≤ 1) →
      Fog b k (M / (1 + Cart.size x)^m) (fun t => iterZ n (u t) x v)) :
    FogCap b k M u :=
  ⟨fun ht => ⟨hu _ ht, fun m n x v hv => by
    kgrow [(fields m n x v hv).bound ht, Cart.size_nonneg x]⟩, fields⟩

private theorem fog_dif (h : FogCap b k M u) {d : Y} (hd : Cart.size d ≤ 1) :
    FogCap b k M (fun t x => difZ (u t) x d) := by
  apply fog_cap (fun t ht => (h.cap ht).band.difZ d)
  intro m n x v hv
  have z := h.fog m (n+1) x (Fin.snoc v d) (fun i => by
    induction i using Fin.lastCases
    · rwa [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]; exact hv _)
  simpa only [iterZ_succ', Fin.snoc_last, Fin.snoc_castSucc] using z

theorem fog (ha : Fog b k A a) (h0 : A ≲ₖ[b] a 0) (hc : A ≲ₖ[b] 1)
    (hu : FogCap b k M u) (n) :
    FogCap b k M (fun t => filter (a t) n (u t)) := by
  have p t (ht : t ∈ delta) : Price 0 (a t) := by kgrow [ha.val ht, wisp_le b, hc]

  apply fog_cap (fun t ht => band (p t ht) (hu.cap ht).band n)
  intro m j x
  induction j generalizing u n with
  | zero =>
    intro v _
    have g : Fog b k 1 (fun t => mask (a t) x) := by
      let X := (x 0)^2
      have f : Fog b k (1 + A^2*X) (fun t => 1 + a t ^ 2 * X) :=
        (Fog.constK (by unfold X; kgrow [])).add
          (((ha.pow 2).mul (Fog.constK (.rfl (x := X)))).mono (by unfold X; kgrow []))
      exact (f.inv (by unfold X; kgrow [h0])).mono (by unfold X; kgrow [])
    exact ((g.pow n).smul (hu.fog m 0 x v (fun i => Fin.elim0 i))).mono (by simp; exact .rfl)
  | succ j ih =>
    intro v hv
    let d := v (Fin.last j)
    let w i := v (Fin.castSucc i)
    have hd : Cart.size d ≤ 1 := hv _
    have hw : ∀ i : Fin j, Cart.size (w i) ≤ 1 := fun i => hv _
    have vu := fog_dif hu hd
    have yu := (Arrow.y 0).fog hu
    let i : Cart.Index Y := ⟨0, ()⟩
    have hz := Cart.abs_coord_le_size d i
    have hd0 : |d 0| ≤ 1 := hz.trans hd
    have hn : (n:K) ≲ₖ[b] 1 := by simpa using (KBound.real (b := b) n)
    have coef : Fog b k 1 (fun t => (n:K)*2*d 0*(a t)^2) :=
      ((Fog.constK (M := 1) (by kgrow [hd0, hn])).mul (ha.pow 2)).mono (by kgrow [hc])
    apply ((ih vu n w hw).sub ((coef.smul (ih yu (n+1) w hw)).mono (by simp; exact .rfl))).congr
    intro t ht
    dsimp only
    rw [iterZ_succ', show (fun y => difZ (filter (a t) n (u t)) y d) = _ from
      funext fun y => dif ((hu.cap ht).band.holAt y) _ d]
    have h := (band (p t ht) (vu.cap ht).band n).holAt x
    have h' := (band (p t ht) (yu.cap ht).band (n+1)).holAt x
    rw [h.iterZ_sub ((HolAt.const _).smul h'), h'.iterZ_const_smul]

theorem identity (a b : K) (u v : Orbital) :
    filter a 1 u - filter b 1 v =
      filter a 1 (u - v) -
        (a^2 - b^2) • filter a 1 (yOp 0 (yOp 0 (filter b 1 v))) := by
  funext x
  have p : 1 + a^2*(x 0)^2 ≠ 0 := by positivity
  have q : 1 + b^2*(x 0)^2 ≠ 0 := by positivity
  simp only [Pi.sub_apply, Pi.smul_apply, filter, yOp, pow_one, smul_sub]
  simp only [sub_sub, sub_right_inj, smul_smul, ← add_smul]
  congr 1
  unfold mask
  field_simp
  ring

theorem orb {X S : Type} [Reps X S] {s : Spot X}
    {a : X → K → K} {u : X → K → Orbital} {A M : K}
    (ha : Gem s A a)
    (h0 : ∀ ψ i, A ≲ₖ[s.b] s.view a ψ i 0)
    (hc : A ≲ₖ[s.b] 1)
    (hp : ∀ x ψ, Price 0 (a x ψ))
    (hu : Orb s 0 M u) :
    Orb s 0 M (fun x ψ => filter (a x ψ) 1 (u x ψ)) := by
  constructor
  · intro x ψ j hj; dsimp only; rw [ha.per x ψ hj, hu.per x ψ hj]
  · constructor
    · refine LiftsOn.smul ((LiftsOn.inv (.add (.const _) (.mul (.pow (LiftsOn.id.fst.post ha.lifts) _) (by oclear)))
        (fun _ _ => by positivity)).pow _) hu.clear.lifts
    · exact fun _ _ => band (hp _ _) (hu.band _ _) _
  · intro ψ
    change Curl s 0 M (fun i t => filter (s.view a ψ i t) 1 (s.view u ψ i t))
    have g i := fog (ha.fog ψ i) (h0 _ _) hc ((hu.curl ψ).tr i).pristine 1
    refine ⟨fun i => .of_fog (g i), .of_fog ?_⟩
    have gy := fog (ha.fog ψ true) (h0 _ _) hc
      ((Arrow.y 0).fog ((Arrow.y 0).fog (g false))) 1
    have f := fog (ha.fog ψ true) (h0 _ _) hc (hu.curl ψ).diff.pristine 1
    have c := (((ha.pow 2).streak ψ).diff)
    exact (f.sub ((gy.smul c).mono (by kgrow [hc]))).congr fun _ _ => (identity ..).symm

end Lens

/-! ### Even chamber forcing -/

open Classical
variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [FourierTheory] [ModeTheory] [Tied] [LinChangeTheory]
variable {T : Troupe}

section
variable {i : Species} {u : Orbital}

theorem centered_negate (h : Centered i u) (x) : u (-x) = i.parity • u x := by
  convert (h (arr2 (x 0) (-x 1))).1.trans (h x).2 using 2
  funext k; fin_cases k <;> simp

theorem centered_cap (t d) (h : Centered i u) : Centered i (Piper.cap t d u) := by
  intro x
  unfold Piper.cap
  rw [(h x).1, (h x).2]
  simp [Piper.tap, neg_div, smul_comm _ (i.parity)]
end

namespace Camp
variable (p : Camp T)

def clink (t : K) (i ψ) :=
  -(kip2 (p.u i ψ) (Piper.cap t (p.D i ψ) (p.u i ψ))).re

def rim (t : K) (i ψ) :=
  -(p.m i ψ / p.f i ψ) *
    (kip2 (p.u i ψ) (Piper.edge t (p.D i ψ) (p.u i ψ))).re

def strikeWave (t : K) (i ψ) :=
  -across (p.u i ψ) (Piper.cap t (p.D i ψ) (p.u i ψ))

/-- Time probe in the chosen chamber. -/
def bell (c : T.C) (t : K) : Baton where
  m i := if T.room i = c then p.clink t i else 0
  f i := if T.room i = c then nc (p.rim t i) else 0
  u i := if T.room i = c then p.strikeWave t i else 0

namespace Standard
variable {p} (h : p.Standard) {i : Clr}
include h

theorem bell_centered (hi : T.Play i) (c t ψ) :
    Centered (T.role i) ((p.bell c t).u i ψ) := by
  simp only [bell]; split
  · have e := h.centered hi ψ
    exact (e.perp (centered_cap _ _ e)).neg
  · exact .zero

theorem bell_grip (c t) : (p.bell c t).Grip p false where
  m hi ψ := by simp only [bell]; split; rw [clink, h.u_half hi, h.D_free T.pi hi]; rfl; rfl
  f hi ψ := by
    simp only [bell]
    split
    · unfold nc rim; rw [h.m_free T.pi hi, h.f_free T.pi hi, h.u_half hi, h.D_free T.pi hi]
    · rfl
  mean _ := by simp only [bell]; split; exact mean_nc _; exact circleZ_const 0
  flip hi ψ := by
    rw [show (p.bell c t).u _ (ψ+K.pi) = _ from ?_]
    · exact Wing.centered 1 (h.bell_centered hi c t ψ)
    · simp only [bell]; split; rw [strikeWave, h.u_half hi, h.D_free T.pi hi]; rfl; rfl
  wave hi ψ x := centered_negate (h.bell_centered hi c t ψ) x
  tangent hi ψ := by
    simp only [bell]; split
    · rw [strikeWave, kip2_neg_right, h.ortho hi, neg_zero]
    · simp
  odd := by simp

end Standard
end Camp

section
open Camp
variable {P R : Type} [Reps P R] {s : Spot P} {p : P → Camp T}
  (a : Shade s p) {i : Clr} {t : K} (ht : t ≲ₖ[haze] 1)

theorem cap_lens (t d u) : Piper.cap t d u = Lens.filter (t*d⁻¹) 1 u := by
  funext x
  unfold Lens.filter Lens.mask Piper.cap Piper.tap
  rw [pow_one]
  congr 3
  ring

namespace Shade
include a ht

theorem cap {u} (hi : T.Play i) (h : Orb s 0 1 u) :
    Orb s 0 1 (fun x ψ => Piper.cap t ((p x).D i ψ) (u x ψ)) := by
  simp only [cap_lens]
  have d := (a.D hi).inv
  refine Lens.orb ((Gem.constK KBound.rfl).mul d.toGem)
    (fun _ _ => KBound.rfl.mul (d.low ..)) ?_ ?_ h
  · kgrow [ht, s.hb, a.eye.F_lo hi]
  · intro x ψ
    kgrow [ht, (a.std x).F_lo hi, (a.std x).D hi ψ]

theorem edge (hi : T.Play i) :
    Orb s 0 1 (fun x ψ => Piper.edge t ((p x).D i ψ) ((p x).u i ψ)) := by
  have v := a.cap ht hi (a.u hi)
  exact (v.sub (a.cap ht hi v)).congr fun _ _ => funext fun _ => by
    simp only [Pi.sub_apply, Piper.edge, Piper.cap, smul_smul, sub_smul, sq]

theorem rim_gem (hi : T.Play i) :
    Gem s 1 (fun x => (p x).rim t i) := by
  unfold Camp.rim
  simp only [div_eq_mul_inv]
  exact (((a.m_gem hi).mul (a.f hi).inv.toGem).neg.mul
    ((a.u hi).ip (a.edge ht hi)).re).mono (by kgrow [s.hb, a.eye.F_lo hi, T.mat_small i])

theorem bell_volume (B c) :
    Volume T s 1 B (fun x => (p x).bell c t) where
  m hi := by
    simp only [bell]; split
    · have g := ((a.u hi).ip (a.cap ht hi (a.u hi))).re.neg
      rw [one_mul] at g; exact g
    · exact Gem.zero
  f hi := by simp only [bell]; split; exact (a.rim_gem ht hi).nc; exact Gem.zero
  u hi := by
    simp only [bell]; split
    · exact ((a.u hi).across (a.cap ht hi (a.u hi))).neg
    · exact Orb.zero
  nu _ := Gem.zero

end Shade
end

namespace Camp
variable {s : Seat} {M : Meter} {p p' : Camp T} {i : Clr} {t : K}

abbrev ringOut (p : Camp T) (c : T.C) (t : K) := (p.bell c t).knock T

theorem Accord.bell_stride (a : p.Accord s M) (ht : t ≲ₖ[haze] 1) (c) :
    Stride p M false 1 (p.ringOut c t) :=
  (a.std.bell_grip ..).stride_of_shade a (fun h => h.bell_volume ht _ _)

theorem Shifted.ring {x} (h : p.Shifted x p') (a : p.Standard)
    (ht : t ≲ₖ[haze] 1) (c) :
    p'.ringOut c t = (p.ringOut c t).turn (-x) := by
  refine Vars.ext ?_ ?_ ?_ rfl rfl ?_ rfl
  · funext i j ψ
    simp only [Vars.turn, ringOut, Baton.knock, Troupe.mask, bell, sub_neg_eq_add]
    split
    · next hi => split; beta_reduce; rw [clink, D, h.u hi, h.f hi]; rfl; rfl
    · rfl
  · funext i j ψ
    simp only [Vars.turn, ringOut, Baton.knock, Troupe.mask, bell, sub_neg_eq_add]
    split
    · next hi =>
      have g : p'.rim t i = fun φ => p.rim t i (φ+x) := by
        funext; rw [rim, D, h.m hi, h.u hi, h.f hi]; rfl
      have e := a.shade.rim_gem ht hi
      split
      · rw [g, nc_shift (e.per 0) (e.left 0)]
      · rfl
    · rfl
  · funext i j ψ
    simp only [Vars.turn, ringOut, Baton.knock, Troupe.mask, bell, sub_neg_eq_add]
    split
    · next hi => split; beta_reduce; rw [strikeWave, D, h.u hi, h.f hi]; rfl; rfl
    · rfl
  · change 0 = GeoVec.turn _ 0
    funext i k
    fin_cases k <;> simp [GeoVec.turn]

theorem Standard.ringRest (a : p.Standard) (flat : ∀ x, p.Shifted x p)
    (ht : t ≲ₖ[haze] 1) (c) :
    (p.ringOut c t).Rest :=
  rest_of_fixed rfl fun x => by simpa using ((flat (-x)).ring a ht c).symm

theorem ring_nu (p : Camp T) (c t) : (p.ringOut c t).nu = 0 := Baton.nu_zero _ rfl

theorem Layout.tap_eq (a : p.Layout s) (hi : T.Play i) (t) :
    s.strike (.tap i t) = p.ringOut (T.room i) t := by
  change s.peal _ _ = _
  refine Vars.ext ?_ ?_ ?_ ((p.ring_nu _ _).symm) rfl rfl rfl
  all_goals
    funext k j
    simp only [Seat.peal, ringOut, Baton.knock, Troupe.mask, bell, a.hit hi, ite_and]
    split
    · next hk => split <;> simp only [a.bowlD hk, a.m hk, a.f hk, a.u hk] <;> rfl
    · rfl

/-! ### Time test at a stationary flat chamber

By angular uniqueness the response is flat. Its mass and frequency
then vanish identically. Thus detuning consists of the direct test
expectation minus a pair exchange tail. This works also for a passive
target species that is not a source.
-/

structure Chiming (p : Camp T) (c : T.C) (t : K) (z : Vars) : Prop where
  std : p.Standard
  answer : T.all.Answer p false (p.ringOut c t) z
  matched : Matched p false z
  rest : z.Rest

namespace Chiming
variable {c : T.C} {z : Vars}

theorem of_answer [LinearTheory] {D k}
    (a : p.Pace D) (flat : ∀ x, p.Shifted x p) (g : p.RegularStatic k)
    (ht : t ≲ₖ[haze] 1)
    (e : T.all.Answer p false (p.ringOut c t) z) :
    p.Chiming c t z where
  std := a.toStandard
  answer := e
  matched := e.matched (a.bell_grip ..).matched a g (Bool.false_le _)
  rest := e.rest a flat g (Bool.false_le _) (a.ringRest flat ht _)

variable (h : p.Chiming c t z)
include h

theorem geo : z.geo = 0 := h.matched.parity.geo rfl

theorem m : z.m = 0 := h.answer.mass_zero h.rest (p.ring_nu ..)
theorem f : z.f = 0 := h.matched.twist.freq_zero h.rest
theorem b : z.b = 0 := by
  have v := congrArg Vars.b h.answer.eq
  rw [Tray.mark_b, ite_eq_right (by decide), sub_zero] at v
  exact v

theorem reading {r w x} (l : T.Lineup r z.u w) (hx : x ∈ T.players) (ψ) :
    let i := T.cast r x
    z.nu i / p.f i ψ =
      (if r = c then (kip2 (p.u i ψ) (Piper.cap t (p.D i ψ) (p.u i ψ))).re else 0) -
        p.hop i * (kip2 (p.u i ψ) ((p.pair r).exchange T.primary (p.states r) w x ψ)).re := by
  have hi := T.play_cast r hx
  dsimp only
  rw [h.answer.detuning h.std h.matched.across h.m h.f l hx hi 0,
    h.b, sub_zero, ringOut, Baton.m_on _ hi]
  simp [bell, T.room_cast _ hx]
  split <;> simp [clink]

theorem solves {w : States}
    (e : ∀ x ∈ active T.primary, ∀ ψ, let i := T.cast c x
      p.hop i • w x ψ = Piper.cap t (p.D i ψ) (p.u i ψ)) (j) :
    (p.pair c).Solves T.primary (p.states c) w 0 (T.actors c z.u j) 0 := by
  nth_rw 2 [show (0 : Hart.Pin) = p.bolt c z.geo from by simp [h.geo, bolt]]
  exact h.answer.together h.std h.matched.twin h.matched.across h.m h.f rfl
    (fun x hx ψ => by
      dsimp only
      rw [ringOut, Baton.u_on _ (T.play_cast _ (T.lo hx)), ← perp_smul, e x hx ψ]
      simp only [bell, T.room_cast _ (T.lo hx), ↓reduceIte, strikeWave, neg_neg]
      rfl)

end Chiming
end Camp

/-!
## 5. Axial camp stationarity

Primary chamber base.
At a sealed primary, the principal stationary equations amount to
a static speed formula, and axial scenes are readily available.
Even variable axial camps benefit from stationary Pairing parameters
(`Glide.fixed`). Use the common chamber inversion to discharge
also the `Seat.Head`, joint and arc requirements.
-/

section

/-! ### Axial scenes -/

theorem Troupe.Play.allLive {i} (hi : T.Play i) (pr : T.primary = true) : T.Live i :=
  ⟨hi, by rintro rfl; exact Bool.noConfusion (pr.symm.trans hi.ord)⟩

namespace Camp

local notation "B" => Meter.preset

theorem Standard.primaryPace {p : Camp T} (s : p.Standard) (pr : T.primary = true) : p.Pace 1 where
  toStandard := s
  lower := .rfl
  m_step hi ψ _ := by rw [s.static_m pr hi, s.static_m pr hi ψ, sub_self]; exact .zero
  f_step hi ψ _ := by rw [s.static_f pr hi, s.static_f pr hi ψ, sub_self]; exact .zero
  rest_step hi ψ _ := by rw [s.static pr hi, s.static pr hi ψ, sub_self]; exact .zero
  shift c _ :=
    let h := (s.snd c).unmod pr
    ⟨by simp [Pairing.shift]; exact .zero,
      fun _ hi ψ => by simp [Pairing.shift, h.freq _ hi]; exact .zero,
      fun _ hi ψ => by simp [Pairing.shift, h.mass _ hi]; exact .zero⟩

theorem screenTime_in (d) : screenTime d ∈ delta := by
  rw [screenTime]; split
  · exact d.mem
  · exact zero_mem_delta

namespace Stern

variable {θ : K → K} {e : K} (he : e ≲ₖ[thin] 1)
local notation "S" => screen θ he

theorem thin_streak {M} {z : Bool → K → K} (a : ∀ i, Arc (z i))
    (b : ∀ i, ∀ t ∈ delta, z i t ≲ₖ[thin] M)
    (d : ∀ t ∈ delta, z true t - z false t ≲ₖ[thin] (e * M)) :
    Streak S M z where
  fog i := .of_thin (a i) fun t ht => by rw [Cart.size_k]; exact (b i t ht).abs
  diff := .of_thin ((a true).sub (a false)) fun t ht => by rw [Cart.size_k]; exact (d t ht).abs

theorem thin_token {M} {f : K → K} (a : Arc f) (b : ∀ t ∈ delta, f t ≲ₖ[thin] M)
    (d : ∀ t ∈ delta, f t - f 0 ≲ₖ[thin] (e * M)) :
    Token S M (fun u => f (screenTime u)) := by
  refine Gem.token ?_ (thin_streak he ?_ (fun _ _ _ => b _ (screenTime_in _)) ?_)
  · exact ice _
  · rintro (_|_)
    · exact Arc.const (f 0)
    · exact a.congr fun t ht => by change _ = f (if t ∈ delta then t else 0); rw [ite_eq_left ht]
  · intro t ht
    exact d _ (screenTime_in _)

theorem thin_trig
    (a : Arc θ) (b : ∀ t ∈ delta, θ t ≲ₖ[thin] e) :
    Gem S 1 (fun _ => K.sin) ∧ Gem S 1 (fun _ => K.cos) := by
  have p (ψ t) (ht : t ∈ delta) : Price 0 (ψ + θ t - (ψ + θ 0)) := by
    rw [add_sub_add_left_eq_sub, price_iff_kbound, mon_zero]
    exact ((b t ht).sub (b _ zero_mem_delta)).trans he
  refine ⟨⟨fun _ => .sin, LiftsOn.id.snd.sin, fun ψ => thin_streak he ?_ ?_ ?_⟩,
    ⟨fun _ => .cos, LiftsOn.id.snd.cos, fun ψ => thin_streak he ?_ ?_ ?_⟩⟩
  · rintro (_|_)
    · exact Arc.const (K.sin (ψ+0))
    · exact ((Arc.const ψ).add a).sin (p ψ)
  · exact fun _ _ _ => .of_abs_le (by change |K.sin _| ≤ _; rw [abs_one]; exact K.abs_sin_le_one _)
  · intro t ht
    change K.sin (ψ+θ t) - K.sin (ψ+0) ≲ₖ[thin] e*1
    rw [add_zero, mul_one]
    exact (KBound.of_abs_le (K.abs_sin_sub_sin_le _ _)).trans (by rw [add_sub_cancel_left]; exact b _ ht)
  · rintro (_|_)
    · exact Arc.const (K.cos (ψ+0))
    · exact ((Arc.const ψ).add a).cos (p ψ)
  · exact fun _ _ _ => .of_abs_le (by change |K.cos _| ≤ _; rw [abs_one]; exact K.abs_cos_le_one _)
  · intro t ht
    change K.cos (ψ+θ t) - K.cos (ψ+0) ≲ₖ[thin] e*1
    rw [add_zero, mul_one]
    exact (KBound.of_abs_le (K.abs_cos_sub_cos_le _ _)).trans (by rw [add_sub_cancel_left]; exact b _ ht)

theorem tiny {v M : K} (h : mon ((B).H/2) ≲ₖ[thin] e)
    (g : Price (B).H v) (p : Low 0 M) : v ≲ₖ[thin] (e * M) := by
  rw [low_iff_kbound, mon_zero] at p
  exact (price_iff_kbound.mp (g.mono (show (B).H/2 ≤ _ from half_le_self (B).H_pos.le))).trans
    (by simpa using h.mul p)

theorem token {M} {f : K → K} (h : mon ((B).H/2) ≲ₖ[thin] e)
    (a : Arc f) (b : ∀ t ∈ delta, f t ≲ₖ[haze] M)
    (d : ∀ t ∈ delta, Price (B).H (f t - f 0)) (p : Low 0 M) :
    Token S M (fun u => f (screenTime u)) :=
  thin_token he a (fun _ g => (b _ g).mono haze_le_thin) fun _ g => tiny h (d _ g) p

theorem orb {p : Camp T} (s : p.Standard) (pr : T.primary = true) {i} (hi : T.Play i) :
    Orb S 0 1 (fun _ => p.u i) where
  per _ := by rw [funext (s.static_u pr hi)]; exact .const _
  clear := (joint_const _ _ s).clear hi
  curl ψ := by
    rw [funext (s.static_u pr hi)]
    have v := (s.branch (T.room i)).tame _ hi.pres 0
    refine ⟨fun _ => Track.const (fun _ => rfl) v.band (fun j _ =>
      ((schwartzCap_iff_sob.mp v).2 j).up), ?_⟩
    exact Track.zero.congr fun _ _ => (sub_self _).symm

theorem scene {p : K → Camp T} (low : mon ((B).H/2) ≲ₖ[thin] e)
    (pr : T.primary = true) (s : ∀ t ∈ delta, (p t).Standard)
    (eps : ∀ t ∈ delta, (p t).eps = K.logSize⁻¹)
    (g : Glide p) (a : Arc θ) (b : ∀ t ∈ delta, θ t ≲ₖ[thin] e) :
    Scene S (fun d => p (screenTime d)) := by
  let q d := p (screenTime d)
  have sd d : (q d).Standard := s _ (screenTime_in _)
  have v := s _ zero_mem_delta
  have eye : q (S).eye = p 0 := rfl
  have fixed d := g.fixed _ (screenTime_in d)
  have pair d : (q d).pair = (p 0).pair := (fixed d).1
  have f d : (q d).f = (p 0).f := by funext; simp only [Camp.f, pair]
  have share (l) : Token S (T.scale l) (fun d => (q d).share l) := by
    refine token he low (g.share l) (fun _ ht => ((s _ ht).share l).1)
      (fun _ ht => (g.bound _ ht).1 l) ?_
    rw [Troupe.scale]; split
    · simpa using ExactPrice.logSize.inv.low
    · exact ExactPrice.one.low
  have t := thin_trig he a b
  change Scene S q
  refine {
    std := sd
    sin := t.1
    cos := t.2
    mean_eq := fun _ _ _ _ => by rw [eye, F, F, f]
    m_gem := ?_
    f_gem := fun hi => (Gem.constK ((v.freq hi 0).1.mono (S).hb)).congr
      (fun _ ψ => by rw [f, v.static_f pr hi ψ])
    u := fun hi => (orb he v pr hi).congr fun _ ψ => by
      simp only [Camp.u, states, pair]
    pair := fun c => by
      simp only [pair]
      exact (joint_const _ _ v).pair c
    share_gem := share
    key := fun l r => token he low (g.key l r)
      (fun _ ht => (s _ ht).key l r)
      (fun _ ht => (g.bound _ ht).2 l r)
      ExactPrice.logSize.low
    same := fun _ => by
      dsimp only [q]
      rw [eps _ (screenTime_in _), eps _ (screenTime_in _)]
    star_gem := fun {i} hi => (Gem.constK ((v.star hi).1.mono (S).hb)).congr
      (fun d _ => (congrFun (fixed d).2.2.1 i).symm)
    rest := fun {i} hi => (Gem.constK ((v.rest hi 0).mono (S).hb)).congr fun d ψ =>
      ((congrFun (congrFun (fixed d).2.2.2 i) ψ).trans (v.static pr hi _)).symm
    bonus := fun {i} hi => (Gem.constK ((v.bonus hi).mono (S).hb)).congr
      (fun d _ => (congrFun (fixed d).2.1 i).symm)
    m_dev := fun hi => Gem.zero.congr fun d _ => by
      rw [M, funext ((sd d).static_m pr hi), circleZ_const, sub_self]
    f_dev := fun hi => Gem.zero.congr fun d _ => by
      rw [F, funext ((sd d).static_f pr hi), circleZ_const, sub_self] }
  intro i hi
  have k := (v.shareOf i).2
  have r : (p 0).m i 0 / (p 0).shareOf i ≲ₖ[haze] 1 := by
    kgrow [(v.mass_local hi 0).1, k]
  have nz : (p 0).shareOf i ≠ 0 := (v.share_pos _).ne'
  refine ((share (T.line i)).mulR (.constK (r.mono (S).hb))).congr ?_
  intro d ψ
  rw [v.match_m (hi.allLive pr), (sd d).static_m pr hi ψ,
    (sd d).match_m (hi.allLive pr), pair]
  change (q d).shareOf i * _ = _
  field_simp

end Stern

theorem primaryPicture {p : K → Camp T}
    (pr : T.primary = true) (s : ∀ t ∈ delta, (p t).Standard)
    (eps : ∀ t ∈ delta, (p t).eps = K.logSize⁻¹)
    (g : Glide p) {θ} (a : Arc θ)
    (b : ∀ t ∈ delta, High (beam B) (θ t)) :
    Picture p B θ := by
  intro e h he
  refine Stern.scene he h pr s eps g a fun t ht =>
    (price_iff_kbound.mp ((b t ht).price.mono ?_)).trans h
  change (B).H/2 ≤ 1-a₀
  simp only [Meter.H, Meter.a, Meter.preset, ↓reduceIte]
  price []

theorem glide_const (p : Camp T) : Glide (fun _ => p) where
  fixed _ _ := ⟨rfl, rfl, rfl, rfl⟩
  share _ := .const _
  key _ _ := .const _
  bound _ _ := by rw [sub_self, sub_self]; exact ⟨.zero, .zero⟩

/-! ### Stationarity and inversion hypotheses -/

variable {p : Camp T} {s : Seat} {i : Clr}

theorem Standard.static_chorus (a : p.Standard) (pr : T.primary = true) (l ψ) :
    p.chorus T.live p.mm l ψ =
      ∑ k ∈ T.live, (2 * p.m k 0) * p.key l (T.line k) := by
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Fin.sum_univ_two]
  dsimp only [mm]
  rw [funext (a.static_m pr ((T.mem_live k).mp hk).play), p.classic_const]
  ring

open Matrix in
theorem Seal.rim (a : p.Seal s) (ψ) : s.rimLight ψ = s.rimLight 0 := by
  refine Eq.trans ?_ ((a.sturdy.rest rfl).W ψ _)
  apply congrArg s.W
  apply Subtype.ext
  change _ = (KS3.az ψ).rotate *ᵥ _
  rw [KS3.az_mulVec, KS2.longitude_val', KS2.longitude_val']
  funext i
  fin_cases i <;> simp [mul_comm]

theorem Seal.expect_eq (a : p.Seal s) (hi : T.Play i) (d ψ) :
    p.expect d i ψ = p.expect d i 0 := by
  rw [← zero_add ψ]
  exact a.std.expect_free (.inr a.primary) hi d 0

theorem Layout.gain_zero (g : p.Layout s) (pr : T.primary = true) (i) :
    p.gain s i 0 = p.rate s i := by
  rw [gain, income, g.std.static_chorus pr, g.std.cost, rate, fare]

theorem Layout.axial_toll [OperaTheory] (g : p.Layout s) (pr : T.primary = true)
    (geo : s.base.geo = 0) (hi : T.Play i) :
    s.toll 0 s.base i 0 0 = p.rate s i := by
  rw [OperaTheory.toll g (fun _ => pr) geo hi, g.gain_zero pr i]

theorem Seal.gain_rate (a : p.Seal s) (hi : T.Play i) (ψ) :
    p.gain s i ψ = p.rate s i := by
  rw [Camp.gain, income, a.std.static_chorus a.primary, a.rim ψ, Camp.cost,
    a.expect_eq hi _ ψ]
  rw [← Camp.cost, a.std.cost, rate, fare]

theorem Seal.accord (a : p.Seal s) : p.Accord s B where
  toLayout := a.toLayout
  sturdy := a.sturdy
  primary := a.primary
  noise _ := a.primary
  eps := by rw [a.eps]; simpa [Meter.preset] using ExactPrice.logSize.inv
  nu hi ψ := by rw [a.gain_rate hi, a.std.static_f a.primary hi ψ, a.nu hi]
  beat hi ψ := by
    rw [beat, beat, a.gain_rate hi, a.gain_rate hi,
      a.std.static_m a.primary hi ψ, a.std.static_f a.primary hi ψ,
      bump, bump, a.expect_eq hi _ ψ]
  speed noise _ hi ψ := by
    rw [a.gain_rate hi, ← a.speed hi noise]
    rw [h, h, a.std.static a.primary hi ψ]
  level e := Bool.noConfusion (a.primary.symm.trans e)
  relative e := Bool.noConfusion (a.primary.symm.trans e)
  pace := a.std.primaryPace a.primary
  picture := primaryPicture a.primary (fun _ _ => a.std) (fun _ _ => a.eps) (glide_const p)

theorem Glide.scale {p : K → Camp T} (h : Glide p) {a : K} (ha : Price 0 a) :
    Glide (fun t => p (a*t)) := by
  have v : Arc (a * ·) := (Arc.const _).mul .id
  have m : Set.MapsTo (a * ·) delta delta := fun _ ht => by simpa [mem_delta] using ha.mul_high (mem_delta.mp ht)
  exact {
    fixed := fun _ ht => by rw [mul_zero]; exact h.fixed _ (m ht)
    share := fun i => (h.share i).comp v m
    key := fun i j => (h.key i j).comp v m
    bound := fun _ ht => by rw [mul_zero]; exact h.bound _ (m ht) }

variable [LinearTheory]

theorem Seal.license (h : p.Seal s) : p.Licensed s B where
  toAccord := h.accord
  green := by
    cases e : T.noise
    · exact ⟨0, LinearTheory.zero_static (.inr e)⟩
    · exact h.static e

theorem seal_joint {P R : Type} [Reps P R] {p : P → Camp T} {s U}
    (h : ∀ x ∈ U, (p x).Seal (s x))
    (j : Seat.Joint s U)
    (k : ∀ g : Test U, Camp.Joint (fun x => p (g.app x)))
    (e : T.noise = true → ∀ x ∈ U, ∀ y ∈ U, p x = p y) :
    Seat.HeadJoint s (fun _ => B) U T.noise := by
  have ker : ∃ v, ∀ x ∈ U, (p x).RegularStatic v := by
    cases b : T.noise
    · exact ⟨0, fun _ _ => LinearTheory.zero_static (.inr b)⟩
    by_cases t : U.Nonempty
    · obtain ⟨x, hx⟩ := t
      obtain ⟨v, hv⟩ := (h x hx).static b
      exact ⟨v, fun y hy => (e b x hx y hy) ▸ hv⟩
    · exact ⟨0, fun y hy => (t ⟨y, hy⟩).elim⟩
  obtain ⟨_, v⟩ := ker
  exact LinearTheory.joint (fun x hx => (h x hx).accord) v j k

theorem seal_arc {p : K → Camp T} {s}
    (h : ∀ t ∈ delta, (p t).Seal (s t))
    (m : ∀ t ∈ delta, (s t).marks = (s 0).marks) (a : Arc s)
    (v : ∀ t ∈ delta, Price ((B).a * c 16) ((s t).pace (s 0)))
    (g : Glide p) :
    Seat.HeadArc s B T.noise := by
  have w : Arc fun t => (s t).W := a.1.2.2.2.2.2.2.2.1
  refine LinearTheory.arc {
    license := fun t ht => (h t ht).license
    picture := ?_
    fixed := m
    base := a.2
    times := a.1.2.2.2.1
    w := a.1.2.2.2.2.2.2.1
    field := fun _ _ _ => w.apply _
    step := v }
  intro x hx e
  have u (t) (ht : t ∈ delta) := h (x*t) (by simpa [mem_delta] using hx.mul_high (mem_delta.mp ht))
  exact primaryPicture (h _ zero_mem_delta).primary (fun t ht => (u t ht).std)
    (fun t ht => (u t ht).eps) (g.scale hx) (Arc.const 0) (fun _ _ => .zero)

end Camp

end

/-!
## 6. Primary responses

Exact detuning for flat primary chambers and reading Ward probes.
-/

section

def lowVoice : Tune → Bool
  | .odd .. => true
  | _ => false

namespace Camp
variable {p : Camp T} {s : Seat} {M : Meter}

/-! ### Common probes -/

theorem quiet_stride : Stride p M false 1 0 where
  twist := (Tray.Room.zero (q := 1)).toTwist
  twin := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  parity := ⟨fun _ => rfl, by simp, fun _ _ _ _ => by simp⟩
  across _ _ _ _ := by simp
  band _ := ⟨fun _ => .zero, fun _ => .zero, fun _ => .zero⟩
  beat _ _ := ⟨fun _ _ => .zero, fun _ _ => .zero, fun _ _ => .zero,
    fun _ => Gem.zero, fun _ _ => Gem.zero, Gem.zero⟩

theorem Accord.vocal_stride (a : p.Accord s M) {t : Tune} (v : t.vocal = true)
    (g : t.Fits s.board) :
    Stride p M (lowVoice t) 1 (s.strike t) := by
  cases t with
  | tap i t =>
    rw [a.tap_eq ((a.play _).mp g.1)]
    exact a.bell_stride g.2 _
  | odd i j =>
    rw [a.odd_eq (((a.pin _).mp g).live.play)]
    exact a.pluck_stride ..
  | hush => exact quiet_stride
  | sky | shove => cases v

variable [LinearTheory]

theorem Licensed.quiet (a : p.Licensed s M) {z}
    (e : T.all.Answer p false 0 z) : z = 0 := by
  obtain ⟨_, g⟩ := a.green
  exact LinearTheory.unique a.pace g (Bool.false_le _) e ⟨.zero, Tray.mark_zero ..⟩

theorem Licensed.notes_hush (a : p.Licensed s M) {z}
    (e : T.all.Answer p false (s.strike .hush) z) (r : Piper.Reed) :
    r.notes s .hush z := by
  rw [a.quiet e]
  constructor
  · intro i _; simp
  · intro i _ k; simp

/-! ### Primary notes -/

variable [DimpleLaw]

private theorem tail {b : Bool} (e : b = true) {q}
    (g : Allowed Selection.params b q) :
    let u := Hart.Theory.branch b q
    ∀ {v}, ActiveWave b 0 v →
    (∀ i ∈ active b, ∀ ψ, kip2 (u i ψ) (v i ψ) = 0 ∧ v i ψ = v i 0) →
    ∀ i ∈ active b, (kip2 (u i 0) (q.exchange b u v i 0)).re = 0 := by
  subst b; exact DimpleLaw.tail g

theorem Chiming.exact_listen {k : Clr} {t z}
    (h : p.Chiming (T.room k) t z)
    (a : p.Layout s) (pr : T.primary = true)
    (m : Lyric p M false z) (hk : T.Play k) :
    ∀ i, T.Play i →
    z.nu i / p.reed.freq i = p.reed.listen s.board i k t := by
  intro i hi
  let j : Fin 2 := 0
  have e (c) := tail pr (h.std.allowed c) (m.actors h.answer c j)
    (fun x hx ψ => by
      change kip2 (p.states c x ψ) (z.u _ _ _) = _ ∧ _
      rw [← p.u_cast c (T.lo hx)]
      exact ⟨m.across _ (T.play_cast _ (T.lo hx)) j ψ, h.rest.u ..⟩)
  have g := h.reading (m.twin.lineup T (T.room i) j) hi.player 0
  dsimp only at g
  rw [hi.cast] at g
  rw [Piper.Reed.listen]
  change z.nu i / p.f i 0 = if |s.flag i| = |s.flag k| then _ else 0
  simp only [a.chamber hi hk]
  rw [g]
  have w : (kip2 (p.u i 0) _).re = 0 := e _ _ (hi.allLive pr).role
  rw [w, mul_zero, sub_zero]
  rfl

theorem Seal.notes_for (g : p.Seal s) {t : Tune} (v : t.vocal = true)
    (f : t.Fits s.board) {z} (e : T.all.Answer p false (s.strike t) z)
    (m : Lyric p Meter.preset (lowVoice t) z) : p.reed.notes s t z := by
  cases t with
  | tap i t =>
    have hi := (g.play i).mp f.1
    rw [g.tap_eq hi] at e
    obtain ⟨_, r⟩ := g.license.green
    have h := Chiming.of_answer g.license.pace (g.std.shifted g.primary) r f.2 e
    constructor
    · intro k hk
      change _ ≺ₖ 1
      rw [h.exact_listen g.toLayout g.primary m hi k ((g.play _).mp hk), sub_self]
      kgrow []
    · intro k hk j
      rw [h.geo]
      simp
  | odd => exact notes_odd g.toLayout f e m (fun _ => rfl)
  | hush => exact g.license.notes_hush e _
  | sky | shove => cases v

end Camp

theorem sealProvider [OperaTheory] [LinearTheory] [DimpleLaw] : SealTheory where
  fare g := g.fare
  rate g pr v _ hi := g.axial_toll pr v hi
  head g := LinearTheory.head g.license
  joint := Camp.seal_joint
  arc := Camp.seal_arc
  notes g n t f v := by
    have h := g.accord.vocal_stride v f
    obtain ⟨e, m⟩ := h.invert g.license n (Bool.false_le _)
    exact g.notes_for v f e m

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Principal.sealProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
