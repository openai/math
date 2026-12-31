module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes.Unwind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PriceAngularFlood
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Scoring the chimes

Reflecting proof, ADS iprice. We use flat-cell tide tests
and packet Ward identities. Here we introduce a flat model
for predicting the electric reading and how it changes with
four small shifts: primary clock and rotation triple.

* Cell: flash and jab (value and four-vector).
* All cells: hit and kick.

Each is quadratic in the packet argument, linear in the
test. A dose of satellite populations can be used in all of them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack Screen Matrix

variable [Request] [Design] [Block] [Loom]

abbrev Lever := Option (Fin 3)

/-- Basis, also for the four levers. -/
def pin {ι : Type} [DecidableEq ι] (i : ι) : ι → K := Pi.single i 1

omit [Loom] in
theorem pin_price {ι : Type} [DecidableEq ι] (i : ι) : Price 0 (pin i) := by
  intro j
  unfold pin
  by_cases h : j = i
  · rw [h, Pi.single_eq_same]; exact .one
  · rw [Pi.single_eq_of_ne h]; exact .zero

/-! ## Infinitesimal test shift and matching field. -/
open Classical in
def nudge (i : Site) (χ : Signal) : Lever → Signal
  | none => if i = 0 then Tide.grad χ else 0
  | some j => Tide.dTilt (pin j) χ

open Classical in
def stir (i : Site) (x : Sheaf) : Lever → Sheaf
  | none => if i = 0 then x.rTime 0 else 0
  | some j => x.rTurn (pin j)

variable {p q r b : ℝ} {χ : Signal}

section
omit [Loom]

theorem skew_price {a : Fin 3 → K} (ha : Price q a) : Price q (Lab.skewAxle a) := by
  intro i j
  have h k l : Price q (a k * pin j l - a l * pin j k) := by
    simpa only [add_zero] using ((ha k).mul (pin_price j l)).sub ((ha l).mul (pin_price j k))
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

theorem grad_test [KCartDiff] (h : Tide.Test p χ) : Tide.Test p (Tide.grad χ) where
  reg := h.reg.difZ_self (.const 1)
  cut {t} hn := by
    by_contra ht
    apply hn
    refine ((HasDifZ.const 0).congr ?_).difZ
    filter_upwards [disc_mem_nhdsZ 0] with s hs
    symm
    by_contra g
    apply ht
    simpa only [neg_sub, sub_add_cancel] using (mem_disc.mp hs).neg.price.add (h.cut g)

theorem grad_price [ArcTheory] (h : Tide.Test p χ) (hχ : Price b χ) :
    Price (b-p) (Tide.grad χ) := by
  intro t
  simpa only [Tide.grad, add_zero] using
    (h.reg.hol t (Set.mem_univ _)).price_difZ_disc (fun s _ => hχ s) mem_disc_self Price.one

theorem tilt_price [ArcTheory] {a} (ha : Price q a) (hχ : Price b χ) :
    Price (q+b) (Tide.dTilt a χ) :=
  fun t => Spectrum.price_dObs (skew_price ha) (hχ t)

end

theorem nudge_test [ArcTheory] [KCartDiff] (h : Tide.Test p χ) (i j) :
    Tide.Test p (nudge i χ j) := by
  cases j with
  | none =>
    rw [nudge]
    split
    · exact grad_test h
    · exact .zero
  | some j => exact h.dTilt _

theorem nudge_price [ArcTheory] (h : Tide.Test 1.1 χ) (hχ : Price b χ) (i j) :
    Price (b-1.1) (nudge i χ j) := by
  cases j with
  | none =>
    rw [nudge]
    split
    · exact grad_price h hχ
    · exact .zero
  | some j => exact (tilt_price (pin_price _) hχ).mono (by zprice [])

/-! ## Cell formulas -/

variable [Tide] [FloodLaw] {x y : Sheaf} {m : K}

def flash (m : K) (x : Sheaf) : Signal →ₗ[K] K where
  toFun χ := 2⁻¹ * budPair m x (testCol χ x)
  map_add' _ _ := by rw [FloodLaw.testCol_add_left, budPair_bilinear.add_right, mul_add]
  map_smul' _ _ := by
    rw [FloodLaw.testCol_smul_left, budPair_bilinear.smul_right, mul_left_comm]; rfl

def jab (i : Site) (m : K) (x : Sheaf) : Signal →ₗ[K] (Lever → K) where
  toFun χ j := budPair m (testCol χ x) (stir i x j)
  map_add' _ _ := funext fun _ => by
    rw [FloodLaw.testCol_add_left, budPair_bilinear.add_left]; rfl
  map_smul' _ _ := funext fun _ => by
    rw [FloodLaw.testCol_smul_left, budPair_bilinear.smul_left]; rfl

theorem flash_eq : flash m x χ = 2⁻¹ * budPair m x (testCol χ x) := rfl

theorem jab_eq {i j} : jab i m x χ j = budPair m (testCol χ x) (stir i x j) := rfl

theorem flash_integral (m x χ) :
    flash m x χ =
      ∫ᶻ w, m ^ satDeg w * (kip2 (x w) (Tide.op χ (x w))).re ∂gridZ := by
  rw [flash_eq, budPair, ← integralZ_const_mul]
  exact integralZ_congr fun w _ => by rw [testCol]; ring

theorem flash_one (x χ) :
    flash 1 x χ = ∫ᶻ w, (kip2 (x w) (Tide.op χ (x w))).re ∂gridZ := by
  simp only [flash_integral, one_pow, one_mul]

section
variable [TideDetail]

omit [FloodLaw] in
theorem testCol_inflate (χ x z) :
    testCol χ (Sheaf.inflate z x) = Sheaf.inflate z (testCol χ x) := by
  funext w
  rw [testCol, Sheaf.inflate, ← algebraMap_smul KC, TideDetail.op_smul,
    algebraMap_smul, Sheaf.inflate, testCol]

theorem flash_inflate (x z χ) :
    flash 1 (Sheaf.inflate z x) χ = flash (z^2) x χ := by
  rw [flash_eq, testCol_inflate, budPair_inflate, flash_eq]

/-- Ward rule: the jab represents the infinitesimal change of flash
as the test shifts. -/
theorem jab_flash (h : Tide.Test 1.1 χ) (hx : x.Plain) (i m j) :
    jab i m x χ j = flash m x (nudge i χ j) := by
  have h' : Tide.Test 10 χ := h.mono (by norm_num)
  have hp : (0 : ℝ) < 10 := by norm_num
  rw [jab_eq]
  cases j with
  | some j =>
    rw [stir, nudge, flash_integral]
    exact integralZ_congr fun w _ => by
      rw [TideDetail.ward_tilt _ hp h' (hx.band w)]
      rfl
  | none =>
    rw [stir, nudge]
    split
    · rw [flash_integral]
      have e (f) : rEnergy 0 f = mADens 1 f := by funext z; simp [rEnergy, mADens]
      exact integralZ_congr fun w _ => by
        rw [TideDetail.ward_time hp h' (hx.band w), Sheaf.rTime, e]
        rfl
    · rw [budPair_bilinear.zero_right, map_zero]

theorem jab_inflate [FitTheory] (h : Tide.Test 1.1 χ) (hx : x.Plain) (i z) :
    jab i 1 (x.inflate z) χ = jab i (z^2) x χ :=
  funext fun _ => by rw [jab_flash h (hx.inflate _), flash_inflate, jab_flash h hx]

end

section
variable [Degree.PairTheory]

theorem flash_price (h : Tide.Test 1.1 χ) (hb : Price b χ)
    (hm : Price 0 m) (hx : x.Plain) (px : Price q x) :
    Price (b + 2*q - c 17) (flash m x χ) := by
  rw [flash_eq]
  zprice [price_budPair hx (FloodLaw.plain h hx) px (FloodLaw.testCol_price h hx hb px) hm]

theorem flash_sub [FitTheory] (h : Tide.Test 1.1 χ) (hb : Price b χ)
    (hm : Price 0 m) (hx : x.Plain) (hy : y.Plain)
    (px : Price q x) (py : Price q y) (pr : Price r (x-y)) :
    Price (b + q + r - c 17) (flash m x χ - flash m y χ) := by
  have e : flash m x χ - flash m y χ = 2⁻¹ * budPair m (x-y) (testCol χ (x+y)) := by
    rw [flash_eq, flash_eq, FloodLaw.testCol_add_right,
      budPair_bilinear.sub_left, budPair_bilinear.add_right, budPair_bilinear.add_right,
      ← FloodLaw.pair_symm h hx hy, budPair_comm m (testCol χ x) y]
    ring
  rw [e]
  zprice [price_budPair (hx.sub hy) (FloodLaw.plain h (hx.add hy)) pr
    (FloodLaw.testCol_price h (hx.add hy) hb (px.add py)) hm]

variable [ArcTheory] [KCartDiff] [TideDetail]

theorem jab_price (h : Tide.Test 1.1 χ) (hb : Price b χ)
    (hm : Price 0 m) (hx : x.Plain) (px : Price q x) (i) :
    Price (b + 2*q - c 18) (jab i m x χ) := by
  intro j
  rw [jab_flash h hx]
  exact (flash_price (nudge_test h _ _) (nudge_price h hb _ _) hm hx px).mono (by zprice [])

theorem jab_sub [FitTheory] (h : Tide.Test 1.1 χ) (hb : Price b χ)
    (hm : Price 0 m) (hx : x.Plain) (hy : y.Plain)
    (px : Price q x) (py : Price q y) (pr : Price r (x-y)) (i) :
    Price (b + q + r - c 18) (jab i m x χ - jab i m y χ) := by
  intro j
  rw [Pi.sub_apply, jab_flash h hx, jab_flash h hy]
  exact (flash_sub (nudge_test h _ _) (nudge_price h hb _ _)
    hm hx hy px py pr).mono (by zprice [])

end

/-! ## All sites -/

/-- Flat cell control column. -/
def write : Script →ₗ[K] Bank →ₗ[K] Bank :=
  LinearMap.mk₂ K (fun β X i => testCol (β i) (X i))
    (fun _ _ _ => funext fun _ => FloodLaw.testCol_add_left ..)
    (fun _ _ _ => funext fun _ => FloodLaw.testCol_smul_left ..)
    (fun _ _ _ => funext fun _ => FloodLaw.testCol_add_right ..)
    (fun _ _ _ => funext fun _ => FloodLaw.testCol_smul_right ..)

def gesture (X : Bank) (j : Lever) : Bank :=
  fun i => stir i (X i) j

def hit (lam : Dose) (X : Bank) : Script →ₗ[K] K where
  toFun β := 2⁻¹ * Bank.costPair lam X (write β X)
  map_add' _ _ := by
    rw [map_add, LinearMap.add_apply, Bank.costPair_bilinear.add_right, mul_add]
  map_smul' _ _ := by
    rw [map_smul, LinearMap.smul_apply, Bank.costPair_bilinear.smul_right, mul_left_comm]; rfl

def kick (lam : Dose) (X : Bank) : Script →ₗ[K] (Lever → K) where
  toFun β j := Bank.costPair lam (write β X) (gesture X j)
  map_add' _ _ := funext fun _ => by
    rw [map_add, LinearMap.add_apply, Bank.costPair_bilinear.add_left]; rfl
  map_smul' _ _ := funext fun _ => by
    rw [map_smul, LinearMap.smul_apply, Bank.costPair_bilinear.smul_left]; rfl

variable {β : Script} {lam : Dose} {X Y : Bank}

theorem write_site (β X i) : write β X i = testCol (β i) (X i) := rfl

theorem hit_eq : hit lam X β = 2⁻¹ * Bank.costPair lam X (write β X) := rfl

theorem kick_eq (j) : kick lam X β j = Bank.costPair lam (write β X) (gesture X j) := rfl

theorem hit_sum :
    hit lam X β = ∫ᶻ i, flash (lam i) (X i) (β i) ∂siteZ := by
  rw [hit_eq, Bank.costPair, ← integralZ_const_mul]; rfl

theorem kick_sum (j) :
    kick lam X β j = ∫ᶻ i, jab i (lam i) (X i) (β i) j ∂siteZ := rfl

theorem write_inflate [TideDetail] (β X z) :
    write β (Bank.inflate z X) = Bank.inflate z (write β X) :=
  funext fun _ => testCol_inflate ..

theorem hit_inflate [TideDetail] (X z β) :
    hit 1 (Bank.inflate z X) β = hit (z^2) X β := by
  rw [hit_eq, write_inflate, Bank.costPair_one, Bank.pair_inflate, hit_eq]

section
omit [Tide] [FloodLaw]

def spot (i j : Site) : K :=
  if j = i then 1 else 0

theorem lifts_spot (i : Site) : Lifts (spot i) :=
  ⟨fun y => if round y = round (rep i) then 1 else 0,
   fun _ _ _ h => reads_ite (Site.eq_ev h (.rep i)) .one .zero⟩

variable [FitTheory]

theorem gesture_plain (hx : X.Plain) (j) : (gesture X j).Plain := by
  cases j with
  | some j => exact hx.retain.spin _
  | none =>
    let x := (X 0).rTime 0
    have h : x.Plain := (hx.site 0).retain.time 0
    have e : gesture X none = fun i => spot 0 i • x := by
      funext i
      rw [gesture, stir, spot]
      split
      · subst i; exact (one_smul _ x).symm
      · rw [zero_smul]
    rw [e]
    exact ⟨((LiftsOn.id.fst).post (lifts_spot _)).smul
      (h.lifts.comp (.snd .id) (fun _ a => a)), fun _ => h.smul _⟩

/-- Replacing the actual bank clock by the primary flat clock. -/
theorem clock_price {g} (F : Full g) (hx : X.Plain) (px : Price q X) :
    Price (q + Vv/2) (g.u 0 • Bank.rTime g X - gesture X none) := by
  intro i
  rw [Pi.sub_apply, Pi.smul_apply, Bank.rTime, gesture, stir]
  have a := (hx.site i).actions (px i)
  split
  · subst i
    rw [smul_inv_smul₀ (F.ne _)]
    exact (a.timeDiff (F.narrow 0)).mono (by zprice [])
  · rename_i hi
    rw [sub_zero]
    zprice [F.primary, F.ordinary hi, a.time (F.small_scale i).price]

end

namespace Ink

section
omit [Tide] [FloodLaw]

theorem coarse (h : Ink b β) (i) : Tide.Test 1.1 (β i) :=
  (h.test i).mono (by unfold baseTier; zprice [])

theorem zero : Ink b 0 :=
  ⟨fun _ => .zero, LiftsOn.const 0, .zero⟩

theorem add (h : Ink b β) {γ} (g : Ink b γ) : Ink b (β + γ) :=
  ⟨fun i => (h.test i).add (g.test i), h.lifts.add g.lifts, h.price.add g.price⟩

theorem sub (h : Ink b β) {γ} (g : Ink b γ) : Ink b (β - γ) :=
  ⟨fun i => (h.test i).sub (g.test i), h.lifts.sub g.lifts, h.price.sub g.price⟩

theorem smul (h : Ink b β) {a : K} (ha : Price p a) : Ink (p + b) (a • β) :=
  ⟨fun i => (h.test i).smul _, (LiftsOn.const a).smul h.lifts, ha.smul h.price⟩

theorem smul₀ (h : Ink b β) {a : K} (ha : Price 0 a) : Ink b (a • β) :=
  zero_add b ▸ h.smul ha

end

variable (h : Ink b β)
include h

theorem plain (hx : X.Plain) : (write β X).Plain where
  site i := FloodLaw.plain (h.coarse i) (hx.site i)
  lifts :=
    (FloodLaw.testCol_joint b (fun i _ => h.coarse i) (fun i _ => h.price i)
      (fun i _ => hx.site i) (h.lifts.mono (Set.subset_univ _)) hx.lifts.bySite).mono
      fun _ hh => ⟨Set.mem_univ _, hh⟩

theorem write_price (hx : X.Plain) (px : Price q X) :
    Price (b + q - c 15) (write β X) :=
  fun i => FloodLaw.testCol_price (h.coarse i) (hx.site i) (h.price i) (px i)

theorem arc_write {X : K → Bank} (hx : ∀ t ∈ delta, (X t).Plain) (ax : Arc X) :
    Arc (fun t => write β (X t)) :=
  fun i => FloodLaw.testCol_arc (h.coarse i) (fun t ht => (hx t ht).site i) (ax i)

theorem hit_add (hx : X.Plain) (hy : Y.Plain) (lam) :
    hit lam (X + Y) β =
      hit lam X β + Bank.costPair lam (write β X) Y + hit lam Y β := by
  have e : Bank.costPair lam X (write β Y) = Bank.costPair lam (write β X) Y :=
    integralZ_congr fun i _ => (FloodLaw.pair_symm (h.coarse i) (hx.site i) (hy.site i) _).symm
  simp only [hit_eq, map_add, Bank.costPair_bilinear.add_left, Bank.costPair_bilinear.add_right,
    e, Bank.costPair_comm lam Y (write β X)]
  ring

variable [FitTheory] {C : Tray} {ext : Bool}

theorem tight (hc : C.Ready ext p) (hp : baseTier ≤ p) (hx : Bank.Tight C ext p X) :
    Bank.Tight C ext p (write β X) :=
  ⟨fun i => FloodLaw.tight ((h.test i).mono hp) (hc i) (hx.site i),
    (h.plain (hx.plain hc)).lifts⟩

theorem fits (hc : C.Buffered ext p) (hp : baseTier ≤ p) (hx : Bank.Fits C ext p X) :
    Bank.Fits C ext p (write β X) :=
  ⟨fun i => FloodLaw.fits ((h.test i).mono hp) (hc i) (hx.site i),
    (h.plain (hx.plain hc)).lifts⟩

theorem kick_inflate [TideDetail] (hx : X.Plain) (z) :
    kick 1 (X.inflate z) β = kick (z^2) X β := by
  funext j
  rw [kick_sum, kick_sum]
  exact integralZ_congr fun i _ => congrFun (jab_inflate (h.coarse i) (hx.site i) i (z i)) j

variable [Degree.PairTheory]

omit [FitTheory] in
theorem lifts_flash (hx : X.Plain) (hl : Lifts lam) :
    Lifts (fun i => flash (lam i) (X i) (β i)) := by
  simp only [flash_eq]
  exact (LiftsOn.const _).mul (Bank.lifts_site_budPair hx (h.plain hx) hl)

theorem lifts_jab (hx : X.Plain) (hl : Lifts lam) (j) :
    Lifts (fun i => jab i (lam i) (X i) (β i) j) :=
  Bank.lifts_site_budPair (h.plain hx) (gesture_plain hx j) hl

variable [SiteTheory]

omit [FitTheory] in
theorem hit_price (hx : X.Plain) (hl : Lifts lam) (pl : Price 0 lam) (px : Price q X) :
    Price (b + 2*q - c 17 - Jj) (hit lam X β) := by
  rw [hit_sum]
  exact price_siteZ (h.lifts_flash hx hl) fun i =>
    flash_price (h.coarse i) (h.price i) (pl i) (hx.site i) (px i)

theorem hit_sub (hx : X.Plain) (hy : Y.Plain) (hl : Lifts lam) (pl : Price 0 lam)
    (px : Price q X) (py : Price q Y) (pr : Price r (X-Y)) :
    Price (b + q + r - c 17 - Jj) (hit lam X β - hit lam Y β) := by
  rw [hit_sum, hit_sum, ← integralZ_sub]
  exact price_siteZ ((h.lifts_flash hx hl).sub (h.lifts_flash hy hl)) fun i =>
    flash_sub (h.coarse i) (h.price i) (pl i) (hx.site i) (hy.site i) (px i) (py i) (pr i)

variable [ArcTheory] [KCartDiff] [TideDetail]

theorem kick_price (hx : X.Plain) (hl : Lifts lam) (pl : Price 0 lam) (px : Price q X) :
    Price (b + 2*q - c 18 - Jj) (kick lam X β) := by
  intro j
  rw [kick_sum]
  exact price_siteZ (h.lifts_jab hx hl j) fun i =>
    jab_price (h.coarse i) (h.price i) (pl i) (hx.site i) (px i) i j

theorem kick_sub (hx : X.Plain) (hy : Y.Plain) (hl : Lifts lam) (pl : Price 0 lam)
    (px : Price q X) (py : Price q Y) (pr : Price r (X-Y)) :
    Price (b + q + r - c 18 - Jj) (kick lam X β - kick lam Y β) := by
  intro j
  rw [Pi.sub_apply, kick_sum, kick_sum, ← integralZ_sub]
  exact price_siteZ ((h.lifts_jab hx hl j).sub (h.lifts_jab hy hl j)) fun i =>
    jab_sub (h.coarse i) (h.price i) (pl i) (hx.site i) (hy.site i) (px i) (py i) (pr i) i j

end Ink

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes
