module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutGateway
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Means on a transverse section

ADS `demit`, imaginary returns. To integrate conservation laws at emission
we average over a box including two long intervals (time and axial coordinate,
in the pocket chart). We tilt in the slow angle so as to work at fixed slow phase.
We don't have to ensure exact periodicity in these two coordinates, nor Fourier
analyze *all* of the expressions we integrate. The costs of these faces in the
averaged balance laws are controlled by the box length. In the pocket angular
coordinate we have a short closed period via chart monodromy.

We include in the average both axial and label passive angles of the calculation.
This makes it easy to pair using packet decomposition when extracting the principal
terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

open Ultra ZoomCalc
variable [Request] [Design] [Forecast] [Zoom]

namespace Ward

abbrev Spot := Road.Point
abbrev Cube := (K × K × K) × (K × K)

def depth (z : Spot) : K := z.2.2 2
abbrev cylinder (s : Set K) := depth ⁻¹' s
abbrev slice (x : K) := cylinder {x}

end Ward

open Ward Set

namespace Gateway
variable (f : Gateway)

/-- Tilt in the passive slow angle. -/
def tilt : K := f.c.y.time.slow * f.c.b.pocketUnit * f.c.b.red

abbrev longFee : ℝ := f.c.f * f.c.m.v 242
def long : K := mon (-f.longFee)
abbrev lap : K := f.c.b.a * (2 * K.pi)

/-- Sampling a section with coordinates in a unit box.
We set passive temporal offset to zero.
Coordinates of the box, in order:
angular, temporal, axial, passive axial and passive label.
Time, axial and angle are in pocket coordinates. -/
def scan (x w : K) (c : Cube) : Spot :=
  let t := f.long * c.1.2.1
  (f.key.period * c.2.2,
    ![0, 2 * K.pi * c.2.1, w - f.tilt * t],
    ![t, f.long * c.1.2.2, x, f.lap * c.1.1])

@[simp] theorem depth_scan (x w : K) (c) : depth (f.scan x w c) = x := rfl

@[local zmove]
theorem lifts_scan : Lifts (fun z : K × K × Cube => f.scan z.1 z.2.1 z.2.2) := by
  unfold scan
  zmove

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Box mean at depth x, slow angle w. -/
def mean (h : Spot → B) (x w : K) : B :=
  ∫ᶻ c, h (f.scan x w c) ∂unitZ

/-- Integral across a slab. -/
def area (a b : K) (h : Spot → B) (w : K) : B :=
  ∫ᶻ x in a..b, f.mean h x w

section Linearity

theorem mean_congr {h k : Spot → B} {x} (e : EqOn h k (slice x)) (w) :
    f.mean h x w = f.mean k x w :=
  integralZ_congr fun _ _ => e rfl

theorem area_congr {a b} {h k : Spot → B}
    (e : EqOn h k (cylinder (uIcc a b))) (w) :
    f.area a b h w = f.area a b k w :=
  integralZ_congr fun _ hx =>
    integralZ_congr fun _ _ => e (hx ())

theorem mean_const (v : B) (x w) : f.mean (fun _ => v) x w = v :=
  unitZ_const _

variable (h k : Spot → B) (x w a b : K)

theorem mean_add : f.mean (fun z => h z + k z) x w = f.mean h x w + f.mean k x w :=
  integralZ_add ..

theorem mean_sub : f.mean (fun z => h z - k z) x w = f.mean h x w - f.mean k x w :=
  integralZ_sub ..

theorem mean_smul (p : K) : f.mean (fun z => p • h z) x w = p • f.mean h x w :=
  integralZ_smul ..

theorem mean_sum {ι : Type*} (t : Finset ι) (g : ι → Spot → B) :
    f.mean (fun z => ∑ i ∈ t, g i z) x w = ∑ i ∈ t, f.mean (g i) x w :=
  integralZ_sum ..

theorem area_add : f.area a b (fun z => h z + k z) w = f.area a b h w + f.area a b k w := by
  simp only [area, mean_add, integralZ_add]

theorem area_sub : f.area a b (fun z => h z - k z) w = f.area a b h w - f.area a b k w := by
  simp only [area, mean_sub, integralZ_sub]

theorem area_smul (p : K) : f.area a b (fun z => p • h z) w = p • f.area a b h w := by
  simp only [area, mean_smul, integralZ_smul]

theorem area_sum {ι : Type*} (t : Finset ι) (g : ι → Spot → B) :
    f.area a b (fun z => ∑ i ∈ t, g i z) w = ∑ i ∈ t, f.area a b (g i) w := by
  simp only [area, mean_sum, integralZ_sum]

end Linearity

variable [IntegrationTheory] [GenericTheory]
variable {B₀ : Type} [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  {h : Spot → B} {a b x w : K} {p : ℝ}

section Lifting
variable {P P₀ : Type} [Reps P P₀] {s : Set P} {h : P → Spot → B} {x w : P → K}

theorem lift_mean (hl : LiftsOn (Function.uncurry h) {z | z.1 ∈ s ∧ depth z.2 = x z.1})
    (hx : LiftsOn x s) (hw : LiftsOn w s) :
    LiftsOn (fun i => f.mean (h i) (x i) (w i)) s := by
  apply LiftsOn.integralZ_finite
  zmove [hl, hx, hw] <;> try zside
  exact fun _ ht => ⟨ht.1, rfl⟩

theorem lift_area (hl : LiftsOn (Function.uncurry h) (s ×ˢ cylinder (uIcc a b)))
    (hw : LiftsOn w s) :
    LiftsOn (fun i => f.area a b (h i) (w i)) s := by
  apply LiftsOn.integralZ_finite
  apply lift_mean <;> zmove [hl, hw] <;> try zside
  intro t ht
  refine ⟨ht.1.1, ?_⟩
  change depth t.2 ∈ uIcc a b
  rw [ht.2]
  exact ht.1.2 ()

end Lifting

theorem lift_window {s : Set K} (hl : LiftsOn h (cylinder s)) (w) :
    LiftsOn (f.mean h · w) s := by
  refine f.lift_mean ?_ .id (.const _)
  exact hl.comp LiftsOn.id.snd (fun _ hz => show depth _ ∈ s from hz.2.symm ▸ hz.1)

omit [IntegrationTheory] [GenericTheory] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] in
theorem lift_read (hl : LiftsOn h (slice x)) (w) : Lifts (h ∘ f.scan x w) := by
  zmove [hl] <;> try zside
  exact fun _ _ => rfl

theorem mean_price (hl : LiftsOn h (slice x)) (hp : ∀ z ∈ slice x, Price p (h z)) (w) :
    Price p (f.mean h x w) := by
  rw [← zero_add p]
  apply price_integralZ_finite (by rw [unitZ_mass]; exact .one) ((f.lift_read hl w).mono (subset_univ _))
  exact fun _ _ => hp _ rfl

omit [Request] [Design] [Forecast] [IntegrationTheory] [GenericTheory] in
theorem slice_subset {s : Set K} (hx : x ∈ s) : slice x ⊆ cylinder s :=
  fun _ hz => show depth _ ∈ s from (show depth _ = x from hz).symm ▸ hx

theorem area_price (len : Price 0 (b - a)) (hl : LiftsOn h (cylinder (uIcc a b)))
    (hp : ∀ z ∈ cylinder (uIcc a b), Price p (h z)) (w) : Price p (f.area a b h w) := by
  rw [← zero_add p]
  apply price_integralZ_finite
  · rw [boxZ_mass_k]
    exact len
  · rw [boxZ_set_k]
    exact f.lift_window hl w
  · rw [boxZ_set_k]
    intro x hx
    exact f.mean_price (hl.mono (slice_subset hx)) (fun _ hz => hp _ (slice_subset hx hz)) w

section Parameter
variable {α : Type} [Arcs α] {S : Set α} {H : α → Spot → B}

omit [GenericTheory] in
theorem mean_hol (hl : ∀ i ∈ S, LiftsOn (H i) (slice x))
    (hh : ∀ z ∈ slice x, Hol (H · z) S) (w) :
    Hol (fun i => f.mean (H i) x w) S :=
  hol_integralZ (fun _ _ => hh _ rfl) fun i hi =>
    (f.lift_read (hl i hi) w).integrableZ _

theorem area_hol (hl : ∀ i ∈ S, LiftsOn (H i) (cylinder (uIcc a b)))
    (hh : ∀ z ∈ cylinder (uIcc a b), Hol (H · z) S) (w) :
    Hol (fun i => f.area a b (H i) w) S := by
  apply hol_integralZ
  · rw [boxZ_set_k]
    intro x hx
    exact f.mean_hol (fun i hi => (hl i hi).mono (slice_subset hx))
      (fun z hz => hh z (slice_subset hx hz)) w
  · intro i hi
    apply LiftsOn.integrableZ
    rw [boxZ_set_k]
    exact f.lift_window (hl i hi) w

end Parameter

end Gateway

namespace Ward

/-- Direction of passive slow angle. -/
def slow (v : K) : Spot := (0, Pi.single 2 v, 0)

end Ward

namespace Gateway
variable (f : Gateway) {x : K}

theorem scan_add (x w v : K) (c : Cube) : f.scan x (w + v) c = f.scan x w c + slow v := by
  simp only [scan, slow]
  ext i
  · exact (add_zero _).symm
  · fin_cases i <;> simp [add_sub_right_comm] <;> rfl
  · simp

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem mean_shift (h : Spot → B) (x w v : K) :
    f.mean h x (w+v) = f.mean (fun z => h (z + slow v)) x w := by
  simp only [mean, scan_add]

theorem area_shift (a b) (h : Spot → B) (w v : K) :
    f.area a b h (w+v) = f.area a b (fun z => h (z + slow v)) w := by
  simp only [area, mean_shift]

variable [IntegrationTheory]
variable {B₀ : Type} [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  {h : Spot → B} {a b : K} {p : ℝ}

theorem mean_hol_w (hl : LiftsOn h (slice x))
    (hh : ∀ z ∈ slice x, Hol (fun v => h (z + slow v)) (disc p 0)) (w) :
    Hol (f.mean h x) (disc p w) := by
  apply hol_integralZ
  · intro c hc
    have e : ∀ v, f.scan x v c = f.scan x w c + slow (v - w) :=
      fun v => by rw [← scan_add, add_sub_cancel]
    conv => lhs; intro v; rw [e]
    apply (hh _ rfl).comp
    · zmove
    · intro v hv
      simpa only [mem_disc, sub_zero] using hv
  · exact fun _ _ => (f.lift_read hl _).integrableZ _

theorem area_hol_w [GenericTheory] (hl : LiftsOn h (cylinder (uIcc a b)))
    (hh : ∀ z ∈ cylinder (uIcc a b), Hol (fun v => h (z + slow v)) (disc p 0)) (w) :
    Hol (f.area a b h) (disc p w) := by
  apply hol_integralZ
  · rw [boxZ_set_k]
    intro x hx
    exact f.mean_hol_w (hl.mono (slice_subset hx)) (fun z hz => hh z (slice_subset hx hz)) w
  · intro v _
    apply LiftsOn.integrableZ
    rw [boxZ_set_k]
    exact f.lift_window hl v

/-- Inner pair-mean. -/
theorem mean_resolve (hl : LiftsOn h (slice x)) (w) :
    f.mean h x w =
      ∫ᶻ i, (∫ᶻ j, h (f.scan x w (i, j)) ∂unitZ) ∂unitZ :=
  unitZ_prod ((f.lift_read hl w).mono (subset_univ _))

end Gateway

/-! ## The mean of a derivative

We first record an elementary cube estimate in a convenient form.
If a directional derivative in one variable is integrated over a unit
cube, it is the integral of the jump on the corresponding faces.
-/

namespace Ward

section
omit [Request] [Design] [Forecast]
variable {A A₀ : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
variable {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
    {h d : A → B} (i : Cart.Index A)

omit [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀] in
private theorem update_step (x : A) (t s : K) :
    Cart.update x i t + s • Cart.unit i = Cart.update x i (t + s) := by
  classical
  apply Cart.coord.injective
  rw [map_add, map_smul, Cart.coord_unit]
  ext j
  by_cases hj : j = i
  · subst j; simp
  · simp [Cart.coord_update_of_ne _ hj, Pi.single_eq_of_ne hj]

@[local zmove]
private theorem lifts_update :
    Lifts (fun z : A × K => Cart.update z.1 i z.2) := by
  rw [Lifts, LiftsOn.coord_iff]
  intro j
  by_cases hj : j = i
  · subst j; simp_rw [Cart.coord_update_same]; exact .snd .id
  · simp_rw [Cart.coord_update_of_ne _ hj]
    exact LiftsOn.coord_iff.mp LiftsOn.id.fst _

variable [IntegrationTheory] [GenericTheory]

private theorem cube_ftc (hl : Lifts h) (dl : Lifts d)
    (hd : ∀ x, HasDifZ h x (Cart.unit i) (d x)) :
    integralZ unitZ d =
      ∫ᶻ x, h (Cart.update x i 1) - h (Cart.update x i 0) ∂unitZ := by
  rw [unitZ_update i (dl.mono (subset_univ _)), integralZ_swap_finite]
  · apply integralZ_congr
    intro x _
    refine integralZ_eq_sub (f := fun t => h (Cart.update x i t)) ?_ ?_ fun t _ => ?_
    · zmove [hl] <;> zside
    · zmove [dl] <;> zside
    · apply (hd _).congr_line
      exact .of_forall fun s => by rw [update_step, smul_eq_mul, mul_one]
  · zmove [dl] <;> zside

private theorem cube_price (hl : Lifts h) (dl : Lifts d)
    (hd : ∀ x, HasDifZ h x (Cart.unit i) (d x))
    {p : ℝ} (hp : ∀ x, Price p (h x)) : Price p (integralZ unitZ d) := by
  rw [cube_ftc i hl dl hd, ← zero_add p]
  apply price_integralZ_finite (by rw [unitZ_mass]; exact .one)
  · zmove [hl] <;> zside
  · exact fun _ _ => (hp _).sub (hp _)

private theorem cube_deck (hl : Lifts h) (dl : Lifts d)
    (hd : ∀ x, HasDifZ h x (Cart.unit i) (d x))
    (he : ∀ x, h (x + Cart.unit i) = h x) :
    integralZ unitZ d = 0 := by
  rw [cube_ftc i hl dl hd, ← integralZ_zero (B := B) (unitZ (A := A))]
  apply integralZ_congr
  intro x _
  have e := update_step i x 0 1
  rw [zero_add, one_smul] at e
  beta_reduce
  rw [← e, he, sub_self]

end

/-! ### Scanning coordinates -/

section
omit [Request] [Design] [Forecast]

def pdir (i : Fin 4) : Spot := (0, 0, Pi.single i 1)

private abbrev tI : Cart.Index Cube := .inl (.inr (.inl ()))
private abbrev zI : Cart.Index Cube := .inl (.inr (.inr ()))
private abbrev yI : Cart.Index Cube := .inl (.inl ())

private theorem units :
    Cart.unit tI = ((0, 1, 0), 0) ∧
    Cart.unit zI = ((0, 0, 1), 0) ∧
    Cart.unit yI = ((1, 0, 0), 0) := by
  let : DecidableEq (Cart.Index Cube) :=
    inferInstanceAs (DecidableEq ((Unit ⊕ Unit ⊕ Unit) ⊕ Unit ⊕ Unit))
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply Cart.coord.injective
    rw [Cart.coord_unit]
    funext i
    rcases i with ((_|(_|_))|(_|_)) <;> rfl

theorem slow_one (v : K) : slow v = v • slow 1 := by
  simp [slow]
  ext i
  simp [Pi.single_apply]

end

private theorem scan_shifts (f : Gateway) (x w : K) (c : Cube) (r : K) :
    f.scan x w (c + r • Cart.unit tI) =
      f.scan x w c + (r * f.long) • (pdir 0 - f.tilt • slow 1) ∧
    f.scan x w (c + r • Cart.unit zI) =
      f.scan x w c + (r * f.long) • pdir 1 ∧
    f.scan x w (c + r • Cart.unit yI) =
      f.scan x w c + (r * f.lap) • pdir 3 ∧
    f.scan (x + r) w c = f.scan x w c + r • pdir 2 := by
  rw [units.1, units.2.1, units.2.2]
  simp only [Gateway.scan, pdir, slow, Prod.add_def, Prod.smul_mk, Prod.sub_def,
    mul_zero, smul_zero, zero_sub, sub_zero, add_zero, smul_neg, smul_eq_mul, mul_one,
    Prod.mk.injEq, true_and]
  repeat' apply And.intro
  all_goals funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply]; fin_cases i
  all_goals simp <;> ring

/-- Tangential variation in a section field. -/
def along {B : Type} [Sub B] [SMul K B] [Prices B] (v : Spot) (h : Spot → B) (z : Spot) : B :=
  difZ h z v

/-- Regular current component at depths S. Use a set with a
margin, pdir.g. an interval closed under relatively infinitesimal
overshoots. -/
structure Run {B B₀ : Type} [Reps B B₀] [Prices B] [Arcs B]
    (f : Gateway) (p : ℝ) (S : Set K) (h : Spot → B) : Prop where
  lifts : LiftsOn h (cylinder S)
  wide : ∃ r, ∀ z ∈ cylinder S,
    disc r z ⊆ cylinder S ∧ Hol h (disc r z)
  lap : ∀ z ∈ cylinder S, h (z + f.lap • pdir 3) = h z
  bound : ∀ z ∈ cylinder S, Price p (h z)

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

namespace Run
open Gateway

variable {B₀ : Type} [Reps B B₀]
  {f : Gateway} {p : ℝ} {S : Set K} {x a b : K}
  {h : Spot → B} (rh : Run f p S h)
include rh

omit [AddCommGroup B] [Module K B] [Cart B] in
theorem holAt {z} (hz : z ∈ cylinder S) : HolAt h z :=
  let ⟨_, hw⟩ := rh.wide
  (hw z hz).2.atZ (.disc ..)

private theorem step_hasDifZ [ArcTheory]
    (hx : x ∈ S) (w : K) (i : Cart.Index Cube) (r : K) (v : Spot)
    (step : ∀ c t, f.scan x w (c + t • Cart.unit i) =
      f.scan x w c + (t*r) • v) (c) :
    HasDifZ (h ∘ f.scan x w) c (Cart.unit i)
      (r • along v h (f.scan x w c)) := by
  apply (((rh.holAt hx).hasDifZ v).dir_smul r).congr_line
  exact .of_forall fun _ => by rw [Function.comp_apply, step, mul_smul]

variable [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀] [TransferTheory] [FilterTheory]

theorem lifts_along (v : Spot) : LiftsOn (along v h) (cylinder S) :=
  let ⟨_, hw⟩ := rh.wide
  (rh.lifts.difZ_local hw).comp (f := fun z => (z,v))
    (.pair .id (.const _)) (fun _ hz => ⟨hz, trivial⟩)

variable [ArcTheory] [IntegrationTheory] [GenericTheory]

private theorem long_price
    (hx : x ∈ S) (w : K) (i : Cart.Index Cube) (v : Spot)
    (step : ∀ c t, f.scan x w (c + t • Cart.unit i) =
      f.scan x w c + (t * f.long) • v) :
    Price (f.longFee + p) (f.mean (along v h) x w) := by
  have m : Price p (f.long • f.mean (along v h) x w) := by
    rw [mean, ← integralZ_smul]
    exact cube_price i (f.lift_read (rh.lifts.mono (slice_subset hx)) w)
      ((LiftsOn.const _).smul (f.lift_read ((rh.lifts_along v).mono (slice_subset hx)) w))
      (rh.step_hasDifZ hx w i _ v step)
      (fun _ => rh.bound _ hx)
  have h := (Price.mon f.longFee).smul m
  rwa [long, mon_neg, smul_inv_smul₀ (mon_pos _).ne'] at h

private theorem time_price (hx : x ∈ S) (w) :
    Price (f.longFee + p) (f.mean (along (pdir 0) h) x w -
      f.tilt • f.mean (along (slow 1) h) x w) := by
  have e := rh.long_price hx w tI (pdir 0 - f.tilt • slow 1)
    (fun _ _ => (scan_shifts ..).1)
  refine Eq.mp (congrArg (Price _) ?_) e
  rw [← mean_smul, ← mean_sub]
  refine f.mean_congr (fun z hz => ?_) _
  have ha := rh.holAt (slice_subset hx hz)
  unfold along
  rw [ha.difZ_dir_sub, ha.difZ_dir_smul]

private theorem axial_price (hx : x ∈ S) (w) :
    Price (f.longFee + p) (f.mean (along (pdir 1) h) x w) :=
  rh.long_price hx w zI _ (fun _ _ => (scan_shifts ..).2.1)

private theorem angular (lf : f.lap ≠ 0) (hx : x ∈ S) (w) :
    f.mean (along (pdir 3) h) x w = 0 := by
  suffices h : f.lap • f.mean (along (pdir 3) h) x w = 0 by
    rw [← inv_smul_smul₀ lf (f.mean ..), h, smul_zero]
  rw [mean, ← integralZ_smul]
  refine cube_deck yI (f.lift_read (rh.lifts.mono (slice_subset hx)) w)
    ((LiftsOn.const _).smul (f.lift_read ((rh.lifts_along _).mono (slice_subset hx)) w))
    (rh.step_hasDifZ hx w yI _ _ fun _ _ => (scan_shifts ..).2.2.1) fun c => ?_
  have e := (scan_shifts f x w c 1).2.2.1
  simp_rw [one_smul, one_mul] at e
  simp only [Function.comp_apply, e]
  exact rh.lap _ hx

attribute [local zmove] Gateway.lifts_scan
omit [GenericTheory] in
private theorem slow_has (hx : x ∈ S) (w) :
    HasDifZ (f.mean h x) w 1 (f.mean (along (slow 1) h) x w) := by
  unfold mean
  refine hasDifZ_integralZ (g := fun v c => along (slow 1) h (f.scan x v c))
    .univ ?_ ?_ ?_
  · zmove [rh.lifts] <;> try zside
    exact fun _ _ => hx
  · zmove [rh.lifts_along] <;> try zside
    exact fun _ _ => hx
  · intro v _ c _
    apply ((rh.holAt hx).hasDifZ (slow 1)).congr_line
    exact .of_forall fun r => by rw [smul_eq_mul, mul_one, scan_add, slow_one r]

private theorem area_slow_has (hs : uIcc a b ⊆ S) (w) :
    HasDifZ (f.area a b h) w 1 (f.area a b (along (slow 1) h) w) := by
  refine hasDifZ_integralZ (μ := boxZ a b) (f := fun w x => f.mean h x w)
    (g := fun w x => f.mean (along (slow 1) h) x w) .univ ?_ ?_ ?_
  · refine f.lift_mean ?_ (.snd .id) (.fst .id)
    refine rh.lifts.comp (.snd .id) ?_
    intro t ht
    exact show depth t.2 ∈ S from ht.2.symm ▸ hs (ht.1.2 ())
  · refine f.lift_mean ?_ (.snd .id) (.fst .id)
    refine (rh.lifts_along _).comp (.snd .id) ?_
    intro t ht
    exact show depth t.2 ∈ S from ht.2.symm ▸ hs (ht.1.2 ())
  · exact fun _ _ _ hx => rh.slow_has (hs (hx ())) _

theorem radial (hs : uIcc a b ⊆ S) (w) :
    f.area a b (along (pdir 2) h) w = f.mean h b w - f.mean h a w := by
  unfold area mean
  rw [integralZ_swap_finite, ← integralZ_sub]
  · refine integralZ_congr' fun c _ => ?_
    refine integralZ_eq_sub (f := fun x => h (f.scan x w c)) ?_ ?_ ?_
    · zmove [rh.lifts] <;> try zside
      exact fun _ hx => hs hx
    · zmove [rh.lifts_along] <;> try zside
      exact fun _ hx => hs hx
    · intro x hx
      apply ((rh.holAt (z := f.scan x w c) (hs (uIoo_subset_uIcc_self hx))).hasDifZ (pdir 2)).congr_line
      exact .of_forall fun r => by rw [smul_eq_mul, mul_one, (scan_shifts ..).2.2.2]
  · zmove [rh.lifts_along] <;> try zside
    exact fun _ hx => hs (hx.1 ())

end Run

/-- Pocket-coordinate divergence. -/
def divergence (h : Fin 4 → Spot → B) (z : Spot) : B :=
  ∑ i, along (pdir i) (h i) z

omit [Request] [Design] [Forecast] in
theorem divergence_eq (h : Fin 4 → Spot → B) (z : Spot) :
    divergence h z =
      ∑ i, difZ (fun u => h i (z.1, z.2.1, u)) z.2.2 (Pi.single i 1) := by
  refine Finset.sum_congr rfl (fun i _ => difZ_congr_line (.of_forall fun t => ?_))
  simp [pdir, Prod.add_def]

open Gateway
variable {B₀ : Type} [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  [TransferTheory] [FilterTheory]
  {f : Gateway} {p : ℝ} {S : Set K} {h : Fin 4 → Spot → B}

theorem lifts_divergence (rh : ∀ i, Run f p S (h i)) :
    LiftsOn (divergence h) (cylinder S) := by
  unfold divergence
  exact LiftsOn.sum fun _ _ => (rh _).lifts_along _

variable [ArcTheory] [IntegrationTheory] [GenericTheory]

private theorem mean_divergence_aux
    (rh : ∀ i, Run f p S (h i)) (lf : f.lap ≠ 0) {x} (hx : x ∈ S) (w) :
    Price (f.longFee + p)
      (f.mean (divergence h) x w - f.mean (along (pdir 2) (h 2)) x w
        - f.tilt • f.mean (along (slow 1) (h 0)) x w) := by
  unfold divergence
  rw [mean_sum, Fin.sum_univ_four, (rh 3).angular lf hx w, add_zero, add_sub_cancel_right,
    add_sub_right_comm]
  exact ((rh 0).time_price hx w).add ((rh 1).axial_price hx w)

/-- Section mean of divergence at fixed slow angle.
Only the depth derivative and the drift in the slow angle
survive, up to the end face errors. -/
theorem mean_divergence (rh : ∀ i, Run f p S (h i)) (lf : f.lap ≠ 0)
    {x} (hx : x ∈ S) (w) :
    Price (f.longFee + p)
      (f.mean (divergence h) x w - f.mean (along (pdir 2) (h 2)) x w
        - f.tilt • difZ (f.mean (h 0) x) w 1) := by
  rw [((rh 0).slow_has hx w).difZ]
  exact mean_divergence_aux rh lf hx w

/-- Balance over a slab. -/
theorem area_divergence (rh : ∀ i, Run f p S (h i)) (lf : f.lap ≠ 0)
    {a b} (hs : uIcc a b ⊆ S) (len : Price 0 (b - a)) (w) :
    Price (f.longFee + p)
      (f.area a b (divergence h) w - (f.mean (h 2) b w - f.mean (h 2) a w)
        - f.tilt • difZ (f.area a b (h 0)) w 1) := by
  rw [← (rh 2).radial hs w, ((rh 0).area_slow_has hs w).difZ]
  unfold area
  rw [← integralZ_sub, ← integralZ_smul, ← integralZ_sub, ← zero_add (f.longFee + p)]
  apply price_integralZ_finite
  · rwa [boxZ_mass_k]
  · rw [boxZ_set_k]
    exact (((f.lift_window (lifts_divergence rh) w).sub
      (f.lift_window ((rh 2).lifts_along _) w)).sub
      ((LiftsOn.const _).smul (f.lift_window ((rh 0).lifts_along _) w))).mono hs
  · exact fun _ hx => mean_divergence_aux rh lf (hs (hx ())) w

end Ward

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
