module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.PlaneThread

/-!
# Patching the ruling

We parametrize patches of the sphere of ruling labels, using
two components of the label. For the cubic
control problem, Fourier synthesis and a Volterra solver will
be applied in these patches. This file gives some coordinate
and regularity tools.

Coordinate order: 0 for q, 1 for z, 2 and 3 for transverse coordinates Y.
Our charts are for the compact geometry; the radial coordinate is
z = π/2 − spatial radius. The compact metric pulls back to have
cross term −2 D dq dz. Its YY part is (π/2 − z)² times H.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Set
open scoped Matrix
open scoped FastAdd ZoomCalc.Fast

/-- A signed coordinate axis, for choosing an angular chart. -/
abbrev Axis := Fin 3 × Bool

namespace Axis

variable [Zoom] (a : Axis)

/-- Signed component. -/
def face (n : KV 3) : K :=
  legSign a.2 * n a.1

/-- Two coordinates, in order cyclically after the chosen component. -/
def pick (n : KV 3) : KV 2 :=
  fun i => n (a.1 + i.succ)

/-- Reassemble a vector. -/
def stitch (t : K) (y : KV 2) : KV 3 :=
  fun i => Fin.cases (legSign a.2 * t) y (i - a.1)

/-- The chosen component for completing two coordinates to a unit vector. -/
def root (y : KV 2) : K :=
  K.sqrt (1 - y ⬝ᵥ y)

def fill (y : KV 2) : KV 3 :=
  a.stitch (root y) y

/-- Working patch. `root` at least 0.2 here. -/
def Good (y : KV 2) : Prop :=
  y ⬝ᵥ y ≤ 24/25

/-- A weight in a partition of unity. -/
def gate (n : KV 3) : K :=
  K.smoothTransition (10 * a.face n - 4)

def weight (n : KV 3) : K :=
  a.gate n / ∑ b : Axis, b.gate n

/-! ## Coordinate identities -/

theorem stitch_head (t y) :
    a.stitch t y a.1 = legSign a.2 * t := by
  simp [stitch]

theorem stitch_side (t y i) :
    a.stitch t y (a.1 + Fin.succ i) = y i := by
  simp [stitch]

theorem face_stitch (t y) :
    a.face (a.stitch t y) = t := by
  rw [face, stitch_head]
  unfold legSign
  cases a.2 <;> simp

theorem pick_stitch (t y) :
    a.pick (a.stitch t y) = y :=
  funext fun _ => stitch_side ..

theorem face_fill (y) :
    a.face (a.fill y) = root y :=
  face_stitch ..

theorem pick_fill (y) :
    a.pick (a.fill y) = y :=
  pick_stitch ..

omit [Zoom] in
/-- Case split on three components. -/
theorem splitIndex (P : Fin 3 → Prop) (head : P a.1)
    (side : ∀ i : Fin 2, P (a.1 + i.succ)) (i) : P i := by
  obtain ⟨j, rfl⟩ := (Equiv.addLeft a.1).surjective i
  cases j using Fin.cases with
  | zero => simpa using head
  | succ => exact side _

theorem stitch_pick (n : KV 3) :
    a.stitch (a.face n) (a.pick n) = n := by
  funext i
  cases i using splitIndex a with
  | head =>
    rw [stitch_head, face]
    unfold legSign
    cases a.2 <;> simp
  | side =>
    rw [stitch_side]
    rfl

theorem split_dot (n m : KV 3) :
    n ⬝ᵥ m = a.face n * a.face m + a.pick n ⬝ᵥ a.pick m := by
  unfold dotProduct
  rw [← Equiv.sum_comp (Equiv.addLeft a.1), Fin.sum_univ_succ]
  simp only [Equiv.coe_addLeft, add_zero]
  congr 1
  unfold face legSign
  cases a.2 <;> simp

theorem stitch_dot (s t : K) (u v : KV 2) :
    a.stitch s u ⬝ᵥ a.stitch t v = s*t + u ⬝ᵥ v := by
  rw [a.split_dot, face_stitch, face_stitch, pick_stitch, pick_stitch]

/-! ## Bounds -/

variable {a} {y : KV 2} {n : KV 3}

theorem entry_le {m} {v : KV m} (h : v ⬝ᵥ v ≤ 1) (i) : |v i| ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [sq_abs, sq, one_pow]
  exact le_trans (Finset.single_le_sum (f := fun i => v i * v i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)) h

theorem entry_price {m} {v : KV m} (h : v ⬝ᵥ v ≤ 1) :
    Price 0 v :=
  fun i => .of_abs_le (.one) ((entry_le h i).trans (le_abs_self _))

theorem Good.bounds (hy : Good y) : y ⬝ᵥ y ≤ 1 :=
  le_trans hy (by norm_num)

theorem Good.price (hy : Good y) : Price 0 y :=
  entry_price hy.bounds

theorem Good.rad (hy : Good y) : 1/25 ≤ 1 - y ⬝ᵥ y := by
  rw [le_sub_comm]
  refine le_trans hy ?_
  norm_num

theorem Good.root_sq (hy : Good y) : root y ^ 2 = 1 - y ⬝ᵥ y :=
  K.sq_sqrt (sub_nonneg.mpr hy.bounds)

theorem Good.le_root (hy : Good y) : 1/5 ≤ root y := by
  refine le_of_sq_le_sq ?_ (K.sqrt_nonneg _)
  rw [hy.root_sq]
  exact le_trans (by norm_num) hy.rad

theorem Good.unit (hy : Good y) (a : Axis) : a.fill y ⬝ᵥ a.fill y = 1 := by
  rw [fill, stitch_dot, ← sq, hy.root_sq, sub_add_cancel]

theorem good_pick (hn : n ⬝ᵥ n = 1) (ha : 1/5 ≤ a.face n) :
    Good (a.pick n) := by
  have h := mul_self_le_mul_self (show (0:K) ≤ 1/5 by norm_num) ha
  rw [a.split_dot] at hn
  unfold Good
  linarith only [h, hn]

theorem fill_pick (hn : n ⬝ᵥ n = 1) (ha : 0 ≤ a.face n) :
    a.fill (a.pick n) = n := by
  rw [fill, root, ← hn, a.split_dot, add_sub_cancel_right,
    ← sq, K.sqrt_sq ha, stitch_pick]

/-! ## Partition -/

theorem exists_face (hn : n ⬝ᵥ n = 1) :
    ∃ a : Axis, 1/2 ≤ a.face n := by
  by_contra! h
  have h₁ i : |n i| ≤ 1/2 := by
    refine abs_le.mpr ⟨neg_le.mp ?_, ?_⟩
    · simpa [face, legSign] using (h (i, false)).le
    · simpa [face, legSign] using (h (i, true)).le
  have h₂ i : n i * n i ≤ (1/2)*(1/2) := by
    rw [← abs_mul_abs_self (n i)]
    exact mul_self_le_mul_self (abs_nonneg _) (h₁ i)
  have h₃ := Finset.sum_le_sum (s := Finset.univ) fun i _ => h₂ i
  rw [Finset.sum_const, ← show n ⬝ᵥ n = ∑ i, n i * n i from rfl, hn] at h₃
  norm_num at h₃

theorem gate_nonneg (a : Axis) (n) : 0 ≤ a.gate n :=
  K.smoothTransition.nonneg _

theorem one_le_sum_gate (hn : n ⬝ᵥ n = 1) :
    1 ≤ ∑ a : Axis, a.gate n := by
  obtain ⟨a, ha⟩ := exists_face hn
  have H : a.gate n = 1 :=
    K.smoothTransition.one_of_one_le (by linarith only [ha])
  rw [← H]
  exact Finset.single_le_sum (f := fun b : Axis => b.gate n)
    (fun _ _ => gate_nonneg ..) (Finset.mem_univ _)

theorem sum_weight (hn : n ⬝ᵥ n = 1) :
    ∑ a : Axis, a.weight n = 1 := by
  unfold weight
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_sum_gate hn)))

theorem weight_zero (h : a.face n ≤ 2/5) : a.weight n = 0 := by
  have H : a.gate n = 0 :=
    K.smoothTransition.zero_of_nonpos (by linarith only [h])
  rw [weight, H, zero_div]

/-! ## Differential geometry

Explicit differential of `fill`. For transport of frequencies we
will use its transpose.
-/

variable (a)

/-- Differential of `fill` in direction `v`. -/
def tangent (y v : KV 2) : KV 3 :=
  a.stitch (-(y ⬝ᵥ v) / root y) v

/-- Transpose differential. -/
def tilt (y : KV 2) (e : KV 3) : KV 2 :=
  a.pick e - (a.face e / root y) • y

theorem tilt_dot (y : KV 2) (e v) :
    a.tilt y e ⬝ᵥ v = e ⬝ᵥ a.tangent y v := by
  rw [tilt, tangent, sub_dotProduct, smul_dotProduct, smul_eq_mul, a.split_dot e,
    face_stitch, pick_stitch]
  ring

theorem tilt_stitch (y : KV 2) (v) :
    a.tilt y (a.stitch 0 v) = v := by
  simp [tilt, face_stitch, pick_stitch]

theorem tangent_dot (hy : Good y) (v) :
    a.tangent y v ⬝ᵥ a.fill y = 0 := by
  have ne : root y ≠ 0 := (lt_of_lt_of_le (by norm_num) hy.le_root).ne'
  rw [tangent, fill, stitch_dot, div_mul_cancel₀ _ ne, dotProduct_comm y, neg_add_cancel]

theorem le_tangent (y : KV 2) (v) :
    v ⬝ᵥ v ≤ a.tangent y v ⬝ᵥ a.tangent y v := by
  rw [tangent, stitch_dot]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

theorem tangent_single_bound (hy : Good y) (i) :
    AbsV 5 (a.tangent y (Pi.single i 1)) := by
  intro k
  cases k using splitIndex a with
  | head =>
    have h : 0 < root y := lt_of_lt_of_le (by norm_num) hy.le_root
    rw [tangent, stitch_head, dotProduct_single, mul_one, abs_mul, abs_div, abs_neg,
      abs_of_pos h]
    have hs : |legSign a.2| = 1 := by
      unfold legSign
      cases a.2 <;> simp
    rw [hs, one_mul, div_le_iff₀ h]
    exact (entry_le hy.bounds i).trans
      ((div_le_iff₀' (by norm_num : (0:K) < 5)).mp hy.le_root)
  | side j =>
    rw [tangent, stitch_side, Pi.single_apply]
    split <;> norm_num

variable {A : Type}

section
variable [Add A] [SMul K A] {x u : A} {f : A → KV 2} {v : KV 2}

theorem root_dif [ElemTheory]
    (h : Good (f x)) (hf : HasDifZ f x u v) :
    HasDifZ (fun t => root (f t)) x u (-((f x) ⬝ᵥ v) / root (f x)) := by
  have hd : HasDifZ (fun t => f t ⬝ᵥ f t) x u (2 * ((f x) ⬝ᵥ v)) := by
    rw [dotProduct, Finset.mul_sum]
    exact .sum fun i _ =>
      ((hf.apply i).mul (hf.apply i)).congr_value (by ring)
  unfold root
  exact (((HasDifZ.const 1).sub hd).sqrt
    (lt_of_lt_of_le (by norm_num) h.rad)).congr_value (by ring)

theorem fill_dif [ElemTheory]
    (h : Good (f x)) (hf : HasDifZ f x u v) :
    HasDifZ (fun t => a.fill (f t)) x u (a.tangent (f x) v) := by
  rw [hasDifZ_pi_iff]
  intro i
  cases i using splitIndex a with
  | head =>
    simp only [fill, tangent, stitch_head]
    exact ((HasDifZ.const _).mul (root_dif h hf)).congr_value (by simp)
  | side j =>
    simp only [fill, tangent, stitch_side]
    exact hf.apply j

end

/-! ## Regularity -/

variable {A₀ : Type} [Reps A A₀] {P : Pad A}

theorem legSign_price (s) : Price 0 (legSign s) := by
  cases s
  · exact Price.one.neg
  · exact Price.one

section
variable {g : A → KV 3}

theorem fringe_pick (hg : Fringe P 0 g) : Fringe P 0 (fun t => a.pick (g t)) :=
  .pi fun _ => hg.apply _

theorem fringe_face (hg : Fringe P 0 g) : Fringe P 0 (fun t => a.face (g t)) :=
  ((Fringe.const (legSign_price _)).mul (hg.apply _)).mono (zero_add 0).ge

variable [ElemTheory] [ArcTheory]

theorem fringe_gate (hg : Fringe P 0 g) : Fringe P 0 (fun t => a.gate (g t)) :=
  .smoothTransition (.sub
    (((Fringe.const (.ofNat _)).mul (a.fringe_face hg)).mono (zero_add 0).ge)
    (.const (.ofNat _)))

theorem fringe_weight (hg : Fringe P 0 g) (h : ∀ t ∈ P.s, g t ⬝ᵥ g t = 1) :
    Fringe P 0 (fun t => a.weight (g t)) :=
  ((a.fringe_gate hg).div
    (.sum fun b _ => fringe_gate b hg)
    (fun t ht => ExactPrice.one.low.of_abs_le
      ((abs_one (α := K)).le.trans
        ((one_le_sum_gate (h t ht)).trans (le_abs_self _))))).mono (sub_self _).ge

end

theorem fringe_stitch {g : A → K} {f : A → KV 2}
    (hg : Fringe P 0 g) (hf : Fringe P 0 f) :
    Fringe P 0 (fun t => a.stitch (g t) (f t)) := by
  refine .pi ?_
  intro i
  cases i using splitIndex a with
  | head =>
    simp only [stitch_head]
    exact ((Fringe.const (legSign_price _)).mul hg).mono (zero_add 0).ge
  | side j =>
    simp only [stitch_side]
    exact hf.apply _

theorem Good.low_root (hy : Good y) :
    Low 0 (root y) := by
  have h : Low 0 ((1:K)/5) :=
    (ExactPrice.one.low.div (.ofNat _) (by norm_num)).mono (sub_self _).le
  exact h.of_abs_le ((abs_of_nonneg (by norm_num)).le.trans
    (hy.le_root.trans (le_abs_self _)))

section
variable [ElemTheory] {f : A → KV 2}

theorem fringe_root' (hf : Fringe P 0 f)
    (h : ∀ t ∈ P.s, Low 0 (1 - f t ⬝ᵥ f t)) :
    Fringe P 0 (fun t => root (f t)) :=
  (((Fringe.const Price.one).sub ((hf.dot hf).mono (zero_add 0).ge)).sqrt h).mono
    (zero_div _).ge

omit [ElemTheory] in
theorem Good.low (hy : Good y) : Low 0 (1 - y ⬝ᵥ y) := by
  rw [← hy.root_sq, sq]
  exact (hy.low_root.mul hy.low_root).mono (zero_add 0).le

theorem fringe_root (hf : Fringe P 0 f)
    (h : ∀ t ∈ P.s, Good (f t)) :
    Fringe P 0 (fun t => root (f t)) :=
  fringe_root' hf fun t ht => (h t ht).low

theorem fringe_fill (hf : Fringe P 0 f)
    (h : ∀ t ∈ P.s, Good (f t)) :
    Fringe P 0 (fun t => a.fill (f t)) :=
  a.fringe_stitch (fringe_root hf h) hf

theorem fringe_tangent [ArcTheory] {v : A → KV 2}
    (hf : Fringe P 0 f) (h : ∀ t ∈ P.s, Good (f t))
    (hv : Fringe P 0 v) :
    Fringe P 0 (fun t => a.tangent (f t) (v t)) :=
  a.fringe_stitch
    ((((hf.dot hv).mono (zero_add 0).ge).neg.div (fringe_root hf h)
      (fun t ht => (h t ht).low_root)).mono (sub_self _).ge) hv

end

/-- Slightly smaller patch, open at width 0. -/
def Room (y : KV 2) : Prop :=
  ∀ z ∈ disc 0 y, Good z

theorem Room.good (hy : Room y) : Good y :=
  hy y mem_disc_self

theorem Room.disc {z} (hy : Room y) (hz : z ∈ disc 0 y) : Room z :=
  fun _ hv => hy _ (disc_subset hz hv)

theorem room (h : y ⬝ᵥ y ≤ 9/10) : Room y := by
  have hy : Price 0 y := entry_price (h.trans (by norm_num))
  intro v hv
  have hv' : Price 0 v := sub_add_cancel v y ▸ (mem_disc.mp hv).price.add hy
  have hz : High 0 (v ⬝ᵥ v - y ⬝ᵥ y) := by
    rw [← sub_add_sub_cancel _ (y ⬝ᵥ v) _, ← sub_dotProduct, ← dotProduct_sub]
    exact .add
      (.sum fun i _ => (((mem_disc.mp hv).apply i).mul_price (hv' i)).mono (zero_add 0).ge)
      (.sum fun i _ => ((hy i).mul_high ((mem_disc.mp hv).apply i)).mono (zero_add 0).ge)
  have hl : Low 0 ((1:K)/20) :=
    (ExactPrice.one.low.div (.ofNat _) (by norm_num)).mono (sub_self _).le
  have hbound := (le_abs_self _).trans (hz.abs_lt hl).le
  rw [abs_of_nonneg (by norm_num)] at hbound
  exact (sub_le_iff_le_add.mp hbound).trans ((add_le_add le_rfl h).trans (by norm_num))

variable {a}

theorem room_pick (hn : n ⬝ᵥ n = 1) (ha : 1/3 ≤ a.face n) :
    Room (a.pick n) := by
  have h := mul_self_le_mul_self (show (0:K) ≤ 1/3 by norm_num) ha
  rw [a.split_dot] at hn
  exact room (by linarith only [h, hn])

end Axis

/-! ## Parametrized rays

Our polar coordinates are (q,z,Y): pencil time, normal distance
coordinate, and two angle components. We package a choice of chart
axis and ray coordinates into a `Ruling` for a day.
-/

def screen {α : Type} (v : Fin 4 → α) : Fin 2 → α :=
  fun i => v (yyIx i)

variable [Zoom]

/-- Radial range in the construction. -/
def Zs (d : Day) : Set K :=
  z '' d.booth.Ice d.ret

/-- From patch coordinates to a point of the pencil parametrization domain. -/
def Axis.host (a : Axis) (v : KV 4) : KV 4 :=
  ktx (v 0) (chi (v 1) • a.fill (screen v))

/-- Inverse to `host` in this patch. -/
def Axis.guest (a : Axis) (x : KV 4) : KV 4 :=
  point (x 0) (z x) (a.pick (sdir x))

/-- A patch axis and an individual ray, for one of the tilted
pencils and a leg (`true` for outgoing). We include a chord index
here to select a q-window. We won't need it for describing the
chart geometry per se. -/
structure Ruling (d : Day) where
  tilt : Tilt
  leg : Bool
  axis : Axis
  chord : K
  q : K
  y : KV 2

namespace Ruling

variable {d : Day} (r : Ruling d)

/-- Ray criteria. They do not depend on the leg. -/
structure OK : Prop where
  room : Axis.Room r.y
  int : IntK r.chord
  window : d.booth.Opal r.chord (3/4) r.q

def flip : Ruling d :=
  { r with leg := !r.leg }

abbrev pen : Pencil K := d.fleet.pen r.tilt

/-- Coordinate patch. Only uses tilt, leg and axis. -/
def chart (v : KV 4) : KV 4 :=
  r.pen.P r.leg (r.axis.host v)

def read (x : KV 4) : KV 4 :=
  r.axis.guest (r.pen.Q r.leg x)

/-- Patch coordinates. -/
def pt (h : K) : KV 4 :=
  point r.q h r.y

/-- Angular pencil label. -/
def n : KV 3 :=
  r.axis.fill r.y

/-- Ray in ambient coordinates. -/
def x (h : K) : KV 4 :=
  r.chart (r.pt h)

/-- Full Jacobian matrix of the patch. -/
def J (h : K) : Sq 4 K :=
  Cal.Jac r.chart (r.pt h)

def dq (h : K) : KV 4 :=
  r.pen.dq r.leg (r.x h)

/-- Pullback compact metric along the ray. -/
def g (h : K) : Sq 4 K :=
  (r.J h)ᵀ * d.g (r.x h) * r.J h

def H (h : K) : Sq 2 K :=
  ((chi h)^2)⁻¹ • yy (r.g h)

def D (h : K) : K :=
  (r.pen.speed d.g r.leg (r.x h))⁻¹

/-- Diffraction coordinate along the ray for a transverse frequency
specified in the ambient angular coordinates. -/
def W (e : KV 3) (h : K) : K :=
  e ⬝ᵥ (Bell.lens d.g r.pen r.leg (r.x h) *ᵥ e)

/-- Induced frequency in the Y coordinates of the chart. -/
def screenTilt (e : KV 3) : KV 2 :=
  r.axis.tilt r.y e

/-- Normal-frequency separation of a pencil pair at the wall. -/
def gap : K :=
  (-dr (r.x 0)) ⬝ᵥ (r.dq 0 - r.flip.dq 0)

end Ruling

/-! ## Vector helpers -/

theorem price_piHalf : Price 0 (K.pi/2) :=
  (Price.ofNat 2).of_le (zero_le_one.trans piHalf_mem.1) piHalf_mem.2

section
variable {α : Type}

omit [Zoom] in
theorem splitVec (P : Fin 4 → Prop) (u : P 0) (z : P 1)
    (screen : ∀ i, P (yyIx i)) (i) : P i := by
  cases i using Fin.cases with
  | zero => exact u
  | succ j =>
    cases j using Fin.cases with
    | zero => exact z
    | succ j => fin_cases j <;> [exact screen 0; exact screen 1]

omit [Zoom] in
theorem screen_point (u z) (y : Fin 2 → α) :
    screen (point u z y) = y := by
  funext i
  fin_cases i <;> rfl

omit [Zoom] in
theorem pt_side (u z) (y : Fin 2 → α) (i) :
    point u z y (yyIx i) = y i :=
  congrFun (screen_point ..) _

omit [Zoom] in
theorem point_screen (v : Fin 4 → α) :
    point (v 0) (v 1) (screen v) = v := by
  funext i
  cases i using splitVec with
  | u => rfl
  | z => rfl
  | screen i => exact congrFun (screen_point ..) i

end

theorem point_sub (u z y u' z' y') :
    point u z y - point u' z' y' = (point (u-u') (z-z') (y-y') : KV 4) := by
  funext i
  cases i using splitVec with
  | u => rfl
  | z => rfl
  | screen i =>
    fin_cases i <;> rfl

theorem point_price {p u z} {y : KV 2} (hu : Price p u) (hz : Price p z)
    (hy : Price p y) : Price p (point u z y) :=
  splitVec (fun i => Price p (point u z y i)) hu hz
    (fun i => pt_side u z y i ▸ hy i)

theorem point_high {p u z} {y : KV 2} (hu : High p u) (hz : High p z)
    (hy : High p y) : High p (point u z y) :=
  high_pi_iff.mpr (splitVec _ hu hz fun i =>
    pt_side u z y i ▸ hy.apply i)

theorem screen_high {p} {v : KV 4} (hv : High p v) :
    High p (screen v) :=
  high_pi_iff.mpr (fun _ => hv.apply _)

theorem screen_disc {p} {v w : KV 4} (hv : v ∈ disc p w) :
    screen v ∈ disc p (screen w) :=
  screen_high (mem_disc.mp hv)

namespace Axis

/-- Working angular patch, h controlled. -/
def stage : Set (KV 4) :=
  {v | Room (screen v) ∧ Price 0 (v 1)}

theorem stage_subset {v} (h : v ∈ stage) : disc 0 v ⊆ stage :=
  fun w hw => ⟨h.1.disc (screen_disc hw),
    sub_add_cancel (w 1) (v 1) ▸ ((mem_disc.mp hw).apply 1).price.add h.2⟩

theorem stage_cozy : (Mesh.disc 0 stage).Cozy :=
  Mesh.cozy_disc (fun _ => stage_subset)

theorem fringe_screen : Fringe (Mesh.disc 0 stage).pad 0 screen :=
  .mesh (.pi fun _ => LiftsOn.id.apply _)
    (fun _ hv => hv.1.good.price)
    (fun _ _ => hol_pi_iff.mpr fun _ => Hol.id.apply _)

theorem fringe_chi : Fringe (Mesh.disc 0 stage).pad 0 (fun v => chi (v 1)) :=
  (Fringe.const price_piHalf).sub
    (.mesh (LiftsOn.id.apply _) (fun _ hv => hv.2) (fun _ _ => Hol.id.apply _))

variable [ElemTheory] (a : Axis)

theorem fringe_host_side :
    Fringe (Mesh.disc 0 stage).pad 0 (fun v => chi (v 1) • a.fill (screen v)) :=
  (fringe_chi.smul (a.fringe_fill fringe_screen (fun _ hv => hv.1.good))).mono (zero_add _).ge

theorem lifts_host : LiftsOn a.host stage := by
  apply LiftsOn.pi
  exact Fin.cases (LiftsOn.id.apply 0) (fun i => a.fringe_host_side.lift.apply i)

theorem hol_host {v} (hv : v ∈ stage) :
    Hol a.host (disc 0 v) := by
  apply hol_pi_iff.mpr
  exact Fin.cases (Hol.id.apply 0) (fun i => (a.fringe_host_side.hol stage_cozy hv).apply i)

theorem host_disc [ArcTheory] {p} (hp : 0 ≤ p) {v} (hv : v ∈ stage) :
    MapsTo a.host (disc p v) (disc p (a.host v)) := by
  intro w hw
  rw [mem_disc, high_pi_iff]
  exact Fin.cases ((mem_disc.mp hw).apply 0) fun i =>
    (((a.fringe_host_side.hol stage_cozy hv).high_sub_disc
      (fun _ h => a.fringe_host_side.price (stage_subset hv h))
      (disc_anti hp hw) mem_disc_self (mem_disc.mp hw)).mono (by simp)).apply i

theorem host_map [ArcTheory] {p} (hp : 0 ≤ p) {s t}
    (hs : s ⊆ stage) (h : MapsTo a.host s t) :
    (Mesh.disc p s).pad.Map (Mesh.disc p t).pad a.host where
  lift := a.lifts_host.mono hs
  path hc :=
    ⟨⟨a.hol_host (hs hc.zero) hc.plot.1 (fun _ ht => disc_anti hp (hc.plot.2 ht)),
      fun _ ht => a.host_disc hp (hs hc.zero) (hc.plot.2 ht)⟩, fun _ ht => h (hc.maps ht)⟩

omit [ElemTheory] in
private theorem dif_ktx {v e : KV 4} {f : KV 4 → K} {g : KV 4 → KV 3}
    {b c} (hf : HasDifZ f v e b) (hg : HasDifZ g v e c) :
    HasDifZ (fun w => ktx (f w) (g w)) v e (ktx b c) :=
  hasDifZ_pi_iff.mpr (Fin.cases hf (fun i => hg.apply i))

theorem host_dif {v} (hv : Room (screen v)) (e) :
    HasDifZ a.host v e (ktx (e 0)
      ((0 - e 1) • a.fill (screen v) +
        chi (v 1) • a.tangent (screen v) (screen e))) := by
  have hd : HasDifZ screen v e (screen e) :=
    hasDifZ_pi_iff.mpr fun _ => HasDifZ.id.apply _
  have hr : HasDifZ (fun w => chi (w 1)) v e (0-e 1) :=
    (HasDifZ.const _).sub (HasDifZ.id.apply 1)
  exact dif_ktx (HasDifZ.id.apply 0) (hr.smul (a.fill_dif hv.good hd))

/-- Width control of the differential for use through ray transport. -/
theorem fringe_host_dif [ArcTheory] {e : KV 4} (he : Price 0 e) :
    Fringe (Mesh.disc 0 stage).pad 0 (fun v => difZ a.host v e) := by
  apply Fringe.pi
  intro i
  cases i using Fin.cases with
  | zero =>
    exact (Fringe.const (he 0)).congr (fun v hv => congrFun (a.host_dif hv.1 e).difZ.symm 0)
  | succ i =>
    -- explicit formula
    have h := (((Fringe.const (Price.zero.sub (he 1))).smul
      (a.fringe_fill fringe_screen (fun _ hv => hv.1.good))).add
        (fringe_chi.smul (a.fringe_tangent fringe_screen (fun _ hv => hv.1.good)
          (Fringe.const (show Price 0 (screen e) from fun _ => he _))))).mono (zero_add _).ge
    exact (h.apply i).congr (fun v hv => congrFun (a.host_dif hv.1 e).difZ.symm i.succ)

end Axis

theorem chi_z (x) : chi (z x) = srad x := by
  unfold chi z
  exact sub_sub_cancel ..

theorem srad_ktx_ray {h : K} (hh : 0 ≤ h)
    {n : KV 3} (hn : n ⬝ᵥ n = 1) (q : K) :
    srad (ktx q (h • n)) = h := by
  rw [srad, ksp_ktx, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, hn, mul_one, ← sq, K.sqrt_sq hh]

theorem unit_sdir {x} (hx : 0 < srad x) :
    sdir x ⬝ᵥ sdir x = 1 := by
  have hs : (srad x)^2 = ksp x ⬝ᵥ ksp x :=
    K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [sdir, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← hs, sq, inv_mul_cancel_left₀ hx.ne', inv_mul_cancel₀ hx.ne']

namespace Axis

variable (a : Axis) {v : KV 4} (hy : Good (screen v)) (hr : 0 < chi (v 1))
include hy hr

theorem srad_host : srad (a.host v) = chi (v 1) :=
  srad_ktx_ray hr.le (hy.unit a) _

theorem z_host : z (a.host v) = v 1 := by
  rw [z, a.srad_host hy hr, chi, sub_sub_cancel]

theorem sdir_host : sdir (a.host v) = a.fill (screen v) := by
  rw [sdir, a.srad_host hy hr, host, ksp_ktx,
    inv_smul_smul₀ hr.ne']

theorem guest_host : a.guest (a.host v) = v := by
  rw [guest, a.z_host hy hr, a.sdir_host hy hr, pick_fill, host, ktx_zero, point_screen]

omit hy hr

theorem host_guest {x} (hx : 0 < srad x) (ha : 0 ≤ a.face (sdir x)) :
    a.host (a.guest x) = x := by
  rw [guest, host, screen_point, fill_pick (unit_sdir hx) ha]
  change ktx (x 0) (chi (z x) • sdir x) = _
  rw [chi_z, sdir, smul_inv_smul₀ hx.ne', ktx_ksp]

end Axis

/-! ## Radial interval and retreats -/

section
variable {b : Ticks K} {e : K}

theorem ice_same {x y} (h : x ∈ b.Ice e) (hxy : srad x = srad y) :
    y ∈ b.Ice e := by
  simpa only [Ticks.Ice, mem_union, mem_ofPred_eq, Ticks.Lane, Yard, YardAt,
    z, hxy] using h

theorem ice_of_z {x} (h : z x ∈ z '' b.Ice e) : x ∈ b.Ice e := by
  obtain ⟨y,hy,h⟩ := h
  exact ice_same hy (by rw [← chi_z, h, chi_z])

/-- In contrast to Ice (which includes the halo), this is
a precise radial cutoff when needed. -/
def tip (b : Ticks K) (e : K) : K :=
  K.pi/2 - b.laneLow e

variable (h : b.Good) (hf : b.Frugal 0) (he : e ∈ Icc (-1) 1)

include h he

theorem tip_mem : tip b e ∈ Icc (1/2) (K.pi / 2) := by
  refine ⟨le_sub_iff_add_le.mpr
    (((add_le_add le_rfl (laneLow_mem h he).2).trans (by norm_num : (1:K)/2+1/2 ≤ 1)).trans
      piHalf_mem.1),
    sub_le_self _ ((le_trans h.m_pos.le) (laneLow_mem h he).1)⟩

theorem tip_price : Price 0 (tip b e) :=
  price_piHalf.sub (price_laneLow h he)

include hf

theorem z_ice_tip {u} (hu : u ∈ z '' b.Ice e) : Haze 0 u (tip b e) := by
  obtain ⟨x,hx,rfl⟩ := hu
  rcases ((ice_haze h hf he).mp hx).1 with hs|hs
  · exact .inl (sub_le_sub_left hs _)
  · exact .inr (by rwa [z, tip, sub_sub_sub_cancel_left])

/-- Box radial interval. -/
theorem z_ice_box : Icc 0 (tip b e) ⊆ z '' b.Ice e := by
  intro t ht
  let x := ktx 0 (chi t • (Pi.single 0 1 : KV 3))
  have hr : b.laneLow e ≤ chi t := le_sub_comm.mpr ht.2
  have hs : srad x = chi t :=
    srad_ktx_ray ((h.m_pos.le.trans (laneLow_mem h he).1).trans hr) (by simp) _
  have hz : z x = t := by rw [z, hs, chi, sub_sub_cancel]
  refine ⟨x,(ice_haze h hf he).mpr ⟨.inl (hs ▸ hr), .inl ?_⟩,hz⟩
  rw [hz]
  exact (neg_nonpos.mpr (mul_nonneg (by norm_num) wallUnit_pos.le)).trans ht.1

variable {e' : K}

omit he in
/-- Separation at a retreat. -/
theorem tip_separation (hlt : e < e') (gap : Low 0 (e'-e)) :
    tip b e' < tip b e ∧ Low 0 (tip b e - tip b e') := by
  have hd : tip b e - tip b e' = (e'-e) * (b.m * b.gap) := by
    rw [tip, tip, sub_sub_sub_cancel_left, laneLow_sub]
  rw [← sub_pos, hd]
  exact ⟨mul_pos (sub_pos.mpr hlt) (mul_pos h.m_pos h.gap_pos),
    (gap.mul (exact_lane_gap h hf).low).mono (zero_add _).le⟩

end

namespace Zs

variable {d : Day} (hd : d.Sound)

include hd

theorem range : d.ret ∈ Icc (-1) 1 :=
  ⟨le_trans (by norm_num) hd.ground.mem.1, hd.ground.mem.2⟩

theorem box : Icc 0 (tip d.booth.toTicks d.ret) ⊆ Zs d :=
  z_ice_box hd.ground.ticks hd.ground.frugal (range hd)

theorem zero : 0 ∈ Zs d :=
  box hd ⟨le_rfl, le_trans (by norm_num) (tip_mem hd.ground.ticks (range hd)).1⟩

variable [SpoolTheory]

theorem belt : Belt 0 wallFee (d.booth.Ice d.ret) :=
  belt_ice hd.ground.ticks hd.ground.frugal ⟨le_rfl, wallFee_pos.le⟩ (range hd)

variable {t : K}

theorem lt (ht : t ∈ Zs d) : t < K.pi / 2 :=
  (belt hd).lt ht

theorem chi_pos (ht : t ∈ Zs d) : 0 < chi t :=
  sub_pos.mpr (lt hd ht)

theorem chi_exact (ht : t ∈ Zs d) : ExactPrice 0 (chi t) := by
  obtain ⟨x,hx,rfl⟩ := ht
  rw [chi_z]
  exact (belt hd).exact_srad hx

theorem price (ht : t ∈ Zs d) : Price 0 t := by
  obtain ⟨x,hx,rfl⟩ := ht
  exact price_piHalf.sub ((belt hd).exact_srad hx).price

theorem uIcc (ht : t ∈ Zs d) : uIcc 0 t ⊆ Zs d :=
  (belt hd).seg (zero hd) ht

theorem Icc (ht : t ∈ Zs d) : Icc 0 t ⊆ Zs d :=
  fun _ h => uIcc hd ht
    ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_right _ _)⟩

theorem disc_subset (ht : t ∈ Zs d) : disc wallFee t ⊆ Zs d := by
  obtain ⟨x,hx,rfl⟩ := ht
  intro u hu
  let y := setZ u x
  have hr := (belt hd).exact_srad hx
  have hy : y ∈ d.booth.Ice d.ret := by
    apply (belt hd).cozy.sub hx
    apply (belt hd).cozy.disc hx
    rw [mem_disc, show y = x + (z x - u) • dr x from rfl,
      add_sub_cancel_left]
    exact ((mem_disc.mp hu).sub_symm.smul_price (fringe_dr.price hr)).mono (add_zero _).ge
  have hul : u < K.pi / 2 :=
    Haze.lt (.inr ((mem_disc.mp hu).mono wallFee_pos.le))
      (lt hd ⟨x,hx,rfl⟩)
      (chi_exact hd ⟨x,hx,rfl⟩).low
  exact ⟨y,hy,z_setZ ((belt hd).pos hx) hul⟩

end Zs

/-! ## Ray domain -/

namespace Ruling

variable {d : Day} (r : Ruling d)

theorem pt_q (h) : r.pt h 0 = r.q := rfl

theorem pt_h (h) : r.pt h 1 = h := rfl

theorem pt_y (h) : screen (r.pt h) = r.y :=
  screen_point ..

/-- Label in pencil coordinates. -/
abbrev host (h : K) : KV 4 := r.axis.host (r.pt h)

theorem host_eq (h) : r.host h = ktx r.q (chi h • r.n) := by
  rw [host, Axis.host, pt_q, pt_h, pt_y]; rfl

theorem host_q (h) : r.host h 0 = r.q := rfl

/-- For the other rays in this chart. -/
def change (v : KV 4) : Ruling d :=
  { r with q := v 0, y := screen v }

theorem pt_change (v) : (r.change v).pt (v 1) = v :=
  point_screen v

theorem chart_change (v) : (r.change v).chart = r.chart :=
  rfl

theorem x_change (v) : (r.change v).x (v 1) = r.chart v := by
  rw [x, pt_change, chart_change]

namespace OK

variable {r} (hr : r.OK)
include hr

theorem flip : r.flip.OK :=
  ⟨hr.room, hr.int, hr.window⟩

theorem n_unit : r.n ⬝ᵥ r.n = 1 :=
  hr.room.good.unit _

variable {h : K} (hd : d.Sound)

theorem pt_room : Axis.Room (screen (r.pt h)) := by
  rw [pt_y]
  exact hr.room

include hd

section
variable [Bell.WindowTheory]

theorem close : d.booth.Close d.ret r.q := by
  have w := Bell.WindowTheory.rules hd.ground.ticks
  have n : d.booth.Near r.chord 1 r.q :=
    w.opal_near (d' := 1) (by norm_num) hr.window
  apply w.close hr.int n
  rw [le_sub_comm]
  exact le_trans
    (div_le_div_of_nonneg_right hd.ground.mem.2 zero_le_two)
    (by norm_num)

theorem stable {v} (hv : v ∈ disc 0 (r.pt h)) : (r.change v).OK := by
  refine ⟨hr.pt_room.disc (screen_disc hv), hr.int, ?_⟩
  have high : High 0 (v 0 - r.q) := (mem_disc.mp hv).apply 0
  have k : High 0 ((v 0 - r.q) / d.booth.pitch) := by
    rw [div_eq_mul_inv]
    exact (high.mul_price hd.ground.frugal.pitch).mono (zero_add _).ge
  exact ((Bell.WindowTheory.rules hd.ground.ticks).opal_stable _ _ k).mpr hr.window

end

variable [SpoolTheory] (hz : h ∈ Zs d)
include hz

theorem z_host : z (r.host h) = h :=
  r.axis.z_host hr.pt_room.good (Zs.chi_pos hd hz)

theorem stage : r.pt h ∈ Axis.stage :=
  ⟨hr.pt_room, Zs.price hd hz⟩

theorem sdir_host : sdir (r.host h) = r.n := by
  rw [host, r.axis.sdir_host hr.pt_room.good (Zs.chi_pos hd hz), pt_y]
  rfl

theorem ice_host : r.host h ∈ d.booth.Ice d.ret :=
  ice_of_z (by rw [hr.z_host hd hz]; exact hz)

end OK

end Ruling

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic
