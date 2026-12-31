module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorEllBounded
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof.Model
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorRGeometryOrthogonal

/-!
# Profile estimates in the round band

Coordinate cost bookkeeping: `Port` is a point in the band from
a profile in a small-parameter cloud. The spike part (error from
Kerr) has small derivatives through order three except near the equator, while the
model (through first order from Kerr) has bounded derivatives
throughout the band.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped KSize

open Ultra Set ZoomCalc DSL AxK ZoomCalc.Cloud
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

set_option genSizeOf false
set_option genInjectivity false

/-!
## Higher derivative budgets
-/

section

variable [Overcast]
variable {A B : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
    [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]

/-- Pointwise use of cloud facts. -/
scoped macro "rainof " "[" hs:term,* "]" : tactic => do
  let mut proof : Lean.Term ← `(Fell.of_forall ?_)
  for h in hs.getElems do
    proof ← `(Fell.mp $h $proof)
  `(tactic| refine $proof)

/-- One order of derivative; measures cost r at direction scale d. -/
structure Grade (n : ℕ) (x : [Drop] → A) (d r : HK) (f : [Drop] → A → B) : Prop where
  hol : Fell (HolAt f x)
  test (v : [Drop] → Fin n → A) (hv : ∀ i, size (v i) ≲ᶜ d) : size (iterZ n f x v) ≲ᶜ r

variable {x : [Drop] → A} {f g : [Drop] → A → B}
    {d e r s : HK} {n : ℕ}

namespace Grade

theorem zero : Grade 0 x d r f ↔ Fell (HolAt f x) ∧ size (f x) ≲ᶜ r := by
  constructor
  · intro h
    exact ⟨h.hol, by simpa only [iterZ_zero] using h.test 0 (fun i => i.elim0)⟩
  · rintro ⟨h, k⟩
    refine ⟨h, fun v _ => ?_⟩
    simpa only [iterZ_zero]

theorem val (h : Grade 0 x d r f) : size (f x) ≲ᶜ r := (zero.mp h).2

theorem mono (h : Grade n x d r f) (k : r ≲ᶜ s) : Grade n x d s f :=
  ⟨h.hol, fun v hv => (h.test v hv).trans k⟩

theorem shrink (h : Grade n x d r f) (k : e ≲ᶜ d) : Grade n x e r f :=
  ⟨h.hol, fun v hv => h.test v (fun i => (hv i).trans k)⟩

theorem first (h : Grade 1 x d r f) {u : [Drop] → A} (hu : size u ≲ᶜ d) :
    size (difZ f x u) ≲ᶜ r := by
  simpa only [iterZ_one] using h.test (fun _ => u) (fun _ => hu)

theorem congr (h : Grade n x d r f) (k : ∀ [Drop] y, f y = g y) : Grade n x d r g := by
  rwa [show @g = @f by funext _ y; exact (k y).symm]

variable [ArcTheory]

theorem dir (h : Grade (n + 1) x d r f) {u : [Drop] → A} (hu : size u ≲ᶜ d) :
    Grade n x d r (fun y => difZ f y u) := by
  refine ⟨h.hol.mono (fun h => h.holAt_difZ_const _), fun v hv => ?_⟩
  have w := h.test (Fin.snoc (α := fun _ => A) v u) (by
    refine Fin.lastCases ?_ (fun i => ?_)
    · simpa only [Fin.snoc_last] using hu
    · simpa only [Fin.snoc_castSucc] using hv i)
  simpa only [iterZ_succ', Fin.snoc_last, Fin.snoc_castSucc] using w

end Grade

variable [GenericTheory]

theorem part_cost {ι : Type} [Finite ι] {u : [Drop] → ι → A} (h : size u ≲ᶜ d)
    (i : [Drop] → ι) : size (u i) ≲ᶜ d :=
  CBound.trans (CBound.of_le (.of_forall (by
    intro _
    rw [abs_of_nonneg (Cart.size_nonneg _)]
    exact (cart_size_apply u i).trans (le_abs_self _)))) h

theorem plus_cost {u v : [Drop] → A} (h : size u ≲ᶜ d) (k : size v ≲ᶜ d) :
    size (u + v) ≲ᶜ d := by
  have a : Fell (0 ≤ size (u + v) ∧ size (u + v) ≤ size u + size v) :=
    .of_forall ⟨Cart.size_nonneg _, Cart.size_add_le ..⟩
  cost [h, k, a]

omit [GenericTheory] in
theorem cost_eq {u v : [Drop] → A} (h : size u ≲ᶜ d) (e : Fell (u = v)) :
    size v ≲ᶜ d :=
  .trans (.of_le (e.mono fun e => le_of_eq (congrArg (fun x => |size x|) e.symm))) h

section
variable {u : [Drop] → A}

theorem unit_cost (h : Fell (size u ≤ 1)) : size u ≲ᶜ 1 :=
  CBound.of_le (h.mono fun h => by rwa [abs_of_nonneg (Cart.size_nonneg _), abs_one])

theorem Grade.test' (h : Grade n u 1 d f) {v : [Drop] → Fin n → A}
    (hv : Fell (size v ≤ 1)) : size (iterZ n f u v) ≲ᶜ d :=
  h.test v fun i => part_cost (unit_cost hv) i

theorem Grade.show_bound (h : Grade n u 1 d f) {r : HK} (k : d ≺ᶜ r)
    (pos : Fell (0 < r)) :
    Fell (∀ v, size v ≤ 1 → size (iterZ n f u v) ≤ r) := by
  drip v hv
  cost [h.test' hv, k, pos]

end

variable [ArcTheory]

theorem pi_cost {ι : Type} [Finite ι] {u : [Drop] → ι → A}
    (h : ∀ i, size (u i) ≲ᶜ d) : size u ≲ᶜ d := by
  have t : Tiny (A := K) (.atPt 0) d (fun _ => u) := .pi (fun i => .const (h i))
  exact t.bound

namespace Grade

theorem add (h : Grade n x d r f) (k : Grade n x d r g) :
    Grade n x d r (fun y => f y + g y) := by
  have p := h.hol.and k.hol
  refine ⟨p.mono (fun z => z.1.add z.2), fun v hv => ?_⟩
  exact cost_eq (plus_cost (h.test v hv) (k.test v hv))
    (p.mono fun z => (z.1.iterZ_add z.2 n v).symm)

/-- Change the direction scale. -/
theorem dilate (h : Grade n x d r f) (c : HK) (hc : Fell (c ≠ 0)) (he : e ≲ᶜ c * d) :
    Grade n x e (c^n * r) f := by
  refine ⟨h.hol, fun v hv => ?_⟩
  have hi i : size (c⁻¹ • v i) ≲ᶜ d := by
    simp only [Cart.size_smul]
    cost [hv i, he, hc]
  have b := h.test (fun i => c⁻¹ • v i) hi
  have u : size (c^n • iterZ n f x (fun i => c⁻¹ • v i)) ≲ᶜ c^n * r := by
    simp only [Cart.size_smul]
    cost [b]
  apply cost_eq u
  rainof [h.hol, hc]
  intro _ hf cn
  rw [hf.iterZ_dir_const_smul, inv_pow, smul_inv_smul₀ (pow_ne_zero _ cn)]

theorem from_unit (hf : Fell (HolAt f x))
    (h : Fell (∀ v, size v ≤ 1 → size (iterZ n f x v) ≤ r)) :
    Grade n x 1 r f := by
  refine ⟨hf, fun v hv => ?_⟩
  obtain ⟨c, cp, b⟩ := bound_one_iff.mp (pi_cost hv)
  refine ⟨c^n, pow_pos cp _, ?_⟩
  rainof [hf, h, b]
  intro _ hf h b
  have cp' : 0 < K.real c := by simpa using K.real_strictMono cp
  have w : size ((K.real c)⁻¹ • v) ≤ 1 := by
    rw [Cart.size_smul, abs_of_pos (inv_pos.mpr cp'), inv_mul_le_iff₀ cp', mul_one]
    exact (le_abs_self _).trans b
  have q := (h (fun i => (K.real c)⁻¹ • v i) w).trans (le_abs_self _)
  have p := pow_pos cp' n
  rw [hf.iterZ_dir_const_smul, Cart.size_smul, inv_pow, abs_of_pos (inv_pos.mpr p),
      inv_mul_le_iff₀ p] at q
  rwa [abs_of_nonneg (Cart.size_nonneg _), map_pow]

end Grade

/-- All directions small. -/
def Cheap (w : Spot A) (d : HK) : Prop :=
  ∀ u : [Drop] → A, (@u) ∈ w.dirs → size u ≲ᶜ d

variable {w : Spot A} {u : [Drop] → A}

omit [GenericTheory] [ArcTheory] in
theorem cheap_plus : Cheap (w.plus u) d ↔ size u ≲ᶜ d ∧ Cheap w d := by
  unfold Cheap Spot.plus
  exact List.forall_mem_cons

omit [GenericTheory] in
theorem grade_tiny (hw : Cheap w d)
    (h : ∀ n ≤ w.dirs.length, Grade n w.x d r f) : Tiny w r f := by
  induction w using Spot.induction generalizing f with
  | zero => exact tiny_pt.mpr (Grade.zero.mp (h 0 le_rfl))
  | step w u ih =>
    obtain ⟨cu, cw⟩ := cheap_plus.mp hw
    exact tiny_plus.mpr
      ⟨ih cw (fun n l => h n (Nat.le_succ_of_le l)),
       ih cw (fun n l => (h _ (Nat.succ_le_succ l)).dir cu)⟩

omit [GenericTheory] [ArcTheory] in
theorem tiny_grade (h : ∀ ds, ds.length ≤ n → Cheap ⟨x, ds⟩ d → Tiny ⟨x, ds⟩ r f) :
    Grade n x d r f := by
  induction n generalizing f with
  | zero => exact Grade.zero.mpr (tiny_pt.mp (h [] le_rfl (by simp [Cheap])))
  | succ n ih =>
    refine ⟨(h [] (Nat.zero_le _) (by simp [Cheap])).hol, fun v hv => ?_⟩
    simp only [iterZ_succ']
    refine (ih ?_).test _ (fun i => hv i.castSucc)
    intro ds l c
    have a : Tiny ((Spot.mk x ds).plus (v (Fin.last n))) r f :=
      h _ (Nat.succ_le_succ l) (cheap_plus.mpr ⟨hv _, c⟩)
    exact a.dif

theorem Cheap.aff (hw : Cheap w d) (v : [Drop] → A) (hv : size (w.x - v) ≲ᶜ d) :
    Tiny w d (fun y => y - v) := by
  induction w using Spot.induction with
  | zero =>
    exact tiny_pt.mpr ⟨.of_forall (HolAt.id.sub (HolAt.const _)), hv⟩
  | step w u ih =>
    obtain ⟨cu, cw⟩ := cheap_plus.mp hw
    refine tiny_plus.mpr ⟨ih cw hv, (Tiny.const cu).congr (.of_forall ?_)⟩
    intro _ y
    rw [HolAt.id.difZ_sub (HolAt.const _), difZ_id, difZ_const, sub_zero]

/-- Control on the nonconstant part of a jet (the constant
term needn't be bounded). -/
def Flex (w : Spot A) (d : HK) (f : [Drop] → A → B) : Prop :=
  Tiny w d (fun y => f y - f w.x)

theorem Tiny.flex (h : Tiny w d f) : Flex w d f :=
  h.sub (.const h.bound)

theorem Cheap.flex (h : Cheap w d) : Flex w d (fun y => y) :=
  h.aff w.x (by simp only [sub_self, Cart.size_zero]; cost [])

namespace Flex

omit [GenericTheory] [ArcTheory] [∀ [Drop], Cart A] in
theorem delta (h : Flex w d f) : Tiny w d (fun y => f y - f w.x) := h

omit [GenericTheory] [ArcTheory] [∀ [Drop], Cart A] in
theorem hol (h : Flex w d f) : Fell (HolAt f w.x) :=
  h.delta.hol.mono fun k => by
    simpa only [sub_add_cancel] using k.add (.const (f w.x))

omit [GenericTheory] [ArcTheory] in
theorem germ (h : Flex w d f) : Local w.x (HolAt f) :=
  h.hol.mono fun k => k.eventually

omit [ArcTheory] [∀ [Drop], Cart A] in
theorem of_pt (hf : Fell (HolAt f x)) : Flex (.atPt x) d f :=
  tiny_pt.mpr ⟨hf.mono (fun h => h.sub (.const _)),
    by simp only [Spot.atPt, sub_self, Cart.size_zero]; cost []⟩

omit [GenericTheory] [ArcTheory] [∀ [Drop], Cart A] in
theorem mono (h : Flex w d f) (k : d ≲ᶜ e) : Flex w e f := h.delta.mono k

omit [GenericTheory] [ArcTheory] [∀ [Drop], Cart A] in
theorem down (h : Flex (w.plus u) d f) : Flex w d f := h.delta.down

omit [GenericTheory]

theorem dif (h : Flex (w.plus u) d f) : Tiny w d (fun y => difZ f y u) := by
  apply h.delta.dif.congr
  hereof [h.down.germ]
  intro _ y hf
  rw [hf.difZ_sub (HolAt.const _), difZ_const, sub_zero]

theorem plus (h : Flex w d f) (k : Tiny w d (fun y => difZ f y u)) :
    Flex (w.plus u) d f := by
  refine tiny_plus.mpr ⟨h.delta, k.congr ?_⟩
  hereof [h.germ]
  intro _ y hf
  rw [hf.difZ_sub (HolAt.const _), difZ_const, sub_zero]

end Flex

/-- Higher-order error through a jet of a composition. -/
theorem Flex.post {p : [Drop] → A → KV n} (h : Flex w d p) (hd : Fell (d ≠ 0))
    {q : [Drop] → KV n → B} (k : ∀ j ≤ w.dirs.length, Grade j (p w.x) d r q) :
    Tiny w r (fun y => q (p y)) := by
  induction w using Spot.induction generalizing q with
  | zero x =>
    have z := k 0 le_rfl
    exact tiny_pt.mpr ⟨(h.hol.and z.hol).mono (fun l => l.2.comp l.1), z.val⟩
  | step w v ih =>
    refine tiny_plus.mpr ⟨ih h.down (fun j l => k j (Nat.le_succ_of_le l)), ?_⟩
    have term (i : Fin n) : Tiny w r (fun y =>
        (d⁻¹ • difZ p y v i) • difZ q (p y) (d • Pi.single i 1)) := by
      refine Tiny.smulL (((h.dif.apply i).times d⁻¹).mono ?_)
        (ih h.down (q := fun z => difZ q z (d • (Pi.single i 1 : KV n))) ?_)
      · cost [hd]
      intro j l
      exact (k _ (Nat.succ_le_succ l)).dir
        (((Like.single (w := w) (s := 1) i).1.scale d).bound)
    apply (Tiny.sums (u := Finset.univ) term).congr
    rainof [h.down.hol, (k 0 (Nat.zero_le _)).hol, hd]
    intro _ hp hq dn
    filter_upwards [hp.eventually, hp.contAtZ.tendsto.eventually hq.eventually] with y hy hqy
    rw [hqy.difZ_comp hy v]
    simp only [← hqy.difZ_dir_smul]
    rw [← hqy.difZ_dir_sum]
    congr 1
    refine Eq.trans (Finset.sum_congr rfl ?_) (Finset.univ_sum_single _)
    intro i _
    rw [smul_smul, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ dn, one_mul]
    funext j
    simp [Pi.single_apply]

end

/-!
## Profile
-/

section

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}

/-- A profile in a small-parameter cloud. -/
structure Climate (m s E : HK) (g : [Drop] → Background K) : Prop where
  small : m ≺ᶜ 1
  profile : Fell (Profile m s E g)

structure Port (m s E : HK) (g : [Drop] → Background K) (x : [Drop] → K4) : Prop
    extends Climate m s E g where
  band : Fell (x ∈ Round.band)

namespace Climate

variable (p : Climate m s E g)
include p

theorem pos : Fell (0 < m) := p.profile.mono Profile.m_pos

theorem m0 : m ≺ᶜ 1 ∧ Fell (0 < m) := ⟨p.small, p.pos⟩

theorem s0 : m ≺ᶜ 1 ∧ Fell (0 < m ∧ m^1000 ≤ s ∧ s ≤ m^999) :=
  ⟨p.small, p.profile.mono fun h => ⟨h.m_pos, h.s_lo, h.s_hi⟩⟩

theorem sm : s ≺ᶜ 1 := by cost [p.s0]

theorem s_pos : Fell (0 < s) := by cost [p.s0]

theorem ne : Fell (s ≠ 0) := by cost [p.s_pos]

theorem e0 : Fell (m ≤ E ∧ E ≤ 1) :=
  p.profile.mono fun h => ⟨h.loss_lo, h.loss_hi⟩

theorem breathes : Fell (Breathes g band) := p.profile.mono Profile.breathes

theorem port {x : [Drop] → K4} (hx : Fell (x ∈ band)) : Port m s E g x := ⟨p, hx⟩

end Climate

end

variable [GenericTheory]

section
open scoped KSolve

open ZoomCalc.BigZ KerrK
variable [Zoom] {n : ℕ}

theorem size_space (x : KV (n + 1)) : size (ksp x) ≤ size x :=
  size_vector_le (Cart.size_nonneg x) fun i => abs_apply_le_size x i.succ

theorem size_tx (a : K) (x : KV n) :
    size (ktx a x) ≤ max |a| (size x) := by
  refine size_vector_le_iff.mpr (Fin.cases ?_ fun i => ?_)
  · simpa only [ktx, Fin.cons_zero] using le_max_left |a| (size x)
  · simpa only [ktx, Fin.cons_succ] using (abs_apply_le_size x i).trans (le_max_right |a| _)

theorem size_vec {v : KV n} {r : K} (p : 0 ≤ r) (h : v ⬝ᵥ v ≤ r^2) : size v ≤ r := by
  refine size_vector_le p fun i => abs_le.mpr (abs_le_of_sq_le_sq' ?_ p)
  rw [sq]
  exact le_trans (Finset.single_le_sum (f := fun i => v i * v i)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)) h

theorem size_unit {v : KV n} (h : v ⬝ᵥ v = 1) : size v ≤ 1 :=
  size_vec zero_le_one (by rw [h, one_pow])

theorem size_radius (x : K4) : size (ksp x) ≤ srad x :=
  size_vec (K.sqrt_nonneg _) (radial_sq x).symm.le

theorem size_dr {x : K4} (h : srad x ≠ 0) : size (dr x) ≤ 1 :=
  size_unit (by rw [dr_dot, dr_write, ksp_ktx, dd h])

theorem size_axial (v : KV 3) : size (axial v) ≤ size v := by
  apply size_vector_le_iff.mpr
  intro i
  fin_cases i
  · change |-v 1| ≤ _; rw [abs_neg]; exact abs_apply_le_size ..
  · exact abs_apply_le_size v 0
  · exact le_trans (abs_zero (α := K)).le (Cart.size_nonneg v)

theorem size_axis (x : K4) : size (axis x) ≤ srad x := by
  rw [axis_write]
  exact (size_tx ..).trans (max_le (by rw [abs_zero]; exact K.sqrt_nonneg _)
    ((size_axial _).trans (size_radius x)))

theorem size_dyad (u v : K4) : size (Matrix.vecMulVec u v) ≤ size u * size v := by
  refine size_matrixK_le_iff.mpr fun i j => ?_
  rw [Matrix.vecMulVec_apply, abs_mul]
  exact mul_le_mul (abs_apply_le_size ..) (abs_apply_le_size ..)
    (abs_nonneg _) (Cart.size_nonneg _)

theorem size_dt : size dt ≤ 1 := size_unit (dt_dot _)

theorem size_tdiag (a : K) : size (1 - a • square dt) ≤ max 1 |1 - a| := by
  have e : dt = Pi.single 0 1 := by ext i; fin_cases i <;> simp <;> rfl
  refine size_matrixK_le_iff.mpr fun i j => ?_
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, square,
    Matrix.vecMulVec_apply, smul_eq_mul, e, Pi.single_apply]
  by_cases h : i = j
  · subst j
    by_cases k : i = 0 <;> simp [k]
  · rw [ite_eq_right h]
    have hz : i ≠ 0 ∨ j ≠ 0 := by
      by_cases hi : i = 0
      · exact .inr (fun hj => h (hi.trans hj.symm))
      · exact .inl hi
    rcases hz with p|p <;> simp [p]

theorem size_drag {x : K4} (hx : |srad x - 3| ≤ 0.01) : size (drag x) ≤ 0.4 := by
  rw [drag]
  have coeff : |-(K.sqrt 3 / srad x^3)| ≤ 0.066 := by
    have h : 2.99 ≤ srad x := by ksolve [hx]
    have g := pow_le_pow_left₀ (by norm_num) h 3
    have f : K.sqrt 3 ≤ 1.75 := by ksolve []
    ksolve [g, f]
  ksize [hx, size_dyad dt (axis x), size_dyad (axis x) dt, size_axis x, size_dt, coeff]

theorem size_schwarz {x : K4} (hx : |srad x - 3| ≤ 0.01) :
    size (schwarz x) ≤ 3.7 ∧ size (schwarzInv x) ≤ 3.7 := by
  have d : size (square (dr x)) ≤ 1 := by
    rw [square]
    ksize [size_dyad (dr x) (dr x), size_dr (x := x) (by ksolve [hx])]
  constructor
  · rw [schwarz, add_sub_right_comm]
    ksize [size_tdiag (2 - 2 / srad x), hx, d]
  · rw [schwarzInv, sub_right_comm]
    ksize [size_tdiag (2 + 2 / (srad x - 2)), hx, d]

end

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    {x : [Drop] → K4}

theorem band_sp (hx : Fell (x ∈ band)) : size (ksp x) ≲ᶜ 1 := by
  have h : Fell (0 ≤ size (ksp x) ∧ size (ksp x) ≤ srad x) :=
    .of_forall ⟨Cart.size_nonneg _, size_radius x⟩
  cost [h, band_val hx]

section

variable {A : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    {w : Spot A} {r : HK}

variable [ArcTheory]

theorem Tiny.space {X : [Drop] → A → K4} (h : Tiny w r X) :
    Tiny w r (fun y => ksp (X y)) :=
  .pi fun i => h.apply i.succ

theorem Flex.sp {X : [Drop] → A → K4} (h : Flex w 1 X) (b : Fell (X w.x ∈ band)) :
    Tame w (fun y => ksp (X y)) :=
  (h.delta.space.add (.const (band_sp b))).congr
    (.of_forall (by intro _ y; rw [ksp_sub, sub_add_cancel]))

end

/-- Denominator for equatorial spikes. -/
scoped macro:max "cup " m:term:max ppSpace x:term:max : term =>
  `($m^1001 + |$x 3|)

/-- Cost of first metric derivatives over the model. -/
scoped macro:max "mist " m:term:max ppSpace x:term:max : term =>
  `($m^1998 + $m^1999 / cup $m $x)

/-- Cost of second metric derivatives over the model. -/
scoped macro:max "hail " m:term:max ppSpace x:term:max : term =>
  `($m^1998 + $m^1999 / (cup $m $x)^2)

namespace Port

variable (p : Port m s E g x)
include p

section

omit [GenericTheory]

theorem shifted : 1 ≲ᶜ srad x := band_rad p.band

theorem rad_ne : Fell (srad x ≠ 0) := by cost [p.shifted]

theorem symm : Fell ((g x).IsSymm) :=
  (p.profile.and p.band).mono fun h => h.1.symm _ h.2

theorem cup_pos : Fell (0 < cup m x) := by cost [p.pos]

theorem mist_small : mist m x ≲ᶜ m^998 := by cost [p.m0]

theorem hail_cost : hail m x ≲ᶜ 1 / m^3 := by cost [p.m0]

end

theorem cup_bound : cup m x ≲ᶜ 1 := by
  have h : Fell (|x 3| ≤ size (ksp x)) := .of_forall (BigZ.abs_apply_le_size (ksp x) 2)
  cost [p.small, h, band_sp p.band]

omit [GenericTheory] in
theorem hol : Fell (HolAt g x) := by
  rainof [p.breathes, p.band]
  rintro _ ⟨e, _, h⟩ b
  exact ⟨e, h _ b⟩

variable [ArcTheory] [ElemTheory]

open KerrK

theorem kerr {ds} (c : Cheap ⟨x, ds⟩ 1) :
    Split ⟨x, ds⟩ s (bl (spin s)) schwarz drag :=
  kerr_split (c.flex.sp p.band) p.band p.sm

theorem lin (j) : Grade j x 1 1 (model s) :=
  tiny_grade fun _ _ c => (p.kerr c).like.sndT

theorem ker_lin (j) : Grade j x 1 (s^2) (bl (spin s) - model s) :=
  tiny_grade fun _ _ c => (p.kerr c).like.diff

theorem ker_sch (j) : Grade j x 1 s (bl (spin s) - schwarz) :=
  tiny_grade fun _ _ c => ((p.kerr c).constant p.sm.bound).diff

theorem sch (j) : Grade j x 1 1 schwarz :=
  tiny_grade fun _ _ c => (p.kerr c).base

theorem ker (j) : Grade j x 1 1 (bl (spin s)) :=
  tiny_grade fun _ _ c => (p.kerr c).like.fstT

theorem hol_spike : Fell (HolAt (g - bl (spin s)) x) :=
  (p.hol.and (p.ker 0).hol).mono fun z => z.1.sub z.2

variable {j : ℕ} {r : HK}

theorem spike (hj : j ≤ 3) :
    Grade j x 1 (10 * m^1999 / (cup m x)^j) (g - bl (spin s)) :=
  .from_unit p.hol_spike ((p.profile.and p.band).mono fun z => z.1.spike _ z.2 _ hj)

theorem spike0 : Grade 0 x 1 (m^1999) (g - bl (spin s)) :=
  (p.spike (by decide)).mono (by cost [])

theorem to_model (h : Grade j x 1 r (g - bl (spin s))) (b : s^2 ≲ᶜ r) :
    Grade j x 1 r (g - model s) :=
  (h.add ((p.ker_lin j).mono b)).congr fun _ => sub_add_sub_cancel _ _ _

theorem to_schwarz (h : Grade j x 1 r (g - bl (spin s))) (b : s ≲ᶜ r) :
    Grade j x 1 r (g - schwarz) :=
  (h.add ((p.ker_sch j).mono b)).congr fun _ => sub_add_sub_cancel _ _ _

theorem to_full (h : Grade j x 1 r (g - bl (spin s))) (b : 1 ≲ᶜ r) :
    Grade j x 1 r g :=
  (h.add ((p.ker j).mono b)).congr fun _ => sub_add_cancel _ _

theorem err0 : Grade 0 x 1 (m^1998) (g - model s) :=
  p.to_model (p.spike0.mono (by cost [p.m0])) (by cost [p.s0])

theorem err1 : Grade 1 x 1 (mist m x) (g - model s) :=
  p.to_model ((p.spike (by decide)).mono (by cost [p.pos])) (by cost [p.s0])

theorem err2 : Grade 2 x 1 (hail m x) (g - model s) :=
  p.to_model ((p.spike (by decide)).mono (by cost [p.pos])) (by cost [p.s0])

theorem schwarz0 : Grade 0 x 1 s (g - schwarz) :=
  p.to_schwarz (p.spike0.mono (by cost [p.s0])) (.refl _)

theorem schwarz1 : Grade 1 x 1 (m^998) (g - schwarz) :=
  p.to_schwarz ((p.spike (by decide)).mono (by cost [p.m0])) (by cost [p.s0])

theorem full0 : Grade 0 x 1 1 g :=
  p.to_full (p.spike0.mono (by cost [p.m0])) (.refl _)

theorem full1 : Grade 1 x 1 1 g :=
  p.to_full ((p.spike (by decide)).mono (by cost [p.m0])) (.refl _)

theorem full2 : Grade 2 x 1 (1 + hail m x) g :=
  p.to_full ((p.spike (by decide)).mono (by cost [p.m0])) (by cost [p.m0])

theorem crude2 : Grade 2 x 1 (1 / m^3) g :=
  p.full2.mono (by cost [p.hail_cost, p.m0])

theorem full3 : Grade 3 x 1 (1 / m^1004) g :=
  p.to_full ((p.spike (by decide)).mono (by cost [p.m0])) (by cost [p.m0])

theorem clear1 (hx : Fell (clear s x)) : Grade 1 x 1 (s * E) (g - model s) := by
  refine p.to_model (.from_unit p.hol_spike ?_) (by cost [p.s0, p.e0])
  rainof [p.profile, p.band, hx]
  exact fun h b c => (h.away _ b c).1

theorem clear2 (hx : Fell (clear s x)) : Grade 2 x 1 1 g := by
  refine p.to_full (.from_unit p.hol_spike ?_) (.refl _)
  rainof [p.profile, p.band, hx]
  exact fun h b c => (h.away _ b c).2

theorem polar_k (hx : Fell (0.09 ≤ |x 3|)) (hj : j ≤ 2) :
    Grade j x 1 (s^2) (g - bl (spin s)) := by
  refine .from_unit p.hol_spike ?_
  rainof [p.profile, p.band, hx]
  exact fun h b c => h.polar _ b _ c hj

theorem polar (hx : Fell (0.09 ≤ |x 3|)) (hj : j ≤ 2) :
    Grade j x 1 (s^2) (g - model s) :=
  p.to_model (p.polar_k hx hj) (.refl _)

theorem polar_sch (hx : Fell (0.09 ≤ |x 3|)) (hj : j ≤ 2) :
    Grade j x 1 s (g - schwarz) :=
  p.to_schwarz ((p.polar_k hx hj).mono (by cost [p.sm])) (.refl _)

-- Quantitative matrix bounds for Slate.

theorem like : Like (.atPt x) s g schwarz :=
  ⟨tiny_pt.mpr (Grade.zero.mp p.full0), tiny_pt.mpr (Grade.zero.mp (p.sch 0)),
    tiny_pt.mpr (Grade.zero.mp p.schwarz0)⟩

omit [GenericTheory] [ArcTheory] [ElemTheory] in
theorem sch_det : Fell ((schwarz x).det = -1) :=
  (band_pos p.band).mono fun v => (schwarz_facts v).1

theorem det : (g x).det + 1 ≲ᶜ s := by
  have h := p.like.det.diff.val
  change (g x).det - (schwarz x).det ≲ᶜ s at h
  cost! [p.sch_det, h]

theorem invertible : 1 ≲ᶜ (g x).det := by cost [p.det, p.sm]

theorem regular : Fell ((g x).det ≠ 0) := by cost [p.invertible]

theorem inverse : size ((g x)⁻¹) ≲ᶜ 1 :=
  (p.like.mi p.invertible (by change 1 ≲ᶜ (schwarz x).det; cost [p.sch_det])).fstT.bound

theorem close : Fell (size (g x - schwarz x) ≤ 0.41 * s) := by
  have k : Fell (size (drag x) ≤ 0.4) := p.band.mono fun b => size_drag b
  have e : size (g x - (schwarz x + s • drag x)) ≲ᶜ m^1998 := p.err0.val
  have tr : Fell (size (g x - schwarz x) ≤
      size (g x - (schwarz x + s • drag x)) + |s| * size (drag x)) := by
    rainof []
    intro _
    simpa only [add_sub_cancel_left, Cart.size_smul] using
      BigZ.size_sub_le_size_sub_add_size_sub (g x) (schwarz x + s • drag x) (schwarz x)
  have u : Fell (|s| * size (drag x) ≤ 0.4 * s) := by cost! +size [k, p.s_pos]
  have t : Fell (size (g x - (schwarz x + s • drag x)) ≤ 0.01 * s) := by cost [e, p.s0]
  cost! [u, t, tr]

omit [ArcTheory] [ElemTheory] in
theorem sch_norm : Fell (size (schwarz x) ≤ 3.7 ∧ size ((schwarz x)⁻¹) ≤ 3.7) := by
  rainof [p.band, band_pos p.band]
  intro _ b h
  rw [(schwarz_facts h).2]
  exact size_schwarz b

theorem norm : Fell (size (g x) ≤ 3.8) := by
  cost! +size [p.close, p.sm, p.sch_norm.left]

theorem norm_inv : Fell (size ((g x)⁻¹) ≤ 3.8) := by
  have h : size ((g x)⁻¹ - (schwarz x)⁻¹) ≲ᶜ s :=
    (p.like.mi p.invertible (by change 1 ≲ᶜ (schwarz x).det; cost [p.sch_det])).diff.bound
  cost! +size [h, p.sm, p.sch_norm.right]

theorem close_inv : Fell (size ((g x)⁻¹ - schwarzInv x) ≤ 100 * s) := by
  rainof [band_pos p.band, p.regular, p.close, p.norm_inv, p.sch_norm.right]
  intro _ b h c n k
  have e := schwarz_facts b
  have u : IsUnit (schwarz x).det := by rw [e.1]; simp
  rw [← e.2, BigZ.size_sub_rev, show (schwarz x)⁻¹ - (g x)⁻¹ =
      (g x)⁻¹ * (g x - schwarz x) * (schwarz x)⁻¹ by
    rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
        one_mul, mul_assoc, Matrix.mul_nonsing_inv _ u, mul_one]]
  ksize [c, n, k]

theorem offradial : Fell (∀ w, size w ≤ 1 → dr x ⬝ᵥ w = 0 →
    |bil (g x) (dr x) w| ≤ m^1998) := by
  have c : size (g x - bl (spin s) x) ≲ᶜ m^1999 := p.spike0.val
  have q : Fell (size (g x - bl (spin s) x) ≤ m^1998 / 16) := by cost [c, p.m0]
  rainof [p.symm, p.rad_ne, q]
  intro _ sym d c w hw ew
  have k := KerrK.bl_rad (spin s) ew
  unfold bil at *
  rw [dotProduct_comm, ← Matrix.vecMul_transpose, sym.eq, ← Matrix.dotProduct_mulVec]
  rw [← sub_zero (w ⬝ᵥ _), ← k, ← dotProduct_sub, ← Matrix.sub_mulVec]
  ksize [c, hw, size_dr d]

end Port

variable {C : HK}

/-- A cloud constant bigger than standard reals. -/
structure Plenty (C : HK) : Prop where
  big : 1 ≺ᶜ C
  pos : Fell (0 < C)

omit [GenericTheory] in
theorem Plenty.info (p : Plenty C) : 1 ≺ᶜ C ∧ Fell (0 < C) := ⟨p.big, p.pos⟩

theorem Port.slate [ArcTheory] [ElemTheory] (p : Port m s E g x)
    (c : Plenty C) : Fell (Slate C m s g x) := by
  have df {r : HK} (h : Grade 1 x 1 r (g - schwarz)) {v : [Drop] → K4}
      (hv : Fell (size v ≤ 1)) :
      size (difZ g x v - difZ schwarz x v) ≲ᶜ r :=
    cost_eq (h.first (unit_cost hv)) ((p.hol.and (p.sch 1).hol).mono
      fun z => z.1.difZ_sub z.2 _)
  rainmk
  · cost [p.det, p.sm]
  · cost! [p.norm]
  · cost! [p.norm_inv]
  · cost! [p.close, p.s_pos]
  · exact p.close_inv
  · drip v hv
    cost [p.full1.first (unit_cost hv), c.info]
  · drip v hv
    cost [df p.schwarz1 hv, p.m0]
  · drip hx v hv
    cost [df (p.polar_sch hx (by decide)) hv, p.s_pos, c.info]
  · drip hx
    exact (p.clear2 hx).show_bound c.big c.pos
  · have hp : Fell (0 < 1 / m^1010) := by cost [p.pos]
    rainof [p.crude2.show_bound (by cost [p.m0]) hp,
            p.full3.show_bound (by cost [p.m0]) hp]
    intro _ h k j l u
    rcases show j = 2 ∨ j = 3 by omega with rfl|rfl
    · exact h
    · exact k
  · exact p.offradial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof
