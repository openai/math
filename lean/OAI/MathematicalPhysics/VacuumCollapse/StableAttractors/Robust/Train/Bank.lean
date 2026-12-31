module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Train
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinder -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRSupp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Estimate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.First -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderExtension

-- internal

/-!
# From monodromy contraction to exponentially weighted retarded estimates

Part of the exterior upgrade ([V] N4.1). The comparison operator Q has
regular local coefficients, controlled delayed memory, and is compiled to a
FIR block of period L.

* On each bounded time interval, a direct energy estimate and successive
  delay steps give control by forcing (Q u) and initial data.
* On one period, real supported monodromy-space data are approximated
  by homogeneous solutions' data. Thus one seam-to-seam transition is controlled
  relative to the monodromy prediction.
* Thus on n periods. If the monodromy power contracts, we can bank energy
  at the seams: each n-period step uses its starting trace energy and the
  slab forcing budget to pay for ending trace energy and whole-slab costs
  in the desired Q estimate (even charging with a slowly varying exponential
  weight). This concatenates with no loss.
* The retarded solvability we need comes already with the FIR theory.

This is `Bank.control`. Constants here are uniform under bounds appropriate
to the high-frequency family.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Bank

open scoped Accelerate FastAdditive

set_option autoImplicit false
noncomputable section

open StableAttractors.Extensions

open Cyl ER MeasureTheory Set _root_.Filter
open Wave hiding tube
open scoped Topology

@[expose] public section

abbrev Reg (R T : ℝ) := CylReg (E := Ten ℝ) 2 .supp (ball R) 0 T

/-- Slice energy norm. -/
def j (R : ℝ) (u : TenF) (t : ℝ) := norm2 (volume.restrict (ball R)) (slice (first u) t)

/-- The comparison operator setup with uniformity variables `R L d M`;
`b` is the FIR block for Q, g gives the principal part, d the delay. -/
structure Line (R L d M : ℝ)
    (g : TenF) (Q : TenF → TenF) (b : LinearBlock IdS) : Prop where
  valid : b.CylValid 200 .supp (ball R) 0 L
  seam : b.Seam 200 (ball R) 0 L
  resid {u} : Reg R L u → EqOn (b.resid u) (Q u) (cylinder R L)
  comm (m : ℤ) (u) : shift (m * L) (Q u) = Q (shift (m * L) u)
  periodic : Cyl.Periodic g L
  buffer : ∃ r > R, Energy.Regular (wp ∘ g) (tube r) ∧ Energy.Cost (wp ∘ g) (tube r) M
  cont {T u} : 0 < T → Reg R T u → ContinuousOn (Q u) (cylinder R T)
  sub {u v} : Reg R L u → Reg R L v → EqOn (Q (u - v)) (Q u - Q v) (cylinder R L)
  delay {T u} : 0 < T → Reg R T u → ∀ x ∈ cylinder R T,
    ∀ A ≥ 0, (∀ r ∈ Icc 0 (x 0 - d), j R u r ≤ A) →
      ‖princ g u x‖ ≤ M * ‖first u x‖ + ‖Q u x‖ + M * A

end

variable {R L d M : ℝ} {n : ℕ} {g : TenF} {Q : TenF → TenF} {b : LinearBlock IdS}
  {T : ℝ} {u : TenF}

public section

lemma compact (R T : ℝ) : IsCompact (cylinder R T) := /-impl-/
  (X.consEquiv 3).symm.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod (ball_compact R))

lemma first_cont {S} (hu : COn 2 u S) : ContinuousOn (first u) S := /-impl-/
  first_continuousOn (hu.lower (by decide))

lemma princ_cont {S} (hu : COn 2 u S) (hp : COn 1 (wp ∘ g) S) :
    ContinuousOn (princ g u) S := /-impl-/ by
  intro x hx
  have h := hu x hx
  exact (((h.pd 0 (l := 1) le_rfl).pd 0 (l := 0) le_rfl).sub
    (((hp x hx).lower (l := 0) (by decide)).wpAcc h)).continuousAt.continuousWithinAt

lemma reg (hu : Candidate R T u) : Reg R T u := /-impl-/
  ⟨fun x hx => hu.reg x hx.1, fun _ x hx => hu.support x hx.1 (lt_of_not_ge hx.2)⟩

lemma interior_time {x} (hx : x ∈ interior (cylinder R T)) : x 0 ∈ Ioo 0 T := /-impl-/
  ((interior_cyl (ball R) _ _).le hx).1

end

-- begin internal

/-! ### Energy

C² on cylinder and vanishing on slab outside the tube. To appeal to energy
we need room to spare in the support condition. Enlarge the window around
the cylinder; this is why we asked for a buffer on the principal part.
-/

lemma closed (T : ℝ) : IsClosed (Train.slab T) :=
  isClosed_Icc.preimage (continuous_apply 0)

lemma off (ht : 0 < T) (hu : Reg R T u) {x} (hx : x ∈ Train.slab T) (ho : x ∉ tube R)
    (hs : CAt 2 u x) (g : TenF) : first u x = 0 ∧ princ g u x = 0 :=
  first_off ht (fun y hy ho => hu.supported rfl y ⟨hy, ho⟩) hx ho hs g

lemma window (ht : 0 < T) (hu : Reg R T u) {r : ℝ} (hr : R < r) :
    ∃ S, Energy.Window (uIcc 0 T) S ∧ MeasurableSet S ∧ cylinder R T ⊆ S ∧
      closure S ⊆ cylinder r T ∧ COn 2 u (closure S) := by
  rw [uIcc_of_le ht.le]
  have hw : cylinder R T ⊆ interior ({x | CAt 2 u x} ∩ tube r) := by
    intro x hx
    rw [interior_inter, tube_interior]
    exact ⟨mem_interior_iff_mem_nhds.mpr ((hu.smooth x hx).ev (by norm_num)),
      lt_of_le_of_lt hx.2 hr⟩
  obtain ⟨U, hU, h1, h2⟩ := normal_exists_closure_subset (compact R T).isClosed isOpen_interior hw
  let S := Train.slab T ∩ U
  have h3 : closure S ⊆ {x | CAt 2 u x} ∩ tube r :=
    (closure_mono inter_subset_right).trans (h2.trans interior_subset)
  have h4 : closure S ⊆ cylinder r T := fun _ hx =>
    ⟨(closed T).closure_subset (closure_mono inter_subset_left hx), (h3 hx).2⟩
  refine ⟨S, ⟨inter_subset_left, ?_, ?_⟩, (closed T).measurableSet.inter hU.measurableSet,
    fun _ hx => ⟨hx.1, h1 hx⟩, h4, fun _ hx => (h3 hx).1⟩
  · exact fun _ hx => inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx.2))
  · exact (compact r T).isBounded.subset (subset_closure.trans h4)

/-- Excess forcing beyond the multiple of the first jet. -/
def excess (M : ℝ) (g u : TenF) (x : X 4) :=
  max (‖princ g u x‖ - M * ‖first u x‖) 0

lemma exc {S} (hu : COn 2 u S) (hp : COn 1 (wp ∘ g) S) :
    ContinuousOn (excess M g u) S :=
  ((princ_cont hu hp).norm.sub ((continuousOn_const (c := M)).mul (first_cont hu).norm)).sup
    (continuousOn_const (c := 0))

lemma paid (x) :
    ‖princ g u x‖ ≤ M * ‖first u x‖ + excess M g u x :=
  sub_le_iff_le_add'.mp (le_max_left ..)

def total (R T : ℝ) (f : X 4 → ℝ) := ∫ x in cylinder R T, f x
def sq {E : Type} [Norm E] (f : X 4 → E) (x) := ‖f x‖ ^ 2

lemma int {f : X 4 → ℝ} (hf : ContinuousOn f (cylinder R T)) :
    IntegrableOn f (cylinder R T) := hf.integrableOn_compact (compact R T)

lemma total_nn (f) (hf : ∀ x, 0 ≤ f x) : 0 ≤ total R T f :=
  setIntegral_nonneg (compact R T).measurableSet fun x _ => hf x

def tax (M T : ℝ) := Energy.tax (Ten ℝ) * M ^ 10 *
  Real.exp (Energy.tax (Ten ℝ) * M ^ 10 * |T - 0|)

lemma energy (ht : 0 < T) (hu : Reg R T u)
    {r} (hr : R < r) (hp : Energy.Regular (wp ∘ g) (tube r))
    (hm : 1 ≤ M) (hc : Energy.Cost (wp ∘ g) (tube r) M) :
    j R u T ^ 2 + total R T (sq (first u)) ≤
      tax M T * (j R u 0 ^ 2 + total R T (fun x => excess M g u x ^ 2)) := by
  obtain ⟨S, hw, hS, hsub, hbig, hs⟩ := window ht hu hr
  have sub : closure S ⊆ tube r := fun _ hx => (hbig hx).2
  have hz {x} (hx : x ∈ S) (ho : x ∉ tube R) :=
    off ht hu (hbig (subset_closure hx)).1 ho (hs x (subset_closure hx)) g
  have hb : Energy.Buffered S (first u) := by
    intro x hx ho
    have hn : x ∉ tube R := fun h => ho (hsub ⟨(hbig hx).1, h⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((tube_closed R).isOpen_compl.mem_nhds hn)] with y hy hn using (hz hy hn).1
  have sl {t} (hat : t ∈ Icc 0 T) : Energy.sliceSq S (first u) t = j R u t ^ 2 := by
    have hc : Continuous (X.cons (d := 3) t) := X.continuous_cons.comp
      (continuous_const.prodMk continuous_id)
    rw [j, norm2_sq]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hS.preimage hc.measurable)
      (fun _ hx => hsub ⟨hat, hx⟩) ?_
    rintro y ⟨hy, hyo⟩
    simp [(hz hy hyo).1]
  have hs1 (x) (hx : x ∈ S \ cylinder R T) :=
    hz hx.1 (fun hn => hx.2 ⟨(hbig (subset_closure hx.1)).1, hn⟩)
  rw [← sl (right_mem_Icc.mpr ht.le), ← sl (left_mem_Icc.mpr ht.le),
    total, total, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hsub,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hsub]
  · exact (Energy.estimate hw (hp.mono sub) (.inr hb) hs (hs.pd 0 le_rfl)
      hm (hc.mono sub) (exc hs (hp.mono sub).smooth)
      (fun x _ => by rw [Energy.norm_error_time]; exact paid x)).energy
  · intro x hx
    simp [excess, (hs1 x hx).1, (hs1 x hx).2]
  · intro x hx
    simp [sq, (hs1 x hx).1]

/-! ### Short estimates (any bounded interval)

The dues, i.e., the two spacetime costs, are paid by first-jet and excess
forcing costs (`bill`); the latter is controlled by Q forcing and slice
energies up through T minus delay (`lag`). Together with `energy` this
lets us iterate by delay steps.
-/

variable {f f₁ f₂ : X 4 → ℝ}

lemma total_bound (hf : ContinuousOn f (cylinder R T)) (h1 : ContinuousOn f₁ (cylinder R T))
    (h2 : ContinuousOn f₂ (cylinder R T)) {a b : ℝ}
    (h : ∀ x ∈ cylinder R T, f x ≤ a * f₁ x + b * f₂ x) :
    total R T f ≤ a * total R T f₁ + b * total R T f₂ := by
  unfold total
  have i1 := (int h1).integrable.const_mul a
  have i2 := (int h2).integrable.const_mul b
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  exact setIntegral_mono_on (int hf) (i1.add i2) (compact R T).measurableSet h

lemma cyl_mono {t} (ht : t ≤ T) : cylinder R t ⊆ cylinder R T :=
  fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans ht⟩, hx.2⟩

lemma trunc (hu : Reg R T u) {t} (ht : t ≤ T) : Reg R t u :=
  ⟨fun x hx => hu.smooth x (cyl_mono ht hx),
    fun h x hx => hu.supported h x ⟨⟨hx.1.1, hx.1.2.trans ht⟩, hx.2⟩⟩

lemma total_mono {t} (hf : ContinuousOn f (cylinder R T)) (hn : ∀ x, 0 ≤ f x) (ht : t ≤ T) :
    total R t f ≤ total R T f :=
  setIntegral_mono_set (int hf) (Eventually.of_forall hn) (Eventually.of_forall (cyl_mono ht))

def dues (g u : TenF) (x) := sq (first u) x + sq (princ g u) x

lemma dues_nn (g u : TenF) (x) : 0 ≤ dues g u x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma square_add (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  linarith only [sq_nonneg (a - b)]

lemma square_pay {v a b : ℝ} (hv : 0 ≤ v) (h : v ≤ a + b) :
    v ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 :=
  (pow_le_pow_left₀ hv h _).trans (square_add ..)

namespace Line
variable (h : Line R L d M g Q b)
include h

lemma wp_reg : COn 1 (wp ∘ g) (cylinder R T) := by
  obtain ⟨_, hr, hp, _⟩ := h.buffer
  exact fun x hx => hp.smooth x (le_trans hx.2 hr.le)

lemma dues_cont (hu : Reg R T u) : ContinuousOn (dues g u) (cylinder R T) :=
  ((first_cont hu.smooth).norm.pow 2).add ((princ_cont hu.smooth h.wp_reg).norm.pow 2)

lemma force_cont (ht : 0 < T) (hu : Reg R T u) : ContinuousOn (sq (Q u)) (cylinder R T) :=
  (h.cont ht hu).norm.pow 2

lemma bill (hu : Reg R T u) :
    total R T (dues g u) ≤
      (1 + 2 * M ^ 2) * total R T (sq (first u)) + 2 * total R T (fun x => excess M g u x ^ 2) := by
  refine total_bound (h.dues_cont hu) ((first_cont hu.smooth).norm.pow 2)
    ((exc hu.smooth h.wp_reg).pow 2) fun x _ => ?_
  unfold dues sq
  simp only [Pi.pow_apply]
  linarith only [square_pay (norm_nonneg _) (paid (M := M) (g := g) (u := u) x)]

lemma lag (hm : 1 ≤ M) (ht : 0 < T) (hu : Reg R T u) {A} (ha : 0 ≤ A)
    (ha' : ∀ t ∈ Icc 0 (T - d), j R u t ≤ A) :
    total R T (fun x => excess M g u x ^ 2) ≤
      2 * total R T (sq (Q u)) + (2 * M ^ 2 * A ^ 2) * total R T (fun _ => 1) := by
  refine total_bound ((exc hu.smooth h.wp_reg).pow 2) (h.force_cont ht hu)
    continuousOn_const fun x hx => ?_
  rw [mul_one, mul_assoc (2 : ℝ), ← mul_pow]
  refine square_pay (le_max_right ..) (max_le ?_ (by positivity))
  have := h.delay ht hu x hx A ha (fun t h0 => ha' t
    ⟨h0.1, h0.2.trans (sub_le_sub hx.1.2 le_rfl)⟩)
  linarith only [this]

end Line

lemma tax_nn : 0 ≤ tax M T :=
  mul_nonneg (mul_nonneg (Energy.tax_pos _).le (by positivity)) (Real.exp_pos _).le

lemma tax_mono (ht : 0 < T) (hle : T ≤ L) : tax M T ≤ tax M L := by
  have hx := (Energy.tax_pos (Ten ℝ)).le
  unfold tax
  gcongr

def Short (R L d M : ℝ) (C : ℝ) (r : ℝ) : Prop :=
  ∀ {g Q b}, Line R L d M g Q b →
    ∀ {T u}, 0 < T → T ≤ r → Reg R T u →
      j R u T ^ 2 + total R T (dues g u) ≤ C * (j R u 0 ^ 2 + total R T (sq (Q u)))

lemma next_short (hm : 1 ≤ M) (hd : 0 < d)
    {C r} (hc : 1 ≤ C) (hs : Short R L d M C r) :
    ∃ C' ≥ 1, Short R L d M C' (r + d) := by
  -- Costs relative to the data and Q forcing budget S: B for excess, Z for first jet.
  let V := total R (r+d) (fun _ => 1)
  let B := 2 + 2 * M ^ 2 * C * V
  let Z := tax M (r+d) * (1 + B)
  refine ⟨max 1 ((1 + 2 * M ^ 2) * Z + 2 * B), le_max_left .., ?_⟩
  intro g Q b h T u ht hr hu
  let S := j R u 0 ^ 2 + total R T (sq (Q u))
  have hj : j R u 0 ^ 2 ≤ S := le_add_of_nonneg_right (total_nn _ fun _ => sq_nonneg _)
  have hq : total R T (sq (Q u)) ≤ S := le_add_of_nonneg_left (sq_nonneg _)
  have hS := (sq_nonneg _).trans hj
  let X := total R T (fun x => excess M g u x ^ 2)
  have hx : 0 ≤ X := total_nn _ fun _ => sq_nonneg _
  have hxb : X ≤ B * S := by
    -- Pay for the lagged slice norms by the previous short estimate.
    have hj' (t) (ht' : t ∈ Icc 0 (T - d)) : j R u t ≤ √(C * S) := by
      apply Real.le_sqrt_of_sq_le
      rcases ht'.1.eq_or_lt with e | ht0
      · rw [← e]
        exact hj.trans (le_mul_of_one_le_left hS hc)
      have htt := ht'.2.trans (sub_le_self _ hd.le)
      have htr := ht'.2.trans (sub_le_iff_le_add.mpr hr)
      refine (le_add_of_nonneg_right (total_nn _ (dues_nn g u))).trans
        ((hs h ht0 htr (trunc hu htt)).trans ?_)
      unfold S
      gcongr
      exact total_mono (h.force_cont ht hu) (fun _ => sq_nonneg _) htt
    refine (h.lag hm ht hu (Real.sqrt_nonneg _) hj').trans ?_
    rw [Real.sq_sqrt (by positivity)]
    rw [show B * S = 2 * S + 2 * M ^ 2 * (C * S) * V by unfold B; ring]
    gcongr
    exact total_mono continuousOn_const (fun _ => zero_le_one) hr
  let Y := total R T (sq (first u))
  have he : j R u T ^ 2 + Y ≤ Z * S := by
    obtain ⟨_, hr', hp, hc'⟩ := h.buffer
    refine (energy ht hu hr' hp hm hc').trans ?_
    rw [show Z * S = tax M (r+d) * (S + B * S) by unfold Z; ring]
    exact mul_le_mul (tax_mono ht hr) (add_le_add hj hxb) (add_nonneg (sq_nonneg _) hx) tax_nn
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hS)
  calc
    _ ≤ (1 + 2 * M ^ 2) * (j R u T ^ 2 + Y) + 2 * X := by
      rw [mul_add, add_assoc]
      exact add_le_add (le_mul_of_one_le_left (sq_nonneg _)
        (le_add_of_nonneg_right (by positivity))) (h.bill hu)
    _ ≤ (1 + 2 * M ^ 2) * (Z * S) + 2 * (B * S) := by gcongr
    _ = _ := by ring

lemma short (R L r : ℝ) (hm : 1 ≤ M) (hd : 0 < d) :
    ∃ C ≥ 1, Short R L d M C r := by
  have h (i : ℕ) : ∃ C ≥ 1, Short R L d M C (i * d) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact ⟨1, le_rfl, fun _ _ _ ht hr => (ht.not_ge hr).elim⟩
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      obtain ⟨_, hc, hs⟩ := ih
      exact next_short hm hd hc hs
  obtain ⟨i, hi⟩ := exists_nat_gt (r/d)
  obtain ⟨C, hc, hs⟩ := h i
  exact ⟨C, hc, fun h _ _ ht hr => hs h ht (hr.trans ((div_lt_iff₀ hd).mp hi).le)⟩

/-! ### Switch to monodromy state space

Use `xdata`, i.e., trace in the normed space in which we have contraction.
Our short estimates hold as well with these state costs.
-/

abbrev E := (Y IdS).Space 1
abbrev trace (R : ℝ) := cylTrace (ι := IdS) .supp (ball R)
abbrev proj (R : ℝ) := Boundary.supp.cutOp IdS 1 (ball R)
abbrev mono (b : LinearBlock IdS) (R L : ℝ) := b.mono 1 .supp (ball R) 0 L

def xdata (R : ℝ) (u : TenF) (t : ℝ) : E := (Y _).pack 1 (trace R u t)

lemma xval (hd : CylDomain (ball R)) (ht : 0 < T) (hu : Reg R T u) {t} (hr : t ∈ Icc 0 T) :
    (xdata R u t).val = trace R u t :=
  (hu.trace_has hd ht hr).pack_val

/-- Short-interval estimates, here for a particular operator. -/
def Ticket (R r C : ℝ) (g : TenF) (Q : TenF → TenF) :=
  ∀ {T u}, 0 < T → T ≤ r → Reg R T u →
    let s := C * (‖xdata R u 0‖ ^ 2 + total R T (sq (Q u)))
    j R u T ^ 2 + total R T (dues g u) ≤ s ∧ ‖xdata R u T‖ ^ 2 ≤ s

lemma force_nn {v : TenF} : 0 ≤ total R T (sq v) := total_nn _ fun _ => sq_nonneg _

lemma ticket (hdm : CylDomain (ball R)) (L r : ℝ) (hm : 1 ≤ M) (hd : 0 < d) :
    ∃ C ≥ 1, ∀ {g Q b}, Line R L d M g Q b → Ticket R r C g Q := by
  obtain ⟨S, hS, hs⟩ := short R L r hm hd
  obtain ⟨K, -, tr⟩ := hdm.energy_trace (ι := IdS)
  let A := max 1 (K ^ 2)
  have ha : 1 ≤ A := le_max_left ..
  have e {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ K * y) : x ^ 2 ≤ A * y ^ 2 := by
    refine (pow_le_pow_left₀ hx h _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)
  refine ⟨A * (S * A), one_le_mul_of_one_le_of_one_le ha (one_le_mul_of_one_le_of_one_le hS ha),
    fun {g Q b} h T u ht hr hu => ?_⟩
  have ex {t} (ht' : t ∈ Icc 0 T) : ‖xdata R u t‖ = (Y _).norm 1 (trace R u t) :=
    congrArg ((Y _).norm 1) (xval hdm ht hu ht')
  have h0 := left_mem_Icc.mpr ht.le
  have h1 := right_mem_Icc.mpr ht.le
  rw [mul_assoc, mul_assoc, mul_add A, ex h0, ex h1]
  have hs' := (hs h ht hr hu).trans (mul_le_mul_of_nonneg_left
    (add_le_add (e (norm2_nonneg ..) (tr ht hu 0 h0).1)
      (le_mul_of_one_le_left force_nn ha)) (by positivity))
  have hn : 0 ≤ total R T (dues g u) := total_nn _ (dues_nn _ _)
  have pay := mul_le_mul_of_nonneg_left hs' (show 0 ≤ A by positivity)
  constructor
  · exact (le_mul_of_one_le_left (add_nonneg (sq_nonneg _) hn) ha).trans pay
  · refine (e ((Y IdS).norm_nonneg ..) (tr ht hu T h1).2).trans (le_trans ?_ pay)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn) (by positivity)

/-! ### One-period transition -/

def states (R : ℝ) : Set E :=
  {y | ((Y _).reality 1).conj y = y} ∩ {y | proj R y = y}

lemma closed_states (R : ℝ) : IsClosed (states R) :=
  (isClosed_eq ((Y _).reality 1).conj.continuous continuous_id).inter
    (isClosed_eq (proj R).continuous continuous_id)

lemma state (hd : CylDomain (ball R)) (ht : 0 < T) (hu : Reg R T u)
    {t} (hr : t ∈ Icc 0 T) : xdata R u t ∈ states R := by
  have hx := xval hd ht hu hr
  refine ⟨HScale.Space.ext ?_, HScale.Space.ext ?_⟩
  · rw [HScale.reality_conj, hx]; exact hu.trace_bar hd ht hr
  · rw [proj, hd.cutOp_val, hx]; exact hu.trace_cut hd ht hr

variable {C r : ℝ}

/-- Propagate comparison state y by monodromy. Approximate by data of homogeneous
solutions; compare these to u by applying short estimate to the difference. -/
lemma transition (h : Line R L d M g Q b) (s : Ticket R r C g Q) (hr : L ≤ r)
    (hu : Reg R L u) {y} (hy : y ∈ states R) :
    mono b R L y ∈ states R ∧
    ‖xdata R u L - mono b R L y‖ ^ 2 ≤ C * (‖xdata R u 0 - y‖ ^ 2 + total R L (sq (Q u))) := by
  let F := mono b R L
  let P := (F ⁻¹' states R) ∩ {z |
    ‖xdata R u L - F z‖ ^ 2 ≤ C * (‖xdata R u 0 - proj R z‖ ^ 2 + total R L (sq (Q u)))}
  have closedP : IsClosed P := ((closed_states R).preimage F.continuous).inter
    (isClosed_le (by fun_prop) (by fun_prop))
  suffices mem : y ∈ P by
    have hf := mem.2
    rw [mem_ofPred_eq, (show proj R y = y from hy.2)] at hf
    exact ⟨mem.1, hf⟩
  refine closedP.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  -- Thus it's enough to show this bound on approximating data.
  obtain ⟨z, hz, -, v, hv, hv0⟩ := h.valid.approx (k := 200) le_rfl le_rfl (by decide) y hy.1 hε
  refine ⟨z, ?_, by rwa [dist_comm, dist_eq_norm]⟩
  have hd := h.valid.domain
  have ht := h.valid.lt
  have h0 := left_mem_Icc.mpr ht.le
  have h1 := right_mem_Icc.mpr ht.le
  have hv1 := h.valid.trace_end (k := 200) le_rfl hv hv0
  -- At the start, v has trace proj(z); at the end, F(z).
  have hv' : Reg R L v := ⟨hv.reg, hv.supported⟩
  have hw : Reg R L (u - v) := by
    refine ⟨fun x hx => (hu.smooth x hx).sub (hv'.smooth x hx), fun he x hx => ?_⟩
    rw [Pi.sub_apply, hu.supported he x hx, hv'.supported he x hx, sub_self]
  have p : xdata R v 0 = proj R z := HScale.Space.ext <|
    (xval hd ht hv' h0).trans (hv0.trans (hd.cutOp_val .supp z).symm)
  have q : xdata R v L = F z := HScale.Space.ext ((xval hd ht hv' h1).trans hv1)
  have e {t} (hr : t ∈ Icc 0 L) : xdata R (u - v) t = xdata R u t - xdata R v t :=
    HScale.Space.ext <| by
      rw [xval hd ht hw hr, HScale.Space.val_sub, xval hd ht hu hr, xval hd ht hv' hr]
      exact hu.trace_sub hv' hd ht hr
  have hS : total R L (sq (Q (u - v))) = total R L (sq (Q u)) := by
    refine setIntegral_congr_fun (compact ..).measurableSet fun x hx => ?_
    rw [sq, sq, h.sub hu hv' hx, Pi.sub_apply, ← h.resid hv' hx, hv.solves x hx, sub_zero]
  refine ⟨?_, ?_⟩
  · rw [mem_preimage, ← q]
    exact state hd ht hv' h1
  · rw [mem_ofPred_eq, ← p, ← q, ← e h0, ← e h1, ← hS]
    exact (s ht hr hw).2

/-! ### Shift and split -/

abbrev tick (L : ℝ) := X.cons (d := 3) L 0

lemma tail (x : X 4) : (x + tick L).tail = x.tail := by simp [tick]

lemma pre_time (x : X 4) : (x + tick L) 0 ∈ Icc L T ↔ x ∈ Train.slab (T - L) :=
  and_congr (by simp [tick]) (by simp [tick, le_sub_iff_add_le])

lemma split (hp : 0 < L) (hle : L ≤ T) (hf : ContinuousOn f (cylinder R T)) :
    total R T f = total R L f + total R (T - L) (shift L f) := by
  let S := cyl (ball R) L T
  have hs : S ⊆ cylinder R T := fun _ hx => ⟨⟨hp.le.trans hx.1.1, hx.1.2⟩, hx.2⟩
  have hu : cylinder R L ∪ S = cylinder R T := by
    refine Subset.antisymm (union_subset (cyl_mono hle) hs) fun x hx => ?_
    rcases le_total (x 0) L with hl | hl
    · exact .inl ⟨⟨hx.1.1, hl⟩, hx.2⟩
    · exact .inr ⟨⟨hl, hx.1.2⟩, hx.2⟩
  have hd : AEDisjoint volume (cylinder R L) S := by
    have hn : volume {x : X 4 | x 0 ∈ ({L} : Set ℝ)} = 0 :=
      Measure.pi_eval_preimage_null (fun _ => volume) (measure_singleton _)
    exact measure_mono_null (fun _ hx => le_antisymm hx.1.1.2 hx.2.1.1) hn
  have hc : IsClosed S :=
    (isClosed_Icc.preimage (continuous_apply 0)).inter (tube_closed R)
  have he : ((· + tick L) ⁻¹' S) = cylinder R (T - L) := by
    ext x
    exact and_congr (pre_time x) (by rw [tail]; rfl)
  have ht := int hf
  unfold total
  rw [← hu, setIntegral_union₀ hd hc.measurableSet.nullMeasurableSet
    (ht.mono_set (cyl_mono hle)) (ht.mono_set hs), ← he,
    ← (measurePreserving_add_right volume (tick L)).setIntegral_preimage_emb
      (Homeomorph.addRight (tick L)).measurableEmbedding f S]
  rfl

lemma shift_reg (hp : 0 < L) (hu : Reg R T u) : Reg R (T - L) (shift L u) := by
  have ht (x) (hx : x ∈ Train.slab (T - L)) : x + tick L ∈ Train.slab T := by
    have he := (pre_time x).mpr hx
    exact ⟨hp.le.trans he.1, he.2⟩
  refine ⟨fun x hx => ?_, fun he x hx => hu.supported he (x + tick L) ⟨ht x hx.1, ?_⟩⟩
  · have hc : CAt 2 u (x + tick L) := hu.smooth _ ⟨ht x hx.1, by rw [tail]; exact hx.2⟩
    exact hc.comp x (contDiffAt_id.add contDiffAt_const)
  · rw [tail]
    exact hx.2

lemma shift_pd (i) : pd i (shift L u) = shift L (pd i u) := pd_comp_add_right ..

lemma shift_first : first (shift L u) = shift L (first u) := by
  funext x i
  cases i with
  | none => rfl
  | some i =>
    change _ = first u _ _
    rw [first, first, jet_pd, jet_pd, shift_pd]
    rfl

lemma shift_dues (hg : Cyl.Periodic g L) :
    shift L (dues g u) = dues g (shift L u) := by
  funext x
  rw [shift, dues, dues, shift_first]
  have hess (i j : Fin (3 + 1)) :
      pd i (pd j (shift L u)) x = pd i (pd j u) (x + tick L) := by
    rw [shift_pd, shift_pd]
    rfl
  simp only [sq, princ, WP.acc, WP.vel, pds_cons, pds_nil, hess, hg x]
  rfl

lemma shift_slice {G : Type} (u : X 4 → G) (t) :
    slice (shift L u) t = slice u (t + L) := by
  funext x
  rw [slice, slice, shift, ← X.cons_add, add_zero]

lemma shift_j (t) : j R (shift L u) t = j R u (t + L) := by
  rw [j, j, shift_first, shift_slice]

lemma shift_data (t) : xdata R (shift L u) t = xdata R u (t + L) := by
  unfold xdata trace cylTrace
  rw [shift_pd, shift_slice, shift_slice]

lemma Line.shift_sq (h : Line R L d M g Q b) {r} {m : ℕ} (e : r = m * L) :
    shift r (sq (Q u)) = sq (Q (shift r u)) := by
  have eq : shift r (Q u) = Q (shift r u) := by
    rw [e]
    simpa only [Int.cast_natCast] using h.comm m u
  rw [← eq]
  rfl

/-! ### Long step -/

/-- Iterating transition against evolving homogeneous data. -/
lemma predict (h : Line R L d M g Q b) (hc : 1 ≤ C) (s : Ticket R r C g Q) (hr : L ≤ r)
    (he : T = n * L) (hu : Reg R T u) {y} (hy : y ∈ states R) :
    ‖xdata R u T - (mono b R L ^ n) y‖ ^ 2 ≤
      C ^ n * (‖xdata R u 0 - y‖ ^ 2 + total R T (sq (Q u))) := by
  have hp := h.valid.lt
  induction n generalizing T u y with
  | zero =>
    rw [he, Nat.cast_zero, zero_mul, pow_zero, pow_zero, one_mul]
    exact le_add_of_nonneg_right force_nn
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at he
    have ht : L ≤ T := he ▸ le_add_of_nonneg_left (by positivity)
    obtain ⟨hf, step⟩ := transition h s hr (trunc hu ht) hy
    have tail := ih (sub_eq_iff_eq_add.mpr he) (shift_reg hp hu) hf
    rw [shift_data, shift_data, zero_add, sub_add_cancel] at tail
    rw [pow_succ _ n, pow_succ C, mul_assoc, split hp ht (h.force_cont (hp.trans_le ht) hu),
      h.shift_sq (r := L) (m := 1) (by simp), ← add_assoc, mul_add C]
    exact tail.trans (mul_le_mul_of_nonneg_left
      (add_le_add step (le_mul_of_one_le_left force_nn hc)) (by positivity))

lemma drop (h : Line R L d M g Q b) (hc : 1 ≤ C) (s : Ticket R T C g Q)
    (hr : L ≤ T) (he : T = n * L) (hn : ‖mono b R L ^ n‖ ≤ 1/4) (hu : Reg R T u) :
    ‖xdata R u T‖ ^ 2 ≤ (1/8) * ‖xdata R u 0‖ ^ 2 + 2 * (C ^ n * total R T (sq (Q u))) := by
  have ht := h.valid.lt.trans_le hr
  have p := predict h hc s hr he hu (state h.valid.domain ht hu (left_mem_Icc.mpr ht.le))
  rw [sub_self, norm_zero, zero_pow (by decide), zero_add] at p
  let x := xdata R u 0
  let y := (mono b R L ^ n) x
  have e : ‖y‖ ≤ 1/4 * ‖x‖ := (mono b R L ^ n).le_of_opNorm_le hn x
  refine (square_pay (norm_nonneg _) (norm_le_insert' _ y)).trans ?_
  exact add_le_add (by linarith only [pow_le_pow_left₀ (norm_nonneg _) e 2]) (by gcongr)

/-- Unweighted accounting with a factor-two margin.
After a full step we must also pay for the state passed to the next. -/
structure Step (R L r A B : ℝ) (g : TenF) (Q : TenF → TenF) : Prop where
  pos : 0 < r
  periods : ∃ n : ℕ, r = n * L
  storage : 0 ≤ A
  cost : 0 ≤ B
  short : ∀ {T u}, 0 < T → T ≤ r → Reg R T u →
    2 * (j R u T ^ 2 + total R T (dues g u)) ≤
      A * ‖xdata R u 0‖ ^ 2 + B * total R T (sq (Q u))
  long : ∀ {u}, Reg R r u →
    2 * (A * ‖xdata R u r‖ ^ 2 + total R r (dues g u)) ≤
      A * ‖xdata R u 0‖ ^ 2 + B * total R r (sq (Q u))

lemma step (hdm : CylDomain (ball R)) (hp : 0 < L) (hd : 0 < d) (hm : 1 ≤ M) (hn : 1 ≤ n) :
    ∃ r A B, ∀ {g Q b}, Line R L d M g Q b → ‖mono b R L ^ n‖ ≤ 1/4 → Step R L r A B g Q := by
  let r := n * L
  have hr : L ≤ r := le_mul_of_one_le_left hp.le (by exact_mod_cast hn)
  have pos := hp.trans_le hr
  obtain ⟨C, hc, s⟩ := ticket hdm L r hm hd
  -- Choose storage coefficient so 2 * (A/8 + C) = A.
  let A := 8/3 * C
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨r, A, 2 * C + 4 * A * C ^ n, fun {g Q b} h hc' =>
    ⟨pos, ⟨n, rfl⟩, ha, by positivity, ?_, ?_⟩⟩
  · intro T u ht he hu
    refine (mul_le_mul_of_nonneg_left (s h ht he hu).1 (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (by unfold A; gcongr; norm_num) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) force_nn)
  · intro u hu
    have hx := mul_le_mul_of_nonneg_left (drop h hc (s h) hr rfl hc' hu) ha
    have hdue := le_trans (le_add_of_nonneg_left (sq_nonneg _)) (s h pos le_rfl hu).1
    refine (mul_le_mul_of_nonneg_left (add_le_add hx hdue) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    unfold A
    exact le_of_eq (by ring)

/-! ### Concatenation with exponential weight -/

variable {A B : ℝ}

def w (H t : ℝ) := Real.exp (t / H) ^ 2
def weight (H : ℝ) (f : X 4 → ℝ) (x) := w H (x 0) * f x

variable {H : ℝ}

lemma w_nn (t) : 0 ≤ w H t := sq_nonneg _

lemma w_add (s t) : w H (s + t) = w H s * w H t := by
  simp only [w, add_div, Real.exp_add, mul_pow]

lemma w_mono (hH : 0 < H) : Monotone (w H) := by
  intro s t h
  unfold w
  gcongr

lemma weight_cont (hf : ContinuousOn f (cylinder R T)) : ContinuousOn (weight H f) (cylinder R T) :=
  (show Continuous (fun x : X 4 => w H (x 0)) by unfold w; fun_prop).continuousOn.mul hf

lemma weight_split (hp : 0 < L) (hle : L ≤ T) (hf : ContinuousOn f (cylinder R T)) :
    total R T (weight H f) =
      total R L (weight H f) + w H L * total R (T - L) (weight H (shift L f)) := by
  rw [split hp hle (weight_cont hf)]
  have he : shift L (weight H f) = fun x => w H L * weight H (shift L f) x := by
    funext x
    simp only [shift, weight, Pi.add_apply, X.cons_zero, w_add]
    ring
  rw [he]
  unfold total
  rw [integral_const_mul]

lemma weight_lo (hH : 0 < H) (hf : ContinuousOn f (cylinder R T)) (hn : ∀ x, 0 ≤ f x) :
    total R T f ≤ total R T (weight H f) := by
  refine setIntegral_mono_on (int hf) (int (weight_cont hf)) (compact R T).measurableSet
    fun x hx => le_mul_of_one_le_left (hn _) ?_
  simpa [w] using w_mono hH hx.1.1

lemma weight_hi (hH : 0 < H) (hf : ContinuousOn f (cylinder R T)) (hn : ∀ x, 0 ≤ f x)
    (hw : w H T ≤ 2) :
    total R T (weight H f) ≤ 2 * total R T f := by
  unfold total
  rw [← integral_const_mul]
  exact setIntegral_mono_on (int (weight_cont hf)) ((int hf).integrable.const_mul 2)
    (compact R T).measurableSet fun x hx =>
      mul_le_mul_of_nonneg_right ((w_mono hH hx.1.2).trans hw) (hn x)

lemma weight_step (hH : 0 < H) (hw : w H T ≤ 2) (ht : 0 < T) (hb : 0 ≤ B)
    (h : Line R L d M g Q b) (hu : Reg R T u)
    {z y : ℝ} (hz : 0 ≤ z) (he : 2 * (z + total R T (dues g u)) ≤ y + B * total R T (sq (Q u))) :
    w H T * z + total R T (weight H (dues g u)) ≤ y + B * total R T (weight H (sq (Q u))) := by
  rw [mul_add] at he
  refine (add_le_add (mul_le_mul_of_nonneg_right hw hz)
    (weight_hi hH (h.dues_cont hu) (dues_nn _ _) hw)).trans (he.trans ?_)
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (weight_lo hH (h.force_cont ht hu) (fun _ => sq_nonneg _)) hb) _

/-- Telescope the accounting. Split off one full step until what's left
is a (positive-length) final slab of at most full length. -/
lemma concat (s : Step R L r A B g Q)
    (hH : 0 < H) (hw : w H r ≤ 2) (ht : 0 < T)
    (h : Line R L d M g Q b) (hu : Reg R T u) :
    w H T * j R u T ^ 2 + total R T (weight H (dues g u)) ≤
      A * ‖xdata R u 0‖ ^ 2 + B * total R T (weight H (sq (Q u))) := by
  have hp := s.pos
  obtain ⟨i, hi⟩ := exists_nat_gt (T/r)
  rw [div_lt_iff₀ hp] at hi
  induction i generalizing T u with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hi
    exact (hi.not_ge ht.le).elim
  | succ i ih =>
    rcases le_or_gt T r with he | he
    · exact weight_step hH ((w_mono hH he).trans hw) ht s.cost h hu
        (sq_nonneg _) (s.short ht he hu)
    have huv := trunc hu he.le
    have h1 := weight_step hH hw hp s.cost h huv
      (mul_nonneg s.storage (sq_nonneg _)) (s.long huv)
    rw [Nat.cast_succ, add_mul, one_mul] at hi
    have h2 := ih (sub_pos.mpr he) (shift_reg hp hu) (sub_lt_iff_lt_add.mpr hi)
    rw [shift_data, zero_add, shift_j, sub_add_cancel] at h2
    obtain ⟨n, hn⟩ := s.periods
    have per : Cyl.Periodic g r := hn.symm ▸ h.periodic.nat_mul n
    have hw' : w H T = w H r * w H (T - r) := by rw [← w_add, add_sub_cancel]
    rw [weight_split hp he.le (h.dues_cont hu), weight_split hp he.le (h.force_cont ht hu),
      hw', h.shift_sq hn, shift_dues per]
    linarith only [h1, mul_le_mul_of_nonneg_left h2 (w_nn r (H := H))]

/-! ### Start from rest -/

lemma rest (hd : CylDomain (ball R)) (ht : 0 < T) (hu : Candidate R T u) :
    xdata R u 0 = 0 := by
  have hv : Reg R T 0 :=
    ⟨fun _ _ => CAt.const 0, fun _ _ _ => rfl⟩
  have h0 := left_mem_Icc.mpr ht.le
  have ez := hv.trace_sub hv hd ht h0
  rw [sub_self, sub_self] at ez
  apply HScale.Space.ext
  rw [HScale.Space.val_zero, xval hd ht (reg hu) h0]
  refine Eq.trans ?_ ez
  refine ((reg hu).trace_eq_iff hd ht h0 hv h0).mpr ⟨?_, ?_⟩
  · exact fun x _ => (hu.data _ rfl).1
  · exact fun x _ => (hu.data _ rfl).2.trans (pd_const ..).symm

lemma end_j (ht : 0 < T) (hu : Candidate R T u) :
    n2 (slice (first u) T) = j R u T := by
  unfold n2 j norm2
  congr 1
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)
  have hx : X.cons T y ∈ Train.slab T := right_mem_Icc.mpr ht.le
  rw [slice, (off ht (reg hu) hx hy (hu.reg _ hx) 0).1, norm_zero, zero_pow (by decide)]

lemma reweight {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : X 4 → G) :
    total R T (weight H (sq v)) = w H T * normWT R T H v ^ 2 := by
  rw [normWT, norm2_sq, ← integral_const_mul]
  unfold total
  congr 1
  funext x
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← mul_assoc, ← w, ← w_add, add_sub_cancel]
  rfl

lemma conclusion {x y z f : ℝ} (hf : 0 ≤ f) (hH : 0 < H) (hB : 0 ≤ B) (hBH : 2 * B ≤ H ^ 2)
    (h : x ^ 2 + (y ^ 2 + z ^ 2) ≤ B * f ^ 2) : x ≤ H * f ∧ y + z ≤ H * f := by
  constructor <;> apply le_of_sq_le_sq _ (mul_nonneg hH.le hf)
  · linarith only [h, sq_nonneg y, sq_nonneg z, mul_nonneg hB (sq_nonneg f),
      mul_le_mul_of_nonneg_right hBH (sq_nonneg f)]
  · linarith only [h, sq_nonneg x, square_add y z, mul_le_mul_of_nonneg_right hBH (sq_nonneg f)]

lemma priced (s : Step R L r A B g Q)
    (hH : 0 < H) (hw : w H r ≤ 2) (hB : 2 * B ≤ H ^ 2)
    (h : Line R L d M g Q b) (ht : 0 < T) (hu : Candidate R T u) :
    n2 (slice (first u) T) ≤ H * normWT R T H (Q u) ∧
    normWT R T H (first u) + normWT R T H (princ g u) ≤ H * normWT R T H (Q u) := by
  have hr := reg hu
  have hv : A * ‖xdata R u 0‖ ^ 2 = 0 := by rw [rest h.valid.domain ht hu]; simp
  have hi : ContinuousOn (sq (first u)) (cylinder R T) := (first_cont hr.smooth).norm.pow 2
  have hi' : ContinuousOn (sq (princ g u)) (cylinder R T) :=
    (princ_cont hr.smooth h.wp_reg).norm.pow 2
  have hd : total R T (weight H (dues g u)) =
      total R T (weight H (sq (first u))) + total R T (weight H (sq (princ g u))) := by
    unfold total
    rw [← integral_add (int (weight_cont hi)) (int (weight_cont hi'))]
    congr 1
    funext x
    exact mul_add ..
  have hpay := concat s hH hw ht h hr
  rw [hv, zero_add, hd, reweight, reweight, reweight, ← mul_add, ← mul_add, mul_left_comm B] at hpay
  rw [end_j ht hu]
  exact conclusion (norm2_nonneg ..) hH s.cost hB
    ((mul_le_mul_iff_right₀ (by unfold w; positivity)).mp hpay)

/-! ### Retarded solvability and summary -/

lemma solve (h : Line R L d M g Q b)
    {p : TenF} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hs : tsupport p ⊆ interior (cylinder R T)) :
    ∃ u, Candidate R T u ∧ EqOn (Q u) p (cylinder R T) := by
  have hc (m : ℤ) (u) : shift (m * (L - 0)) (Q u) = Q (shift (m * (L - 0)) u) := by
    rw [sub_zero]
    exact h.comm m u
  have sf : COn 200 p (tube R) :=
    fun _ _ => CAt.lower (k := ⊤) hp.contDiffAt le_top
  have inside {x} (hx : p x ≠ 0) := hs (subset_closure (show x ∈ Function.support p from hx))
  have past (x) (hx : x 0 ≤ 0) : p x = 0 := by
    by_contra hn
    exact (interior_time (inside hn)).1.not_ge hx
  have out (x : X 4) (hx : x ∉ tube R) : p x = 0 := by
    by_contra hn
    exact hx (interior_subset (inside hn)).2
  obtain ⟨u, hu, hp', ho, hq⟩ :=
    h.valid.retarded_supp (k := 200) le_rfl h.resid hc h.seam sf past out
  have cd (x) : CAt 2 u x := by
    by_cases hx : x ∈ tube R
    · exact (hu x hx).lower (by decide)
    · exact (CAt.const 0).congr (by
        filter_upwards [(tube_closed R).isOpen_compl.mem_nhds hx] with y hy using ho y hy)
  refine ⟨u, ⟨fun x _ => cd x, fun x _ hx => ho x hx.not_ge,
    fun x hx => ⟨hp' x hx.le, ?_⟩⟩, fun _ hx => hq hx.2⟩
  rw [← X.cons_tail x, hx]
  have hd := ((cd (X.cons 0 x.tail)).diff (by decide)).along_time
  apply (uniqueDiffOn_Iic 0 0 (mem_Iic.mpr le_rfl)).eq_deriv _ hd.hasDerivWithinAt
  exact (hasDerivWithinAt_const _ _ _).congr
    (fun t ht => hp' _ ht) (hp' _ le_rfl)

-- end internal

/-- Uniform weighted estimates and solvability, given sufficiently strong
level-one contraction after a fixed number of periods. -/
public theorem control (hn : 1 ≤ n) (hdm : CylDomain (ball R)) (hp : 0 < L)
    (hd : 0 < d) (hm : 1 ≤ M) :
    ∀ᶠ H in atTop, ∀ {g Q b}, Line R L d M g Q b →
      ‖b.mono 1 .supp (ball R) 0 L ^ n‖ ≤ 1/4 →
      ∀ {T}, 0 < T → Control R T H g Q := /-impl-/ by
  obtain ⟨r, A, B, step⟩ := step hdm hp hd hm hn
  have hw : Tendsto (w · r) atTop (𝓝 1) := by
    unfold w
    have h : Tendsto (fun x => r/x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [Real.exp_zero, one_pow] using h.rexp.pow 2
  filter_upwards [eventually_gt_atTop (0 : ℝ), hw.eventually (ge_mem_nhds one_lt_two),
    eventually_ge_atTop (Real.sqrt (2 * B))] with H hH hw hB
  intro g Q b h hc T ht
  have s := step h hc
  have hBH := (Real.sqrt_le_iff.mp hB).2
  refine ⟨fun _ => solve h, fun _ hu => (priced s hH hw hBH h ht hu).2, ?_⟩
  intro u hu t ht'
  have hs : Train.slab t ⊆ Train.slab T := fun _ hx => ⟨hx.1, hx.2.trans ht'.2⟩
  have hv : Candidate R t u :=
    ⟨fun x hx => hu.reg x (hs hx), fun x hx => hu.support x (hs hx), hu.data⟩
  exact (priced s hH hw hBH h ht'.1 hv).1

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Bank
