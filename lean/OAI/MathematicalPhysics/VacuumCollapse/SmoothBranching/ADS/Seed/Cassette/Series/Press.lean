module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.APIHierarchy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Series.Book

/-!
# Pressing the estimates through the Picard construction

This module completes `Cassette.SeriesAPI`, convergence of the radial hierarchy.
Overview:

* `Cassette.API.Hierarchy`: equations and theorem statement. In particular,
  `SeriesEngine` asks for a solution recipe, with convergence provided `Runs`
  (small budgets, edge majorants). Also asks for a quantitative error estimate
  using **any** admissible budget on just a segment.
* `Cassette.Word`: analytic core, bandwidth estimates and evaluation of radial
  series. One feature is to test ordinary smooth derivative bounds and angular
  analyticity bounds **simultaneously**.
* `Cassette.Series.Ink`: signed orders (largeness as well as smallness), convolution
  weights, derivative gain/loss tracking, estimates for RHSs.
* `Cassette.Series.Book`: Picard scheme for formal series, with stabilization,
  smoothness, and equivariance.
* Here: bootstrap through Picard; evaluation; transfer.
* `Cassette.API.Loom`: key utility throughout, naturality of angular tensor expressions.

## Bootstrap

Use the mixed-word bandwidth norms throughout, with frequency allowance 32k
at radial coefficient k. For T estimate vT instead (constant coefficient t is
not angle-independent!). At feedback variables, impose bounds on tails. Notably
for H tail (order ≥ 3), use the very small size `fine`; we can afford a later
product with large news t. We can afford much weaker (plain) bounds on the
E,T tails at input. This is the invariant `Bound` with constant
one.

First estimate at a single nonnegative time, with constants uniform over all the
parameters in sight other than edge constant M. See namespace `Sample`.

* The low coefficients are explicit. C has small size s, so quadratic terms
  fit even `fine`. In H₂, e.g., this means k = 2 already fits the small tail
  estimate.
* H through z: the shear variable S also has size s (even `fine` at k ≥ 2).
  Radial solves gain a derivative. So E−1, B fit `fine`.
* Preserve in z the larger spin term of size √s. This propagates to Q
  with remainder of size just ηs beyond linear order (`errorQ`).
  Crucially we assume the symmetric derivative on the input spin term
  already improves its size to s. So we only pay s for divergences/strains
  involving Q or W. This will matter particularly in the T and H equations.
* y: beyond linear order pay just s, Gauss term also estimated; for F
  use the improved divergence estimate as well.
* The large news size is allowed for vT at degrees 0 and 1; at degree 2 pay plain
  size. When multiplied by shear the result through degree 2 fits plain, and
  from degree 3 on fits s (there a large-size contribution requires shear
  degree ≥ 2). So vT at output retains the first two bounds and has size just
  s at higher degrees. This is `critical`.
* H-time integrand: same `critical` profile, since products with metric fields
  are favorable by the same reasoning.

Then when we have these hypotheses along a whole segment:

* For H tail we only integrate degree ≥ 3, of size s = ℓ ε. Growth in the
  geometric factor W is matched to precisely this ℓ, so we gain a derivative
  while still shrinking the size to O(κ ε). This fits the bootstrap
  size `fine` with constant one (now η is 9Cκ with C a fixed large constant;
  take the budget threshold accordingly).
* E,T feedback tails also meet the bootstrap at output, by smallness.
* Thus the invariant passes through Picard iterates along the segment and
  hence to the stabilized solution. All single-time estimates follow;
  cf. `Kept` and `Good.kept`.

## Convergence and transfer

Transference to smooth functions via `Eval` (normal summation). For
convergence at derivative order j we can pick a budget targeting j,
obtain radial-coefficient estimates through that order and use
geometric convergence. Negative times are easy (`Start`). Having
`Sums` on the box, the remaining estimates need only a pointwise,
scaled jet bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Series

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open Set Filter
open scoped Topology ContDiff
open scoped FastInstances

open scoped LoomFast
open Palette

/-! ## Monomial algebra -/

lemma mon_half (n a) : mon n (half * a) = half * mon n a := by
  rw [half, half, ← Algebra.smul_def, mon_scale, Algebra.smul_def]

lemma mon_ang (n a i) : mon n (ang a i) = ang (mon n a) i := by
  refine coef_ext fun k => ?_
  rw [coef_mon, coef_ang, coef_mon]
  split
  · rfl
  · exact (congrFun (Quiet.ang_const 0) i).symm

lemma mon_sub (n a b) : mon n (a - b) = mon n a - mon n b := map_sub _ _ _
lemma mon_neg (n a) : mon n (-a) = -mon n a := map_neg _ _

lemma mon_v (n a) : mon (n + 1) a = v * mon n a := by
  apply coef_ext
  rintro (_|k)
  · rw [coef_vbase, coef_mon, ite_eq_right (by omega)]
  · rw [coef_vsucc, coef_mon, coef_mon]; simp

lemma mon_mul (m n a b) : mon (m + n) (a * b) = mon m a * mon n b :=
  (PowerSeries.monomial_mul_monomial ..).symm

abbrev mr (n) := rows (mon n)
abbrev mb (n) := rows (mr n)

lemma mb_rd (n a) : mb n (a • (rd : Two Base)) = mon n a • rd := by
  funext i j
  change mon n (a * rd i j) = mon n a * rd i j
  by_cases h : i = j <;> simp [rd, h, mon_zero]

lemma mon_contract (m n) (C T : Two Base) :
    mon (m + n) (contract C T) = contract (mb m C) (mb n T) := by
  simp only [contract, dotR, sumD, outer, innerR_eq, mon_add, mon_mul]
  rfl

lemma mb_add (n C T) : mb n (C + T) = mb n C + mb n T :=
  funext fun _ => funext fun _ => mon_add ..

lemma mb_sub (n C T) : mb n (C - T) = mb n C - mb n T :=
  funext fun _ => funext fun _ => mon_sub ..

lemma mb_half (n C) : mb n ((half : Base) • C) = (half : PS) • mb n C :=
  funext fun _ => funext fun _ => mon_half ..

lemma mb_ang (n x) : mb n (angR x) = angR (mr n x) :=
  funext fun _ => funext fun _ => mon_ang ..

lemma mr_c (n) (C : Two Base) : mr n (littleC C) = littleC (mb n C) := by
  funext i
  change mon n (half * (ang (C 0 i) 0 + ang (C 1 i) 1)) = _
  rw [mon_half, mon_add, mon_ang, mon_ang]
  rfl

lemma mb_sym (n x) : mb n (symB x) = symB (mb n x) := by
  rw [symB, mb_half, mb_add]; rfl

lemma mb_v (n C) : mb (n + 1) C = v • mb n C :=
  funext fun _ => funext fun _ => mon_v ..

lemma mon_rel : AngRel rd (fun a b => mon 0 a = b) := by
  apply AngRel.of_id
  · intro r
    exact (real_mon r).symm
  · rintro _ _ _ _ rfl rfl; exact mon_add ..
  · rintro _ _ _ _ rfl rfl; exact mon_mul 0 0 _ _
  · rintro _ _ rfl; exact mon_ang _ _

lemma mb_tf (n x) : mb n (tf rd x) = tf rd (mb n x) := by
  induction n with
  | zero =>
    have hx : rowId (rowId (fun a b => mon 0 a = b)) x (mb 0 x) := rowId.mk2 (fun _ _ => rfl)
    exact funext fun i => funext fun j => rowId.app2 (mon_rel.tf mon_rel.rd hx) i j
  | succ n ih => rw [mb_v, mb_v, ih, tf_scale]

namespace Book

variable (b : Book)

def news := mb 1 b.edge.t

lemma shift_eq : b.shift = littleC b.shear := mr_c ..

lemma H2 :
    mb 2 b.edge.H2 = (half * (half * contract b.shear b.shear)) • (rd : Two PS) := by
  rw [Edge.H2, mb_rd, mul_assoc, mon_half, mon_half, mon_contract 1 1]
  rfl

lemma b2 : b.lowB =
    -(half * (half * (half * (half * contract b.shear b.shear)))) := by
  rw [lowB, Edge.b2, mon_neg]
  simp only [mul_assoc, mon_half]
  rw [mon_contract 1 1]
  rfl

lemma T1 : mb 2 b.edge.T1 =
    v • (half : PS) • (half : PS) • b.shear +
      (half * contract b.shear b.news) • (rd : Two PS) -
      v • tf rd (angR b.shift) := by
  rw [Edge.T1, mb_sub, mb_add, mb_rd, mon_half, mon_contract 1 1]
  rw [mb_v 1, mul_smul, mb_half, mb_half, mb_v 1, mb_tf, mb_ang]
  rfl

lemma v_lowT : v • b.lowT = b.news + mb 2 b.edge.T1 := by
  change v • (mb 0 _ + mb 1 _) = _
  rw [smul_add, ← mb_v, ← mb_v]
  rfl

lemma spin_sym : symB (angR b.spin) = mb 2 (symB (angR b.edge.j)) := by
  rw [mb_sym, mb_ang]; rfl

def gust := (-(2 / 3) : ℝ) • b.spin
def errorQ := b.Q + b.shift - b.gust
def errorF := b.F - (half - b.mass)

lemma errorQ_eq : b.errorQ = rows (radialSolve 2 (-1))
    (rhsQ b.H b.E b.z b.W - (2 : PS) • b.spin) := by
  rw [errorQ, Q, lowQ, add_comm (-b.shift), add_assoc, neg_add_cancel, add_zero]
  funext i
  change radialSolve 2 (-1) _ - b.gust i =
    radialSolve 2 (-1) (_ - 2 * b.spin i)
  rw [radial_sub]
  refine congrArg₂ (· - ·) rfl ?_
  change (-(2 / 3) : ℝ) • mon 2 _ = radialSolve _ _ (2 * mon 2 _)
  rw [two_mul]
  refine coef_ext fun k => ?_
  rw [coef_scale, coef_radial, coef_add, coef_mon]
  by_cases h : k = 2
  · subst k
    rw [ite_eq_left rfl, ite_eq_left le_rfl, smul_add, ← add_smul]
    norm_num
  · simp [h]

lemma errorF_eq : b.errorF = -(b.y - b.lowY) + half * divR b.Q := by
  rw [errorF, F, packF, lowY]; abel

lemma v_newT :
    v • b.newT = rows (rows (radialSolve 3 (0 + 1)))
      (v • rhsT b.H b.S b.E b.y b.W b.oldT) :=
  funext fun _ => funext fun _ => v_radial ..

end Book

lemma angle_scale (r : ℝ) {f} (h : Silky f) (i) :
    ang (r • f) i = r • ang f i := by
  refine coef_ext fun k => ?_
  rw [coef_ang, coef_scale, coef_scale, coef_ang]
  funext x
  rw [X.ang_apply, fderiv_const_smul ((h k).diff _)]
  rfl

lemma symAng_scale (r : ℝ) {x : Row PS} (h : ∀ i, Silky (x i)) :
    symB (angR (r • x)) = r • symB (angR x) := by
  have he : angR (r • x) = r • angR x :=
    funext fun _ => funext fun _ => angle_scale _ (h _) _
  rw [he, symB, show flp (r • angR x) = r • flp (angR x) from rfl,
    ← smul_add, smul_comm (half : PS), symB]

/-! ## Fixed-spot estimates, up to constants -/

/-- The bootstrap hypotheses on the feedback variables. -/
structure Bound (p : Spot) (t : Tails) : Prop where
  H (i j) : Coat p faint 2 (t.h i j) 1
  E : Coat p full 2 t.e 1
  T (i j) : Coat p full 1 (v * t.t i j) 1

/-- One sample of all inputs at prescribed edge size. By estimating over this
whole index set, we get constants depending only on M. -/
structure Sample (M : ℝ) where
  p : Spot
  b : Book
  seed : Seeded b.edge
  edge : EdgeBound M b.edge p.b p.x
  bound : Bound p b.old

namespace Sample

variable {M : ℝ}
local notation "spot" => (p (M := M))

lemma inputH : FineB spot faint 2 (fun w => w.b.old.h) :=
  fun i j => ⟨1, zero_le_one, fun w => w.bound.H i j⟩

lemma inputE : Fine spot full 2 (fun w => w.b.old.e) :=
  ⟨1, zero_le_one, fun w => w.bound.E⟩

lemma inputT : FineB spot full 1 (fun w => v • w.b.old.t) :=
  fun i j => ⟨1, zero_le_one, fun w => w.bound.T i j⟩

lemma atEdge (w : Sample M) {f s k t} (hc : Silk f) (h : w.p.test.Bound w.p.x f 32 s)
    (hle : s ≤ t) (hk : (32 : ℝ) ≤ 32 * (k : ℕ) := by norm_num) :
    w.p.band k f t := Band.mono ⟨hc, by norm_num, h⟩ hk hle

variable (h : 0 ≤ M)
include h

lemma shear (m) : FineB spot spray m (fun w => w.b.shear) :=
  fun i j => Fine.monomial _ _ h fun w =>
    w.atEdge (w.seed.smoothC i j) (w.edge.shear i j) le_rfl

lemma mass (m) : Fine spot full m (fun w => w.b.mass) :=
  Fine.monomial _ _ h fun w => w.atEdge w.seed.smoothN w.edge.mass (mul_one M).ge

lemma news (m) : FineB spot critical m (fun w => w.b.news) :=
  fun i j => Fine.monomial _ _ h fun w =>
    w.atEdge (w.seed.smoothT i j) (w.edge.news i j)
      (mul_le_mul_of_nonneg_left (le_max_right 1 _) h)

lemma spin (m) : FineR spot spinny m (fun w => w.b.spin) :=
  fun i => Fine.monomial _ _ h fun w =>
    w.atEdge (w.seed.smoothJ i) (w.edge.spin i) le_rfl

lemma symSpin (m) : FineB spot mist m (fun w => symB (angR w.b.spin)) := by
  simp_rw [Book.spin_sym]
  intro i j
  refine Fine.monomial _ _ h fun w => w.atEdge ?_ (w.edge.strain i j) le_rfl
  have hj : ∀ i, Silk (w.b.edge.j i) := w.seed.smoothJ
  exact (Silk.const (1 / 2)).mul (((hj j).ang i).add ((hj i).ang j))

lemma shift (m) : FineR spot spray m (fun w => w.b.shift) := by
  simp_rw [Book.shift_eq]
  exact (shear h (m + 1)).div.half_smul

lemma lowB (m) : Fine spot faint m (fun w => w.b.lowB) := by
  simp_rw [Book.b2]
  exact ((shear h m).contract (shear h m) faint).half_mul.half_mul.half_mul.half_mul.neg

lemma lowE (m) : Fine spot calm m (fun w => w.b.lowE) :=
  (Fine.one calm m).add ((lowB h m).tint calm)

lemma lowY (m) : Fine spot full m (fun w => w.b.lowY) :=
  (Fine.half full m).neg.add (mass h m)

lemma lowT (m) : FineB spot critical m (fun w => v • w.b.lowT) := by
  simp_rw [Book.v_lowT, Book.T1]
  have hv := Fine.freq (s := spot) full m
  have hc := shear h m
  have ht := news h m
  have hw := (FineB.rd calm m).tf (shift h (m + 1)).angle
  exact ht.add (((hc.half_smul.half_smul.smul hv critical).add
    (hc.contract ht critical).half_mul.rd).sub (hw.smul hv critical))

lemma oldT : FineB spot loose 1 (fun w => v • w.b.oldT) := by
  simp_rw [Book.oldT, smul_add]
  exact ((lowT h 1).tint loose).add (inputT.tint loose)

lemma errorH : FineB spot spray 2 (fun w => w.b.H - rd) := by
  change FineB spot _ _ (fun w => rd + w.b.shear + mb 2 w.b.edge.H2 + w.b.old.h - rd)
  simp_rw [add_assoc, add_sub_cancel_left, Book.H2]
  have hc := shear h 2
  exact hc.add ((hc.contract hc spray).half_mul.half_mul.rd.add (inputH.tint spray))

lemma H : FineB spot calm 2 (fun w => w.b.H) :=
  (errorH h).calm_of_sub

lemma S : FineB spot spray 1 (fun w => w.b.S) :=
  fun i j => ((H h i j).euler_skip.tint spray).half_mul

lemma focus : Fine spot faint 1 (fun w => w.b.focusing) :=
  ((H h).relax 1).rhsB (S h)

lemma B : Fine spot faint 2 (fun w => w.b.B) :=
  (lowB h 2).add ((focus h).radial 3 0 faint)

lemma oldE : Fine spot full 2 (fun w => w.b.oldE) :=
  ((lowE h 2).tint full).add inputE

lemma newE : Fine spot faint 2 (fun w => w.b.newE) :=
  (((oldE h).relax 1).mul (focus h) faint).radial 3 0 faint

lemma errorE : Fine spot faint 2 (fun w => w.b.E - 1) :=
  ((lowB h 2).add (newE h)).congr (fun _ => by rw [Book.E, Book.lowE]; abel)

lemma E : Fine spot calm 2 (fun w => w.b.E) :=
  (lowE h 2).add ((newE h).tint calm)

lemma diffZ : FineR spot spray 1 (fun w => w.b.z - w.b.spin) := by
  have hz := ((H h).relax 1).rhsZ (S h) ((B h).mono spray 1)
  exact ((shift h 1).add (hz.radial 3 2 spray)).congr
    fun _ => by rw [Book.z, Book.lowZ]; abel

lemma z : FineR spot spinny 1 (fun w => w.b.z) :=
  (((diffZ h).tint spinny).add (spin h 1)).congr fun _ => (sub_add_cancel ..).symm

lemma W : FineR spot spinny 1 (fun w => w.b.W) :=
  (z h).add ((B h).ang.tint spinny)

lemma diffW : FineR spot spray 1 (fun w => w.b.W - w.b.spin) :=
  ((diffZ h).add ((B h).ang.tint spray)).congr fun _ => add_sub_right_comm ..

lemma errorQ : FineR spot dry 2 (fun w => w.b.errorQ) :=
  ((estimate_rhsQ ((errorH h).relax 1) ((errorE h).relax 1)
    (z h) (W h) (diffZ h) (diffW h)).radial 2 (-1) dry).congr fun _ => Book.errorQ_eq _

lemma diffQ : FineR spot mist 2 (fun w => w.b.Q - w.b.gust) :=
  (((errorQ h).tint mist).sub ((shift h 2).tint mist)).congr
    fun _ => by rw [Book.errorQ]; abel

lemma gust : FineR spot spinny 2 (fun w => w.b.gust) :=
  fun i => (spin h 2 i).scale _

lemma Q : FineR spot spinny 2 (fun w => w.b.Q) :=
  (((diffQ h).tint spinny).add (gust h)).congr fun _ => (sub_add_cancel ..).symm

lemma wind : FineB spot mist 0 (fun w => wind w.b.H w.b.W) :=
  ((H h).relax 1).wind ((W h).relax 0)
    ((spin h 1).symAng (symSpin h 0) ((diffW h).tint mist))

lemma errorY : Fine spot mist 1 (fun w => w.b.y - w.b.lowY) :=
  (((H h).rhsY ((E h).relax 0) (wind h)).radial 2 1 mist).congr
    fun _ => add_sub_cancel_left ..

lemma y : Fine spot full 1 (fun w => w.b.y) :=
  (((errorY h).tint full).add (lowY h 1)).congr fun _ => (sub_add_cancel ..).symm

lemma symGust : FineB spot mist 1 (fun w => symB (angR w.b.gust)) := by
  have hx (w) := symAng_scale (-(2 / 3)) (fun i => (spin h 1 i).silky w)
  refine FineB.congr ?_ hx
  exact fun i j => (symSpin h 1 i j).scale _

lemma symQ : FineB spot mist 1 (fun w => symB (angR w.b.Q)) :=
  (gust h).symAng (symGust h) (diffQ h)

lemma errorF : Fine spot mist 1 (fun w => w.b.errorF) :=
  ((errorY h).neg.add (Fine.div_sym (symQ h)).half_mul).congr fun w => w.b.errorF_eq

lemma F : Fine spot full 1 (fun w => w.b.F) :=
  (y h).neg.add ((Q h).div.tint full).half_mul

lemma newT : FineB spot mist 1 (fun w => v • w.b.newT) :=
  ((estimate_rhsT ((H h).relax 0) ((S h).relax 0) ((E h).mono full 0) ((y h).relax 0)
    (wind h) ((oldT h).relax 0)).radial 3 (0 + 1) mist).congr fun w => w.b.v_newT

lemma T : FineB spot critical 1 (fun w => v • w.b.T) :=
  ((lowT h 1).add ((newT h).tint critical)).congr fun _ => smul_add ..

lemma integrand : FineB spot critical 1 (fun w => w.b.integrand) :=
  estimate_rhsH ((H h).relax 1) (S h) (F h)
    (estimate_strain (errorH h) (Q h) (symQ h)) (T h)

end Sample

/-! ## Fixing constants -/

/-- The bounds we keep with explicit constants. The last three
feed back; the others will be used for convergence and estimates. -/
structure Kept (p : Spot) (b : Book) (c : ℝ) : Prop where
  H (i j) : Coat p full 2 (b.H i j) c
  B : Coat p full 2 b.B c
  E : Coat p full 2 b.E c
  z (i) : Coat p full 1 (b.z i) c
  Q (i) : Coat p full 2 (b.Q i) c
  y : Coat p full 1 b.y c
  T (i j) : Coat p loose 1 (v * b.T i j) c
  errH (i j) : Coat p mist 2 (b.H i j - rd i j) c
  errE : Coat p mist 2 (b.E - 1) c
  errQ (i) : Coat p dry 2 (b.errorQ i) c
  errF : Coat p mist 1 b.errorF c
  newE : Coat p mist 2 b.newE c
  newT (i j) : Coat p mist 1 (v * b.newT i j) c
  integrand (i j) : Coat p critical 1 (b.integrand i j) c

section
variable {I : Type} {s : I → Spot} {A : Ink} {m : ℕ}

lemma Fine.eventually {f} (h : Fine s A m f) :
    ∀ᶠ c in atTop, ∀ i, Coat (s i) A m (f i) c := by
  obtain ⟨c, _, hh⟩ := h
  exact (eventually_ge_atTop c).mono fun _ hd i => (hh i).enlarge hd

lemma FineR.eventually {x} (h : FineR s A m x) :
    ∀ᶠ c in atTop, ∀ i j, Coat (s i) A m (x i j) c :=
  (eventually_all.mpr (fun j => (h j).eventually)).mono fun _ hc i j => hc j i

lemma FineB.eventually {x} (h : FineB s A m x) :
    ∀ᶠ c in atTop, ∀ i j l, Coat (s i) A m (x i j l) c :=
  (eventually_all.mpr (fun j => (h j).eventually)).mono fun _ hc i j => hc j i

end

variable {M : ℝ}

namespace Sample

lemma uniform (h : 0 ≤ M) :
    ∀ᶠ c in atTop, ∀ w : Sample M, Kept w.p w.b c := by
  filter_upwards [
    ((H h).tint full).eventually, ((B h).tint full).eventually,
    ((E h).tint full).eventually, ((z h).tint full).eventually,
    ((Q h).tint full).eventually, (y h).eventually, ((T h).tint loose).eventually,
    ((errorH h).tint mist).eventually, ((errorE h).tint mist).eventually,
    (errorQ h).eventually, (errorF h).eventually,
    ((newE h).tint mist).eventually, (newT h).eventually, (integrand h).eventually]
    with c hH hB hE hz hQ hy hT erH erE erQ erF nE nT hin w
  exact ⟨hH w, hB w, hE w, hz w, hQ w, hy w, hT w,
    erH w, erE w, erQ w, erF w, nE w, nT w, hin w⟩

end Sample

lemma exists_constant (M : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ (1 ≤ M → ∀ w : Sample M, Kept w.p w.b c) := by
  by_cases h : 1 ≤ M
  · obtain ⟨c, hc, hu⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (Sample.uniform (zero_le_one.trans h))).exists
    exact ⟨c, hc, fun _ => hu⟩
  · exact ⟨1, le_rfl, fun hh => (h hh).elim⟩

def C (M : ℝ) := (exists_constant M).choose
lemma C_one (M) : 1 ≤ C M := (exists_constant M).choose_spec.1
lemma C_nn (M) : 0 ≤ C M := zero_le_one.trans (C_one M)

lemma Sample.kept (h : 1 ≤ M) (w : Sample M) : Kept w.p w.b (C M) :=
  (exists_constant M).choose_spec.2 h w

/-- Budget threshold. -/
def threshold (M : ℝ) := 1 / (9 * C M)

lemma nine_one (M) : 1 ≤ 9 * C M := one_le_mul_of_one_le_of_one_le (by norm_num) (C_one _)
lemma nine_pos (M) : 0 < 9 * C M := one_pos.trans_le (nine_one M)
lemma threshold_pos (M) : 0 < threshold M := div_pos one_pos (nine_pos _)

lemma Coat.zero (p A m) : Coat p A m 0 1 := by
  intro k
  rw [coef_zero, one_mul]
  exact (Band.zero (by positivity)).enlarge (Ink.cap_nn ..)

lemma Bound.zero (p) : Bound p 0 := by
  refine ⟨fun _ _ => Coat.zero _ _ _, Coat.zero _ _ _, fun i j => ?_⟩
  change Coat _ _ _ (v * 0) _
  rw [mul_zero]
  exact Coat.zero _ _ _

lemma Bound.stable {e p} (h : ∀ n, Bound p (picard e n)) :
    Bound p (stable e) := by
  constructor
  · intro i j k
    rw [(stable_through e k).H i j k (by omega)]
    exact (h k).H i j k
  · intro k
    rw [(stable_through e (k + 1)).E k (by omega)]
    exact (h _).E k
  · intro i j k
    rw [((stable_through e k).T i j).advance k (by omega)]
    exact (h k).T i j k

/-! ## Closing the bootstrap -/

/-- A suitable spot to run the estimates, with input estimates through its segment. -/
structure Good (M : ℝ) (e : Edge Base) (p : Spot) : Prop where
  hM : 1 ≤ M
  seed : Seeded e
  η : p.η = 9 * C M * p.b.κ
  edge : ∀ u ∈ Icc 0 p.x.u, EdgeBound M e p.b (u, p.x.2)

namespace Good

variable {e : Edge Base} {p : Spot}

lemma earlier (h : Good M e p) (u) (hu : u ∈ Icc 0 p.x.u) :
    Good M e (p.earlier u hu) :=
  ⟨h.hM, h.seed, h.η, fun z hz => h.edge z ⟨hz.1, hz.2.trans hu.2⟩⟩

lemma fits (h : Good M e p) : C M * p.b.κ ≤ 1 :=
  (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (C_nn _) (by norm_num : (1 : ℝ) ≤ 9))
    p.ok.pos.le).trans (h.η.symm.le.trans p.hi)

lemma apply {t} (h : Good M e p) (ht : Bound p t) : Kept p ⟨e, t⟩ (C M) :=
  Sample.kept h.hM ⟨p, ⟨e, t⟩, h.seed, h.edge _ ⟨p.x0, le_rfl⟩, ht⟩

lemma through (h : Good M e p) (n) : Bound p (picard e n) := by
  induction n generalizing p with
  | zero => exact Bound.zero p
  | succ n ih =>
    have keep {q} (hq : Good M e q) := hq.apply (ih hq)
    constructor
    · intro i j
      exact Coat.clock (C_nn _) (fun r hr => (keep (h.earlier r hr)).integrand i j) h.η.ge
    · exact (keep h).newE.absorb (C_nn _) h.fits
    · exact fun i j => ((keep h).newT i j).absorb (C_nn _) h.fits

lemma kept (h : Good M e p) : Kept p (book e) (C M) :=
  h.apply (.stable h.through)

/-- Getting such a spot for a budget meeting the threshold. -/
lemma spot (hM : 1 ≤ M) (seed : Seeded e) {x : X} (hx : 0 ≤ x.u)
    {b : Budget} (h : b.Ok x.u) (hk : b.κ ≤ threshold M)
    (he : ∀ u ∈ Icc 0 x.u, EdgeBound M e b (u, x.2)) :
    ∃ p : Spot, Good M e p ∧ p.b = b ∧ p.x = x :=
  ⟨⟨b, x, hx, h, 9 * C M * b.κ, le_mul_of_one_le_left h.pos.le (nine_one _),
    (le_div_iff₀' (nine_pos _)).mp hk⟩,
    ⟨hM, seed, rfl, he⟩, rfl, rfl⟩

end Good

/-! ## Evaluation -/

abbrev Eval (t : ℝ) (f : PS) (g : Bulk) := Adds t (coef f) g

variable {t : ℝ} {f : PS} {g : Bulk} {x : X} {y : Y} {e : Edge Base}

lemma Eval.single {a} (ha : Silk a) (n) : Eval t (mon n a) (term n a) := by
  unfold Eval
  rw [funext (coef_mon n a)]
  exact Adds.single ha n

lemma Eval.lift {a} (ha : Silk a) : Eval t (mon 0 a) (liftBase a) := by
  have hh : liftBase a = term 0 a := funext fun y => by simp [term_apply, liftBase]
  rw [hh]
  exact Eval.single ha 0

lemma Eval.v : Eval t v Y.v := by
  have hh : Y.v = term 1 1 := funext fun y => by simp [term_apply]
  rw [v_mon, hh]
  exact Eval.single (.const 1) 1

lemma evalRel (t) : AngRel rd (Eval t) := by
  apply AngRel.of_id
  · intro r; rw [real_mon]; exact Eval.lift (.const r)
  · exact fun _ _ _ _ h h' => h.add h'
  · intro f g f' g' h h'
    rw [Eval, funext (coef_mul f f')]
    exact h.mul h'
  · intro f g h i
    rw [Eval, funext (coef_ang f i)]
    exact h.angle i

lemma Eval.P (h : Eval t f g) : Eval t (euler f) (P g) := by
  rw [Eval, funext (coef_euler f)]
  exact h.euler

def total (f : PS) : Bulk := fun y => ∑' k, term k (coef f k) y

lemma negative {c d A : ℝ} (h : Start f c d) (hx : x.u < 0) (a)
    {k} (hk : 2 ≤ k) (hA : 0 ≤ A) : RadBand a x (coef f k) k A := by
  refine Band.congr ((Band.zero (by positivity)).enlarge (by positivity))
    (h.silky k) ?_
  filter_upwards [continuous_fst.continuousAt.eventually
    (gt_mem_nhds hx)] with z hz
  rw [h.eq z hz.le, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

structure Ready (M t : ℝ) (e : Edge Base) : Prop extends Runs M (threshold M) t e where
  hM : 1 ≤ M

namespace Ready

variable (h : Ready M t e)
include h

lemma eval {c d A : ℝ} (hs : Start f c d) (hA : 0 ≤ A)
    (hf : ∀ p, Kept p (book e) (C M) →
      ∀ k ≥ 2, RadBand p.test p.x (coef f k) k A) : Eval t f (total f) := by
  apply Adds.build hs.silky
  intro j
  obtain ⟨b, hj, hk, ho, hp, ⟨r, hr, hl⟩, he⟩ := h.all j
  refine ⟨min 1 (min r b.dp), by positivity, min_le_left .., A, 2, fun x hx => ?_⟩
  rcases lt_or_ge x.u 0 with hn|hn
  · exact ⟨⟨j, 1, 1⟩, rfl, min_le_left .., min_le_left .., fun _ hk => negative hs hn _ hk hA⟩
  obtain ⟨p, hgood, rfl, rfl⟩ := Good.spot h.hM h.toSeeded hn (ho.shorter hx.1.le) hk
    (fun u hu => he _ hu.1 ⟨hu.2.trans_lt hx.1, hx.2⟩)
  exact ⟨p.test, hj, min_le_of_right_le ((min_le_left ..).trans (hl _ ⟨hn, hx.1.le⟩)),
    min_le_of_right_le (min_le_right ..), hf p hgood.kept⟩

lemma eval_full {c d : ℝ} {m} (hs : Start f c d)
    (hf : ∀ p, Kept p (book e) (C M) → Coat p full m f (C M)) : Eval t f (total f) :=
  h.eval hs (C_nn M) (fun p hp k _ => (hf p hp).rad_full (C_nn M) k)

end Ready

def Book.sum (b : Book) : Pack Bulk where
  H := rows (rows total) b.H
  b := total b.B
  E := total b.E
  z := rows total b.z
  Q := rows total b.Q
  y := total b.y
  T := rows (rows total) b.T

structure Sums (t : ℝ) (b : Book) (g : Pack Bulk) : Prop where
  H : rowId (rowId (Eval t)) b.H g.H
  B : Eval t b.B g.b
  E : Eval t b.E g.E
  z : rowId (Eval t) b.z g.z
  Q : rowId (Eval t) b.Q g.Q
  y : Eval t b.y g.y
  T : rowId (rowId (Eval t)) b.T g.T

def solve (e : Edge Base) := (book e).sum

lemma Ready.sums (h : Ready M t e) : Sums t (book e) (solve e) := by
  have s := starts h.toSeeded
  exact {
    H := rowId.mk2 fun i j => h.eval_full (s.H i j) fun _ hk => hk.H i j
    B := h.eval_full s.B fun _ hk => hk.B
    E := h.eval_full s.E fun _ hk => hk.E
    z := rowId.mk fun i => h.eval_full (s.z i) fun _ hk => hk.z i
    Q := rowId.mk fun i => h.eval_full (s.Q i) fun _ hk => hk.Q i
    y := h.eval_full s.y fun _ hk => hk.y
    T := rowId.mk2 fun i j =>
      h.eval (A := C M * (9 / 8)) (s.T i j) (mul_nonneg (C_nn M) (by norm_num))
        fun _ hk _ hn => (hk.T i j).rad_shift (C_nn M) (by omega) }

variable {b : Book} {p : Pack Bulk}

lemma Sums.S (h : Sums t b p) : rowId (rowId (Eval t)) b.S p.S :=
  (evalRel t).timesBlock.app (evalRel t).half
    (rowId.mk2 fun i j => (h.H.app2 i j).P)

lemma Sums.W (h : Sums t b p) : rowId (Eval t) b.W p.W :=
  (evalRel t).tors h.B h.z

lemma Sums.F (h : Sums t b p) : Eval t b.F p.F :=
  (evalRel t).packF h.Q h.y

lemma Sums.smooth (h : Sums t b p) (hy : box t y) : SmoothPack p y :=
  ⟨fun i j => (h.H.app2 i j).smooth (open_box t) hy,
    h.B.smooth (open_box t) hy, h.E.smooth (open_box t) hy,
    fun i => (h.z.app i).smooth (open_box t) hy,
    fun i => (h.Q.app i).smooth (open_box t) hy,
    h.y.smooth (open_box t) hy,
    fun i j => (h.T.app2 i j).smooth (open_box t) hy⟩

/-! ## Projected equations -/

def Short (f : PS) (a b : Base) (r : PS) :=
  f = mon 0 a + mon 1 b + r

def Long (f : PS) (a b c : Base) (r : PS) :=
  f = mon 0 a + mon 1 b + mon 2 c + r

variable {a d c : Base} {r : PS} {s : ℝ}

lemma Short.high (h : Short f a d r) (k) (hk : 2 ≤ k) :
    coef f k = coef r k := by
  rw [h, coef_add, coef_add, coef_mon, coef_mon,
    ite_eq_right (by omega), ite_eq_right (by omega), zero_add, zero_add]

lemma Long.high (h : Long f a d c r) (k) (hk : 3 ≤ k) :
    coef f k = coef r k := by
  rw [h, coef_add, coef_add, coef_add, coef_mon, coef_mon, coef_mon,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), zero_add, zero_add, zero_add]

lemma Short.line (h : Short f a d (radialSolve 2 s r)) (hf : Eval t f g)
    (hx : face t x) : Line g x (a x) (d x) := by
  have hh := (hf.quad hx).toLine
  rw [h] at hh
  simpa [coef_add, coef_mon, coef_radial] using hh

lemma Long.quad' (h : Long f a d c r) (hf : Eval t f g) (hx : face t x)
    (h0 : coef r 0 = 0) (h1 : coef r 1 = 0) (h2 : coef r 2 = 0) :
    Quad g x (a x) (d x) (c x) := by
  have hh := hf.quad hx
  rw [h] at hh
  simpa [coef_add, coef_mon, h0, h1, h2] using hh

lemma Long.quad (h : Long f a d c (radialSolve 3 s r)) (hf : Eval t f g)
    (hx : face t x) : Quad g x (a x) (d x) (c x) := by
  apply h.quad' hf hx <;> simp [coef_radial]

lemma radial_residual {n : ℕ} (hs : s < n)
    (h : ∀ k ≥ n, coef f k = coef (radialSolve n s r) k)
    (k) (hk : n ≤ k) : coef (euler f + s • f - r) k = 0 := by
  have hne : s - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (hs.trans_le (by exact_mod_cast hk)).ne
  rw [coef_sub, coef_add, coef_scale, coef_euler, ← add_smul,
    h k hk, coef_radial, ite_eq_left hk, smul_smul,
    add_comm (-(k : ℝ)), ← sub_eq_add_neg, mul_inv_cancel₀ hne, one_smul, sub_self]

variable {q : Bulk}

lemma Eval.residual (hf : Eval t f g) (s : ℝ) (hr : Eval t r q) :
    Eval t (euler f + s • f - r) (Cassette.P g + s • g - q) :=
  (evalRel t).lin.sub ((evalRel t).add hf.P ((evalRel t).lin.smul s hf)) hr

lemma Short.eqn (h : Short f a d (radialSolve 2 s r)) (hf : Eval t f g)
    (hy : box t y) (hr : Eval t r q) (hs : s < (2:ℕ) := by norm_num) :
    linearAt y (P g + s • g - q) :=
  (hf.residual s hr).linear hy (radial_residual hs h.high)

lemma Long.eqn (h : Long f a d c (radialSolve 3 s r)) (hf : Eval t f g)
    (hy : box t y) (hr : Eval t r q) (hs : s < (3:ℕ) := by norm_num) :
    quadraticAt y (P g + s • g - q) :=
  (hf.residual s hr).quadratic hy (radial_residual hs h.high)

lemma Long.evolve (h : Long f a d c (clockSolve r)) (hf : Eval t f g)
    (hy : box t y) (hr : Eval t r q) :
    quadraticAt y (dt' g - q) := by
  let w := PowerSeries.mk (fun k => dt (coef f k))
  have hw : Eval t w (dt' g) := by
    rw [Eval, funext (coef_mk _)]
    exact hf.time
  apply ((evalRel t).lin.sub hw hr).quadratic hy
  intro k hk
  rw [coef_sub, coef_mk, h.high k hk, coef_clock, ite_eq_left hk,
    dt_primitive (hr.silk k), sub_self]

namespace Book

lemma longH (h : b.Fixed) (i j) :
    Long (b.H i j) (fun _ => rd i j) (b.edge.C i j) (b.edge.H2 i j)
      (clockSolve (b.integrand i j)) := by
  rw [Long, ← real_mon, rd_real, h.H]; rfl

lemma longB (b : Book) : Long b.B 0 0 b.edge.b2 (radialSolve 3 0 b.focusing) := by
  rw [Long, mon_zero, mon_zero, zero_add, zero_add]; rfl

lemma longE (h : b.Fixed) : Long b.E (fun _ => 1) 0 b.edge.b2
    (radialSolve 3 0 (b.E * b.focusing)) := by
  rw [Long, mon_zero, add_zero, ← real_mon, map_one]
  conv_lhs => rw [E, newE, h.E]
  rfl

lemma longZ (b : Book) (i) : Long (b.z i) 0 (b.edge.c i) (b.edge.j i)
    (radialSolve 3 2 (rhsZ b.H b.S b.B i)) := by
  rw [Long, mon_zero, zero_add]; rfl

lemma shortQ (b : Book) (i) : Short (b.Q i) 0 (-(b.edge.c i))
    (radialSolve 2 (-1) (rhsQ b.H b.E b.z b.W i)) := by
  rw [Short, mon_zero, zero_add, mon_neg]; rfl

lemma shortY (b : Book) : Short b.y (-(fun _ => (1 : ℝ) / 2)) b.edge.n
    (radialSolve 2 1 (rhsY b.H b.E b.W)) := by
  rw [Short, mon_neg, ← real_mon]; rfl

lemma shortT (h : b.Fixed) (i j) : Short (b.T i j) (b.edge.t i j) (b.edge.T1 i j)
    (radialSolve 2 0 (rhsT b.H b.S b.E b.y b.W b.T i j)) := by
  rw [Short]
  conv_lhs => rw [T, newT, h.T]
  rfl

end Book

lemma Sums.low (h : Sums t b p) (hf : b.Fixed) (hx : face t x) : Low b.edge p x where
  H i j := by
    apply (Book.longH hf i j).quad' (h.H.app2 i j) hx <;> simp [coef_clock]
  b := b.longB.quad h.B hx
  E := (Book.longE hf).quad h.E hx
  z i := (b.longZ i).quad (h.z.app i) hx
  Q i := (b.shortQ i).line (h.Q.app i) hx
  y := b.shortY.line h.y hx
  T i j := (Book.shortT hf i j).line (h.T.app2 i j) hx

lemma Sums.high (h : Sums t b p) (hf : b.Fixed) (hy : box t y) : High p y := by
  have l := evalRel t
  have hB : Eval t b.focusing (rhsB p.H p.S) := l.rhsB h.H h.S
  constructor
  · intro i j
    exact (Book.longH hf i j).evolve (h.H.app2 i j) hy
      (l.mul Eval.v (rowId.app2 (l.rhsH h.H h.S h.Q h.F h.T) i j))
  · simpa using b.longB.eqn h.B hy hB
  · simpa using (Book.longE hf).eqn h.E hy (l.mul h.E hB)
  · intro i
    simpa only [Algebra.smul_def, map_ofNat] using
      (b.longZ i).eqn (h.z.app i) hy (rowId.app (l.rhsZ h.H h.S h.B) i)
  · intro i
    simpa only [neg_one_smul, ← sub_eq_add_neg] using
      (b.shortQ i).eqn (h.Q.app i) hy (rowId.app (l.rhsQ h.H h.E h.z h.W) i)
  · simpa using b.shortY.eqn h.y hy (l.rhsY h.H h.E h.W)
  · intro i j
    simpa using (Book.shortT hf i j).eqn (h.T.app2 i j) hy
      (rowId.app2 (l.rhsT h.H h.S h.E h.y h.W h.T) i j)

lemma Eval.early (h : Eval t f g) {c d} (hs : Start f c d)
    (hy : box t y) (hu : y.u ≤ 0) : g y = c + d * y.v := by
  rw [← (h.sum y hy).tsum_eq, tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, term_apply, hs.eq y.1 hu]
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [term_apply, hs.eq y.1 hu, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]

lemma Sums.still (h : Sums t b p) (hs : b.Starts) (hy : box t y) (hu : y.u ≤ 0) :
    Still p y where
  H i j := by simpa using (h.H.app2 i j).early (hs.H i j) hy hu
  E := by simpa using h.E.early hs.E hy hu
  Q i := by simpa using (h.Q.app i).early (hs.Q i) hy hu
  F := by simpa [sub_eq_add_neg] using h.F.early hs.F hy hu

lemma Ready.result (h : Ready M t e) : SeriesResult t e (solve e) where
  smooth := h.sums.smooth
  low := h.sums.low (fixed e)
  high := h.sums.high (fixed e)
  still := h.sums.still (starts h.toSeeded)

/-! ## Preserving frame comparisons -/

variable {e' : Edge Base}

namespace Seam
variable {s : Seam}

def over (s : Seam) (y : Y) : Y := ((y.u, s.map y.frame, s.q), y.v)

lemma Weft.eq (hy : box t y) (hz : box t (s.over y)) (hu : y.u ≤ s.t) (hp : y.par = s.p)
    {f' g'} (h : s.Weft f f') (hf : Eval t f g) (hf' : Eval t f' g') :
    g y = g' (s.over y) := by
  rw [← (hf.sum y hy).tsum_eq, ← (hf'.sum _ hz).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [term_apply, term_apply, show y.1 = (y.u, y.frame, s.p) by rw [← hp],
    (h k).eq y.u y.frame hu]
  rfl

lemma Alike.eval {b' p'} (h : s.Alike b b') (hb : Sums t b p) (hb' : Sums t b' p')
    (hy : box t y) (hz : box t (s.over y)) (hu : y.u ≤ s.t) (hp : y.par = s.p) :
    Pack.MatchAt s.O y (s.over y) p p' := by
  have l := evalRel t
  constructor
  · intro i j
    have hh := l.row.face s.O hb.H.app i
    exact (h.H i j).eq hy hz hu hp (l.lin.face s.O (rowId.app hh) j) (hb'.H.app2 i j)
  · exact h.E.eq hy hz hu hp hb.E hb'.E
  · intro i
    exact (h.Q i).eq hy hz hu hp (l.lin.face s.O hb.Q.app i) (hb'.Q.app i)
  · exact h.F.eq hy hz hu hp hb.F hb'.F

end Seam

lemma Ready.equiv (h : Ready M t e) (h' : Ready M t e')
    (A O p p') (ho : OrthB O) (he : FrameRelation (reframe A O p') O t p e e')
    (y : Y) (hp : y.par = p) (hy : box t y) (hz : box t (reframe A O p' y.1, y.v)) :
    Pack.MatchAt O y (reframe A O p' y.1, y.v) (solve e) (solve e') := by
  let s : Seam := ⟨A, O, ho, p, p', max 0 y.u, le_max_left ..⟩
  have hs : s.Joined e e' :=
    Seam.joined h.toSeeded h'.toSeeded fun u R hu =>
      he u R (hu.trans_lt (max_lt h.pos hy.1.1))
  exact hs.book.eval h.sums h'.sums hy hz (le_max_right ..) hp

/-! ## Bounds at a test point -/

lemma Eval.linearTerm (ha : Silk a) : Eval t (mon 1 a) (Y.v * liftBase a) := by
  rw [mon_v 0]
  exact (evalRel t).mul Eval.v (Eval.lift ha)

lemma Sums.errF (h : Sums t b p) (hs : Seeded b.edge) :
    Eval t b.errorF (p.F - (half - Y.v * liftBase b.edge.n)) :=
  (evalRel t).lin.sub h.F
    ((evalRel t).lin.sub (evalRel t).half (Eval.linearTerm hs.smoothN))

lemma silk_little {e : Edge Base} (hs : Seeded e) (i) : Silk (e.c i) :=
  (Silk.const (1 / 2)).mul
    ((Silk.ang (hs.smoothC 0 i) 0).add (Silk.ang (hs.smoothC 1 i) 1))

lemma Sums.errQ (h : Sums t b p) (hs : Seeded b.edge) (i) :
    Eval t (b.errorQ i) (p.Q i + Y.v * liftBase (b.edge.c i) +
      algebraMap ℝ Bulk (2 / 3) * Y.v ^ 2 * liftBase (b.edge.j i)) := by
  change Eval t (_ + mon 1 (b.edge.c i) - (-(2 / 3) : ℝ) • mon 2 _) _
  rw [neg_smul, sub_neg_eq_add, Algebra.smul_def, mon_v 1, mul_assoc, pow_two, mul_assoc Y.v]
  have r := evalRel t
  exact r.add (r.add (h.Q.app i) (Eval.linearTerm (silk_little hs i)))
    (r.mul (r.real _) (r.mul Eval.v (Eval.linearTerm (hs.smoothJ i))))

def K (M : ℝ) (j : ℕ) := 9 * C M * C M * stripeSum j

namespace Good

variable {p : Spot} {r : ℝ} {m : ℕ}

lemma mist_bound (hy : box t (p.x, r)) (hf : Coat p mist m f (C M)) (hg : Eval t f g) :
    p.test.norm (p.x, r) g ≤ K M p.b.depth * p.s := by
  refine (hg.norm hy (hf.rad_mist (C_nn M))).trans ?_
  rw [K, mul_right_comm _ (stripeSum _), mul_assoc (9 * C M)]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (mul_nonneg (C_nn _) p.s_nn) (nine_one _))
    (stripeSum_nn _)

lemma dry_bound (h : Good M e p) (hy : box t (p.x, r))
    (hf : Coat p dry m f (C M)) (hg : Eval t f g) :
    p.test.norm (p.x, r) g ≤ K M p.b.depth * p.b.κ * p.s := by
  refine (hg.norm hy (hf.rad_dry (C_nn M))).trans_eq ?_
  rw [h.η, K, show p.test.depth = p.b.depth from rfl]; ring

lemma packBound (h : Good M e p) (hy : box t (p.x, r))
    (hs : Sums t (book e) (solve e)) :
    PackBound (K M p.b.depth) e (solve e) p.b (p.x, r) := by
  have k := h.kept
  have l := evalRel t
  exact {
    H i j := mist_bound hy (k.errH i j)
      (l.lin.sub (hs.H.app2 i j) (rowId.app2 l.rd i j))
    E := mist_bound hy k.errE (l.lin.sub hs.E l.one)
    Q i := h.dry_bound hy (k.errQ i) (hs.errQ h.seed i)
    F := mist_bound hy k.errF (hs.errF h.seed) }

end Good

/-- Solver of the projected radial hierarchy. -/
def engine : SeriesEngine where
  solve := solve
  k := threshold
  K := K
  k_pos M _ := threshold_pos M
  result hM h := Ready.result ⟨h, hM⟩
  estimate hM h y hu hy b hk hb he := by
    obtain ⟨x, r⟩ := y
    obtain ⟨p, hgood, rfl, rfl⟩ := Good.spot hM h.toSeeded (x := x) hu hb hk he
    exact hgood.packBound hy (Ready.sums ⟨h, hM⟩)
  equiv hM h h' := Ready.equiv ⟨h, hM⟩ ⟨h', hM⟩

public theorem seriesAPI : SeriesAPI := ⟨⟨engine⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Seed.Cassette.Series.seriesAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Series
