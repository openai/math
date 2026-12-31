module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Tunes.Wide

/-!
# The log residue argument

Main results: `Echo.find` and `Echo.goodOpen`. Test the matrix
contribution of the ground-state source at two different target widths.
We show that, on a dense open set of source widths, the corresponding
diagonal entries (from arbitrary fixed spokes) differ appreciably.

For oscillator-polynomial inputs we study width dependence of the raw
trap form (with no point subtraction). By homogeneity of the logarithm
we'll arrange that the widths lie on the unit circle. Then, as proved
here, we have polynomial dependence. We use the argument of the log
as one integration variable, leaving all width dependence inside a
joint oscillator density in the integral.

`Plink` tracks polynomial dependence of specified degree.
Evenness in each width reduces us to polynomials in the **squared** widths.

For point eigenstates we get supergeometric approximation by these polynomials.
This step uses a uniform estimate for the trap form and the Jacobi recurrence
(projected in an oscillator tail).

Finally we extract a log obstruction: in an appropriate width coordinate,
the difference of interest has a log singularity which rules out any
identity on an interval. We prove this using only difference operators
applied within a real interval.

including ADS locators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Tunes.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Pack ZoomCalc Point
open scoped ComplexConjugate

variable [Zoom]

open scoped Truss Static.Backing Point.Stage

open scoped Static.OTame ZoomCalc.KGrow KArith

variable {D : Type} {x y : D → K} {z w f g : D → KC} {n m : ℕ}

/-- A `KC`-valued polynomial in `x,y`, times a weight. -/
inductive Plink {D : Type} (x y : D → K) (z : D → KC) (n : ℕ) : (D → KC) → Prop where
  | term {i j : ℕ} (h : i+j ≤ n) (c : KC) :
      Plink x y z n (fun t => (x t ^ i * y t ^ j) • (c * z t))
  | add {f g : D → KC} : Plink x y z n f → Plink x y z n g → Plink x y z n (fun t => f t + g t)

namespace Plink

theorem congr (p : Plink x y z n f) (e : ∀ t, f t = g t) : Plink x y z n g := funext e ▸ p

theorem base (c : KC) : Plink x y z n (fun t => c * z t) :=
  (term (by simp : 0+0 ≤ n) c).congr fun _ => by rw [pow_zero, pow_zero, one_mul, one_smul]

theorem zero : Plink x y z n (fun _ => 0) :=
  (base 0).congr fun _ => zero_mul _

theorem weight : Plink x y z n z := (base 1).congr fun _ => one_mul _

theorem const (c : KC) : Plink x y 1 n (fun _ => c) := (base c).congr fun _ => mul_one _

theorem mono (p : Plink x y z n f) (l : n ≤ m) : Plink x y z m f := by
  induction p with
  | term h c => exact term (le_trans h l) c
  | add _ _ a b => exact a.add b

theorem mul (p : Plink x y z n f) (q : Plink x y w m g) :
    Plink x y (z*w) (n+m) (fun t => f t * g t) := by
  induction p with
  | add _ _ a b => exact (a.add b).congr fun _ => (add_mul ..).symm
  | @term i j h c =>
    induction q with
    | add _ _ a b => exact (a.add b).congr fun _ => (mul_add ..).symm
    | @term k l e d =>
      refine (term (by omega : i+k+(j+l) ≤ n+m) (c*d)).congr fun t => ?_
      rw [pow_add, pow_add, mul_mul_mul_comm (_ ^ i), Pi.mul_apply,
        mul_mul_mul_comm c, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem times (p : Plink x y 1 n f) (q : Plink x y z m g) :
    Plink x y z (n+m) (fun t => f t * g t) :=
  one_mul z ▸ p.mul q

theorem scale (c) (p : Plink x y z n f) : Plink x y z n (fun t => c * f t) :=
  zero_add n ▸ (const c).times p

theorem smul (c : K) (p : Plink x y z n f) : Plink x y z n (fun t => c • f t) :=
  (p.scale c).congr fun _ => (KC.smul_def ..).symm

theorem neg (p : Plink x y z n f) : Plink x y z n (fun t => -f t) :=
  (p.scale (-1)).congr fun _ => neg_one_mul _

theorem sub (p : Plink x y z n f) (q : Plink x y z n g) :
    Plink x y z n (fun t => f t - g t) :=
  (p.add q.neg).congr fun _ => (sub_eq_add_neg ..).symm

theorem conjugate (p : Plink x y z n f) :
    Plink x y (fun t => conj (z t)) n (fun t => conj (f t)) := by
  induction p with
  | term h c =>
    exact (term h (conj c)).congr fun _ => by
      beta_reduce; rw [KC.smul_def, KC.smul_def, map_mul, map_mul, KC.conj_ofK]
  | add _ _ a b => exact (a.add b).congr fun _ => (map_add ..).symm

theorem sum {α : Type} (s : Finset α) {f : α → D → KC} (p : ∀ i ∈ s, Plink x y z n (f i)) :
    Plink x y z n (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction with
  | empty => simp_rw [Finset.sum_empty]; exact zero
  | @insert i s h a =>
    simp_rw [Finset.sum_insert h]
    exact (p _ (Finset.mem_insert_self ..)).add (a fun j m => p j (Finset.mem_insert_of_mem m))

theorem unweight (p : Plink x y z n f) (c : KC) (h : ∀ t, z t = c) : Plink x y 1 n f := by
  induction p with
  | term i d =>
    exact (term i (d*c)).congr fun t => by rw [Pi.one_apply, mul_one, h]
  | add _ _ a b => exact a.add b

theorem mono_term {i j} (h : i+j ≤ n) (c : KC) :
    Plink x y 1 n (fun t => (x t ^ i * y t ^ j) • c) :=
  (term h c).congr fun _ => by rw [Pi.one_apply, mul_one]

theorem left : Plink x y 1 1 (fun t => x t) :=
  (mono_term (show 1+0 ≤ 1 from le_rfl) 1).congr fun _ => by
    rw [pow_one, pow_zero, mul_one, KC.smul_def, mul_one]

theorem right : Plink x y 1 1 (fun t => y t) :=
  (mono_term (show 0+1 ≤ 1 from le_rfl) 1).congr fun _ => by
    rw [pow_one, pow_zero, one_mul, KC.smul_def, mul_one]

theorem pow (p : Plink x y 1 1 f) (n) : Plink x y 1 n (fun t => f t ^ n) := by
  induction n with
  | zero => simp_rw [pow_zero]; exact const _
  | succ n a => exact (a.times p).congr fun _ => (pow_succ ..).symm

theorem comp (p : Plink x y 1 n f) {D' : Type} {a b : D' → K} (r : D' → D)
    (hx : Plink a b 1 1 (fun t => x (r t))) (hy : Plink a b 1 1 (fun t => y (r t))) :
    Plink a b 1 n (fun t => f (r t)) := by
  induction p with
  | term i d =>
    simp only [Pi.one_apply, mul_one, KC.smul_def, KC.ofK_mul, KC.ofK_pow, mul_comm _ d]
    exact (((hx.pow _).times (hy.pow _)).mono i).scale d
  | add _ _ c d => exact c.add d

def tri (n : ℕ) := ((Finset.Iic n) ×ˢ Finset.Iic n).filter (fun z => z.1+z.2 ≤ n)

theorem coeffs (p : Plink x y 1 n f) :
    ∃ c : ℕ × ℕ → KC, ∀ t, f t =
      ∑ z ∈ tri n, (x t ^ z.1 * y t ^ z.2) • c z := by
  induction p with
  | @term i j h c =>
    refine ⟨fun z => if z = (i, j) then c else 0, fun t => ?_⟩
    beta_reduce
    rw [Finset.sum_eq_single_of_mem (i, j)
        (by simp [tri, h, show i ≤ n by omega, show j ≤ n by omega]),
      ite_eq_left rfl, Pi.one_apply, mul_one]
    exact fun z _ ne => by rw [ite_eq_right ne, smul_zero]
  | add _ _ a b =>
    obtain ⟨c, h⟩ := a
    obtain ⟨d, k⟩ := b
    exact ⟨c+d, fun t => by
      beta_reduce; rw [h, k, ← Finset.sum_add_distrib]; simp only [Pi.add_apply, smul_add]⟩

theorem through {A : Type} (L : (A → KC) →ₗ[K] KC)
    {p : D → A → KC} (h : ∀ a, Plink x y 1 n (fun t => p t a)) :
    Plink x y 1 n (fun t => L (p t)) := by
  choose c k using fun a => coeffs (h a)
  have e (t) : p t =
      ∑ z ∈ tri n, (x t ^ z.1 * y t ^ z.2) • (fun a => c a z) :=
    funext fun a => by rw [k, Finset.sum_apply]; rfl
  simp only [e, map_sum, map_smul]
  exact sum _ fun z m => mono_term (Finset.mem_filter.mp m).2 _

theorem swap (p : Plink x y 1 n f) : Plink y x 1 n f :=
  p.comp id right left

theorem axial (p : Plink x y 1 n f) (r : D → D)
    (rx : ∀ t, x (r t) = -x t) (ry : ∀ t, y (r t) = y t) (rf : ∀ t, f (r t) = f t) :
    Plink (fun t => x t ^ 2) y 1 n f := by
  suffices h : Plink (fun t => x t ^ 2) y 1 n (fun t => f t + f (r t)) from
    (h.scale 2⁻¹).congr fun t => by rw [rf, ← two_mul, inv_mul_cancel_left₀ two_ne_zero]
  clear rf
  induction p with
  | @term i j h c =>
    simp only [Pi.one_apply, mul_one, rx, ry]
    rcases Nat.even_or_odd i with e|e
    · simp only [e.neg_pow]
      obtain ⟨k, rfl⟩ := e
      simp only [← two_mul k, pow_mul]
      exact (mono_term (by omega) c).add (mono_term (by omega) c)
    · simp only [e.neg_pow, neg_mul, neg_smul, add_neg_cancel]
      exact zero
  | add _ _ a b => exact (a.add b).congr fun _ => add_add_add_comm ..

end Plink

/-! ## Polynomial dependence in the density -/

variable [Truss]

section
variable {a : D → Y} (h : Plink x y 1 1 (fun t => Point.z (a t)))
include h

theorem lag (i j : ℕ) :
    Plink x y (fun t => kVac (a t)) (i+j) (fun t => Lag i j (a t)) := by
  have r (i : ℕ) : (K.sqrt (i+1) : KC) ≠ 0 :=
    (KC.ofK_eq_zero _).not.mpr ((K.sqrt_pos.mpr (by positivity)).ne')
  induction i generalizing j with
  | zero =>
    simp only [zero_add, Nat.cast_zero]
    induction j with
    | zero =>
      rw [Nat.cast_zero, Lag_zero]
      exact Plink.weight
    | succ j ih =>
      rw [Nat.cast_succ, add_comm j]
      have hz := h.conjugate
      simp only [Pi.one_apply, map_one] at hz
      refine (((hz.times ih).neg).scale ((K.sqrt (j+1) : KC)⁻¹)).congr fun _ => ?_
      rw [conj_z_Lag, K.sqrt_zero, KC.ofK_zero, zero_mul, zero_sub, neg_neg,
        inv_mul_cancel_left₀ (r j)]
  | succ i ih =>
    have b : Plink x y (fun t => kVac (a t)) (1+(i+j))
        (fun t => ↑(K.sqrt j) * Lag i (j-1) (a t)) := by
      cases j with
      | zero =>
        simp only [Nat.cast_zero, K.sqrt_zero, KC.ofK_zero, zero_mul]
        exact Plink.zero
      | succ j =>
        simp only [Nat.cast_succ, add_sub_cancel_right]
        exact ((ih j).mono (by omega)).scale _
    rw [show i.succ+j=1+(i+j) by omega, Nat.cast_succ]
    refine (((h.times (ih j)).add b).scale ((K.sqrt (i+1) : KC)⁻¹)).congr fun _ => ?_
    rw [z_Lag, sub_add_cancel, inv_mul_cancel_left₀ (r i)]

theorem gal {u} (g : Gal n u) :
    Plink x y (fun t => kVac (a t)) (2*n) (fun t => u (a t)) := by
  rw [← (finite_gal g).expansion g.soft]
  simp only [finiteWave, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Plink.sum _ fun i m => ((lag h i.1 i.2).mono ?_).scale _
  have := tile_mem.mp m
  omega

theorem cross {u} (g : Gal n u) (θ) :
    Plink x y (fun t => kVac (a t) ^ 2) (4*n) (fun t => qCross θ u u (a t)) := by
  have p : Gal n (qRot (-θ) u) :=
    ⟨soft_qRot g.soft _, by rw [kProj_qRot g.soft, g.proj]⟩
  have k := (gal h p).conjugate.mul (gal h p)
  rw [show 4*n=2*n+2*n by omega]
  unfold qCross
  convert k using 1
  funext t; rw [Pi.mul_apply, sq, kVac, KC.conj_ofK]

end

section
omit [Truss]

theorem linear (b c : Y) : Plink x y 1 1 (fun t => Point.z (x t • b + y t • c)) := by
  simp only [Point.z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, KC.ofK_add, KC.ofK_mul]
  simp_rw [mul_comm _ (KC.ofK (b _)), mul_comm _ (KC.ofK (c _))]
  exact ((Plink.left.scale _).add (Plink.right.scale _)).add
    (((Plink.left.scale _).add (Plink.right.scale _)).scale _)

theorem vac {s t : K} (h : s^2+t^2=1) (b c : Y) :
    kVac (s • b + t • c) * kVac (s • c + t • -b) = kVac b * kVac c := by
  have e (z : Y) : ExpOK (-pairZ z z / 2) :=
    .of_nonpos (by rw [← knorm_sq]; karith [sq_nonneg (knorm z)])
  simp only [kVac, ← KC.ofK_mul]
  rw [mul_mul_mul_comm, ← K.exp_add (e _) (e _)]
  conv_rhs => rw [mul_mul_mul_comm, ← K.exp_add (e _) (e _)]
  congr 3
  simp only [pairZ_add_left, pairZ_add_right, pairZ_smul_left, pairZ_smul_right,
    pairZ_neg_left, pairZ_neg_right]
  karith [h * (pairZ b b + pairZ c c)]

end

theorem joint (h : ∀ t, x t ^ 2 + y t ^ 2 = 1)
    {u v} (g : Gal n u) (k : Gal n v) (θ) (b c : Y) :
    Plink x y 1 (8*n) (fun t =>
      qCross θ u u (x t • b + y t • c) * qCross θ v v (x t • c + y t • -b)) := by
  rw [show 8*n=4*n+4*n by omega]
  exact ((cross (linear b c) g θ).mul (cross (linear c (-b)) k θ)).unweight
    ((kVac b * kVac c)^2) fun t => by rw [Pi.mul_apply, ← mul_pow, vac (h t)]

/-! ## Rotation under the integral -/
section
variable {u v : Orbital} {s t : K}

theorem affine (g : IntegrableZ u volumeZ) (k : t ≠ 0) (a : Y) :
    (∫ᶻ b, u (a + t • b)) = (t^2)⁻¹ • ∫ᶻ b, u b := by
  simp_rw [add_comm a]
  have p : IntegrableZ (fun b => u (b+a)) volumeZ := by
    obtain ⟨S, c, _, f⟩ := g.support
    refine ⟨g.lifts.comp (.add .id (.const a)) (fun _ _ => trivial),
      _, c.image (.sub .id (.const a)), fun _ _ => trivial, fun b _ e => ?_⟩
    exact ⟨_, f _ trivial e, add_sub_cancel_right ..⟩
  rw [← volumeZ_translate a g, ← volumeZ_scale p k, dim_Y, sq_abs,
    inv_smul_smul₀ (pow_ne_zero _ k)]

def knot (u v : Orbital) (s t : K) (a b : Y) :=
  u a * v (t⁻¹ • (s • a - b))

theorem untie (h : s^2+t^2=1) (k : t ≠ 0)
    (p : IntegrableZ u volumeZ) (q : IntegrableZ v volumeZ) (b : Y) :
    (t^2)⁻¹ • (∫ᶻ a, knot u v s t a b) =
      ∫ᶻ c, u (s • b + t • c) * v (s • c + t • -b) := by
  have g : IntegrableZ (fun a => knot u v s t a b) volumeZ := by
    obtain ⟨S, d, f, r⟩ := p.support
    exact ⟨p.lifts.mul (q.lifts.comp
      (.smul (.const _) (.sub (.smul (.const _) .id) (.const b))) (fun _ _ => trivial)),
      S, d, f, fun a m e => r a m (left_ne_zero_of_mul e)⟩
  rw [← affine g k (s • b)]
  refine integralZ_congr fun c _ => ?_
  have e : s • (s • b + t • c) - b = t • (s • c + t • -b) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    karith [h * b i]
  rw [knot, e, inv_smul_smul₀ k]

theorem rotate (h : s^2+t^2=1) (k : t ≠ 0)
    (p : IntegrableZ u volumeZ) (q : IntegrableZ v volumeZ) :
    (∫ᶻ a, u a * logScaled t v (s • a)) =
      logPair (fun b => ∫ᶻ c, u (s • b + t • c) * v (s • c + t • -b)) := by
  have e (a) : u a * logScaled t v (s • a) =
      (t^2)⁻¹ • logPair (knot u v s t a) := by
    rw [logScaled, logPotential, mul_smul_comm]
    exact congrArg (_ • ·) (map_logPair (LinearMap.mulLeft K (u a)) _)
  simp only [e, integralZ_smul]
  rw [integralZ_logPair, ← logPair_smul]
  · exact congrArg logPair (funext (untie h k p q))
  · exact (p.lifts.comp (.fst .id) (fun _ _ => trivial)).mul (q.lifts.comp
      (.smul (.const _) (.sub (.smul (.const _) (.fst .id)) (.snd .id))) (fun _ _ => trivial))
  · obtain ⟨U, c, _, f⟩ := p.support
    obtain ⟨V, d, _, g⟩ := q.support
    refine ⟨_, (c.prod d).image (.pair (.fst .id)
      (.sub (.smul (.const s) (.fst .id)) (.smul (.const t) (.snd .id)))),
      fun _ _ => ⟨trivial, trivial⟩, fun (a, b) _ n =>
        ⟨(a, t⁻¹ • (s • a-b)), ⟨f _ trivial (left_ne_zero_of_mul n),
          g _ trivial (right_ne_zero_of_mul n)⟩, ?_⟩⟩
    exact Prod.ext rfl (by dsimp; rw [smul_inv_smul₀ k, sub_sub_cancel])

omit [Truss] in
theorem P_integral {A : Type} (μ : MeasureZ A) {p : D → A → KC}
    (h : ∀ a, Plink x y 1 n (fun t => p t a)) :
    Plink x y 1 n (fun t => integralZ μ (p t)) :=
  Plink.through
    { toFun := integralZ μ
      map_add' := fun _ _ => integralZ_add ..
      map_smul' := fun _ _ => integralZ_smul .. } h

/-- Raw bill, target u, source v. -/
def raw (u v : Orbital) (s t : K) := kip2 u (avgTrap s t v v u)

theorem raw_poly (h : ∀ t, x t ^ 2 + y t ^ 2 = 1)
    (i : ∀ t, x t ≠ 0) (j : ∀ t, y t ≠ 0) (p : Gal n u) (q : Gal n v) :
    Plink x y 1 (8*n) (fun t => raw u v (x t) (y t)) := by
  simp_rw [raw, kip2_avgTrap q.soft q.soft p.soft (i _) (j _) p.soft]
  refine P_integral _ fun θ => Plink.smul _ ?_
  have a := (soft_qCross p.soft p.soft (θ/2)).integrableZ
  have b := (soft_qCross q.soft q.soft (θ/2)).integrableZ
  simp_rw [kip2_logTrap q.soft q.soft p.soft (i _) (j _) p.soft, qPot, rotate (h _) (j _) a b]
  simp_rw [← logPairLinear_apply]
  refine Plink.through logPairLinear fun _ => P_integral _ fun _ => joint h p q _ _ _

end

section
variable {u v : Orbital} (p : SoftZ u) (q : SoftZ v) (r : QTwin v v) {s t : K}
include q r

theorem raw_neg (h : s ≠ 0) (k : t ≠ 0) : raw u v (-s) t = raw u v s t := by
  have e (θ) : qPot (-s) t θ v v = qPot s t θ v v := by
    funext y
    rw [← twin_qPot q q h k r θ y, qPot, qPot, neg_smul, smul_neg]
  simp only [raw, avgTrap_eq_oint, logTrap_qPot, e]

include p in
theorem raw_neg' (h : s ≠ 0) (k : t ≠ 0) : raw u v s (-t) = raw u v s t := by
  have a := avgTrap_rescale q q p h k (neg_ne_zero.mpr one_ne_zero)
  rw [neg_one_mul, neg_one_mul, K.log_neg, K.log_one, zero_smul, add_zero] at a
  rw [← raw_neg q r h (neg_ne_zero.mpr k), raw, a, raw]

end

structure Wheel where
  s : K
  t : K
  eq : s^2+t^2=1
  left : s ≠ 0
  right : t ≠ 0

def Wheel.west (e : Wheel) : Wheel :=
  ⟨-e.s, e.t, by rw [neg_sq, e.eq], neg_ne_zero.mpr e.left, e.right⟩

def Wheel.south (e : Wheel) : Wheel :=
  ⟨e.s, -e.t, by rw [neg_sq, e.eq], e.left, neg_ne_zero.mpr e.right⟩

def rawWheel (u v : Orbital) (e : Wheel) := raw u v e.s e.t

theorem wheel_poly {u v} (p : Gal n u) (q : Gal n v) (r : QTwin v v) :
    Plink (fun e : Wheel => e.s ^ 2) (fun e => e.t ^ 2) 1 (8*n) (rawWheel u v) := by
  have a := raw_poly Wheel.eq Wheel.left Wheel.right p q
  have b := a.axial Wheel.west (fun _ => rfl) (fun _ => rfl)
    fun e => raw_neg q.soft r e.left e.right
  exact (b.swap.axial Wheel.south (fun _ => rfl) (fun _ => rfl)
    fun e => raw_neg' p.soft q.soft r e.left e.right).swap

/-! ## Uniform control of the raw form -/

section
open scoped OClear
variable {u v w : Orbital} {s t A : K}

theorem raw_swap (p : SoftZ u) (q : SoftZ v) (i : 0 < s) (j : 0 < t) :
    raw u v s t = raw v u t s :=
  kip2_avgTrap_swap q q p i.ne' j.ne' p

theorem raw_diff (p : SoftZ u) (q : SoftZ v) (r : SoftZ w)
    (i : 0 < s) (j : 0 < t)
    (b : knorm2 (avgTrap s t w w u) ≤ A)
    (c : knorm2 (avgTrap s t w w v) ≤ A) :
    (raw u w s t - raw v w s t).abs ≤ 2 * A * knorm2 (u-v) := by
  let f := avgTrap s t w w
  let a {x y} (p : SoftZ x) (q : SoftZ y) :
    kip2 x (f y) = kip2 (f x) y := kip2_avgTrap_adj r r q i.ne' j.ne' p
  rw [raw, raw, ← sub_add_sub_cancel _ (kip2 v (f u)) _,
    ← kip2_sub_left, a q p, a q q, ← kip2_sub_right]
  have g {x} (p : SoftZ x) : SoftZ (f x) := soft_avgTrap r r p i.ne' j.ne'
  have d := Static.soft_sub p q
  refine (KC.abs_add_le ..).trans ((add_le_add (kip_cs d (g p)) (kip_cs (g q) d)).trans ?_)
  rw [two_mul, add_mul, mul_comm (knorm2 (u-v))]
  exact add_le_add (mul_le_mul_of_nonneg_right b (knorm2_nonneg _))
    (mul_le_mul_of_nonneg_right c (knorm2_nonneg _))

def SmallBall (A : K) (u : Orbital) := Gal ceiling u ∧ sob 8 u ≤ A

omit [Truss] in
theorem price (i : Size s) (j : Size t) : Price 0 (s/t) := by kgrow [i.unit, j.unit]

theorem raw_norm (i : Size s) (j : Size t)
    (p : SmallBall A u) (q : SmallBall A w) (l : A ≲ₖ 1) :
    knorm2 (avgTrap s t w w u) ≲ₖ 1 := by
  have a := i.pos.ne'
  have b := j.pos.ne'
  have c : ClearOn 10 (fun x => (1-K.cos x) • logTrap s t (x/2) w w u) circleZ.set := by
    oclear [band_ceiling p.1, band_ceiling q.1, price i j, two_ne_zero (α := K)]
    norm_num
  obtain ⟨x, -, e⟩ := Static.sob_oint_sample c 1
  rw [← avgTrap_eq_oint, sob_smulK] at e
  have g := sob_logTrap_gain q.1.soft q.1.soft p.1.soft a b 0 8 8
    (by decide) (by decide) (by decide) (x/2)
  simp only [pow_zero, zero_add] at g
  have co : K.cos x ≲ₖ 1 := .of_abs_le (by rw [abs_one]; exact K.abs_cos_le_one _)
  have z := soft_avgTrap q.1.soft q.1.soft p.1.soft a b
  rw [← sob_zero z]
  apply (KBound.of_le (sob_nonneg ..) ((sob_mono z zero_le_one).trans e)).trans
  otame [g, l, co, p.2, q.2, sob_nonneg 8 u, sob_nonneg 8 w,
    log_lim i.pos i.unit, log_lim j.pos j.unit]

theorem uniform_raw (l : A ≲ₖ 1) {S : Set K} (c : CompactZ S) (a : ∀ s ∈ S, Size s) :
    ∃ B, 0 < B ∧ B ≲ₖ 1 ∧
      ∀ {s t : K}, s ∈ S → t ∈ S → ∀ {u v}, SmallBall A u → SmallBall A v →
        knorm2 (avgTrap s t v v u) ≤ B := by
  let W := {v : MapZ Y KC | SmallBall A v}
  have d : CompactZ W := compact_gal ..
  let T := (S ×ˢ S) ×ˢ (W ×ˢ W)
  have u : ClearOn 10 (fun x => x.2.1.val) T :=
    ⟨MapZ.unbundle LiftsOn.id.snd.fst, fun _ m => band_ceiling m.2.1.1⟩
  have v : ClearOn 10 (fun x => x.2.2.val) T :=
    ⟨MapZ.unbundle LiftsOn.id.snd.snd, fun _ m => band_ceiling m.2.2.1⟩
  have f := v.avg_trap v u LiftsOn.id.fst.fst LiftsOn.id.fst.snd
    (fun _ m => (a _ m.1.1).pos.ne') (fun _ m => (a _ m.1.2).pos.ne')
    (by norm_num) (fun _ m => price (a _ m.1.1) (a _ m.1.2))
  obtain ⟨B, i, j, h⟩ := compact_max ((c.prod c).prod (d.prod d)) f.norm
    fun _ m => raw_norm (a _ m.1.1) (a _ m.1.2) m.2.1 m.2.2 l
  exact ⟨B, i, j, fun {s t} p q {x y} g k => le_of_abs_le
    (h ((s, t), ⟨x, g.1.soft.lifts⟩, ⟨y, k.1.soft.lifts⟩) ⟨⟨p, q⟩, g, k⟩)⟩

def cut (n : ℕ) (u : Orbital) := kProj n u

def rest (n) (u : Orbital) := knorm2 (u-cut n u)

theorem ball_cut (p : Smooth u) (h : sob 8 u ≤ A) :
    SmallBall A u ∧ ∀ n, SmallBall A (cut n u) :=
  ⟨⟨gal_ceiling le_rfl (by norm_num) p.band, h⟩, fun _ =>
    ⟨gal_ceiling le_rfl (by norm_num) (band_kProj _ le_rfl p.band),
      (sob_kProj_le p.soft _ _).trans h⟩⟩

theorem raw_cut (p : Smooth u) (q : Smooth v)
    {S : Set K} (c : CompactZ S) (a : ∀ s ∈ S, Size s) :
    ∃ B, 0 < B ∧ B ≲ₖ 1 ∧
      ∀ n, ∀ s ∈ S, ∀ t ∈ S,
        (raw u v s t - raw (cut n u) (cut n v) s t).abs ≤ B * (rest n u + rest n v) := by
  obtain ⟨D, i, j, h⟩ := uniform_raw ((p.sob 8).add (q.sob 8)) c a
  refine ⟨2*D, by positivity, by otame [j], fun n s r t z => ?_⟩
  obtain ⟨b, g⟩ := ball_cut p (le_add_of_nonneg_right (sob_nonneg 8 v))
  obtain ⟨d, k⟩ := ball_cut q (le_add_of_nonneg_left (sob_nonneg 8 u))
  have ps := (a s r).pos
  have pt := (a t z).pos
  rw [← sub_add_sub_cancel _ (raw (cut n u) v s t) _, mul_add]
  refine (KC.abs_add_le ..).trans (add_le_add ?_ ?_)
  · exact raw_diff p.soft (g n).1.soft q.soft ps pt (h r z b d) (h r z (g n) d)
  · have e := (g n).1.soft
    have f := (k n).1.soft
    rw [raw_swap e q.soft ps pt, raw_swap e f ps pt]
    exact raw_diff q.soft f e pt ps (h z r d (g n)) (h z r (k n) (g n))

end

/-! ## Supergeometric error for spoke states -/

def tail (r : K) (u : Orbital) := u-kProj r u

theorem soft_tail {u : Orbital} (p : SoftZ u) (r) : SoftZ (tail r u) :=
  Static.soft_sub p (softZ_kProj r p)

theorem cf_tail {u : Orbital} (a : SoftZ u) (r p q) :
    cf (tail r u) p q = if p+q ≤ r then 0 else cf u p q := by
  rw [tail, cf_sub, cf_proj a]
  split <;> simp

theorem rest_le {u : Orbital} (a : SoftZ u) (n) : rest n u ≤ knorm2 u := by
  change knorm2 (tail n u) ≤ _
  refine cf_compare (soft_tail a n) a fun p q _ _ => ?_
  rw [cf_tail a]
  split
  · rw [KC.abs_zero]; exact KC.abs_nonneg _
  · exact le_rfl

theorem decay (a : Spoke) {b : K} (l : 0 ≤ b)
    (h : b + K.real a.e ≤ diag n) (j : 2*n ≤ m+2) :
    b * rest (m+2) a.state ≤ rest m a.state := by
  have r : 2 * (n : K) ≤ ↑(m+2) := by exact_mod_cast j
  have g := soft_tail a.soft m
  change b * knorm2 (tail ↑(m+2) a.state) ≤ knorm2 (tail m a.state)
  apply le_trans (b := knorm2 (Down (tail m a.state) + Up (tail m a.state))) _ <|
    ((soft_Down g).integrableZ.knorm2_add_le (soft_Up g).integrableZ).trans
      ((add_le_add (Down_bound g) (Up_bound g)).trans (by karith [knorm2_nonneg (tail m a.state)]))
  rw [← show knorm2 (b • tail ↑(m+2) a.state) = _ from (knorm2_smulK ..).trans
    (congrArg (· * _) (abs_of_nonneg l))]
  refine cf_compare (Static.soft_real (soft_tail a.soft _) _)
    (Static.soft_add (soft_Down g) (soft_Up g)) fun p q i k => ?_
  rw [cf_real, cf_tail a.soft]
  split
  · rw [smul_zero, KC.abs_zero]; exact KC.abs_nonneg _
  rename_i z
  have e : b ≤ diag (max p q) - K.real a.e := by
    rw [le_sub_iff_add_le]
    exact h.trans (diag_mono (.natCast _) (i.max k)
      (by karith [z, r, le_max_left p q, le_max_right p q]))
  push_cast at z
  rw [cf_add, cf_Down g, cf_Up g, cf_tail a.soft, cf_tail a.soft,
    ite_eq_right (by karith [z]), ite_eq_right (by karith [z])]
  have f := cf_J a.soft p q
  rw [a.eigen, cf_real, add_assoc] at f
  rw [eq_sub_iff_add_eq'.mpr f.symm, ← sub_smul, Point.abs_smul, Point.abs_smul,
    abs_sub_comm, abs_of_nonneg l]
  exact mul_le_mul_of_nonneg_right (e.trans (le_abs_self _)) (KC.abs_nonneg _)

theorem fast (a : Spoke) {b : K} (p : 1 ≤ b) (l : b ≲ₖ 1) :
    ∃ C, C ≲ₖ 1 ∧ ∀ n, b^n * rest n a.state ≤ C := by
  have t : 0 ≤ b := zero_le_one.trans p
  obtain ⟨j, h⟩ := diag_large (show b^2 + K.real a.e ≲ₖ 1 by kgrow [l])
  refine ⟨b^(2*j+1), by kgrow [l], fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases g : n ≤ 2*j+1
    · exact le_trans (mul_le_of_le_one_right (pow_nonneg t _) ((rest_le a.soft n).trans a.one.le))
        (pow_le_pow_right₀ p g)
    · obtain ⟨m, rfl⟩ : ∃ m, n=m+2 := ⟨n-2, by omega⟩
      rw [pow_add, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (decay a (sq_nonneg _) h (by omega))
        (pow_nonneg t _)).trans (ih _ (by omega))

/-- Normalized form for a spoke at the radial source. -/
def curve (a : Spoke) (s t : K) := raw a.state ground s t

def approximation (a : Spoke) (n : ℕ) := rawWheel (cut n a.state) (cut n ground)

theorem approximation_poly (a : Spoke) (n : ℕ) :
    Plink (fun e : Wheel => e.s ^ 2) (fun e => e.t ^ 2) 1 (8*n) (approximation a n) := by
  unfold approximation cut
  have h : KOrth (fun y : Y => -y) := fun _ _ => by rw [pairZ_neg_left, pairZ_neg_right, neg_neg]
  have g := kProj_orth ground_tuned.soft h n
  rw [show (fun y => ground (-y)) = ground from funext fun _ => ground_radial (h _ _)] at g
  have f (y) : kProj n ground (-y) = (1 : K) • kProj n ground y :=
    (congrFun g.symm y).trans (one_smul ..).symm
  exact wheel_poly (Gal.kProj _ a.soft) (Gal.kProj _ ground_tuned.soft) ⟨1, one_pow _, f, f⟩

theorem approximate (a : Spoke) {b : K} (p : 1 ≤ b) (l : b ≲ₖ 1)
    {S : Set K} (c : CompactZ S) (h : ∀ s ∈ S, Size s) :
    ∃ C, C ≲ₖ 1 ∧ ∀ n (e : Wheel), e.s ∈ S → e.t ∈ S →
      b^n * (curve a e.s e.t - approximation a n e).abs ≤ C := by
  obtain ⟨B, i, j, k⟩ := raw_cut a.regular ground_tuned.regular c h
  obtain ⟨A, q, r⟩ := fast a p l
  obtain ⟨D, f, g⟩ := fast (pick false) p l
  rw [← ground_eq] at g
  refine ⟨B*(A+D), by otame [j, q, f], fun n e s t =>
    (mul_le_mul_of_nonneg_left (k n _ s _ t) (pow_nonneg (zero_le_one.trans p) _)).trans ?_⟩
  rw [mul_left_comm, mul_add (b^n)]
  exact mul_le_mul_of_nonneg_left (add_le_add (r n) (g n)) i.le

/-! ## A logarithm cannot be approximated supergeometrically

Here is the log residue obstruction in elementary form. We apply many
shift factors to the log and an approximating Laurent polynomial,
in the log coordinate. The factor for degree zero extracts (a multiple
of) the residue from the log, and the nonzero factors do not cost too
much even though we take a short step in each one. All shifts together
stay in a fixed (as small as desired) interval.
-/

namespace Hammer
omit [Truss]

/-- Standard exponential. -/
def E (x : ℝ) := K.real (Real.exp x)

theorem E_add (x y) : E (x+y) = E x * E y := by rw [E, Real.exp_add, map_mul]; rfl

theorem E_mul (x : ℝ) (n : ℕ) : E x ^ n = E (n*x) := by rw [E, E, Real.exp_nat_mul, map_pow]

theorem E_zero : E 0 = 1 := by rw [E, Real.exp_zero, map_one]

abbrev Func := ℝ → KC

def north (a : K) (d : ℝ) (f : Func) (x) := f (x+d) - a • f x

def south (a : K) (d : ℝ) (f : Func) (x) := f x - a • f (x+d)

def pair (a : K) (d : ℝ) (f : Func) := south a d (north a d f)

theorem pair_add (a d) (f g : Func) (x) :
    pair a d (fun y => f y + g y) x = pair a d f x + pair a d g x := by
  simp only [pair, south, north, smul_sub, smul_add]
  abel

def beam (r : ℝ) (c : KC) (x : ℝ) := E (r*x) • c

theorem beam_north (a d r c) : north a d (beam r c) =
    beam r ((E (r*d) - a) • c) := by
  funext x
  rw [north, beam, beam, beam, mul_add, E_add, smul_comm a, sub_smul, smul_sub, mul_smul]

theorem beam_pair (a d r c) : pair a d (beam r c) =
    beam r (((1-a*E (r*d)) * (E (r*d) - a)) • c) := by
  rw [pair, beam_north, mul_smul]
  generalize (E _ - a) • c = w
  funext x
  rw [south, beam, beam, beam, mul_add, E_add, sub_smul, one_smul,
    smul_sub, mul_smul, mul_smul, smul_comm a]

def vel (d : ℝ) (k : ℕ) := E (-((k : ℝ)*d))

/-- Apply chord of length h, then pairs with step d. -/
def knock (h d : ℝ) (f : Func) : ℕ → Func
  | 0 => north 1 h f
  | k+1 => pair (vel d (k+1)) d (knock h d f k)

theorem knock_add (h d) (f g) (n) :
    knock h d (fun x => f x + g x) n =
      fun x => knock h d f n x + knock h d g n x := by
  induction n with
  | zero => funext x; simp only [knock, north, one_smul]; abel
  | succ n ih => funext x; rw [knock, ih, pair_add]; rfl

theorem beam_knock (h d r c n) :
    ∃ z, knock h d (beam r c) n = beam r z ∧
      (∀ m : ℕ, m ≤ n → (r = m ∨ r = -(m : ℝ)) → z = 0) := by
  induction n with
  | zero =>
    rw [knock, beam_north]
    refine ⟨_, rfl, fun m l g => ?_⟩
    have : r = 0 := by simpa [Nat.eq_zero_of_le_zero l] using g
    rw [this, zero_mul, E_zero, sub_self, zero_smul]
  | succ n ih =>
    obtain ⟨z, e, k⟩ := ih
    rw [knock, e, beam_pair]
    refine ⟨_, rfl, fun m l g => ?_⟩
    rcases Nat.eq_or_lt_of_le l with rfl | l
    · rcases g with rfl|rfl
      · rw [vel, ← E_add, neg_add_cancel, E_zero, sub_self, zero_mul, zero_smul]
      · rw [vel, neg_mul, sub_self, mul_zero, zero_smul]
    · rw [k m (by omega) g, smul_zero]

abbrev Laurent := Plink E (fun x => E (-x)) 1

theorem kill {f} (p : Laurent n f) (h d x) :
    knock h d f n x = 0 := by
  induction p with
  | add _ _ a b => simp only [knock_add, a, b, add_zero]
  | @term i j l c =>
    simp only [Pi.one_apply, mul_one, E_mul, mul_neg, ← E_add, ← sub_eq_add_neg, ← sub_mul]
    obtain ⟨z, e, k⟩ := beam_knock h d (i-j) c n
    have g : z = 0 := by
      rcases le_total i j with a|a
      · exact k (j-i) (by omega) (.inr (by rw [Nat.cast_sub a, neg_sub]))
      · exact k (i-j) (by omega) (.inl (by rw [Nat.cast_sub a]))
    change knock _ _ (beam _ _) _ _ = _
    rw [e, g, beam, smul_zero]

def line : Func := fun x => K.real x

def pitch (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (1-Real.exp (-((k.succ : ℝ)*d))) * pitch d k

theorem residue (h d n x) :
    knock h d line n x = ↑(K.real (pitch d n ^ 2 * h)) := by
  induction n generalizing x with
  | zero =>
    rw [knock, north, line, line, map_add, KC.ofK_add, one_smul, add_sub_cancel_left,
      pitch, one_pow, one_mul]
  | succ n ih =>
    rw [knock, (show knock h d line n = beam 0 (K.real (pitch d n ^ 2 * h)) from
      funext fun _ => by rw [ih, beam, zero_mul, E_zero, one_smul]), beam_pair, beam]
    simp only [zero_mul, Real.exp_zero, map_one, mul_one, one_smul, ← sq, pitch, vel, E]
    rw [KC.smul_def, ← KC.ofK_mul, ← map_one K.real, ← map_sub, ← map_pow,
      ← map_mul, mul_pow, mul_assoc]

omit [Zoom] in
theorem gap {x : ℝ} (p : 0 ≤ x) (l : x ≤ 1) :
    x/2 ≤ 1-Real.exp (-x) := by
  rw [Real.exp_neg, le_sub_comm, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  exact le_trans (by karith [mul_le_mul_of_nonneg_left l p])
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (by karith [l]))

omit [Zoom] in
theorem factorial {d : ℝ} (p : 0 ≤ d) (l : n*d ≤ 1) :
    n.factorial * (d/2)^n ≤ pitch d n := by
  induction n with
  | zero => simp [pitch]
  | succ n ih =>
    have j := ih ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n.le_succ) p).trans l)
    rw [pitch]
    have f := gap (by positivity) l
    refine le_trans ?_ (mul_le_mul f j (by positivity) (le_trans (by positivity) f))
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    exact le_of_eq (by karith)

def tone (h : ℝ) := h / (2 * Real.exp 1)

omit [Zoom] in
theorem pitch_lower {h : ℝ} (p : 0 < h) (l : h ≤ 1) (q : 0 < n) :
    tone h ^ n ≤ pitch (h/n) n := by
  have b : 0 < (n : ℝ) := by exact_mod_cast q
  refine le_trans ?_ (factorial (by positivity) (by rw [mul_div_cancel₀ _ b.ne']; exact l))
  have f := Real.pow_div_factorial_le_exp _ b.le n
  have g : (n / Real.exp 1)^n ≤ (n.factorial : ℝ) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n)).mp f
  refine le_trans ?_ (mul_le_mul_of_nonneg_right g (by positivity))
  rw [← mul_pow, tone, mul_comm 2, div_mul_div_comm, mul_div_cancel₀ _ b.ne']

theorem sub_bound {a M : K} {z w : KC} (h : |a| ≤ 1)
    (p : z.abs ≤ M) (q : w.abs ≤ M) :
    (z - a • w).abs ≤ 2*M := by
  rw [sub_eq_add_neg, two_mul]
  refine (KC.abs_add_le ..).trans (add_le_add p ?_)
  rw [KC.abs_neg, Point.abs_smul]
  exact (mul_le_of_le_one_left (KC.abs_nonneg _) h).trans q

theorem vel_le {d : ℝ} (p : 0 ≤ d) (k) : |vel d k| ≤ 1 := by
  rw [vel, E, abs_of_nonneg]
  · simpa using K.real_strictMono.monotone
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ (k : ℝ) * d by positivity)))
  · simpa using K.real_strictMono.monotone (Real.exp_pos (-((k : ℝ)*d))).le

theorem norm {h d : ℝ} (i : 0 ≤ h) (j : 0 ≤ d) {M : K} {f : Func}
    (n : ℕ) (x) (b : ∀ y ∈ Set.Icc x (x+h+n*(2*d)), (f y).abs ≤ M) :
    (knock h d f n x).abs ≤ 4^n * (2*M) := by
  induction (n : ℕ) generalizing x with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at b
    rw [knock, pow_zero, one_mul]
    exact sub_bound (by rw [abs_one]) (b _ (Set.right_mem_Icc.mpr (by karith [i])))
      (b _ (Set.left_mem_Icc.mpr (by karith [i])))
  | succ n ih =>
    have c (z) (l : x ≤ z) (r : z ≤ x+d+d) :=
      ih z fun _ m => b _ ⟨l.trans m.1, m.2.trans (by rw [Nat.cast_succ];karith [r])⟩
    rw [knock, pow_succ', mul_assoc]
    rw [show 4 * ((4 : K)^n * (2*M)) = 2 * (2 * (4^n * (2*M))) by karith]
    have v := vel_le j (n+1)
    have d0 := c x le_rfl (by karith [j])
    have d1 := c (x+d) (by karith [j]) (by karith [j])
    have d2 := c (x+d+d) (by karith [j]) le_rfl
    exact sub_bound v (sub_bound v d1 d0) (sub_bound v d2 d1)

theorem obstruction {h x : ℝ} (p : 0 < h) (l : h ≤ 1) (q : 0 < n)
    {M : K} {f} (g : Laurent n f)
    (b : ∀ y ∈ Set.Icc x (x+3*h), (line y + f y).abs ≤ M) :
    (K.real (tone h)^2 / 4)^n * K.real h ≤ 2*M := by
  have r : 0 < (n : ℝ) := by exact_mod_cast q
  have t : x+3*h = x+h+n*(2*(h/n)) := by
    rw [mul_left_comm _ 2, mul_div_cancel₀ _ r.ne']; karith
  rw [t] at b
  have a := norm p.le (show 0 ≤ h/(n : ℝ) by positivity) (f := fun y => line y + f y) n x b
  rw [knock_add] at a
  beta_reduce at a
  rw [kill g, add_zero, residue, KC.abs_ofK] at a
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (2*M) _]
  refine le_trans ?_ (le_of_abs_le a)
  rw [← map_pow, ← map_pow, ← map_mul, pow_right_comm]
  exact K.real_strictMono.monotone (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold tone; positivity) (pitch_lower p l q) _) p.le)

theorem no_fast {x h : ℝ} (p : 0 < h) (l : h ≤ 1)
    (fast : ∀ b : K, 1 ≤ b → b ≲ₖ 1 →
      ∃ C, C ≲ₖ 1 ∧ ∀ n, ∃ f, Laurent (8*n) f ∧
        ∀ y ∈ Set.Icc x (x+3*h), b^n * (line y + f y).abs ≤ C) :
    False := by
  let r := (K.real (tone h)^2 / 4)^8
  have a : K.real h ≐ₖ 1 := by kgrow [p]
  have ah : 0 < K.real h := by simpa using K.real_strictMono p
  have t : 0 < tone h := by unfold tone; positivity
  have e : r ≐ₖ 1 := by unfold r; kgrow [t]
  have pr : 0 < r := lt_of_le_of_ne (by unfold r; positivity) (by kgrow [e])
  let b := 1+2/r
  have pb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have z := zero_lt_one.trans_le pb
  have bb : 2 ≤ b*r := by
    rw [show b = _ from rfl, add_mul, one_mul, div_mul_cancel₀ _ pr.ne']; karith [pr]
  obtain ⟨C, k, v⟩ := fast b pb (by unfold b; kgrow [e])
  obtain ⟨A, u⟩ := kbound_one_iff.mp (show 2*C / K.real h ≲ₖ 1 by kgrow [k, a])
  obtain ⟨n, j⟩ := pow_unbounded_of_one_lt (max A 1) (by norm_num : (1 : ℝ) < 2)
  have q : 0 < n := Nat.pos_of_ne_zero fun i => by
    rw [i, pow_zero] at j; exact j.not_ge (le_max_right ..)
  obtain ⟨f, g, s⟩ := v n
  have k' := obstruction p l (by omega) g fun y m => (le_div_iff₀' (pow_pos z n)).mpr (s y m)
  have ub : (2 : K)^n ≤ 2*C / K.real h := by
    rw [pow_mul, ← mul_div_assoc, le_div_iff₀' (by positivity), ← mul_assoc, ← mul_pow] at k'
    exact (pow_le_pow_left₀ zero_le_two bb n).trans ((le_div_iff₀ ah).mpr k')
  have lt := K.real_strictMono ((le_max_left ..).trans_lt j)
  rw [map_pow, map_ofNat] at lt
  exact lt.not_ge (ub.trans (le_of_abs_le u))

end Hammer

/-! ## Exclusion of any interval of zeros -/

def shiftCost (a : Spoke) (s : K) := a.E + offset + K.log s

/-- Diagonal entry for the radial source. -/
def bat (a : Spoke) (s t : K) := splash s t false a.state a.state

theorem bat_eq (a : Spoke) (s t : K) :
    bat a s t = curve a s t - ↑(shiftCost a s) := by
  rw [bat, splash_false, a.unit, KC.smul_def, mul_one]
  rfl

theorem curve_scale (a : Spoke) (e : Wheel) {c : K} (p : 0 < c) :
    curve a (c*e.s) (c*e.t) = curve a e.s e.t + ↑(K.log c) := by
  unfold curve raw
  rw [avgTrap_rescale ground_tuned.soft ground_tuned.soft a.soft e.left e.right p.ne',
    ground_tuned.unit, one_smul, kip2_add_right, kip2_real_right, a.unit, KC.smul_def, mul_one]

def hyp (s t : ℝ) := Real.sqrt (s^2+t^2)

section
variable {s t : ℝ}

omit [Zoom] [Truss] in
theorem hyp_pos (p : 0 < s) (t) : 0 < hyp s t := by unfold hyp; positivity

omit [Zoom] [Truss] in
theorem hyp_sq (s t) : hyp s t ^ 2 = s^2+t^2 := Real.sq_sqrt (by positivity)

omit [Truss] in
theorem positive (p : 0 < s) : 0 < K.real s := by simpa using K.real_strictMono p

omit [Truss] in
theorem size_real (p : 0 < s) : Size (K.real s) :=
  ⟨positive p, by kgrow [p]⟩

def wheel (p : 0 < s) (q : 0 < t) : Wheel where
  s := K.real (s/hyp s t)
  t := K.real (t/hyp s t)
  eq := by
    rw [← map_pow, ← map_pow, ← map_add, div_pow, div_pow, ← add_div, hyp_sq,
      div_self (by positivity), map_one]
  left := (positive (div_pos p (hyp_pos p _))).ne'
  right := (positive (div_pos q (hyp_pos p _))).ne'

theorem bat_wheel (p : 0 < s) (q : 0 < t) (a : Spoke) :
    bat a (K.real s) (K.real t) =
      (curve a (wheel p q).s (wheel p q).t - ↑(shiftCost a (K.real s))) +
        ↑(K.real (Real.log (s^2+t^2) / 2)) := by
  have h := curve_scale a (wheel p q) (positive (hyp_pos p t))
  simp only [wheel, ← map_mul, mul_div_cancel₀ _ (hyp_pos p t).ne',
    K.log_real] at h
  rw [hyp, Real.log_sqrt (show 0 ≤ s^2+t^2 by positivity)] at h
  rw [bat_eq, h, add_sub_right_comm]; rfl

end

open Hammer

omit [Truss] in
theorem interval_size {a b : K} (p : Size a) (l : Size b) :
    ∀ x ∈ Set.Icc a b, Size x :=
  fun _ h => ⟨p.pos.trans_le h.1, by kgrow [p.pos, h.1, h.2, p.unit, l.unit]⟩

omit [Truss] in
theorem wheel_box {s l r : ℝ} (p : 0 < s) (u : 0 < l) :
    ∃ S : Set K, CompactZ S ∧ (∀ x ∈ S, Size x) ∧
      ∀ t ∈ Set.Icc l r, ∀ q : 0 < t, (wheel p q).s ∈ S ∧ (wheel p q).t ∈ S := by
  refine ⟨_, compact_interval _ _, interval_size
    (size_real (div_pos (lt_min p u) (hyp_pos p r))) (size_real zero_lt_one),
    fun t m q => ?_⟩
  have a : hyp s t ≤ hyp s r := Real.sqrt_le_sqrt
    (add_le_add_right (pow_le_pow_left₀ q.le m.2 2) _)
  have h {x : ℝ} (g : min s l ≤ x) (k : x^2 ≤ s^2+t^2) :=
    And.intro (K.real_strictMono.monotone (div_le_div₀ ((lt_min p u).le.trans g) g (hyp_pos p t) a))
      (K.real_strictMono.monotone ((div_le_one (hyp_pos p t)).mpr (Real.le_sqrt_of_sq_le k)))
  exact ⟨h (min_le_left ..) (le_add_of_nonneg_right (sq_nonneg _)),
    h ((min_le_right ..).trans m.1) (le_add_of_nonneg_left (sq_nonneg _))⟩

omit [Truss] in
theorem through_s {s : ℝ} (p : 0 < s) (f : Wheel → KC)
    (g : Plink (fun e => e.s^2) (fun e => e.t^2) 1 n f)
    (a : Func) (l : Laurent 1 a) (y : ℝ → ℝ)
    (h : ∀ t (q : 0 < t), a (y t) = ↑((wheel p q).s^2)) :
    ∃ F, Laurent n F ∧ ∀ t (q : 0 < t), F (y t) = f (wheel p q) := by
  induction g with
  | @term i j m c =>
    refine ⟨_, (((l.pow i).times (((Plink.const 1).sub l).pow j)).mono m).scale c,
      fun t q => ?_⟩
    beta_reduce
    rw [h t q, Pi.one_apply, mul_one, ← KC.ofK_one, ← KC.ofK_sub,
      show 1- _ = (wheel p q).t^2 from (eq_sub_iff_add_eq'.mpr (wheel p q).eq).symm,
      KC.smul_def, KC.ofK_mul, mul_comm c]
    simp only [KC.ofK_pow]
  | add _ _ g k =>
    obtain ⟨_, b, u⟩ := g
    obtain ⟨_, d, v⟩ := k
    exact ⟨_, b.add d, fun t q => congrArg₂ _ (u t q) (v t q)⟩

def jump (s r t : ℝ) := Real.log (s^2+t^2) - Real.log (r^2+t^2)

section
variable {s r : ℝ} (p : 0 < s) (i : 0 < r)
include p i

omit [Zoom] [Truss] in
theorem jump_log (t) : jump s r t = Real.log ((s^2+t^2)/(r^2+t^2)) :=
  (Real.log_div (by positivity) (by positivity)).symm

omit [Truss] in
theorem wheel_left (j : s^2 ≠ r^2) :
    ∃ a, Laurent 1 a ∧ ∀ t (q : 0 < t), a (jump s r t) = ↑((wheel p q).s^2) := by
  refine ⟨_, ((Plink.const 1).sub Plink.right).smul (K.real (s^2/(s^2-r^2))),
    fun t q => ?_⟩
  simp only [wheel]
  rw [← KC.ofK_one, ← KC.ofK_sub, E, ← map_one K.real, ← map_sub,
    KC.smul_def, ← KC.ofK_mul, ← map_mul, ← map_pow, jump_log p i, Real.exp_neg,
    Real.exp_log (by positivity), inv_div, div_pow, hyp_sq]
  have g : 1 - (r^2+t^2)/(s^2+t^2) = (s^2-r^2)/(s^2+t^2) := by
    rw [one_sub_div (by positivity), add_sub_add_right_eq_sub]
  rw [g, ← mul_div_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr j)]

theorem bat_approximation (j : s^2 ≠ r^2)
    (a : Spoke) {b : K} (v : 1 ≤ b) (w : b ≲ₖ 1) {l : ℝ} (u : 0 < l) (z : ℝ) :
    ∃ C, C ≲ₖ 1 ∧ ∀ n, ∃ f, Laurent (8*n) f ∧ ∀ t ∈ Set.Icc l z,
      b^n * (bat a (K.real s) (K.real t) -
        (f (jump s r t) + ↑(K.real (Real.log (s^2+t^2)/2)))).abs ≤ C := by
  obtain ⟨S, c, h, k⟩ := wheel_box (r := z) p u
  obtain ⟨C, d, g⟩ := approximate a v w c h
  obtain ⟨L, A, e⟩ := wheel_left p i j
  refine ⟨C, d, fun n => ?_⟩
  obtain ⟨f, N, m⟩ := through_s p _ (approximation_poly a n) _ A _ e
  refine ⟨_, N.sub (Plink.const (shiftCost a (K.real s))), fun t y => ?_⟩
  have q := u.trans_le y.1
  rw [bat_wheel p q, add_sub_add_right_eq_sub, m t q, sub_sub_sub_cancel_right]
  exact g _ _ (k _ y q).1 (k _ y q).2

omit [Zoom] [Truss] in
theorem span_jump (j : r^2 < s^2) {l z} (u : 0 < l) (w : l < z) :
    ∃ x h : ℝ, 0 < h ∧ h ≤ 1 ∧
      Set.Icc x (x+3*h) ⊆ jump s r '' Set.Icc l z := by
  have a : jump s r z < jump s r l := by
    rw [jump_log p i, jump_log p i]
    apply Real.log_lt_log (by positivity)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have f : l^2 < z^2 := by gcongr
    karith [mul_pos (sub_pos.mpr j) (sub_pos.mpr f)]
  have c : Continuous (jump s r) := by unfold jump; fun_prop (disch := (intro x; positivity))
  let h := (jump s r l - jump s r z)/3
  refine ⟨jump s r z, min h 1, lt_min (div_pos (sub_pos.mpr a) (by norm_num)) zero_lt_one,
    min_le_right .., Set.Subset.trans (Set.Icc_subset_Icc le_rfl ?_)
      (intermediate_value_Icc' w.le c.continuousOn)⟩
  have := min_le_left h 1
  unfold h at *
  karith [this]

end

omit [Truss] in
theorem Laurent_reflect {f} (p : Laurent n f) : Laurent n (fun x => f (-x)) :=
  p.comp _ Plink.right (Plink.left.congr fun _ => by simp only [neg_neg])

omit [Truss] in
theorem errors {b A B : K} {a c f g : KC}
    (q : 0 ≤ b) (l : b ≲ₖ 1)
    (h : (a-c).abs ≺ₖ 1)
    (u : b * (a-f).abs ≤ A) (v : b * (c-g).abs ≤ B) :
    b * ((2 : K) • (f-g)).abs ≤ 2 * (A+1+B) := by
  have d : b * (a-c).abs ≤ 1 := by
    have g : b * (a-c).abs ≺ₖ 1 := by kgrow [l, h]
    simpa only [abs_one] using (le_abs_self _).trans g.lt.le
  rw [Point.abs_smul, abs_of_pos zero_lt_two, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [← sub_add_sub_cancel f c g]
  refine (mul_le_mul_of_nonneg_left (KC.abs_add_le ..) q).trans ?_
  rw [mul_add]
  refine add_le_add ?_ v
  rw [← sub_add_sub_cancel f a c]
  refine (mul_le_mul_of_nonneg_left (KC.abs_add_le ..) q).trans ?_
  rw [← neg_sub a f, KC.abs_neg, mul_add]
  exact add_le_add u d

def goodSet (a d : Spoke) (s r : ℝ) : Set ℝ :=
  {t | 0 < t ∧ 1 ≲ₖ (bat a (K.real s) (K.real t) - bat d (K.real r) (K.real t)).abs}

theorem find (a d : Spoke) {s r : ℝ} (i : 0 < r) (j : r < s)
    {l z : ℝ} (u : 0 < l) (w : l < z) :
    ∃ t ∈ Set.Icc l z, t ∈ goodSet a d s r := by
  by_contra! bad
  have p := i.trans j
  have q : r^2 < s^2 := by gcongr
  obtain ⟨x, h, pos, k, cover⟩ := span_jump p i q u w
  refine no_fast (x := x) pos k fun b m L => ?_
  obtain ⟨A, la, fa⟩ := bat_approximation p i q.ne' a m L u z
  obtain ⟨B, lb, fb⟩ := bat_approximation i p q.ne d m L u z
  refine ⟨2*(A+1+B), by otame [la, lb], fun n => ?_⟩
  obtain ⟨f, F, e⟩ := fa n
  obtain ⟨g, G, c⟩ := fb n
  refine ⟨_, (F.sub (Laurent_reflect G)).smul 2, fun y hy => ?_⟩
  obtain ⟨t, v, rfl⟩ := cover hy
  have E := errors (pow_nonneg (zero_le_one.trans m) n) (by kgrow [L])
    (fun h => bad t v ⟨u.trans_le v.1, h⟩) (e t v) (c t v)
  rw [add_sub_add_comm, smul_add, ← KC.ofK_sub, ← map_sub, ← sub_div,
    map_div₀, map_ofNat, KC.smul_def _ (KC.ofK _), ← KC.ofK_mul, mul_div_cancel₀ _ two_ne_zero] at E
  rw [show -jump s r t = jump r s t from neg_sub .., add_comm]
  exact E

/-! ## Openness -/

theorem bat_lifts (a : Spoke) {s : K} (p : Size s) {S : Set K} (h : ∀ t ∈ S, Size t) :
    LiftsOn (bat a s) S := by
  rw [show bat a s = _ from funext (bat_eq a s)]
  have g := ground_tuned.regular.band
  have v := ClearOn.const (s := S) a.regular.band
  exact (v.ip ((ClearOn.const g).avg_trap (.const g) v (.const _) .id
    (fun _ _ => p.pos.ne') (fun _ m => (h _ m).pos.ne') le_rfl
    (fun _ m => price p (h _ m)))).sub (.const _)

theorem bat_lip (a : Spoke) {s t w : K} (p : Size s) (q : Size t) (r : Size w) :
    (bat a s t - bat a s w).abs ≲ₖ t-w := by
  have g := (seed_tuned false).regular
  rw [bat, bat, splash, splash, haze_ratio g.soft g.soft a.soft p.pos q.pos,
    haze_ratio g.soft g.soft a.soft p.pos r.pos]
  refine (haze_lip g g a.regular a.regular (p.div q) (p.div r)).trans ?_
  rw [div_sub_div _ _ q.pos.ne' r.pos.ne', mul_comm t s, ← mul_sub, ← neg_sub t w]
  kgrow [p.unit, q.unit, r.unit]

omit [Truss] in
theorem margin {x} (i : 0 ≤ x) (h : 1 ≲ₖ x) : ∃ r : ℝ, 0 < r ∧ K.real r ≤ x := by
  have p : 0 < x := by kgrow [i, h]
  obtain ⟨a, l⟩ := kbound_one_iff.mp (show x⁻¹ ≲ₖ 1 by kgrow [h])
  have t := inv_pos.mpr p
  have j := le_of_abs_le l
  have g : 0 < a := K.real_strictMono.lt_iff_lt.mp (by rw [map_zero]; exact t.trans_le j)
  exact ⟨a⁻¹, inv_pos.mpr g, by rw [map_inv₀]; simpa using one_div_le_one_div_of_le t j⟩

theorem goodOpen (a d : Spoke) {s r} (ps : 0 < s) (pr : 0 < r) :
    IsOpen (goodSet a d s r) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro t ⟨p, g⟩
  obtain ⟨l, i, j⟩ := exists_between p
  obtain ⟨u, k⟩ := exists_gt t
  let S := Set.Icc (K.real l) (K.real u)
  have mem {x} (h : x ∈ Set.Icc l u) : K.real x ∈ S :=
    ⟨K.real_strictMono.monotone h.1, K.real_strictMono.monotone h.2⟩
  have size : ∀ x ∈ S, Size x := interval_size (size_real i) (size_real (p.trans k))
  let f x := bat a (K.real s) x - bat d (K.real r) x
  change 1 ≲ₖ (f (K.real t)).abs at g
  let dist x := (f x).abs + |K.real t - x|
  have lift : LiftsOn dist S := by
    simp only [dist, f, ← knorm_kc]
    exact ((bat_lifts a (size_real ps) size).sub
      (bat_lifts d (size_real pr) size)).knorm.add (.abs (.sub (.const _) .id))
  obtain ⟨x, m, b⟩ := (compact_interval ..).exists_isMinOn ⟨_, mem ⟨j.le, k.le⟩⟩ lift
  have lip : (f (K.real t)-f x).abs ≲ₖ K.real t - x := by
    rw [show f = _ from rfl, sub_sub_sub_comm]
    kgrow [bat_lip a (size_real ps) (size_real p) (size _ m),
      bat_lip d (size_real pr) (size_real p) (size _ m)]
  obtain ⟨e, pe, q⟩ := margin (x := dist x)
    (add_nonneg (KC.abs_nonneg _) (abs_nonneg _))
    (by unfold dist; kgrow [lip, g])
  apply Filter.mem_of_superset (Filter.inter_mem (Icc_mem_nhds j k)
    (show Set.Icc (t-e/2) (t+e/2) ∈ _ from
      Icc_mem_nhds (by karith [pe]) (by karith [pe])))
  rintro y ⟨hy, y1, y2⟩
  have h := q.trans (b (mem hy))
  unfold dist at h
  have k1 := K.real_strictMono.monotone y1
  have k2 := K.real_strictMono.monotone y2
  simp only [map_sub, map_add, map_div₀, map_ofNat] at k1 k2
  have z : |K.real t - K.real y| ≤ K.real e / 2 :=
    abs_le.mpr ⟨by karith [k2], by karith [k1]⟩
  have v : K.real e / 2 ≤ (f (K.real y)).abs := by karith [h, z]
  exact ⟨i.trans_le hy.1,
    show 1 ≲ₖ (f (K.real y)).abs by kgrow [v, size_real pe |>.unit, positive pe]⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Tunes.Echo
