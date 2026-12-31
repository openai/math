module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Words
import OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Semidirect
import OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Clearing.Positive

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords

open BCH

/-! ### Exponential actions -/

variable {L B : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]
  [Group B]

lemma orbit (D : LNDer L) : OrbitFinite (D.act 1) := by
  intro x
  obtain ⟨k, hk⟩ := D.nil x
  let s := (fun i : ℕ => (D.op ^ i) x) '' ↑(Finset.range k)
  refine ⟨Submodule.span ℚ s, Module.Finite.span_of_finite _ (Finset.finite_toSet _ |>.image _), fun n => ?_⟩
  rw [show (D.act 1)^[n] x = D.act n x by
    induction n with
    | zero => rw [Nat.cast_zero, D.act_zero]; rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_comm, D.act_add]]
  rw [(D.fin _).eq (pow_zero_scaled _ hk), cut_scale]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))

namespace Engine

variable {i : G L →* B} (E : Engine i)

/-- Operator preserves loops, and exponentials at some nonzero
time and its negative preserve positive loops up to padding. -/
def Backed (D : Module.End ℚ L) :=
  ∃ A : Module.End ℚ E.K, (∀ x, (A x : L) = D x) ∧ Clearing.PaddedFlow E.P A

lemma stable (D : LNDer L) {g} (h : Acts i g (D.act 1)) (hg : g ∈ E.sat) :
    ∀ x ∈ E.K, D.op x ∈ E.K :=
  fun _ hx => D.fin_one.invariant (M := E.K.toSubmodule) (fun _ => E.invariant h hg) hx

lemma backed (D : LNDer L) {g} (h : Acts i g (D.act 1)) (hg : g ∈ E.sat) :
    E.Backed D.op := by
  obtain ⟨n, hn, hp⟩ := E.signed_power h hg (orbit D)
  have powers (m : ℕ) : Acts i (g ^ m) (D.act m) := by
    induction m with
    | zero => intro x; rw [pow_zero, one_mul, mul_one, Nat.cast_zero, D.act_zero]
    | succ m ih => intro x; rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, Nat.cast_succ, D.act_add, mul_assoc]
  obtain ⟨f, hf, a, b⟩ := E.padded_pair (powers n) hp
  let A : Module.End ℚ E.K := D.op.restrict (E.stable D h hg)
  refine ⟨A, fun _ => rfl, n, Nat.cast_ne_zero.mpr hn.ne', f, a, b,
    (D.fin n).pull E.K.incl.toLinearMap Subtype.val_injective (fun _ => rfl) hf,
    (D.fin (-n)).pull E.K.incl.toLinearMap Subtype.val_injective (fun _ => rfl) ?_⟩
  intro x
  change (f.symm x : L) = D.act _ ↑x
  rw [D.act_neg]
  conv => rhs; rw [← f.apply_symm_apply x, hf, LieEquiv.symm_apply_apply]

end Engine

lemma Acts.slide {i : G L →* B} {g f} (h : Acts i g f) (z : G L) :
    g * i z = i (map f.toLieHom z) * g := h z.log

/-! ### The logarithm of a shear -/

/-- Infinitesimal action and geometric one-parameter group. -/
structure Ray (L : Type*) [LieRing L] [LieAlgebra ℚ L] (B : Type*) [Group B] where
  D : LNDer L
  lift : ℚ → B
  add : ∀ s t, lift (s + t) = lift s * lift t

namespace Ray

variable (R : Ray L B) (H : Ambient L B)

def base (t : ℚ) := H.nom (R.lift t) (R.D.act t)

lemma base_add (s t : ℚ) : R.base H (s + t) = R.base H s * R.base H t := by
  rw [base, base, base, R.add, H.mul_nom]
  exact congrArg _ (LieEquiv.ext fun _ => R.D.act_add ..)

lemma base_zero : R.base H 0 = 1 :=
  mul_left_cancel (by rw [← R.base_add, zero_add, mul_one])

lemma base_acts (t) : Acts H.error (R.base H t) (R.D.act t) :=
  H.acts _ _

/-- Exponential of the corrected logarithm (t, x). -/
def move (t : ℚ) (x : L) := H.error (R.D.res t x) * R.base H t

lemma acts (t x) : Acts H.error (R.move H t x) ((R.D.tilt t x).act 1) := by
  intro y
  rw [move, mul_assoc, R.base_acts, R.D.tilt_act, exp_Ad, map_mul, map_mul,
    map_inv, mul_assoc, inv_mul_cancel_left, mul_assoc]

lemma move_add (s t : ℚ) (x : L) :
    R.move H (s + t) ((s + t) • x) = R.move H s (s • x) * R.move H t (t • x) := by
  have h := R.D.res_add s t 1 x
  rw [mul_one, mul_one, mul_one] at h
  unfold move
  rw [h, map_mul, R.base_add, mul_assoc, ← mul_assoc _ (R.base H s),
    ← (R.base_acts H s).slide, mul_assoc (R.base H s), mul_assoc]

lemma move_nat (x : L) (n : ℕ) :
    R.move H n ((n : ℚ) • x) = R.move H 1 x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_smul, move, LNDer.res_apply_zero,
      map_one, R.base_zero, one_mul]
  | succ n ih => rw [Nat.cast_succ, R.move_add, ih, one_smul, pow_succ]

/-- Can take logarithm in an invariant subalgebra. -/
lemma factor (K : LieSubalgebra ℚ L) (stable : ∀ y ∈ K, R.D.op y ∈ K)
    {a b : G L} (ha : a.log ∈ K) (hb : b.log ∈ K) :
    ∃ x ∈ K, R.move H 1 x = H.error a * R.base H 1 * H.error b := by
  obtain ⟨x, hx⟩ := (R.D.res 1).surjective (a * map (R.D.act 1).toLieHom b)
  refine ⟨x, ?_, ?_⟩
  · have h := R.D.res_coset 1 0 x K (by
      rw [LNDer.tilt_op, map_zero, one_smul, add_zero]
      exact stable)
    rw [hx, LNDer.res_apply_zero, inv_one, mul_one, sub_zero] at h
    exact h.mp (log_mul_mem K ha (R.D.fin_one.app_mem (M := K.toSubmodule) stable hb))
  · rw [move, hx, map_mul, mul_assoc, ← (R.base_acts H 1).slide, mul_assoc]

lemma covariant (b : B) (f : L ≃ₗ⁅ℚ⁆ L) (q : ℚ)
    (hb : b * R.lift 1 = R.lift q * b) (hf : ∀ x, f (R.D.op x) = q • R.D.op (f x))
    (x : L) :
    H.nom b f * R.move H 1 x = R.move H q (f x) * H.nom b f := by
  have equiv : (R.D.act 1).trans f = f.trans (R.D.act q) :=
    LieEquiv.ext fun y => by
      have h := R.D.map_act R.D f.toLieHom.toLinearMap q hf 1 y
      rw [one_mul] at h
      exact h
  unfold move base
  rw [← mul_assoc, (H.acts b f).slide, R.D.map_res _ _ q hf, one_mul, mul_assoc,
    H.mul_nom, hb, equiv, mul_assoc, H.mul_nom]
  rfl

variable (E : Engine H.error) {t : ℚ} {x : L}

/-- The space of saturated lifts of a shear is an affine space
for K in logarithmic coordinates. -/
lemma coset (hx : R.move H t x ∈ E.sat) (y : L) :
    R.move H t y ∈ E.sat ↔ y - x ∈ E.K := by
  rw [← E.sat.mul_mem_cancel_right (E.sat.inv_mem hx),
    ← R.D.res_coset t x y E.K (E.stable _ (R.acts H t x) hx), E.mem_K_iff,
    exp_log, map_mul, map_inv, move, move, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

lemma compare (hx : R.move H 1 x ∈ E.sat)
    (b : B) (f : L ≃ₗ⁅ℚ⁆ L) (hg : H.nom b f ∈ E.sat)
    (q : ℚ) (hq : ∃ n : ℕ, q = n)
    (hb : b * R.lift 1 = R.lift q * b)
    (hf : ∀ y, f (R.D.op y) = q • R.D.op (f y)) :
    f x - q • x ∈ E.K := by
  have p : R.move H q (q • x) ∈ E.sat := by
    obtain ⟨n, rfl⟩ := hq
    rw [R.move_nat]
    exact E.sat.pow_mem hx n
  rw [← R.coset H E p, ← E.sat.mul_mem_cancel_right hg, ← R.covariant H b f q hb hf]
  exact E.sat.mul_mem hg hx

end Ray

/-! ### Cubic and translation -/

variable {R : Type*} [CommRing R] [Poisson R] [Algebra ℚ R]
  {c : Seed R} {d h : ℕ} [NeZero d]

open PolyHam Seed
open Finsupp (single)

local notation "ax0" => (Sum.inr 0 : Axis d)

namespace Engine
variable {N : Whole c d h} {H : Ambient N.L (Lift d ℝ)} (E : Engine H.error)

/-- The corrected coefficient `z` of a degree-k shear. -/
def Correct (k : ℕ) (z : R) :=
  z - 1 ∈ c.A 0 1 ∧ E.Backed (N.ad (nmono c.s (single ax0 k) z))

end Engine

inductive Kind
  | one
  | three

namespace Kind
variable (r : Kind)

def deg : Kind → ℕ
  | .one => 1
  | .three => 3

lemma deg_ne : r.deg ≠ 0 := by cases r <;> exact Nat.succ_ne_zero _

def letter : Kind → Bool → Letter d
  | .one => .trans
  | .three => .cube

def shape : Kind → Shape d
  | .one => .lin ax0
  | .three => .cubic ax0

lemma shape_letter (neg) : (r.letter neg : Letter d).shape = r.shape := by cases r <;> rfl

omit [NeZero d] in
lemma letter_ne (neg) : (r.letter neg : Letter d) ≠ .small := by cases r <;> nofun

def sign (b : Bool) : ℚ := if b then -1 else 1

def time (t : ℚ) := (r.deg : ℚ) * t

omit [NeZero d] in
lemma letter_time (b) : (r.letter b : Letter d).nominal = r.time (sign b) := by
  cases r <;> cases b <;> simp [letter, Letter.nominal, sign, time, deg]

local notation "m" => single ax0 r.deg

omit [Poisson R] in
lemma letter_nom (b) :
    nominal c (r.letter b : Letter d) = sign b • nmono c.s m 1 := by
  have idx : (r.shape : Shape d).index = m := by cases r <;> rfl
  have mul : (r.shape : Shape d).coeff * r.time (sign b) = sign b := by
    cases r <;> norm_num [shape, Shape.coeff, time, deg, ← mul_assoc]
  rw [nominal, shape_letter, Letter.time_zero, letter_time, Shape.ham, idx,
    Algebra.algebraMap_eq_smul_one, smul_smul, mul, nmono_smul]

def lift (t : ℚ) : Lift d ℝ :=
  r.shape.lift (algebraMap ℚ ℝ (r.time t))

lemma lift_add (s t) : (r.lift (s + t) : Lift d ℝ) = r.lift s * r.lift t := by
  rw [lift, time, mul_add, map_add, Shape.lift_add]
  rfl

lemma lift_cov (g : Sp d ℝ) (u : ℚ)
    (hg : ∀ z, g⁻¹ z ax0 = algebraMap ℚ ℝ u * z ax0) :
    Lift.linear g * r.lift 1 = r.lift (u ^ r.deg) * Lift.linear g := by
  have hd : (r.shape : Shape d).degree = r.deg := by cases r <;> rfl
  have ds : (r.shape : Shape d).drivers = {ax0} := by cases r <;> rfl
  have h := (r.shape : Shape d).lift_conj (A := g⁻¹) (a := algebraMap ℚ ℝ u)
    (by rw [ds]; intro x hx; rw [Finset.mem_singleton.mp hx]; exact hg)
    (algebraMap ℚ ℝ (r.time 1))
  rw [map_inv, inv_inv, hd, ← map_pow, ← map_mul, time, mul_one,
    mul_inv_eq_iff_eq_mul] at h
  rw [lift, time, mul_one]
  exact h

variable (N : Whole c d h)

def ray : Ray N.L (Lift d ℝ) where
  D := {
    op := N.ad (nmono c.s m 1)
    deriv := N.ad_deriv (nmono_mem_W _ one_mem_A)
    nil := N.ad_nil _ _
  }
  lift := r.lift
  add := r.lift_add

variable {N} (H : Ambient N.L (Lift d ℝ))

lemma valid (b) : H.Valid (r.letter b) ((r.ray N).base H (sign b)) := by
  refine ⟨(r.ray N).D.act (sign b), ?_, ?_⟩
  · rw [strict, shape_letter, Letter.time_zero, letter_time]
    rfl
  · rw [letter_nom, ← neg_smul, ← LNDer.act_neg]
    exact N.transports_act (nmono_mem_W _ one_mem_A) ((r.ray N).D.fin _)

variable (N) in
def strong : LieSubalgebra ℚ N.L where
  __ := (c.W d 0 1).map N.proj
  lie_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, W_anti (Nat.le_succ _) (pb_mem_W hx hy), N.bracket (weak hx) (weak hy)⟩

variable (N) in
lemma stable : ∀ y ∈ strong N, (r.ray N).D.op y ∈ strong N := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, pb_mem_W (nmono_mem_W m one_mem_A) hx,
    (N.ad_proj (nmono_mem_W m one_mem_A) (weak hx)).symm⟩

/-- Get a lift from the actual letter. -/
lemma first (I : Input c d) {F : PolyHam d R} (hF : F ∈ c.W d 0 1) :
    ∃ p ∈ c.W d 0 1, (r.ray N).move H 1 (N.proj p) ∈ (H.words I F).sat := by
  have pos := H.letter I F (r.valid H false) (r.valid H true) (by
    rw [← Ray.base_add, show sign false + sign true = 0 from add_neg_cancel 1, Ray.base_zero])
  rw [small, ite_eq_right (r.letter_ne _), H.err_zero, one_mul] at pos
  let a := exp (N.proj F)
  let b := exp (N.proj (I.err (r.letter false))) * a⁻¹
  have ha : a.log ∈ strong N := ⟨_, hF, rfl⟩
  have hb : b.log ∈ strong N :=
    log_mul_mem _ ⟨_, I.err_mem _, rfl⟩ ((strong N).neg_mem ha)
  obtain ⟨_, ⟨p, hp, rfl⟩, e⟩ := (r.ray N).factor H _ (r.stable N) ha hb
  refine ⟨p, hp, (H.words I F).sat_of ?_⟩
  unfold b at e
  rw [e, map_mul, map_inv, ← mul_assoc, mul_assoc (H.error a)]
  exact pos

variable (E : Engine H.error)
  (s : E.Straight) {p : PolyHam d R} (hp : p ∈ c.W d 1 1)
  (hx : (r.ray N).move H 1 (N.proj p) ∈ E.sat)

include s hp hx

lemma compare (g : Sp d ℚ) (u : ℚ)
    (nat : ∃ n : ℕ, u ^ r.deg = n)
    (hg : g ∈ linearGp d)
    (pushes : push g (nmono c.s m 1) = (u ^ r.deg) • nmono c.s m 1)
    (real : ∀ z, (realSp g)⁻¹ z ax0 = algebraMap ℚ ℝ u * z ax0) :
    push g p - (u ^ r.deg) • p ∈ E.loops := by
  rw [E.mem_loops, map_sub, ← N.sp_proj g hp, map_smul]
  exact ⟨(c.W d 1 1).sub_mem (push_W g hp) ((c.W d 1 1).smul_mem _ hp),
    (r.ray N).compare H E hx _ (N.sp g) (s g hg) _ nat (r.lift_cov _ _ real)
      (N.sp_ad (nmono_mem_W m one_mem_A) pushes)⟩

lemma scale :
    push (Sp.squeeze 0 ratTwo) p - (ratTwo.val ^ r.deg) • p ∈ E.loops := by
  apply r.compare H E s hp hx
  · exact ⟨2 ^ r.deg, by rw [Nat.cast_pow, Nat.cast_ofNat]; rfl⟩
  · exact linearGp_squeeze _
  · rw [nmono_def, push_squeeze_monomial, squeezeWt_p, zpow_natCast]
  · intro z
    rw [realSp, Sp.map_squeeze, ← Sp.squeeze_inv, Sp.squeeze_p, inv_inv]
    rfl

lemma fixes (a : Axis d) (ha : a.swap ≠ ax0) :
    push ((Root.long a).sp (1 / 2)) p - p ∈ E.loops := by
  suffices push ((Root.long a).sp (1 / 2)) p - ((1 : ℚ) ^ r.deg) • p ∈ E.loops by
    rwa [one_pow, one_smul] at this
  apply r.compare H E s hp hx
  · exact ⟨1, by rw [one_pow, Nat.cast_one]⟩
  · exact linearGp_half _
  · rw [one_pow, one_smul, nmono_def]
    apply long_fixed
    intro j hj
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    rintro rfl
    exact hj (Finsupp.single_eq_of_ne ha)
  · intro z
    rw [map_one, one_mul, realSp, Sp.map_sp, ← Root.sp_neg, Root.sp_apply,
      Root.shape, Shape.step, Shape.X, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, Axis.vec_apply, ite_eq_right ha.symm, smul_zero, smul_zero, add_zero]

/-- Thus we can choose the saturated logarithm of axis shape. -/
lemma isolate :
    (r.ray N).move H 1 (N.proj (nmono c.s m (ncoeff c.s m p))) ∈ E.sat := by
  rw [(r.ray N).coset H E hx, nmono_def, factor_ncoeff, ← map_sub]
  have h := (E.loops_split s).axis (show 1 < ratTwo.val by change (1 : ℚ) < 2; norm_num) r.deg
    (r.scale H E s hp hx)
    (fun a ha => ⟨1 / 2, by norm_num, r.fixes H E s hp hx a ha⟩)
  rw [← neg_sub, map_neg]
  exact E.K.neg_mem ((E.mem_loops).mp h).2

omit s hp hx

lemma correct {z : R} (hz : z ∈ c.A 0 1)
    (hm : (r.ray N).move H 1 (N.proj (nmono c.s m z)) ∈ E.sat) : E.Correct r.deg (1 + z) := by
  refine ⟨by rwa [add_sub_cancel_left], ?_⟩
  let q := nmono c.s m z
  have hq : q ∈ c.W d 1 1 := weak (nmono_mem_W m hz)
  have h₁ : nmono c.s m 1 ∈ c.W d 1 0 := nmono_mem_W m one_mem_A
  have eq : N.ad (nmono c.s m (1 + z)) = ((r.ray N).D.tilt 1 (N.proj q)).op := by
    rw [map_add, LNDer.tilt_op, one_smul]
    refine LinearMap.ext fun y => ?_
    obtain ⟨a, ha, rfl⟩ := N.surj y
    rw [N.ad_proj ((c.W d 1 0).add_mem h₁ (W_anti (Nat.zero_le _) hq)) ha,
      Poisson.add_pb, map_add, ← N.ad_proj h₁ ha, N.bracket hq ha, LinearMap.add_apply,
      LieAlgebra.ad_apply]
    rfl
  rw [eq]
  exact E.backed _ ((r.ray N).acts H 1 _) hm

end Kind

/-- Corrected translation and cubic, in the same straight frame. -/
theorem Ambient.correct {N : Whole c d h} (H : Ambient N.L (Lift d ℝ))
    (I : Input c d) {F : PolyHam d R} (hF : F ∈ c.W d 0 1)
    (s : (H.words I F).Straight) :
    (∃ a, (H.words I F).Correct 1 a) ∧ (∃ b, (H.words I F).Correct 3 b) := by
  suffices ∀ r : Kind, ∃ a, (H.words I F).Correct r.deg a from ⟨this .one, this .three⟩
  intro r
  obtain ⟨p, hp, hx⟩ := r.first H I hF
  exact ⟨_, r.correct H _ (ncoeff_mem hp (Finsupp.single_ne_zero.mpr r.deg_ne))
    (r.isolate H _ s (weak hp) hx)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords

/-!
## Proof of the word theorem
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords

open PolyHam Seed MvPolynomial
open Finsupp (single)
open BCH (exp)

universe u
variable {R : Type u} [CommRing R] [Poisson R] [Algebra ℚ R] {c : Seed R}
  {d : ℕ} {t : Trunc} {p : PolyHam d R}

/-! ### Clearing positive words -/

/-- A polynomial with a single monomial, of degree ≤ jet width,
vanishes in the jet cutoff only if it vanishes in the full cutoff. -/
lemma narrow {M} (w : t.width = some M) {m} (hm : Finsupp.degree m ≤ M)
    (hp : p ∈ zone (· = m)) (hd : p ∈ c.discard d t) :
    p ∈ c.W d 1 (t.h + 1) := by
  obtain ⟨b, hs⟩ := mem_space_iff.mp hd
  rw [map_zero, t.zero] at b
  refine mem_space_iff.mpr ⟨b, fun n hn => ?_⟩
  by_cases h : n = m
  · subst n
    have k := hs m hn
    rwa [t.atDeg_eq w hm] at k
  · rw [(ncoeff_eq_zero ..).mpr (hp n h)]
    exact Submodule.zero_mem _

lemma finite_map {V L K : Type*}
    [AddCommGroup V] [AddCommGroup L] [AddCommGroup K] [Module ℚ V] [Module ℚ L] [Module ℚ K]
    [Module.Finite ℚ L] (S : Submodule ℚ V)
    (f : V →ₗ[ℚ] L) (g : V →ₗ[ℚ] K) (h : ∀ x ∈ S, f x = 0 → g x = 0) :
    Module.Finite ℚ (S.map g) := by
  let e := (g.domRestrict S).codRestrict (S.map g) fun x => ⟨_, x.2, rfl⟩
  have surj : Function.Surjective e := by rintro ⟨_, y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨b, hb⟩ := e.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  refine Module.Finite.of_injective ((f.domRestrict S).comp b) ((injective_iff_map_eq_zero _).mpr ?_)
  intro x hx
  have hbx : e (b x) = x := LinearMap.congr_fun hb x
  exact hbx.symm.trans (Subtype.ext (h _ (b x).2 hx))

lemma tail {M} (w : t.width = some M) (hp : p ∈ c.W d 1 1)
    (ht : p ∈ Clearing.high (t.h + M)) :
    p - C (p.coeff 0) ∈ c.discard d t := by
  refine normal_mem_space (fun m => ?_)
  by_cases hm : m = 0
  · rw [hm, ncoeff_def, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_C, ite_eq_left rfl,
    sub_self, mul_zero]
    exact Submodule.zero_mem _
  rw [map_sub, ncoeff_C, ite_eq_right (Ne.symm hm), sub_zero]
  by_cases z : p.coeff m = 0
  · rw [(ncoeff_eq_zero ..).mpr z]
    exact Submodule.zero_mem _
  have hi := (mem_zone.mp ht m z).resolve_left (mt (Finsupp.degree_eq_zero_iff m).mp hm)
  rw [t.atDeg_high w hi.le]
  exact ncoeff_mem hp hm

lemma coeff_pow {a : R} (ha : a ∈ c.A 1 1) (n : ℕ) : a ^ n ∈ c.A 1 n := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_A
  | succ n ih => rw [pow_succ]; exact mul_mem_A ih ha

lemma nilmono {m : Index d} (hm : m ≠ 0) {y} (hy : monomial m y ∈ c.W d 1 1)
    {a : R} (ha : a ∈ c.A 1 1) (n) :
    monomial m (a ^ n * y) ∈ c.W d 1 (n + 1) := by
  have h := nmono_mem_W m (mul_mem_A (coeff_pow ha n) (ncoeff_mem hy hm))
  rwa [nmono_def, mul_left_comm, factor_ncoeff, coeff_monomial, ite_eq_left rfl] at h

variable {h : ℕ} {N : Whole c d h} {H : Ambient N.L (Lift d ℝ)}

namespace Engine
variable (E : Engine H.error)

/-- Projection on representatives. Values outside E.loops do not matter. -/
lemma project : ∃ f : PolyHam d R →ₗ[ℚ] E.K, ∀ p ∈ E.loops, (f p : N.L) = N.proj p := by
  obtain ⟨f, hf⟩ := E.K.toSubmodule.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  exact ⟨f.comp N.proj, fun p hp =>
    congrArg Subtype.val (LinearMap.congr_fun hf ⟨N.proj p, hp.2⟩)⟩

def q := E.project.choose

lemma q_proj (hp : p ∈ E.loops) : (E.q p : N.L) = N.proj p :=
  E.project.choose_spec p hp

lemma q_onto (x : E.K) : ∃ p ∈ E.loops, E.q p = x := by
  obtain ⟨p, hp, hx⟩ := N.surj x
  have he : p ∈ E.loops := E.mem_loops.mpr ⟨hp, hx.symm ▸ x.property⟩
  exact ⟨p, he, Subtype.ext ((E.q_proj he).trans hx)⟩

lemma q_lie {p r} (hp : p ∈ E.loops) (hr : r ∈ E.loops) :
    E.q (pb p r) = ⁅E.q p, E.q r⁆ := by
  apply Subtype.ext
  change _ = ⁅(E.q p : N.L), (E.q r : N.L)⁆
  rw [E.q_proj (E.loops_bracket hp hr), N.bracket hp.1 hr.1, E.q_proj hp, E.q_proj hr]

lemma q_zero (hp : p ∈ c.W d 1 (h + 1)) : E.q p = 0 := by
  have he : p ∈ E.loops := E.mem_loops.mpr
    ⟨W_anti (Nat.succ_pos _) hp, (N.high_zero hp).symm ▸ E.K.zero_mem⟩
  exact Subtype.ext ((E.q_proj he).trans (N.high_zero hp))

lemma finite (m : Index d) : Module.Finite ℚ (Clearing.cell E.loops E.q m) := by
  obtain ⟨J⟩ := (inferInstance : Nonempty (Cut c d ⟨h, some m.degree⟩))
  have := J.finiteDimensional rfl
  exact finite_map _ J.proj E.q (fun p hp e =>
    E.q_zero (narrow rfl le_rfl hp.2 ((J.zero_iff hp.1.1).mp e)))

lemma available (s : E.Straight) {g} (hg : H.linear g ∈ E.group) :
    Clearing.Available E.loops E.q E.P g := by
  obtain ⟨f, hf, a, b⟩ := E.padded_pair (H.acts_linear g) hg
  refine ⟨f, ?_, a, b⟩
  intro p hp
  apply Subtype.ext
  rw [E.q_proj ((E.loops_split s).push_mem g hp), hf, E.q_proj hp, N.sp_proj g hp.1]

lemma root (s : E.Straight) (r : Root d) :
    ∃ t : ℚ, t ≠ 0 ∧ Clearing.Available E.loops E.q E.P (r.sp t) := by
  obtain ⟨n, hn, e⟩ := E.linear_power s (linearGp_half r)
  have pow (k : ℕ) : (r.sp (1 / 2 : ℚ)) ^ k = r.sp (k * (1 / 2 : ℚ)) := by
    induction k with
    | zero => rw [pow_zero, Nat.cast_zero, zero_mul, r.sp_zero]
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, r.sp_add]
  rw [← map_pow, pow] at e
  exact ⟨_, mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (by norm_num), E.available s e⟩

variable [NeZero d]

lemma squeeze (s : E.Straight) :
    ∃ u : ℚˣ, 1 < (u : ℚ) ∧ Clearing.Available E.loops E.q E.P (Sp.squeeze 0 u) := by
  obtain ⟨n, hn, e⟩ := E.linear_power s (linearGp_squeeze 0)
  have pow (k : ℕ) : (Sp.squeeze (0 : Fin d) ratTwo) ^ k = Sp.squeeze 0 (ratTwo ^ k) := by
    induction k with
    | zero => rw [pow_zero, pow_zero, Sp.squeeze_one]
    | succ k ih => rw [pow_succ, ih, pow_succ, Sp.squeeze_mul]
  rw [← map_pow, pow] at e
  refine ⟨_, ?_, E.available s e⟩
  rw [Units.val_pow_eq_pow_val]
  exact one_lt_pow₀ (by change (1 : ℚ) < 2; norm_num) hn.ne'

-- Distinguished-axis monomial (normalized)
def ham (c : Seed R) (k : ℕ) (z : R) : PolyHam d R := nmono c.s (Clearing.axis k) z

def raw (c : Seed R) (k : ℕ) (z : R) : R := ↑(PolyHam.factor c.s k) * z

omit [Poisson R] [Algebra ℚ R] in
lemma raw_mul {i j k : ℕ} (eq : k + 2 = i + j) (a b : R) :
    raw c i a * raw c j b = raw c k (a * b) := by
  rw [raw, raw, mul_mul_mul_comm, factor_shift c.s i j k eq, raw]

omit [Poisson R] [Algebra ℚ R] in
lemma ham_eq (k) (z) : (ham c k z : PolyHam d R) = monomial (Clearing.axis k) (raw c k z) := by
  rw [ham, nmono_def, Clearing.axis_degree, raw]

variable {E} {k : ℕ} {z : R}

lemma Correct.close (e : E.Correct k z) : z - 1 ∈ c.A 1 1 :=
  A_mono (Nat.zero_le _) e.1

lemma Correct.mem (e : E.Correct k z) : z ∈ c.A 1 0 :=
  (Submodule.sub_mem_iff_left _ one_mem_A).mp (A_anti (Nat.zero_le _) e.close)

lemma Correct.normal (e : E.Correct k z) (p) (hp : p ∈ E.loops) :
    pb (ham c k z) p ∈ E.loops := by
  have m : ham c k z ∈ c.W d 1 0 := nmono_mem_W _ e.mem
  rw [E.mem_loops, ← N.ad_proj m hp.1]
  obtain ⟨A, hA, -⟩ := e.2
  exact ⟨pb_mem_W m hp.1, (hA ⟨_, hp.2⟩) ▸ (A ⟨_, hp.2⟩).property⟩

lemma Correct.acts (e : E.Correct k z) :
    ∃ A, Clearing.Acts E.loops E.q (monomial (Clearing.axis k) (raw c k z)) A ∧
      Clearing.PaddedFlow E.P A := by
  obtain ⟨A, hA, a⟩ := e.2
  rw [← ham_eq]
  refine ⟨A, ⟨e.normal, ?_⟩, a⟩
  intro p hp
  apply Subtype.ext
  rw [hA, E.q_proj hp, E.q_proj (e.normal _ hp)]
  exact (N.ad_proj (nmono_mem_W _ e.mem) hp.1).symm

variable {x : R} (s : E.Straight) (tr : E.Correct 1 x) (cu : E.Correct 3 z)

include tr cu

lemma product : raw c 1 x * raw c 3 z - 1 ∈ c.A 1 1 := by
  rw [raw_mul (show 2 + 2 = 1 + 3 from rfl), raw, factor_two, Units.val_one, one_mul]
  have m := mul_mem_A tr.mem cu.close
  rw [mul_sub, mul_one, zero_add] at m
  exact sub_add_sub_cancel (x * z) x (1 : R) ▸ (c.A 1 1).add_mem m tr.close

include s

lemma clears (n : ℕ) : Clears E.P ((E.loops ⊓ Clearing.high n).map E.q) :=
  Clearing.Setup.clears {
    S := E.loops
    q := E.q
    P := E.P
    b := raw c 1 x
    c := raw c 3 z
    onto := E.q_onto
    bracket := E.loops_bracket
    lie := E.q_lie
    split := E.loops_split s
    full := E.full
    finite := E.finite
    root := E.root s
    squeeze := E.squeeze s
    translation := tr.acts.imp fun _ => And.left
    cubic := cu.acts
    nil := fun _ hm _ hy => ⟨h, E.q_zero (nilmono hm hy.1 (product tr cu) h)⟩
  } n

end Engine

theorem Engine.clearing [NeZero d] {N : Whole c d t.h} {H : Ambient N.L (Lift d ℝ)}
    (E : Engine H.error) (s : E.Straight) {x z} (tr : E.Correct 1 x) (cu : E.Correct 3 z)
    {M} (w : t.width = some M) : Engine.Clear t E := by
  intro S hs hS
  obtain ⟨g, ⟨p, ⟨hp, hi⟩, eq⟩, ha⟩ := E.clear (clears s tr cu (t.h + M)) hs hS
  have he : H.err p = E.inc g := by
    rw [Ambient.err, ← E.q_proj hp, eq, ← E.inc_exp, BCH.exp_log]
  exact ⟨_, (E.loops_split s).part hp 0, p, tail w hp.1 hi, by rw [he]; exact ha⟩

/-! ### Pulses for one axis -/

/-- Choose finitely many vectors from a family, preserving spanning
at finitely many levels. -/
lemma select {L : Type*} [AddCommGroup L] [Module ℚ L] [Module.Finite ℚ L]
    {A I : Type*} [Finite I] (S : Set A) (f : A → L) (F : I → Set L) :
    ∃ (n : ℕ) (p : Fin n → A), (∀ j, p j ∈ S) ∧
      ∀ i, Submodule.span ℚ (f '' S ∩ F i) ≤
        Submodule.span ℚ (Set.range (f ∘ p) ∩ F i) := by
  choose s hs eq using fun i => (Submodule.fg_span_iff_fg_span_finset_subset
    (R := ℚ) (f '' S ∩ F i)).mp (IsNoetherian.noetherian _)
  let X := ⋃ i, (s i : Set L)
  let := (Set.finite_iUnion (fun i => (s i).finite_toSet)).fintype
  choose p hp e using show ∀ x : X, ∃ a ∈ S, f a = x from by
    rintro ⟨x, hx⟩
    obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
    exact (hs i hx).1
  let b := Fintype.equivFin X
  refine ⟨_, p ∘ b.symm, fun _ => hp _, fun i => ?_⟩
  rw [eq]
  apply Submodule.span_mono
  intro x hx
  let y : X := ⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩⟩
  exact ⟨⟨b y, by rw [Function.comp_apply, Function.comp_apply, b.symm_apply_apply, e]⟩,
    (hs i hx).2⟩

lemma proj_part (J : Cut c d t) {i}
    (hp : p ∈ c.W d 1 1) (hf : J.proj p ∈ J.F i) (m : Index d) :
    J.proj (nmono c.s m (ncoeff c.s m p)) ∈ J.F i := by
  obtain ⟨r, hr, h₁, e⟩ := J.F_surj hf
  have z := J.zero (split_discard.npart c.s ((J.eq_iff h₁ hp).mp e) m)
  rw [map_sub, map_sub, map_sub, sub_eq_zero] at z
  rw [← z]
  exact J.proj_mem (split_W.npart c.s hr m)

def line (a : Axis d) : Submodule ℚ (PolyHam d R) :=
  zone (fun m => ∃ k, 0 < k ∧ m = single a k)

omit [Poisson R] in
lemma in_line (s : Rˣ) (a : Axis d) {k} (hk : 0 < k) (x : R) :
    nmono s (single a k) x ∈ line a := by rw [nmono_def]; exact z_monomial ⟨k, hk, rfl⟩ _

lemma line_pb {a : Axis d} {r : PolyHam d R}
    (hp : p ∈ line a) (hr : r ∈ line a) : pb p r ∈ line a := by
  rw [as_sum_nmono 1 p, as_sum_nmono 1 r, Poisson.sum_pb]
  refine (line a).sum_mem fun m hm => ?_
  rw [Poisson.pb_sum]
  refine (line a).sum_mem fun n hn => ?_
  obtain ⟨k, hk, rfl⟩ := mem_zone.mp hp m (mem_support_iff.mp hm)
  obtain ⟨l, -, rfl⟩ := mem_zone.mp hr n (mem_support_iff.mp hn)
  apply pb_nmono_mem
  · rw [← Finsupp.single_add]
    exact in_line _ _ (Nat.add_pos_left hk _) _
  · intro i j e hi hj
    have : i ≠ j := by rcases e with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> nofun
    by_cases h : i = a
    · subst i; exact (hj (Finsupp.single_eq_of_ne this.symm)).elim
    exact (hi (Finsupp.single_eq_of_ne h)).elim

lemma line_C {a : Axis d} (hp : p ∈ line a) (z : R) :
    pb (C z) p ∈ line a := by
  rw [as_sum_nmono 1 p, Poisson.pb_sum]
  refine (line a).sum_mem fun m hm => ?_
  obtain ⟨k, hk, rfl⟩ := mem_zone.mp hp m (mem_support_iff.mp hm)
  rw [pb_C_nmono]
  exact in_line _ _ hk _

namespace Engine
variable (E : Engine H.error) (J : Cut c d t) (a : Axis d)

/-- Image after jet cutoff of loops supported in positive degrees on one axis. -/
def V := (E.loops ⊓ line a).map J.proj

lemma bracket {x y} (hx : x ∈ E.V J a) (hy : y ∈ E.V J a) :
    ⁅x, y⁆ ∈ E.V J a :=
  let ⟨_, ⟨hp, mp⟩, e⟩ := hx
  let ⟨_, ⟨hr, mr⟩, f⟩ := hy
  ⟨_, ⟨E.loops_bracket hp hr, line_pb mp mr⟩, by rw [J.bracket hp.1 hr.1, e, f]⟩

lemma drift {D} (hd : C D ∈ E.loops) {x} (hx : x ∈ E.V J a) :
    ⁅J.proj (C D), x⁆ ∈ E.V J a :=
  let ⟨_, ⟨hp, mp⟩, e⟩ := hx
  ⟨_, ⟨E.loops_bracket hd hp, line_C mp _⟩, by rw [J.bracket hd.1 hp.1, e]⟩

def pulses : Set (Pulse R) := {P | 0 < P.degree ∧ P.coeff ∈ c.A 1 1 ∧
  H.err (P.ham c.s a) ∈ E.group}

def vec (P : Pulse R) := J.proj (P.ham c.s a)

lemma vec_mem {P} (hP : P ∈ E.pulses a) :
    vec J a P ∈ E.V J a :=
  ⟨_, ⟨E.mem_loops.mpr ⟨nmono_mem_W _ hP.2.1, E.mem_K hP.2.2⟩, in_line _ _ hP.1 _⟩, rfl⟩

lemma span_all (s : E.Straight) (i) : E.V J a ⊓ J.F i ≤
    Submodule.span ℚ (vec J a '' E.pulses a ∩ J.F i) := by
  rintro _ ⟨⟨p, ⟨hp, mp⟩, rfl⟩, hf⟩
  rw [as_sum_nmono c.s p, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  obtain ⟨k, hk, rfl⟩ := mem_zone.mp mp m (mem_support_iff.mp hm)
  have hu := (E.loops_split s).npart c.s hp (single a k)
  obtain ⟨n, hn, pow⟩ := (E.loop_power _).mp hu.2
  let P : Pulse R := ⟨k, (n : ℚ) • ncoeff c.s (single a k) p⟩
  have eq : P.ham c.s a = (n : ℚ) • nmono c.s (single a k) (ncoeff c.s (single a k) p) :=
    nmono_smul ..
  have hP : P ∈ E.pulses a := by
    refine ⟨hk, (c.A 1 1).smul_mem _
      (ncoeff_mem hp.1 (Finsupp.single_ne_zero.mpr hk.ne')), ?_⟩
    rwa [eq, Ambient.err, map_smul, Nat.cast_smul_eq_nsmul, BCH.exp_nsmul, map_pow]
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ) |>.mpr hn.ne')).mp
    (Submodule.subset_span ⟨⟨P, hP, by rw [vec, eq, map_smul]⟩,
      (J.F i).smul_mem _ (proj_part J hp.1 hf _)⟩)

lemma choose_pulses (s : E.Straight) [Module.Finite ℚ J.L] :
    ∃ (n : ℕ) (f : Fin n → Pulse R), (∀ j, f j ∈ E.pulses a) ∧
      Submodule.span ℚ (Set.range (vec J a ∘ f)) = E.V J a ∧
      ∀ i, E.V J a ⊓ J.F i ≤
        Submodule.span ℚ (Set.range (vec J a ∘ f) ∩ J.F i) := by
  obtain ⟨n, f, hf, k⟩ := select (E.pulses a) (vec J a) (fun i : Fin (t.h + 1) => J.F i)
  have all i : E.V J a ⊓ J.F i ≤
      Submodule.span ℚ (Set.range (vec J a ∘ f) ∩ J.F i) := by
    rcases lt_or_ge i (t.h + 1) with lt | le
    · exact (E.span_all J a s i).trans (k ⟨i, lt⟩)
    exact inf_le_right.trans ((J.F_anti le).trans (J.F_high.le.trans bot_le))
  refine ⟨n, f, hf, le_antisymm (Submodule.span_le.mpr ?_) ?_, all⟩
  · rintro _ ⟨i, rfl⟩
    exact E.vec_mem J a (hf i)
  · have h := all 1
    rw [J.F_one, inf_top_eq] at h
    exact h.trans (Submodule.span_mono Set.inter_subset_left)

/-! ### Mobility -/

variable [NeZero d]

def Slot (k : ℕ) (z : R) := ham c k z ∈ E.loops

variable (s : E.Straight)
include s

lemma slot_coeff (hp : p ∈ E.loops) : E.Slot 1 (ncoeff c.s (single a 1) p) :=
  (E.loops_split s).nmove ((E.loops_split s).npart c.s hp (single a 1))
    (by rw [Clearing.axis_degree, Finsupp.degree_single])

lemma slot_V {k} (hk : 0 < k) {z} (h : E.Slot k z) :
    J.proj (nmono c.s (single a k) z) ∈ E.V J a :=
  ⟨_, ⟨(E.loops_split s).nmove h (by rw [Clearing.axis_degree, Finsupp.degree_single]),
    in_line _ _ hk _⟩, rfl⟩

/-- The shear normalizer moves between degrees via the offset
bracket. Normalized version; see Algebra.Layer for the main work. -/
lemma slot_move {u v} {x y}
    (n : ∀ p ∈ E.loops, pb (ham c (u + 1) x) p ∈ E.loops) (h : E.Slot (v + 1) y) :
    E.Slot (u + v) (x * y) := by
  rw [ham_eq] at n
  rw [Slot, ham_eq] at h ⊢
  rw [← raw_mul (show u + v + 2 = u + 1 + (v + 1) by omega)]
  exact Clearing.move (E.loops_split s) n h

variable {z : R} (cu : E.Correct 3 z)

include cu

lemma slot_quad {y} (h : E.Slot 1 y) : E.Slot 2 (z * y) :=
  E.slot_move s (u := 2) cu.normal h

lemma slot_lin {y} (h : E.Slot 1 y) (j : ℕ) : E.Slot 1 (y * (z * y) ^ j) := by
  induction j with
  | zero => rwa [pow_zero, mul_one]
  | succ j ih =>
    rw [pow_succ', mul_left_comm]
    exact E.slot_move s (u := 1) (fun _ => E.loops_bracket (E.slot_quad s cu h)) ih

lemma slot_cubic {y} (h : E.Slot 1 y) (j : ℕ) :
    E.Slot 3 (z ^ 2 * y * (z * y) ^ j) := by
  rw [sq, mul_assoc, mul_assoc]
  exact E.slot_move s (u := 2) cu.normal (E.slot_quad s cu (E.slot_lin s cu h j))

end Engine

/-! ### Assembly -/

variable [NeZero d]

open Engine

lemma Ambient.signals (H : Ambient N.L (Lift d ℝ)) (I : Input c d)
    (ht : 0 < h) {F} (hF : F ∈ c.W d 0 1) (s : (H.words I F).Straight) :
    ∃ W : Axis d → R,
      (∀ a, W a - ncoeff c.s (single a 1) (I.err .blank) ∈ c.A 0 2) ∧
      (∀ a, (H.words I F).Slot 1 (W a)) ∧
      ∃ y, y - c.eta ∈ c.A 0 1 ∧ (H.words I F).Slot 1 y := by
  obtain ⟨p, hp, e⟩ := H.blank I ht hF
  obtain ⟨q, hq, g⟩ := H.small_letter I ht hF
  have ne (a : Axis d) : (single a 1 : Index d) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  refine ⟨_, ?_, fun a => slot_coeff _ a s hp, _, ?_, slot_coeff _ (.inr 0) s hq⟩
  · intro a
    rw [← map_sub]
    exact ncoeff_mem e (ne _)
  · have k := ncoeff_mem g (ne (.inr 0))
    rwa [map_sub, ncoeff_nmono, ite_eq_left rfl] at k

lemma table_exists {N : Whole c d t.h} (H : Ambient N.L (Lift d ℝ))
    (I : Input c d) (J : Cut c d t) (ht : 0 < t.h)
    {M} (w : t.width = some M) :
    ∃ T : Table d R, T.Valid I J := by
  obtain ⟨F, hF, s⟩ := H.frame_exists I ht
  let E := H.words I F
  obtain ⟨⟨_, tr⟩, ⟨z, cu⟩⟩ := H.correct I hF s
  obtain ⟨W, wBound, hW, y, yBound, hy⟩ := H.signals I ht hF s
  have := J.finiteDimensional w
  choose size pulse hp span adapted using fun a => E.choose_pulses J a s
  let T : Table d R := ⟨F, 0, W, y, z, 0, 0, size, pulse⟩
  obtain ⟨D, length, k, hd, words⟩ := Bank.fill H I T s (E.clearing s tr cu w) ht
    (weak hF) (fun a i => (hp a i).2)
  exact ⟨{ T with D, length, k }, {
    bounds := {
      frame := hF
      D := hd.1
      W := wBound
      F := yBound
      d3 := cu.1
      degree := fun a i => (hp a i).1
      coeff := fun a i => (hp a i).2.1
    }
    words := words
    generates := fun a => ⟨E.V J a, {
      bracket := E.bracket J a
      drift := E.drift J a hd
      span := span a
      adapted := adapted a
      quad := fun b => E.slot_V J a s (by decide) (E.slot_quad s cu (hW b))
      linear := fun j => E.slot_V J a s (by decide) (E.slot_lin s cu hy j)
      cubic := fun j => E.slot_V J a s (by decide) (E.slot_cubic s cu hy j)
    }⟩
  }⟩

public theorem contract : Contract.{u} := by
  intro R _ _ _ d _ c t I J _ ht hj
  obtain ⟨_, w⟩ := Option.ne_none_iff_exists'.mp hj
  obtain ⟨N⟩ := (inferInstance : Nonempty (Whole c d t.h))
  obtain ⟨H⟩ := (inferInstance : Nonempty (Ambient N.L (Lift d ℝ)))
  exact table_exists H I J ht w

end OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords
