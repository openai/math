module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadL2
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcAsymptotic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Algebra of regular fields modulo negligible fields

We work on a spacetime torus. `Q K` is a differential algebra over the
asymptotic field of scalars at scale `K`. It has a separating family of
evaluations (`eval`) at internal points, and another separating family
of linear forms, Fourier coefficients (`cf`) at internal frequencies.
This lets us do all operator algebra (including microlocalizations by
exclusions of frequencies of negligible strength) as well as the
estimates themselves directly on `Q`.

Main API, in namespace `Q`:
* `Rep`: that an internal function represents a field
* `L` (resp. `U`): the L² norm (resp. uniform norm) has an indicated power bound
* `Sp`: that a Fourier coefficient does not vanish
* `dv`: partial derivatives; `proj`: Fourier projection
* `Fq`: external spectral constraints

A typical dictionary: `h : Rep f z` includes regularity (`h.reg`) and
says that the values `f x` represent the evaluations of `z` (`h.eval`).
Then `h.l` allows converting between L² prices of `f` and of `z`;
`h.dv` gives the `Rep` for differentiated fields; etc.
To obtain such `h`, use `z.r` (for the chosen representative `z.rep`)
or `rep_mk` (with `z` taken to be `mk K f`).

See Rad.Spectrum, Rad.L2 for the underlying estimates on
regular fields modulo negligible fields. Internal to the radiative solver.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad

set_option autoImplicit false

open Scale Torus
open scoped ComplexConjugate

private def qsub (K : Scale) : Subalgebra (K.A ℂ) ((ℋ (X 4)) → K.A ℂ) where
  carrier := {z | ∃ f : ℋ (X 4 → ℂ), K.RegT f ∧ ∀ x : ℋ (X 4), z x = K.asc (f x)}
  add_mem' := by
    rintro _ _ ⟨f, hf, hf'⟩ ⟨g, hg, hg'⟩
    refine ⟨f+g, hf.add hg, fun x => ?_⟩
    rw [Pi.add_apply, hf', hg']
    exact (asc_add (hf.val x) (hg.val x)).symm
  mul_mem' := by
    rintro _ _ ⟨f, hf, hf'⟩ ⟨g, hg, hg'⟩
    refine ⟨f*g, hf.mul hg, fun x => ?_⟩
    rw [Pi.mul_apply, hf', hg']
    exact (asc_mul (hf.val x) (hg.val x)).symm
  algebraMap_mem' c :=
    ⟨fun _ => c.rep, RegT.const c.rep_modt, fun _ => c.asc_rep.symm⟩

/-- Regular fields modulo negligible fields, as an algebra over asymptotic
complex scalars. -/
def Q (K : Scale) := ↥(qsub K)

namespace Q
open scoped Price

variable {K : Scale} {z w : Q K} {f g : ℋ (X 4 → ℂ)}
variable {a b : ℝ} {k : ℋ (Z 4)}

-- Nonexposed instances: no need to rewrap via `inferInstanceAs`.

@[no_expose] instance : CommRing (Q K) :=
  (inferInstance : CommRing ↥(qsub K))

@[no_expose] instance : Algebra (K.A ℂ) (Q K) :=
  (inferInstance : Algebra (K.A ℂ) ↥(qsub K))

/-- Evaluation at an internal point. -/
def eval (x : ℋ (X 4)) : Q K →ₐ[K.A ℂ] K.A ℂ :=
  (Pi.evalAlgHom (K.A ℂ) _ @x).comp (qsub K).val

lemma ext (h : ∀ x : ℋ (X 4), eval x z = eval x w) : z = w :=
  Subtype.ext (funext h)

/-- Constant field. -/
def qc : K.A ℂ →+* Q K := algebraMap _ _

@[simp] lemma eval_qc (x : ℋ (X 4)) (c : K.A ℂ) : eval x (qc c) = c :=
  (eval x).commutes c

lemma smul_eq (c : K.A ℂ) (z : Q K) : c • z = qc c * z :=
  Algebra.smul_def _ _

/-- The regular field `f` represents `z`. -/
@[expose] def Rep (f : ℋ (X 4 → ℂ)) (z : Q K) : Prop :=
  K.RegT f ∧ ∀ x : ℋ (X 4), Q.eval x z = K.asc (f x)

lemma Rep.reg (hz : Rep f z) : K.RegT f := hz.1

lemma Rep.eval (hz : Rep f z) (x : ℋ (X 4)) : Q.eval x z = K.asc (f x) :=
  hz.2 x

lemma exists_rep (z : Q K) : ∃ f : ℋ (X 4 → ℂ), Rep f z :=
  let ⟨f, hf, hf'⟩ := z.property
  ⟨f, hf, hf'⟩

/-- Chosen representative. -/
def rep (z : Q K) : ℋ (X 4 → ℂ) := (exists_rep z).choose

lemma r (z : Q K) : Rep z.rep z :=
  (exists_rep z).choose_spec

/-- Class of a regular field (or zero if unregulated). -/
def mk (K : Scale) (f : ℋ (X 4 → ℂ)) : Q K :=
  open Classical in
  if hf : K.RegT f then ⟨fun x => K.asc (f x), f, hf, fun _ => rfl⟩ else 0

lemma rep_mk (hf : K.RegT f) : Rep f (mk K f) := by
  erw [mk, dite_eq_left hf]
  exact ⟨hf, fun _ => rfl⟩

namespace Rep

lemma eq (hz : Rep f z) (hw : Rep f w) : z = w :=
  ext fun x => (hz.eval x).trans (hw.eval x).symm

lemma mk_eq (hz : Rep f z) : mk K f = z :=
  (rep_mk hz.reg).eq hz

lemma val (hz : Rep f z) (x : ℋ (X 4)) : K.Modt (f x) :=
  hz.reg.val x

lemma eval_zero (hz : Rep f z) (x : ℋ (X 4)) :
    Q.eval x z = 0 ↔ K.Negl (f x) := by
  rw [hz.eval, asc_eq_zero (hz.val x)]

lemma zero_iff (hz : Rep f z) : z = 0 ↔ K.VanishT f := by
  constructor
  · intro h x; rw [← hz.eval_zero, h, map_zero]
  · intro h; exact ext fun x => by rw [map_zero, hz.eval_zero]; exact h x

lemma congr (hz : Rep f z) (h : Ev (f = g)) : Rep g z :=
  ⟨hz.reg.congr h, fun x => (hz.eval x).trans (asc_congr (by evt [h]; rw [h]))⟩

lemma const {c : ℋ ℂ} (h : K.Modt c) :
    Rep (fun _ => c) (qc (K.asc c)) :=
  ⟨RegT.const h, fun _ => eval_qc ..⟩

lemma qc (c : K.A ℂ) : Rep (fun _ => c.rep) (qc c) := by
  simpa only [A.asc_rep] using const c.rep_modt

lemma zero : Rep 0 (0 : Q K) := by
  change Rep (fun _ => 0) _
  simpa only [asc_zero, map_zero] using const (K.const_bd (0 : ℂ)).modt

lemma one : Rep 1 (1 : Q K) := by
  change Rep (fun _ => 1) _
  simpa only [asc_one, map_one] using const (K.const_bd (1 : ℂ)).modt

lemma add (hz : Rep f z) (hw : Rep g w) : Rep (f + g) (z + w) := by
  refine ⟨hz.reg.add hw.reg, fun x => ?_⟩
  rw [map_add, hz.eval, hw.eval]
  exact (asc_add (hz.val x) (hw.val x)).symm

lemma total {ι : Type*} [Fintype ι] {f : ℋ (ι → X 4 → ℂ)} {z : ι → Q K}
    (h : ∀ i, Rep (f i) (z i)) : Rep (∑ i, f i) (∑ i, z i) := by
  rw [← Finset.sum_fn]
  exact Finset.sum_hom_rel zero (fun i _ _ => (h i).add)

lemma neg (hz : Rep f z) : Rep (-f) (-z) := by
  refine ⟨hz.reg.neg, fun x => ?_⟩
  rw [map_neg, hz.eval]
  exact (asc_neg (hz.val x)).symm

lemma sub (hz : Rep f z) (hw : Rep g w) : Rep (f - g) (z - w) := by
  simp only [sub_eq_add_neg]; exact hz.add hw.neg

lemma eq_iff (hz : Rep f z) (hw : Rep g w) :
    z = w ↔ K.VanishT (f - g) :=
  sub_eq_zero.symm.trans (hz.sub hw).zero_iff

lemma mul (hz : Rep f z) (hw : Rep g w) : Rep (f*g) (z*w) := by
  refine ⟨hz.reg.mul hw.reg, fun x => ?_⟩
  rw [map_mul, hz.eval, hw.eval]
  exact (asc_mul (hz.val x) (hw.val x)).symm

lemma smul (hz : Rep f z) {c : ℋ ℂ} (hc : K.Modt c) :
    Rep (c • f) (K.asc c • z) := by
  rw [smul_eq]
  exact (const hc).mul hz

lemma smul_rep (hz : Rep f z) (c : K.A ℂ) : Rep (c.rep • f) (c • z) := by
  simpa only [A.asc_rep] using hz.smul c.rep_modt

end Rep

private def conjugate (z : Q K) : Q K :=
  mk K (fun x => conj (z.rep x))

private lemma conjugate_eval (z : Q K) (x : ℋ (X 4)) :
    eval x (conjugate z) = A.conj (eval x z) := by
  rw [conjugate, (rep_mk z.r.reg.conj).eval, z.r.eval, asc_conj (z.r.val x)]

/-- Complex conjugation. -/
def bar : Q K →+* Q K where
  toFun := conjugate
  map_one' := ext fun x => by rw [conjugate_eval, map_one, map_one]
  map_zero' := ext fun x => by rw [conjugate_eval, map_zero, map_zero]
  map_add' _ _ := ext fun _ => by simp only [conjugate_eval, map_add]
  map_mul' _ _ := ext fun _ => by simp only [conjugate_eval, map_mul]

@[simp] lemma eval_bar (z : Q K) (x : ℋ (X 4)) :
    eval x (bar z) = A.conj (eval x z) :=
  conjugate_eval ..

lemma Rep.bar (hz : Rep f z) : Rep (fun x => conj (f x)) (bar z) := by
  refine ⟨hz.reg.conj, fun x => ?_⟩
  rw [eval_bar, hz.eval, asc_conj (hz.val x)]

lemma Rep.bar_eq {f : ℋ (X 4 → ℝ)} (hz : Rep (cx f) z) : Q.bar z = z :=
  (hz.bar.congr (g := cx f) (by evt []; funext; exact Complex.conj_ofReal _)).eq hz

@[simp] lemma bar_bar (z : Q K) : bar (bar z) = z :=
  ext fun x => by rw [eval_bar, eval_bar, A.conj_conj]

@[simp] lemma bar_qc (c : K.A ℂ) : bar (qc c) = qc (A.conj c) :=
  ext fun x => by rw [eval_bar, eval_qc, eval_qc]

@[simp] lemma bar_smul (c : K.A ℂ) (z : Q K) :
    bar (c • z) = A.conj c • bar z := by
  rw [smul_eq, map_mul, bar_qc, smul_eq]

/-! ## Scalar conventions -/

/-- Complex asymptotic scalar from a real parameter. As with `asc`, default
zero if the input is not moderate. -/
def ar (K : Scale) (t : ℋ ℝ) : K.A ℂ := A.ofReal (K.asc t)

/-- Unit imaginary. -/
def ii (K : Scale) : K.A ℂ := A.const Complex.I

/-- Power scalar. -/
def pw (K : Scale) (a : ℝ) : K.A ℂ := ar K (K.val ^ a)

section

variable {t v : ℋ ℝ}

lemma ar_congr (h : Ev (t = v)) : ar K t = ar K v := by
  rw [ar, ar, asc_congr h]

lemma ar_eq (ht : K.Modt t) : ar K t = K.asc (Complex.ofReal t) :=
  (asc_ofReal ht).symm

lemma ar_bd_iff (ht : K.Modt t) : A.Bd a (ar K t) ↔ K.Bd a t := by
  rw [ar, A.bd_ofReal, asc_bd ht]

lemma ar_bd (ht : K.Bd a t) : A.Bd a (ar K t) :=
  (ar_bd_iff ht.modt).mpr ht

lemma ar_mag (ht : K.Mag a t) : A.Mag a (ar K t) :=
  ⟨ar_bd ht.bd, A.lo_ofReal.mpr ((asc_lo ht.bd.modt).mpr ht.lo)⟩

@[simp] lemma conj_ar (t : ℋ ℝ) : A.conj (ar K t) = ar K t :=
  A.conj_ofReal _

@[simp] lemma ar_zero : ar K 0 = 0 := by
  rw [ar, asc_zero, map_zero]

@[simp] lemma ar_one : ar K 1 = 1 := by
  rw [ar, asc_one, map_one]

lemma ar_add (ht : K.Modt t) (hv : K.Modt v) :
    ar K (t + v) = ar K t + ar K v := by
  rw [ar, ar, ar, asc_add ht hv, map_add]

lemma ar_sub (ht : K.Modt t) (hv : K.Modt v) :
    ar K (t - v) = ar K t - ar K v := by
  rw [ar, ar, ar, asc_sub ht hv, map_sub]

lemma ar_mul (ht : K.Modt t) (hv : K.Modt v) :
    ar K (t * v) = ar K t * ar K v := by
  rw [ar, ar, ar, asc_mul ht hv, map_mul]

lemma ii_mag (K : Scale) : A.Mag 0 (ii K) :=
  A.Mag.const Complex.I_ne_zero

@[simp] lemma conj_ii (K : Scale) : A.conj (ii K) = -ii K := by
  rw [ii, A.conj_const, Complex.conj_I, map_neg]

@[simp] lemma ii_mul_ii (K : Scale) : ii K * ii K = -1 := by
  rw [ii, ← map_mul, Complex.I_mul_I, map_neg, map_one]

lemma modt_real (ht : K.Modt t) : K.Modt (Complex.ofReal t) := by
  obtain ⟨a, ha⟩ := ht
  exact ⟨a, ha.mono_left (by evt []; rw [Complex.norm_real])⟩

lemma ii_ar (ht : K.Modt t) : ii K * ar K t = K.asc (Complex.I * t) := by
  rw [ii, ar_eq ht, asc_mul (K.const_bd _).modt (modt_real ht), asc_const K Complex.I]

lemma pw_mag (K : Scale) (a : ℝ) : A.Mag a (pw K a) :=
  ar_mag (K.pow_mag a)

@[simp] lemma conj_pw (a : ℝ) : A.conj (pw K a) = pw K a := conj_ar _

lemma pw_add (a b : ℝ) : pw K (a+b) = pw K a * pw K b := by
  rw [pw, pw, pw, ← ar_mul (K.pow_mag _).bd.modt (K.pow_mag _).bd.modt]
  exact ar_congr (by evt []; exact Real.rpow_add K.pos _ _)

@[simp] lemma pw_zero : pw K 0 = 1 := by
  simp only [pw, Real.rpow_zero, ar_one]

@[simp] lemma pw_ne_zero (a : ℝ) : pw K a ≠ 0 := (pw_mag _ _).lo.ne_zero

lemma pw_neg (a : ℝ) : pw K (-a) = (pw K a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pw_add, neg_add_cancel, pw_zero])

end

abbrev half (K : Scale) : K.A ℂ := 1/2

lemma half_bd : A.Bd 0 (half K) := by
  simpa only [map_div₀, map_one, map_ofNat] using (A.Bd.const (K := K) (1/2 : ℂ))

@[simp] lemma conj_half : A.conj (half K) = half K := by
  simp only [half, map_div₀, map_one, map_ofNat]

lemma Rep.half (hz : Rep f z) :
    Rep ((1/2 : ℂ) • f) (half K • z) := by
  simpa only [asc_const, map_div₀, map_one, map_ofNat]
    using hz.smul (K.const_bd (1/2 : ℂ)).modt

/-! ### Real representatives -/

section

variable {f g : ℋ (X 4 → ℝ)} {x : ℋ (X 4)}

lemma Rep.real_bd_iff (h : Rep (cx f) z) (x : ℋ (X 4)) :
    A.Bd a (Q.eval x z) ↔ K.Bd a (f x) := by
  rw [h.eval, asc_bd (h.val x)]
  have e : Ev (‖cx f x‖ = ‖f x‖) := by evt []; exact Complex.norm_real _
  exact ⟨fun h => h.mono_left (by evt [e]; exact le_of_eq e.symm),
    fun h => h.mono_left (by evt [e]; exact le_of_eq e)⟩

lemma Rep.real_eq (hz : Rep (cx f) z) (hw : Rep (cx g) w) (h : Ev (f = g)) : z = w :=
  (hz.congr (by evt [h]; rw [h])).eq hw

lemma Rep.real_zero_at (hz : Rep (cx f) z) : Q.eval x z = 0 ↔ K.Negl (f x) := by
  rw [A.eq_zero]
  exact forall_congr' (fun _ => hz.real_bd_iff x)

lemma Rep.real_one_at (hz : Rep (cx f) z) (h : Ev (f x = 1)) : Q.eval x z = 1 := by
  rw [hz.eval]
  change K.asc (Complex.ofReal (f x)) = _
  rw [← asc_one]
  apply asc_congr
  evt [h]
  simp [h]

lemma Rep.real_add (h : Rep (cx f) z) (h' : Rep (cx g) w) :
    Rep (cx (fun x => f x + g x)) (z+w) :=
  (h.add h').congr (by evt []; funext x; exact (Complex.ofReal_add ..).symm)

lemma Rep.real_neg (h : Rep (cx f) z) : Rep (cx (fun x => -f x)) (-z) :=
  h.neg.congr (by evt []; funext x; exact (Complex.ofReal_neg ..).symm)

lemma Rep.real_sub (h : Rep (cx f) z) (h' : Rep (cx g) w) :
    Rep (cx (fun x => f x - g x)) (z-w) :=
  (h.sub h').congr (by evt []; funext x; exact (Complex.ofReal_sub ..).symm)

lemma Rep.real_mul (h : Rep (cx f) z) (h' : Rep (cx g) w) :
    Rep (cx (fun x => f x * g x)) (z*w) :=
  (h.mul h').congr (by evt []; funext x; exact (Complex.ofReal_mul ..).symm)

lemma Rep.real_total {ι : Type*} [Fintype ι] {f : ℋ (ι → X 4 → ℝ)} {z : ι → Q K}
    (h : ∀ i, Rep (cx (f i)) (z i)) :
    Rep (cx (fun x => ∑ i, f i x)) (∑ i, z i) :=
  (Rep.total (f := fun i => cx (f i)) h).congr (by
    evt []
    funext x
    simp [cx])

lemma Rep.real_const {t : ℋ ℝ} (ht : K.Modt t) :
    Rep (cx (fun _ => t)) (Q.qc (ar K t)) := by
  rw [ar_eq ht]
  exact Rep.const (modt_real ht)

lemma Rep.real_smul (h : Rep (cx f) z) {t : ℋ ℝ} (ht : K.Modt t) :
    Rep (cx (fun x => f x * t)) (ar K t • z) := by
  rw [smul_eq, mul_comm]
  exact h.real_mul (Rep.real_const ht)

lemma Rep.real_div2 (h : Rep (cx f) z) {t : ℋ ℝ} (ht : K.Mag a t) :
    Rep (cx (fun x => f x / (2*t))) ((ar K t)⁻¹ • (Q.half K • z)) := by
  have he : ar K (t⁻¹) = (ar K t)⁻¹ := by
    rw [ar, ar, asc_inv ht.bd.modt ht.lo.not_negl, map_inv₀]
  rw [← he]
  have hh : Rep (cx (fun x => f x / 2)) (Q.half K • z) :=
    h.half.congr (by evt []; funext x; simp [cx, div_eq_mul_inv, mul_comm])
  exact (hh.real_smul ht.inv.bd.modt).congr (by
    evt []
    funext x
    exact congrArg Complex.ofReal ((div_eq_mul_inv _ _).symm.trans (div_div ..)))

end

/-! ## Two sizes -/

/-- Uniform power bound. -/
@[expose] def U (a : ℝ) (z : Q K) : Prop :=
  ∀ x : ℋ (X 4), A.Bd a (eval x z)

/-- L² power bound. -/
def L (a : ℝ) (z : Q K) : Prop :=
  K.L2T a z.rep

lemma Rep.u (hz : Rep f z) : U a z ↔ K.SupT a f :=
  forall_congr' fun x => by rw [hz.eval, asc_bd (hz.val x)]

lemma Rep.l (hz : Rep f z) : L a z ↔ K.L2T a f :=
  ⟨fun h => L2T.transfer h z.r.reg hz.reg ((z.r.eq_iff hz).mp rfl),
   fun h => L2T.transfer h hz.reg z.r.reg ((hz.eq_iff z.r).mp rfl)⟩

lemma U.toL (h : U a z) : L a z := (z.r.u.mp h).l2

lemma exists_u (z : Q K) : ∃ a : ℝ, U a z := by
  obtain ⟨a, ha⟩ := z.r.reg.exists_sup
  exact ⟨a, z.r.u.mpr ha⟩

lemma exists_l (z : Q K) : ∃ a : ℝ, L a z :=
  (exists_u z).imp fun _ => U.toL

namespace U

lemma mono (hz : U a z) (hab : a ≤ b) : U b z := fun x => (hz x).mono hab

lemma qc {c : K.A ℂ} (hc : A.Bd a c) : U a (qc c) :=
  fun _ => by rwa [eval_qc]

lemma zero : U a (0 : Q K) :=
  fun _ => by rw [map_zero]; exact A.Bd.zero

lemma one : U 0 (1 : Q K) :=
  fun _ => by rw [map_one]; exact A.Mag.one.bd

lemma add (hz : U a z) (hw : U a w) : U a (z+w) :=
  fun x => by rw [map_add]; exact (hz x).add (hw x)

lemma neg (hz : U a z) : U a (-z) :=
  fun x => by rw [map_neg]; exact (hz x).neg

lemma sub (hz : U a z) (hw : U a w) : U a (z-w) := by
  rw [sub_eq_add_neg]; exact hz.add hw.neg

lemma mul (hz : U a z) (hw : U b w) : U (a+b) (z*w) :=
  fun x => by rw [map_mul]; exact (hz x).mul (hw x)

lemma bar (hz : U a z) : U a (bar z) :=
  fun x => by rw [eval_bar, A.bd_conj]; exact hz x

lemma mulL (hz : U a z) (hw : L b w) : L (a+b) (z*w) :=
  (z.r.mul w.r).l.mpr ((z.r.u.mp hz).mul_l2 hw w.r.reg)

end U

lemma U.smul {c : K.A ℂ} (hz : U b z) (hc : A.Bd a c) :
    U (a+b) (c • z) :=
  smul_eq c z ▸ (U.qc hc).mul hz

lemma U.mulL_free (hz : U 0 z) (hw : L a w) : L a (z*w) :=
  zero_add a ▸ hz.mulL hw

lemma U.mul_free (hz : U 0 z) (hw : U a w) : U a (z*w) :=
  zero_add a ▸ hz.mul hw

namespace L

lemma mono (hz : L a z) (hab : a ≤ b) : L b z := L2T.mono hz hab

lemma zero : L a (0 : Q K) := U.zero.toL

lemma add (hz : L a z) (hw : L a w) : L a (z + w) :=
  (z.r.add w.r).l.mpr (L2T.add hz hw z.r.reg w.r.reg)

lemma neg (hz : L a z) : L a (-z) := z.r.neg.l.mpr (L2T.neg hz)

lemma sub (hz : L a z) (hw : L a w) : L a (z-w) := by
  rw [sub_eq_add_neg]; exact hz.add hw.neg

lemma smul (hz : L b z) {c : K.A ℂ} (hc : A.Bd a c) : L (a+b) (c • z) := by
  rw [smul_eq]; exact (U.qc hc).mulL hz

lemma bar (hz : L a z) : L a (bar z) := z.r.bar.l.mpr (L2T.conj hz)

lemma total {ι : Type*} [Fintype ι] {z : ι → Q K}
    (h : ∀ i, L a (z i)) : L a (∑ i, z i) :=
  Finset.sum_induction _ (L a) (fun _ _ => add) zero (fun i _ => h i)

lemma eq_zero (h : ∀ a, L a z) : z = 0 :=
  z.r.zero_iff.mpr (z.r.reg.vanish_iff_l2.mpr h)

end L

/-- Exact L² exponent. -/
@[expose] def LM (a : ℝ) (z : Q K) : Prop :=
  ∀ b, L b z ↔ a ≤ b

lemma LM.l (h : LM a z) : L a z := (h a).mpr le_rfl

lemma LM.le (h : LM a z) (hz : L b z) : a ≤ b := (h b).mp hz

lemma LM.ne (h : LM a z) : z ≠ 0 := by
  rintro rfl
  obtain ⟨b, hb⟩ := exists_lt a
  exact hb.not_ge (h.le L.zero)

lemma Rep.lm (hz : Rep f z) : LM a z ↔ K.Mag a (n2t f) := by
  constructor
  · intro h
    refine ⟨hz.l.mp h.l, ?_⟩
    by_contra hn
    obtain ⟨b, hb, hl⟩ := not_lo_iff.mp hn
    exact hb.not_ge (h.le (hz.l.mpr hl))
  · intro h b
    rw [hz.l]
    exact ⟨h.lo.le, h.bd.mono⟩

lemma Rep.modt_n2t (hz : Rep f z) : K.Modt (n2t f) :=
  let ⟨_, h⟩ := exists_l z
  (hz.l.mp h).bd.modt

lemma lm_exists (hz : z ≠ 0) : ∃ a, LM a z := by
  rw [Ne, z.r.zero_iff, z.r.reg.vanish_iff_l2] at hz
  exact (z.r.modt_n2t.mag hz).imp fun _ => z.r.lm.mpr

lemma L.absorb (h : ∀ t, a < t → LM t z → False) : L a z := by
  by_cases hz : z = 0
  · rw [hz]; exact L.zero
  obtain ⟨t, ht⟩ := lm_exists hz
  exact ht.l.mono (le_of_not_gt (fun h' => h t h' ht))

lemma L.of_smul {c : K.A ℂ} (hc : A.Lo b c) (h : L a (c • z)) : L (a-b) z := by
  have h' := h.smul hc.inv
  rw [inv_smul_smul₀ hc.ne_zero] at h'
  exact h'.mono (by price)

lemma LM.smul {c : K.A ℂ} (hz : LM a z) (hc : A.Mag b c) : LM (b+a) (c • z) := by
  intro d
  refine ⟨fun h => ?_, (hz.l.smul hc.bd).mono⟩
  have := hz.le (h.of_smul hc.lo)
  price

/-! ## Fourier coefficients -/

private def cf0 (k : ℋ (Z 4)) (z : Q K) := K.asc (fc z.rep k)

private lemma cf_aux (hz : Rep f z) (k : ℋ (Z 4)) : cf0 k z = K.asc (fc f k) := by
  apply (asc_eq (z.r.reg.modt_fc _) (hz.reg.modt_fc _)).mpr
  have hv := (z.r.eq_iff hz).mp rfl
  have hn := (z.r.sub hz).reg.negl_iff_fc.mp hv k
  apply hn.congr
  evt [z.r.reg.int_fc, hz.reg.int_fc] with h₁ h₂
  exact congrFun (fc_sub h₁ h₂) _

/-- Fourier coefficient at an internal lattice frequency. -/
def cf (k : ℋ (Z 4)) : Q K →ₗ[K.A ℂ] K.A ℂ where
  toFun := cf0 k
  map_add' z w := by
    rw [cf_aux (z.r.add w.r)]
    refine (asc_congr ?_).trans (asc_add (z.r.reg.modt_fc _) (w.r.reg.modt_fc _))
    evt [z.r.reg.int_fc, w.r.reg.int_fc] with h₁ h₂
    exact congrFun (fc_add h₁ h₂) _
  map_smul' c z := by
    change _ = c * cf0 _ _
    rw [cf_aux (z.r.smul_rep c), cf_aux z.r]
    have h := asc_mul c.rep_modt (z.r.reg.modt_fc k)
    rw [A.asc_rep] at h
    rw [← h]
    apply asc_congr
    evt []
    exact congrFun (fc_const_mul _ _) _

lemma Rep.cf (hz : Rep f z) (k : ℋ (Z 4)) :
    cf k z = K.asc (fc f k) :=
  cf_aux hz k

lemma cf_congr {l : ℋ (Z 4)} (h : Ev (k = l)) (z : Q K) : cf k z = cf l z := by
  rw [z.r.cf, z.r.cf]
  exact asc_congr (by evt [h]; rw [h])

lemma cf_bar (k : ℋ (Z 4)) (z : Q K) :
    cf k (bar z) = A.conj (cf (-k) z) := by
  rw [z.r.bar.cf, z.r.cf, ← asc_conj (z.r.reg.modt_fc _)]
  exact asc_congr (by evt []; exact congrFun (fc_conj _) _)

lemma L.cf (h : L a z) (k : ℋ (Z 4)) : A.Bd a (cf k z) := by
  rw [z.r.cf]
  exact (L2T.fc h z.r.reg k).asc

/-- Membership in power spectrum. -/
@[expose] def Sp (z : Q K) (k : ℋ (Z 4)) : Prop := cf k z ≠ 0

lemma Rep.sp (hz : Rep f z) : Sp z k ↔ K.Spec f k := by
  rw [Sp, Ne, hz.cf, asc_eq_zero (hz.reg.modt_fc _)]
  rfl

lemma eq_zero_of_sp (h : ∀ k : ℋ (Z 4), ¬Sp z k) : z = 0 :=
  z.r.zero_iff.mpr (z.r.reg.vanish_iff.mpr fun k hk => h k (z.r.sp.mpr hk))

lemma cf_ext (h : ∀ k : ℋ (Z 4), cf k z = cf k w) : z = w :=
  sub_eq_zero.mp (eq_zero_of_sp fun k hk => hk (by rw [map_sub, h, sub_self]))

lemma Sp.modt (h : Sp z k) : K.Modt (lat k) :=
  (z.r.sp.mp h).modt z.r.reg

lemma Sp.modt_i (h : Sp z k) (i : Fin 4) : K.Modt (lat k i) := by
  obtain ⟨a, ha⟩ := h.modt
  exact ⟨a, ha.mono_left (by evt []; exact norm_le_pi_norm _ _)⟩

lemma Sp.of_mul (h : Sp (z*w) k) :
    ∃ l : ℋ (Z 4), Sp z l ∧ Sp w (k-l) := by
  obtain ⟨l, hl, hw⟩ := ((z.r.mul w.r).sp.mp h).of_mul z.r.reg w.r.reg
  exact ⟨l, z.r.sp.mpr hl, w.r.sp.mpr hw⟩

lemma Sp.of_bar (h : Sp (bar z) k) : Sp z (-k) :=
  fun h' => h (by rw [cf_bar, h', map_zero])

lemma Sp.of_qc {c : K.A ℂ} (h : Sp (qc c) k) : Ev (k = 0) :=
  ((Rep.qc c).sp.mp h).of_const

lemma Sp.of_add (h : Sp (z+w) k) : Sp z k ∨ Sp w k := by
  by_cases hz : cf k z = 0
  · exact .inr fun hw => h (by rw [map_add, hz, hw, add_zero])
  · exact .inl hz

lemma Sp.of_neg (h : Sp (-z) k) : Sp z k :=
  fun h' => h (by rw [map_neg, h', neg_zero])

lemma Sp.of_smul {c : K.A ℂ} (h : Sp (c • z) k) : Sp z k :=
  fun h' => h (by rw [map_smul, h', smul_zero])

lemma L.toU (hz : L a z) (hb : 0 ≤ b)
    (h : ∀ k : ℋ (Z 4), Sp z k → K.Bd b (lat k)) : U (a+2*b) z := by
  apply z.r.u.mpr
  convert L2T.sup hz z.r.reg hb (fun _ hk => h _ (z.r.sp.mpr hk)) using 1
  push_cast; ring

/-- Compare L² costs via coefficient magnitudes; the ratios need not themselves
be symbols of internal multipliers. -/
lemma L.compare (hz : L a z)
    (h : ∀ k : ℋ (Z 4), Sp w k → ∃ c, A.Bd b c ∧ Q.cf k w = c * Q.cf k z) :
    L (a+b) w := by
  apply L2T.compare_fc hz z.r.reg w.r.reg
  intro k hkw d hd
  have sw := w.r.sp.mpr hkw
  obtain ⟨c, hc, he⟩ := h k sw
  have sz : Sp z k := fun hn => sw (he.trans (by rw [hn, mul_zero]))
  obtain ⟨t, ht⟩ := A.exists_mag sz
  have hw : A.Bd (b+t) (Q.cf k w) := he.symm ▸ hc.mul ht.bd
  rw [w.r.cf, asc_bd (w.r.reg.modt_fc _)] at hw
  rw [z.r.cf, asc_mag (z.r.reg.modt_fc _)] at ht
  evt [hw.ev_lt ((K.pow_mag d).mul ht.norm).lo (by price)] with h'
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (Real.rpow_nonneg K.pos.le _) (norm_nonneg _))] at h'
  exact h'.le

/-! ## Diagonal operators

Internal multiplier on representatives induces an operator on Q by the
diagonal identity. At a superpolynomial lattice frequency the Fourier
coefficient vanishes; what value we assign in A to the symbol there does
not matter.
-/

/-- Endomorphisms of regular fields. -/
abbrev Op (K : Scale) := Module.End (K.A ℂ) (Q K)

/-- Multiplication operator. -/
@[expose] def mx : Q K →ₐ[K.A ℂ] Op K :=
  Algebra.lmul _ _

@[simp] lemma mx_apply (z w : Q K) : mx z w = z*w := rfl

/-- Operator with indicated Fourier symbol. -/
@[expose] def Diag (T : Op K) (d : (ℋ (Z 4)) → K.A ℂ) : Prop :=
  ∀ (k : ℋ (Z 4)) z, cf k (T z) = d k * cf k z

section

variable {d : (ℋ (Z 4)) → K.A ℂ} {T : Op K}

lemma Diag.of_sp (hd : Diag T d) (h : Sp (T z) k) : Sp z k :=
  fun hz => h (by rw [hd, hz, mul_zero])

lemma Diag.cost (hd : Diag T d) (hz : L a z)
    (h : ∀ k : ℋ (Z 4), Sp z k → A.Bd b (d k)) : L (a+b) (T z) :=
  hz.compare fun k hk => ⟨_, h k (hd.of_sp hk), hd ..⟩

lemma Diag.comm (hd : Diag T d) {D : Op K} {s : (ℋ (Z 4)) → K.A ℂ}
    (hs : Diag D s) (z : Q K) : T (D z) = D (T z) :=
  cf_ext fun k => by rw [hd, hs, hs, hd, mul_left_comm]

private lemma exists_diag (t : Q K → Q K)
    (h : ∀ (k : ℋ (Z 4)) z, cf k (t z) = d k * cf k z) :
    ∃ T : Op K, Diag T d := by
  have ha z w : t (z+w) = t z + t w :=
    cf_ext fun k => by simp only [map_add, h, mul_add]
  have hs (c : K.A ℂ) z : t (c • z) = c • t z :=
    cf_ext fun k => by simp only [map_smul, h, smul_eq_mul]; rw [mul_left_comm]
  exact ⟨⟨⟨t, ha⟩, hs⟩, h⟩

end

/-- Fourier multiplier, for internal symbols of polynomial growth. -/
def mult (m : ℋ (Z 4 → ℂ)) : Op K :=
  Classical.epsilon fun T => Diag T (fun k => K.asc (m k))

section

variable {m : ℋ (Z 4 → ℂ)} (hm : K.FPoly m)
include hm

private lemma mult_aux (hz : Rep f z) (k : ℋ (Z 4)) :
    cf k (mk K (multiplier m f)) = K.asc (m k) * cf k z := by
  have h := rep_mk (hz.reg.mult hm)
  by_cases hk : cf k z = 0
  · rw [hk, mul_zero]
    by_contra h'
    exact (hz.sp.mpr ((h.sp.mp h').of_mult hz.reg hm).1) hk
  rw [h.cf, hz.cf, ← asc_mul ((hz.sp.mp hk).modt_mult hz.reg hm) (hz.reg.modt_fc _)]
  apply asc_congr
  evt [hz.reg.fc_mult hm] with he; rw [he]; rfl

lemma mult_diag : Diag (mult m) (fun k => K.asc (m k)) :=
  Classical.epsilon_spec (exists_diag _ (fun k z => mult_aux hm z.r k))

lemma Rep.mult (hz : Rep f z) : Rep (multiplier m f) (mult m z) := by
  have he : mk K (multiplier m f) = Q.mult m z :=
    cf_ext fun k => (mult_aux hm hz k).trans (mult_diag hm k z).symm
  rw [← he]
  exact rep_mk (hz.reg.mult hm)

end

/-! ### Differentiation and antidifferentiation -/

/-- Coordinate derivative. -/
def dv (i : Fin 4) : Op K := mult (pdSym i)

lemma dv_diag (i : Fin 4) : Diag (dv i) (fun k => ii K * ar K (lat k i)) := by
  intro k z
  rw [dv, mult_diag (fPoly_pdSym i)]
  by_cases hk : cf k z = 0
  · rw [hk, mul_zero, mul_zero]
  · exact congrArg (· * cf k z) (ii_ar (Sp.modt_i hk i)).symm

lemma cf_dv (k : ℋ (Z 4)) (i : Fin 4) (z : Q K) :
    cf k (dv i z) = ii K * ar K (lat k i) * cf k z :=
  dv_diag i k z

lemma Rep.pdOp (hz : Rep f z) (i : Fin 4) : Rep (pdOp i f) (dv i z) :=
  hz.mult (fPoly_pdSym i)

lemma Rep.dv (hz : Rep f z) (i : Fin 4) : Rep (pd i f) (dv i z) :=
  (hz.pdOp i).congr (hz.reg.pdOp_eq i)

lemma Sp.of_dv {i : Fin 4} (h : Sp (dv i z) k) : Sp z k :=
  (dv_diag _).of_sp h

lemma dv_comm (i j : Fin 4) (z : Q K) : dv i (dv j z) = dv j (dv i z) :=
  (dv_diag _).comm (dv_diag _) _

lemma Sp.ne_zero_of_dv {i : Fin 4} (h : Sp (dv i z) k) : ¬ Ev (k i = 0) := by
  intro he
  have ht : Ev (lat k i = 0) := by evt [he]; simp [lat, he]
  exact h (by rw [cf_dv, ar_congr ht, ar_zero, mul_zero, zero_mul])

lemma dv_eq_zero (z : Q K) (i : Fin 4)
    (h : ∀ k : ℋ (Z 4), Sp z k → Ev (k i = 0)) : dv i z = 0 := by
  apply eq_zero_of_sp
  intro k hk
  exact hk.ne_zero_of_dv (h k hk.of_dv)

@[simp] lemma dv_qc (i : Fin 4) (c : K.A ℂ) : dv i (qc c) = 0 :=
  dv_eq_zero _ _ fun _ hk => by evt [hk.of_qc] with hk; rw [hk]; rfl

@[simp] lemma dv_one (i : Fin 4) : dv i (1 : Q K) = 0 := by
  rw [← map_one (qc (K := K)), dv_qc]

lemma Rep.diff (hz : Rep f z) : Ev (Differentiable ℝ f) := by
  evt [hz.reg.contDiff 1] with hc
  exact hc.differentiable (by norm_num)

lemma dv_mul (i : Fin 4) (z w : Q K) :
    dv i (z*w) = dv i z * w + z * dv i w := by
  apply Rep.eq ((z.r.mul w.r).dv i)
  apply (((z.r.dv i).mul w.r).add (z.r.mul (w.r.dv i))).congr
  evt [z.r.diff, w.r.diff] with hz hw
  funext x
  exact (pd_mul i (hz _) (hw _)).symm

@[simp] lemma bar_dv (i : Fin 4) (z : Q K) :
    bar (dv i z) = dv i (bar z) := by
  apply Rep.eq (z.r.dv i).bar
  apply (z.r.bar.dv i).congr
  evt [z.r.diff] with hz
  funext x
  exact pd_clm i Complex.conjCLE.toContinuousLinearMap (hz _)

lemma U.dv (hz : U a z) (i : Fin 4)
    (h : ∀ k : ℋ (Z 4), Sp z k → K.Bd b (lat k i)) : U (a+b) (dv i z) :=
  (z.r.dv i).u.mpr (z.r.reg.sup_pd (z.r.u.mp hz) fun _ hk => h _ (z.r.sp.mpr hk))

lemma L.dv (hz : L a z) (i : Fin 4)
    (h : ∀ k : ℋ (Z 4), Sp z k → K.Bd b (lat k i)) : L (a+b) (dv i z) :=
  (z.r.dv i).l.mpr (L2T.pd hz z.r.reg i fun _ hk => h _ (z.r.sp.mpr hk))

lemma L.dv_shift (hz : L a z) (i : Fin 4) {t : ℋ ℝ} (ht : K.Modt t)
    (h : ∀ k : ℋ (Z 4), Sp z k → K.Bd b (lat k i - t)) :
    L (a+b) (Q.dv i z - (ii K * ar K t) • z) := by
  rw [ii_ar ht]
  exact ((z.r.dv i).sub (z.r.smul ((K.const_bd _).modt.mul (modt_real ht)))).l.mpr
    (L2T.pd_shift hz z.r.reg i ht fun _ hk => h _ (z.r.sp.mpr hk))

@[expose] def antiSym (i : Fin 4) (k : Z 4) : ℂ := (Complex.I * lat k i)⁻¹

section

variable (i : Fin 4)

/-- Coordinate antiderivative, discarding the zero mode in that coordinate. -/
def anti : Op K := mult (antiSym i)

lemma antiSym_modt (K : Scale) (k : ℋ (Z 4)) : K.Modt (antiSym i k) := by
  have h : Ev (‖antiSym i k‖ ≤ 1) := by
    evt []
    simp only [antiSym, norm_inv, norm_mul, Complex.norm_I, Complex.norm_real, one_mul]
    simp only [lat, Real.norm_eq_abs]
    by_cases hk : k i = 0
    · simp [hk]
    · apply inv_le_one_of_one_le₀
      have : 1 ≤ |k i| := Int.add_one_le_iff.mpr (abs_pos.mpr hk)
      exact_mod_cast this
  exact ((K.const_bd (1 : ℝ)).mono_left (by evt [h]; simpa using h)).modt

lemma anti_diag : Diag (anti i) (fun k => K.asc (antiSym i k)) :=
  mult_diag (.of_modt (antiSym_modt i K))

lemma Rep.anti (hz : Rep f z) :
    Rep (multiplier (antiSym i) f) (anti i z) :=
  Rep.mult (.of_modt (antiSym_modt i K)) hz

lemma anti_res {i : Fin 4} (hk : Sp (z - dv i (anti i z)) k) :
    Ev (k i = 0) := by
  by_contra hn
  have hi : K.Modt (Complex.I * lat k i) :=
    (K.const_bd _).modt.mul (modt_real (hk.modt_i _))
  have he : (ii K * ar K (lat k i)) * K.asc (antiSym i k) = 1 := by
    rw [ii_ar (hk.modt_i _), ← asc_mul hi (antiSym_modt i K k), ← K.asc_one]
    apply asc_congr
    evt [Ev.not_iff.mpr hn] with h
    apply mul_inv_cancel₀
    simp [lat, h]
  exact hk (by rw [map_sub, cf_dv, anti_diag, ← mul_assoc, he, one_mul, sub_self])

lemma dv_anti_res (z : Q K) : dv i (z - dv i (anti i z)) = 0 :=
  dv_eq_zero _ _ (fun _ hk => anti_res hk)

lemma zero_of_dv_eq_zero (h : dv i z = 0) (hk : Sp z k) : Ev (k i = 0) := by
  apply anti_res (z := z)
  rwa [(dv_diag i).comm (anti_diag i), h, map_zero, sub_zero]

end

/-! ### Projection -/

/-- Fourier projection onto an internal set of frequencies. -/
def proj (s : ℋ (Set (Z 4))) : Op K := mult (s.indicator (fun _ => 1))

section

variable {s : ℋ (Set (Z 4))}

private lemma bd_ind (s : ℋ (Set (Z 4))) (k : ℋ (Z 4)) :
    K.Bd 0 (s.indicator (fun _ => (1 : ℂ)) k) :=
  (K.const_bd (1 : ℂ)).mono_left (by evt []; by_cases h : k ∈ s <;> simp [h])

lemma Rep.proj (hz : Rep f z) (s : ℋ (Set (Z 4))) :
    Rep (project s f) (proj s z) :=
  hz.mult (fPoly_indicator s)

lemma proj_diag (s : ℋ (Set (Z 4))) :
    Diag (proj s) (fun k => K.asc (s.indicator (fun _ => 1) k)) :=
  mult_diag (fPoly_indicator s)

lemma cf_proj (hk : Ev (k ∈ s)) (z : Q K) : cf k (proj s z) = cf k z := by
  have he : Ev (s.indicator (fun _ => (1 : ℂ)) k = 1) := by
    evt [hk]; exact Set.indicator_of_mem hk _
  rw [proj_diag]
  dsimp only
  rw [asc_congr he, asc_one, one_mul]

lemma sp_proj : Sp (proj s z) k ↔ Sp z k ∧ Ev (k ∈ s) := by
  rw [(z.r.proj s).sp, spec_project_iff _ z.r.reg, z.r.sp]

lemma Sp.of_proj (h : Sp (proj s z) k) : Sp z k :=
  (sp_proj.mp h).1

lemma proj_eq_iff : proj s z = z ↔ ∀ k : ℋ (Z 4), Sp z k → Ev (k ∈ s) := by
  refine ⟨fun he k hk => (sp_proj.mp (show Sp (proj s z) k by rwa [he])).2, fun h => ?_⟩
  apply cf_ext
  intro k
  by_cases hk : cf k z = 0
  · rw [proj_diag, hk, mul_zero]
  · exact cf_proj (h k hk) _

@[simp] lemma proj_proj (s : ℋ (Set (Z 4))) (z : Q K) :
    proj s (proj s z) = proj s z :=
  proj_eq_iff.mpr fun _ hk => (sp_proj.mp hk).2

lemma L.proj (hz : L a z) (s : ℋ (Set (Z 4))) : L a (proj s z) :=
  ((proj_diag _).cost hz (fun _ _ => (bd_ind _ _).asc)).mono (add_zero a).le

lemma sp_sub_proj (h : Sp (z - proj s z) k) : Sp z k ∧ ¬ Ev (k ∈ s) := by
  constructor
  · intro hk; exact h (by rw [map_sub, proj_diag, hk, mul_zero, sub_self])
  · intro hk; exact h (by rw [map_sub, cf_proj hk, sub_self])

end

lemma Diag.proj {T : Op K} {d : (ℋ (Z 4)) → K.A ℂ} (h : Diag T d)
    (p : ℋ (Set (Z 4))) (z : Q K) : T (proj p z) = proj p (T z) :=
  h.comm (proj_diag p) z

lemma proj_eq_of_iff {p q : ℋ (Set (Z 4))} {z : Q K}
    (h : ∀ k : ℋ (Z 4), Sp z k → (Ev (k ∈ p) ↔ Ev (k ∈ q))) :
    proj p z = proj q z := by
  rw [← (proj_eq_iff (z := proj q z) (s := p)).mpr,
      ← (proj_diag _).proj _ z]
  · symm
    exact proj_eq_iff.mpr (fun k hk => (h k hk.of_proj).mp (sp_proj.mp hk).2)
  · exact fun k hk => (h k hk.of_proj).mpr (sp_proj.mp hk).2

/-! ## Support in frequency -/

/-- External spectral constraint. -/
@[expose] def Fq (P : (ℋ (Z 4)) → Prop) (z : Q K) : Prop :=
  ∀ k : ℋ (Z 4), Sp z k → P k

section

variable {P : (ℋ (Z 4)) → Prop}

namespace Fq

lemma zero : Fq P (0 : Q K) :=
  fun _ hk => False.elim (hk (map_zero _))

lemma add (hz : Fq P z) (hw : Fq P w) : Fq P (z+w) :=
  fun k hk => hk.of_add.elim (hz k) (hw k)

lemma neg (hz : Fq P z) : Fq P (-z) :=
  fun k hk => hz k hk.of_neg

lemma sub (hz : Fq P z) (hw : Fq P w) : Fq P (z-w) := by
  rw [sub_eq_add_neg]; exact hz.add hw.neg

lemma smul (hz : Fq P z) (c : K.A ℂ) : Fq P (c • z) :=
  fun k hk => hz k hk.of_smul

lemma total {ι : Type*} [Fintype ι] {z : ι → Q K}
    (h : ∀ i, Fq P (z i)) : Fq P (∑ i, z i) :=
  Finset.sum_induction _ (Fq P) (fun _ _ => add) zero (fun i _ => h i)

lemma diag (hz : Fq P z) {T : Op K} {d : (ℋ (Z 4)) → K.A ℂ}
    (h : Diag T d) : Fq P (T z) :=
  fun _ hk => hz _ (h.of_sp hk)

lemma dv (hz : Fq P z) (i : Fin 4) : Fq P (dv i z) :=
  hz.diag (dv_diag _)

lemma proj (hz : Fq P z) (s : ℋ (Set (Z 4))) : Fq P (proj s z) :=
  hz.diag (proj_diag _)

lemma close (h : ∀ a, ∃ w : Q K, Fq P w ∧ L a (z-w)) : Fq P z := by
  intro k hk
  by_contra hn
  apply hk
  apply A.eq_zero.mpr
  intro a
  obtain ⟨w, hw, ha⟩ := h a
  have hc : cf k w = 0 := by by_contra h'; exact hn (hw _ h')
  simpa only [map_sub, hc, sub_zero] using ha.cf k

end Fq

lemma fq_proj (s : ℋ (Set (Z 4))) (z : Q K) :
    Fq (fun k => Ev (k ∈ s)) (proj s z) :=
  fun _ hk => (sp_proj.mp hk).2

end

end Q

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad
