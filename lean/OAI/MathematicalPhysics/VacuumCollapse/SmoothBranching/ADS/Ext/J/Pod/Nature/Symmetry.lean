module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Cold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Shared
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Ribbon

/-!
# Symmetries of the raw junction solves

In ADS jbelt we use several naturality properties of the raw junction
solve (reversing the cylinder directions, passing to the dry part,
scaling inputs, ...). Here and in `Migrations`, we
treat them together, including how the formal Einstein and current
expressions transform.

This file:
* tint calculation (tensor signs in a formal metric expression);
* `Move`, the combined comparison;
* compatibility of the grade, ink, frequency and slot
  operations, and of the basic single-frequency solver steps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Nature

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Signs in tensor formulas

For the reversal symmetry in ADS `jbelt`. Here we just change signs
according to tensor type; ring/the index of evaluation is fixed.
We allow arbitrary formal jets (so we don't need symmetry with a
specific truncation).
-/

/-- Axis signs (over a ring). -/
structure Tint (ι R : Type) [CommRing R] where
  w : ι → R
  sq (i) : w i * w i = 1

namespace Tint

variable {ι R : Type} [CommRing R] (t : Tint ι R)

local notation "M" => Matrix ι ι R

def m (a : M) : M := Matrix.of fun i j => t.w i * t.w j * a i j

def d (a : ι → M) (i : ι) : M := t.w i • t.m (a i)

def dd (a : ι → ι → M) (i : ι) : ι → M := t.w i • t.d (a i)

theorem m_apply (a : M) (i j : ι) :
    t.m a i j = t.w i * t.w j * a i j := rfl

theorem d_apply (a : ι → M) (i j k : ι) :
    t.d a i j k = t.w i * (t.w j * t.w k * a i j k) := rfl

variable (a b : Matrix ι ι R)

theorem m_add : t.m (a+b) = t.m a + t.m b := by
  ext
  simp only [m_apply, Matrix.add_apply, mul_add]

theorem m_neg : t.m (-a) = -t.m a := by
  ext
  simp only [m_apply, Matrix.neg_apply, mul_neg]

theorem m_smul (c : R) : t.m (c • a) = c • t.m a := by
  ext
  simp only [m_apply, Matrix.smul_apply, smul_eq_mul]
  exact mul_left_comm _ _ _

theorem m_one [DecidableEq ι] : t.m 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [m_apply, Matrix.one_apply, h, t.sq]

variable [Fintype ι]

theorem m_mul : t.m (a*b) = t.m a * t.m b := by
  ext i j
  simp only [m_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← one_mul (t.w i * t.w j * _), ← t.sq x]
  ac_rfl

theorem det [DecidableEq ι] : (t.m a).det = a.det := by
  let k := Matrix.diagonal t.w
  have e : t.m a = k * a * k := by
    ext
    rw [m_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ac_rfl
  have z : k * k = 1 := by
    simp [k, Matrix.diagonal_mul_diagonal, t.sq]
  rw [e, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, z, Matrix.det_one, one_mul]

theorem raise : EE.raise (t.m a) (t.m b) = t.m (EE.raise a b) := by
  rw [EE.raise, EE.raise, m_mul, m_mul]

theorem pair : EE.pair (t.m a) (t.m b) = EE.pair a b := by
  simp only [EE.pair, m_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, mul_mul_mul_comm (t.w i), sq, sq, one_mul, one_mul]

variable [Algebra ℚ R]

theorem christ (h : ι → M) (i j k : ι) :
    EE.christ (t.m a) (t.d h) i j k =
    t.w i * t.w j * t.w k * EE.christ a h i j k := by
  rw [EE.christ, EE.christ, mul_left_comm _ EE.half]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [m_apply, d_apply, d_apply, d_apply, ← one_mul (t.w i * t.w j * _), ← t.sq x]
  ring

private theorem christ_scale (h : ι → M) (r s : R) (i j k : ι) :
    EE.christ (r • a) (s • h) i j k = r * s * EE.christ a h i j k := by
  rw [EE.christ, EE.christ, mul_left_comm _ EE.half]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Pi.smul_apply]
  rw [← mul_add, ← mul_sub]
  exact mul_mul_mul_comm ..

theorem linChrist (h l : ι → M) (z : R) (i j k : ι) :
    EE.linChrist (t.m a) (t.d h) (z • t.m b) (z • t.d l) i j k =
    z * (t.w i * t.w j * t.w k) * EE.linChrist a h b l i j k := by
  have e : EE.linInv (t.m a) (z • t.m b) = z • t.m (EE.linInv a b) := by
    simp only [EE.linInv, EE.raise, m_neg, m_mul, Matrix.smul_mul, Matrix.mul_smul, smul_neg]
  simp only [EE.linChrist, Pi.add_apply, e]
  rw [← one_smul R (t.m a), ← one_smul R (t.d h), christ_scale, christ_scale,
    one_mul, mul_one, christ, christ, ← mul_add, ← mul_add, ← mul_assoc]

variable (u g : Matrix ι ι R) (h : ι → Matrix ι ι R) (k : ι → ι → Matrix ι ι R)

theorem dChrist (i j l n : ι) :
    EE.dChrist (t.m u) (t.d h) (t.dd k) i j l n =
    t.w i * (t.w j * t.w l * t.w n) * EE.dChrist u h k i j l n :=
  t.linChrist ..

theorem riemann (i j l n : ι) :
    EE.riemannUp (t.m u) (t.d h) (t.dd k) i j l n =
    t.w i * t.w j * t.w l * t.w n * EE.riemannUp u h k i j l n := by
  simp only [EE.riemannUp, Pi.add_apply, EE.curl, EE.wedge, dChrist, christ, mul_add]
  congr 1
  · rw [mul_sub]
    congr 1 <;> ac_rfl
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← one_mul (t.w i * t.w j * _ * _), ← t.sq x, mul_sub]
    congr 1 <;> ac_rfl

theorem ricci :
    EE.ricci (t.m u) (t.d h) (t.dd k) = t.m (EE.ricci u h k) := by
  ext
  simp only [EE.ricci, m_apply, EE.contract, Matrix.of_apply, riemann]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_right_comm (t.w i), sq, one_mul]

theorem density (Λ μ : R) :
    EE.density Λ μ (t.m g) (t.m u) (t.d h) (t.dd k) =
    t.m (EE.density Λ μ g u h k) := by
  rw [EE.density, EE.density, EE.einstein, EE.einstein, EE.scalar, EE.scalar,
    ricci, pair, ← m_smul, ← m_add, raise, m_smul]

theorem boundary (μ : R) (l : ι → M) (z : R) (i : ι) :
    EE.boundary μ (t.m u) (t.d h) (z • t.m a) (z • t.d l) i =
    z * t.w i * EE.boundary μ u h a l i := by
  rw [EE.boundary, EE.boundary, mul_left_comm _ (-2 * μ)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have p : t.w x * t.w x * (t.w y * t.w y) = 1 := by rw [sq, sq, one_mul]
  rw [linChrist, linChrist, m_apply, m_apply, ← one_mul (z * t.w i), ← p, mul_sub]
  congr 1 <;> ac_rfl

end Tint

namespace Tint

variable {σ R : Type} [CommRing R] [Finite σ]

def variation (t : Tint (Fin 4) R) (v : MJ R) (z : R) : MJ R where
  g := z • t.m v.g
  dg := z • t.d v.dg
  ddg := z • t.dd v.ddg

def sheet (t : Tint (Fin 4) R) (a : Sheet R) : Sheet R :=
  ⟨⟨t.m a.g, t.d a.dg, t.dd a.ddg⟩, a.di, a.base, a.lam⟩

variable (t : Tint (Fin 4) (Series σ R))
variable {a : Sheet (Series σ R)} (ha : a.Good)

include ha in
theorem good : (t.sheet a).Good := by
  change a.di 0 * (t.m a.g).det 0 = 1
  rw [det]; exact ha

include ha in
theorem up : (t.sheet a).up = t.m a.up := by
  apply left_inv_eq_right_inv (Series.invM_mul (t.good ha))
  change t.m a.g * t.m (Series.invM a.di a.g) = 1
  rw [← m_mul, Series.mul_invM ha, m_one]

variable [Algebra ℚ R]

theorem vol (a : Sheet (Series σ R)) : (t.sheet a).vol = a.vol := by
  simp only [sheet, Sheet.vol, Series.volM, det]

include ha

theorem den : (t.sheet a).den = t.m a.den := by
  rw [Sheet.den, Sheet.den, up t ha, vol]
  exact t.density ..

theorem theta (v) (z) (i) :
    (t.sheet a).theta (t.variation v z) i = z * t.w i * a.theta v i := by
  rw [Sheet.theta, Sheet.theta, up t ha, vol]
  exact t.boundary ..

end Tint

open ZoomCalc
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Zoom]

/-- We include one of three symmetries when comparing two solves. -/
inductive Motion
  | direct
  | reverse
  | mirror
deriving DecidableEq

namespace Motion

variable (g : Motion)

def axis : Fin 4 → K :=
  if g = .reverse then revWeight else fun _ => 1

def source (X : K4) : K4 :=
  if g = .reverse then rev X else X

/-- Frequency action: the beat is negated in both the reversal and the complex
conjugation symmetry. This is also the action on atom signs. -/
def turn {A : Type} [Neg A] (x : A) : A :=
  if g = .direct then x else -x

def kc : KC →ₐ[K] KC :=
  if g = .mirror then { starRingEnd KC with commutes' := KC.conj_ofK }
  else AlgHom.id K KC

/-- Field action, including axis signs on components. -/
def field : MF → MF :=
  match g with
  | .direct => id
  | .reverse => revF
  | .mirror => bar

def ribbon : Soft.Ribbon → Soft.Ribbon :=
  match g with
  | .direct => id
  | .reverse => Soft.revR
  | .mirror => Soft.conjR

theorem kc_ofK (a : K) : g.kc ↑a = ↑a := g.kc.commutes _

theorem kc_smul (a : K) (x : KC) : g.kc (a • x) = a • g.kc x :=
  g.kc.toLinearMap.map_smul a x

theorem field_apply (f : MF) (X : K4) (a b) :
    g.field f X a b =
    (g.axis a * g.axis b) • g.kc (f (g.source X) a b) := by
  cases g with
  | direct | mirror =>
    simp only [axis, reduceCtorEq, ↓reduceIte, mul_one, one_smul]
    rfl
  | reverse => rfl

theorem field_zero : g.field 0 = 0 := by
  funext
  simp [field_apply]

theorem field_add (x y) : g.field (x + y) = g.field x + g.field y := by
  funext
  simp [field_apply, smul_add]

theorem field_sub (x y) : g.field (x - y) = g.field x - g.field y := by
  funext
  simp [field_apply, smul_sub]

theorem ribbon_zero : g.ribbon 0 = 0 := by
  funext
  cases g <;> simp [ribbon, Soft.revR, Soft.conjR]

theorem axis_sq (a) : g.axis a * g.axis a = 1 := by
  unfold axis
  split
  · fin_cases a <;> simp [revWeight]
  · exact one_mul _

/-- How frequency weights such as i*(velocity·word) transform. -/
theorem i_turn (z : KC) :
    KC.I * g.turn (g.kc z) = g.axis 0 • g.kc (KC.I * z) := by
  cases g with
  | direct =>
    simp only [axis, reduceCtorEq, ↓reduceIte, one_smul]; rfl
  | reverse =>
    change KC.I * (-z) = (-1 : K) • (KC.I * z)
    rw [neg_one_smul, mul_neg]
  | mirror =>
    change KC.I * -(conj z) = (1 : K) • conj (KC.I * z)
    rw [map_mul, KC.conj_I, neg_mul, one_smul, mul_neg]

section

omit [Zoom]

variable {A : Type}

theorem turn_turn [InvolutiveNeg A] (x : A) : g.turn (g.turn x) = x := by
  unfold turn; split <;> simp

theorem turn_neg [Neg A] (x : A) : g.turn (-x) = -(g.turn x) := by
  unfold turn; split <;> rfl

theorem turn_inj [InvolutiveNeg A] : Function.Injective (g.turn (A := A)) :=
  Function.Involutive.injective g.turn_turn

variable [AddCommGroup A]

theorem turn_zero : g.turn (0 : A) = 0 := by simp [turn]

theorem turn_add (x y : A) : g.turn (x+y) = g.turn x + g.turn y := by
  unfold turn; split
  · rfl
  · exact neg_add x y

theorem turn_sub (x y : A) : g.turn (x-y) = g.turn x - g.turn y := by
  simp only [sub_eq_add_neg, turn_add, turn_neg]

end

end Motion

namespace Motion

variable (g : Motion)
variable {σ τ : Type} [Finite σ] [Finite τ]

/-! Compare calculations of the density and Ward currents,
passing through an axis sign change *before* mapping each
component (thus also convenient for noninvertible morphisms). -/

def tint : Tint (Fin 4) (Roll σ) where
  w i := algebraMap _ _ (g.axis i)
  sq i := by rw [← map_mul, axis_sq, map_one]

structure Tinted (P : EE.Rel (Roll σ) (Roll τ))
    (x : Sheet (Roll σ)) (y : Sheet (Roll τ)) : Prop where
  x_good : x.Good
  y_good : y.Good
  di : P.r 0 x.di y.di
  base : P.r 0 x.base y.base
  lam : P.r 0 x.lam y.lam
  g' (i j) : P.r 0 ((g.axis i * g.axis j) • x.g i j) (y.g i j)
  dg (k i j) : P.r 0 ((g.axis k * (g.axis i * g.axis j)) • x.dg k i j) (y.dg k i j)
  ddg (k l i j) :
    P.r 0 ((g.axis k * (g.axis l * (g.axis i * g.axis j))) • x.ddg k l i j) (y.ddg k l i j)

variable {g} {P : EE.Rel (Roll σ) (Roll τ)} (h : Trench P)
  {x : Sheet (Roll σ)} {y : Sheet (Roll τ)} (i : g.Tinted P x y)

include i

private theorem ledger :
    Trench.Booklet P 0 (g.tint.sheet x) y where
  ga := g.tint.good i.x_good
  gb := i.y_good
  di := i.di
  base := i.base
  lam := i.lam
  g a b := by
    have t := i.g' a b
    rw [Algebra.smul_def, map_mul] at t
    exact t
  dg k a b := by
    have t := i.dg k a b
    rw [Algebra.smul_def, map_mul, map_mul, mul_assoc] at t
    exact t
  ddg k l a b := by
    have t := i.ddg k l a b
    rw [Algebra.smul_def, map_mul, map_mul, map_mul, mul_assoc,
      mul_assoc ((algebraMap _ _) (g.axis l))] at t
    exact t

include h

theorem Tinted.den (a b) : P.r 0 ((g.axis a * g.axis b) • x.den a b) (y.den a b) := by
  have m := h.den (rebate_zero _) (ledger i) a b
  rw [Tint.den _ i.x_good] at m
  rw [Algebra.smul_def, map_mul]
  exact m

theorem Tinted.theta {v : MJ (Roll σ)} {w : MJ (Roll τ)}
    (hg : ∀ a b, P.r 0 ((g.axis 0 * (g.axis a * g.axis b)) • v.g a b) (w.g a b))
    (hd : ∀ k a b, P.r 0 ((g.axis 0 * (g.axis k * (g.axis a * g.axis b))) • v.dg k a b)
      (w.dg k a b)) (a) :
    P.r 0 ((g.axis 0 * g.axis a) • x.theta v a) (y.theta w a) := by
  have m : P.r 0 ((g.tint.sheet x).theta (g.tint.variation v (g.tint.w 0)) a)
      (y.theta w a) := by
    refine h.theta (rebate_zero _) (ledger i) (v := g.tint.variation _ _) ?_ ?_ a
    · intro j l
      have t := hg j l
      rw [Algebra.smul_def, map_mul, map_mul, mul_assoc] at t
      exact t
    · intro k j l
      have t := hd k j l
      rw [Algebra.smul_def, map_mul, map_mul, map_mul, mul_assoc,
        mul_assoc ((algebraMap _ _) (g.axis k))] at t
      exact t
  rw [Tint.theta _ i.x_good] at m
  rw [Algebra.smul_def, map_mul]
  exact m

end Motion

variable {σ τ : Type} [Finite σ] [Finite τ] {b b' : Book}

/-- Data for comparing two solves. Combining

* extension to more teams;
* extension to more stamps (compare dry terms);
* permutation of stamps (for conjugation);
* reversal OR conjugation OR neither;
* homogeneity;
* locality (can restrict to a set of signed atoms).

Though we only need a few combinations it is convenient to follow
the propagation just once. There will be additional assumptions
for the loads.
-/
structure Move (σ τ : Type) [Finite σ] [Finite τ] (b b' : Book) where
  face : Face (Tag σ) (Tag τ)
  book : InBook b b'
  g : Motion
  scale : Scale b
  region : Set (Atom b)

namespace Move

variable (p : Move σ τ b b')

def Here (m : Ink b.Wave) : Prop := ∀ a ∈ m, a ∈ p.region

abbrev idx (d : Degree σ) : Degree τ := p.face.idx d

def atom (a : Atom b) : Atom b' := (p.g.turn a.1, p.book.wave a.2)

def ink (m : Ink b.Wave) : Ink b'.Wave := m.map p.atom

abbrev fac (d : Degree σ) (m : Ink b.Wave) := p.scale.prod d m

@[simp]
theorem here_add (m n) : p.Here (m+n) ↔ p.Here m ∧ p.Here n := by
  simp [Here, or_imp, forall_and]

theorem atom_inj : Function.Injective p.atom := by
  rintro ⟨u, a⟩ ⟨v, c⟩ h
  simp only [atom, Prod.mk.injEq] at h
  exact Prod.ext (p.g.turn_inj h.1) (p.book.wave.injective h.2)

theorem ink_inj : Function.Injective p.ink :=
  Multiset.map_injective p.atom_inj

theorem ink_zero : p.ink 0 = 0 := rfl

theorem ink_add (m n) : p.ink (m+n) = p.ink m + p.ink n :=
  Multiset.map_add ..

theorem fac_zero : p.fac 0 0 = 1 := by simp [fac, Scale.prod]

theorem fac_add (d e m n) : p.fac (d+e) (m+n) = p.fac d m * p.fac e n := by
  simp only [fac, Scale.prod, Multiset.map_add, Multiset.prod_add,
    Degree.grade_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm]

theorem fac_token (t) (m) :
    p.fac (Degree.ofToken t) m = (m.map p.scale.strike).prod * p.scale.token t := by
  simp [fac, Scale.prod, MI.basis, pow_ite]

variable [Request] [Design] [Forecast]

/-- Law for bins of scalar fields. First pull back by reversal
(including axis signs on tensors, if any) so the scalar law can be used. -/
def law : Rate₂ (Tag σ) b :=
  fun _ d m x y => p.Here m →
    ∀ i X, y (p.g.turn i) X = p.fac d m * p.g.kc (x i (p.g.source X))

variable {s : Stage}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Nature.Motion.beats_turn
    [GenericTheory] (g : Motion)
    {f : Beat → KC} (hf : Lifts f) :
    (∫ᶻ i, f (g.turn i) ∂s.beats) = integralZ s.beats f := by
  cases g with
  | direct => rfl
  | mirror | reverse => exact Stage.beats_neg (hf.mono (Set.subset_univ _))

theorem blend [GenericTheory] {f h k l : Beat → KC} {v w : KC}
    (i : Beat)
    (hk : ∀ j, k (p.g.turn j) = v * p.g.kc (f j))
    (hl : ∀ j, l (p.g.turn j) = w * p.g.kc (h j))
    (lift : Lifts (fun j => k j * l (p.g.turn i - j))) :
    (∫ᶻ j, k j * l (p.g.turn i - j) ∂s.beats) =
      v * w * p.g.kc (∫ᶻ j, f j * h (i-j) ∂s.beats) := by
  rw [← p.g.beats_turn lift]
  have t := map_integralZ s.beats (fun j => f j * h (i-j)) p.g.kc.toLinearMap
  change p.g.kc _ = ∫ᶻ j, p.g.kc (f j * h (i-j)) ∂s.beats at t
  rw [t, ← integralZ_mul_l]
  apply congrArg
  funext
  rw [← p.g.turn_sub, hk, hl, map_mul, mul_mul_mul_comm]

omit [Request] [Design] [Forecast] in
private theorem law_real (z : KC) (hz : p.g.kc z = z) :
    p.law 0 0 0 (dc (fun _ => z)) (dc (fun _ => z)) := by
  intro _ i X
  rw [p.fac_zero, one_mul]
  by_cases e : i = 0
  · rw [e, p.g.turn_zero, dc_zero, hz]
  · have ne := p.g.turn_inj.ne e
    rw [p.g.turn_zero] at ne
    rw [dc_ne _ e, dc_ne _ ne]
    simp

theorem customs [GenericTheory] (s : Stage) {n} (cap : n ≤ s.shelves) :
    Customs s {d | d.size ≤ n} p.law where
  down := MI.down_size _
  cap le := le_trans le cap
  zero _ _ _ _ := by simp
  one := p.law_real _ (map_one _)
  half := p.law_real EE.half (by simp [EE.half, map_ofNat])
  add _ h k hm i X := by
    simp only [Pi.add_apply, h hm i X, k hm i X, map_add, mul_add]
  neg _ h hm i X := by
    simp only [Pi.neg_apply, h hm i X, map_neg, mul_neg]
  mono _ h _ := h
  merge _ := by
    intro m n f g u v hu hv _ _ _ _ ku kv h i X
    obtain ⟨hm, hn⟩ := (p.here_add m n).mp h
    rw [p.fac_add]
    exact p.blend (f := fun j => f j (p.g.source X)) (h := fun j => g j (p.g.source X))
      (k := fun j => u j X) (l := fun j => v j X) i
      (fun j => hu hm j X) (fun j => hv hn j X)
      (((LiftsOn.id.pair (.const X)).post ku.lifts).mul
        ((((LiftsOn.const (p.g.turn i)).sub .id).pair (.const X)).post kv.lifts))

end Move

/-! ## Motion on solver geometry -/

namespace Motion
variable (g : Motion)

def spin {A : Type} (m : Ink A) := if g = .direct then m else m.flip

variable {m : Ink b.Wave}

theorem clear_spin : b.Clear (g.spin m) ↔ b.Clear m := by
  unfold spin; split <;> simp

variable [Request] [Design] [Forecast] {s : Stage} {π : Prism s b} {i : Beat}

theorem thread {r} (h : Prism.Thread s i r) : Prism.Thread s (g.turn i) (g.ribbon r) where
  toHighNote := by
    cases g
    · exact h.toHighNote
    · exact h.toHighNote.revR
    · exact h.toHighNote.conjR
  tick ne := by
    have t := h.tick (fun e => ne (e ▸ g.ribbon_zero))
    unfold turn; split
    · exact t
    · exact t.neg

variable (M : π.Laws)
include M

theorem live (h : Live s b m i) : Live s b (g.spin m) (g.turn i) := by
  unfold spin turn; split
  · exact h
  · exact M.live_flip h

theorem tone_spin (m i) :
    tone b (g.spin m) (g.turn i) = g.turn (tone b m i) := by
  unfold spin turn; split
  · rfl
  · exact M.tone_flip ..

theorem reader_spin (m i) : reader s b (g.spin m) (g.turn i) = reader s b m i := by
  unfold spin turn; split
  · rfl
  rw [reader, reader, M.slot_flip]
  cases slot s b m i <;> rfl

theorem damp_spin (L m i) : π.damp L (g.spin m) (g.turn i) = g.turn (π.damp L m i) := by
  unfold spin turn; split
  · rfl
  · exact M.damp_flip ..

theorem needle (e) {r} (h : Prism.Thread s i r) (z : KC) :
    π.needle e (g.turn i) (z • g.ribbon r) = z • g.field (π.needle e i r) := by
  rw [M.needle_smul e z (g.thread h)]
  congr 1
  cases g
  · rfl
  · exact M.needle_rev e h
  · exact M.needle_conj e h

variable (B : b.Bark s) {f : MF} {a : KC}
include B

theorem tine (h : Tine s b m i f) : Tine s b (g.spin m) (g.turn i) (g.field f) := by
  cases g
  · exact h
  · exact h.rev B M.toMapLaw
  · exact h.conj B M.toMapLaw

theorem mark (h : Tine s b m i f) (z : KC) :
    π.mark (g.spin m) (g.turn i) (z • g.field f) = z • g.ribbon (π.mark m i f) := by
  rw [M.mark_smul z (g.tine M B h)]
  congr 1
  cases g
  · rfl
  · exact M.mark_rev h
  · exact M.mark_conj h

theorem bind (L) (h : Tine s b m i f) (z : KC) :
    π.bind L (g.spin m) (g.turn i) (z • g.field f) = z • g.field (π.bind L m i f) := by
  rw [M.bind_smul L z (g.tine M B h)]
  congr 1
  cases g
  · rfl
  · exact M.bind_rev L h
  · exact M.bind_conj L h

theorem cast {L} (hL : Lens.Valid s L) (e) (h : Entry s b L m i f a) (z : KC) :
    π.cast L e (g.spin m) (g.turn i) (z • g.field f) (z * g.kc a) =
      (z • g.field (π.cast L e m i f a).1, z * g.kc (π.cast L e m i f a).2) := by
  have h' : Entry s b L (g.spin m) (g.turn i) (g.field f) (g.kc a) := by
    cases g
    · exact h
    · exact h.rev B M.toMapLaw
    · exact h.conj B M.toMapLaw
  have c := M.casting hL
  rw [c.cast_smul e z h']
  change _ = z • (g.field (π.cast L e m i f a).1, g.kc (π.cast L e m i f a).2)
  apply congrArg (z • ·)
  cases g
  · rfl
  · exact c.cast_rev e h
  · exact c.cast_conj e h

end Motion

namespace Move
variable (p : Move σ τ b b')

theorem ink_spin (m) : p.ink m = (p.g.spin m).push p.book.wave := by
  unfold Motion.spin Ink.push ink atom Motion.turn
  split
  · rfl
  · rw [Ink.flip, Multiset.map_map]; rfl

theorem mem_ink {a m} : p.atom a ∈ p.ink m ↔ a ∈ m := by
  simp [ink, p.atom_inj.eq_iff]

theorem ink_eq_zero {m} : p.ink m = 0 ↔ m = 0 := by rw [← p.ink_zero, p.ink_inj.eq_iff]

theorem idx_size (d) : (p.idx d).size = d.size := p.face.size d

theorem idx_eq {d e} : p.idx d = p.idx e ↔ d = e := p.face.inj.eq_iff

theorem idx_zero : p.idx 0 = 0 := p.face.zero

theorem idx_eq_zero {d} : p.idx d = 0 ↔ d = 0 := by rw [← p.idx_zero, p.idx_eq]

theorem idx_add (d e) : p.idx (d+e) = p.idx d + p.idx e := p.face.add ..

theorem idx_le {d e} : p.idx d ≤ p.idx e ↔ d ≤ e := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := p.face.down (tsub_le_self (a := p.idx e) (b := p.idx d))
    have t := tsub_add_cancel_of_le h
    rw [← show p.idx u = _ from hu, ← p.idx_add, p.idx_eq] at t
    rw [← t]; exact le_add_self
  · intro h
    obtain ⟨u, rfl⟩ := exists_add_of_le h
    rw [p.idx_add]; exact le_self_add

theorem idx_sub {d e} (h : e ≤ d) : p.idx d - p.idx e = p.idx (d - e) := by
  obtain ⟨u, rfl⟩ := exists_add_of_le h
  simp [idx_add]

theorem fac_toll (a) : p.fac (toll b a) {a} = p.scale.strike a := by
  simp [toll, p.fac_token, Scale.token]

theorem fac_incr (d t m) :
    p.fac (d + Degree.ofToken t) m = p.scale.token t * p.fac d m := by
  rw [add_comm]
  simpa [fac_token] using p.fac_add (Degree.ofToken t) d 0 m

set_option backward.isDefEq.respectTransparency.types false in
/-- Dot product only uses waves in the ink. -/
theorem dot_spin {A : Type} [AddCommGroup A] {m}
    {f : b.Wave → A} {g : b'.Wave → A}
    (h : ∀ a ∈ m, g (p.book.wave a.2) = f a.2) :
    (p.ink m).word.dot g = (p.g.spin m).word.dot f := by
  simp only [ink, Word.dot_word, Multiset.map_map, Motion.spin, atom, Motion.turn]
  split
  · refine congrArg _ (Multiset.map_congr rfl ?_)
    intro a ha; simp [h a ha]
  · rw [Ink.flip, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl ?_)
    intro a ha; simp [h a ha]

theorem dot {A : Type} [AddCommGroup A] {m}
    {f : b.Wave → A} {g : b'.Wave → A}
    (h : ∀ a ∈ m, g (p.book.wave a.2) = f a.2) :
    (p.ink m).word.dot g = p.g.turn (m.word.dot f) := by
  rw [p.dot_spin h]
  unfold Motion.spin Motion.turn; split
  · rfl
  · simp

variable [Request] [Design] [Forecast] {s : Stage}

/-- Input compatibility for a pair of valid drives. -/
structure Compatible (R : Drive s b) (R' : Drive s b') : Prop where
  respects : p.book.Respects
  whole : p.book.Whole
  token (t) : p.idx (Degree.ofToken t) = Degree.ofToken t
  lens_idx (d) : lens s (p.idx d) = lens s d
  pilot : R'.G = R.G
  rho (a) : a ∈ p.region → R'.rho (p.book.wave a.2) = R.rho a.2
  delta (a) : a ∈ p.region → R'.delta (p.book.wave a.2) = R.delta a.2
  strike (a i) : a ∈ p.region →
    R'.row.strike (p.atom a) (p.g.turn i) = p.scale.strike a * p.g.kc (R.row.strike a i)
  pace (a i) : a ∈ p.region →
    R'.row.pace (p.book.wave a.2) (p.g.turn i) =
      p.scale.pace (b.side a.2) * p.g.kc (R.row.pace a.2 i)
  reset : R'.row.reset = p.scale.reset • p.g.field R.row.reset
  thru (e i) : R'.row.thru e (p.g.turn i) = p.scale.thru • p.g.field (R.row.thru e i)
  needle (i) : R'.row.needle (p.g.turn i) = p.scale.needle • p.g.ribbon (R.row.needle i)

structure Match (R : Drive s b) (R' : Drive s b') (w w' : ℝ) : Prop
    extends p.Compatible R R' where
  left : R.Valid w
  right : R'.Valid w'
  law : R.Laws
  law' : R'.Laws
  bark : b.Bark s
  restrict : Book.Restriction s p.book

variable {p} {R : Drive s b} {R' : Drive s b'} {w w' : ℝ}

theorem Compatible.matches [PrismTheory] [BookTheory] [BarkTheory]
    (h : p.Compatible R R') (l : R.Valid w) (r : R'.Valid w') : p.Match R R' w w' :=
  ⟨h, l, r, l.laws, r.laws, l.book.bark l.stage,
    h.respects.restrict h.whole l.book r.book l.stage⟩

namespace Match
open Classical
variable (h : p.Match R R' w w')
include h
variable {m : Ink b.Wave} {i : Beat}

theorem clear (m) : b'.Clear (p.ink m) ↔ b.Clear m := by
  rw [p.ink_spin, h.restrict.clear, p.g.clear_spin]

private theorem soft_spin (m) : SoftInk b' (p.ink m) ↔ SoftInk b (p.g.spin m) := by
  rw [SoftInk, SoftInk, p.ink_spin, Word.word_push, h.respects.charge]

private theorem tone_spin (m i) :
    tone b' (p.ink m) i = tone b (p.g.spin m) i := by
  rw [tone, tone, p.ink_spin, h.restrict.cue]

theorem tone_turn (m i) :
    tone b' (p.ink m) (p.g.turn i) = p.g.turn (tone b m i) := by
  rw [h.tone_spin]
  exact p.g.tone_spin h.law ..

theorem tone_zero (m i) :
    (tone b' (p.ink m) (p.g.turn i)).1 = 0 ↔ (tone b m i).1 = 0 := by
  rw [h.tone_turn]
  unfold Motion.turn; split <;> simp

private theorem slot_spin (hl : Live s b (p.g.spin m) i) :
    slot s b' (p.ink m) i =
      (slot s b (p.g.spin m) i).map fun x => (p.book.letter x.1, x.2) := by
  rw [slot, freq, p.ink_spin, Word.word_push, h.respects.charge]
  exact h.restrict.slot hl.short hl.sector hl.full

theorem reader_turn (hl : Live s b m i) :
    reader s b' (p.ink m) (p.g.turn i) = reader s b m i := by
  rw [← p.g.reader_spin h.law, reader, reader, h.slot_spin (p.g.live h.law hl)]
  cases slot s b (p.g.spin m) (p.g.turn i) with
  | none => rfl
  | some a => exact h.respects.side a.1.2

private theorem pin_spin (hl : Live s b (p.g.spin m) i) :
    R'.pin (p.ink m) i = R.pin (p.g.spin m) i := by
  rw [Prism.pin, Prism.pin, h.slot_spin hl]
  cases slot s b (p.g.spin m) i with
  | none => rfl
  | some a => simp [h.pilot, h.respects.letterNote]

private theorem damp_spin (hm : p.Here m) (L i) :
    R'.damp L (p.ink m) i = R.damp L (p.g.spin m) i := by
  rw [Prism.damp, Prism.damp]
  rw [p.dot_spin (f := R.rho + R.delta)
    (fun a ha => congrArg₂ _ (h.rho a (hm a ha)) (h.delta a (hm a ha)))]
  simp only [h.soft_spin, h.tone_spin]

theorem damp (hm : p.Here m) (L i) :
    R'.damp L (p.ink m) (p.g.turn i) = p.g.turn (R.damp L m i) := by
  rw [h.damp_spin hm, p.g.damp_spin h.law]

theorem tail (hm : p.Here m) (L i) :
    R'.tail L (p.ink m) (p.g.turn i) = p.g.turn (R.tail L m i) := by
  rw [Prism.tail, Prism.tail, h.damp hm, p.g.turn_sub]
  rw [p.dot (f := R.rho) (fun a ha => h.rho a (hm a ha))]

/-! Compare casts. On a live cell the defining operations are
unchanged by the book extension. On other cells even the raw
cast may not be relevant: our input is empty. -/

theorem pen : R'.pen = R.pen := congrArg (Soft.pen s) h.pilot

set_option backward.isDefEq.respectTransparency.types false in
private theorem cast_spin (hm : p.Here m) (hl : Live s b (p.g.spin m) i) (L e f a) :
    R'.cast L e (p.ink m) i f a = R.cast L e (p.g.spin m) i f a := by
  have br : L.Brief b' (p.ink m) ↔ L.Brief b (p.g.spin m) := by
    simp [p.ink_spin, Lens.Brief, Ink.push]
  simp only [Prism.cast, Prism.glass, Prism.balsa, h.soft_spin, h.pin_spin hl, h.pen,
    Prism.dress, Prism.undress, h.damp_spin hm, h.tone_spin, br, h.pilot]

variable {f : MF} {a : KC} {L : Lens}

theorem cast (hL : L.Valid s) (hm : p.Here m) (hi : Entry s b L m i f a) (z : KC) (e) :
    R'.cast L e (p.ink m) (p.g.turn i) (z • p.g.field f) (z * p.g.kc a) =
      (z • p.g.field (R.cast L e m i f a).1, z * p.g.kc (R.cast L e m i f a).2) := by
  by_cases hl : Live s b m i
  · rw [h.cast_spin hm (p.g.live h.law hl)]
    exact p.g.cast h.law h.bark hL e hi z
  · rw [not_ne_iff.mp (mt hi.live hl),
      not_ne_iff.mp (fun ne => hl (hi.goal ne).1)]
    simp [p.g.field_zero, (h.law.casting hL).cast_zero, (h.law'.casting hL).cast_zero]
    rfl

theorem bind (hm : p.Here m) (hi : Tine s b m i f) (z : KC) (L) :
    R'.bind L (p.ink m) (p.g.turn i) (z • p.g.field f) =
      z • p.g.field (R.bind L m i f) := by
  rw [← p.g.bind h.law h.bark L hi z]
  simp only [Prism.bind, Prism.undress, h.pilot, h.soft_spin, h.tone_spin, h.damp_spin hm]

theorem mark (hi : Tine s b m i f) (z : KC) :
    R'.mark (p.ink m) (p.g.turn i) (z • p.g.field f) =
      z • p.g.ribbon (R.mark m i f) := by
  rw [← p.g.mark h.law h.bark hi z]
  simp only [Prism.mark, h.pilot, h.tone_spin]

theorem idx_toll (x) : p.idx (toll b x) = toll b' (p.atom x) := by
  rw [toll, toll, h.token, atom]
  rw [← h.respects.weight]

theorem index_token (d t) : p.idx d = Degree.ofToken t ↔ d = Degree.ofToken t := by
  rw [← h.token, p.idx_eq]

/-- For goals and payments even at a non-live grade. -/
theorem goal (hm : p.Here m) (d e i) :
    R'.goal e (p.idx d) (p.ink m) (p.g.turn i) =
      p.fac d m * p.g.kc (R.goal e d m i) := by
  have k (x : Atom b) :
      prescriber b' e (p.idx d) (p.ink m) = some (p.atom x) ↔
        prescriber b e d m = some x := by
    rw [prescriber_some, prescriber_some,
      ← show p.ink {x} = _ from Multiset.map_singleton ..,
      p.ink_inj.eq_iff, ← h.idx_toll, p.idx_eq, ← h.respects.side]
    rfl
  rw [Drive.goal, Drive.goal]
  cases j : prescriber b e d m with
  | some x =>
    rw [(k x).mpr j]
    obtain ⟨rfl,rfl,_⟩ := prescriber_some.mp j
    rw [p.fac_toll]
    exact h.strike x i (hm x (by simp))
  | none =>
    cases l : prescriber b' e (p.idx d) (p.ink m) with
    | none => simp
    | some x =>
      have e := (prescriber_some.mp l).1
      have m : x ∈ p.ink m := e.symm ▸ Multiset.mem_singleton_self x
      obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp m
      rw [(k y).mp l] at j
      contradiction

/-! ## The base and stubs -/

private theorem pen_axis (X i j) :
    R.pen.g X i j = p.g.axis i * p.g.axis j * R.pen.g (p.g.source X) i j := by
  have r : revF R.pen.g = R.pen.g := h.left.pilot.reversible.pen _
  unfold Motion.axis Motion.source
  split
  · exact congrFun (congrFun (congrFun r.symm X) i) j
  · rw [one_mul, one_mul]

private theorem pen_det (X) : (R.pen.g X).det = (R.pen.g (p.g.source X)).det := by
  let t := Tint.mk p.g.axis p.g.axis_sq
  have e : R.pen.g X = t.m (R.pen.g (p.g.source X)) := by
    funext; exact h.pen_axis ..
  rw [e, t.det]

theorem pen_gc : R'.pen.gc = p.g.field R.pen.gc := by
  rw [h.pen]
  funext X i j
  simp only [p.g.field_apply, Rest.gc, Matrix.map_apply]
  rw [p.g.kc.commutes, Algebra.smul_def, ← map_mul, ← h.pen_axis]

theorem pen_di (X) :
    (R'.pen.gc X).det⁻¹ = p.g.kc (R.pen.gc (p.g.source X)).det⁻¹ := by
  rw [h.pen]
  have e Y : (R.pen.gc Y).det = _ := ((algebraMap K KC).map_det (R.pen.g Y)).symm
  rw [e, e, map_inv₀, p.g.kc.commutes, ← h.pen_det]

theorem pen_mu (X) : R'.pen.mu X = p.g.kc (R.pen.mu (p.g.source X)) := by
  rw [h.pen, Rest.mu, Rest.mu, p.g.kc_ofK]
  rw [EE.Spot.vol, EE.Spot.vol, ← h.pen_det]

variable (m i) (d : Degree σ) (e : ℤˣ)

omit h [Request] [Design] [Forecast] in
private theorem beat_zero (g : Motion) : g.turn i = 0 ↔ i = 0 := by
  rw [← g.turn_zero, g.turn_inj.eq_iff, g.turn_zero]

omit [Request] [Design] [Forecast] h in
theorem resting :
    Resting b' (p.idx d) (p.ink m) (p.g.turn i) ↔ Resting b d m i := by
  simp only [Resting, p.idx_eq_zero, p.ink_eq_zero, beat_zero]

private theorem constant :
    R'.constant e (p.idx d) (p.ink m) (p.g.turn i) =
      p.fac d m • p.g.field (R.constant e d m i) := by
  simp only [Drive.constant, unit, resting]
  split
  · next a =>
      rw [a.1, a.2.1, p.fac_zero, one_smul, h.pen_gc]
  · rw [p.g.field_zero, smul_zero]

private theorem active :
    R'.active e (p.idx d) (p.ink m) (p.g.turn i) =
      p.fac d m • p.g.field (R.active e d m i) := by
  simp only [Drive.active_def, h.index_token, p.ink_eq_zero, beat_zero]
  split
  · next a =>
      rw [a.2.1, a.2.2.1, p.fac_token, Multiset.map_zero,
        Multiset.prod_zero, one_mul]
      exact h.reset
  · rw [p.g.field_zero, smul_zero]

private theorem exterior :
    R'.exterior e (p.idx d) (p.ink m) (p.g.turn i) =
      p.fac d m • p.g.field (R.exterior e d m i) := by
  simp only [Drive.exterior, h.index_token, p.ink_eq_zero]
  split
  · next a =>
      simp [a.1, a.2, p.fac_token, h.thru, Scale.token]
  · simp [p.g.field_zero]

theorem through :
    R'.through e (p.idx d) (p.ink m) (p.g.turn i) =
      p.fac d m • p.g.field (R.through e d m i) := by
  simp only [Drive.through, Pi.add_apply, h.constant, h.active, h.exterior, p.g.field_add,
    smul_add]

theorem stub :
    R'.stub e (p.idx d) (p.ink m) (p.g.turn i) =
      p.fac d m • p.g.field (R.stub e d m i) := by
  have c X : collar s (p.g.source X) = collar s X := by
    unfold Motion.source; split
    · exact h.law.collar_rev _
    · rfl
  simp only [Drive.stub, Pi.sub_apply, h.through, h.exterior, p.g.field_sub, smul_sub]
  congr 1
  funext X j k
  simp only [Pi.smul_apply, Matrix.smul_apply, p.g.field_apply, c]
  rw [p.g.kc_smul, smul_comm (collar s X), smul_comm (collar s X)]

theorem stitch :
    R'.stitch e (p.idx d) (p.ink m) (p.g.turn i) =
      p.fac d m • p.g.field (R.stitch e d m i) := by
  simp only [Drive.stitch, h.index_token, p.ink_eq_zero]
  split
  · next a =>
      simp only [a.1, a.2, p.fac_token, Multiset.map_zero, Multiset.prod_zero, one_mul,
        h.needle, Scale.token]
      rw [← p.g.needle h.law e (h.left.row.thread i)]
      simp only [Prism.needle, h.pilot]
  · rw [p.g.field_zero, smul_zero]

end Match
end Move

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Nature
