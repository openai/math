module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Band
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction -- internal
import Mathlib.Order.Filter.Germ.Basic -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Differential algebra on an internal open patch

Our WKB proof in V M3 involves a moderate amount of algebra with
differential operators, with both circle differentiation and slow
differentiation and exponent/weight bookkeeping. We do the algebra in a
ring of smooth germs which also enforces that all profiles involved are
exactly independent of the circle variable off the background oscillation
patches.
All smoothness is `C^n` for each fixed `n` (eventually, along the ultrafilter).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Set Filter Topology

@[expose] public section

/-- Extra circle variable. -/
abbrev Point := Base × ℝ

structure Patch where
  dom : ℋ (Set Base)
  /-- Where no profile is allowed to depend on the circle variable. -/
  still : ℋ (Set Base)
  dom_open : Ev (IsOpen dom)
  still_open : Ev (IsOpen still)

variable (P : Patch)

abbrev Patch.area [Cur] : Set Point := {x | x.1 ∈ P.dom}

/-- Circle variable, frozen in the still region. -/
def Firm (P : Patch) {A : Type} (f : ℋ (Point → A)) : Prop :=
  Ev (∀ x ∈ P.dom, ∀ t d, d = 2 * Real.pi ∨ x ∈ P.still →
    f (x, t+d) = f (x, t))

/-- Admissible profiles. -/
structure Fine (f : ℋ (Point → ℂ)) : Prop where
  reg (n : ℕ) : Ev (COn n f P.area)
  rigid : Firm P f

end

public section
variable (P : Patch)

theorem Patch.area_open : Ev (IsOpen P.area) := /-impl-/ by
  evt [P.dom_open] with h
  exact h.preimage continuous_fst

section
variable {P}
variable {A C D : Type} {f : ℋ (Point → A)} {g : ℋ (Point → C)}

theorem Firm.const (a : ℋ A) : Firm P (fun _ => a) := /-impl-/ Ev.all fun _ _ _ _ _ => rfl

theorem Firm.op (hf : Firm P f) (hg : Firm P g) (F : ℋ (A → C → D)) :
    Firm P (fun y => F (f y) (g y)) := /-impl-/ by
  evt [hf, hg] with h k
  intro x hx t d hd
  rw [h x hx t d hd, k x hx t d hd]

theorem Firm.map (hf : Firm P f) (F : ℋ (A → C)) : Firm P (fun y => F (f y)) := /-impl-/
  hf.op hf (fun a _ => F a)

theorem Firm.congr (hf : Firm P f) {g : ℋ (Point → A)} (he : Ev (EqOn g f P.area)) :
    Firm P g := /-impl-/ by
  evt [hf, he] with h k
  intro x hx t d hd
  rw [k hx, k hx, h x hx t d hd]

end

theorem Fine.const (c : ℋ ℂ) : Fine P (fun _ => c) := /-impl-/ by
  constructor
  · exact fun _ => Ev.all fun _ _ => CAt.const _
  · exact Firm.const _

/-! ## Ring structure

Realize as a subring in the filter of eventual truth on the patch.
-/

-- begin internal

private def along : Filter (Cur × Point) :=
  (curU : Filter Cur).bind fun i => (principal (@Patch.area P i)).map (Prod.mk i)

private def emit (f : ℋ (Point → ℂ)) : Filter.Germ (along P) ℂ :=
  .ofFun (fun y => @f y.1 y.2)

private theorem emit_eq {f g : ℋ (Point → ℂ)} :
    emit P f = emit P g ↔ Ev (∀ x ∈ P.area, f x = g x) :=
  Filter.Germ.coe_eq

private def nice : Subring (Filter.Germ (along P) ℂ) where
  carrier := {a | ∃ f : ℋ (Point → ℂ), Fine P f ∧ a = emit P f}
  zero_mem' := ⟨_, Fine.const P 0, rfl⟩
  one_mem' := ⟨_, Fine.const P 1, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨fun x => f x + g x, ?_, rfl⟩
    constructor
    · intro n
      evt [hf.reg n, hg.reg n] with a b
      exact fun x hx => (a x hx).add (b x hx)
    · exact hf.rigid.op hg.rigid (·+·)
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨fun x => f x * g x, ?_, rfl⟩
    constructor
    · intro n
      evt [hf.reg n, hg.reg n] with a b
      exact fun x hx => (a x hx).mul (b x hx)
    · exact hf.rigid.op hg.rigid (·*·)
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨fun x => -f x, ?_, rfl⟩
    constructor
    · intro n
      evt [hf.reg n] with a
      exact fun x hx => (a x hx).neg
    · exact hf.rigid.map (-·)

-- end internal

/-- Differential ring of profiles on the patch. -/
def Germ (P : Patch) : Type := /-impl-/ nice P

-- Hide the implementation of the instance.

@[instance_reducible] def germRing : CommRing (Germ P) := /-impl-/ by
  unfold Germ
  infer_instance
instance : CommRing (Germ P) := germRing P

variable {P}

namespace Germ

/-- A representative; within `P` determined up to eventual equality; outside arbitrary. -/
def rep (a : Germ P) : ℋ (Point → ℂ) := /-impl-/ a.property.choose

theorem fine (a : Germ P) : Fine P a.rep := /-impl-/ a.property.choose_spec.1

-- begin internal

private theorem val_eq (a : Germ P) : a.val = emit P a.rep := a.property.choose_spec.2

-- end internal

theorem eq_iff {a b : Germ P} :
    a = b ↔ Ev (∀ x ∈ P.area, a.rep x = b.rep x) := /-impl-/ by
  rw [← emit_eq, ← val_eq, ← val_eq]
  exact Subtype.ext_iff

/-- Wrap a raw profile as a germ. -/
def wrap {f : ℋ (Point → ℂ)} (hf : Fine P f) : Germ P := /-impl-/
  ⟨emit P f, _, hf, rfl⟩

/-- `a.Holds f` means `f` is a representative (eventually recovers `a` on the patch). -/
@[expose] def Holds (a : Germ P) (f : ℋ (Point → ℂ)) : Prop :=
  Ev (∀ x ∈ P.area, a.rep x = f x)

variable {a b : Germ P} {f g : ℋ (Point → ℂ)}

-- begin internal

private theorem holds : a.Holds f ↔ a.val = emit P f := by
  rw [val_eq, emit_eq]
  rfl

-- end internal

theorem wrap_eq (hf : Fine P f) : (wrap hf).Holds f := /-impl-/ holds.mpr rfl

theorem rep_zero : (0 : Germ P).Holds (fun _ => 0) := /-impl-/ holds.mpr rfl
theorem rep_one : (1 : Germ P).Holds (fun _ => 1) := /-impl-/ holds.mpr rfl
theorem rep_self (a : Germ P) : a.Holds a.rep := /-impl-/ Ev.all fun _ _ => rfl

theorem Holds.add (h : a.Holds f) (k : b.Holds g) :
    (a+b).Holds (fun x => f x + g x) := /-impl-/
  holds.mpr (congrArg₂ (· + ·) (holds.mp h) (holds.mp k))

theorem Holds.mul (h : a.Holds f) (k : b.Holds g) :
    (a*b).Holds (fun x => f x * g x) := /-impl-/
  holds.mpr (congrArg₂ (· * ·) (holds.mp h) (holds.mp k))

theorem Holds.neg (h : a.Holds f) : (-a).Holds (fun x => -f x) := /-impl-/
  holds.mpr (congrArg Neg.neg (holds.mp h))

theorem Holds.sub (h : a.Holds f) (k : b.Holds g) :
    (a-b).Holds (fun x => f x - g x) := /-impl-/
  holds.mpr (congrArg₂ (· - ·) (holds.mp h) (holds.mp k))

theorem rep_add (a b : Germ P) : (a+b).Holds (fun x => a.rep x + b.rep x) := /-impl-/
  a.rep_self.add b.rep_self

theorem rep_mul (a b : Germ P) : (a*b).Holds (fun x => a.rep x * b.rep x) := /-impl-/
  a.rep_self.mul b.rep_self

theorem rep_neg (a : Germ P) : (-a).Holds (fun x => -a.rep x) := /-impl-/
  a.rep_self.neg

theorem rep_sub (a b : Germ P) : (a-b).Holds (fun x => a.rep x - b.rep x) := /-impl-/
  a.rep_self.sub b.rep_self

theorem Holds.congr (h : a.Holds f)
    (k : Ev (∀ x ∈ P.area, f x = g x)) : a.Holds g := /-impl-/ by
  evt [h, k]
  exact fun x hx => (h x hx).trans (k x hx)

theorem Holds.eq (h : a.Holds f) (k : b.Holds f) : a = b := /-impl-/ by
  apply eq_iff.mpr
  evt [h, k]
  exact fun x hx => (h x hx).trans (k x hx).symm

theorem Holds.sum {ι : Type} {a : ι → Germ P} {f : ℋ (ι → Point → ℂ)}
    (h : ∀ i, (a i).Holds (f i)) (s : Finset ι) :
    (∑ i ∈ s, a i).Holds (fun x => ∑ i ∈ s, f i x) := /-impl-/ by
  rw [← sum_fn₂]
  exact sum_induction₂ Holds Holds.add rep_zero fun i _ => h i

theorem Holds.near {y : ℋ Point} {a : Germ P} {f : ℋ (Point → ℂ)}
    (h : a.Holds f) (hy : Ev (y ∈ P.area)) :
    Ev (a.rep =ᶠ[𝓝 y] f) := /-impl-/ by
  evt [h, hy, P.area_open] with h hy o
  exact (o.eventually_mem hy).mono h

/-! ## Scalars (including families of scalars) -/

/-- Constant profile. -/
def c (r : ℋ ℂ) : Germ P := /-impl-/ wrap (Fine.const P r)

theorem rep_c (r : ℋ ℂ) : (c r : Germ P).Holds (fun _ => r) := /-impl-/ wrap_eq _

@[simp] theorem c_zero : c 0 = (0 : Germ P) := /-impl-/ (rep_c _).eq rep_zero
@[simp] theorem c_one : c 1 = (1 : Germ P) := /-impl-/ (rep_c _).eq rep_one

theorem c_eq {r s : ℋ ℂ} (h : Ev (r = s)) : c r = (c s : Germ P) := /-impl-/ by
  apply (rep_c _).eq
  apply (rep_c _).congr
  evt [h]
  exact fun _ _ => h.symm

theorem c_mul (r s : ℋ ℂ) : (c (r*s) : Germ P) = c r * c s := /-impl-/
  (rep_c _).eq ((rep_c _).mul (rep_c _))

theorem c_add (r s : ℋ ℂ) : (c (r+s) : Germ P) = c r + c s := /-impl-/
  (rep_c _).eq ((rep_c _).add (rep_c _))

theorem c_neg (r : ℋ ℂ) : (c (-r) : Germ P) = -(c r) := /-impl-/
  (rep_c _).eq ((rep_c _).neg)

/-- Scalar imaginary unit. -/
abbrev ι : Germ P := c Complex.I

@[simp] theorem ι_mul : (ι : Germ P) * ι = -1 := /-impl-/ by
  rw [ι, ← c_mul, Complex.I_mul_I, c_neg, c_one]

/-- Scalars as germs. -/
@[expose] def scalar : ℂ →+* Germ P where
  toFun r := c r
  map_zero' := c_zero
  map_one' := c_one
  map_mul' _ _ := c_mul ..
  map_add' _ _ := c_add ..

instance : Algebra ℚ (Germ P) :=
  RingHom.toAlgebra (scalar.comp (algebraMap ℚ ℂ))

@[simp] theorem c_ofNat (n : ℕ) [n.AtLeastTwo] :
    c ofNat(n) = (ofNat(n) : Germ P) := /-impl-/ map_ofNat scalar n

end Germ

/-! ## Derivatives -/

abbrev Ix := (Unit ⊕ Fin 4) ⊕ Unit

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Firm.pd {f : ℋ (Point → E)} (hf : Firm P f) (i : Ix) :
    Firm P (pd i f) := /-impl-/ by
  evt [P.dom_open, P.still_open, hf] with od os hr
  intro x hx θ d hd
  have hs : ∀ᶠ y in 𝓝 (x, θ), d = 2 * Real.pi ∨ y.1 ∈ P.still := by
    rcases hd with h|h
    · exact .of_forall fun _ => Or.inl h
    · exact (continuous_fst.continuousAt.eventually (os.eventually_mem h)).mono fun _ => Or.inr
  have he : (fun y : Point => f (y+(0, d))) =ᶠ[𝓝 (x, θ)] f := by
    filter_upwards [hs, continuous_fst.continuousAt.eventually (od.eventually_mem hx)]
      with ⟨z, t⟩ k m
    simpa using hr z m t d k
  rw [← pd_congr i he, StableAttractors.pd, StableAttractors.pd, fderiv_comp_add_right]
  simp

/-- Circle derivative vanishes on a constant fiber. -/
theorem no_spin {f : Point → E} {y : Base} (h : ∀ t u, f (y, t) = f (y, u)) (t : ℝ) :
    pd (.inr ()) f (y, t) = 0 := /-impl-/ by
  by_cases d : DifferentiableAt ℝ f (y, t)
  · rw [pd_inr _ d, show (fun u => f (y, u)) = fun _ => f (y, t) from funext (h · t), pd_const]
  · rw [pd, fderiv_zero_of_not_differentiableAt d]
    rfl

theorem Firm.frozen {f : ℋ (Point → E)} (h : Firm P f) :
    Ev (∀ x ∈ P.area, x.1 ∈ P.still → StableAttractors.pd (.inr ()) f x = 0) := /-impl-/ by
  evt [h]
  rintro ⟨y, t⟩ hy hs
  exact no_spin (fun a b => by simpa using h y hy b (a-b) (.inr hs)) t

end

-- begin internal

private theorem Fine.diff {f : ℋ (Point → ℂ)} (hf : Fine P f) (i : Ix) :
    Fine P (pd i f) := by
  constructor
  · intro n
    evt [hf.reg (n+1)] with h
    exact h.pd _ (by simp)
  · exact hf.rigid.pd _

-- end internal

namespace Germ

/-- Partial derivative. -/
def dif (i : Ix) (a : Germ P) : Germ P := /-impl-/ wrap (a.fine.diff i)

theorem rep_dif (i : Ix) (a : Germ P) : (a.dif i).Holds (pd i a.rep) := /-impl-/ wrap_eq _

theorem Holds.dif {a : Germ P} {f : ℋ (Point → ℂ)} (h : a.Holds f) (i : Ix) :
    (a.dif i).Holds (pd i f) := /-impl-/ by
  apply (rep_dif _ _).congr
  evt [P.area_open, h] with op he
  exact fun x hx => pd_congr _ ((op.eventually_mem hx).mono he)

theorem rep_reg (a : Germ P) (n : ℕ) : Ev (COn n a.rep P.area) := /-impl-/ a.fine.reg n

theorem rep_c1 (a : Germ P) : Ev (∀ x ∈ P.area, DifferentiableAt ℝ a.rep x) := /-impl-/ by
  have h := a.rep_reg 1
  evt [h]
  exact fun x hx => (h x hx).diff1

variable (i : Ix) (a b : Germ P)

@[simp] theorem dif_c (r : ℋ ℂ) : dif i (c r : Germ P) = 0 := /-impl-/
  ((rep_c r).dif i).eq (rep_zero.congr (Ev.all fun _ _ => (pd_const i _).symm))

@[simp] theorem dif_add : dif i (a+b) = dif i a + dif i b := /-impl-/ by
  apply ((rep_add _ _).dif i).eq
  apply ((rep_dif i a).add (rep_dif i b)).congr
  evt [a.rep_c1, b.rep_c1] with h k
  exact fun x hx => (pd_add i (h x hx) (k x hx)).symm

theorem dif_mul : dif i (a*b) = dif i a * b + a * dif i b := /-impl-/ by
  apply ((rep_mul _ _).dif i).eq
  apply (((rep_dif i a).mul (rep_self b)).add ((rep_self a).mul (rep_dif i b))).congr
  evt [a.rep_c1, b.rep_c1] with h k
  exact fun x hx => (pd_mul i (h x hx) (k x hx)).symm

@[simp] theorem dif_zero : dif i (0 : Germ P) = 0 := /-impl-/ by
  rw [← c_zero, dif_c, c_zero]
@[simp] theorem dif_one : dif i (1 : Germ P) = 0 := /-impl-/ c_one ▸ dif_c _ _

@[simp] theorem dif_ofNat (i : Ix) (n : ℕ) [n.AtLeastTwo] :
    dif i (ofNat(n) : Germ P) = 0 := /-impl-/ by rw [← c_ofNat, dif_c]

@[simp] theorem dif_ι (i : Ix) : dif i (ι : Germ P) = 0 := /-impl-/ dif_c _ _

-- begin internal

private def delta (i : Ix) : Germ P →+ Germ P where
  toFun := dif i
  map_zero' := dif_zero i
  map_add' := dif_add i

-- end internal

@[simp] theorem dif_neg : dif i (-a) = -dif i a := /-impl-/ map_neg (delta i) _

@[simp] theorem dif_sub : dif i (a-b) = dif i a - dif i b := /-impl-/ map_sub (delta i) _ _

theorem dif_sum {ι : Type} (s : Finset ι) (f : ι → Germ P) :
    dif i (∑ k ∈ s, f k) = ∑ k ∈ s, dif i (f k) := /-impl-/ map_sum (delta i) _ _

theorem dif_comm (i j : Ix) (a : Germ P) : dif i (dif j a) = dif j (dif i a) := /-impl-/ by
  symm
  apply ((rep_dif i a).dif j).eq
  apply ((rep_dif j a).dif i).congr
  have h := a.rep_reg 2
  evt [h]
  exact fun x hx => pd_comm _ _ (h x hx)

/-- Circle derivative. -/
abbrev wheel := dif (P := P) (.inr ())
abbrev dx (j : Fin 4) := dif (P := P) (.inl (.inr j))
abbrev ds := dif (P := P) (.inl (.inl ()))

theorem rep_der (a : Germ P) :
    Ev (∀ x ∈ P.dom, ∀ t, HasDerivAt (fun z => a.rep (x, z)) (a.wheel.rep (x, t)) t) := /-impl-/ by
  evt [a.rep_c1, rep_dif (.inr ()) a] with h k
  intro x hx t
  rw [wheel, k _ hx]
  exact (h (x, t) hx).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

/-! ## Conjugation -/

open scoped ComplexConjugate

/-- Complex conjugation. -/
def cc (a : Germ P) : Germ P := /-impl-/
  wrap (f := fun x => conj (a.rep x)) (by
    constructor
    · intro n
      evt [a.rep_reg n] with h
      exact fun x hx => (h x hx).clm Complex.conjCLE.toContinuousLinearMap
    · exact a.fine.rigid.map conj)

theorem rep_cc : a.cc.Holds (fun x => conj (a.rep x)) := /-impl-/ wrap_eq _

theorem Holds.cc {a : Germ P} {f : ℋ (Point → ℂ)} (h : a.Holds f) :
    a.cc.Holds (fun x => conj (f x)) := /-impl-/ by
  apply a.rep_cc.congr
  evt [h]
  exact fun x hx => congrArg _ (h x hx)

theorem cc_mul : (a*b).cc = a.cc*b.cc := /-impl-/
  (a.rep_cc.mul b.rep_cc).eq ((rep_mul _ _).cc.congr (Ev.all fun _ _ => map_mul ..)) |>.symm

theorem cc_add : (a+b).cc = a.cc+b.cc := /-impl-/
  (a.rep_cc.add b.rep_cc).eq ((rep_add _ _).cc.congr (Ev.all fun _ _ => map_add ..)) |>.symm

@[simp] theorem cc_c (r : ℋ ℂ) : (c r : Germ P).cc = c (conj r) := /-impl-/
  (rep_c _).cc.eq (rep_c _)

@[simp] theorem dif_cc : dif i a.cc = (dif i a).cc := /-impl-/ by
  symm
  apply (rep_dif i a).cc.eq
  apply (a.rep_cc.dif i).congr
  evt [a.rep_c1] with h
  intro x hx
  exact pd_of i (Complex.conjCLE.hasFDerivAt.comp x (h x hx).hasFDerivAt)

@[simp] theorem cc_twice : a.cc.cc = a := /-impl-/ by
  apply (a.rep_cc.cc.congr (Ev.all fun _ _ => starRingEnd_self_apply _)).eq
  exact rep_self _

-- real-valued representative

theorem real_rep (h : a.cc = a) : Ev (∀ x ∈ P.area, (a.rep x).im = 0) := /-impl-/ by
  have h' := a.rep_cc; rw [h] at h'
  evt [h']
  exact fun x hx => Complex.conj_eq_iff_im.mp (h' x hx).symm

-- begin internal

private def conjMap : Germ P →+* Germ P where
  toFun := cc
  map_mul' := cc_mul
  map_add' := cc_add
  map_zero' := by rw [← c_zero, cc_c]; simp
  map_one' := by rw [← c_one, cc_c]; simp

-- end internal

@[simp] theorem cc_zero : cc (0 : Germ P) = 0 := /-impl-/ map_zero conjMap
@[simp] theorem cc_one : cc (1 : Germ P) = 1 := /-impl-/ map_one conjMap
@[simp] theorem cc_neg : cc (-a) = -cc a := /-impl-/ map_neg conjMap a
@[simp] theorem cc_sub : cc (a-b) = cc a - cc b := /-impl-/ map_sub conjMap a b

@[simp] theorem cc_sum {ι : Type} (s : Finset ι) (f : ι → Germ P) :
    cc (∑ i ∈ s, f i) = ∑ i ∈ s, cc (f i) := /-impl-/
  map_sum conjMap f s

theorem cc_ofReal (r : ℋ ℝ) : cc (c (Complex.ofReal r)) = (c (Complex.ofReal r) : Germ P) := /-impl-/ by
  simp

@[simp] theorem cc_ι : (ι : Germ P).cc = -ι := /-impl-/ by
  rw [ι, cc_c, Complex.conj_I, c_neg]

/-! ## Differential ideals -/

/-- Vanishing over `S`, e.g. outside an amplitude tube. Differential ideal when open. -/
@[expose] def Off (S : ℋ (Set Base)) (a : Germ P) : Prop :=
  Ev (∀ x ∈ P.area, x.1 ∈ S → a.rep x = 0)

variable {a b : Germ P} {S : ℋ (Set Base)}

theorem Holds.off {f : ℋ (Point → ℂ)} (h : a.Holds f)
    (g : Ev (∀ x ∈ P.area, x.1 ∈ S → f x = 0)) : Off S a := /-impl-/ by
  evt [h, g]
  exact fun x hx k => (h x hx).trans (g x hx k)

@[simp] theorem Off.zero : Off S (0 : Germ P) := /-impl-/ rep_zero.off (Ev.all fun _ _ _ => rfl)

theorem Off.add (h : Off S a) (k : Off S b) : Off S (a+b) := /-impl-/ by
  apply (rep_add ..).off
  evt [h, k]
  intro x hx s
  rw [h x hx s, k x hx s, add_zero]

theorem Off.neg (h : Off S a) : Off S (-a) := /-impl-/ by
  apply (rep_neg ..).off
  evt [h]
  intro x hx s
  rw [h x hx s, neg_zero]

theorem Off.sub (h : Off S a) (k : Off S b) : Off S (a-b) := /-impl-/ by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Off.mul (h : Off S a) (b : Germ P) : Off S (a*b) := /-impl-/ by
  apply (rep_mul ..).off
  evt [h]
  intro x hx s
  rw [h x hx s, zero_mul]

theorem Off.mul_left (h : Off S a) (b : Germ P) : Off S (b*a) := /-impl-/ by
  rw [mul_comm]
  exact h.mul b

theorem Off.dif (h : Off S a) (o : Ev (IsOpen S)) (i : Ix) : Off S (a.dif i) := /-impl-/ by
  apply (rep_dif ..).off
  evt [h, o, P.area_open] with h o d
  intro x hx s
  refine (pd_congr i ?_).trans (pd_const i 0)
  filter_upwards [d.eventually_mem hx, continuous_fst.continuousAt.eventually (o.eventually_mem s)]
    with y hy sy using h y hy sy

theorem Off.sum {ι : Type} (s : Finset ι) (f : ι → Germ P)
    (h : ∀ i, Off S (f i)) : Off S (∑ i ∈ s, f i) := /-impl-/
  Finset.sum_induction f (Off S) (fun _ _ => Off.add) Off.zero (fun i _ => h i)

theorem Off.cover (h : Off S a) (k : Off Sᶜ a) : a = 0 := /-impl-/ by
  apply eq_iff.mpr
  evt [h, k, @rep_zero P] with h k z
  intro x hx
  rw [z x hx]
  exact by_cases (h x hx) (k x hx)

theorem Off.either (h : Off S a) (k : Off Sᶜ b) : a*b = 0 := /-impl-/
  (h.mul b).cover (k.mul_left a)

theorem Off.cc (k : Off S a) : Off S a.cc := /-impl-/ by
  apply a.rep_cc.off
  evt [k]
  intro x hx s
  rw [k x hx s, map_zero]

theorem Off.all (h : Off univ a) : a = 0 := /-impl-/ by
  apply (rep_self a).eq
  apply rep_zero.congr
  evt [h]
  exact fun x hx => (h x hx trivial).symm

theorem wheel_still (a : Germ P) : Off P.still (wheel a) := /-impl-/ by
  exact (rep_dif ..).off a.fine.rigid.frozen

end Germ

namespace Germ

/-- Real-valued reading of a germ. -/
@[expose] def Reads {P : Patch} (a : Germ P) (f : ℋ (Point → ℝ)) : Prop :=
  a.Holds fun y => Complex.ofReal (f y)

namespace Reads
variable {f g : ℋ (Point → ℝ)}
variable {a b : Germ P}

lemma holds (h : Reads a f) : a.Holds (fun y => Complex.ofReal (f y)) := /-impl-/ h

lemma real (h : Reads a f) : cc a = a := /-impl-/
  h.holds.cc.eq (h.holds.congr (Ev.all fun _ _ => by simp))

lemma eq (h : Reads a f) (k : Reads b f) : a = b := /-impl-/ h.holds.eq k

lemma congr (h : Reads a f) (k : Ev (∀ y ∈ P.area, f y = g y)) : Reads a g := /-impl-/
  h.holds.congr (k.mono fun e y hy => by rw [e y hy])

lemma off (h : Reads a f) {S : ℋ (Set Base)} (k : Ev (∀ y ∈ P.area, y.1 ∈ S → f y = 0)) :
    Off S a := /-impl-/
  h.holds.off (k.mono fun e y hy z => by rw [e y hy z, Complex.ofReal_zero])

lemma zero : Reads (0 : Germ P) (fun _ => 0) := /-impl-/
  rep_zero.congr (Ev.all fun _ _ => by simp)

lemma one : Reads (1 : Germ P) (fun _ => 1) := /-impl-/
  rep_one.congr (Ev.all fun _ _ => by simp)

lemma add (h : Reads a f) (k : Reads b g) : Reads (a+b) (fun y => f y + g y) := /-impl-/
  (h.holds.add k).congr (Ev.all fun _ _ => by simp)

lemma sub (h : Reads a f) (k : Reads b g) : Reads (a-b) (fun y => f y - g y) := /-impl-/
  (h.holds.sub k).congr (Ev.all fun _ _ => by simp)

lemma mul (h : Reads a f) (k : Reads b g) : Reads (a*b) (fun y => f y * g y) := /-impl-/
  (h.holds.mul k).congr (Ev.all fun _ _ => by simp)

lemma two : Reads (2 : Germ P) (fun _ => 2) := /-impl-/ by
  simpa only [one_add_one_eq_two] using (Reads.one (P := P)).add one

lemma sum {ι : Type} [Fintype ι] {a : ι → Germ P} {f : ℋ (ι → Point → ℝ)}
    (h : ∀ i, Reads (a i) (f i)) :
    Reads (∑ i, a i) (fun y => ∑ i, f i y) := /-impl-/
  (Holds.sum (f := fun i y => Complex.ofReal (f i y)) h _).congr
    (Ev.all fun _ _ => by simp)

lemma diff (h : Reads a f) :
    Ev (∀ y ∈ P.area, DifferentiableAt ℝ f y) := /-impl-/ by
  evt [a.rep_c1, h.holds, P.area_open] with d e o
  intro y hy
  refine ((Complex.reCLM.differentiableAt).comp y (d y hy)).congr_of_eventuallyEq ?_
  filter_upwards [o.mem_nhds hy] with z hz
  simp [e z hz]

lemma pd (h : Reads a f) (i : Ix) : Reads (dif i a) (pd i f) := /-impl-/
  (h.holds.dif i).congr (h.diff.mono fun d y hy => pd_clm i Complex.ofRealCLM (d y hy))

end Reads
end Germ

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
