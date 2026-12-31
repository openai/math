module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Laurent neck theory

API for Laurent neck expansions (`Both`), including:

* coefficient recovery and sharp estimates by sentinel values;
* scaling, splitting, profiles;
* algebra, completeness, Euler calculus.

The log coefficients belong to a closed-disc algebra (`Tate`), for which we
also provide calculus, in particular nilpotence and inversion results for
the indicial equations.

## API
Class contracts here:
* `TateTheory`: log-coefficient calculus;
* `ExpansionTheory`: bijection, estimates, linear and Euler operations;
* `NeckTheory`: completeness and nonlinear calculus, scaling/splitting.

Below those are more rules (in particular the algebra convenience rules,
and `Both.sentinel`). Note that `End` is an abbreviation; its lemmas are
also under `Both` and accessible by the same dot notation.

See `Family` for joint liftability, arc families, integration, and primitives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Filter

section

variable [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A]

/-- Closed unit disk (also log-variable domain). -/
def logDisk : Set K := {z | Price 0 z}

theorem mem_logDisk {z : K} : z ∈ logDisk ↔ Price 0 z := Iff.rfl

theorem delta_subset_logDisk : delta ⊆ logDisk := fun _ hz => High.price hz

/-- Sentinel condition for a bound near the outer side of the common end:
any weaker bound holds for sufficiently small (still positive) valuation of
the outer variable `x`. -/
def OuterCheck (e : K) (p : ℝ) (f : K → A) : Prop :=
  ∀ q < p, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ belt e, ¬ Price r x → Price q (f x)

/-- As `OuterCheck`, at the inner side `y = e / x`. -/
def InnerCheck (e : K) (p : ℝ) (f : K → A) : Prop :=
  ∀ q < p, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ belt e, ¬ Price r (e / x) → Price q (f x)

/-- Radial Euler derivative. -/
def euler (f : K → A) (x : K) : A := difZ f x x

/-- Log-coefficient action of the Euler derivative, with `k` the degree. -/
def indicial (k : K) (g : K → A) (z : K) : A := k • g z + difZ g z 1

/-- Invertible-indicial parameter for Tate functions; also allowing
`k = 0` (primitive), for which the constant of integration will be fixed. -/
def RootOK (k : K) : Prop := Price 0 k ∧ Price 0 k⁻¹

open Classical in
/-- Solution on the log disk of `(k + ∂) h = g`, normalized to vanish at 0
when `k = 0`. Set to zero off disk. For Tate `g` and `RootOK k`. -/
@[no_expose] def unslope (k : K) (g : K → A) (z : K) : A :=
  if Price 0 z then
    Classical.epsilon
      (fun h => Tate h ∧ Set.EqOn (indicial k h) g logDisk ∧ (k = 0 → h 0 = 0)) z
  else 0

theorem unslope_off {k z : K} {g : K → A} (hz : ¬ Price 0 z) : unslope k g z = 0 :=
  ite_eq_right hz

theorem unslope_spec {k : K} {g : K → A}
    (h : ∃ f, Tate f ∧ Set.EqOn (indicial k f) g logDisk ∧ (k = 0 → f 0 = 0)) :
    ∃ f, (Tate f ∧ Set.EqOn (indicial k f) g logDisk ∧ (k = 0 → f 0 = 0)) ∧
      Set.EqOn (unslope k g) f logDisk :=
  ⟨_, Classical.epsilon_spec h, fun _ hz => ite_eq_left hz⟩

end

local macro "∀cart " A:ident ", " e:term : term =>
  `(∀ {$A : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A], $e)

/-- Single variable derivative, e.g. in the log coordinate. -/
abbrev prime [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    (g : K → A) (z : K) := difZ g z 1

/-! ## Tate theory -/

class TateTheory : Prop where
  -- Analytic
  bound : ∀ [Zoom], ∀cart A, ∀ {g : K → A},
    Tate g → ∃ p : ℝ, ∀ z : K, Price 0 z → Price p (g z)
  hol : ∀ [Zoom], ∀cart A, ∀ {g : K → A}, Tate g → Hol g logDisk

  -- Taylor series and stronger rigidity
  taylor : ∀ [Zoom], ∀cart A, ∀ {g : K → A}, Tate g →
    ∀ p, ∀ᶠ n in atTop, ∀ z : K, Price 0 z →
      Price p (g z - ∑ k ∈ Finset.range n, z ^ k • coeffZ g k)
  /-- If a bound holds on the smaller open disk it holds throughout. -/
  sentinel : ∀ [Zoom], ∀cart A, ∀ {g : K → A} {p : ℝ}, Tate g →
    (∀ z ∈ delta, Price p (g z)) → ∀ z : K, Price 0 z → Price p (g z)
  /-- Equivalently one can synthesize a Tate function by an arbitrary
  convergent series (coefficient bound tending to infinity). -/
  of_series : ∀ [Zoom], ∀cart A, ∀ {a : ℕ → A}, Convs a 0 →
    ∃ g : K → A, Tate g ∧ coeffZ g = a
  of_approx : ∀ [Zoom], ∀cart A, ∀ {f : K → A},
    (∀ p : ℝ, ∃ g : K → A, Tate g ∧ ∀ z : K, Price 0 z → Price p (f z - g z)) → Tate f

  -- Algebra
  id : ∀ [Zoom], Tate (fun z : K => z)
  add : ∀ [Zoom], ∀cart A, ∀ {f g : K → A},
    Tate f → Tate g → Tate (fun z => f z + g z)
  smul : ∀ [Zoom], ∀cart A, ∀ {f : K → K} {g : K → A},
    Tate f → Tate g → Tate (fun z => f z • g z)
  linear : ∀ [Zoom], ∀cart A, ∀cart B, ∀ {f : K → A},
    Tate f → ∀ L : A →ₗ[K] B, Tate (fun z => L (f z))
  comp : ∀ [Zoom], ∀cart A, ∀ {g : K → A} {f : K → K},
    Tate g → Tate f → Set.MapsTo f logDisk logDisk → Tate (fun z => g (f z))

  -- Differential
  deriv : ∀ [Zoom], ∀cart A, ∀ {g : K → A}, Tate g → Tate (prime g)
  price_deriv : ∀ [Zoom], ∀cart A, ∀ {g : K → A} {p : ℝ},
    Tate g → (∀ z : K, Price 0 z → Price p (g z)) →
    ∀ z : K, Price 0 z → Price p (prime g z)
  /-- Nilpotence mod any price. -/
  nil : ∀ [Zoom], ∀cart A, ∀ {g : K → A}, Tate g →
    ∀ p, ∀ᶠ n : ℕ in atTop, ∀ z : K, Price 0 z → Price p (prime^[n] g z)

  intCast : ∀ [Zoom] (k : ℤ), RootOK k
  price_of_indicial : ∀ [Zoom], ∀cart A, ∀ {g : K → A} {p : ℝ} {k : K},
    Tate g → RootOK k →
    (∀ z : K, Price 0 z → Price p (indicial k g z)) →
    (k = 0 → Price p (g 0)) →
    ∀ z : K, Price 0 z → Price p (g z)
  tate_unslope : ∀ [Zoom], ∀cart A, ∀ {g : K → A} {k : K},
    Tate g → RootOK k → Tate (unslope k g)
  indicial_unslope : ∀ [Zoom], ∀cart A, ∀ {g : K → A} {k : K},
    Tate g → RootOK k → Set.EqOn (indicial k (unslope k g)) g logDisk
  unslope_zero_zero : ∀ [Zoom], ∀cart A, ∀ {g : K → A},
    Tate g → unslope 0 g 0 = 0

namespace Tate
export TateTheory (bound hol taylor sentinel of_series of_approx
  id add smul linear comp deriv price_deriv nil
  price_of_indicial tate_unslope indicial_unslope unslope_zero_zero)
end Tate
namespace RootOK
export TateTheory (intCast)
end RootOK

/-! ## Expansion and recovery -/

class ExpansionTheory : Prop where
  -- Synthesis and bijection
  convs_trunc : ∀ [Zoom], ∀cart A, ∀ {a : ℤ → K → A} {e x : K},
    Table a → x ∈ belt e → Convs (fun n => trunc e a n x) (synth e a x)
  table : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A},
    Both e f → Table (coeff e f)
  synth_coeff : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A},
    Both e f → Set.EqOn (synth e (coeff e f)) f (belt e)
  coeff_synth : ∀ [Zoom], ∀cart A, ∀ {a : ℤ → K → A} {e : K},
    Table a → Gap e → ∀ {j : ℤ}, (0 ≤ j ∨ e ≠ 0) →
    Set.EqOn (coeff e (synth e a) j) (a j) logDisk
  coeff_congr : ∀ [Zoom], ∀cart A, ∀ {e : K} {f g : K → A},
    Both e f → Set.EqOn f g (belt e) → coeff e f = coeff e g

  -- Estimates and rigidity
  bound : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A},
    Both e f → ∃ p : ℝ, ∀ x ∈ belt e, Price p (f x)

  price_iff : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A} {p : ℝ},
    Both e f →
    ((∀ x ∈ belt e, Price p (f x)) ↔ ∀ j z, Price p (coeff e f j z))
  price_outer_coeff : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A} {p : ℝ},
    Both e f → OuterCheck e p f →
    ∀ {j : ℤ}, 0 ≤ j → ∀ z, Price p (coeff e f j z)
  price_inner_coeff : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A} {p : ℝ},
    Both e f → InnerCheck e p f →
    ∀ {j : ℤ}, j < 0 → ∀ z, Price p (coeff e f j z)
  /-- Even a check in one relative disk estimates all coefficients,
  now weighted. -/
  window : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A} {p : ℝ} {x : K},
    Both e f → x ∈ belt e → (∀ t ∈ delta, Price p (f (x * (1 + t)))) →
    ∀ j z, Price p (monom e x j • coeff e f j z)
  price_sub_trunc : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A} {p : ℝ},
    Both e f → (∀ x ∈ belt e, Price p (f x)) →
    ∀ {x : K}, x ∈ belt e → ∀ {r : ℝ}, Price r x → Price r (e / x) →
    ∀ n : ℕ, Price (p + n*r) (f x - trunc e (coeff e f) n x)

  -- Local differential
  arc : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A} {x : K},
    Both e f → x ∈ belt e → Arc (fun t : K => f (x * (1 + t)))
  holAt : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A} {x : K},
    Both e f → x ∈ belt e → HolAt f x
  both_euler : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A},
    Both e f → Both e (euler f)
  coeff_euler : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A},
    Both e f → ∀ j : ℤ,
    Set.EqOn (coeff e (euler f) j) (indicial j (coeff e f j)) logDisk

  -- Linear structure
  add : ∀ [Zoom], ∀cart A, ∀ {e : K} {f g : K → A},
    Both e f → Both e g → Both e (fun x => f x + g x)
  coeff_add : ∀ [Zoom], ∀cart A, ∀ {e : K} {f g : K → A},
    Both e f → Both e g →
    ∀ j z, coeff e (fun x => f x + g x) j z = coeff e f j z + coeff e g j z
  linear : ∀ [Zoom], ∀cart A, ∀cart B, ∀ {e : K} {f : K → A},
    Both e f → ∀ L : A →ₗ[K] B, Both e (fun x => L (f x))
  coeff_linear : ∀ [Zoom], ∀cart A, ∀cart B, ∀ {e : K} {f : K → A},
    Both e f → ∀ (L : A →ₗ[K] B) j z,
    coeff e (fun x => L (f x)) j z = L (coeff e f j z)

  -- Single term
  term : ∀ [Zoom], ∀cart A, ∀ {g : K → A} {e : K},
    Tate g → Gap e → ∀ j : ℤ, Both e (fun x => monom e x j • g (K.log x))
  coeff_term : ∀ [Zoom], ∀cart A, ∀ {g : K → A} {e : K},
    Tate g → Gap e → ∀ (j : ℤ) {k : ℤ}, (0 ≤ k ∨ e ≠ 0) → ∀ {z : K}, Price 0 z →
    coeff e (fun x => monom e x j • g (K.log x)) k z = if k = j then g z else 0

namespace Table
export ExpansionTheory (convs_trunc coeff_synth)
end Table

namespace Both
export ExpansionTheory
  (table synth_coeff coeff_congr bound price_iff price_outer_coeff price_inner_coeff
   window price_sub_trunc arc holAt both_euler coeff_euler add coeff_add linear coeff_linear)
end Both

namespace Tate
export ExpansionTheory (term coeff_term)
end Tate

/-! ## Operations on necks -/

class NeckTheory : Prop where
  -- Algebra and closure
  /-- Boundedness plus uniform approximation on closed subannuli suffices. -/
  of_approx : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A},
    (∃ p : ℝ, ∀ x ∈ belt e, Price p (f x)) →
    (∀ r : ℝ, 0 < r → ∀ q : ℝ, ∃ g, Both e g ∧
      ∀ x ∈ belt e, Price r x → Price r (e / x) → Price q (f x - g x)) →
    Both e f

  smul : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → K} {g : K → A},
    Both e f → Both e g → Both e (fun x => f x • g x)

  -- Scaling
  /-- Substitute `u*x` and `v*(d/x)` for outer and inner radius.
  The new expansion is at gap `d`. -/
  scale : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A} {d u v : K},
    Both e f → Gap d → e = u * v * d → 0 < u → Price 0 u → Price 0 v →
    Both d (fun x => f (u*x))
  coeff_scale : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A} {d u v : K},
    Both e f → Gap d → e = u * v * d → 0 < u → Price 0 u → Price 0 v →
    ∀ (j : ℤ) {z : K}, Price 0 z →
    coeff d (fun x => f (u*x)) j z =
      (if 0 ≤ j then u ^ j.toNat else v ^ (-j).toNat) • coeff e f j (K.log u + z)
  reflect : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A},
    Both e f → 0 < e → Both e (fun y => f (e / y))

  coeff_reflect : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A},
    Both e f → 0 < e → ∀ (j : ℤ) {z : K}, Price 0 z →
    coeff e (fun y => f (e / y)) j z = coeff e f (-j) (K.log e - z)

  -- Profiles
  end_outer : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A},
    Both e f → End (outer e f)
  coeff_outer : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A},
    Both e f → ∀ {j : ℤ}, 0 ≤ j → coeff 0 (outer e f) j = coeff e f j
  split_tail : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A},
    Both e f → ∀ {x : K}, 0 < x → High 0 (e / x) →
    f x = outer e f x + innerTail e f x
  /-- Split into two profiles, subtracting common constant-log term. -/
  split : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A},
    Both e f → 0 < e → ∀ {x : K}, 0 < x →
    f x = outer e f x + outer e (fun y => f (e / y)) (e / x) - coeff e f 0 (K.log x)

  price_sub_outer : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A} {p : ℝ},
    Both e f → (∀ x ∈ belt e, Price p (f x)) →
    ∀ {x : K} {r : ℝ}, 0 < x → High 0 (e / x) → Price r (e / x) →
    Price (p + r) (f x - outer e f x)
  outer_scale : ∀ [Zoom], ∀cart A, ∀ {e : K} {f : K → A} {d u v : K},
    Both e f → Gap d → e = u * v * d → 0 < u → Price 0 u → Price 0 v →
    ∀ {x : K}, 0 < x → outer d (fun z => f (u*z)) x = outer e f (u*x)

  -- Single end
  of_arc : ∀ [Zoom], ∀cart A, ∀ {f : K → A},
    Arc f → (∃ p : ℝ, ∀ x ∈ delta, Price p (f x)) → End f
  coeff_of_arc : ∀ [Zoom], ∀cart A, ∀ {f : K → A},
    Arc f → (∃ p : ℝ, ∀ x ∈ delta, Price p (f x)) →
    ∀ (j : ℕ) {z : K}, Price 0 z → coeff 0 f j z = coeffZ f j

  end_shift : ∀ [Zoom], ∀cart A, ∀ {f : K → A}, End f →
    End (fun x => x⁻¹ • (f x - coeff 0 f 0 (K.log x)))
  coeff_shift : ∀ [Zoom], ∀cart A, ∀ {f : K → A}, End f →
    ∀ {j : ℤ}, 0 ≤ j →
    coeff 0 (fun x => x⁻¹ • (f x - coeff 0 f 0 (K.log x))) j = coeff 0 f (j+1)
  coeff_zero_smul : ∀ [Zoom], ∀cart A, ∀ {f : K → K} {g : K → A},
    End f → End g → ∀ z : K,
    coeff 0 (fun x => f x • g x) 0 z = coeff 0 f 0 z • coeff 0 g 0 z

namespace Both
export NeckTheory (of_approx smul scale coeff_scale reflect coeff_reflect
  end_outer coeff_outer split_tail split price_sub_outer outer_scale of_arc coeff_of_arc
  end_shift coeff_shift coeff_zero_smul)
end Both

/-! ## More rules -/

variable [Zoom] {A B C : Type} {p q : ℝ} {e x : K}

theorem monom_nonneg {j : ℤ} (hj : 0 ≤ j) :
    monom e x j = x ^ j.toNat := ite_eq_left hj

theorem monom_neg {j : ℤ} (hj : j < 0) :
    monom e x j = (e/x) ^ (-j).toNat := ite_eq_right (not_le.mpr hj)

theorem monom_nat (e x : K) (j : ℕ) : monom e x j = x ^ j := by
  rw [monom_nonneg (Int.natCast_nonneg j), Int.toNat_natCast]

theorem monom_zero (e x : K) : monom e x 0 = 1 := pow_zero _

theorem monom_one (e x : K) : monom e x 1 = x := pow_one _

theorem monom_neg_one (e x : K) : monom e x (-1) = e / x := pow_one _

theorem Tate.const [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    (c : A) : Tate (fun _ => c) :=
  fun _ => ⟨1, fun _ => c, fun z _ => by
    rw [Finset.sum_range_one, pow_zero, one_smul, sub_self]
    exact .zero⟩

section
variable [ExpansionTheory]
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem Tate.both_log {g : K → A} (h : Tate g) (he : Gap e) :
    Both e (fun x => g (K.log x)) := by
  simpa only [monom_zero, one_smul] using h.term he 0

theorem Both.const (he : Gap e) (a : A) : Both e (fun _ => a) :=
  (Tate.const a).both_log he

theorem Both.both_monom (he : Gap e) (j : ℤ) : Both e (fun x => monom e x j) := by
  simpa only [smul_eq_mul, mul_one] using (Tate.const (1 : K)).term he j

theorem Both.id (he : Gap e) : Both e (fun x => x) :=
  (both_monom he 1).congr fun _ _ => monom_one ..

theorem Both.ratio (he : Gap e) : Both e (fun x => e / x) :=
  (both_monom he (-1)).congr fun _ _ => monom_neg_one ..

theorem Both.log [TateTheory] (he : Gap e) : Both e K.log :=
  Tate.id.both_log he

end

/-! ### Algebra wrappers

Parallel APIs for `Tate` and `Both`, comparable to `Arc`. Note the extra
`Gap e` hypothesis in some construction rules for `Both`, when there may
be no way to infer it (e.g. building from a potentially empty family).
-/

namespace Tate

variable [TateTheory]

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f g : K → A}

theorem neg (hf : Tate f) : Tate (fun x => -f x) :=
  hf.linear (-LinearMap.id)

theorem sub (hf : Tate f) (hg : Tate g) : Tate (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem const_smul (hf : Tate f) (c : K) : Tate (fun x => c • f x) :=
  hf.linear (c • LinearMap.id)

theorem smul_const {u : K → K} (hu : Tate u) (a : A) : Tate (fun x => u x • a) :=
  hu.linear (LinearMap.id.smulRight a)

theorem sum {ι : Type*} {s : Finset ι} {h : K → ι → A}
    (hh : ∀ i ∈ s, Tate (fun x => h x i)) :
    Tate (fun x => ∑ i ∈ s, h x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact .const _
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hh i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hh j (Finset.mem_insert_of_mem hj))

theorem coord (hf : Tate f) (i : Cart.Index A) :
    Tate (fun x => Cart.coord (f x) i) :=
  hf.linear ((LinearMap.proj i).comp Cart.coord.toLinearMap)

theorem of_coord (hf : ∀ i, Tate (fun x => Cart.coord (f x) i)) : Tate f := by
  let := Fintype.ofFinite (Cart.Index A)
  have h : Tate (fun x => ∑ i, Cart.coord (f x) i • Cart.unit i) :=
    .sum fun i _ => (hf i).smul_const _
  exact h.congr fun _ _ => (Cart.sum_coord _)

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem pair {g : K → B} (hf : Tate f) (hg : Tate g) :
    Tate (fun x => (f x, g x)) :=
  ((hf.linear (LinearMap.inl K A B)).add (hg.linear (LinearMap.inr K A B))).congr fun _ _ =>
    Prod.ext (add_zero _) (zero_add _)

theorem fst {g : K → A × B} (hg : Tate g) : Tate (fun x => (g x).1) :=
  hg.linear (LinearMap.fst ..)

theorem snd {g : K → A × B} (hg : Tate g) : Tate (fun x => (g x).2) :=
  hg.linear (LinearMap.snd ..)

end

section
variable {ι : Type} [Finite ι] {F : ι → Type}
  [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)] [∀ i, Prices (F i)]
  [∀ i, Arcs (F i)] [∀ i, Cart (F i)] {f : K → ∀ i, F i}

theorem apply (hf : Tate f) (i : ι) : Tate (fun x => f x i) :=
  hf.linear (LinearMap.proj i)

theorem pi (hf : ∀ i, Tate (fun x => f x i)) : Tate f :=
  .of_coord (f := f) fun i => (hf i.1).coord i.2

end

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {m n : Type} [Finite m] [Finite n] {f : K → Matrix m n A}

theorem entry (hf : Tate f) (i : m) (j : n) : Tate (fun x => f x i j) :=
  ((show Tate (fun x a b => f x a b) from hf).apply i).apply j

theorem matrix (hf : ∀ i j, Tate (fun x => f x i j)) : Tate f :=
  show Tate (fun x a b => f x a b) from .pi fun i => .pi (hf i)

end

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {f : K → A}

/-- Contraction against a family of linear maps of the class (on vectors).
Compare `Arc.linear_fam`. -/
theorem linear_fam (hf : Tate f) (L : K → A →ₗ[K] B)
    (hL : ∀ a, Tate (fun x => L x a)) : Tate (fun x => L x (f x)) := by
  let := Fintype.ofFinite (Cart.Index A)
  have hu : Tate (fun x => ∑ i, Cart.coord (f x) i • L x (Cart.unit i)) :=
    .sum fun i _ => (hf.coord i).smul (hL _)
  exact hu.congr fun _ _ => by simp_rw [← map_smul, ← map_sum, Cart.sum_coord]

variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

theorem bilinear {g : K → B} (hf : Tate f) (hg : Tate g)
    (L : A →ₗ[K] B →ₗ[K] C) : Tate (fun x => L (f x) (g x)) :=
  hg.linear_fam (fun x => L (f x)) fun b => hf.linear (L.flip b)

end

section
variable [Ring A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem smul' [AddCommGroup B] [Module K B] [Module A B] [Prices B] [Arcs B] [Cart B]
    [IsScalarTower K A B] [SMulCommClass K A B]
    {f : K → A} {g : K → B} (hf : Tate f) (hg : Tate g) :
    Tate (fun x => f x • g x) :=
  hf.bilinear hg <| LinearMap.mk₂ K (· • ·)
    add_smul smul_assoc smul_add (fun _ _ _ => (smul_comm _ _ _).symm)

variable [IsScalarTower K A A] [SMulCommClass K A A]

theorem mul {f g : K → A} (hf : Tate f) (hg : Tate g) :
    Tate (fun x => f x * g x) :=
  hf.smul' hg

theorem pow {f : K → A} (hf : Tate f) (n : ℕ) : Tate (fun x => f x ^ n) := by
  induction n with
  | zero =>
    simp_rw [pow_zero]
    exact .const _
  | succ n ih =>
    simp_rw [pow_succ]
    exact ih.mul hf

end

end Tate

namespace Both

variable [ExpansionTheory]

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f g : K → A}

theorem neg (hf : Both e f) : Both e (fun x => -f x) :=
  hf.linear (-LinearMap.id)

theorem sub (hf : Both e f) (hg : Both e g) : Both e (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem const_smul (hf : Both e f) (c : K) : Both e (fun x => c • f x) :=
  hf.linear (c • LinearMap.id)

theorem smul_const {u : K → K} (hu : Both e u) (a : A) : Both e (fun x => u x • a) :=
  hu.linear (LinearMap.id.smulRight a)

theorem sum (he : Gap e) {ι : Type*} {s : Finset ι} {h : K → ι → A}
    (hh : ∀ i ∈ s, Both e (fun x => h x i)) :
    Both e (fun x => ∑ i ∈ s, h x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact .const he _
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hh i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hh j (Finset.mem_insert_of_mem hj))

theorem coord (hf : Both e f) (i : Cart.Index A) :
    Both e (fun x => Cart.coord (f x) i) :=
  hf.linear ((LinearMap.proj i).comp Cart.coord.toLinearMap)

theorem of_coord (he : Gap e) (hf : ∀ i, Both e (fun x => Cart.coord (f x) i)) : Both e f := by
  let := Fintype.ofFinite (Cart.Index A)
  have h : Both e (fun x => ∑ i, Cart.coord (f x) i • Cart.unit i) :=
    .sum he fun i _ => (hf i).smul_const _
  exact h.congr fun _ _ => (Cart.sum_coord _)

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem pair {g : K → B} (hf : Both e f) (hg : Both e g) :
    Both e (fun x => (f x, g x)) :=
  ((hf.linear (LinearMap.inl K A B)).add (hg.linear (LinearMap.inr K A B))).congr fun _ _ =>
    Prod.ext (add_zero _) (zero_add _)

theorem fst {g : K → A × B} (hg : Both e g) : Both e (fun x => (g x).1) :=
  hg.linear (LinearMap.fst ..)

theorem snd {g : K → A × B} (hg : Both e g) : Both e (fun x => (g x).2) :=
  hg.linear (LinearMap.snd ..)

end

section
variable {ι : Type} [Finite ι] {F : ι → Type}
  [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)] [∀ i, Prices (F i)]
  [∀ i, Arcs (F i)] [∀ i, Cart (F i)] {f : K → ∀ i, F i}

theorem apply (hf : Both e f) (i : ι) : Both e (fun x => f x i) :=
  hf.linear (LinearMap.proj i)

theorem pi (he : Gap e) (hf : ∀ i, Both e (fun x => f x i)) : Both e f :=
  .of_coord (f := f) he fun i => (hf i.1).coord i.2

end

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {m n : Type} [Finite m] [Finite n] {f : K → Matrix m n A}

theorem entry (hf : Both e f) (i : m) (j : n) : Both e (fun x => f x i j) :=
  ((show Both e (fun x a b => f x a b) from hf).apply i).apply j

theorem matrix (he : Gap e) (hf : ∀ i j, Both e (fun x => f x i j)) : Both e f :=
  show Both e (fun x a b => f x a b) from .pi he fun i => .pi he (hf i)

end

variable [NeckTheory]

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {f : K → A}

/-- Contraction against a family of linear maps of the class (on vectors).
Compare `Arc.linear_fam`. -/
theorem linear_fam (hf : Both e f) (L : K → A →ₗ[K] B)
    (hL : ∀ a, Both e (fun x => L x a)) : Both e (fun x => L x (f x)) := by
  let := Fintype.ofFinite (Cart.Index A)
  have hu : Both e (fun x => ∑ i, Cart.coord (f x) i • L x (Cart.unit i)) :=
    .sum hf.gap fun i _ => (hf.coord i).smul (hL _)
  exact hu.congr fun _ _ => by simp_rw [← map_smul, ← map_sum, Cart.sum_coord]

variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

theorem bilinear {g : K → B} (hf : Both e f) (hg : Both e g)
    (L : A →ₗ[K] B →ₗ[K] C) : Both e (fun x => L (f x) (g x)) :=
  hg.linear_fam (fun x => L (f x)) fun b => hf.linear (L.flip b)

end

section
variable [Ring A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem smul' [AddCommGroup B] [Module K B] [Module A B] [Prices B] [Arcs B] [Cart B]
    [IsScalarTower K A B] [SMulCommClass K A B]
    {f : K → A} {g : K → B} (hf : Both e f) (hg : Both e g) :
    Both e (fun x => f x • g x) :=
  hf.bilinear hg <| LinearMap.mk₂ K (· • ·)
    add_smul smul_assoc smul_add (fun _ _ _ => (smul_comm _ _ _).symm)

variable [IsScalarTower K A A] [SMulCommClass K A A]

theorem mul {f g : K → A} (hf : Both e f) (hg : Both e g) :
    Both e (fun x => f x * g x) :=
  hf.smul' hg

theorem pow {f : K → A} (hf : Both e f) (n : ℕ) : Both e (fun x => f x ^ n) := by
  induction n with
  | zero =>
    simp_rw [pow_zero]
    exact .const hf.gap _
  | succ n ih =>
    simp_rw [pow_succ]
    exact ih.mul hf

end

end Both

/-! ### Domains -/

theorem Gap.high (he : Gap e) : High 0 e := he.2

theorem Gap.nonneg (he : Gap e) : 0 ≤ e := he.1

theorem Gap.high_or (he : Gap e) (x : K) : High 0 x ∨ High 0 (e / x) := by
  by_cases hx : High 0 x
  · exact .inl hx
  right
  simpa only [sub_zero] using he.high.div (show Low 0 x from hx)

theorem Gap.exists_belt_low (he : Gap e) (hp : 0 < p) :
    ∃ x ∈ belt e, ¬Price p x := by
  obtain ⟨q, hq, h⟩ := he.high
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hq hp)
  obtain ⟨hrq, hrp⟩ := lt_min_iff.mp hr'
  exact ⟨mon r, ⟨mon_pos r, (Price.mon r).high hr,
    (h.div (ExactPrice.mon r).low).high (sub_pos.mpr hrq)⟩,
    mt price_mon_iff.mp (not_le.mpr hrp)⟩

theorem Gap.belt_nonempty (he : Gap e) : (belt e).Nonempty :=
  let ⟨x,hx,_⟩ := he.exists_belt_low zero_lt_one
  ⟨x,hx⟩

theorem belt_reflect (he : 0 < e) (hx : x ∈ belt e) : e / x ∈ belt e := by
  refine ⟨div_pos he hx.1, hx.2.2, ?_⟩
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ he.ne']
  exact hx.2.1

theorem scale_inner {d u v : K} (he : e = u*v*d) (hu : 0 < u) (x : K) :
    e / (u*x) = v * (d/x) := by
  rw [he, mul_assoc, mul_div_mul_left _ _ hu.ne', mul_div_assoc]

theorem belt_scale {d u v : K} (he : e = u*v*d) (hu : 0 < u)
    (hpu : Price 0 u) (hpv : Price 0 v) (hx : x ∈ belt d) :
    u*x ∈ belt e := by
  refine ⟨mul_pos hu hx.1, ?_, ?_⟩
  · simpa only [zero_add] using hpu.mul_high hx.2.1
  · rw [scale_inner he hu]
    simpa only [zero_add] using hpv.mul_high hx.2.2

theorem belt_subset {d v : K} (he : e = v*d) (hpv : Price 0 v) :
    belt d ⊆ belt e := by
  intro x hx
  simpa only [one_mul] using
    belt_scale (show e = 1*v*d by rw [one_mul, ←he]) one_pos .one hpv hx

theorem belt_mul (hx : x ∈ belt e) {u : K} (hu : 0 < u) (hpu : ExactPrice 0 u) :
    x*u ∈ belt e := by
  rw [mul_comm]
  exact belt_scale (show e = u*u⁻¹*e by rw [mul_inv_cancel₀ hu.ne', one_mul]) hu hpu.price
    (by simpa only [neg_zero] using hpu.inv.price) hx

theorem pos_in_window {t : K} (ht : t ∈ delta) : 0 < 1 + t := by
  have h := (mem_delta.mp ht).abs_lt (ExactPrice.one (A := K)).low
  rw [abs_one] at h
  rw [add_comm]
  exact neg_lt_iff_pos_add.mp (abs_lt.mp h).1

theorem belt_window (hx : x ∈ belt e) {t : K} (ht : t ∈ delta) :
    x * (1 + t) ∈ belt e :=
  belt_mul hx (pos_in_window ht) (ExactPrice.one.add ht)

theorem Gap.Icc_subset (he : Gap e) {a b : K} (ha : a ∈ belt e) (hb : b ∈ belt e) :
    Set.Icc a b ⊆ belt e := by
  intro x hx
  have hp := lt_of_lt_of_le ha.1 hx.1
  refine ⟨hp, hb.2.1.of_abs_le ?_, ha.2.2.of_abs_le ?_⟩
  · simpa only [abs_of_pos hp, abs_of_pos hb.1] using hx.2
  · rw [abs_of_nonneg (div_nonneg he.nonneg hp.le),
      abs_of_nonneg (div_nonneg he.nonneg ha.1.le)]
    exact div_le_div_of_nonneg_left he.nonneg ha.1 hx.1

theorem Gap.uIcc_subset (he : Gap e) {a b : K} (ha : a ∈ belt e) (hb : b ∈ belt e) :
    Set.uIcc a b ⊆ belt e := by
  rcases le_total a b with h | h
  · rw [Set.uIcc_of_le h]
    exact he.Icc_subset ha hb
  · rw [Set.uIcc_of_ge h]
    exact he.Icc_subset hb ha

theorem disc_subset_logDisk (hx : Price 0 x) : disc 0 x ⊆ logDisk := by
  intro y hy
  change Price 0 y
  simpa only [sub_add_cancel] using (show High 0 (y-x) from hy).price.add hx

/-! ### Log coefficients -/

namespace Tate

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [TateTheory] {f g : K → A} {k : K}

theorem holAt (h : Tate g) (hx : Price 0 x) : HolAt g x :=
  ⟨0, h.hol.mono (disc_subset_logDisk hx)⟩

theorem arc (h : Tate g) : Arc g :=
  h.hol .id (fun _ ht => delta_subset_logDisk ht)

theorem convs_taylor (h : Tate g) (hx : Price 0 x) :
    Convs (fun n => ∑ i ∈ Finset.range n, x ^ i • coeffZ g i) (g x) :=
  fun p => (h.taylor p).mono fun _ hh => (hh x hx).sub_symm

theorem convs_coeffZ (h : Tate g) : Convs (coeffZ g) 0 := by
  intro p
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.taylor p)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h0 := hN n hn 1 .one
  have h1 := hN (n+1) (Nat.le.step hn) 1 .one
  simpa only [sub_sub_sub_cancel_left, Finset.sum_range_succ, add_sub_cancel_left,
    one_pow, one_smul, sub_zero] using h0.sub h1

theorem price_coeffZ [ArcTheory] (h : Tate g) (hp : ∀ z : K, Price 0 z → Price p (g z))
    (n : ℕ) : Price p (coeffZ g n) :=
  h.arc.price_coeffZ (fun t ht => hp t (delta_subset_logDisk ht)) n

theorem price_of_coeffZ (h : Tate g) (hp : ∀ n, Price p (coeffZ g n))
    (x : K) (hx : Price 0 x) : Price p (g x) :=
  (h.convs_taylor hx).price (.of_forall fun _ => .sum fun i _ =>
    by simpa only [mul_zero, zero_add] using (hx.pow i).smul (hp i))

theorem ext (hf : Tate f) (hg : Tate g) (he : Set.EqOn f g delta) :
    Set.EqOn f g logDisk := by
  intro x hx
  apply sub_eq_zero.mp
  refine zero_of_price fun _ => (hf.sub hg).sentinel (fun t ht => ?_) x hx
  rw [he ht, sub_self]
  exact .zero

theorem indicial_closed (h : Tate g) (k : K) : Tate (indicial k g) :=
  (h.const_smul k).add h.deriv

theorem price_indicial (h : Tate g) (hk : Price 0 k)
    (hp : ∀ z : K, Price 0 z → Price p (g z)) :
    ∀ z : K, Price 0 z → Price p (indicial k g z) := by
  intro z hz
  refine Price.add ?_ (h.price_deriv hp z hz)
  simpa only [zero_add] using hk.smul (hp z hz)

theorem price_unslope (h : Tate g) (hk : RootOK k)
    (hp : ∀ z : K, Price 0 z → Price p (g z)) :
    ∀ z : K, Price 0 z → Price p (unslope k g z) := by
  refine (h.tate_unslope hk).price_of_indicial hk ?_ ?_
  · intro z hz
    rw [h.indicial_unslope hk hz]
    exact hp z hz
  · rintro rfl
    rw [h.unslope_zero_zero]
    exact .zero

variable [ArcTheory]

theorem indicial_sub (hf : Tate f) (hg : Tate g) (k : K) (hx : Price 0 x) :
    indicial k (fun z => f z - g z) x = indicial k f x - indicial k g x := by
  rw [indicial, indicial, indicial, smul_sub,
    (((hf.holAt hx).hasDifZ 1).sub ((hg.holAt hx).hasDifZ 1)).difZ]
  abel

theorem unique_indicial (hf : Tate f) (hg : Tate g) (hk : RootOK k)
    (he : Set.EqOn (indicial k f) (indicial k g) logDisk)
    (hv : k = 0 → f 0 = g 0) : Set.EqOn f g logDisk := by
  intro x hx
  apply sub_eq_zero.mp
  refine zero_of_price fun _ => (hf.sub hg).price_of_indicial hk ?_ ?_ x hx
  · intro z hz
    rw [hf.indicial_sub hg k hz, he hz, sub_self]
    exact .zero
  · intro h
    rw [hv h, sub_self]
    exact .zero

end Tate

/-! ### Coefficients and bounds -/

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [ExpansionTheory] {a : ℤ → K → A} {f g : K → A}

theorem Table.coeff_eq (ha : Table a) (he : Gap e)
    (hf : Set.EqOn (synth e a) f (belt e))
    {j : ℤ} (hj : 0 ≤ j ∨ e ≠ 0) : Set.EqOn (coeff e f j) (a j) logDisk := by
  rw [← (ha.both he).coeff_congr hf]
  exact ha.coeff_synth he hj

namespace Both

theorem tate_coeff (hf : Both e f) (j : ℤ) : Tate (coeff e f j) :=
  hf.table.tate j

theorem coeff_neg (hf : Both e f) (j : ℤ) (z : K) :
    coeff e (fun x => -f x) j z = -coeff e f j z :=
  hf.coeff_linear (-LinearMap.id) j z

theorem coeff_sub (hf : Both e f) (hg : Both e g) (j : ℤ) (z : K) :
    coeff e (fun x => f x - g x) j z = coeff e f j z - coeff e g j z := by
  simp only [sub_eq_add_neg, hf.coeff_add hg.neg, hg.coeff_neg]

theorem coeff_const_smul (hf : Both e f) (c : K) (j : ℤ) (z : K) :
    coeff e (fun x => c • f x) j z = c • coeff e f j z :=
  hf.coeff_linear (c • LinearMap.id) j z

theorem price_coeff (hf : Both e f) (hp : ∀ x ∈ belt e, Price p (f x)) :
    ∀ j z, Price p (coeff e f j z) :=
  hf.price_iff.mp hp

theorem price_of_coeff (hf : Both e f)
    (hp : ∀ j (z : K), Price 0 z → Price p (coeff e f j z)) :
    ∀ x ∈ belt e, Price p (f x) := by
  apply hf.price_iff.mpr
  intro j z
  by_cases hz : Price 0 z
  · exact hp j z hz
  rw [coeff_off hz]
  exact .zero

theorem sentinel (hf : Both e f)
    (hx : OuterCheck e p f) (hy : InnerCheck e p f) :
    ∀ x ∈ belt e, Price p (f x) := by
  apply hf.price_iff.mpr
  intro j
  rcases le_or_gt 0 j with hj | hj
  · exact hf.price_outer_coeff hx hj
  · exact hf.price_inner_coeff hy hj

theorem sentinel_end (hf : End f) (hx : OuterCheck 0 p f) :
    ∀ x ∈ belt 0, Price p (f x) := by
  apply hf.sentinel hx
  intro _ _
  refine ⟨1, one_pos, fun x _ h => (h ?_).elim⟩
  rw [zero_div]
  exact .zero

theorem ext (hf : Both e f) (hg : Both e g)
    (hc : ∀ j, Set.EqOn (coeff e f j) (coeff e g j) logDisk) :
    Set.EqOn f g (belt e) := by
  intro x hx
  apply sub_eq_zero.mp
  refine zero_of_price fun _ => (hf.sub hg).price_of_coeff ?_ x hx
  intro j z hz
  rw [hf.coeff_sub hg, hc j hz, sub_self]
  exact .zero

theorem convs (hf : Both e f) (hx : x ∈ belt e) :
    Convs (fun n => trunc e (coeff e f) n x) (f x) := by
  rw [← hf.synth_coeff hx]
  exact hf.table.convs_trunc hx

end Both

theorem Table.price_synth (ha : Table a) (he : Gap e)
    (hp : ∀ j (z : K), Price 0 z → Price p (a j z)) :
    ∀ x ∈ belt e, Price p (synth e a x) := by
  apply (ha.both he).price_of_coeff
  intro j z hz
  by_cases hj : 0 ≤ j ∨ e ≠ 0
  · rw [ha.coeff_synth he hj hz]
    exact hp j z hz
  rcases not_or.mp hj with ⟨hj₁, hj₂⟩
  rw [not_ne_iff.mp hj₂, coeff_neg_zero (lt_of_not_ge hj₁)]
  exact Price.zero

theorem Tate.coeff_log (hg : Tate g) (he : Gap e) (j : ℤ)
    {z : K} (hz : Price 0 z) :
    coeff e (fun x => g (K.log x)) j z = if j = 0 then g z else 0 := by
  by_cases hj : 0 ≤ j ∨ e ≠ 0
  · simpa only [monom_zero, one_smul] using hg.coeff_term he 0 hj hz
  rcases not_or.mp hj with ⟨hj₁, hj₂⟩
  have hjn := lt_of_not_ge hj₁
  rw [not_ne_iff.mp hj₂, coeff_neg_zero hjn, ite_eq_right hjn.ne]
  rfl

end

namespace Both

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : K → A}

/-! ### Single-end and restriction rules -/

section
variable [NeckTheory]

/-- Restrict to a smaller belt without changing the radius coordinate. -/
theorem restrict (hf : Both e f) {d v : K} (hd : Gap d) (he : e = v*d)
    (hv : Price 0 v) : Both d f := by
  simpa only [one_mul] using hf.scale hd (show e = 1*v*d by rw [one_mul, ←he]) one_pos .one hv

theorem restrict_end (hf : End f) (he : Gap e) : Both e f :=
  hf.restrict he (zero_mul _).symm .zero

theorem outer_restrict (hf : Both e f) {d v : K} (hd : Gap d) (he : e = v*d)
    (hv : Price 0 v) (hx : 0 < x) :
    outer d f x = outer e f x := by
  simpa only [one_mul] using
    hf.outer_scale hd (show e = 1*v*d by rw [one_mul, ←he]) one_pos .one hv hx

theorem scale_end (hf : End f) {u : K} (hu : 0 < u) (hpu : Price 0 u) :
    End (fun x => f (u*x)) :=
  hf.scale .zero (mul_zero _).symm hu hpu .one

theorem coeff_scale_end (hf : End f) {u : K} (hu : 0 < u) (hpu : Price 0 u) (j : ℕ)
    {z : K} (hz : Price 0 z) :
    coeff 0 (fun x => f (u*x)) j z = u ^ j • coeff 0 f j (K.log u + z) := by
  rw [hf.coeff_scale .zero (mul_zero _).symm hu hpu .one _ hz, ite_eq_left (Int.natCast_nonneg j),
    Int.toNat_natCast]

theorem inverse_shift_end (hf : End f) (hc : coeff 0 f 0 = 0) :
    End (fun x => x⁻¹ • f x) := by
  simpa only [hc, Pi.zero_apply, sub_zero] using hf.end_shift

theorem of_arc_both (hf : Arc f) (hp : ∃ p : ℝ, ∀ x ∈ delta, Price p (f x))
    (he : Gap e) : Both e f :=
  (of_arc hf hp).restrict_end he

variable [ExpansionTheory]

theorem of_uniform (h : ∀ p : ℝ, ∃ g, Both e g ∧ ∀ x ∈ belt e, Price p (f x - g x)) :
    Both e f := by
  apply of_approx
  · obtain ⟨g,hg,h₀⟩ := h 0
    obtain ⟨p,hp⟩ := hg.bound
    refine ⟨min 0 p, fun x hx => ?_⟩
    simpa only [sub_add_cancel] using
      ((h₀ x hx).mono (min_le_left _ p)).add ((hp x hx).mono (min_le_right _ _))
  · intro _ _ p
    obtain ⟨g,hg,hp⟩ := h p
    exact ⟨g,hg,fun x hx _ _ => hp x hx⟩

theorem price_outer (hf : Both e f) (hp : OuterCheck e p f) :
    ∀ x ∈ belt 0, Price p (outer e f x) := by
  apply hf.end_outer.price_iff.mpr
  intro j
  rcases le_or_gt 0 j with hj | hj
  · rw [hf.coeff_outer hj]
    exact hf.price_outer_coeff hp hj
  rw [coeff_neg_zero hj]
  exact fun _ => Price.zero

end

section
variable [ExpansionTheory]

theorem price_sub_log (hf : Both e f) (hp : ∀ x ∈ belt e, Price p (f x))
    (hx : x ∈ belt e) {r : ℝ} (hpx : Price r x) (hpy : Price r (e / x)) :
    Price (p+r) (f x - coeff e f 0 (K.log x)) := by
  have hi : Finset.Ioo (-1 : ℤ) 1 = {0} := by
    ext i
    rw [Finset.mem_Ioo, Finset.mem_singleton]
    omega
  simpa only [trunc, Nat.cast_one, hi, Finset.sum_singleton, monom_zero, one_smul, one_mul] using
    hf.price_sub_trunc hp hx hpx hpy 1

theorem price_sub_log_end (hf : End f) (hp : ∀ x ∈ belt 0, Price p (f x))
    (hx : x ∈ belt 0) {r : ℝ} (hpx : Price r x) :
    Price (p+r) (f x - coeff 0 f 0 (K.log x)) :=
  hf.price_sub_log hp hx hpx (by rw [zero_div]; exact .zero)

end

/-! ### Differentiation -/

section
variable [ExpansionTheory] [TateTheory]

theorem price_euler (hf : Both e f) (hp : ∀ x ∈ belt e, Price p (f x)) :
    ∀ x ∈ belt e, Price p (euler f x) := by
  apply hf.both_euler.price_of_coeff
  intro j z hz
  rw [hf.coeff_euler j hz]
  exact (hf.tate_coeff j).price_indicial (.intCast j) (fun t _ => hf.price_coeff hp j t) z hz

end

section
variable [ExpansionTheory]

theorem inv_id (he : Gap e) (hne : e ≠ 0) :
    Both e (fun x => x⁻¹) := by
  refine ((ratio he).const_smul e⁻¹).congr fun x _ => ?_
  dsimp only
  rw [smul_eq_mul, div_eq_mul_inv, inv_mul_cancel_left₀ hne]

theorem prime_eq [ArcTheory] (hf : Both e f) (hx : x ∈ belt e) :
    prime f x = x⁻¹ • euler f x := by
  rw [euler, (hf.holAt hx).difZ_eq_smul, inv_smul_smul₀ hx.1.ne']

theorem both_prime [NeckTheory] [ArcTheory] (hf : Both e f) (hne : e ≠ 0) :
    Both e (prime f) :=
  ((inv_id hf.gap hne).smul hf.both_euler).congr fun _ hx => (hf.prime_eq hx).symm

end

end Both

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck
