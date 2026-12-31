module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Pair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.StaticAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapTrap

/-!
# Tools for inversion in the transverse problem

Part of the reflecting proof (ADS §hmem). For the Hartree system,
in its orbital formulation, we need to obtain exact solutions, justify
regularity, and control the dependence on parameters.

* `Engine`: analytic inputs for these proofs.
* `Trials`: get joint liftability from an error estimate and a
  σ-compact search space.
* `Fredholm.gap`, `Fredholm.onto`: inverse argument with a smoothing term.
* `Strong`, `recover`: solving orbital linear equations from estimates
  on the high-level Galerkin cutoff.
   - The estimate in Sobolev order zero implies injectivity and gives a
     bound on the inverse (allowing us to minimize residual over a ball
     to show the inverse exists). Higher orders then allow band preservation
     and removing truncation from the equation.
   - `recover_clear` for parameter dependence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped OClear ZoomCalc.KGrow

section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-- The analytical input for these continuation and inversion proofs. -/
class Engine : Prop where
  [elem : ElemTheory]
  [arc : ArcTheory]
  [fourier : FourierTheory]
  [generic : GenericTheory]
  [integration : IntegrationTheory]
  [ip : KIPTheory]
  [mode : ModeTheory]
  [rotate : RotateTheory]
  [lin : LinChangeTheory]
  [quad : QuadTheory]
  [sob : SobTheory]
  [gal : GalTheory]
  [force : ForceTheory]
  [trap : TrapTheory]
  [template : Point.Apex]
  [base : Static.API]

attribute [scoped instance] Engine.elem Engine.arc Engine.fourier Engine.generic
  Engine.integration Engine.ip Engine.mode Engine.rotate Engine.lin
  Engine.quad Engine.sob Engine.gal Engine.force Engine.trap Engine.template Engine.base

omit [Zoom] in
theorem engine_of
    [ElemTheory] [ArcTheory] [FourierTheory] [GenericTheory] [IntegrationTheory]
    [KIPTheory] [ModeTheory] [RotateTheory] [LinChangeTheory]
    [QuadTheory] [SobTheory] [GalTheory] [ForceTheory] [TrapTheory]
    [Point.Apex] [Static.API] : Engine := {}

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hart.Flow.engine_of

section
open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-! ## Finding liftable observables on σ-compact trial sets

Criterion: an observable of a solution has liftable evaluations on trial
candidates. There is also a liftable error scale that controls accuracy
of the observable on every trial candidate, and at least one candidate
with zero error. Then both strict graphs of the true observable can
be *detected* using the trial candidates.

For example, the compact candidate sets may restrict to curves with a
fixed angular Lipschitz constant. We can take the union over countably
many bounds, even if there is no fixed or liftably varying bound on the
Lipschitz constant of the solution.
-/

variable {X R U V : Type} [Reps X R] [Reps U V] {s : Set X}

structure Trials (s : Set X) (D : ℕ → Set U) (err : X → U → K) : Prop where
  compact : ∀ n, CompactZ (D n)
  lifts : ∀ n, LiftsOn (Function.uncurry err) (s ×ˢ D n)
  exact : ∀ x ∈ s, ∃ n, ∃ u ∈ D n, err x u = 0

namespace Trials

variable {D : ℕ → Set U} {err : X → U → K} (t : Trials s D err)
include t

theorem fst {A B : Type} [Reps A B] :
    Trials (s ×ˢ Set.univ) D (fun x : X × A => err x.1) where
  compact := t.compact
  lifts n := by oclear [t.lifts n]
  exact x hx := t.exact x.1 hx.1

theorem positive {f : X → K} (g : X → U → K)
    (lift : ∀ n, LiftsOn (Function.uncurry g) (s ×ˢ D n))
    (close : ∀ x ∈ s, ∀ n, ∀ u ∈ D n, g x u - f x ≲ₖ[haze] err x u) :
    DetectOn s (fun x => 0 < f x) := by
  have l : DetectOn s (fun x => ∃ n, ∃ u ∈ D n, K.logSize * |err x u| < g x u) := by
    refine DetectOn.exists_countable fun n => ?_
    obtain ⟨w,k⟩ := t.compact n
    apply DetectOn.exists_compact
      (DetectOn.lt ((LiftsOn.const _).mul (t.lifts n).abs) (lift n)) w
    · exact fun _ => k.sound
    · intro u hu; obtain ⟨x,e,h⟩ := k.complete hu; exact ⟨x,h,e⟩
  refine l.congr fun x hx => ?_
  constructor
  · rintro ⟨n,u,hu,h⟩
    have := haze_bound_iff.mp (close x hx n u hu) 1
    rw [pow_one, pow_one, abs_le] at this
    linarith
  · intro h
    obtain ⟨n,u,hu,e⟩ := t.exact x hx
    have k := close x hx n u hu
    rw [e, kbound_zero_iff, sub_eq_zero] at k
    exact ⟨n,u,hu,by simpa [k,e]⟩

theorem scalar {f : X → K} (g : X → U → K)
    (lift : ∀ n, LiftsOn (Function.uncurry g) (s ×ˢ D n))
    (close : ∀ x ∈ s, ∀ n, ∀ u ∈ D n, g x u - f x ≲ₖ[haze] err x u) :
    LiftsOn f s := by
  rw [liftsOn_iff_graph]
  simp only [← sub_pos (a := f _), ← sub_pos (b := f _)]
  constructor
  · apply t.fst.positive (fun x u => g x.1 u - x.2)
      (fun n => by oclear [lift n])
    intro x hx n u hu
    rw [sub_sub_sub_cancel_right]
    exact close _ hx.1 _ _ hu
  · apply t.fst.positive (fun x u => x.2 - g x.1 u)
      (fun n => by oclear [lift n])
    intro x hx n u hu
    rw [sub_sub_sub_cancel_left, ← neg_sub (g _ _)]
    exact (close _ hx.1 _ _ hu).neg

theorem complex {f : X → KC} (g : X → U → KC)
    (lift : ∀ n, LiftsOn (Function.uncurry g) (s ×ˢ D n))
    (close : ∀ x ∈ s, ∀ n, ∀ u ∈ D n, (g x u - f x).abs ≲ₖ[haze] err x u) :
    LiftsOn f s := by
  have re := t.scalar (f := fun x => (f x).re) (fun x u => (g x u).re)
    (fun n => (lift n).re)
    (fun x hx n u hu => by simpa using (OEst.abs_re _).up.trans (close x hx n u hu))
  have im := t.scalar (f := fun x => (f x).im) (fun x u => (g x u).im)
    (fun n => (lift n).im)
    (fun x hx n u hu => by simpa using (OEst.abs_im _).up.trans (close x hx n u hu))
  simpa using re.mk im

theorem orbital [SobTheory] {f : X → Orbital} (g : X → U → Orbital) {r : ℝ}
    (band : ∀ x ∈ s, Band r (f x))
    (clear : ∀ n, ClearOn r (Function.uncurry g) (s ×ˢ D n))
    (close : ∀ x ∈ s, ∀ n, ∀ u ∈ D n, sob 2 (g x u - f x) ≲ₖ[haze] err x u) :
    ClearOn r f s := by
  refine ⟨t.fst.complex (fun x u => g x.1 u x.2)
    (fun n => by oclear (width := r) [clear n]) ?_, band⟩
  rintro ⟨x,y⟩ hx n u hu
  have soft : SoftZ (g x u - f x) :=
    ((clear n).band (x,u) ⟨hx.1,hu⟩).softZ.sub (band x hx.1).softZ
  exact (abs_sob soft y).up.trans (close x hx.1 n u hu)

end Trials
end

/-!
## Fredholm argument in the zoom

This file is part of the transverse Hartree solver in the reflecting
proof (ADS §hmem). Abstract lemmas to pass:

1. from exclusion of eigenvectors with very small eigenvalue to an
   estimate in the Hilbert norm;
2. from that kind of estimate to surjectivity.

The application is to curves of states with a Galerkin cutoff, and some
pins. Importantly there is no ordinary finite-dimensionality assumption:
even a single Galerkin fiber needn't be finite dimensional over K. We use
the compactness available through the representatives.

Suppose A = D + E is symmetric, S = D⁻¹, with the exchange part E
"smoothing". Minimize
`‖Ax - b‖² + t (‖x‖² - 1)²`
on a big compact convex ball (`set`; need just convexity and the minimum
principle for this objective). The ball can restrict a stronger norm; we do
not assume it contains any open set in the Hilbert norm.

The key workaround to a possible boundary minimizer: the half-gradient
at x always has the form D²(x-y), with y in the ball by smoothing, at a
sufficiently good minimizer in each of our arguments. Thus the direction
y-x certifies that the half-gradient must vanish.

* For (1), given a counterexample, take t=1, b=0 to get a nonzero
  minimizer, so an eigenvector of A² for a very small eigenvalue.
* For (2), take t=0; this part needs one fewer regularity assumption.

Here "very small" means compared to the reciprocal losses allowed by
`haze`. We write everything with squared norms (energies).
-/

section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

variable {X : Type} [AddCommGroup X] [Module K X]

/-- Real inner product. -/
structure Form (X : Type) [AddCommGroup X] [Module K X] where
  dot : X → X → K
  dot_comm : ∀ x y, dot x y = dot y x
  dot_add : ∀ x y z, dot x (y+z) = dot x y + dot x z
  dot_smul : ∀ x (t : K) y, dot x (t • y) = t * dot x y
  nonneg : ∀ x, 0 ≤ dot x x
  definite {x} : dot x x = 0 → x = 0

namespace Form

variable (B : Form X) (x y z : X)

def energy : K := B.dot x x

def Symmetric (A : X → X) : Prop := ∀ x y, B.dot x (A y) = B.dot (A x) y

theorem dot_zero : B.dot x 0 = 0 := by simpa using B.dot_smul x 0 x
theorem zero_dot : B.dot 0 x = 0 := (B.dot_comm _ _).trans (B.dot_zero x)

theorem dot_neg : B.dot x (-y) = - B.dot x y := by simpa using B.dot_smul x (-1) y
theorem dot_sub : B.dot x (y-z) = B.dot x y - B.dot x z := by
  simp [sub_eq_add_neg, dot_neg, dot_add]

theorem add_dot : B.dot (x+y) z = B.dot x z + B.dot y z := by
  rw [dot_comm, dot_add, dot_comm _ z x, dot_comm _ z y]

theorem sub_dot : B.dot (x-y) z = B.dot x z - B.dot y z := by
  rw [dot_comm, dot_sub, dot_comm _ z x, dot_comm _ z y]

theorem smul_dot (t : K) : B.dot (t • x) y = t * B.dot x y := by
  rw [dot_comm, dot_smul, dot_comm]

theorem zero : B.energy 0 = 0 := B.dot_zero 0
theorem nn : 0 ≤ B.energy x := B.nonneg _
theorem smul (t : K) : B.energy (t • x) = t^2 * B.energy x := by
  rw [energy, dot_smul, smul_dot, ← mul_assoc, ← pow_two]
  rfl

theorem neg : B.energy (-x) = B.energy x := by simpa using B.smul x (-1)
theorem add : B.energy (x+y) = B.energy x + 2 * B.dot x y + B.energy y := by
  simp only [energy, dot_add, add_dot, B.dot_comm y x]
  ring

theorem sub : B.energy (x-y) = B.energy x - 2 * B.dot x y + B.energy y := by
  rw [sub_eq_add_neg, add, neg, dot_neg, mul_neg, ← sub_eq_add_neg]

theorem add_le : B.energy (x+y) ≤ 2 * (B.energy x + B.energy y) := by
  have := B.nn (x-y)
  rw [sub] at this
  rw [add]
  linarith

theorem sub_le : B.energy (x-y) ≤ 2 * (B.energy x + B.energy y) := by
  rw [sub_eq_add_neg, ← neg _ y]
  exact B.add_le x (-y)

theorem dot_sq : (B.dot x y)^2 ≤ B.energy x * B.energy y := by
  rcases (B.nn y).eq_or_lt with e|e
  · rw [← e, B.definite e.symm, dot_zero]; simp
  apply le_of_mul_le_mul_right _ e
  have := B.nn (B.energy y • x - B.dot x y • y)
  rw [sub, smul_dot, dot_smul, smul, smul] at this
  linarith

def Gap (A : X → X) : Prop :=
  ∀ x, B.energy x ≲ₖ[haze] B.energy (A x)

theorem Gap.zero {B : Form X} {A : X → X} (g : B.Gap A) {x}
    (h : A x = 0) : x = 0 := by
  have := g x
  rw [h, B.zero] at this
  exact B.definite (kbound_zero_iff.mp this)

/-- Objective function. -/
def obj (A : X → X) (b : X) (t : K) (x : X) : K :=
  B.energy (A x - b) + t * (B.energy x - 1)^2

def grad (A : X → X) (b : X) (t : K) (x : X) : X :=
  A (A x - b) + (t * (2 * (B.energy x - 1))) • x

private theorem slope (a b c d : K)
    (h : ∀ t : K, 0 < t → t ≤ 1 → 0 ≤ t * (a + t * (b + t * (c + t * d)))) :
    0 ≤ a := by
  by_contra! ha
  let M := |a| + |b| + |c| + |d|
  have l : |a| ≤ M := by
    unfold M
    linarith [abs_nonneg b, abs_nonneg c, abs_nonneg d]
  have m := (abs_pos.mpr ha.ne).trans_le l
  let t := |a| / M
  have tp : 0 < t := div_pos (abs_pos.mpr ha.ne) m
  have tl : t ≤ 1 := (div_le_one m).mpr l
  have scale (x : K) : t * |x| ≤ |x| :=
    mul_le_of_le_one_left (abs_nonneg _) tl
  have l₁ := (mul_le_mul_of_nonneg_left (le_abs_self d) tp.le).trans (scale d)
  have l₂ := mul_le_mul_of_nonneg_left (add_le_add (le_abs_self c) l₁) tp.le
  have l₃ : b + t * (c + t * d) < M := by
    dsimp [M]
    linarith only [l₂, le_abs_self b, scale c, scale d, abs_pos.mpr ha.ne]
  have l₄ := mul_lt_mul_of_pos_left l₃ tp
  have tm : t * M = -a := (div_mul_cancel₀ _ m.ne').trans (abs_of_neg ha)
  rw [tm] at l₄
  exact (mul_neg_of_pos_of_neg tp (by linarith only [l₄])).not_ge (h t tp tl)

theorem variation {A : X →ₗ[K] X} (symm : B.Symmetric A)
    {b x v : X} {t : K}
    (h : ∀ s : K, 0 < s → s ≤ 1 → B.obj A b t x ≤ B.obj A b t (x + s • v)) :
    0 ≤ B.dot (B.grad A b t x) v := by
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:K) < 2)
  apply slope _
    (B.energy (A v) + t * ((2 * B.dot x v)^2 + 2 * (B.energy x - 1) * B.energy v))
    (t * 4 * B.dot x v * B.energy v) (t * B.energy v ^ 2)
  intro s hs hs'
  convert sub_nonneg.mpr (h s hs hs') using 1
  simp only [grad, add_dot, smul_dot, obj, map_add, map_smul,
    add_sub_right_comm (A x) _ b, add, smul, dot_smul, symm (A x - b) v]
  ring

/-- Easier argument for an operator with the minimum principle on actual
energy balls. Here the gap cost may be arbitrarily large in K. -/
theorem onto_ball (A : X →ₗ[K] X) (symm : B.Symmetric A)
    {C : K} (nn : 0 ≤ C) (gap : ∀ x, B.energy x ≤ C * B.energy (A x))
    (b : X)
    (least : ∀ R : K, 0 < R → ∃ x, B.energy x ≤ R ∧
      ∀ y, B.energy y ≤ R → B.energy (A x - b) ≤ B.energy (A y - b)) :
    ∃ x, A x = b := by
  let M := C * B.energy b
  have m : 0 ≤ M := mul_nonneg nn (B.nn _)
  obtain ⟨x, _, h⟩ := least (8*M + 2) (by linarith)
  have small := h 0 (by rw [B.zero]; linarith)
  rw [map_zero, zero_sub, B.neg] at small
  have small' := B.add_le (A x - b) b
  rw [sub_add_cancel] at small'
  have bound : B.energy x ≤ 4*M := by
    rw [show 4*M = C * (4 * B.energy b) from mul_left_comm ..]
    exact (gap x).trans (mul_le_mul_of_nonneg_left (by linarith) nn)
  let v := A (A x - b)
  let t := (1 + B.energy v)⁻¹
  have hv := B.nn v
  have tp : 0 < t := inv_pos.mpr (by linarith)
  have vt : B.energy ((-t) • v) ≤ 1 := by
    rw [B.smul, neg_sq]
    unfold t
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have var : 0 ≤ B.dot (B.grad A b 0 x) ((-t) • v) := by
    refine B.variation symm fun s hs hs' => ?_
    simp only [obj, zero_mul, add_zero]
    apply h
    refine (B.add_le ..).trans ?_
    rw [B.smul]
    have k := mul_le_mul_of_nonneg_left vt (sq_nonneg s)
    nlinarith only [k, bound, hs, hs']
  rw [grad, zero_mul, zero_smul, add_zero, dot_smul] at var
  have zv : B.energy v = 0 :=
    hv.eq_or_lt.resolve_right (fun l => (mul_neg_of_neg_of_pos (neg_neg_of_pos tp) l).not_ge var)
      |>.symm
  refine ⟨x, sub_eq_zero.mp (B.definite ?_)⟩
  exact le_antisymm ((gap _).trans_eq (by rw [show B.energy (A (A x - b)) = 0 from zv, mul_zero]))
    (B.nn _)

section
variable {x y} {A : X →ₗ[K] X}

theorem small_sub
    (h : B.energy x ≺ₖ[haze] 1) (k : B.energy y ≺ₖ[haze] 1) :
    B.energy (x-y) ≺ₖ[haze] 1 := by
  kgrow [h,k,B.sub_le x y,B.nn (x-y)]

theorem bound_sub
    (h : B.energy x ≲ₖ[haze] 1) (k : B.energy y ≲ₖ[haze] 1) :
    B.energy (x-y) ≲ₖ[haze] 1 := by
  kgrow [h,k,B.sub_le x y,B.nn (x-y)]

theorem tiny_change
    (h : B.energy x ≲ₖ[haze] 1) (k : B.energy y ≺ₖ[haze] 1) :
    B.energy (x-y) - B.energy x ≺ₖ[haze] 1 := by
  rw [B.sub, sub_add_eq_add_sub, sub_right_comm, add_sub_cancel_left]
  kgrow [h,k,B.dot_sq x y]

theorem normalize (nx : x ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ B.energy (t • x) = 1 := by
  have p := (B.nn x).lt_of_ne (Ne.symm (mt B.definite nx))
  refine ⟨_, (inv_pos.mpr (K.sqrt_pos.mpr p)).ne', ?_⟩
  rw [smul, inv_pow, K.sq_sqrt p.le, inv_mul_cancel₀ p.ne']

theorem no_gap (h : ¬ B.Gap A) :
    ∃ x, B.energy x = 1 ∧ B.energy (A x) ≺ₖ[haze] 1 := by
  obtain ⟨x,h⟩ := not_forall.mp h
  have nx : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact h .rfl
  obtain ⟨t,nt,e⟩ := B.normalize nx
  refine ⟨_, e, ?_⟩
  rw [map_smul, B.smul]
  rw [B.smul] at e
  kgrow [h,e]

theorem surj_of_unit
    (h : ∀ x, B.energy x = 1 → ∃ y, A y = x) :
    Function.Surjective A := by
  intro x
  by_cases nx : x = 0
  · exact ⟨0,(map_zero A).trans nx.symm⟩
  obtain ⟨t,nt,e⟩ := B.normalize nx
  obtain ⟨y,r⟩ := h _ e
  exact ⟨t⁻¹ • y, by rw [map_smul, r, inv_smul_smul₀ nt]⟩

theorem square_exclude (symm : B.Symmetric A)
    (exclude : ∀ (x : X) (e : K), e ≺ₖ[haze] 1 → A x = e • x → x = 0)
    {e : K} (he : e ≺ₖ[haze] 1) (hx : A (A x) = e • x) :
    x = 0 := by
  by_contra nx
  have ee : 0 ≤ e := by
    apply nonneg_of_mul_nonneg_left _ ((B.nn x).lt_of_ne (Ne.symm (mt B.definite nx)))
    rw [energy, ← B.dot_smul, ← hx, symm]
    exact B.nn _
  have sy : K.sqrt e ≺ₖ[haze] 1 := by kgrow [he]
  have h : A x = K.sqrt e • x := by
    apply sub_eq_zero.mp
    apply exclude _ (-K.sqrt e) (by kgrow [sy])
    rw [map_sub, hx, map_smul, neg_smul, smul_sub, smul_smul, ← sq, K.sq_sqrt ee, neg_sub]
  exact nx (exclude _ _ sy h)

end
end Form
/-! ## Inversion with a smoothing term -/

/-- Setup for inversion in the presence of a compact regularizing
term. `set` should be a compact ball (via representatives) big enough
for the smoothing estimates. -/
structure Fredholm (B : Form X)
    (A D E S : X →ₗ[K] X) (set : Set X) : Prop where
  split : ∀ x, A x = D x + E x
  invert : ∀ x, D (S x) = x
  left : ∀ x, S (D x) = x
  symm : B.Symmetric A
  symm_diag : B.Symmetric D
  exchange (x) : B.energy (E x) ≲ₖ[haze] B.energy x
  inverse (x) : B.energy (S x) ≲ₖ[haze] B.energy x
  zero : (0 : X) ∈ set
  mix {x y : X} {t : K} :
    x ∈ set → y ∈ set → 0 < t → t ≤ 1 → (1-t) • x + t • y ∈ set
  smooth {x} : B.energy x ≲ₖ[haze] 1 →
    S (E x) ∈ set ∧ S (S (E x)) ∈ set
  least (b t) :
    ∃ x ∈ set, ∀ y ∈ set, B.obj A b t x ≤ B.obj A b t y

namespace Fredholm

variable {B : Form X} {A D E S : X →ₗ[K] X} {set : Set X}
    (h : Fredholm B A D E S set)
include h

private theorem stationary {x f : X} {t : K} (mem : x ∈ set)
    (min : ∀ y ∈ set, B.obj A (E f) t x ≤ B.obj A (E f) t y)
    (reg : ((-4) * (t * (2 * (B.energy x - 1)))) • S (S x) ∈ set)
    (xf : B.energy (f-x) ≲ₖ[haze] 1)
    (res : B.energy (A x - E f) ≲ₖ[haze] 1) :
    B.grad A (E f) t x = 0 := by
  let δ := t * (2 * (B.energy x - 1))
  let y := S (E (f-x)) - S (S (E (A x - E f))) - δ • S (S x)
  have fact : B.grad A (E f) t x = D (D (x-y)) := by
    change A (A x - E f) + δ • x = _
    unfold y
    rw [h.split (A x - E f), h.split x]
    simp only [map_sub, map_add, map_smul, h.invert]
    abel
  have vy : y ∈ set := by
    have avg {u v : X} (a : u ∈ set) (b : v ∈ set) :=
      h.mix a b (t := 1/2) (by norm_num) (by norm_num)
    have k₁ := (h.smooth (x := (2:K) • (f-x)) (by rw [B.smul]; kgrow [xf])).1
    have k₂ := (h.smooth (x := (-4:K) • (A x - E f)) (by rw [B.smul]; kgrow [res])).2
    convert avg k₁ (avg k₂ reg) using 1
    simp only [map_smul]
    dsimp [y, δ]
    module
  have var : 0 ≤ B.dot (B.grad A (E f) t x) (-(x-y)) := by
    refine B.variation h.symm fun s hs hs' => min _ ?_
    convert h.mix mem vy hs hs' using 1
    module
  rw [B.dot_neg, neg_nonneg, fact, ← h.symm_diag] at var
  rw [fact, B.definite (le_antisymm var (B.nonneg _)), map_zero]

/-- Getting a gap in the Hilbert norm, from point spectrum exclusion. -/
theorem gap
    (reg : ∀ x ∈ set, ∀ δ, δ ≺ₖ[haze] 1 → δ • S (S x) ∈ set)
    (exclude : ∀ (x : X) (e : K), e ≺ₖ[haze] 1 → A x = e • x → x = 0) :
    B.Gap A := by
  by_contra bad
  obtain ⟨v,ev,rv⟩ := B.no_gap bad
  have low : ∃ y ∈ set, B.obj A (E 0) 1 y ≺ₖ[haze] 1 := by
    refine ⟨v - S (A v), ?_, ?_⟩
    · have eq : v - S (A v) = S (E (-v)) := by
        rw [h.split, map_add, h.left, map_neg, map_neg]; abel
      rw [eq]
      exact (h.smooth (by rw [B.neg, ev])).1
    · have sy := (h.inverse _).trans_strict rv
      have one : B.energy (v - S (A v)) - 1 ≺ₖ[haze] 1 := by
        simpa [ev] using B.tiny_change (x := v) (by rw [ev]) sy
      rw [Form.obj, map_zero, sub_zero, map_sub, h.split (S (A v)),
        h.invert, sub_add_eq_sub_sub, sub_self, zero_sub, B.neg]
      kgrow [one, sy, h.exchange (S (A v))]
  obtain ⟨y,hy,low⟩ := low
  obtain ⟨x,hx,min⟩ := h.least (E 0) 1
  have k := min y hy
  rw [Form.obj, one_mul] at k
  have unit : B.energy x - 1 ≺ₖ[haze] 1 := by
    kgrow [low,k,B.nn (A x - E 0)]
  have bd : B.energy x ≐ₖ[haze] 1 := by kgrow [unit]
  have zero := h.stationary hx min (reg x hx _ (by kgrow [unit]))
    (by rw [zero_sub, B.neg]; exact bd.1) (by kgrow [low,k,B.nn (A x - E 0)])
  rw [Form.grad, map_zero, sub_zero, add_eq_zero_iff_eq_neg, ← neg_smul] at zero
  rw [B.square_exclude h.symm exclude (by kgrow [unit]) zero, B.zero] at bd
  kgrow [bd]

theorem solve_exchange (g : B.Gap A) {f : X} (small : B.energy f ≲ₖ[haze] 1) :
    ∃ x ∈ set, A x = E f := by
  obtain ⟨x,hx,min⟩ := h.least (E f) 0
  have ef := (h.exchange _).trans small
  have res : B.energy (A x - E f) ≲ₖ[haze] 1 := by
    have k := min 0 h.zero
    simp only [Form.obj, zero_mul, add_zero, map_zero, zero_sub, B.neg] at k
    exact (KBound.of_le (B.nn _) k).trans ef
  have ax : B.energy (A x) ≲ₖ[haze] 1 := by
    simpa only [sub_neg_eq_add, sub_add_cancel] using
      B.bound_sub (y := -(E f)) res (by rwa [B.neg])
  have zero := h.stationary hx min (by simpa using h.zero)
    (B.bound_sub small ((g x).trans ax)) res
  rw [Form.grad, zero_mul, zero_smul, add_zero] at zero
  exact ⟨x,hx,sub_eq_zero.mp (g.zero zero)⟩

/-- Getting surjectivity from a gap. -/
theorem onto (g : B.Gap A) : Function.Surjective A := by
  refine B.surj_of_unit fun b hb => ?_
  obtain ⟨x,_,e⟩ := h.solve_exchange g ((h.inverse b).trans (by rw [hb]))
  exact ⟨S b - x, by rw [map_sub, e, h.split, h.invert, add_sub_cancel_right]⟩

end Fredholm

end

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom]

/-! ## Galerkin space -/

abbrev HighGal (v : Orbital) : Prop := Gal ceiling v

def space : Submodule K Orbital where
  carrier := {v | HighGal v}
  zero_mem' := Gal.zero _
  add_mem' := Gal.add
  smul_mem' c _ h := Gal.smulK h c

theorem kip_re_symm (v w : Orbital) : (kip2 v w).re = (kip2 w v).re := by
  simpa using (congrArg KC.re (kip2_conj_symm v w)).symm

theorem space_high (x : space) : HighGal x := x.property

section
variable [Engine]

theorem kip_self {v : Orbital} (h : SoftZ v) : kip2 v v = ((sob 0 v ^ 2 : K) : KC) := by
  rw [h.integrableZ.kip2_self, sob_zero h]

theorem kip_re {v : Orbital} (h : SoftZ v) : (kip2 v v).re = sob 0 v ^ 2 := by
  rw [kip_self h]; simp [pow_two]

def inner : Form space where
  dot x y := (kip2 x.val y.val).re
  dot_comm _ _ := kip_re_symm ..
  dot_add x y z := by
    rw [Submodule.coe_add, kip2_add_right]
    simp
  dot_smul x t y := by
    rw [Submodule.coe_smul_of_tower, kip2_real_right]
    simp
  nonneg x := by
    rw [kip_re (space_high x).soft]
    positivity
  definite {x} h := by
    have hx := (space_high x).soft
    rw [kip_re hx, sq_eq_zero_iff, sob_eq_zero hx] at h
    exact Subtype.ext h

theorem energy_eq (x : space) :
    inner.energy x = sob 0 x.val ^ 2 :=
  kip_re (space_high x).soft

end

abbrev OrbTest := MapZ Y KC

def orbBall (j : ℕ) (M : K) : Set OrbTest :=
  {x | HighGal x ∧ sob j x ≤ M}

theorem compact_orb [Engine] (j : ℕ) (M : K) : CompactZ (orbBall j M) :=
  compact_gal _ M j

theorem clear_orb [Engine] (j : ℕ) (M : K) :
    ClearOn 10 MapZ.val (orbBall j M) :=
  ⟨MapZ.eval.mono (Set.subset_univ _), fun _ hx => band_ceiling hx.1⟩

def big (n : ℕ) : K := mon (-(n : ℝ))

theorem exists_big (a : K) : ∃ n, a ≤ big n := by
  obtain ⟨p,le⟩ := exists_lt_mon a
  obtain ⟨n,hn⟩ := exists_nat_gt (-p)
  refine ⟨n,le.le.trans ?_⟩
  have : -(n : ℝ) < p := neg_lt.mp hn
  unfold big
  kgrow [this]

/-! ## Diagonal inversion -/

def truncate (T : Orbital → Orbital) (x : Orbital) : Orbital :=
  kProj ceiling (T x)

/-- Sufficient hypotheses for inversion; elevated estimate on truncated
operator only, hermiticity of the raw operator (we can use real parts). -/
structure Strong (T : Orbital → Orbital) (fee : K) : Prop where
  add (x y) : T (x+y) = T x + T y
  smul (t : K) (x) : T (t • x) = t • T x
  adj {x y} : HighGal x → HighGal y → kip2 x (T y) = kip2 (T x) y
  clear {α R : Type} [Reps α R] {s : Set α} {r : ℝ} {x : α → Orbital} :
    0 ≤ r → ClearOn r x s → ClearOn r (fun a => T (x a)) s
  elevated {x} : HighGal x → ∀ j, sob j x ≲ₖ[haze] fee * sob j (truncate T x)

def recover (T : Orbital → Orbital) (b : Orbital) : Orbital :=
  Classical.epsilon fun x => HighGal x ∧ truncate T x = b

namespace Strong

variable {T : Orbital → Orbital} {fee : K} (h : Strong T fee) {x y b : Orbital}
include h

theorem band {r : ℝ} (hr : 0 ≤ r) (hx : Band r x) : Band r (T x) :=
  (h.clear (s := (Set.univ : Set K)) hr (.const hx)).band 0 trivial

theorem tr_add (x y) : truncate T (x+y) = truncate T x + truncate T y := by
  simp only [truncate, h.add, proj_add]

theorem tr_smul (t : K) (x) : truncate T (t • x) = t • truncate T x := by
  simp only [truncate, h.smul, proj_smul]

theorem tr_sub (x y) : truncate T (x-y) = truncate T x - truncate T y := by
  rw [eq_sub_iff_add_eq, ← h.tr_add, sub_add_cancel]

variable [Engine]

theorem ten (hx : HighGal x) : Band 10 (T x) :=
  h.band (by norm_num) (band_ceiling hx)

theorem high (hx : HighGal x) : HighGal (truncate T x) :=
  .kProj _ (h.ten hx).softZ

def lin (h : Strong T fee) : space →ₗ[K] space where
  toFun x := ⟨truncate T x, h.high (space_high x)⟩
  map_add' _ _ := Subtype.ext (h.tr_add ..)
  map_smul' _ _ := Subtype.ext (h.tr_smul ..)

theorem adj_tr (hx : HighGal x) (hy : HighGal y) :
    kip2 x (truncate T y) = kip2 (truncate T x) y := by
  unfold truncate
  rw [kip2_kProj _ hx.soft (h.ten hy).softZ, hx.proj,
    ← kip2_kProj _ (h.ten hx).softZ hy.soft, hy.proj]
  exact h.adj hx hy

theorem val_lin (x : space) : (h.lin x).val = truncate T x := rfl

theorem onto : Function.Surjective h.lin := by
  intro b
  have hb := space_high b
  refine inner.onto_ball h.lin
    (fun x y => congrArg KC.re (h.adj_tr (space_high x) (space_high y)))
    (C := K.logSize * fee^2) (mul_nonneg ?_ (sq_nonneg _)) ?_ b ?_
  · exact K.logSize_pos.le
  · intro x
    rw [energy_eq, energy_eq]
    have k := haze_bound_iff.mp (h.elevated (space_high x) 0) 2
    rw [sq_abs, sq_abs, mul_pow, ← mul_assoc] at k
    exact k
  intro R pos
  let D := orbBall 0 (K.sqrt R)
  let f := fun x : OrbTest => sob 0 (truncate T x - b.val) ^ 2
  have lift : LiftsOn f D := by
    have k := h.clear (by norm_num) (clear_orb 0 (K.sqrt R))
    dsimp only [D, f, truncate]
    oclear (width := 10) [band_ceiling hb, show (0:ℝ) ≤ 10 by norm_num]
  have ne : D.Nonempty :=
    ⟨⟨0,(Gal.zero ceiling).soft.lifts⟩, Gal.zero _, by
      change sob 0 0 ≤ _
      rw [sob_null]; exact K.sqrt_nonneg _⟩
  obtain ⟨x,hx,min⟩ := (compact_orb _ _).exists_isMinOn ne lift
  have eq (z : space) : inner.energy z ≤ R ↔ sob 0 z.val ≤ K.sqrt R := by
    rw [energy_eq, ← sq_le_sq₀ (sob_nonneg ..) (K.sqrt_nonneg _), K.sq_sqrt pos.le]
  refine ⟨⟨x,hx.1⟩, ?_, fun y hy => ?_⟩
  · rw [eq]
    exact hx.2
  · rw [eq] at hy
    rw [energy_eq, energy_eq, Submodule.coe_sub, Submodule.coe_sub, val_lin, val_lin]
    have k := min (show (⟨y,(space_high y).soft.lifts⟩ : OrbTest) ∈ D from ⟨space_high y,hy⟩)
    exact k

theorem recovered (hb : HighGal b) :
    HighGal (recover T b) ∧ truncate T (recover T b) = b := by
  obtain ⟨x,hx⟩ := h.onto ⟨b,hb⟩
  exact Classical.epsilon_spec (p := fun x => HighGal x ∧ truncate T x = b)
    ⟨x, space_high x, congrArg Subtype.val hx⟩

omit [Engine] in theorem stability (hx : HighGal x) (hy : HighGal y) (j) :
    sob j (x-y) ≲ₖ[haze] fee * sob j (truncate T x - truncate T y) := by
  rw [← h.tr_sub]
  exact h.elevated (hx.sub hy) j

theorem unique (hx : HighGal x) (hy : HighGal y)
    (e : truncate T x = truncate T y) : x = y := by
  have k := h.stability hx hy 0
  rw [e, sub_self, sob_null, mul_zero, kbound_zero_iff,
    sob_eq_zero (hx.sub hy).soft, sub_eq_zero] at k
  exact k

theorem left (hx : HighGal x) : recover T (truncate T x) = x :=
  let k := h.recovered (h.high hx)
  h.unique k.1 hx k.2

theorem bound (hb : HighGal b) (j) :
    sob j (recover T b) ≲ₖ[haze] fee * sob j b :=
  let k := h.recovered hb
  by simpa only [k.2] using h.elevated k.1 j

theorem recover_band {r : ℝ} (hr : 0 ≤ r)
    (hb : HighGal b) (bb : Band r b) :
    Band r (recover T b) := by
  obtain ⟨p,k⟩ := (band_iff_sob hb.soft hr).mp bb
  obtain ⟨q,e⟩ := PriceFinite.exists_price fee
  refine (band_iff_sob (h.recovered hb).1.soft hr).mpr ⟨q+p,fun j => ?_⟩
  rw [add_sub_assoc]
  kgrow [e.mul (k j), h.bound hb j]

theorem exact_band {r : ℝ} (r0 : Bandwidth r) (bb : Band r b) :
    Band r (recover T b) ∧ T (recover T b) = b := by
  have r10 : r < 10 := r0.2.trans_lt (by norm_num)
  have hb := gal_ceiling r0.1 r10 bb
  have k := h.recover_band r0.1 hb bb
  exact ⟨k,(gal_ceiling r0.1 r10 (h.band r0.1 k)).proj.symm.trans (h.recovered hb).2⟩

theorem recover_add (hx : HighGal x) (hy : HighGal y) :
    recover T (x+y) = recover T x + recover T y := by
  have rx := h.recovered hx
  have ry := h.recovered hy
  have k := h.recovered (hx.add hy)
  refine h.unique k.1 (rx.1.add ry.1) ?_
  rw [k.2, h.tr_add, rx.2, ry.2]

theorem recover_smul (hx : HighGal x) (t : K) :
    recover T (t • x) = t • recover T x := by
  have rx := h.recovered hx
  have k := h.recovered (hx.smulK t)
  refine h.unique k.1 (rx.1.smulK t) ?_
  rw [k.2, h.tr_smul, rx.2]

end Strong

variable [Engine]

theorem recover_clear {X R : Type} [Reps X R] {s : Set X}
    {T : X → Orbital → Orbital} {fee : X → K} {b : X → Orbital}
    (h : ∀ x ∈ s, Strong (T x) (fee x))
    (lf : LiftsOn fee s)
    (cb : ClearOn 10 b s) (high : ∀ x ∈ s, HighGal (b x))
    (ct : ∀ M, ClearOn 10 (fun z : X × OrbTest => T z.1 z.2) (s ×ˢ orbBall 0 M)) :
    ClearOn 10 (fun x => recover (T x) (b x)) s := by
  let err (x : X) (u : OrbTest) := fee x * sob 2 (truncate (T x) u - b x)
  have t : Trials s (fun n => orbBall 0 (big n)) err := by
    refine ⟨fun _ => compact_orb _ _, ?_, ?_⟩
    · intro n
      unfold err truncate
      oclear (width := 10) [ct (big n), show (0:ℝ) ≤ 10 by norm_num]
    · intro x hx
      have k := (h x hx).recovered (high x hx)
      obtain ⟨n,hn⟩ := exists_big (sob 0 (recover (T x) (b x)))
      exact ⟨n,⟨_,k.1.soft.lifts⟩,⟨k.1,hn⟩,by simp [err,k.2,sob_null]⟩
  refine t.orbital (fun _ u => u.val)
    (fun x hx => band_ceiling ((h x hx).recovered (high x hx)).1)
    (fun n => ?_) ?_
  · oclear [clear_orb 0 (big n)]
  · intro x hx n u hu
    have k := (h x hx).recovered (high x hx)
    simpa only [k.2] using (h x hx).stability hu.1 k.1 2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow
