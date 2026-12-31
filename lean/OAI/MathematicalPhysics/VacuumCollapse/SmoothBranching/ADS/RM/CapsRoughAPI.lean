module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight

/-!
# Algebra of shifts and rough operators

Interface (`RoughAPI`) for the algebra of `Shift`, `Smooth`, `Rough` and related
objects. This part needs no pseudodifferential symbol calculus. See Rough.Defs
for context.

This addresses especially the commutator and Sobolev parts of ADS. There, shifts may be deduced from band separation; also,
temporal commutators can give shifts directly by commuting with powers and
negative powers. As in that lemma, one can use the commutator identity for
an inverse. One should not infer e.g. that pure temporal frequency cutoffs
are rough: a commutator with an x-vector field carrying a t-dependent
coefficient can be problematic at unlimited spatial frequency.

Instead of tracking the expansions and errors through every chain, there is also a paired calculus built atop this
one (see `Sewn`), which helps separate two aspects: smooth calculations on
completions, and switching sides with gains from powers of the wall
coordinate.

Use `[RoughAPI]` (not its component classes). Also see `BaseAPI` for lower-level
lemmas. Estimates use nonstandard analysis; all shifts/exponents/orders of
differentiation are standard unless explicitly quantified otherwise.
The fibers are standard finite; for matrices we use entrywise sup norm.

Highlights:

* `Coeff.smooth_matrixOp`, `Coeff.smooth_momOp`, `Smooth.frameOp`.
* `Rough.ready`: action on the lane domains `Full`, `Conorm` (allows exact
  multiplication etc.). Even the tangent probe momenta, which need not be bounded
  for temporal Sobolev spaces, act on `Conorm`.
* `Shift`, `Smooth`, `Rough`: `.add`, `.mul`, `.dag`, `.neumann`, etc.
* `Smooth.rough`; migration of `Rough` to T→T.
* `Rough.of_full_source_cut`, `Rough.of_full_target_cut`: change lanes
  using a cutoff.

Use the predicates directly and dot notation, e.g., if `h : Rough b A m i j X`,
then `h.shift`, `h.ad hp`, etc. To let tactics such as `charge` match `Lane.F.dom`
with `Full` and similarly for the weights, consider

```
attribute [local implicit_reducible] Lane.wt Lane.dom
```

Examples:

```
-- `Coeff` rules are typically for pointwise lambda syntax.
example (f g : Hy (ESU → ℂ)) (hf : Coeff b A f) (hg : Coeff b B g) :
    Coeff b (A * B) (fun p => conj (f p * g p)) := by charge [hf, hg]

-- Composition through a hidden lane; `charge` needs hints
-- that nail down the correct lanes.
example (h : Rough b A m .F .T X) (g : Rough b B n .T .F Y)
    (f : Hy (ESU → ℂ)) (hf : Coeff b 1 f) :
    Rough b (B * A) (n + m) .F .F (Y ⊚ scalarOp f ⊚ X) := by
  charge [h, g, hf] <;> simp
  charge
```

For remaining costs, also consider the `price` tactic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Charge

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff

sb_fix_matrix

/-! ## Coefficient estimates and operations -/

theorem smul_wallDiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}
    {p : ESU} (h : ESU.z p = 0 → f p = 0) : ESU.z p • wallDiv f p = f p := by
  by_cases hz : ESU.z p = 0
  · rw [hz, zero_smul, h hz]
  rw [wallDiv, ite_eq_right hz, smul_inv_smul₀ hz]

class RoughCore.Coefficient : Prop where
  mono [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A B : Hy ℝ}
    {f : Hy (ESU → E)} (h : Coeff b A f) (hA : A ≲[b] B) :
      Coeff b B f
  mono_budget [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b c : Budget}
    {A : Hy ℝ} {f : Hy (ESU → E)} (h : Coeff b A f) (hb : b ≤ c) :
      Coeff c A f
  congr [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f g : Hy (ESU → E)} (h : Coeff b A f) (he : Ev (f = g)) :
      Coeff b A g
  val [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f : Hy (ESU → E)} (h : Coeff b A f) (p : Hy ESU) :
      ‖f p‖ ≲[b] A
  cont [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f : Hy (ESU → E)} (h : Coeff b A f) :
      Ev (Continuous f)
  memLp [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f : Hy (ESU → E)} (h : Coeff b A f) {p : ENNReal} :
      Ev (MeasureTheory.MemLp f p cylVol)
  bound_unif [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f : Hy (ESU → E)} (h : Coeff b A f) (k : ℕ) :
      ∃ C : Hy ℝ, C ≲[b] A ∧ Ev (∀ l : List (Fin 4), l.length ≤ k → ∀ p, ‖Ederivs l f p‖ ≤ C)

  zero [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ} :
      Coeff (E := E) b A 0
  const [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {v : Hy E} (h : ‖v‖ ≲[b] A) :
      Coeff b A (fun _ => v)
  const_std [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} (v : E) :
      Coeff b 1 (fun _ => v)
  add [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f g : Hy (ESU → E)} (hf : Coeff b A f) (hg : Coeff b A g) :
      Coeff b A (fun x => f x + g x)
  neg [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f : Hy (ESU → E)} (hf : Coeff b A f) :
      Coeff b A (fun x => -f x)
  sub [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f g : Hy (ESU → E)} (hf : Coeff b A f) (hg : Coeff b A g) :
      Coeff b A (fun x => f x - g x)
  sum [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {α : Type} {s : Finset α} {f : Hy (α → ESU → E)} (h : ∀ i ∈ s, Coeff b A (f i)) :
      Coeff b A (fun x => ∑ i ∈ s, f i x)
  sum' [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {α : Type} {s : Finset α} {f : Hy (α → ESU → E)} (h : ∀ i ∈ s, Coeff b A (f i)) :
      Coeff b A (∑ i ∈ s, f i)

  vanishes [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f : Hy (ESU → E)} (hf : Coeff b A f) (hz : Ev (A = 0)) :
      Ev (f = 0)
  normalize [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f : Hy (ESU → E)} (hf : Coeff b A f) :
      Coeff b 1 (A⁻¹ • f)
  recover [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f : Hy (ESU → E)} (hf : Coeff b A f) :
      Ev (A • (A⁻¹ • f) = f)

  clm [HPeriod] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {b : Budget} {A B : Hy ℝ} {f : Hy (ESU → E)} (hf : Coeff b A f)
    {L : Hy (E →L[ℝ] F)} (hL : ‖L‖ ≲[b] B) :
      Coeff b (B * A) (fun x => L (f x))
  map [HPeriod] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {b : Budget} {A : Hy ℝ} {f : Hy (ESU → E)} (hf : Coeff b A f)
    (L : E →L[ℝ] F) :
      Coeff b A (fun x => L (f x))
  bilinear [HPeriod] {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {b : Budget} {A B : Hy ℝ}
    {f : Hy (ESU → E)} {g : Hy (ESU → F)} (hf : Coeff b A f) (hg : Coeff b B g)
    (L : E →L[ℝ] F →L[ℝ] G) :
      Coeff b (A * B) (fun x => L (f x) (g x))
  prodMk [HPeriod] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {b : Budget} {A : Hy ℝ} {f : Hy (ESU → E)} {g : Hy (ESU → F)}
    (hf : Coeff b A f) (hg : Coeff b A g) :
      Coeff b A (fun x => (f x, g x))
  fst [HPeriod] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {b : Budget} {A : Hy ℝ} {f : Hy (ESU → E × F)} (hf : Coeff b A f) :
      Coeff b A (fun x => (f x).1)
  snd [HPeriod] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {b : Budget} {A : Hy ℝ} {f : Hy (ESU → E × F)} (hf : Coeff b A f) :
      Coeff b A (fun x => (f x).2)
  apply [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} [Fintype I]
    {b : Budget} {A : Hy ℝ} {f : Hy (ESU → I → E)} (hf : Coeff b A f) (i : I) :
      Coeff b A (fun x => f x i)
  pi [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} [Fintype I]
    {b : Budget} {A : Hy ℝ} {f : Hy (ESU → I → E)} (hf : ∀ i, Coeff b A (fun x => f x i)) :
      Coeff b A f

  postcomp [HPeriod] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {b : Budget} {A : Hy ℝ} {f : Hy (ESU → E)} (hf : Coeff b 1 f) {g : Hy (E → F)}
    (hg : ∀ p : Hy ESU, AllJetAt b A g (f p)) :
      Coeff b A (fun x => g (f x))
  ederiv [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f : Hy (ESU → E)} (hf : Coeff b A f) (i) :
      Coeff b A (Ederiv i f)
  ederivs [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f : Hy (ESU → E)} (hf : Coeff b A f) (l : List (Fin 4)) :
      Coeff b A (Ederivs l f)
  divideWall [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : Budget} {A : Hy ℝ} {f : Hy (ESU → E)} (hf : Coeff b A f)
    (hz : Ev (∀ p, ESU.z p = 0 → f p = 0)) :
      Coeff b A (wallDiv f)

namespace Coeff
export RoughCore.Coefficient (mono mono_budget congr val cont memLp bound_unif zero const const_std
  add neg sub sum sum' vanishes normalize recover clm map bilinear prodMk fst snd apply pi postcomp
  ederiv ederivs divideWall)
end Coeff

attribute [charge_adjust] RoughCore.Coefficient.mono
attribute [charge_rule] RoughCore.Coefficient.zero RoughCore.Coefficient.add
  RoughCore.Coefficient.neg RoughCore.Coefficient.sub RoughCore.Coefficient.sum
  RoughCore.Coefficient.sum' RoughCore.Coefficient.prodMk RoughCore.Coefficient.fst
  RoughCore.Coefficient.snd RoughCore.Coefficient.ederiv RoughCore.Coefficient.ederivs

class RoughCore.Operations : Prop where
  smul [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A B : Hy ℝ}
    {f : Hy (ESU → ℝ)} {g : Hy (ESU → E)} (hf : Coeff b A f) (hg : Coeff b B g) :
      Coeff b (A * B) (fun x => f x • g x)
  rsmul [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f : Hy (ESU → E)} (hf : Coeff b A f) (c : Hy ℝ) :
      Coeff b (c * A) (c • f)
  cmul [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {b : Budget} {A B : Hy ℝ} {a : Hy (ESU → ℂ)} {g : Hy (ESU → E)}
    (hf : Coeff b A a) (hg : Coeff b B g) :
      Coeff b (A * B) (fun x => a x • g x)
  mul [HPeriod] {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {b : Budget} {A B : Hy ℝ}
    {f g : Hy (ESU → R)} (hf : Coeff b A f) (hg : Coeff b B g) :
      Coeff b (A * B) (fun x => f x * g x)
  pow [HPeriod] {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {b : Budget} {A : Hy ℝ}
    {f : Hy (ESU → R)} (hf : Coeff b A f) (n : ℕ) :
      Coeff b (A ^ n) (fun x => f x ^ n)
  ofReal [HPeriod] {b : Budget} {A : Hy ℝ} {f : Hy (ESU → ℝ)} (hf : Coeff b A f) :
      Coeff b A (fun x => (f x : ℂ))
  «conj» [HPeriod] {b : Budget} {A : Hy ℝ} {a : Hy (ESU → ℂ)} (ha : Coeff b A a) :
      Coeff b A (fun x => conj (a x))
  re [HPeriod] {b : Budget} {A : Hy ℝ} {a : Hy (ESU → ℂ)} (ha : Coeff b A a) :
      Coeff b A (fun x => (a x).re)
  im [HPeriod] {b : Budget} {A : Hy ℝ} {a : Hy (ESU → ℂ)} (ha : Coeff b A a) :
      Coeff b A (fun x => (a x).im)

  entry [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I J : Type} [Fintype I]
    [Fintype J] {b : Budget} {A : Hy ℝ} {f : Hy (ESU → Matrix I J E)} (hf : Coeff b A f) (i j) :
      Coeff b A (fun x => f x i j)
  matrix [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I J : Type} [Fintype I]
    [Fintype J] {b : Budget} {A : Hy ℝ} {f : Hy (ESU → Matrix I J E)}
    (hf : ∀ i j, Coeff b A (fun x => f x i j)) :
      Coeff b A f
  of_matrix [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I J : Type} [Fintype I]
    [Fintype J] {b : Budget} {A : Hy ℝ} {f : Hy (ESU → I → J → E)}
    (hf : ∀ i j, Coeff b A (fun x => f x i j)) :
      Coeff b A (fun x => Matrix.of (f x))
  transpose [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I J : Type} [Fintype I]
    [Fintype J] {b : Budget} {A : Hy ℝ} {f : Hy (ESU → Matrix I J E)} (hf : Coeff b A f) :
      Coeff b A (fun x => (f x)ᵀ)
  conjTranspose [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ}
    {M : Hy (ESU → Matrix J I ℂ)} (hf : Coeff b A M) :
      Coeff b A (fun x => (M x)ᴴ)
  matrixMul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {R : Type} [NormedRing R]
    [NormedAlgebra ℝ R] {b : Budget} {A B : Hy ℝ} {f : Hy (ESU → Matrix I J R)}
    {g : Hy (ESU → Matrix J K R)} (hf : Coeff b A f) (hg : Coeff b B g) :
      Coeff b (A * B) (fun x => f x * g x)
  mulVec [HPeriod] {I J : Type} [Fintype I] [Fintype J] {R : Type} [NormedRing R]
    [NormedAlgebra ℝ R] {b : Budget} {A B : Hy ℝ} {f : Hy (ESU → Matrix I J R)}
    {g : Hy (ESU → J → R)} (hf : Coeff b A f) (hg : Coeff b B g) :
      Coeff b (A * B) (fun x => f x *ᵥ g x)
  scalarMat [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {a : Hy (ESU → ℂ)}
    (ha : Coeff b A a) :
      Coeff b A (fun x => scalarMat (I := I) (a x))

namespace Coeff
export RoughCore.Operations (smul rsmul cmul mul pow ofReal «conj» re im entry matrix of_matrix
  transpose conjTranspose matrixMul mulVec scalarMat)
end Coeff

attribute [charge_rule] RoughCore.Operations.smul RoughCore.Operations.rsmul
  RoughCore.Operations.cmul RoughCore.Operations.mul RoughCore.Operations.pow
  RoughCore.Operations.ofReal RoughCore.Operations.«conj» RoughCore.Operations.re
  RoughCore.Operations.im RoughCore.Operations.of_matrix RoughCore.Operations.transpose
  RoughCore.Operations.conjTranspose RoughCore.Operations.matrixMul RoughCore.Operations.mulVec
  RoughCore.Operations.scalarMat

/-! ## Vector fields -/

/-- The frame basis vector field. -/
def frameV (i : Fin 4) : ESU → V 4 :=
  fun _ j => if j = i then 1 else 0

@[simp] theorem dag_momOp {I : Type} [Period] (v : ESU → V 4) :
    (momOp (I := I) v)† = momOp v := by
  rw [momOp, MatOp.dag_smul, MatOp.dag_sub, MatOp.dag_dag, ← neg_sub,
    smul_neg, ← neg_smul]
  rw [map_div₀, map_neg, Complex.conj_I, map_ofNat, neg_neg, neg_div]

@[simp] theorem dag_omegaOp {I : Type} [Period] (i : Omega) :
    (omegaOp (I := I) i)† = omegaOp i :=
  dag_momOp _

/-- Physical first-order momentum action. -/
def vfMom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (v : ESU → V 4) (f : ESU → E) (p : ESU) : E :=
  (-Complex.I) • (vfDer v f p + (vfDiv v p / 2) • f p)

class RoughCore.Vector : Prop where
  der [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A B : Hy ℝ}
    {v : Hy (ESU → V 4)} {f : Hy (ESU → E)} (hv : Coeff b A v) (hf : Coeff b B f) :
      Coeff b (A * B) (vfDer v f)
  mom [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {b : Budget} {A B : Hy ℝ} {v : Hy (ESU → V 4)} {f : Hy (ESU → E)}
    (hv : Coeff b A v) (hf : Coeff b B f) :
      Coeff b (A * B) (vfMom v f)
  div [HPeriod] {b : Budget} {A : Hy ℝ} {v : Hy (ESU → V 4)} (hv : Coeff b A v) :
      Coeff b A (vfDiv v)
  bracket [HPeriod] {b : Budget} {A B : Hy ℝ} {v w : Hy (ESU → V 4)} (hv : Coeff b A v)
    (hw : Coeff b B w) :
      Coeff b (A * B) (vfBracket v w)
  of_spatial [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {f : S3 → E}
    (hf : Cm S3 ∞ f) :
      Coeff b 1 (fun x => f x.2)
  of_time [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f : Hy (ℝ → E)} (hp : Ev (Function.Periodic f Period.len))
    (hf : ∀ t : Hy ℝ, AllJetAt b A f t) :
      Coeff b A (fun x => f x.1)

  coeff_frameV [HPeriod] {b : Budget} (i : Fin 4) : Coeff b 1 (frameV i)
  coeff_coord [HPeriod] {b : Budget} (i : Fin 4) : Coeff b 1 (fun x => x.2.val i)
  coeff_z [HPeriod] {b : Budget} : Coeff b 1 ESU.z
  coeff_omegaV [HPeriod] {b : Budget} (i : Omega) : Coeff b 1 (omegaV i)
  coeff_clockFn [HPeriod] {b : Budget} (d : Bool) : Coeff b Period.rad (clockFn d)
  coeff_ederiv_clockFn [HPeriod] {b : Budget} (d : Bool) (i : Fin 4) :
      Coeff b 1 (Ederiv i (clockFn d))
  conj_clockFn [Period] (d : Bool) (x : ESU) : conj (clockFn d x) = clockFn (!d) x

namespace Coeff
export RoughCore.Vector (der mom div bracket of_spatial of_time)
end Coeff

export RoughCore.Vector (coeff_frameV coeff_coord coeff_z coeff_omegaV coeff_clockFn
  coeff_ederiv_clockFn conj_clockFn)

attribute [charge_rule] RoughCore.Vector.der RoughCore.Vector.mom RoughCore.Vector.div
  RoughCore.Vector.bracket RoughCore.Vector.coeff_frameV RoughCore.Vector.coeff_coord
  RoughCore.Vector.coeff_z RoughCore.Vector.coeff_omegaV RoughCore.Vector.coeff_clockFn
  RoughCore.Vector.coeff_ederiv_clockFn

class RoughCore.Tangency : Prop where
  vfDer_bracket {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v w : ESU → V 4} {f : ESU → E}
    (hv : Cm ESU 1 v) (hw : Cm ESU 1 w) (hf : Cm ESU 2 f) :
      vfDer (vfBracket v w) f = vfDer v (vfDer w f) - vfDer w (vfDer v f)
  vfDiv_bracket {v w : ESU → V 4} (hv : Cm ESU 2 v) (hw : Cm ESU 2 w) :
      vfDiv (vfBracket v w) = vfDer v (vfDiv w) - vfDer w (vfDiv v)

  isTangent_omegaV (i : Omega) : IsTangent (omegaV i)
  add {v w} (h : IsTangent v) (g : IsTangent w) : IsTangent (v + w)
  smul {v} (h : IsTangent v) (f : ESU → ℝ) : IsTangent (fun x => f x • v x)
  wall {v} (h : IsTangent v) {p} (hp : ESU.z p = 0) : vfDer v ESU.z p = 0
  der {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v} (h : IsTangent v) {f : ESU → E}
    (hf : Cm ESU 1 f) (hz : ∀ p, ESU.z p = 0 → f p = 0) {p} (hp : ESU.z p = 0) :
      vfDer v f p = 0
  bracket {v w} (h : IsTangent v) (g : IsTangent w) (hv : Cm ESU 1 v) (hw : Cm ESU 1 w) :
      IsTangent (vfBracket v w)
  omega_split [HPeriod] {b : Budget} {A : Hy ℝ} {v : Hy (ESU → V 4)} (hv : Coeff b A v)
    (ht : Ev (IsTangent v)) :
      ∃ a : Hy (Omega → ESU → ℝ), (∀ i, Coeff b A (a i)) ∧ Ev (∀ p, v p = ∑ i, a i p • omegaV i p)

export RoughCore.Tangency (vfDer_bracket vfDiv_bracket isTangent_omegaV)

namespace IsTangent
export RoughCore.Tangency (add smul wall der bracket)
end IsTangent

namespace Coeff
export RoughCore.Tangency (omega_split)
end Coeff

/-! ## Physical formulas (classical) -/

class RoughCore.Physical : Prop where
  diffOp_frameV [Period] {I : Type} [Fintype I] (i : Fin 4) : diffOp (I := I) (frameV i) = frameOp i
  momOp_frameV [Period] {I : Type} [Fintype I] (i : Fin 4) :
      momOp (I := I) (frameV i) = (-Complex.I) • frameOp i
  diffOp_smul [Period] {I : Type} [Fintype I] (c : ℝ) (v : ESU → V 4) :
      diffOp (I := I) (c • v) = c • diffOp v
  momOp_smul [Period] {I : Type} [Fintype I] (c : ℝ) (v : ESU → V 4) :
      momOp (I := I) (c • v) = c • momOp v

  dag_diffOp [Period] {I : Type} [Fintype I] {v : ESU → V 4} (hv : Per v) (h : Cm ESU 1 v) :
      (diffOp (I := I) v)† = - diffOp v - scalarOp (fun p => vfDiv v p)
  momOp_eq [Period] {I : Type} [Fintype I] {v : ESU → V 4} (hv : Per v) (h : Cm ESU 1 v) :
      momOp (I := I) v = (-Complex.I) • (diffOp v + scalarOp (fun p => (vfDiv v p : ℂ) / 2))

  diffOp_coeff [Period] {I : Type} [Fintype I] {v : ESU → V 4} {f : ESU → Arr I} (h : Continuous v)
    (hf : Per f) (g : Cm ESU 1 f) :
      diffOp v (coeff f) = coeff (vfDer v f)
  momOp_coeff [Period] {I : Type} [Fintype I] {v : ESU → V 4} {f : ESU → Arr I} (hv : Per v)
    (h : Cm ESU 1 v) (hf : Per f) (g : Cm ESU 1 f) :
      momOp v (coeff f) = coeff (vfMom v f)

  momOp_comm_matrixOp [Period] {I J : Type} [Fintype I] [Fintype J] {v : ESU → V 4}
    {a : ESU → Matrix J I ℂ} (hv : Per v) (h : Cm ESU 1 v) (ha : Per a) (g : Cm ESU 1 a) :
      momOp v ⊚ matrixOp a - matrixOp a ⊚ momOp v = (-Complex.I) • matrixOp (vfDer v a)
  momOp_comm_scalarOp [Period] {I : Type} [Fintype I] {v : ESU → V 4} {a : ESU → ℂ} (hv : Per v)
    (h : Cm ESU 1 v) (ha : Per a) (g : Cm ESU 1 a) :
      momOp (I := I) v ⊚ scalarOp a - scalarOp a ⊚ momOp v = (-Complex.I) • scalarOp (vfDer v a)
  momOp_comm [Period] {I : Type} [Fintype I] {v w : ESU → V 4} (hv : Per v) (h : Cm ESU 2 v)
    (hw : Per w) (g : Cm ESU 2 w) :
      momOp (I := I) v ⊚ momOp w - momOp w ⊚ momOp v = (-Complex.I) • momOp (vfBracket v w)

  mom_split [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {v : Hy (ESU → V 4)}
    (hv : Coeff b A v) (ht : Ev (IsTangent v)) :
      ∃ (a : Hy (Omega → ESU → ℂ)) (d : Hy (ESU → ℂ)), (∀ i, Coeff b A (a i)) ∧ Coeff b A d ∧
        Ev (momOp (I := I) v = (∑ i, scalarOp (a i) ⊚ omegaOp i) + scalarOp d)

export RoughCore.Physical (diffOp_frameV momOp_frameV diffOp_smul momOp_smul dag_diffOp momOp_eq
  diffOp_coeff momOp_coeff momOp_comm_matrixOp momOp_comm_scalarOp momOp_comm)

namespace Coeff
export RoughCore.Physical (mom_split)
end Coeff

/-! ## Probes -/

/-- The probe by a generator of conormal regularity. -/
def omegaProbe (i : Omega) : Probe := .vector (omegaV i)

namespace Probe

def dag : Probe → Probe
  | .vector v => .vector v
  | .scalar f => .scalar (fun p => conj (f p))
  | .clock d => .clock (!d)

@[simp] theorem gain_vector (v) : (vector v).gain = 0 := rfl
@[simp] theorem gain_scalar (f) : (scalar f).gain = 1 := rfl
@[simp] theorem gain_clock (d) : (clock d).gain = 1 := rfl
@[simp] theorem gain_omegaProbe (i) : (omegaProbe i).gain = 0 := rfl
@[simp] theorem gain_dag (g) : (dag g).gain = g.gain := by cases g <;> rfl

theorem gain_nonneg (g) : 0 ≤ gain g := by cases g <;> simp

section
variable [HPeriod] {g : Probe} {b : Budget} {t : Bool}

theorem Valid.of_true (h : g.Valid true b) : g.Valid t b := by
  cases g with
  | vector v =>
    obtain ⟨ha, hb⟩ := h
    exact ⟨ha, fun _ => hb rfl⟩
  | scalar _ => exact h
  | clock _ => exact h

theorem Valid.to_false (h : g.Valid t b) : g.Valid false b := by
  cases t
  · exact h
  · exact h.of_true
end

section
variable [HPeriod] [UIdx] {I J : Type} (g : Probe)

@[simp] theorem op_vector (v) : (vector v).op (I := I) = momOp v := rfl
@[simp] theorem op_scalar (f) : (scalar f).op (I := I) = scalarOp f := rfl
@[simp] theorem op_clock (d) : (clock d).op (I := I) = scalarOp (clockFn d) := rfl
@[simp] theorem op_omegaProbe (i) : (omegaProbe i).op (I := I) = omegaOp i := rfl

theorem ad_add (X Y : COp I J) : g.ad (X + Y) = g.ad X + g.ad Y := by
  simp only [ad, MatOp.mul_add, MatOp.add_mul]
  abel

theorem ad_smul (c : ℂ) (X : COp I J) : g.ad (c • X) = c • g.ad X := by
  simp only [ad, MatOp.mul_smul, MatOp.smul_mul, smul_sub]

def adLin : COp I J →ₗ[ℂ] COp I J where
  toFun := g.ad
  map_add' := g.ad_add
  map_smul' := g.ad_smul

@[simp] theorem ad_zero : g.ad (0 : COp I J) = 0 := map_zero g.adLin

@[simp] theorem ad_one : g.ad (1 : COp I I) = 0 := by simp [ad]

theorem ad_neg (X : COp I J) : g.ad (-X) = -g.ad X := map_neg g.adLin X

theorem ad_sub (X Y : COp I J) : g.ad (X - Y) = g.ad X - g.ad Y := map_sub g.adLin X Y

theorem ad_sum {α : Type*} (s : Finset α) (X : α → COp I J) :
    g.ad (∑ i ∈ s, X i) = ∑ i ∈ s, g.ad (X i) :=
  map_sum g.adLin X s

end

end Probe

section
variable [HPeriod] [UIdx] {I J : Type} (l : List Probe)

theorem adWord_append (m : List Probe) (X : COp I J) :
    adWord (l ++ m) X = adWord l (adWord m X) := by
  induction l <;> simp_all

theorem adWord_add (X Y : COp I J) : adWord l (X + Y) = adWord l X + adWord l Y := by
  induction l with
  | nil => simp
  | cons g l ih => simp only [adWord_cons, ih, Probe.ad_add]

theorem adWord_smul (c : ℂ) (X : COp I J) : adWord l (c • X) = c • adWord l X := by
  induction l with
  | nil => simp
  | cons g l ih => simp only [adWord_cons, ih, Probe.ad_smul]

def adWordLin : COp I J →ₗ[ℂ] COp I J where
  toFun := adWord l
  map_add' := adWord_add l
  map_smul' := adWord_smul l

@[simp] theorem adWord_zero : adWord l (0 : COp I J) = 0 := map_zero (adWordLin l)

theorem adWord_neg (X : COp I J) : adWord l (-X) = -adWord l X := map_neg (adWordLin l) X

theorem adWord_sub (X Y : COp I J) : adWord l (X - Y) = adWord l X - adWord l Y :=
  map_sub (adWordLin l) X Y

theorem adWord_sum {α : Type*} (s : Finset α) (X : α → COp I J) :
    adWord l (∑ i ∈ s, X i) = ∑ i ∈ s, adWord l (X i) :=
  map_sum (adWordLin l) X s

end

@[simp] theorem gainWord_nil : gainWord [] = 0 := rfl
@[simp] theorem gainWord_cons (g l) : gainWord (g :: l) = g.gain + gainWord l := rfl
theorem gainWord_append (l m) : gainWord (l ++ m) = gainWord l + gainWord m := by simp [gainWord]
theorem gainWord_nonneg (l) : 0 ≤ gainWord l := by
  induction l with
  | nil => simp
  | cons g l ih => rw [gainWord_cons]; exact add_nonneg g.gain_nonneg ih

@[simp] theorem gainWord_dag (l) : gainWord (l.map Probe.dag) = gainWord l := by
  simp [gainWord, Function.comp_def]

@[simp] theorem gainWord_omegaProbe (l : List Omega) : gainWord (l.map omegaProbe) = 0 := by
  induction l <;> simp_all

class RoughCore.Probes : Prop where
  mono_budget [HPeriod] {p : Probe} {t : Bool} {b c : Budget} (h : p.Valid t b) (hb : b ≤ c) :
      p.Valid t c
  dag [HPeriod] {p : Probe} {t : Bool} {b : Budget} (h : p.Valid t b) : p.dag.Valid t b
  op_dag [HPeriod] [UIdx] {I : Type} (p : Probe) : p.dag.op (I := I) = (p.op)†
  dag_ad [HPeriod] [UIdx] {I J : Type} (p : Probe) (X : COp I J) : (p.ad X)† = -p.dag.ad X†
  valid_omegaProbe [HPeriod] {t : Bool} {b : Budget} (i : Omega) : (omegaProbe i).Valid t b
  dag_adWord [HPeriod] [UIdx] {I J : Type} (l : List Probe) (X : COp I J) :
      (adWord l X)† = ((-1 : ℂ) ^ l.length) • adWord (l.map Probe.dag) X†

namespace Probe.Valid
export RoughCore.Probes (mono_budget dag)
end Probe.Valid

namespace Probe
export RoughCore.Probes (op_dag dag_ad)
end Probe

export RoughCore.Probes (valid_omegaProbe dag_adWord)

namespace Probe

variable [HPeriod] {I J K : Type}
variable {D : Hy (CField I) → Prop} {E : Hy (CField J) → Prop} {F : Hy (CField K) → Prop}
variable {X : Hy (COp I J)} {Y : Hy (COp J K)}

theorem ad_mul (p : Probe) (hd : Ready D D p.op) (he : Ready E E p.op) (hf : Ready F F p.op)
    (hy : Ready E F Y) (hx : Ready D E X) :
    Ev (p.ad (Y ⊚ X) = p.ad Y ⊚ X + Y ⊚ p.ad X) := by
  filter_upwards [hf.mul_assoc hy hx, hy.mul_assoc he hx, hy.mul_assoc hx hd]
    with _ h₁ h₂ h₃
  simp only [ad, MatOp.mul_sub, MatOp.sub_mul, h₁, h₂, h₃]
  abel

theorem ready_ad (p : Probe) (hd : Ready D D p.op) (he : Ready E E p.op)
    (hx : Ready D E X) : Ready D E (p.ad X) :=
  (he.mul hx).sub (hx.mul hd)

theorem comm_ap (p : Probe) (hd : Ready D D p.op) (he : Ready E E p.op)
    (hx : Ready D E X) {x : Hy (CField I)} (h : D x) :
    Ev (p.op (X x) = X (p.op x) + (p.ad X) x) := by
  filter_upwards [he.mul_ap hx h, hx.mul_ap hd h] with _ h₁ h₂
  rw [ad, MatOp.sub_ap, h₁, h₂]
  abel

end Probe

/-! ## Word products on test domains -/

section
variable {I : Type} {D : Hy (CField I) → Prop} {α : Type*} {G : Hy (α → COp I I)}

theorem ready_wordsOp (d : TestDom D) (h : ∀ a, Ready D D (G a)) (l : List α) :
    Ready D D (wordsOp (l.map G)) := by
  induction l with
  | nil => simp only [List.map_nil, wordsOp_nil]; exact Ready.one d
  | cons a l ih => simp only [List.map_cons, wordsOp_cons]; exact (h a).mul ih

theorem wordsOp_append (d : TestDom D) (h : ∀ a, Ready D D (G a)) (l m : List α) :
    Ev (wordsOp ((l ++ m).map G) = wordsOp (l.map G) ⊚ wordsOp (m.map G)) := by
  induction l with
  | nil => apply Ev.of_forall; simp
  | cons a l ih =>
    have e := (h a).mul_assoc (ready_wordsOp d h l) (ready_wordsOp d h m)
    filter_upwards [ih, e] with _ hl he
    rw [List.cons_append, List.map_cons, List.map_cons, wordsOp_cons, wordsOp_cons, hl, he]

theorem wordsOp_append_ap (d : TestDom D) (h : ∀ a, Ready D D (G a)) (l m : List α)
    {x : Hy (CField I)} (hx : D x) :
    Ev (wordsOp ((l ++ m).map G) x = wordsOp (l.map G) (wordsOp (m.map G) x)) := by
  have e := (ready_wordsOp d h l).mul_ap (ready_wordsOp d h m) hx
  filter_upwards [wordsOp_append d h l m, e] with _ he hx'
  rw [he, hx']

end

/-! ## Full domain and physical realization -/

class RoughCore.FullDomain : Prop where
  testDom [HPeriod] {I : Type} [Fintype I] : TestDom (Full (I := I))
  l2 [HPeriod] {I : Type} [Fintype I] {x : Hy (CField I)} (hx : Full x) : Ev (Fits 1 x)
  of_coeff [HPeriod] {I : Type} [Fintype I] {f : Hy (ESU → Arr I)} (hp : Ev (Per f))
    (hc : ∀ k : ℕ, Ev (Cm ESU k f)) :
      Full (coeff f)
  rep [HPeriod] {I : Type} [Fintype I] {x : Hy (CField I)} (hx : Full x) : Ev (CRep x (toFn x))
  cm [HPeriod] {I : Type} [Fintype I] {x : Hy (CField I)} (hx : Full x) (k : ℕ) :
      Ev (Cm ESU k (toFn x))
  full_coeff [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {f : Hy (ESU → Arr I)}
    (hf : Coeff b A f) :
      Full (coeff f)
  /-- A bound on the coefficients gives a (possibly volume-costly)
  full Sobolev bound. -/
  oball [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {f : Hy (ESU → Arr I)}
    (hf : Coeff b A f) (s : ℝ) :
      OBall b (full s) (coeff f) (A * Real.sqrt Period.rad)

namespace Full
export RoughCore.FullDomain (testDom l2 of_coeff rep cm)
end Full

namespace Coeff
export RoughCore.FullDomain (full_coeff oball)
end Coeff

attribute [charge_rule] RoughCore.FullDomain.testDom

namespace Full

variable [HPeriod] {I : Type} [Fintype I] {x y : Hy (CField I)} [RoughCore.FullDomain]

theorem congr (hx : Full x) (he : Ev (x = y)) : Full y := testDom.congr hx he

theorem of_fin (hx : Ev (FinSupp x)) : Full x := testDom.fin hx

theorem unit (i : Hy (CIdx × I)) : Full (unit i) := testDom.unit _

theorem zero : Full (I := I) 0 := testDom.zero

theorem add (hx : Full x) (hy : Full y) : Full (x + y) := testDom.add hx hy

theorem neg (hx : Full x) : Full (-x) := testDom.neg hx

theorem sub (hx : Full x) (hy : Full y) : Full (x - y) := testDom.sub hx hy

theorem smul (hx : Full x) (c : Hy ℂ) : Full (c • x) := testDom.smul _ hx

theorem rsmul (hx : Full x) (c : Hy ℝ) : Full (c • x) := testDom.rsmul _ hx

theorem sum {α : Type*} {s : Finset α} {x : Hy (α → CField I)}
    (hx : ∀ i ∈ s, Full (x i)) : Full (∑ i ∈ s, x i) :=
  testDom.sum hx

attribute [charge_rule] unit zero add neg sub smul rsmul sum

end Full

/-! ## Shifts -/

namespace Lane

variable [Period] {I : Type}

def sob : Lane → SobWt (CIdx × I)
  | .F => full
  | .T => temp

variable (i : Lane) (s t : ℝ)

theorem wt_eq : i.wt (I := I) = i.sob := by cases i <;> rfl

@[simp] theorem wt_zero : i.wt (I := I) 0 = 1 := by
  rw [wt_eq, SobWt.zero]

theorem wt_add : i.wt (I := I) (s + t) = i.wt s * i.wt t := by
  rw [wt_eq, SobWt.add]

theorem wt_neg : i.wt (I := I) (-s) = (i.wt s)⁻¹ := by
  rw [wt_eq, SobWt.neg]

theorem wt_sub : i.wt (I := I) (s - t) = i.wt s / i.wt t := by
  rw [wt_eq, SobWt.sub]

@[simp] theorem wt_inv : (i.wt (I := I) s)⁻¹ = i.wt (-s) :=
  (i.wt_neg s).symm

variable {s t}

theorem wt_mono (h : s ≤ t) : i.wt (I := I) s ≤ i.wt t := by
  rw [wt_eq]; exact SobWt.mono _ h

theorem wt_one_le (h : 0 ≤ s) : 1 ≤ i.wt (I := I) s := by
  rw [wt_eq]; exact SobWt.one_le _ h

theorem wt_le_one (h : s ≤ 0) : i.wt (I := I) s ≤ 1 := by
  rw [wt_eq]; exact SobWt.le_one _ h

end Lane

class RoughCore.ShiftAlgebra : Prop where
  adjust [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ} {m n : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : Shift b A m i j X) (hA : A ≲[b] B) (hm : m ≤ n) :
      Shift b B n i j X
  mono [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ} {m : ℝ} {i j : Lane}
    {X : Hy (COp I J)} (h : Shift b A m i j X) (hA : A ≲[b] B) :
      Shift b B m i j X
  order [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m n : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : Shift b A m i j X) (hm : m ≤ n) :
      Shift b A n i j X
  mono_budget [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b c : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : Shift b A m i j X) (hb : b ≤ c) :
      Shift c A m i j X
  congr [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {X Y : Hy (COp I J)} (h : Shift b A m i j X) (he : Ev (X = Y)) :
      Shift b A m i j Y

  zero [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane} :
      Shift (I := I) (J := J) b A m i j 0
  one [HPeriod] {I : Type} [Fintype I] {b : Budget} {i : Lane} : Shift (I := I) (J := I) b 1 0 i i 1
  add [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {X Y : Hy (COp I J)} (hx : Shift b A m i j X) (hy : Shift b A m i j Y) :
      Shift b A m i j (X + Y)
  neg [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {X : Hy (COp I J)} (hx : Shift b A m i j X) :
      Shift b A m i j (-X)
  sub [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {X Y : Hy (COp I J)} (hx : Shift b A m i j X) (hy : Shift b A m i j Y) :
      Shift b A m i j (X - Y)
  smul [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {X : Hy (COp I J)} (hx : Shift b A m i j X) (c : Hy ℂ) :
      Shift b (‖c‖ * A) m i j (c • X)
  rsmul [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {X : Hy (COp I J)} (hx : Shift b A m i j X) (c : Hy ℝ) :
      Shift b (c * A) m i j (c • X)
  sum [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {α : Type} {s : Finset α} {X : Hy (α → COp I J)} (hx : ∀ p ∈ s, Shift b A m i j (X p)) :
      Shift b A m i j (∑ p ∈ s, X p)
  dag [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {X : Hy (COp I J)} (hx : Shift b A m i j X) :
      Shift b A m j i X†
  vanishes [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (hx : Shift b A m i j X) (hz : Ev (A = 0)) :
      Ev (X = 0)

  mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : Budget} {A B : Hy ℝ}
    {m n : ℝ} {i j r : Lane} {X : Hy (COp I J)} {Z : Hy (COp J K)} (hz : Shift b A m j r Z)
    (hx : Shift b B n i j X) :
      Shift b (A * B) (m + n) i r (Z ⊚ X)
  pow [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {m : ℝ} {i : Lane} {T : Hy (COp I I)}
    (hx : Shift b A m i i T) (k : ℕ) :
      Shift b (A ^ k) (k * m) i i (T ^ k)

  omb [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {X : Hy (COp I J)} {s t : ℝ} (hx : Shift b A m i j X) (hs : t + m ≤ s) :
      OMB b (i.wt s) (j.wt t) X A
  omb_one [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (hx : Shift b A m i j X) :
      OMB b (i.wt m) 1 X A
  one_omb [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (hx : Shift b A m i j X) :
      OMB b 1 (j.wt (-m)) X A
  l2 [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {i j : Lane}
    {X : Hy (COp I J)} (hx : Shift b A 0 i j X) :
      OMB b 1 1 X A
  ready [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (hx : Shift b A m .F .F X) :
      Ready Full Full X

namespace Shift
export RoughCore.ShiftAlgebra (adjust mono order mono_budget congr zero one add neg sub smul rsmul
  sum dag vanishes mul pow omb omb_one one_omb l2 ready)
end Shift

attribute [charge_adjust] RoughCore.ShiftAlgebra.adjust
attribute [charge_rule] RoughCore.ShiftAlgebra.zero RoughCore.ShiftAlgebra.one
  RoughCore.ShiftAlgebra.add RoughCore.ShiftAlgebra.neg RoughCore.ShiftAlgebra.sub
  RoughCore.ShiftAlgebra.smul RoughCore.ShiftAlgebra.rsmul RoughCore.ShiftAlgebra.sum
  RoughCore.ShiftAlgebra.dag RoughCore.ShiftAlgebra.mul RoughCore.ShiftAlgebra.pow

/-- Moment for the time derivative. -/
def timeProbe : Probe := omegaProbe .time

@[simp] theorem gain_timeProbe : timeProbe.gain = 0 := rfl

class RoughCore.ShiftCriteria : Prop where
  /-- It suffices to test integral shifts. -/
  of_int [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane}
    {X : Hy (COp I J)} (h : ∀ s : ℤ, OMB b (i.wt (s + m)) (j.wt s) X A) :
      Shift b A m i j X
  /-- For temporal shifts, it suffices to test a single shift and time commutators. -/
  of_time [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} {s : ℝ}
    (h : ∀ n : ℕ, OMB b (temp (s + m)) (temp s) (adWord (List.replicate n timeProbe) X) A) :
      Shift b A m .T .T X
  neumann [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {i : Lane} {T : Hy (COp I I)}
    (hx : Shift b A 0 i i T) (hA : A ≺[b] 1) :
      Shift b 1 0 i i T.neumann
  neumann_mul [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {i : Lane} {T : Hy (COp I I)}
    (hx : Shift b A 0 i i T) (hA : A ≺[b] 1) :
      Ev (T.neumann ⊚ (1 - T) = 1)
  mul_neumann [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {i : Lane} {T : Hy (COp I I)}
    (hx : Shift b A 0 i i T) (hA : A ≺[b] 1) :
      Ev ((1 - T) ⊚ T.neumann = 1)

namespace Shift
export RoughCore.ShiftCriteria (of_int of_time neumann neumann_mul mul_neumann)
end Shift

class RoughCore.ShiftGenerators : Prop where
  weight [HPeriod] {I : Type} [Fintype I] {b : Budget} {i : Lane} (m : ℝ) :
      Shift (I := I) b 1 m i i (MatOp.weight (i.wt m))
  frameOp [HPeriod] {I : Type} [Fintype I] {b : Budget} (a : Fin 4) :
      Shift (I := I) b 1 1 .F .F (frameOp a)
  shift_matrixOp [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ}
    {M : Hy (ESU → Matrix J I ℂ)} (h : Coeff b A M) :
      Shift b A 0 .F .F (matrixOp M)
  shift_scalarOp [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {a : Hy (ESU → ℂ)}
    (h : Coeff b A a) :
      Shift (I := I) b A 0 .F .F (scalarOp a)
  shift_diffOp [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {v : Hy (ESU → V 4)}
    (h : Coeff b A v) :
      Shift (I := I) b A 1 .F .F (diffOp v)
  shift_momOp [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {v : Hy (ESU → V 4)}
    (h : Coeff b A v) :
      Shift (I := I) b A 1 .F .F (momOp v)

namespace Shift
export RoughCore.ShiftGenerators (weight frameOp)
end Shift

namespace Coeff
export RoughCore.ShiftGenerators (shift_matrixOp shift_scalarOp shift_diffOp shift_momOp)
end Coeff

attribute [charge_rule] RoughCore.ShiftGenerators.weight RoughCore.ShiftGenerators.frameOp
  RoughCore.ShiftGenerators.shift_matrixOp RoughCore.ShiftGenerators.shift_scalarOp
  RoughCore.ShiftGenerators.shift_diffOp RoughCore.ShiftGenerators.shift_momOp

/-! ## Conormal regularity and weak commutation -/

class RoughCore.OmegaCore : Prop where
  /-- The generators preserve temporal frequency, change spatial degree
  by at most one, and act fiberwise. -/
  omegaOp_band [Period] {I : Type} [Fintype I] (a : Omega) {i j : CIdx × I}
    (h : (omegaOp a).get j i ≠ 0) :
      j.1.1 = i.1.1 ∧ S3.deg j.1.2 ≤ S3.deg i.1.2 + 1 ∧ S3.deg i.1.2 ≤ S3.deg j.1.2 + 1 ∧ j.2 = i.2
  rowFin_omegaOp [Period] {I : Type} [Fintype I] (a : Omega) : (omegaOp (I := I) a).RowFin
  colFin_omegaOp [Period] {I : Type} [Fintype I] (a : Omega) : (omegaOp (I := I) a).ColFin
  ibp_omegaOp [Period] {I : Type} [Fintype I] (a : Omega) : GraphIBP (omegaOp (I := I) a)
  omegaOp_time [Period] {I : Type} [Fintype I] : omegaOp (I := I) .time = (-Complex.I) • frameOp 0

  testDom [HPeriod] {I : Type} [Fintype I] : TestDom (Conorm (I := I))
  l2 [HPeriod] {I : Type} [Fintype I] {x : Hy (CField I)} (hx : Conorm x) : Ev (Fits 1 x)
  fits [HPeriod] {I : Type} [Fintype I] {x : Hy (CField I)} (hx : Conorm x) (s : ℝ) :
      Ev (Fits (temp s) x)
  ready_omegaOp_full [HPeriod] {I : Type} [Fintype I] (a : Omega) :
      Ready (Full (I := I)) Full (omegaOp a)
  ready_omegaOp [HPeriod] {I : Type} [Fintype I] (a : Omega) :
      Ready (Conorm (I := I)) Conorm (omegaOp a)
  conorm [HPeriod] {I : Type} [Fintype I] {x : Hy (CField I)} (hx : Full x) : Conorm x

  /-- Criteria by commutators with the (fixed, banded) generators. -/
  ready_of_omega [HPeriod] {I J : Type} [Fintype I] [Fintype J] {i j : Lane} {X : Hy (COp I J)}
    (h : ∀ l : List Omega, ∃ (b : Budget) (A : Hy ℝ) (m : ℝ),
      Shift b A m i j (adWord (l.map omegaProbe) X)) :
      Ready i.dom j.dom X
  ready_conorm_of_omega [HPeriod] {I J : Type} [Fintype I] [Fintype J] {X : Hy (COp I J)}
    (h : ∀ l : List Omega, Ev (MMaps 1 1 (adWord (l.map omegaProbe) X))) :
      Ready Conorm Conorm X
  ready_conorm_neumann [HPeriod] {I : Type} [Fintype I] {T : Hy (COp I I)}
    (h : ∀ l : List Omega, Ev (MMaps 1 1 (adWord (l.map omegaProbe) T)))
    (hs : Ev (∃ c < 1, MBd 1 1 T c)) :
      Ready Conorm Conorm T.neumann

export RoughCore.OmegaCore (omegaOp_band rowFin_omegaOp colFin_omegaOp ibp_omegaOp omegaOp_time
  ready_omegaOp_full ready_omegaOp ready_of_omega ready_conorm_of_omega ready_conorm_neumann)

namespace Conorm
export RoughCore.OmegaCore (testDom l2 fits)
end Conorm

namespace Full
export RoughCore.OmegaCore (conorm)
end Full

attribute [charge_rule] RoughCore.OmegaCore.testDom RoughCore.OmegaCore.ready_omegaOp_full
  RoughCore.OmegaCore.ready_omegaOp

namespace Conorm

variable [HPeriod] {I : Type} [Fintype I] {x y : Hy (CField I)} [RoughCore.OmegaCore]

theorem congr (hx : Conorm x) (he : Ev (x = y)) : Conorm y := testDom.congr hx he

theorem of_fin (hx : Ev (FinSupp x)) : Conorm x := testDom.fin hx

theorem unit (i : Hy (CIdx × I)) : Conorm (unit i) := testDom.unit _

theorem zero : Conorm (I := I) 0 := testDom.zero

theorem add (hx : Conorm x) (hy : Conorm y) : Conorm (x + y) := testDom.add hx hy

theorem neg (hx : Conorm x) : Conorm (-x) := testDom.neg hx

theorem sub (hx : Conorm x) (hy : Conorm y) : Conorm (x - y) := testDom.sub hx hy

theorem smul (hx : Conorm x) (c : Hy ℂ) : Conorm (c • x) := testDom.smul _ hx

theorem rsmul (hx : Conorm x) (c : Hy ℝ) : Conorm (c • x) := testDom.rsmul _ hx

theorem sum {α : Type*} {s : Finset α} {x : Hy (α → CField I)}
    (hx : ∀ i ∈ s, Conorm (x i)) : Conorm (∑ i ∈ s, x i) :=
  testDom.sum hx

attribute [charge_rule] unit zero add neg sub smul rsmul sum

end Conorm

namespace Lane.dom

variable [RoughCore.FullDomain] [RoughCore.OmegaCore] [HPeriod]
variable {I : Type} [Fintype I] {i : Lane} {x : Hy (CField I)}

theorem testDom (i : Lane) : TestDom (i.dom (I := I)) := by
  cases i
  · exact Full.testDom
  · exact Conorm.testDom

theorem l2 (hx : i.dom x) : Ev (Fits 1 x) := by
  cases i
  · exact Full.l2 hx
  · exact Conorm.l2 hx

omit [RoughCore.FullDomain] in
theorem fits (hx : i.dom x) (s : ℝ) : Ev (Fits (i.wt s) x) := by
  cases i
  · exact hx s
  · exact Conorm.fits hx s

end Lane.dom

/-! ## The commutator condition -/

class RoughCore.Filtration : Prop where
  adjust [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A B : Hy ℝ}
    {m n : ℝ} {i j : Lane} {X : Hy (COp I J)} (h : Adic t b A m i j X) (hA : A ≲[b] B)
    (hm : m ≤ n) :
      Adic t b B n i j X
  mono [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A B : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : Adic t b A m i j X) (hA : A ≲[b] B) :
      Adic t b B m i j X
  order [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m n : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : Adic t b A m i j X) (hm : m ≤ n) :
      Adic t b A n i j X
  mono_budget [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b c : Budget} {A : Hy ℝ}
    {m : ℝ} {i j : Lane} {X : Hy (COp I J)} (h : Adic t b A m i j X) (hb : b ≤ c) :
      Adic t c A m i j X
  congr [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X Y : Hy (COp I J)} (h : Adic t b A m i j X) (he : Ev (X = Y)) :
      Adic t b A m i j Y

  zero [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} :
      Adic (I := I) (J := J) t b A m i j 0
  one [HPeriod] {I : Type} [Fintype I] {t : Bool} {b : Budget} {i : Lane} :
      Adic (I := I) (J := I) t b 1 0 i i 1
  add [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X Y : Hy (COp I J)} (hx : Adic t b A m i j X) (hy : Adic t b A m i j Y) :
      Adic t b A m i j (X + Y)
  neg [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (hx : Adic t b A m i j X) :
      Adic t b A m i j (-X)
  sub [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X Y : Hy (COp I J)} (hx : Adic t b A m i j X) (hy : Adic t b A m i j Y) :
      Adic t b A m i j (X - Y)
  smul [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (hx : Adic t b A m i j X) (c : Hy ℂ) :
      Adic t b (‖c‖ * A) m i j (c • X)
  rsmul [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (hx : Adic t b A m i j X) (c : Hy ℝ) :
      Adic t b (c * A) m i j (c • X)
  sum [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {α : Type} {s : Finset α} {X : Hy (α → COp I J)}
    (hx : ∀ p ∈ s, Adic t b A m i j (X p)) :
      Adic t b A m i j (∑ p ∈ s, X p)
  dag [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (hx : Adic t b A m i j X) :
      Adic t b A m j i X†
  vanishes [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (hx : Adic t b A m i j X) (hz : Ev (A = 0)) :
      Ev (X = 0)

  shift [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : Adic t b A m i j X) :
      Shift b A m i j X
  ready [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : Adic t b A m i j X) :
      Ready i.dom j.dom X
  rough [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : Adic t b A m i j X) :
      Rough b A m i j X
  ad [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} {p : Probe} (h : Adic t b A m i j X) (hp : p.Valid t b) :
      Adic t b A (m - p.gain) i j (p.ad X)
  word [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} {l : List Probe} (h : Adic t b A m i j X)
    (hl : ∀ g ∈ l, Probe.Valid t b g) :
      Adic t b A (m - gainWord l) i j (adWord l X)
  /-- Change both lanes to temporal. Free if either was already temporal;
  for F→F, need nonpositive order. -/
  toTT [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (h : Adic t b A m i j X) (hm : i = .F → j = .F → m ≤ 0) :
      Adic t b A m .T .T X

  /-- To check the temporal condition it suffices to test with unweighted output.
  The other shifts come for free by commuting with the time derivative. -/
  of_omb [HPeriod] {I J : Type} [Fintype I] [Fintype J] {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)}
    (h : ∀ {c : Budget}, b ≤ c → ∀ (l : List Probe), (∀ g ∈ l, Probe.Valid t c g) →
      OMB c (temp (m - gainWord l)) 1 (adWord l X) A) :
      Adic t b A m .T .T X

namespace Adic
export RoughCore.Filtration (adjust mono order mono_budget congr zero one add neg sub smul rsmul sum
  dag vanishes shift ready rough ad word toTT of_omb)
end Adic

attribute [charge_adjust] RoughCore.Filtration.adjust
attribute [charge_rule] RoughCore.Filtration.zero RoughCore.Filtration.one RoughCore.Filtration.add
  RoughCore.Filtration.neg RoughCore.Filtration.sub RoughCore.Filtration.smul
  RoughCore.Filtration.rsmul RoughCore.Filtration.sum RoughCore.Filtration.dag

namespace Adic

variable [HPeriod] {I J : Type} {t : Bool} {b : Budget} {A : Hy ℝ} {m : ℝ}
  {i j : Lane} {X : Hy (COp I J)}

/-- Introduction by exhibiting a condition stable under probing, at each larger budget.
No monotonicity of the condition is required. -/
theorem of_stable
    (P : Budget → ℝ → Hy (COp I J) → Prop)
    (bound : ∀ {c}, b ≤ c → ∀ {n} {Y : Hy (COp I J)}, P c n Y → Shift c A n i j Y)
    (step : ∀ {c}, b ≤ c → ∀ {n} {Y : Hy (COp I J)}, P c n Y →
      ∀ {g : Probe}, g.Valid t c → P c (n - g.gain) (g.ad Y))
    (seed : ∀ {c}, b ≤ c → P c m X) :
    Adic t b A m i j X where
  test h l hl := by
    apply bound h
    induction l with
    | nil => simpa only [gainWord_nil, adWord_nil, sub_zero] using seed h
    | cons g l ih =>
      simp only [gainWord_cons, adWord_cons]
      rw [add_comm, ← sub_sub]
      apply step h (ih (by intro a ha; exact hl a (by simp [ha]))) (hl _ (by simp))

end Adic

/-! Basic operations for `Rough` and `Smooth`. -/

namespace Rough

variable [RoughCore.Filtration] [HPeriod]
variable {I J : Type} [Fintype I] [Fintype J] {b c : Budget} {A B : Hy ℝ} {m n : ℝ}
variable {i j : Lane}
variable {X Y : Hy (COp I J)}

theorem adjust (h : Rough b A m i j X) (hA : A ≲[b] B) (hm : m ≤ n) : Rough b B n i j X :=
  Adic.adjust h hA hm

theorem mono (h : Rough b A m i j X) (hA : A ≲[b] B) : Rough b B m i j X :=
  Adic.mono h hA

theorem order (h : Rough b A m i j X) (hm : m ≤ n) : Rough b A n i j X :=
  Adic.order h hm

theorem mono_budget (h : Rough b A m i j X) (hb : b ≤ c) : Rough c A m i j X :=
  Adic.mono_budget h hb

theorem congr (h : Rough b A m i j X) (he : Ev (X = Y)) : Rough b A m i j Y :=
  Adic.congr h he

theorem zero : Rough (I := I) (J := J) b A m i j 0 := Adic.zero
theorem one : Rough (I := I) (J := I) b 1 0 i i 1 := Adic.one

theorem add (h : Rough b A m i j X) (g : Rough b A m i j Y) : Rough b A m i j (X + Y) :=
  Adic.add h g

theorem neg (h : Rough b A m i j X) : Rough b A m i j (-X) := Adic.neg h

theorem sub (h : Rough b A m i j X) (g : Rough b A m i j Y) : Rough b A m i j (X - Y) :=
  Adic.sub h g

theorem smul (h : Rough b A m i j X) (d : Hy ℂ) : Rough b (‖d‖ * A) m i j (d • X) :=
  Adic.smul h d

theorem rsmul (h : Rough b A m i j X) (d : Hy ℝ) : Rough b (d * A) m i j (d • X) :=
  Adic.rsmul h d

theorem sum {α : Type} {s : Finset α} {G : Hy (α → COp I J)}
    (h : ∀ a ∈ s, Rough b A m i j (G a)) : Rough b A m i j (∑ a ∈ s, G a) :=
  Adic.sum h

theorem dag (h : Rough b A m i j X) : Rough b A m j i X† := Adic.dag h

theorem vanishes (h : Rough b A m i j X) (hz : Ev (A = 0)) : Ev (X = 0) :=
  Adic.vanishes h hz

theorem shift (h : Rough b A m i j X) : Shift b A m i j X := Adic.shift h

theorem ready (h : Rough b A m i j X) : Ready i.dom j.dom X := Adic.ready h

theorem ad (h : Rough b A m i j X) {g : Probe} (hg : g.Valid true b) :
    Rough b A (m - g.gain) i j (g.ad X) :=
  Adic.ad h hg

theorem word (h : Rough b A m i j X) {l : List Probe} (hl : ∀ g ∈ l, Probe.Valid true b g) :
    Rough b A (m - gainWord l) i j (adWord l X) :=
  Adic.word h hl

attribute [charge_adjust] Rough.adjust
attribute [charge_rule] Rough.zero Rough.one Rough.add Rough.neg Rough.sub
attribute [charge_rule] Rough.smul Rough.rsmul Rough.sum Rough.dag

/-- Change both lanes to temporal for nonpositive order. -/
theorem tt (h : Rough b A m i j X) (hm : m ≤ 0) : Rough b A m .T .T X :=
  Adic.toTT h (fun _ _ => hm)

/-- Change target to temporal if source temporal. -/
theorem target (h : Rough b A m .T j X) : Rough b A m .T .T X :=
  Adic.toTT h (by simp)

/-- Change source to temporal if target temporal. -/
theorem source (h : Rough b A m i .T X) : Rough b A m .T .T X :=
  Adic.toTT h (by simp)

theorem of_omb (h : ∀ {c}, b ≤ c → ∀ l, (∀ g ∈ l, Probe.Valid true c g) →
    OMB c (temp (m - gainWord l)) 1 (adWord l X) A) :
    Rough b A m .T .T X :=
  Adic.of_omb h

end Rough

namespace Smooth

variable [RoughCore.Filtration] [HPeriod]
variable {I J : Type} [Fintype I] [Fintype J] {b c : Budget} {A B : Hy ℝ} {m n : ℝ}
variable {X Y : Hy (COp I J)}

theorem adjust (h : Smooth b A m X) (hA : A ≲[b] B) (hm : m ≤ n) : Smooth b B n X :=
  Adic.adjust h hA hm

theorem mono (h : Smooth b A m X) (hA : A ≲[b] B) : Smooth b B m X :=
  Adic.mono h hA

theorem order (h : Smooth b A m X) (hm : m ≤ n) : Smooth b A n X :=
  Adic.order h hm

theorem mono_budget (h : Smooth b A m X) (hb : b ≤ c) : Smooth c A m X :=
  Adic.mono_budget h hb

theorem congr (h : Smooth b A m X) (he : Ev (X = Y)) : Smooth b A m Y :=
  Adic.congr h he

theorem zero : Smooth (I := I) (J := J) b A m 0 := Adic.zero
theorem one : Smooth (I := I) (J := I) b 1 0 1 := Adic.one

theorem add (h : Smooth b A m X) (g : Smooth b A m Y) : Smooth b A m (X + Y) :=
  Adic.add h g

theorem neg (h : Smooth b A m X) : Smooth b A m (-X) := Adic.neg h

theorem sub (h : Smooth b A m X) (g : Smooth b A m Y) : Smooth b A m (X - Y) :=
  Adic.sub h g

theorem smul (h : Smooth b A m X) (d : Hy ℂ) : Smooth b (‖d‖ * A) m (d • X) :=
  Adic.smul h d

theorem rsmul (h : Smooth b A m X) (d : Hy ℝ) : Smooth b (d * A) m (d • X) :=
  Adic.rsmul h d

theorem sum {α : Type} {s : Finset α} {G : Hy (α → COp I J)}
    (h : ∀ a ∈ s, Smooth b A m (G a)) : Smooth b A m (∑ a ∈ s, G a) :=
  Adic.sum h

theorem dag (h : Smooth b A m X) : Smooth b A m X† := Adic.dag h

theorem vanishes (h : Smooth b A m X) (hz : Ev (A = 0)) : Ev (X = 0) :=
  Adic.vanishes h hz

theorem shift (h : Smooth b A m X) : Shift b A m .F .F X := Adic.shift h

theorem ready (h : Smooth b A m X) : Ready Full Full X := Adic.ready h

theorem ad (h : Smooth b A m X) {g : Probe} (hg : g.Valid false b) :
    Smooth b A (m - g.gain) (g.ad X) :=
  Adic.ad h hg

theorem word (h : Smooth b A m X) {l : List Probe} (hl : ∀ g ∈ l, Probe.Valid false b g) :
    Smooth b A (m - gainWord l) (adWord l X) :=
  Adic.word h hl

attribute [charge_adjust] Smooth.adjust
attribute [charge_rule] Smooth.zero Smooth.one Smooth.add Smooth.neg Smooth.sub
attribute [charge_rule] Smooth.smul Smooth.rsmul Smooth.sum Smooth.dag

theorem rough (h : Smooth b A m X) : Rough b A m .F .F X := Adic.rough h

theorem tt (h : Smooth b A m X) (hm : m ≤ 0) : Rough b A m .T .T X := h.rough.tt hm

end Smooth

/-! ## Generators -/

class RoughCore.Generators : Prop where
  smooth_matrixOp [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ}
    {M : Hy (ESU → Matrix J I ℂ)} (h : Coeff b A M) :
      Smooth b A 0 (matrixOp M)
  smooth_scalarOp [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {a : Hy (ESU → ℂ)}
    (h : Coeff b A a) :
      Smooth (I := I) b A 0 (scalarOp a)
  smooth_momOp [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {v : Hy (ESU → V 4)}
    (h : Coeff b A v) :
      Smooth (I := I) b A 1 (momOp v)
  smooth_diffOp [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {v : Hy (ESU → V 4)}
    (h : Coeff b A v) :
      Smooth (I := I) b A 1 (diffOp v)
  rough_matrixOp [HPeriod] {I J : Type} [Fintype I] [Fintype J] {i : Lane} {b : Budget} {A : Hy ℝ}
    {M : Hy (ESU → Matrix J I ℂ)} (h : Coeff b A M) :
      Rough b A 0 i i (matrixOp M)
  rough_scalarOp [HPeriod] {I : Type} [Fintype I] {i : Lane} {b : Budget} {A : Hy ℝ}
    {a : Hy (ESU → ℂ)} (h : Coeff b A a) :
      Rough (I := I) b A 0 i i (scalarOp a)
  ready_momOp [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {v : Hy (ESU → V 4)}
    (h : Coeff b A v) (ht : Ev (IsTangent v)) :
      Ready (Conorm (I := I)) Conorm (momOp v)
  ready_diffOp [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {v : Hy (ESU → V 4)}
    (h : Coeff b A v) (ht : Ev (IsTangent v)) :
      Ready (Conorm (I := I)) Conorm (diffOp v)
  ready_full [HPeriod] {I : Type} [Fintype I] {p : Probe} {t : Bool} {b : Budget}
    (h : p.Valid t b) :
      Ready (Full (I := I)) Full p.op
  ready [HPeriod] {I : Type} [Fintype I] {b : Budget} {p : Probe} (h : p.Valid true b) (i : Lane) :
      Ready (i.dom (I := I)) i.dom p.op
  frameOp [HPeriod] {I : Type} [Fintype I] {b : Budget} (a : Fin 4) :
      Smooth (I := I) b 1 1 (frameOp a)
  omegaOp [HPeriod] {I : Type} [Fintype I] {b : Budget} (a : Omega) :
      Smooth (I := I) b 1 1 (omegaOp a)
  wallOp [HPeriod] {I : Type} [Fintype I] {b : Budget} : Smooth (I := I) b 1 0 wallOp

namespace Coeff
export RoughCore.Generators (smooth_matrixOp smooth_scalarOp smooth_momOp smooth_diffOp
  rough_matrixOp rough_scalarOp ready_momOp ready_diffOp)
end Coeff

namespace Probe.Valid
export RoughCore.Generators (ready_full ready)
end Probe.Valid

namespace Smooth
export RoughCore.Generators (frameOp omegaOp wallOp)
end Smooth

attribute [charge_rule] RoughCore.Generators.smooth_matrixOp RoughCore.Generators.smooth_scalarOp
  RoughCore.Generators.smooth_momOp RoughCore.Generators.smooth_diffOp
  RoughCore.Generators.rough_matrixOp RoughCore.Generators.rough_scalarOp
  RoughCore.Generators.frameOp RoughCore.Generators.omegaOp RoughCore.Generators.wallOp

section
variable [HPeriod] [RoughCore.Filtration] [RoughCore.Generators]
variable {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {i : Lane} {v : Hy (ESU → V 4)}

@[charge_rule] theorem Coeff.rough_momOp (h : Coeff b A v) :
    Rough (I := I) b A 1 .F .F (momOp v) :=
  h.smooth_momOp.rough

@[charge_rule] theorem Coeff.rough_diffOp (h : Coeff b A v) :
    Rough (I := I) b A 1 .F .F (diffOp v) :=
  h.smooth_diffOp.rough

@[charge_rule] theorem Rough.frameOp (a : Fin 4) :
    Rough (I := I) b 1 1 .F .F (frameOp a) :=
  (Smooth.frameOp a).rough

@[charge_rule] theorem Rough.omegaOp (a : Omega) :
    Rough (I := I) b 1 1 .F .F (omegaOp a) :=
  (Smooth.omegaOp a).rough

@[charge_rule] theorem Rough.wallOp :
    Rough (I := I) b 1 0 i i wallOp := by
  cases i
  · exact Smooth.wallOp.rough
  · exact Smooth.wallOp.tt le_rfl

end

/-! ## Composition and inversion -/

class RoughCore.RoughAlgebra : Prop where
  mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : Budget} {A B : Hy ℝ}
    {m n : ℝ} {i j r : Lane} {X : Hy (COp I J)} {Z : Hy (COp J K)} (hz : Rough b A m j r Z)
    (hx : Rough b B n i j X) :
      Rough b (A * B) (m + n) i r (Z ⊚ X)
  pow [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {m : ℝ} {i : Lane} {T : Hy (COp I I)}
    (hx : Rough b A m i i T) (k : ℕ) :
      Rough b (A ^ k) (k * m) i i (T ^ k)
  /-- Small perturbation inverse to the identity minus this operator.
  See `Shift.mul_neumann`, `Shift.neumann_mul` for exact equations. -/
  neumann [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {i : Lane} {T : Hy (COp I I)}
    (hx : Rough b A 0 i i T) (hA : A ≺[b] 1) :
      Rough b 1 0 i i T.neumann

  /-- Commutator estimates, allowing a size on the probe side too.
  Probe commutators themselves are covered by `.ad`. -/
  comm_momOp [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} {v : Hy (ESU → V 4)} (hx : Rough b A m i j X) (hv : Coeff b B v)
    (ht : Ev (IsTangent v)) :
      Rough b (B * A) m i j (momOp v ⊚ X - X ⊚ momOp v)
  comm_diffOp [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} {v : Hy (ESU → V 4)} (hx : Rough b A m i j X) (hv : Coeff b B v)
    (ht : Ev (IsTangent v)) :
      Rough b (B * A) m i j (diffOp v ⊚ X - X ⊚ diffOp v)
  comm_scalarOp [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} {a : Hy (ESU → ℂ)} (hx : Rough b A m i j X) (ha : Coeff b B a) :
      Rough b (B * A) (m - 1) i j (scalarOp a ⊚ X - X ⊚ scalarOp a)
  comm_wallOp [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {X : Hy (COp I J)} (hx : Rough b A m i j X) :
      Rough b A (m - 1) i j (wallOp ⊚ X - X ⊚ wallOp)

namespace Rough
export RoughCore.RoughAlgebra (mul pow neumann comm_momOp comm_diffOp comm_scalarOp comm_wallOp)
end Rough

attribute [charge_rule] RoughCore.RoughAlgebra.mul RoughCore.RoughAlgebra.pow

class RoughCore.SmoothAlgebra : Prop where
  mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : Budget} {A B : Hy ℝ}
    {m n : ℝ} {X : Hy (COp I J)} {Z : Hy (COp J K)} (hz : Smooth b A m Z) (hx : Smooth b B n X) :
      Smooth b (A * B) (m + n) (Z ⊚ X)
  pow [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I I)}
    (hx : Smooth b A m T) (k : ℕ) :
      Smooth b (A ^ k) (k * m) (T ^ k)
  /-- Small perturbation inverse to the identity minus this operator.
  See `Shift.mul_neumann`, `Shift.neumann_mul` for exact equations. -/
  neumann [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {T : Hy (COp I I)}
    (hx : Smooth b A 0 T) (hA : A ≺[b] 1) :
      Smooth b 1 0 T.neumann

  /-- Commutator estimates, allowing a size on the probe side too.
  Probe commutators themselves are covered by `.ad`. -/
  comm_momOp [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} {v : Hy (ESU → V 4)} (hx : Smooth b A m X) (hv : Coeff b B v) :
      Smooth b (B * A) m (momOp v ⊚ X - X ⊚ momOp v)
  comm_diffOp [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} {v : Hy (ESU → V 4)} (hx : Smooth b A m X) (hv : Coeff b B v) :
      Smooth b (B * A) m (diffOp v ⊚ X - X ⊚ diffOp v)
  comm_scalarOp [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} {a : Hy (ESU → ℂ)} (hx : Smooth b A m X) (ha : Coeff b B a) :
      Smooth b (B * A) (m - 1) (scalarOp a ⊚ X - X ⊚ scalarOp a)
  comm_wallOp [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {X : Hy (COp I J)} (hx : Smooth b A m X) :
      Smooth b A (m - 1) (wallOp ⊚ X - X ⊚ wallOp)

namespace Smooth
export RoughCore.SmoothAlgebra (mul pow neumann comm_momOp comm_diffOp comm_scalarOp comm_wallOp)
end Smooth

attribute [charge_rule] RoughCore.SmoothAlgebra.mul RoughCore.SmoothAlgebra.pow

/-! ## A criterion for changing lanes

A typical application is with a wider-cone cutoff on the source
or target. The observation behind this criterion is that given
X C = X, one can insert as many copies of C as desired. Thus even
in the commutator conditions, where some copies may be differentiated,
there is still an undifferentiated copy to use for a lane switch.
-/

class RoughCore.LaneSwitch : Prop where
  of_full_source_cut [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {j : Lane} {X : Hy (COp I J)} {T : Hy (COp I I)} (hx : Rough b A m .F j X)
    (ht : Rough b 1 0 .F .F T) (hs : Shift b 1 0 .T .F T) (he : Ev (X ⊚ T = X)) :
      Rough b A m .T j X
  of_full_target_cut [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i : Lane} {X : Hy (COp I J)} {T : Hy (COp J J)} (hx : Rough b A m i .F X)
    (ht : Rough b 1 0 .F .F T) (hs : Shift b 1 0 .F .T T) (he : Ev (T ⊚ X = X)) :
      Rough b A m i .T X

namespace Rough
export RoughCore.LaneSwitch (of_full_source_cut of_full_target_cut)
end Rough

/-! ## Some exact product formulas in families -/

namespace Coeff

variable [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {b : Budget} {A B : Hy ℝ} {f : Hy (ESU → Matrix J I ℂ)} {g : Hy (ESU → Matrix K J ℂ)}
variable {a d : Hy (ESU → ℂ)} {v w : Hy (ESU → V 4)}

section
variable [BaseAPI] [RoughCore.Coefficient]

theorem mul_matrixOp (hg : Coeff b A g) (hf : Coeff b B f) :
    Ev (matrixOp g ⊚ matrixOp f = matrixOp (fun p => g p * f p)) := by
  filter_upwards [hg.memLp (p := 2), hf.memLp (p := 2)] with _ hg hf
  exact matrixOp_mul_matrixOp hg hf

theorem mul_scalarOp (ha : Coeff b A a) (hd : Coeff b B d) :
    Ev (scalarOp (I := I) a ⊚ scalarOp d = scalarOp (fun p => a p * d p)) := by
  filter_upwards [ha.memLp (p := 2), hd.memLp (p := 2)] with _ ha hd
  exact scalarOp_mul_scalarOp ha hd

theorem left_scalarOp (ha : Coeff b A a) (hf : Coeff b B f) :
    Ev (scalarOp a ⊚ matrixOp f = matrixOp (fun p => a p • f p)) := by
  filter_upwards [ha.memLp (p := 2), hf.memLp (p := 2)] with _ ha hf
  exact scalarOp_mul_matrixOp ha hf

theorem right_scalarOp (hf : Coeff b A f) (ha : Coeff b B a) :
    Ev (matrixOp f ⊚ scalarOp a = matrixOp (fun p => a p • f p)) := by
  filter_upwards [hf.memLp (p := 2), ha.memLp (p := 2)] with _ hf ha
  exact matrixOp_mul_scalarOp hf ha

end

section
variable [RoughCore.Physical]

theorem mom_comm_matrix (hv : Coeff b A v) (hf : Coeff b B f) :
    Ev (momOp v ⊚ matrixOp f - matrixOp f ⊚ momOp v =
      (-Complex.I) • matrixOp (vfDer v f)) := by
  filter_upwards [hv.per, hv.cm 1, hf.per, hf.cm 1] with _ hp hc hfp hfc
  exact momOp_comm_matrixOp hp hc hfp hfc

theorem mom_comm_scalar (hv : Coeff b A v) (ha : Coeff b B a) :
    Ev (momOp (I := I) v ⊚ scalarOp a - scalarOp a ⊚ momOp v =
      (-Complex.I) • scalarOp (vfDer v a)) := by
  filter_upwards [hv.per, hv.cm 1, ha.per, ha.cm 1] with _ hp hc hap hac
  exact momOp_comm_scalarOp hp hc hap hac

theorem mom_comm (hv : Coeff b A v) (hw : Coeff b B w) :
    Ev (momOp (I := I) v ⊚ momOp w - momOp w ⊚ momOp v =
      (-Complex.I) • momOp (vfBracket v w)) := by
  filter_upwards [hv.per, hv.cm 2, hw.per, hw.cm 2] with _ hp hc hwp hwc
  exact momOp_comm hp hc hwp hwc

theorem mom_eq (hv : Coeff b A v) :
    Ev (momOp (I := I) v =
      (-Complex.I) • (diffOp v + scalarOp (fun p => (vfDiv v p : ℂ) / 2))) := by
  filter_upwards [hv.per, hv.cm 1] with _ hp hc
  exact momOp_eq hp hc

end

end Coeff

/-! ## Contract -/

class RoughAPI : Prop where
  coefficient : RoughCore.Coefficient
  operations : RoughCore.Operations
  vector : RoughCore.Vector
  tangency : RoughCore.Tangency
  physical : RoughCore.Physical
  probes : RoughCore.Probes
  fullDomain : RoughCore.FullDomain
  shiftAlgebra : RoughCore.ShiftAlgebra
  shiftCriteria : RoughCore.ShiftCriteria
  shiftGenerators : RoughCore.ShiftGenerators
  omegaCore : RoughCore.OmegaCore
  filtration : RoughCore.Filtration
  generators : RoughCore.Generators
  roughAlgebra : RoughCore.RoughAlgebra
  smoothAlgebra : RoughCore.SmoothAlgebra
  laneSwitch : RoughCore.LaneSwitch

attribute [instance] RoughAPI.coefficient RoughAPI.operations RoughAPI.vector RoughAPI.tangency
  RoughAPI.physical RoughAPI.probes RoughAPI.fullDomain RoughAPI.shiftAlgebra RoughAPI.shiftCriteria
  RoughAPI.shiftGenerators RoughAPI.omegaCore RoughAPI.filtration RoughAPI.generators
  RoughAPI.roughAlgebra RoughAPI.smoothAlgebra RoughAPI.laneSwitch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
