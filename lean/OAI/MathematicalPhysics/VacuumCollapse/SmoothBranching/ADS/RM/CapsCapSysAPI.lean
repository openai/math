module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolCalc

/-!
# Algebra and construction of Snap

See `CapSys.Defs` for the criterion and setting. Here we state the main
results establishing our calculus. They include:
* inverse Fourier representation: the leading kernel profile at
  scale p is a rescaled `kernelIFT` (see in particular `Snap.step`);
* quantization, a means of obtaining operators with prescribed profiles;
* composition and adjoints;
* the first correction to composition in a commutator, with Poisson bracket.

Setting: see ADS lemma "Operator estimates at the wall", especially the principal-part and kernel estimates
with full frequency cutoffs at both ends. Snap is a single-scale
criterion capturing estimates of this kind (we do not require estimates
for derivatives of the kernel), and also supporting a purely spatial
version. For the enhanced first-commutator calculus, an application of
interest is the use of transported observables as part of a strategy
for based on evolution rather than explicit Fourier
integral operators.

The `space` and `cyl` cases mean spatial-only and spacetime respectively.
Absolute budgets are used (the cost A for instance need not be positive).
Typical scale assumptions are packaged as `SnapRange`.

Use `[SnapAPI]`. See also `KernelAPI`.

Supports the `charge` tactic to automate proofs that sums/products
etc. meet the criterion. For instance, in typical context:

```
example (h : Snap d b A p r (n+128) 2 X a) (hs : SnapRange b p r) :
    Snap d b (A*A) p r (n+8) 1 (X† ⊚ X)
      (fun x ξ => (a x ξ)ᴴ * a x ξ) := by
  charge [h, hs, hs.hp] <;> omega
```

Here h has both depth and regularity in excess of the requirements;
the tactic takes care of weakening it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Charge
open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open MeasureTheory

/-- The frequency scale p and the scale of allowed base variation r
(the latter usually just 1). -/
structure SnapRange (b : Budget) (p r : Hy ℝ) : Prop where
  hp : Ev (1 ≤ p)
  hr : Ev (1 ≤ r)
  hrp : r ≲[b] p

namespace SnapRange
variable {b : Budget} {p r : Hy ℝ}

theorem one (h : Ev (1 ≤ p)) : SnapRange b p 1 :=
  ⟨h, .of_forall le_rfl, .of_le (.of_forall zero_le_one) h⟩

theorem ppos (h : SnapRange b p r) : Ev (0 < p) := h.hp.mono (lt_of_lt_of_le zero_lt_one)
theorem rpos (h : SnapRange b p r) : Ev (0 < r) := h.hr.mono (lt_of_lt_of_le zero_lt_one)

end SnapRange

namespace Page

abbrev z : (d : Page) → d.M → ℝ
  | .space => S3.z
  | .cyl => ESU.z

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Smoothness : (d : Page) → ℕ∞ω → (d.M → E) → Prop
  | .space => Cm S3
  | .cyl => Cm ESU

abbrev frameD : (d : Page) → Fin d.dim → (d.M → E) → (d.M → E)
  | .space => Qderiv
  | .cyl => Ederiv

end Page

class SnapAPI.Fourier : Prop where
  /-- Inverse Fourier transform loses at most eight orders of decay
  and regularity. -/
  ift {b : Budget} {A : Hy ℝ} {n : ℕ} {m : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : Hy (V m → E)}
      (h : Fleet b A (n+8) f) (hm : m ≤ 4) :
    Fleet b A n (kernelIFT f)

  integrable {b : Budget} {A : Hy ℝ} {n : ℕ} {m : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : Hy (V m → E)}
      (h : Fleet b A n f) (hn : m < n) :
    Ev (Integrable f)

  integrable_plus {b : Budget} {A : Hy ℝ} {n : ℕ} {m : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : Hy (V m → E)}
      (h : Fleet b A n f) (hn : m < n) :
    Ev (∀ z, Integrable (fun ξ => plusExp ξ z • f ξ))

  kernelIFT_add {b : Budget} {A B : Hy ℝ} {n : ℕ} {m : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f g : Hy (V m → E)}
      (h : Fleet b A n f) (hg : Fleet b B n g) (hn : m < n) :
    Ev (kernelIFT (f+g) = kernelIFT f + kernelIFT g)

  kernelIFT_sub {b : Budget} {A B : Hy ℝ} {n : ℕ} {m : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f g : Hy (V m → E)}
      (h : Fleet b A n f) (hg : Fleet b B n g) (hn : m < n) :
    Ev (kernelIFT (f-g) = kernelIFT f - kernelIFT g)

  /-- Fourier inversion. -/
  inversion {b : Budget} {A : Hy ℝ} {n : ℕ} {m : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : Hy (V m → E)}
      (h : Fleet b A n f) (hm : m ≤ 4) (hn : 16 ≤ n) :
    Ev (∀ ξ, ∫ z, plusExp ξ (-z) • kernelIFT f z = f ξ)

  /-- Multiplication by a coordinate in kernel variables. -/
  moment {b : Budget} {A : Hy ℝ} {n : ℕ} {m : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : Hy (V m → E)}
      (h : Fleet b A n f) (hm : m ≤ 4) (hn : 16 ≤ n) :
    Ev (∀ i z, z i • kernelIFT f z = Complex.I • kernelIFT (pd i f) z)

  lip {b : Budget} {A : Hy ℝ} {n : ℕ} {m : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : Hy (V m → E)}
      (h : Fleet b A n f) (hn : 1 ≤ n) (x y : Hy (V m)) :
    ‖f x - f y‖ ≲[b] A * ‖x-y‖ / (1 + min ‖x‖ ‖y‖)^n

namespace Fleet
export SnapAPI.Fourier (ift integrable integrable_plus kernelIFT_add kernelIFT_sub inversion
  moment lip)
end Fleet

class SnapAPI.Profiles : Prop where
  per [HPeriod] {d : Page} {b : Budget} {A r : Hy ℝ} {n k : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Hy (d.M → d.Vec → E)}
      (h : Profile d b A r n k a) : Ev (d.Per a)
  cont [HPeriod] {d : Page} {b : Budget} {A r : Hy ℝ} {n k : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Hy (d.M → d.Vec → E)}
      (h : Profile d b A r n k a) : Ev (Continuous (Function.uncurry a))

  /-- A C¹¹ type consequence: base derivatives are Lipschitz profiles. -/
  frame [HPeriod] {d : Page} {b : Budget} {A r : Hy ℝ} {n : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Hy (d.M → d.Vec → E)}
      (h : Profile d b A r n 2 a) (hr : Ev (1 ≤ r)) (i : Fin d.dim) :
    Profile d b (A * r) r n 1 (fun x ξ => d.frameD i (fun y => a y ξ) x)
  cm [HPeriod] {d : Page} {b : Budget} {A r : Hy ℝ} {n : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Hy (d.M → d.Vec → E)}
      (h : Profile d b A r n 2 a) (hr : Ev (1 ≤ r)) :
    Ev (∀ ξ, d.Smoothness 1 (fun x => a x ξ))

  freq_pd [HPeriod] {d : Page} {b : Budget} {A r : Hy ℝ} {n : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Hy (d.M → d.Vec → E)}
      (h : Profile d b A r (n+1) 1 a) (i : Fin d.dim) :
    Profile d b A r n 1 (fun x => pd i (a x))

  /-- Criterion in terms of joint derivatives. Two extra derivatives
  suffice, for either level of base regularity. -/
  of_jet [HPeriod] {d : Page} {b : Budget} {A : Hy ℝ} {n k : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Hy (d.M → d.Vec → E)}
      [CompleteSpace E] (hp : Ev (d.Per a))
      (h : ∀ (s : Hy d.Chart) (x : Hy d.Vec), Ev (‖x‖ ≤ 1/8) → ∀ ξ : Hy d.Vec,
        JetAt b (n+2) (A / (1 + ‖ξ‖)^n)
          (fun z : d.Vec × d.Vec => a (d.pt s z.1) z.2) (x,ξ)) :
    Profile d b A 1 n k a

  /-- Piecewise symbol with matching values along the wall, and also
  matching derivatives if at level two. -/
  glue [HPeriod] {d : Page} {b : Budget} {A r : Hy ℝ} {n k : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Hy (d.M → d.Vec → E)}
      {a' : Hy (d.M → d.Vec → E)}
      (h : Profile d b A r n k a) (g : Profile d b A r n k a')
      (hr : Ev (1 ≤ r)) (hm : Ev (∀ x, d.z x = 0 → a x = a' x))
      (hd : 2 ≤ k → Ev (∀ x, d.z x = 0 → ∀ i ξ,
        d.frameD i (fun y => a y ξ) x = d.frameD i (fun y => a' y ξ) x)) :
    Profile d b A r n k (fun x => if 0 ≤ d.z x then a x else a' x)

  bilinear [HPeriod] {d : Page} {b : Budget} {A B r : Hy ℝ} {n k : ℕ} {E F G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] {a : Hy (d.M → d.Vec → E)}
      {f : Hy (d.M → d.Vec → F)} (T : E →L[ℝ] F →L[ℝ] G)
      (h : Profile d b A r n k a) (g : Profile d b B r n k f) :
    Profile d b (A * B) r n k (fun x ξ => T (a x ξ) (f x ξ))

  mat_mul [HPeriod] {d : Page} {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {b : Budget}
      {A B r : Hy ℝ} {n k : ℕ} {α : Hy (d.Sym I J)} {β : Hy (d.Sym L I)}
      (h : Profile d b A r n k α) (g : Profile d b B r n k β) :
    Profile d b (A * B) r n k (fun x ξ => α x ξ * β x ξ)

  /-- A smooth factor on the spatial base. -/
  with_smooth [HPeriod] {b : Budget} {A r : Hy ℝ} {n k : ℕ} {E F G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace F]
      (T : F →L[ℝ] E →L[ℝ] G) {a' : Hy (S3 → V 3 → E)}
      (h : Profile .space b A r n k a') (hr : Ev (1 ≤ r))
      {v : S3 → F} (hv : Cm S3 2 v) :
    Profile .space b A r n k (fun x ξ => T (v x) (a' x ξ))

  /-- Compactly supported smooth frequency profile. -/
  of_freq [HPeriod] {d : Page} {b : Budget} {r : Hy ℝ} {n k : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      {v : d.Vec → E} (hv : ContDiff ℝ n v) (hs : HasCompactSupport v) :
    Profile d b 1 r n k (fun _ => v)

  with_lip [HPeriod] {d : Page} {b : Budget} {A B r : Hy ℝ} {n : ℕ} {E F G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] {a : Hy (d.M → d.Vec → E)}
      (T : F →L[ℝ] E →L[ℝ] G) {v : Hy (d.M → F)}
      (h : Profile d b A r n 1 a) (hv : ∀ x : Hy d.M, ‖v x‖ ≲[b] B)
      (hl : ∀ x y : Hy d.M, ‖v x - v y‖ ≲[b] B * r * d.cdist x y) :
    Profile d b (B * A) r n 1 (fun x ξ => T (v x) (a x ξ))

namespace Profile
export SnapAPI.Profiles (per cont frame cm freq_pd of_jet glue bilinear mat_mul with_smooth
  of_freq with_lip)
end Profile

class SnapAPI.ProfileKernels : Prop where
  /-- The profile class passes to inverse Fourier transforms. -/
  ift [HPeriod] {d : Page} {b : Budget} {A r : Hy ℝ} {n k : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {a : Hy (d.M → d.Vec → E)}
      (h : Profile d b A r (n+8) k a) (hr : Ev (1 ≤ r)) :
    Profile d b A r n k (fun x => kernelIFT (a x))

  frame_kernelIFT [HPeriod] {d : Page} {b : Budget} {A r : Hy ℝ} {n : ℕ} {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {a : Hy (d.M → d.Vec → E)}
      (h : Profile d b A r n 2 a) (hr : Ev (1 ≤ r)) (hn : 8 ≤ n) :
    Ev (∀ i x z, d.frameD i (fun y => kernelIFT (a y) z) x =
      kernelIFT (fun ξ => d.frameD i (fun y => a y ξ) x) z)

namespace Profile
export SnapAPI.ProfileKernels (ift frame_kernelIFT)
end Profile

class SnapAPI.Basic : Prop where
  mono [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B p r : Hy ℝ}
      {n k : ℕ} {a : Hy (d.Sym I J)} {X : Hy (d.Op I J)}
      (h : Snap d b A p r n k X a) (hA : A ≲[b] B) :
    Snap d b B p r n k X a
  lower [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n n' k : ℕ} {a : Hy (d.Sym I J)} {X : Hy (d.Op I J)}
      (h : Snap d b A p r n k X a) (hp : Ev (1 ≤ p)) (hn : n' ≤ n) :
    Snap d b A p r n' k X a
  adjust [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget}
      {A B p r r' : Hy ℝ} {n n' k k' : ℕ} {a : Hy (d.Sym I J)} {X : Hy (d.Op I J)}
      (h : Snap d b A p r n k X a) (hp : Ev (1 ≤ p))
      (hA : A ≲[b] B) (hr : r ≲[b] r') (hn : n' ≤ n) (hk : k' ≤ k) :
    Snap d b B p r' n' k' X a
  mono_budget [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b b' : Budget}
      {A p r : Hy ℝ} {n k : ℕ} {a : Hy (d.Sym I J)} {X : Hy (d.Op I J)}
      (h : Snap d b A p r n k X a) (hb : b ≤ b') :
    Snap d b' A p r n k X a
  congr [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {a a' : Hy (d.Sym I J)} {X X' : Hy (d.Op I J)}
      (h : Snap d b A p r n k X a) (hX : Ev (X = X')) (ha : Ev (a = a')) :
    Snap d b A p r n k X' a'
  rescale [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p q r : Hy ℝ}
      {n k : ℕ} {a : Hy (d.Sym I J)} {X : Hy (d.Op I J)} (h : Snap d b A p r n k X a)
      (hp : Ev (1 ≤ p)) (hq : Ev (1 ≤ q)) (hpq : p ≐[b] q) (hn : 5 ≤ n) :
    Snap d b A q r n k X (fun x ξ => a x ((q/p) • ξ))

  zero [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} : Snap (I := I) (J := J) d b A p r n k 0 0
  smul [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B p r : Hy ℝ}
      {n k : ℕ} {a : Hy (d.Sym I J)} {X : Hy (d.Op I J)}
      (h : Snap d b A p r n k X a) {c : Hy ℂ} (hc : ‖c‖ ≲[b] B) :
    Snap d b (B * A) p r n k (c • X) (c • a)
  neg [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {a : Hy (d.Sym I J)} {X : Hy (d.Op I J)} (h : Snap d b A p r n k X a) :
    Snap d b A p r n k (-X) (-a)
  add [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {a a' : Hy (d.Sym I J)} {X X' : Hy (d.Op I J)}
      (h : Snap d b A p r n k X a) (g : Snap d b A p r n k X' a') (hn : 5 ≤ n) :
    Snap d b A p r n k (X + X') (a + a')
  sub [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {a a' : Hy (d.Sym I J)} {X X' : Hy (d.Op I J)}
      (h : Snap d b A p r n k X a) (g : Snap d b A p r n k X' a') (hn : 5 ≤ n) :
    Snap d b A p r n k (X - X') (a - a')
  sum [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {ι : Type} {s : Finset ι} {Z : Hy (ι → d.Op I J)} {g : Hy (ι → d.Sym I J)}
      (h : ∀ i ∈ s, Snap d b A p r n k (Z i) (g i)) (hn : 5 ≤ n) :
    Snap d b A p r n k (∑ i ∈ s, Z i) (∑ i ∈ s, g i)

  cell_iff [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {a : Hy (d.Sym I J)} {X : Hy (d.Op I J)} (hn : 5 ≤ n) :
    Snap d b A p r n k X a ↔
    ∀ j i, Snap d b A p r n k (X.cell j i)
      (fun x ξ => .of fun _ _ => a x ξ j i)

namespace Snap
export SnapAPI.Basic (mono lower adjust mono_budget congr rescale zero smul neg add sub sum
  cell_iff)
end Snap

class SnapAPI.Gain : Prop where
  /-- Smallness of the principal at a point gives a gain for the
  kernel at that output point. -/
  bound_at [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B p r : Hy ℝ}
      {n k : ℕ} {a : Hy (d.Sym I J)} {X : Hy (d.Op I J)}
      (h : Snap d b A p r (n+16) k X a) (hs : SnapRange b p r)
      {x : Hy d.M} (hf : Fleet b B (n+8) (a x))
      (hB : A * (r/p) ≲[b] B) (y : Hy d.M) :
    ‖kernel d X x y‖ ≲[b] B * p ^ d.dim / (1 + p * d.cdist x y)^n

  /-- A vanishing principal gives gain r/p for the kernel. -/
  gain [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {X : Hy (d.Op I J)} (h : Snap d b A p r (n+16) k X 0) (hs : SnapRange b p r) :
    Swift d b (A * (r/p)) p n X

  /-- Pay two powers instead of testing for the translated error gain. -/
  of_swift [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {X : Hy (d.Op I J)} (h : Swift d b (A * (r/p)^2) p n X) (hs : SnapRange b p r) :
    Snap d b A p r n k X 0
  of_swift_one [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget}
      {A p r : Hy ℝ} {n : ℕ} {X : Hy (d.Op I J)}
      (h : Swift d b (A * (r/p)) p n X) (hs : SnapRange b p r) :
    Snap d b A p r n 1 X 0

  zero_op [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {a : Hy (d.Sym I J)}
      (h : Profile d b (A * (r/p)) r (n+24) k a) (hs : SnapRange b p r) :
    Snap d b A p r n k 0 a
  revise [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {a a' : Hy (d.Sym I J)} {X : Hy (d.Op I J)} (h : Snap d b A p r (n+32) k X a)
      (ha : Profile d b (A * (r/p)) r (n+32) k (a' - a)) (hs : SnapRange b p r) :
    Snap d b A p r n k X a'

  /-- Upgrade by profile size at level one. -/
  improve [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget}
      {A B p r r' : Hy ℝ} {n : ℕ} {a : Hy (d.Sym I J)} {X : Hy (d.Op I J)}
      (h : Snap d b A p r (n+16) 1 X a) (hs : SnapRange b p r)
      (hs' : SnapRange b p r') (ha : Profile d b B r' (n+8) 1 a)
      (hB : A * r ≲[b] B * r') :
    Snap d b B p r' n 1 X a

  /-- Left multiplication with profile size improvement. -/
  of_multiply [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget}
      {A B p r r' : Hy ℝ} {n : ℕ} {a : Hy (d.Sym I J)} {X : Hy (d.Op I J)}
      (h : Snap d b A p r (n+16) 1 X a) (hs : SnapRange b p r)
      (hs' : SnapRange b p r') {μ : Hy (d.M → ℂ)}
      (hc : Ev (Continuous μ)) (hp : Ev (d.Per μ))
      (ha : Profile d b B r' (n+8) 1 (fun x ξ => μ x • a x ξ))
      (hB : ∀ x : Hy d.M, ‖μ x‖ * A * r ≲[b] B * r') :
    Snap d b B p r' n 1 (d.waves.sop μ ⊚ X) (fun x ξ => μ x • a x ξ)

namespace Snap
export SnapAPI.Gain (bound_at gain of_swift of_swift_one zero_op revise improve of_multiply)
end Snap

class SnapAPI.Ops : Prop where
  dag [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {a : Hy (d.Sym I J)} {X : Hy (d.Op I J)}
      (h : Snap d b A p r (n+32) k X a) (hs : SnapRange b p r) :
    Snap d b A p r n k X† (fun x ξ => (a x ξ)ᴴ)

  mul [HPeriod] {d : Page} {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {b : Budget}
      {A B p r : Hy ℝ} {n k : ℕ} {a : Hy (d.Sym I J)} {f : Hy (d.Sym L I)} {X : Hy (d.Op I J)}
      {Y : Hy (d.Op L I)} (h : Snap d b A p r (n+64) k X a)
      (g : Snap d b B p r (n+64) k Y f) (hs : SnapRange b p r) :
    Snap d b (A * B) p r n k (X ⊚ Y) (fun x ξ => a x ξ * f x ξ)

  sbar [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ} {n k : ℕ}
      {T : Hy (SOp I J)} {α : Hy (Page.space.Sym I J)}
      (h : Snap .space b A p r n k T α) (hn : 5 ≤ n) :
    Snap .space b A p r n k (sbarMat T) (fun x ξ => (α x (-ξ)).map conj)

  reflect [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ} {n k : ℕ}
      {T : Hy (SOp I J)} {α : Hy (Page.space.Sym I J)}
      (h : Snap .space b A p r (n+32) k T α) (hs : SnapRange b p r) (u : Reflection) :
    Snap .space b A p r n k (sreflectOp u ⊚ T ⊚ sreflectOp u)
      (fun x ξ => α (u.space x) (Reflection.rot x *ᵥ ξ))

  /-- On the cylinder we give the result directly at kernel level. -/
  reflect_cyl [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {T : Hy (COp I J)} {α : Hy (Page.cyl.Sym I J)}
      (h : Snap .cyl b A p r (n+32) k T α) (hs : SnapRange b p r) (u : Reflection) :
    let K : Hy (ESU → ESU → Matrix J I ℂ) :=
      fun x y => kernel .cyl T (u.map x) (u.map y)
    Snap .cyl b A p r n k (kernelOp .cyl K)
      (fun x ξ => α (u.map x) (Reflection.rot4 x.2 *ᵥ ξ)) ∧
      Ev (kernel .cyl (kernelOp .cyl K) = K)

  smatrix_mul [HPeriod] {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {b : Budget}
      {A p r : Hy ℝ} {n k : ℕ} {T : Hy (SOp I J)} {α : Hy (Page.space.Sym I J)}
      (h : Snap .space b A p r n k T α) (hs : SnapRange b p r)
      {v : S3 → Matrix L J ℂ} (hv : Cm S3 2 v) (hn : 5 ≤ n) :
    Snap .space b A p r n k (smatrixOp v ⊚ T) (fun x ξ => v x * α x ξ)

namespace Snap
export SnapAPI.Ops (dag mul sbar reflect reflect_cyl smatrix_mul)
end Snap

class SnapAPI.Comm : Prop where
  /-- Spatial first-commutator formula. Cross centrality with the full
  operators as well as the profiles ensures cancellation of even the
  unknown first-order errors in the kernels. -/
  comm [HPeriod] {I : Type} [Fintype I] {b : Budget} {A B p r : Hy ℝ} {n : ℕ} {X Y : Hy (SOp I I)}
      {a f : Hy (Page.space.Sym I I)} (h : Snap .space b A p r (n+96) 2 X a)
      (g : Snap .space b B p r (n+96) 2 Y f) (hs : SnapRange b p r)
      (hh : Ev (∀ x ξ y η, Commute (a x ξ) (f y η)))
      (hx : Ev (∀ x ξ y z, Commute (a x ξ) (kernel .space Y y z)))
      (hy : Ev (∀ x ξ y z, Commute (f x ξ) (kernel .space X y z))) :
    Snap .space b (A * B * (r/p)) p r n 1 (X ⊚ Y - Y ⊚ X)
      ((Complex.I * p : ℂ)⁻¹ • spatialPoisson a f)

  /-- A convenient case of the cross centrality hypothesis: both
  operators are block diagonal, exactly, and both profiles are scalar
  on each block. -/
  comm_index [HPeriod] {I : Type} [Fintype I] {b : Budget} {A B p r : Hy ℝ} {n : ℕ}
      {X Y : Hy (SOp I I)} {a f : Hy (Page.space.Sym I I)} {ι : Type} (tag : I → ι)
      (h : Snap .space b A p r (n+96) 2 X a)
      (g : Snap .space b B p r (n+96) 2 Y f) (hs : SnapRange b p r)
      (hoff : Ev (∀ x ξ i j, i ≠ j → a x ξ i j = 0 ∧ f x ξ i j = 0))
      (hdiag : Ev (∀ x ξ i j, tag i = tag j →
        a x ξ i i = a x ξ j j ∧ f x ξ i i = f x ξ j j))
      (hop : Ev (∀ i j, tag i.2 ≠ tag j.2 → X.get i j = 0 ∧ Y.get i j = 0)) :
    Snap .space b (A * B * (r/p)) p r n 1 (X ⊚ Y - Y ⊚ X)
      ((Complex.I * p : ℂ)⁻¹ • spatialPoisson a f)

namespace Snap
export SnapAPI.Comm (comm comm_index)
end Snap

class SnapAPI.Quant : Prop where
  /-- Quantization. -/
  quant [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {a : Hy (d.Sym I J)} (h : Profile d b A r (n+64) k a) (hs : SnapRange b p r) :
    Snap d b A p r n k (snapQuant d p a) a

  /-- Quantization estimate even for continuous (in base) profiles. -/
  swift_quant [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p : Hy ℝ}
      {n : ℕ} {a : Hy (d.Sym I J)} (h : ∀ x : Hy d.M, Fleet b A (n+32) (a x))
      (hc : Ev (Continuous (Function.uncurry a))) (hper : Ev (d.Per a))
      (hp : Ev (1 ≤ p)) :
    Swift d b A p n (snapQuant d p a)

  /-- Zero entries in the input symbol give exactly zero entries in
  the quantization. -/
  quant_entry [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget}
      {A p r : Hy ℝ} {n k : ℕ} {a : Hy (d.Sym I J)}
      (h : Profile d b A r n k a) (hn : 5 ≤ n) (hp : Ev (1 ≤ p)) :
    Ev (∀ j i, (∀ x ξ, a x ξ j i = 0) → (snapQuant d p a).entry j i = 0)

  /-- Quantization in a single cell, with its exact kernel specified. -/
  of_cell [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {a : Hy (d.Sym I J)}
      (h : Profile d b A r (n+64) k a) (hs : SnapRange b p r) (s : Hy d.Chart)
      (hm : Ev (∀ x, d.weight s meshCap x ≠ 1 → a x = 0)) :
    let K : Hy (d.M → d.M → Matrix J I ℂ) :=
      cellKernel d s meshCap meshCap (fun x ξ => a x (p⁻¹ • ξ))
    Snap d b A p r n k (kernelOp d K) a ∧ Ev (kernel d (kernelOp d K) = K)

namespace Snap
export SnapAPI.Quant (quant of_cell)
end Snap

namespace Swift
export SnapAPI.Quant (swift_quant)
end Swift

namespace Profile
export SnapAPI.Quant (quant_entry)
end Profile

class SnapAPI.Approx : Prop where
  /-- Compare the exponential-step kernel with the leading kernel in
  frame variables. -/
  step [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {a : Hy (d.Sym I J)} {X : Hy (d.Op I J)}
      (h : Snap d b A p r (n+64) k X a) (hs : SnapRange b p r)
      (x : Hy d.M) (z : Hy d.Vec) :
    ‖stepKernel d p X x z - kernelIFT (a x) z‖ ≲[b]
      A * (r/p) / (1 + ‖z‖)^n

  /-- Approximation by frozen torus quantization. -/
  torus [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p r : Hy ℝ}
      {n k : ℕ} {a : Hy (d.Sym I J)} {X : Hy (d.Op I J)}
      (h : Snap d b A p r (n+64) k X a) (hs : SnapRange b p r)
      (s : Hy d.Chart) (x y z : Hy d.Vec)
      (hx : Ev (‖x‖ ≤ 1/4)) (hy : Ev (‖y‖ ≤ 1/4)) (hz : Ev (‖z‖ ≤ 1/4)) :
    ‖chartKernel d s X x z -
      ∑' j, osc j (x-z) • d.chartSym s a y (p⁻¹ • freq j)‖ ≲[b]
      A * (r/p + r * ‖x-y‖) * p ^ d.dim / (1 + p * ‖x-z‖)^n

  torus_summable [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget}
      {A p r : Hy ℝ} {n k : ℕ} {a : Hy (d.Sym I J)}
      (h : Profile d b A r n k a) (hp : Ev (1 ≤ p)) (hn : 5 ≤ n) :
    Ev (∀ s y z, Summable (fun j => osc j z • d.chartSym s a y (p⁻¹ • freq j)))

namespace Snap
export SnapAPI.Approx (step torus)
end Snap

namespace Profile
export SnapAPI.Approx (torus_summable)
end Profile

class SnapAPI : Prop where
  fourier : SnapAPI.Fourier
  profiles : SnapAPI.Profiles
  profileKernels : SnapAPI.ProfileKernels
  basic : SnapAPI.Basic
  gain : SnapAPI.Gain
  ops : SnapAPI.Ops
  comm : SnapAPI.Comm
  quant : SnapAPI.Quant
  approx : SnapAPI.Approx

attribute [instance]
  SnapAPI.fourier
  SnapAPI.profiles
  SnapAPI.profileKernels
  SnapAPI.basic
  SnapAPI.gain
  SnapAPI.ops
  SnapAPI.comm
  SnapAPI.quant
  SnapAPI.approx

attribute [charge_key 1] Snap

namespace Snap
attribute [charge_adjust] adjust
attribute [charge_rule] zero add neg sub sum smul dag sbar reflect quant
attribute [charge_rule low] mul
end Snap

attribute [charge_rule] Fleet.ift Profile.ift Profile.mat_mul

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
