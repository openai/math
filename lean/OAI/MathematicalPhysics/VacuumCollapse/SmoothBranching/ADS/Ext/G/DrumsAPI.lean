module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.DrumsRigid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionCore

/-!
# Drums: the regular Yang-Mills gauge

Pointwise reduction contract for G of the black-hole manuscript, in zoom
calculus; see also `Wall` for the operators and conventions. This gauges
the Einstein equations near the wall as a system of **regular** wave
equations with Cauchy data. One can work right up to and through the wall;
in particular this is an alternative to e.g. `gfast` merger layers.

In `Kit` we have `d` (marker parameters), `ink` (gauge prescription),
and `A` (connection difference from the empty one). They define:

* `g`, the compact metric of this connection;
* `gauge`, `yang`, `wave`: Lorenz gauge, Yang-Mills and reduced wave
  defects; thus `wave` = `yang` plus covariant derivative of `gauge`;
* `tone`: torsion-like and Ricci-like defects.

Here we expose the chain:
* `wave` = 0 implies homogeneous wave equation on `gauge`.
* With Cauchy condition at wall (TT data), `gauge` has zero data.
* Thus with wave uniqueness, `gauge` = 0 and `yang` = 0.
* Now `tone` satisfies a homogeneous wave with zero data.
* When `tone` vanishes we get compact Einstein (`ein` = 0), and
  wall metric jets through third order; the chosen TT data are
  precisely the cubic coefficient.

This file gives the contract on the **algebra** of those waves.
Wave solutions and uniqueness are separate issues. We expose
the steps as differential identities, not just that solutions
map to solutions. This lets one reason also to second order in
variations. For bookkeeping on lower order wave coefficients we
include a notion of polynomial weight (`Poly`).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Drums

open ZoomCalc AxK Cal Filter
open scoped Matrix

/-! ## Workspace -/

abbrev Tone (α : Type) :=
  (Fin 4 → Fin 4 → Col 5 α) × (Fin 4 → Col 5 α)

section
variable [Zoom]

/-- Data defining the gauge and field -/
structure Kit where
  d : Drum K
  ink : KV 4 → Sq 5 K
  A : KV 4 → Paint K

namespace Kit

variable (s : Kit)

def g : KV 4 → Sq 4 K := s.d.fabric s.A
def u (x : KV 4) : Sq 4 K := (s.g x)⁻¹

def target (x : KV 4) : Sq 5 K := z x ^ 3 • Drum.sk (s.ink x)

def gauge : KV 4 → Sq 5 K := s.d.gauge s.ink s.A
def yang : KV 4 → Paint K := s.d.yang s.A
def wave : KV 4 → Paint K := s.d.wave s.ink s.A

/-- Another pair of subsidiary quantities -/
def tone (x : KV 4) : Tone K :=
  let F := s.d.curvature s.A x
  (fun i j => F i j *ᵥ Drum.X x,
   fun j => ∑ i, ∑ k, s.u x i k • (F i j *ᵥ s.d.coframe x (s.A x) k))

def ein : KV 4 → Sq 4 K := WAction.B omega s.g

/-- Basic regularity; no skew requirement. -/
structure FitAt (x : KV 4) : Prop where
  loc : s.d.RegularAt x
  ink : HolAt s.ink x
  A : HolAt s.A x
  det : (s.g x).det ≠ 0

/-- Regularity and skew connection -/
structure SoundAt (x : KV 4) : Prop extends s.FitAt x where
  skew : ∀ᶠ y in nhdsZ x, Drum.skew (s.A y) = s.A y

/-- Cauchy condition at wall, given TT data (in Cartesian components). -/
structure WallAt (τ : KV 4 → Sq 4 K) (x : KV 4) : Prop extends s.SoundAt x where
  on : z x = 0
  hol : HolAt τ x
  cauchy : ∀ᶠ y in nhdsZ x, z y = 0 →
    s.d.StressAt τ y ∧ s.A y = 0 ∧ difZ s.A y (-dr y) = s.d.slope y (τ y)

/-- Pullback under a rigid motion -/
def pull (R : Rigid) : Kit where
  d := s.d
  ink x := R.ink (s.ink (R.φ x))
  A x := R.paint (s.A (R.φ x))

end Kit
end

/-! ### Payload indices

We give components for the wave systems (and use a trailing Unit to match
a uniform scalar-indexing convention on product spaces).
-/

abbrev GaugeIx := Fin 5 × Fin 5 × Unit
abbrev PaintIx := Fin 4 × GaugeIx
abbrev ToneIx := (Fin 4 × Fin 4 × Fin 5 × Unit) ⊕ (Fin 4 × Fin 5 × Unit)

variable {α : Type}

def gaugeRow (i : GaugeIx) (v : Sq 5 α) : α := v i.1 i.2.1

def paintRow (i : PaintIx) (v : Paint α) : α := gaugeRow i.2 (v i.1)

def toneRow (i : ToneIx) (v : Tone α) : α :=
  i.elim (fun j => v.1 j.1 j.2.1 j.2.2.1) (fun j => v.2 j.1 j.2.1)

def paintPack (f : PaintIx → α) : Paint α :=
  fun i => Matrix.of fun j k => f (i,j,k,())

@[simp] theorem paintRow_pack (i) (f : PaintIx → α) : paintRow i (paintPack f) = f i := rfl

theorem paint_ext {v w : Paint α} (h : ∀ i, paintRow i v = paintRow i w) : v = w := by
  ext i j k; exact h (i,j,k,())

theorem tone_ext {v w : Tone α} (h : ∀ i, toneRow i v = toneRow i w) : v = w :=
  Prod.ext (funext fun i => funext fun j => funext fun k => h (.inl (i,j,k,())))
    (funext fun i => funext fun j => h (.inr (i,j,())))

/-! ## Weights -/

section
variable [Zoom]

/-- Scalars depending on a kit and point. -/
abbrev Scalar := Kit → KV 4 → K

/-- Weight-zero background scalars. -/
inductive Basic : Scalar → Prop
  | rate : Basic (fun s _ => s.d.rate)
  | rate_inv : Basic (fun s _ => s.d.rate⁻¹)
  | spin : Basic (fun s _ => s.d.spin)
  | sdir (i) : Basic (fun _ x => sdir x i)
  | srad : Basic (fun _ x => srad x)
  | srad_inv : Basic (fun _ x => (srad x)⁻¹)
  | omega : Basic (fun _ x => omega x)
  | sin : Basic (fun _ x => K.sin (srad x))
  | sin_inv : Basic (fun _ x => (K.sin (srad x))⁻¹)

/-- Polynomial to weight n. We only ask on FitAt points.
Recipes can be used directly e.g. with price filtrations or in
a profile algebra. Only two derivatives of A and one of target
are ever allowed as inputs. -/
inductive Poly : ℕ → Scalar → Prop
  | rat (q : ℚ) : Poly 0 (fun _ _ => (q : K))
  | basic {v} : Basic v → Poly 0 v
  | A (i) : Poly 0 (fun s x => paintRow i (s.A x))
  | u (a b) : Poly 0 (fun s x => s.u x a b)
  | dA (a i) : Poly 1 (fun s => D a (fun x => paintRow i (s.A x)))
  | ddA (a b i) : Poly 2 (fun s => D a (D b (fun x => paintRow i (s.A x))))
  | target (i) : Poly 1 (fun s x => gaugeRow i (s.target x))
  | dtarget (a i) : Poly 2 (fun s => D a (fun x => gaugeRow i (s.target x)))
  | add {n v w} : Poly n v → Poly n w → Poly n (v+w)
  | mul {n m v w} : Poly n v → Poly m w → Poly (n+m) (v*w)
  | mono {n m v} : Poly n v → n ≤ m → Poly m v
  | congr {n v w} : Poly n v → (∀ s x, s.FitAt x → v s x = w s x) → Poly n w

/-! ### Evaluating in families -/

/-- A family on which to evaluate scalars -/
structure Sample (ι : Type) where
  kit : ι → Kit
  pt : ι → KV 4
  domain : Set ι

variable {ι : Type}

def Sample.read (d : Sample ι) (v : Scalar) : ι → K :=
  fun i => v (d.kit i) (d.pt i)

def Sample.Fit (d : Sample ι) : Prop :=
  ∀ i ∈ d.domain, (d.kit i).FitAt (d.pt i)
def Sample.Sound (d : Sample ι) : Prop :=
  ∀ i ∈ d.domain, (d.kit i).SoundAt (d.pt i)
def Sample.Wall (d : Sample ι) (τ : ι → KV 4 → Sq 4 K) : Prop :=
  ∀ i ∈ d.domain, (d.kit i).WallAt (τ i) (d.pt i)

/-- A filtration containing the inputs to our recipes -/
structure Filtration (d : Sample ι) (P : ℕ → (ι → K) → Prop) : Prop where
  congr {n v w} : P n v → d.domain.EqOn v w → P n w
  rat (q : ℚ) : P 0 (fun _ => (q : K))
  add {n v w} : P n v → P n w → P n (v+w)
  mul {n m v w} : P n v → P m w → P (n+m) (v*w)
  mono {n m v} : P n v → n ≤ m → P m v
  basic {v} : Basic v → P 0 (d.read v)
  A (i) : P 0 (d.read (fun s x => paintRow i (s.A x)))
  u (a b) : P 0 (d.read (fun s x => s.u x a b))
  dA (a i) : P 1 (d.read (fun s => D a (fun x => paintRow i (s.A x))))
  ddA (a b i) : P 2 (d.read (fun s => D a (D b (fun x => paintRow i (s.A x)))))
  target (i) : P 1 (d.read (fun s x => gaugeRow i (s.target x)))
  dtarget (a i) : P 2 (d.read (fun s => D a (fun x => gaugeRow i (s.target x))))

theorem Filtration.poly {d : Sample ι} {P} (f : Filtration d P) (hd : d.Fit)
    {n v} (h : Poly n v) : P n (d.read v) := by
  induction h with
  | rat q => exact f.rat q
  | basic h => exact f.basic h
  | A i => exact f.A i
  | u a b => exact f.u a b
  | dA a i => exact f.dA a i
  | ddA a b i => exact f.ddA a b i
  | target i => exact f.target i
  | dtarget a i => exact f.dtarget a i
  | add _ _ h g => exact f.add h g
  | mul _ _ h g => exact f.mul h g
  | mono _ e h => exact f.mono h e
  | congr _ e h => exact f.congr h fun i hi => e _ _ (hd i hi)

/-! ### Testing identities -/

/-- To use the differential identities in families, one needn't
know the coefficients of all error terms. Indeed, we state
"if these expressions vanish then those vanish" with "vanish"
given by any test making the errors an ideal over the relevant
polynomials. For example, one can test that an expression and
the appropriate Taylor coefficients vanish. -/
structure Test (d : Sample ι) where
  vanishes : (ι → K) → Prop
  zero : vanishes 0
  add {v w} : vanishes v → vanishes w → vanishes (v+w)
  mul {n f v} : Poly n f → vanishes v → vanishes (d.read f * v)
  congr {v w} : vanishes v → d.domain.EqOn v w → vanishes w

def Sample.zeroTest (d : Sample ι) : Test d where
  vanishes v := ∀ i ∈ d.domain, v i = 0
  zero _ _ := rfl
  add hv hw i hi := by rw [Pi.add_apply, hv i hi, hw i hi, add_zero]
  mul _ hv i hi := by rw [Pi.mul_apply, hv i hi, mul_zero]
  congr hv e i hi := by rw [← e hi, hv i hi]

namespace Test

variable {d : Sample ι} (E : Test d)

/-- A scalar vanishes modulo test error -/
def Zero (v : Scalar) : Prop :=
  E.vanishes (d.read v)

/-- First jet vanishes -/
structure One (v : Scalar) : Prop where
  value : E.Zero v
  dif (a : Fin 4) : E.Zero (fun s => D a (v s))

end Test
end

/-! ## Wave systems -/

section
variable [Zoom]

/-- Coefficients of the lower order terms -/
structure Coeff (J : Type) where
  first : Kit → Fin 4 → J → J → KV 4 → K
  zero : Kit → J → J → KV 4 → K

variable {J : Type}

structure Coeff.Polynomial (c : Coeff J) : Prop where
  first (a i j) : Poly 1 (fun s => c.first s a i j)
  zero (i j) : Poly 2 (fun s => c.zero s i j)

/-- Component of wave operator with these coefficients -/
def Coeff.op (c : Coeff J) (s : Kit) (v : J → KV 4 → K) (i : J) (x : KV 4) : K :=
  (∑ a, ∑ b, s.u x a b * D a (D b (v i)) x) +
    (∑ a, ∑ᶠ l, c.first s a i l x * D a (v l) x) +
    (∑ᶠ l, c.zero s i l x * v l x)

/-- Wave systems for the linearized (skew) reduced equation and for
propagation of the subsidiary fields in the full nonlinear equation -/
structure Systems where
  lin : Coeff PaintIx
  gauge : Coeff GaugeIx
  tone : Coeff ToneIx

def Systems.linOp (L : Systems) (s : Kit) (v : KV 4 → Paint K) (x : KV 4) : Paint K :=
  paintPack (fun i => L.lin.op s (fun j y => paintRow j (v y)) i x)

end

/-! ## Nonlinear principal expansion -/

namespace Kit
open Drum
variable [Zoom] (s : Kit)

def shiftGamma (x : KV 4) :=
  gamma s.g x - gamma s.d.blank x

/-- R°(∂ₐ,∂ᵢ)∂ᵦ of the empty metric -/
def emptyR (x : KV 4) (a i b p : Fin 4) : K :=
  let Γ := gamma s.d.blank
  D a (fun y => Γ y p i b) x - D i (fun y => Γ y p a b) x +
  ∑ c, (Γ x p a c * Γ x c i b - Γ x p i c * Γ x c a b)

/-- Second covariant derivative in empty metric -/
def backdrop2 (x : KV 4) (a b i : Fin 4) : Sq 5 K :=
  let B := s.d.backdrop s.A
  let Γ := gamma s.d.blank x
  D a (fun y => B y b i) x + Drum.comm (s.d.primer a) (B x b i) -
  ∑ p, (Γ p a b • B x p i + Γ p a i • B x b p)

/-- Expression for wave showing the principal part (backdrop2) -/
def expanded (x : KV 4) : Paint K :=
  let A := s.A x
  let B := s.d.backdrop s.A x
  let F := s.d.curvature s.A x
  let δ := s.shiftGamma x
  fun i =>
    (∑ a, ∑ b, s.u x a b •
      (s.backdrop2 x a b i + Drum.comm (A a) (F b i + B b i) +
      ∑ p, (s.emptyR x a i b p • A p -
            δ p a b • F p i -
            δ p a i • (B b p + B b p + Drum.comm (A b) (A p))))) -
    s.d.cov s.A s.target x i

end Kit

/-! ## Contract -/

section
variable [Zoom]

structure Laws (L : Systems) : Prop where
  lin : L.lin.Polynomial
  gauge : L.gauge.Polynomial
  tone : L.tone.Polynomial

  /-- Linear equation on skew directions. For any direction one
  can take the skew part either before or after applying linOp. -/
  lin_eq {s x} (h : Kit.SoundAt s x) {v} (hv : HolAt v x) :
    difZ (fun A => s.d.wave s.ink A x) s.A (fun y => Drum.skew (v y)) =
      Drum.skew (L.linOp s v x)
  skew_comm {s x} (h : Kit.SoundAt s x) {v} (hv : HolAt v x) :
    L.linOp s (fun y => Drum.skew (v y)) x = Drum.skew (L.linOp s v x)

  /-- Divergence identity -/
  gauge_eq {ι : Type} {d : Sample ι} (h : d.Sound) (E : Test d)
      (hw : ∀ i, E.One (fun s x => paintRow i (s.wave x))) (i) :
    E.Zero (fun s => L.gauge.op s (fun j y => gaugeRow j (s.gauge y)) i)

  /-- Weitzenböck step -/
  tone_eq {ι : Type} {d : Sample ι} (h : d.Sound) (E : Test d)
      (hy : ∀ i, E.One (fun s x => paintRow i (s.yang x))) (i) :
    E.Zero (fun s => L.tone.op s (fun j y => toneRow j (s.tone y)) i)

structure Weights : Prop where
  g (i j) : Poly 0 (fun s x => s.g x i j)
  gauge (i) : Poly 1 (fun s x => gaugeRow i (s.gauge x))
  tone (i) : Poly 1 (fun s x => toneRow i (s.tone x))
  yang (i) : Poly 2 (fun s x => paintRow i (s.yang x))
  wave (i) : Poly 2 (fun s x => paintRow i (s.wave x))

structure FitFacts (s : Kit) (x : KV 4) : Prop where
  near : NearZ x {y | s.FitAt y}
  g : HolAt s.g x
  u : HolAt s.u x
  gauge : HolAt s.gauge x
  tone : HolAt s.tone x
  yang : HolAt s.yang x
  wave : HolAt s.wave x
  poly {n v} : Poly n v → HolAt (v s) x

structure Covariance (s : Kit) (R : Rigid) (x : KV 4) : Prop where
  fit : (s.pull R).FitAt x
  sound : s.SoundAt (R.φ x) → (s.pull R).SoundAt x
  g : (s.pull R).g x = R.cloth (s.g (R.φ x))
  gauge : (s.pull R).gauge x = R.ink (s.gauge (R.φ x))
  wave : (s.pull R).wave x = R.paint (s.wave (R.φ x))

/-- Exact wall values -/
structure WallFacts (s : Kit) (x : KV 4) : Prop where
  gauge : s.gauge x = 0
  gauge_dif : difZ s.gauge x (-dr x) = ∑ i, (-dr x i) • s.wave x i
  tone : s.tone x = 0
  g : s.g x = s.d.blank x
  g_dif : (WAction.jet s.g x).2.1 = (WAction.jet s.d.blank x).2.1

/-- Cubic coefficient of the metric difference at a wall point -/
def Kit.cubic (s : Kit) (x : KV 4) : Sq 4 K :=
  (6 : K)⁻¹ • iterZ 3 (s.g - s.d.blank) x (fun _ => -dr x)

structure WallLaws {ι : Type} {d : Sample ι} (E : Test d) (τ : ι → KV 4 → Sq 4 K) : Prop where
  /-- When Yang-Mills holds, zero normal derivative data for tone -/
  tone (hy : ∀ i, E.Zero (fun s x => paintRow i (s.yang x))) (i) :
    E.Zero (fun s x => toneRow i (difZ s.tone x (-dr x)))
  /-- Metric agrees with the empty metric through two jets -/
  g (hw : ∀ i, E.Zero (fun s x => paintRow i (s.wave x))) (a b i j) :
    E.Zero (fun s x => (WAction.jet s.g x).2.2 a b i j - (WAction.jet s.d.blank x).2.2 a b i j)
  /-- Metric cubic coefficient recovers the wall stress -/
  cubic (hw : ∀ i, E.One (fun s x => paintRow i (s.wave x))) (i j) :
    E.vanishes (fun a => (d.kit a).cubic (d.pt a) i j - τ a (d.pt a) i j)

end

/-- Algebra of the regular Yang-Mills gauge -/
class Theory : Prop where
  weights [Zoom] : Weights
  systems [Zoom] : ∃ L, Laws L
  fit [Zoom] {s x} : Kit.FitAt s x → FitFacts s x
  wave_expanded [Zoom] {s x} : Kit.FitAt s x → s.wave x = s.expanded x
  wave_skew [Zoom] {s x} : Kit.SoundAt s x → Drum.skew (s.wave x) = s.wave x
  cov [Zoom] {s : Kit} (R : Rigid) {x} : s.FitAt (R.φ x) → Covariance s R x

  /-- Vanishing tone implies Einstein -/
  ein [Zoom] {ι : Type} {d : Sample ι} (h : d.Sound) (E : Test d)
      (ht : ∀ i, E.One (fun s x => toneRow i (s.tone x))) (i j) :
    E.Zero (fun s x => s.ein x i j)

  wall [Zoom] {s τ x} : Kit.WallAt s τ x → WallFacts s x
  wallLaws [Zoom] {ι : Type} {d : Sample ι} {τ} (h : d.Wall τ) (E : Test d) : WallLaws E τ

  fabric_zero [Zoom] {d : Drum K} {x} : d.RegularAt x → d.fabricAt x 0 = d.blank x
  fabric_pull [Zoom] {d : Drum K} {x} (hx : d.RegularAt x) (R : Rigid) (m) :
    d.fabricAt x (R.paint m) = R.cloth (d.fabricAt (R.φ x) m)
  slope_pull [Zoom] {d : Drum K} {x} (hx : d.RegularAt x) (R : Rigid) (m) :
    d.slope x (R.cloth m) = R.paint (d.slope (R.φ x) m)
  blank_ein [Zoom] {d : Drum K} {x} : d.RegularAt x → WAction.B omega d.blank x = 0

/-! ## Consequences for exact solutions -/

section
variable [Zoom] {s : Kit} {x : KV 4} {L : Systems}

private def point (s : Kit) (x : KV 4) : Sample Unit :=
  ⟨fun _ => s, fun _ => x, Set.univ⟩

private theorem one_point {v : Scalar} (h : ∀ᶠ y in nhdsZ x, v s y = 0) :
    (point s x).zeroTest.One v where
  value _ _ := by
    have h' := of_eventually_nhdsZ h
    exact h'
  dif _ _ _ := ((HasDifZ.const 0).congr (h.mono fun _ e => e.symm)).difZ

private theorem point_value {v : Scalar} (h : (point s x).zeroTest.Zero v) : v s x = 0 :=
  h () trivial

theorem Laws.op_gauge_zero (l : Laws L) (h : s.SoundAt x)
    (hw : ∀ᶠ y in nhdsZ x, s.wave y = 0) (i) :
    L.gauge.op s (fun j y => gaugeRow j (s.gauge y)) i x = 0 :=
  point_value (l.gauge_eq (fun _ _ => h) (point s x).zeroTest
    (fun _ => one_point (hw.mono fun _ e => by rw [e]; rfl)) i)

theorem Kit.yang_zero (hw : s.wave x = 0) (hc : ∀ᶠ y in nhdsZ x, s.gauge y = 0) :
    s.yang x = 0 := by
  have h : s.d.cov s.A s.gauge x = 0 := by
    funext i
    have hdr (v) : difZ s.gauge x v = 0 :=
      ((HasDifZ.const 0).congr (hc.mono fun _ e => e.symm)).difZ
    simp [Drum.cov, hdr, of_eventually_nhdsZ hc, Drum.comm]
  change s.yang x + s.d.cov s.A s.gauge x = 0 at hw
  rwa [h, add_zero] at hw

theorem Laws.op_tone_zero (l : Laws L) (h : s.SoundAt x)
    (hy : ∀ᶠ y in nhdsZ x, s.yang y = 0) (i) :
    L.tone.op s (fun j y => toneRow j (s.tone y)) i x = 0 :=
  point_value (l.tone_eq (fun _ _ => h) (point s x).zeroTest
    (fun _ => one_point (hy.mono fun _ e => by rw [e]; rfl)) i)

variable [Theory]

theorem Kit.SoundAt.ein_zero (h : s.SoundAt x) (ht : ∀ᶠ y in nhdsZ x, s.tone y = 0) :
    s.ein x = 0 := by
  ext i j
  exact point_value (Theory.ein (fun _ _ => h) (point s x).zeroTest
    (fun k => one_point (ht.mono fun _ e => by rw [e]; cases k <;> rfl)) i j)

namespace Kit.WallAt

variable {τ : KV 4 → Sq 4 K} (h : s.WallAt τ x)

include h

theorem difZ_tone (hy : s.yang x = 0) : difZ s.tone x (-dr x) = 0 :=
  tone_ext fun i => by
    have e := (Theory.wallLaws (τ := fun _ => τ) (fun _ _ => h) (point s x).zeroTest).tone
      (fun j _ _ => congrArg (paintRow j) hy) i
    rw [point_value e]
    cases i <;> rfl

theorem jet (hw : s.wave x = 0) : WAction.jet s.g x = WAction.jet s.d.blank x := by
  refine Prod.ext (Theory.wall h).g (Prod.ext (Theory.wall h).g_dif ?_)
  ext a b i j
  exact sub_eq_zero.mp <| point_value <|
    (Theory.wallLaws (τ := fun _ => τ) (fun _ _ => h) (point s x).zeroTest).g
      (fun k _ _ => congrArg (paintRow k) hw) a b i j

theorem cubic_eq (hw : ∀ᶠ y in nhdsZ x, s.wave y = 0) : s.cubic x = τ x := by
  ext i j
  exact sub_eq_zero.mp ((Theory.wallLaws (τ := fun _ => τ) (fun _ _ => h) (point s x).zeroTest).cubic
    (fun k => one_point (hw.mono fun _ e => congrArg (paintRow k) e)) i j () trivial)

end Kit.WallAt

end

end Drums
end

namespace Drum

open ZoomCalc
open scoped Matrix

/-! ## Linear operations -/

variable {α : Type} [Field α]

def skLinear : Sq 5 α →ₗ[α] Sq 5 α where
  toFun := sk
  map_add' a b := by
    unfold sk
    rw [Matrix.transpose_add, mul_add, add_mul, add_sub_add_comm, smul_add]
  map_smul' t a := by
    unfold sk
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm]
    rfl

def skewLinear : Paint α →ₗ[α] Paint α where
  toFun := skew
  map_add' _ _ := funext fun _ => skLinear.map_add ..
  map_smul' _ _ := funext fun _ => skLinear.map_smul ..

theorem skLinear_apply (m : Sq 5 α) : skLinear m = sk m := rfl

theorem skewLinear_apply (A : Paint α) : skewLinear A = skew A := rfl

theorem transpose_form : (form : Sq 5 α)ᵀ = form := Matrix.diagonal_transpose _

theorem form_mul_form : (form : Sq 5 α) * form = 1 := by
  rw [form, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr
  funext i
  split <;> simp

theorem sk_adjoint (m : Sq 5 α) : form * (sk m)ᵀ * form = -sk m := by
  rw [sk, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, transpose_form, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul,
    ← mul_assoc form form, form_mul_form, one_mul, mul_assoc m, form_mul_form, mul_one,
    ← smul_neg, neg_sub]

section
variable [CharZero α]

theorem sk_eq_self_iff (m : Sq 5 α) : sk m = m ↔ form * mᵀ * form = -m := by
  constructor
  · intro h
    rw [← h, sk_adjoint]
  · intro h
    rw [sk, h, sub_neg_eq_add, ← two_smul α, inv_smul_smul₀ (by norm_num : (2:α) ≠ 0)]

@[simp] theorem sk_sk (m : Sq 5 α) : sk (sk m) = sk m :=
  (sk_eq_self_iff _).mpr (sk_adjoint m)

@[simp] theorem skew_skew (A : Paint α) : skew (skew A) = skew A :=
  funext fun _ => sk_sk _

end

variable [Zoom]

theorem sk_wedge (u v) : sk (wedge u v) = wedge u v := by
  rw [sk_eq_self_iff, wedge, Matrix.transpose_mul, Matrix.transpose_sub, transpose_form,
    Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec,
    ← mul_assoc form form, form_mul_form, one_mul, ← neg_mul, neg_sub]

variable (d : Drum K)

@[simp] theorem skew_slope (x τ) : skew (d.slope x τ) = d.slope x τ := by
  funext i
  change skLinear (_ • wedge _ _) = _
  rw [map_smul, skLinear_apply, sk_wedge]; rfl

def wedgeRight (u : KV 5) : KV 5 →ₗ[K] Sq 5 K where
  toFun := wedge u
  map_add' v w := by
    unfold wedge
    rw [Matrix.vecMulVec_add, Matrix.add_vecMulVec, add_sub_add_comm, add_mul]
  map_smul' t v := by
    unfold wedge
    rw [Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, ← smul_sub, Matrix.smul_mul]; rfl

def slopeLinear (x : KV 4) : Sq 4 K →ₗ[K] Paint K where
  toFun := d.slope x
  map_add' τ ρ := by
    funext i
    simp only [slope, mul_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib, Pi.add_apply]
    change _ • wedgeRight _ (_ + _) = _
    rw [map_add, smul_add]; rfl
  map_smul' t τ := by
    funext i
    simp only [slope, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      Pi.smul_apply]
    change _ • wedgeRight _ (t • _) = _
    rw [map_smul, smul_comm _ t]; rfl

theorem slopeLinear_apply (x τ) : d.slopeLinear x τ = d.slope x τ := rfl

theorem pair_comm (u v) : pair u v = pair v u := by
  rw [pair, pair, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_form, dotProduct_comm]

theorem fabric_symm (A x) : (d.fabric A x).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => congrArg₂ (· + ·) (pair_comm _ _) (mul_comm _ _)

end Drum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
