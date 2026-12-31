module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Palette calculus

See ADS. `GlyphTheory` gives the leg algebra
with widths, calculus (especially radial primitives), and the substitution
rules for chart changes.

Use `[GlyphTheory]` for these lemmas (the smaller classes under `GlyphAPI`
are implementation details). See also `[Channel.Theory]` for using columns
directly. Operations are in namespace `Glyph`; argument order is normally the
palette proofs followed by a single `ho : GlyphOK ..`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Echo
open Echo.Rays (Dir)
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

namespace Rail
variable {A : Type}

section
variable [Sub A] [SMul K A] [Prices A]

def dq (f : Rail A) : Rail A :=
  fun q θ x n => difZ (fun t => f t θ x n) q 1

def dθ (v : Phase) (f : Rail A) : Rail A :=
  fun q θ x n => difZ (fun t => f q t x n) θ v

def dx (f : Rail A) : Rail A :=
  fun q θ x n => difZ (fun t => f q θ t n) x 1

def rot (i : Fin 3) (f : Rail A) : Rail A :=
  fun q θ x => kRderiv i (f q θ x)

/-- Divided difference (assuming zero boundary values), with denominator
`x - wallAngle`. -/
def peelWall (f : Rail A) : Rail A :=
  fun q => Channel.peel wallAngle (f q)

def peelCos [Neg A] (f : Rail A) : Rail A :=
  fun q => Channel.peelCos (f q)
end

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def prim (f : Rail A) : Rail A :=
  fun q => Channel.prim wallAngle (f q)

/-- Logarithmic-radius primitive. -/
def primSin (f : Rail A) : Rail A :=
  prim (fun q θ x n => (K.sin x)⁻¹ • f q θ x n)

end Rail

/-- Admissible movement of the angular variable on a leg. -/
structure Pose (P : Plan) (Q : KMat 3 3) (w : ℝ) (σ : Dir) (ψ : Rail KS2) : Prop where
  glyph : Glyph P Q w σ (fun q θ x n => (ψ q θ x n).1)
  outer : Due (far P) (s 405) (fun q θ x n => (ψ q θ x n).1 - n.1)
  equivariant (q) (hq : Price 0 q) (q') (hq' : Price 0 q') (θ θ' x) (hx : x ∈ near w) (φ n) :
    Price (s 405) ((ψ q' θ' x (yaw Q φ n)).1 - (yaw Q φ (ψ q θ x n)).1)
  stays (q) (hq : Price 0 q) (θ x) (hx : x ∈ near w) (n y) (hy : y ∈ relBall w x)
    (n') (hn : n' ∈ kBall w n) :
    ψ q θ y n' ∈ kBall w (ψ q θ x n)

/-- Vanishing at the wall. -/
def WallZero {A : Type} [Zero A] (f : Rail A) : Prop :=
  ∀ q, Price 0 q → ∀ θ n, f q θ wallAngle n = 0

namespace GlyphAPI

local macro "∀shape " A:ident ", " e:term : term =>
  `(∀ {$A : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A], $e)

local macro "∀raw " A:ident S:ident ", " e:term : term =>
  `(∀shape $A, ∀ {$S : Type} [Reps $A $S] [AddCommGroup $S] [Module ℝ $S]
      [RepsCart $A $S], $e)

class Geometry : Prop where
  yaw_val {Q : KMat 3 3} (ho : Qᵀ * Q = 1) (φ n) :
    (yaw Q φ n).1 = (Q * turntable φ * Qᵀ) *ᵥ n.1
  yaw_zero {Q : KMat 3 3} (ho : Qᵀ * Q = 1) (n) : yaw Q 0 n = n
  yaw_add {Q : KMat 3 3} (ho : Qᵀ * Q = 1) (φ ψ n) :
    yaw Q (φ + ψ) n = yaw Q φ (yaw Q ψ n)
  yaw_ball {Q : KMat 3 3} (ho : Qᵀ * Q = 1) {r : ℝ} (hr : 0 ≤ r) {φ ψ n n'} :
    ψ ∈ kBall r φ → n' ∈ kBall r n → yaw Q ψ n' ∈ kBall r (yaw Q φ n)
  yaw_regular {Q : KMat 3 3} (ho : Qᵀ * Q = 1) :
    RegularZ 0 (Function.uncurry (yaw Q)) Set.univ
  broad {P Q w} (ho : GlyphOK P Q w) :
    Channel.Broad P (reach P) (s 800)
  bridge {P Q w} (ho : GlyphOK P Q w) :
    Channel.Bridge P (reach P)
  subreach {P Q w} (ho : GlyphOK P Q w) :
    Channel.Subreach P (reach P) (Channel.halo P (c 180))

class Regularity : Prop where
  hol_far : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    Glyph P Q w σ f → GlyphOK P Q w →
    ∀ q, Price 0 q → ∀ θ, ∀ x ∈ far P, ∀ n,
      Hol f.eval
        (kBall 0 q ×ˢ kBall 0 θ ×ˢ relBall (c 180) x ×ˢ kBall (2 * P.p) n)
  hol_yaw : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    Glyph P Q w σ f → GlyphOK P Q w →
    ∀ q, Price 0 q → ∀ x ∈ near w, ∀ n,
      Hol (fun z : K × Phase × K × K × KS2 =>
          f z.1 z.2.1 z.2.2.1 (yaw Q z.2.2.2.1 z.2.2.2.2))
        (kBall 0 q ×ˢ Set.univ ×ˢ relBall w x ×ˢ kBall P.p 0 ×ˢ kBall w n)

class Algebra : Prop where
  coord_iff : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    Glyph P Q w σ f ↔
    ∀ i, Glyph P Q w σ (fun q θ x n => Cart.coord (f q θ x n) i)
  add : ∀shape A, ∀ {P Q w σ} {f g : Rail A},
    Glyph P Q w σ f → Glyph P Q w σ g → GlyphOK P Q w →
    Glyph P Q w σ (fun q θ x n => f q θ x n + g q θ x n)
  mul {P Q w σ} {f g : Rail K} :
    Glyph P Q w σ f → Glyph P Q w σ g → GlyphOK P Q w →
    Glyph P Q w σ (fun q θ x n => f q θ x n * g q θ x n)

  const : ∀shape A, ∀ {P Q w σ}, GlyphOK P Q w → ∀ a : A,
    Glyph P Q w σ (fun _ _ _ _ => a)
  q {P Q w σ} :
    GlyphOK P Q w → Glyph P Q w σ (fun q _ _ _ => q)
  closed : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    GlyphOK P Q w →
    (∀ p, ∃ g, Glyph P Q w σ g ∧ Due (lane w) p
      (fun q θ x n => f q θ x n - g q θ x n)) →
    Glyph P Q w σ f
  affine : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    Glyph P Q w σ f → GlyphOK P Q w →
    ∀ {a b : K}, Price 0 a → Price 0 b →
    Glyph P Q w σ (fun q => f (a + b*q))
  translate : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    Glyph P Q w σ f → GlyphOK P Q w → ∀ φ,
    Glyph P Q w σ (fun q θ => f q (θ + φ))
  antipode : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    Glyph P Q w σ f → GlyphOK P Q w →
    Glyph P Q w σ (fun q θ x n => f q θ x (-n))
  pivot : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    Glyph P Q w σ f → GlyphOK P Q w →
    ∀ {Q'}, (Q')ᵀ * Q' = 1 → High w (Q' - Q) →
    Glyph P Q' w σ f

class Ground : Prop where
  of_cool : ∀shape A, ∀ {P Q w σ} {f : Channel.Field A},
    GlyphOK P Q w → Channel.Cool P σ (c 180) f →
    Glyph P Q w σ (fun _ => f)
  edge : ∀raw A S, ∀ {P Q w σ} {g : K → KS2 → A} {p : ℝ},
    GlyphOK P Q w →
    LiftsOn (Function.uncurry g) (lane w ×ˢ Set.univ) →
    (∀ x ∈ lane w, ∀ n, Price p (g x n)) →
    (∀ x ∈ lane w, ¬ Channel.Edge P x → ∀ n, g x n = 0) →
    (∀ x ∈ far P, Channel.Edge P x → ∀ n,
      Hol (Function.uncurry g)
        (Channel.window x (mon (c 180) + |depth x|) ×ˢ kBall P.p n)) →
    Glyph P Q w σ (fun _ _ => g)
  core : ∀raw A S, ∀ {P Q w σ} {g : K → KS2 → A} {p : ℝ},
    GlyphOK P Q w →
    LiftsOn (Function.uncurry g) (lane w ×ˢ Set.univ) →
    (∀ x ∈ lane w, ∀ n, Price p (g x n)) →
    (∀ x ∈ lane w, ¬ Channel.Center P x → ∀ n, g x n = 0) →
    (∀ x ∈ far P, Channel.Center P x → ∀ n,
      Hol (Function.uncurry g) (relBall P.p x ×ˢ kBall P.p n)) →
    (∀ n, Neck.Both neckGap (fun X => g (angle (neckWidth * X)) n)) →
    (∀ x ∈ near w, ∀ n, Hol (fun z => g z.1 (yaw Q z.2.1 z.2.2))
      (relBall w x ×ˢ kBall P.p 0 ×ˢ kBall w n)) →
    Glyph P Q w σ (fun _ _ => g)

  buried : ∀raw A S, ∀ {P Q w σ} {g : K → KS2 → A} {p : ℝ},
    GlyphOK P Q w →
    LiftsOn (Function.uncurry g) (lane w ×ˢ Set.univ) →
    (∀ x ∈ lane w, ∀ n, Price p (g x n)) →
    (∀ x ∈ far P, ∀ n, g x n = 0) →
    (∀ x ∈ near w, ∀ n, Hol (fun z => g z.1 (yaw Q z.2.1 z.2.2))
      (relBall w x ×ˢ kBall P.p 0 ×ˢ kBall w n)) →
    Glyph P Q w σ (fun _ _ => g)
  x_inv {P Q w σ} :
    GlyphOK P Q w → Glyph P Q w σ (fun _ _ x _ => x⁻¹)
  rho_val {P Q w σ} :
    GlyphOK P Q w → Glyph P Q w σ (fun _ _ x _ => rho x)
  rho_inv {P Q w σ} :
    GlyphOK P Q w → Glyph P Q w σ (fun _ _ x _ => (rho x)⁻¹)
  log_rho {P Q w σ} :
    GlyphOK P Q w → Glyph P Q w σ (fun _ _ x _ => K.log (rho x))
  sin_inv {P Q w σ} :
    GlyphOK P Q w → Glyph P Q w σ (fun _ _ x _ => (K.sin x)⁻¹)
  lapse_inv {P Q w σ} :
    GlyphOK P Q w → Glyph P Q w σ (fun _ _ x _ => (1 - 2 / bodyR x)⁻¹)

class Families : Prop where
  integralZ : ∀raw A S, ∀ {α T : Type} [Reps α T] {μ : MeasureZ α} [μ.Finite]
      {P Q w σ} {f : α → Rail A} {p : ℝ},
    GlyphOK P Q w →
    (∀ a ∈ μ.set, Glyph P Q w σ (f a)) →
    LiftsOn (fun z => (f z.1).eval z.2) (μ.set ×ˢ onboard (lane w)) →
    (∀ a ∈ μ.set, Due (lane w) p (f a)) →
    Glyph P Q w σ (fun q θ x n => ∫ᶻ a, f a q θ x n ∂μ)
  coeff : ∀shape A, ∀ {P Q w σ} {f : K → Rail A} {p : ℝ},
    GlyphOK P Q w →
    (∀ t ∈ delta, Glyph P Q w σ (f t)) →
    (∀ t ∈ delta, Due (lane w) p (f t)) →
    (∀ q, Price 0 q → ∀ θ, ∀ x ∈ lane w, ∀ n, Arc (fun t => f t q θ x n)) →
    ∀ k, Glyph P Q w σ (fun q θ x n => coeffZ (fun t => f t q θ x n) k)
  substitute : ∀shape A, ∀ {P Q w σ} {f : K → Rail A} {p : ℝ},
    GlyphOK P Q w →
    (∀ t ∈ delta, Glyph P Q w σ (f t)) →
    (∀ t ∈ delta, Due (lane w) p (f t)) →
    (∀ q, Price 0 q → ∀ θ, ∀ x ∈ lane w, ∀ n, Arc (fun t => f t q θ x n)) →
    ∀ {g : Rail K}, Glyph P Q w σ g → ∀ {r}, Due (lane w) r g → 0 < r →
    Glyph P Q w σ (fun q θ x n => f (g q θ x n) q θ x n)

class Derivatives : Prop where
  dq : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    Glyph P Q w σ f → GlyphOK P Q w → Glyph P Q w σ f.dq
  phaseDeriv : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    Glyph P Q w σ f → GlyphOK P Q w → ∀ v, Glyph P Q w σ (f.dθ v)
  radialDeriv : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    Glyph P Q w σ f → GlyphOK P Q w → Glyph P Q w σ f.dx
  kRderiv : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    Glyph P Q w σ f → GlyphOK P Q w → ∀ i, Glyph P Q w σ (f.rot i)

class Integrals : Prop where
  prim : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    Glyph P Q w σ f → GlyphOK P Q w → Glyph P Q w σ f.prim

class Division : Prop where
  peelWall : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    Glyph P Q w σ f → GlyphOK P Q w → WallZero f → Glyph P Q w σ f.peelWall
  peelCos : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    Glyph P Q w σ f → GlyphOK P Q w → WallZero f → Glyph P Q w σ f.peelCos

class Movement : Prop where
  pose : ∀shape A, ∀ {P Q w σ} {f : Rail A},
    Glyph P Q w σ f → GlyphOK P Q w → ∀ {ψ}, Pose P Q w σ ψ →
    Glyph P Q w σ (fun q θ x n => f q θ x (ψ q θ x n))

end GlyphAPI

class GlyphTheory : Prop where
  toGeometry : GlyphAPI.Geometry
  toRegularity : GlyphAPI.Regularity
  toAlgebra : GlyphAPI.Algebra
  toGround : GlyphAPI.Ground
  toFamilies : GlyphAPI.Families
  toDerivatives : GlyphAPI.Derivatives
  toIntegrals : GlyphAPI.Integrals
  toDivision : GlyphAPI.Division
  toMovement : GlyphAPI.Movement

attribute [instance] GlyphTheory.toGeometry GlyphTheory.toRegularity GlyphTheory.toAlgebra
  GlyphTheory.toGround GlyphTheory.toFamilies GlyphTheory.toDerivatives
  GlyphTheory.toIntegrals GlyphTheory.toDivision GlyphTheory.toMovement

export GlyphAPI.Geometry (yaw_val yaw_zero yaw_add yaw_ball yaw_regular)

namespace GlyphOK
export GlyphAPI.Geometry (broad bridge subreach)
end GlyphOK

namespace Glyph
export GlyphAPI.Regularity (hol_far hol_yaw)
export GlyphAPI.Algebra (coord_iff add mul const q closed affine translate antipode pivot)
export GlyphAPI.Ground (of_cool edge core buried x_inv rho_val rho_inv log_rho sin_inv lapse_inv)
export GlyphAPI.Families (integralZ coeff substitute)
export GlyphAPI.Derivatives (dq phaseDeriv radialDeriv kRderiv)
export GlyphAPI.Integrals (prim)
export GlyphAPI.Division (peelCos peelWall)
export GlyphAPI.Movement (pose)
end Glyph

/-! ## Consequences -/

variable {P : Plan} {Q : KMat 3 3} {w : ℝ} {σ : Dir}

namespace GlyphOK
variable (ho : GlyphOK P Q w)
include ho

lemma tier : Tier P.p :=
  let ⟨_,_,h⟩ := ho.valid
  h.tier

lemma pos : 0 < P.p := lt_of_lt_of_le (by norm_num) ho.tier.1
lemma nonneg : 0 ≤ P.p := ho.pos.le

lemma lt : P.p < w :=
  lt_of_le_of_lt ho.tier.2 (lt_of_lt_of_le (by norm_num) ho.width.1)

lemma wpos : 0 < w := ho.pos.trans ho.lt
lemma w0 : 0 ≤ w := ho.wpos.le

lemma good : Channel.Good P :=
  let ⟨_,_,h⟩ := ho.valid
  ⟨⟨_,h⟩, ho.present, ho.origin⟩

lemma wide : Channel.Wide P (c 140) :=
  let ⟨_,hk,h⟩ := ho.valid
  ho.good.wide h (by zprice [hk])

lemma wide180 : Channel.Wide P (c 180) :=
  ho.wide.mono (by zprice [])

lemma ready [GlyphAPI.Geometry] : Channel.Ready P (reach P) := ho.broad.toReady

lemma far_sub : far P ⊆ lane w := far_lane ho.nonneg ho.w0

lemma near_sub : near w ⊆ lane w := near_lane ho.w0

lemma center [Channel.Theory] {x} (hx : x ∈ near w) : Channel.Center P x :=
  ho.wide.center_of_price ((near_price ho.w0 hx).mono (by zprice []))

end GlyphOK

namespace Due
variable {A : Type} [Prices A] {S : Set K} {p : ℝ} {f : Rail A}

lemma mono (hf : Due S p f) {v : ℝ} (h : v ≤ p) : Due S v f :=
  fun q hq θ x hx n => (hf q hq θ x hx n).mono h

lemma restrict (hf : Due S p f) {T : Set K} (h : T ⊆ S) : Due T p f :=
  fun q hq θ x hx n => hf q hq θ x (h hx) n

lemma union {T : Set K} (hf : Due S p f) (hf' : Due T p f) : Due (S ∪ T) p f :=
  fun q hq θ x hx => hx.elim (hf q hq θ x) (hf' q hq θ x)

lemma eval (hf : Due S p f) {z} (hz : z ∈ onboard S) : Price p (f.eval z) :=
  hf _ hz.1 _ _ hz.2 _

lemma congr (hf : Due S p f) {g : Rail A}
    (e : ∀ q, Price 0 q → ∀ θ, ∀ x ∈ S, ∀ n, f q θ x n = g q θ x n) : Due S p g :=
  fun q hq θ x hx n => e q hq θ x hx n ▸ hf q hq θ x hx n

end Due

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f g : Rail A}

lemma Glyph.lifts {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    (hf : Glyph P Q w σ f) : LiftsOn f.eval (onboard (lane w)) :=
  LiftsOn.coord_iff.mpr hf.lifts_coord

namespace Glyph

lemma per (hf : Glyph P Q w σ f)
    (q) (hq : Price 0 q) (x) (hx : x ∈ lane w) (n) :
    Phase.Per (fun θ => f q θ x n) := by
  rcases far_or_near P hx with h|h
  · exact (hf.color q hq).per x h n
  · exact fun θ _ _ => hf.neutral q hq _ θ x h n

lemma order (hf : Glyph P Q w σ f)
    (q) (hq : Price 0 q) (x) (hx : x ∈ lane w) (n) :
    Phase.Order 2 (fun θ => f q θ x n) := by
  rcases far_or_near P hx with h|h
  · exact (hf.color q hq).order x h n
  · rw [show (fun θ => f q θ x n) = fun _ => f q 0 x n from
      funext (fun θ => hf.neutral q hq θ 0 x h n)]
    exact .const _ _

lemma neutral_end (hf : Glyph P Q w σ f)
    (q) (hq : Price 0 q) (x) (hx : x ∈ lane w) (hm : x ∉ Channel.middle P)
    (θ θ' n) : f q θ x n = f q θ' x n := by
  rcases far_or_near P hx with h|h
  · exact (hf.color q hq).neutral x h hm θ θ' n
  · exact hf.neutral q hq θ θ' x h n

end Glyph

/-! ### Palette algebra -/

namespace Glyph
variable [GlyphAPI.Algebra]

lemma coord (hf : Glyph P Q w σ f) (i) :
    Glyph P Q w σ (fun q θ x n => Cart.coord (f q θ x n) i) :=
  coord_iff.mp hf i

lemma of_coord (h : ∀ i, Glyph P Q w σ (fun q θ x n => Cart.coord (f q θ x n) i)) :
    Glyph P Q w σ f :=
  coord_iff.mpr h

lemma congr (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w)
    (e : ∀ q, Price 0 q → ∀ θ, ∀ x ∈ lane w, ∀ n, f q θ x n = g q θ x n) :
    Glyph P Q w σ g :=
  Glyph.closed ho fun _ => ⟨f,hf,fun q hq θ x hx n => by
    beta_reduce
    rw [e q hq θ x hx n, sub_self]
    exact .zero⟩

lemma smul {a : Rail K} (ha : Glyph P Q w σ a) (hf : Glyph P Q w σ f)
    (ho : GlyphOK P Q w) :
    Glyph P Q w σ (fun q θ x n => a q θ x n • f q θ x n) := by
  refine of_coord fun i => (ha.mul (hf.coord i) ho).congr ho fun q _ θ x _ n => ?_
  rw [map_smul]
  rfl

lemma neg (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) :
    Glyph P Q w σ (fun q θ x n => -f q θ x n) := by
  simpa only [neg_one_smul] using (const ho (-1 : K)).smul hf ho

lemma sub (hf : Glyph P Q w σ f) (hg : Glyph P Q w σ g) (ho : GlyphOK P Q w) :
    Glyph P Q w σ (fun q θ x n => f q θ x n - g q θ x n) := by
  simpa only [sub_eq_add_neg] using hf.add (hg.neg ho) ho

lemma pow {a : Rail K} (ha : Glyph P Q w σ a) (ho : GlyphOK P Q w) (k : ℕ) :
    Glyph P Q w σ (fun q θ x n => (a q θ x n)^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const ho _
  | succ _ ih => simp only [pow_succ]; exact ih.mul ha ho

lemma sum {ι : Type} {s : Finset ι} {f : ι → Rail A} (ho : GlyphOK P Q w)
    (h : ∀ i ∈ s, Glyph P Q w σ (f i)) :
    Glyph P Q w σ (fun q θ x n => ∑ i ∈ s, f i q θ x n) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const ho _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) ho

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

lemma eval_linear (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) (L : Rail (A →ₗ[K] B))
    (h : ∀ a, Glyph P Q w σ (fun q θ x n => L q θ x n a)) :
    Glyph P Q w σ (fun q θ x n => L q θ x n (f q θ x n)) := by
  let := Fintype.ofFinite (Cart.Index A)
  let b := Module.Basis.ofEquivFun (Cart.coord (A := A))
  refine (sum (s := Finset.univ) ho fun i _ => (hf.coord i).smul (h (b i)) ho).congr ho
    (fun q _ θ x _ n => ?_)
  simpa only [b, Module.Basis.equivFun_ofEquivFun, map_sum, map_smul] using
    congrArg (L q θ x n) (b.sum_equivFun (f q θ x n))

lemma linear (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) (L : A →ₗ[K] B) :
    Glyph P Q w σ (fun q θ x n => L (f q θ x n)) :=
  hf.eval_linear ho (fun _ _ _ _ => L) (fun a => const ho (L a))

variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

lemma bilinear {g : Rail B} (hf : Glyph P Q w σ f) (hg : Glyph P Q w σ g)
    (ho : GlyphOK P Q w) (L : A →ₗ[K] B →ₗ[K] C) :
    Glyph P Q w σ (fun q θ x n => L (f q θ x n) (g q θ x n)) :=
  hg.eval_linear ho (fun q θ x n => L (f q θ x n)) (fun b => hf.linear ho (L.flip b))

lemma pair {g : Rail B} (hf : Glyph P Q w σ f) (hg : Glyph P Q w σ g) :
    Glyph P Q w σ (fun q θ x n => (f q θ x n, g q θ x n)) := by
  refine of_coord ?_
  rintro (i|i)
  · exact hf.coord i
  · exact hg.coord i

lemma fst {g : Rail (A × B)} (hg : Glyph P Q w σ g) :
    Glyph P Q w σ (fun q θ x n => (g q θ x n).1) :=
  of_coord fun i => hg.coord (.inl i)

lemma snd {g : Rail (A × B)} (hg : Glyph P Q w σ g) :
    Glyph P Q w σ (fun q θ x n => (g q θ x n).2) :=
  of_coord fun i => hg.coord (.inr i)

variable {ι κ : Type} [Finite ι] [Finite κ]
variable {D : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]
variable [∀ i, Prices (D i)] [∀ i, Arcs (D i)] [∀ i, Cart (D i)]

lemma pi {g : Rail (∀ i, D i)}
    (h : ∀ i, Glyph P Q w σ (fun q θ x n => g q θ x n i)) :
    Glyph P Q w σ g :=
  of_coord fun i => (h i.1).coord i.2

lemma apply {g : Rail (∀ i, D i)} (hg : Glyph P Q w σ g) (i) :
    Glyph P Q w σ (fun q θ x n => g q θ x n i) :=
  of_coord fun j => hg.coord ⟨i,j⟩

lemma matrix {g : Rail (Matrix ι κ A)}
    (h : ∀ i j, Glyph P Q w σ (fun q θ x n => g q θ x n i j)) :
    Glyph P Q w σ g :=
  of_coord fun i => (h i.1 i.2.1).coord i.2.2

lemma entry {g : Rail (Matrix ι κ A)} (hg : Glyph P Q w σ g) (i j) :
    Glyph P Q w σ (fun q θ x n => g q θ x n i j) :=
  of_coord fun k => hg.coord ⟨i,j,k⟩

end Glyph

/-! ### Widths and prices -/

/-- Through widths on a leg domain; no loss in comoving and phase widths,
and radial width is relative. -/
structure Vista (S : Set K) (r a : ℝ) (f : Rail A) : Prop where
  nonneg : 0 ≤ a
  afloat (x) (hx : x ∈ S) : Afloat x
  stay (x) (hx : x ∈ S) : relBall r x ⊆ S
  hol (q) (hq : Price 0 q) (θ x) (hx : x ∈ S) (n) :
    Hol f.eval (kBall 0 q ×ˢ kBall 0 θ ×ˢ relBall r x ×ˢ kBall a n)

namespace Vista
variable {S : Set K} {r a : ℝ}

section
omit [AddCommGroup A] [Module K A] [Prices A] [Cart A]

lemma radial (hf : Vista S r a f) (q) (hq : Price 0 q) (θ x) (hx : x ∈ S) (n) :
    Hol (fun t => f q θ t n) (relBall r x) :=
  (hf.hol q hq θ x hx n).comp
    ((Hol.const q).pair ((Hol.const θ).pair (Hol.id.pair (Hol.const n))))
    (fun _ hy => ⟨mem_kBall,mem_kBall,hy,mem_kBall⟩)

lemma angular (hf : Vista S r a f) (q) (hq : Price 0 q) (θ x) (hx : x ∈ S) (n) :
    Hol (f q θ x) (kBall a n) :=
  (hf.hol q hq θ x hx n).comp
    ((Hol.const q).pair ((Hol.const θ).pair ((Hol.const x).pair Hol.id)))
    (fun _ hy => ⟨mem_kBall,mem_kBall,self_relBall,hy⟩)

lemma phase (hf : Vista S r a f) (q) (hq : Price 0 q) (θ x) (hx : x ∈ S) (n) :
    Hol (fun φ => f q φ x n) (kBall 0 θ) :=
  (hf.hol q hq θ x hx n).comp
    ((Hol.const q).pair (Hol.id.pair ((Hol.const x).pair (Hol.const n))))
    (fun _ hy => ⟨mem_kBall,hy,self_relBall,mem_kBall⟩)

lemma pulse (hf : Vista S r a f) (q) (hq : Price 0 q) (θ x) (hx : x ∈ S) (n) :
    Hol (fun t => f t θ x n) (kBall 0 q) :=
  (hf.hol q hq θ x hx n).comp (Hol.id.pair (Hol.const (θ,x,n)))
    (fun _ hy => ⟨hy,mem_kBall,self_relBall,mem_kBall⟩)

lemma mono (hf : Vista S r a f) {r' a'} (hr : r ≤ r') (ha : a ≤ a') :
    Vista S r' a' f where
  nonneg := hf.nonneg.trans ha
  afloat := hf.afloat
  stay x hx := (relBall_anti hr).trans (hf.stay x hx)
  hol q hq θ x hx n := (hf.hol q hq θ x hx n).mono
    (Set.prod_mono .rfl (Set.prod_mono .rfl (Set.prod_mono (relBall_anti hr) (kBall_anti ha))))

lemma union {T} (hf : Vista S r a f) (hg : Vista T r a f) :
    Vista (S ∪ T) r a f where
  nonneg := hf.nonneg
  afloat x hx := hx.elim (hf.afloat x) (hg.afloat x)
  stay x hx := hx.elim (fun h => (hf.stay x h).trans Set.subset_union_left)
    (fun h => (hg.stay x h).trans Set.subset_union_right)
  hol q hq θ x hx := hx.elim (hf.hol q hq θ x) (hg.hol q hq θ x)

end

variable {p : ℝ}

lemma due_rot [KmanTheory] (hf : Vista S r a f) (h : Due S p f) (i) :
    Due S (p-a) (f.rot i) := by
  intro q hq θ x hx n
  simpa only [Nat.cast_one, one_mul, Rail.rot] using WidthOp.price (D := kRderiv i) hf.nonneg
    (hf.angular q hq θ x hx n) (fun y _ => h q hq θ x hx y) n mem_kBall

variable [ArcTheory]

lemma due_dq (hf : Vista S r a f) (h : Due S p f) : Due S p f.dq :=
  fun q hq θ x hx n => (hf.pulse q hq θ x hx n).price_difZ_line
    (fun t ht => h t (by change High _ _ at ht; zprice [ht,hq]) θ x hx n)
    (fun _ ht => by
      rw [kBall_eq_disc,mem_disc,add_sub_cancel_left,smul_eq_mul,mul_one]; exact ht)

lemma due_phase (hf : Vista S r a f) (h : Due S p f) {v} (hv : Price 0 v) :
    Due S p (f.dθ v) := by
  intro q hq θ x hx n
  have ha : Arc (fun t => θ + t • v) := Phase.arc_iff.mpr fun i => .line (θ i) (v i)
  refine price_difZ_of_arc (hf.phase q hq θ x hx n ha ?_) ?_
  · intro t ht
    rw [kBall_eq_disc,mem_disc,add_sub_cancel_left]
    zprice [mem_delta.mp ht,hv]
  exact fun _ _ => h _ hq _ _ hx _

lemma due_euler (hf : Vista S r a f) (h : Due S p f) :
    Due S (p-r) (fun q θ x n => x • f.dx q θ x n) := by
  intro q hq θ x hx n
  obtain ⟨b,hb⟩ := exists_exact (hf.afloat x hx).low.ne_zero
  have hball := hf.radial q hq θ x hx n
  have stay := hf.stay x hx
  rw [relBall_eq_kBall _ hb,kBall_eq_disc] at hball stay
  have : Price (p+0-(r+b)) (f.dx q θ x n) :=
    hball.price_difZ_disc (fun y hy => h q hq θ y (stay hy) n) mem_kBall .one
  zprice [hb,this]

end Vista

namespace Glyph
variable [GlyphAPI.Regularity]

lemma vista_far (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) :
    Vista (far P) (c 180) (2*P.p) f where
  nonneg := by zprice [ho.nonneg]
  afloat _ := far_afloat ho.nonneg
  stay _ hx _ hy := far_stay_rel ho.nonneg hx
    (relBall_anti (by zprice [ho.tier.2]) hy)
    (by rw [kBall_eq_disc]; zprice [mem_relBall.mp hy, (far_afloat ho.nonneg hx).price,
      (far_pos ho.nonneg hx).ne'])
  hol := hf.hol_far ho

variable [GlyphAPI.Geometry]

lemma vista_near (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) :
    Vista (near w) w w f where
  nonneg := ho.w0
  afloat _ := near_afloat ho.w0
  stay _ := near_stay ho.w0
  hol q hq θ x hx n := by
    refine ((hf.hol_yaw ho q hq x hx n).comp
      (Hol.id.fst.pair (Hol.id.snd.fst.pair
        (Hol.id.snd.snd.fst.pair ((Hol.const 0).pair Hol.id.snd.snd.snd))))
      (fun _ hz => ⟨hz.1,trivial,hz.2.2.1,mem_kBall,hz.2.2.2⟩)).congr (fun z _ => ?_)
    simp only [yaw_zero ho.ortho,Rail.eval]

lemma vista (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) :
    Vista (lane w) (max w (c 180 : ℝ)) (max w (2*P.p)) f := by
  rw [← far_union_near ho.nonneg ho.w0]
  exact ((hf.vista_far ho).mono (le_max_right ..) (le_max_right ..)).union
    ((hf.vista_near ho).mono (le_max_left ..) (le_max_left ..))

lemma regularZ {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) :
    RegularZ (w + (s 800 : ℝ)) f.eval (onboard (lane w)) where
  lifts := hf.lifts.mono <| by
    rintro y ⟨z, ⟨hq,hx⟩, hy⟩
    rw [kBall_prod, kBall_prod, kBall_prod] at hy
    exact ⟨by zprice [hq,(show High _ _ from hy.1),ho.w0],
      lane_stay ho.w0 hx hy.2.2.1⟩
  hol := by
    rintro ⟨q,θ,x,n⟩ ⟨hq,hx⟩
    simp only [kBall_prod]
    have h0 : 0 ≤ w + (s 800 : ℝ) := by zprice [ho.w0]
    change x ∈ lane w at hx
    rcases far_or_near P hx with h | h
    · refine (hf.hol_far ho q hq θ x h n).mono (Set.prod_mono (kBall_anti h0)
        (Set.prod_mono (kBall_anti h0) (Set.prod_mono ?_
          (kBall_anti (by zprice [ho.w0,ho.tier.2])))))
      intro y hy
      rw [mem_relBall]
      zprice [(show High _ _ from hy),far_low ho.nonneg h,ho.w0]
    · refine ((hf.vista_near ho).hol q hq θ x h n).mono (Set.prod_mono (kBall_anti h0)
        (Set.prod_mono (kBall_anti h0) (Set.prod_mono ?_ (kBall_anti (by zprice [])))))
      intro y hy
      rw [mem_relBall]
      zprice [(show High _ _ from hy),(near_afloat ho.w0 h).low]

end Glyph

/-! ### Price of a logarithmic integral -/

section
omit [Loom]
variable [GenericTheory] [ElemTheory] [IntegrationTheory]
variable {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
variable {p : ℝ} {a b : K} {g : K → A}

private lemma price_euler_le (hle : a ≤ b) (ha : 0 < a)
    (hg : LiftsOn g (Set.uIcc a b)) (h : ∀ x ∈ Set.uIcc a b, Price p (x • g x)) :
    Price p (∫ᶻ x in a..b, g x) := by
  have pos x (hx : x ∈ Set.uIcc a b) : 0 < x :=
    lt_of_lt_of_le ha ((Set.uIcc_of_le hle ▸ hx : x ∈ Set.Icc a b).1)
  have ne := fun x hx => (pos x hx).ne'
  have log : (∫ᶻ x in a..b, x⁻¹) = K.log b - K.log a :=
    integralZ_eq_sub (LiftsOn.id.log ne) (LiftsOn.id.inv ne) (fun x hx => by
      simpa only [one_div] using hasDifZ_log (ne x (Set.uIoo_subset_uIcc_self hx)) 1)
  have hm : 0 ≤ (boxZ a b).mass := by rw [boxZ_mass_k]; exact sub_nonneg.mpr hle
  have := pos_of_mass_nonneg hm
  rw [← boxZ_set_k] at pos ne hg h
  have hs := Cart.lifts_size.comp hg (fun _ _ => trivial)
  obtain ⟨x,hx,hmax⟩ := (boxZ a b).compact_set.exists_isMaxOn
    (by rw [boxZ_set_k]; exact ⟨a,Set.left_mem_uIcc⟩)
    (Cart.lifts_size.comp (LiftsOn.id.smul hg) (fun _ _ => trivial))
  let M := Cart.size (x • g x)
  have hM : Price p M := Cart.price_size.mpr (h x hx)
  have bound : Cart.size (∫ᶻ y in a..b, g y) ≤ M * (K.log b - K.log a) := by
    refine (size_integralZ_le_integralZ_size hg.integrableZ).trans ?_
    rw [← log, ← integralZ_const_mul]
    refine integralZ_mono_finite hm hs ((LiftsOn.const M).mul (LiftsOn.id.inv ne)) ?_
    intro y hy
    have : Cart.size (y • g y) ≤ M := hmax hy
    rw [Cart.size_smul, abs_of_pos (pos y hy), mul_comm] at this
    simpa only [div_eq_mul_inv] using (le_div_iff₀ (pos y hy)).mpr this
  apply Cart.price_size.mp
  refine Price.of_le ?_ (Cart.size_nonneg _) bound
  simpa only [add_zero] using hM.mul ((Price.log b).sub (Price.log a))

lemma price_euler (ha : 0 < a) (hb : 0 < b)
    (hg : LiftsOn g (Set.uIcc a b)) (h : ∀ x ∈ Set.uIcc a b, Price p (x • g x)) :
    Price p (∫ᶻ x in a..b, g x) := by
  rcases le_total a b with hl | hl
  · exact price_euler_le hl ha hg h
  · rw [Set.uIcc_comm] at hg h
    rw [boxZ_symm_k hg]
    exact (price_euler_le hl hb hg h).neg

end

namespace Glyph

variable {p : ℝ}

lemma primSin [GlyphAPI.Algebra] [GlyphAPI.Ground] [GlyphAPI.Integrals]
    (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) :
    Glyph P Q w σ f.primSin :=
  ((Glyph.sin_inv ho).smul hf ho).prim ho

section
variable {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]

lemma lifts_radial (hf : Glyph P Q w σ f) (q) (hq : Price 0 q) (θ n) :
    LiftsOn (fun x => f q θ x n) (lane w) :=
  hf.lifts.comp ((LiftsOn.const q).pair ((LiftsOn.const θ).pair
    (LiftsOn.id.pair (LiftsOn.const n)))) (fun _ hx => ⟨hq,hx⟩)

variable [IntegrationTheory]
include T

lemma hasDifZ_prim (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w)
    (q) (hq : Price 0 q) (θ x) (hx : x ∈ lane w) (n) :
    HasDifZ (fun y => f.prim q θ y n) x 1 (f q θ x n) :=
  hasDifZ_primitive (hf.lifts_radial q hq θ n)
    ((lane_ord ho.w0).uIcc_subset (lane_wall ho.w0) hx)
    ((NearZ.disc ..).mono (lane_stay ho.w0 hx))

lemma hasDifZ_primSin [GlyphAPI.Algebra] [GlyphAPI.Ground]
    (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w)
    (q) (hq : Price 0 q) (θ x) (hx : x ∈ lane w) (n) :
    HasDifZ (fun y => f.primSin q θ y n) x 1 ((K.sin x)⁻¹ • f q θ x n) :=
  ((Glyph.sin_inv ho).smul hf ho).hasDifZ_prim ho q hq θ x hx n

variable [GenericTheory] [ElemTheory]

lemma due_prim_weight (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w)
    (h : Due (lane w) p (fun q θ x n => x • f q θ x n)) :
    Due (lane w) p f.prim := by
  intro q hq θ x hx n
  have hs := (lane_ord ho.w0).uIcc_subset (lane_wall ho.w0) hx
  exact price_euler wallAngle_pos (lane_afloat ho.w0 hx).pos
    ((hf.lifts_radial q hq θ n).mono hs)
    (fun y hy => h q hq θ y (hs hy) n)

lemma due_prim (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) (h : Due (lane w) p f) :
    Due (lane w) p f.prim :=
  hf.due_prim_weight ho fun q hq θ x hx n => by
    beta_reduce
    simpa only [zero_add] using (lane_afloat ho.w0 hx).price.smul (h q hq θ x hx n)

lemma due_primSin [GlyphAPI.Algebra] [GlyphAPI.Ground]
    (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) (h : Due (lane w) p f) :
    Due (lane w) p f.primSin :=
  ((Glyph.sin_inv ho).smul hf ho).due_prim_weight ho fun q hq θ x hx n => by
    have hx' := lane_afloat ho.w0 hx
    beta_reduce
    zprice [h q hq θ x hx n,sector_val_sin hx'.sector,hx'.pos.ne']

end

end Glyph

/-! ### Price of wall division -/

section
variable [ArcTheory] {p r : ℝ}

omit [Loom] in
lemma price_wall_ratio {g : K → A}
    (ha : Hol g (disc r wallAngle)) (hp : ∀ x ∈ disc r wallAngle, Price p (g x))
    (hz : g wallAngle = 0)
    {x : K} (hs : x ∈ sector) (hf : Price p (g x)) :
    Price (p-r) ((x-wallAngle)⁻¹ • g x) ∧ Price (p-r) ((K.cos x)⁻¹ • g x) := by
  obtain rfl | hx := eq_or_ne x wallAngle
  · rw [hz, smul_zero, smul_zero]
    exact ⟨.zero,.zero⟩
  obtain ⟨v,hv⟩ := exists_exact (sub_ne_zero.mpr hx)
  have hcos := sector_val_cos hs
  unfold depth at hcos
  have eq : wallAngle - x = -(x-wallAngle) := (neg_sub ..).symm
  rw [eq] at hcos
  by_cases h : x ∈ disc r wallAngle
  · have h' := ha.price_sub_disc hp h mem_kBall hv.price
    rw [hz,sub_zero] at h'
    zprice [hv,hcos,h']
  · zprice [hv,hcos,h,hf]

namespace Glyph
variable [GlyphAPI.Regularity]

lemma due_peels (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) (hz : WallZero f)
    {S : Set K} (hl : far P ⊆ S) (hu : S ⊆ lane w) (h : Due S p f) :
    Due S (p - (c 180 : ℝ)) f.peelWall ∧ Due S (p - (c 180 : ℝ)) f.peelCos := by
  unfold Due
  simp only [← forall_and]
  intro q hq θ x hx n
  have hv := hf.vista_far ho
  have ha := hv.radial q hq θ wallAngle far_wall n
  have stay := hv.stay _ far_wall
  rw [relBall_eq_kBall _ exactPrice_wallAngle, add_zero, kBall_eq_disc] at ha stay
  have hp := fun y hy => h q hq θ y (hl (stay hy)) n
  by_cases e : x = wallAngle
  · subst x
    have hder := ha.price_difZ_disc hp mem_kBall (Price.one (A := K))
    rw [add_zero] at hder
    rw [Rail.peelWall,Rail.peelCos,Channel.peel,Channel.peelCos,ite_eq_left rfl,
      ite_eq_left (show wallAngle = K.pi/2 from rfl)]
    exact ⟨hder,hder.neg⟩
  · rw [Rail.peelWall,Rail.peelCos,Channel.peel,Channel.peelCos,ite_eq_right e,
      ite_eq_right (show x ≠ K.pi/2 from e)]
    exact price_wall_ratio ha hp (hz q hq θ n) (lane_afloat ho.w0 (hu hx)).sector
      (h q hq θ x hx n)

lemma due_peelWall (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) (hz : WallZero f)
    (h : Due (lane w) p f) :
    Due (lane w) (p - (c 180 : ℝ)) f.peelWall :=
  (hf.due_peels ho hz ho.far_sub .rfl h).1

lemma due_peelCos (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w) (hz : WallZero f)
    (h : Due (lane w) p f) :
    Due (lane w) (p - (c 180 : ℝ)) f.peelCos :=
  (hf.due_peels ho hz ho.far_sub .rfl h).2

end Glyph
end

namespace Glyph

section
variable [GlyphAPI.Regularity]

lemma wall_hol (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w)
    (q) (hq : Price 0 q) (θ n) :
    Hol (fun x => f q θ x n) (kBall (c 180) wallAngle) := by
  simpa only [relBall_eq_kBall _ exactPrice_wallAngle, add_zero] using
    (hf.vista_far ho).radial q hq θ _ far_wall n

lemma due_through [GlyphAPI.Geometry] [KmanTheory]
    (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w)
    {p} (h : Due (Set.Icc (bottomAngle w) wallAngle) p f) : Due (lane w) p f :=
  fun q hq θ x hx n => (lane_border ho.w0).price
    ((hf.vista_near ho).radial q hq θ _ (near_bottom ho.w0) n)
    (hf.wall_hol ho q hq θ n) (fun y hy => h q hq θ y hy n) x hx

end

/-! ### Simple ground fields -/

section
variable [GlyphAPI.Ground] [Channel.Theory]

lemma radius (ho : GlyphOK P Q w) : Glyph P Q w σ (fun _ _ x _ => x) :=
  of_cool ho (Channel.Color.radius σ ho.wide180.ready)

lemma sin (ho : GlyphOK P Q w) : Glyph P Q w σ (fun _ _ x _ => K.sin x) :=
  of_cool ho (Channel.Color.sin σ ho.wide180.ready)

lemma cos (ho : GlyphOK P Q w) : Glyph P Q w σ (fun _ _ x _ => K.cos x) :=
  of_cool ho (Channel.Color.cos σ ho.wide180.ready)

lemma dir (ho : GlyphOK P Q w) : Glyph P Q w σ (fun _ _ _ n => n.1) :=
  of_cool ho (Channel.Color.dir σ ho.wide180.ready)

lemma of_cool_mono (ho : GlyphOK P Q w) {r : ℝ} {f : Channel.Field A}
    (hf : Channel.Cool P σ r f) (hr : r ≤ c 180) :
    Glyph P Q w σ (fun _ => f) :=
  of_cool ho (hf.weaken hr)

variable {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]

lemma angular (ho : GlyphOK P Q w) {g : KS2 → A}
    (hg : RegularZ P.p g Set.univ) : Glyph P Q w σ (fun _ _ _ => g) :=
  of_cool ho (Channel.Color.of_angle σ ho.wide180.ready (hg.lifts.mono subset_kThick)
    (fun _ => hg.hol _ trivial))

lemma radial (ho : GlyphOK P Q w) {g : K → A}
    (hg : RegularZ 0 g (Set.Icc 0 wallAngle)) :
    Glyph P Q w σ (fun _ _ x _ => g x) := by
  have hr := ho.wide180.ready
  have sub : (Channel.halo P (c 180)).dom ⊆ track 0 :=
    kThick_anti (by zprice [])
  refine of_cool ho (Channel.Color.of_radius hr (hg.lifts.mono sub) (fun x hx => ?_))
  refine hg.thick.hol x (sub hx) ((Arc.const _).add ((Arc.const _).mul Arc.id)) (fun t ht => ?_)
  exact Channel.window_sub_disc (hr.band_price σ hx) ⟨t,ht,rfl⟩

end

/-! ### Substitution -/

variable [GlyphAPI.Algebra] {p : ℝ}

lemma freeze (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w)
    {a} (ha : Price 0 a) : Glyph P Q w σ (fun _ => f a) := by
  simpa only [zero_mul,add_zero] using hf.affine ho ha (b := 0) .zero

lemma offset (hf : Glyph P Q w σ f) (ho : GlyphOK P Q w)
    {a} (ha : Price 0 a) : Glyph P Q w σ (fun q => f (a+q)) := by
  simpa only [one_mul] using hf.affine ho ha (b := 1) .one

variable [GlyphAPI.Families]

section
variable [ArcTheory]

lemma eval_arc {g : Rail K} (hg : Glyph P Q w σ g) (ho : GlyphOK P Q w)
    (h : Due (lane w) p g) (hp : 0 < p)
    {F : K → A} (ha : Arc F) :
    Glyph P Q w σ (fun q θ x n => F (g q θ x n)) := by
  obtain ⟨b,hb⟩ := ha.exists_price (half_pos hp)
  have hc : Arc (fun t => F (mon (p/2)*t)) :=
    ha.comp ((Arc.const _).mul Arc.id) (fun t ht => by
      rw [mem_delta]
      zprice [mem_delta.mp ht,hp])
  refine (substitute ho (fun t _ => const ho (F (mon (p/2)*t)))
    ?_ (fun _ _ _ _ _ _ => hc)
    ((const ho (mon (p/2))⁻¹).mul hg ho) ?_ (half_pos hp) (p := b)).congr ho ?_
  · exact fun t ht _ _ _ _ _ _ => hb _ (by zprice [mem_delta.mp ht])
  · intro q hq θ x hx n
    zprice [h q hq θ x hx n]
  · simp [(mon_pos _).ne']

lemma eval_arc_one {g : Rail K} (hg : Glyph P Q w σ g) (ho : GlyphOK P Q w)
    (h : Due (lane w) p (fun q θ x n => g q θ x n - 1)) (hp : 0 < p)
    {F : K → A} (ha : Arc (fun t => F (t+1))) :
    Glyph P Q w σ (fun q θ x n => F (g q θ x n)) := by
  simpa only [sub_add_cancel] using (hg.sub (const ho 1) ho).eval_arc ho h hp ha

lemma inv_near_one {g : Rail K} (hg : Glyph P Q w σ g) (ho : GlyphOK P Q w)
    (h : Due (lane w) p (fun q θ x n => g q θ x n - 1)) (hp : 0 < p) :
    Glyph P Q w σ (fun q θ x n => (g q θ x n)⁻¹) :=
  hg.eval_arc_one ho h hp (F := Inv.inv)
    ((Arc.id.add (Arc.const 1)).inv (p := 0)
      (fun t ht => (mem_delta.mp ht).price.add .one)
      (by simp only [zero_add]; exact ExactPrice.one.low))

lemma sqrt_near_one [ElemTheory] {g : Rail K} (hg : Glyph P Q w σ g) (ho : GlyphOK P Q w)
    (h : Due (lane w) p (fun q θ x n => g q θ x n - 1)) (hp : 0 < p) :
    Glyph P Q w σ (fun q θ x n => K.sqrt (g q θ x n)) :=
  hg.eval_arc_one ho h hp (F := K.sqrt)
    ((Arc.id.add (Arc.const 1)).sqrt (p := 0)
      (by simp only [zero_add]; exact ExactPrice.one.low)
      (fun t ht => by simp only [zero_add,add_sub_cancel_right]; exact (mem_delta.mp ht).price))

end

lemma shift (hf : Glyph P Q w σ f) {g : Rail K} (hg : Glyph P Q w σ g)
    (ho : GlyphOK P Q w) (h : Due (lane w) p g) (hp : 0 < p) :
    Glyph P Q w σ (fun q θ x n => f (g q θ x n + q) θ x n) := by
  obtain ⟨_,hb⟩ := hf.bound
  refine substitute ho (fun _ ht => hf.offset ho (mem_delta.mp ht).price)
    (fun t ht q hq => hb (t+q) ((mem_delta.mp ht).price.add hq)) ?_ hg h hp
  intro q hq θ x hx n
  refine hf.qhol q hq θ x hx n (Arc.id.add (Arc.const q)) (fun t ht => ?_)
  simpa only [kBall_eq_disc, mem_disc, add_sub_cancel_right] using mem_delta.mp ht

lemma pose_shift [GlyphAPI.Movement] (hf : Glyph P Q w σ f)
    {g : Rail K} (hg : Glyph P Q w σ g) (ho : GlyphOK P Q w)
    {ψ} (hp : Pose P Q w σ ψ)
    (h : Due (lane w) p (fun q θ x n => g q θ x n - q)) (h0 : 0 < p) :
    Glyph P Q w σ (fun q θ x n => f (g q θ x n) θ x (ψ q θ x n)) := by
  obtain ⟨_,hb⟩ := hf.bound
  refine (substitute ho (fun _ ht => (hf.offset ho (mem_delta.mp ht).price).pose ho hp)
    (fun t ht q hq θ x hx n => hb _ ((mem_delta.mp ht).price.add hq) θ x hx _)
    ?_ (hg.sub (Glyph.q ho) ho) h h0).congr ho ?_
  · intro q hq θ x hx n
    exact hf.qhol q hq θ x hx _ (Arc.id.add (Arc.const q)) (fun t ht => by
      change High _ _
      simpa using mem_delta.mp ht)
  · simp

end Glyph

namespace Glyph
variable {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]

lemma of_slice
    (h : ∀ q, Price 0 q → Glyph P Q w σ (fun _ => f q))
    (hb : ∃ p, Due (lane w) p f)
    (hl : LiftsOn f.eval (onboard (lane w)))
    (ha : ∀ q, Price 0 q → ∀ θ, ∀ x ∈ lane w, ∀ n, Hol (fun t => f t θ x n) (kBall 0 q)) :
    Glyph P Q w σ f where
  bound := hb
  lifts_coord := LiftsOn.coord_iff.mp hl
  qhol := ha
  color q hq := (h q hq).color q hq
  both q hq := (h q hq).both q hq
  neutral q hq := (h q hq).neutral q hq
  near_hol q hq := (h q hq).near_hol q hq

lemma of_q [GlyphAPI.Algebra] {F : K → A} (ho : GlyphOK P Q w)
    (hl : LiftsOn F {t | Price 0 t})
    (ha : ∀ q, Price 0 q → Hol F (kBall 0 q))
    (hb : ∃ p, ∀ q, Price 0 q → Price p (F q)) :
    Glyph P Q w σ (fun q _ _ _ => F q) :=
  let ⟨_,hp⟩ := hb
  of_slice (fun _ _ => const ho _) ⟨_,fun q hq _ _ _ _ => hp q hq⟩
    (hl.comp LiftsOn.id.fst (fun _ h => h.1))
    (fun q hq _ _ _ _ => ha q hq)

end Glyph

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
