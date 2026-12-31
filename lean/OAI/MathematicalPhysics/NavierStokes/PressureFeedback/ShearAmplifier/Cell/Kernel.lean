module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Profile
public import OAI.Analysis.AsymptoticField.Param


open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell

open AsymptoticField Set
open scoped FastCol

variable [Scale]

abbrev Row := 𝓡 → 𝓒
abbrev Cloth (E : Type) := 𝓡 → 𝓡 → E

/-- Unit periodic data. -/
structure Loop {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    (f : 𝓡 → E) : Prop where
  ni : NearlyInternal f
  periodic : Function.Periodic f 1

/-- Cloths on a time interval and Y. -/
structure Wrap {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    (I : Set 𝓡) (f : Cloth E) : Prop where
  ni : NearlyInternalOn (Function.uncurry f) (I ×ˢ univ)
  periodic (t) : t ∈ I → Function.Periodic (f t) 1

/-- Uniform bound on `I` × the cycle. -/
def Within {E : Type} [Norm E] (I : Set 𝓡) (f : Cloth E) (M : ℝ) :=
  ∀ t ∈ I, ∀ y, ‖f t y‖ ≤ M

def Bdd {E : Type} [Norm E] (I : Set 𝓡) (f : Cloth E) :=
  ∃ M, Within I f M

/-- Shear data: profile, vorticity, vorticity derivative. -/
structure Bed where
  P : 𝓡 → 𝓡
  W : 𝓡 → 𝓡
  edge : 𝓡 → 𝓡

structure Bed.OK (b : Bed) : Prop where
  loopP : Loop b.P
  loopW : Loop b.W
  loopEdge : Loop b.edge
  dP (y) : HasDerivAt b.P (b.W y) y
  dW (y) : HasDerivAt b.W (b.edge y) y

/-- Sheared tilt; pre-shear `η` plus clock × shear vorticity. -/
def Bed.slope (b : Bed) (s : State) (y) := s.η + s.T * b.W y

/-- Shear with pre-shear shapes and clock parameterized by time. -/
structure Channel extends Bed where
  s : 𝓡 → State

structure Channel.OK (c : Channel) (I : Set 𝓡) : Prop extends bed : c.toBed.OK where
  ni : NearlyInternalOn c.s I
  pos : ∀ t ∈ I, (c.s t).1.Pos

/-- Tangential frequency and normal shift, in radians. -/
structure Pitch where
  ν : 𝓡
  ρ : 𝓡

/-- Damped phase. `wilt k t` reads as exp(-k+it). -/
def wilt (k t : 𝓡) : 𝓒 := cexp (-k) • wave t

def sign (σ : 𝓡) := σ = 1 ∨ σ = -1

namespace Pitch
variable (p : Pitch)

def j : 𝓒 := cI * p.ν
def k (s : State) := p.ν * s.r
def carrier (s : State) := p.ν * s.η - p.ρ
def chirp (b : Bed) (s : State) (y : 𝓡) := p.ν * s.T * b.P y
def drift (b : Bed) (s : State) (y : 𝓡) := p.ν * b.slope s y - p.ρ

end Pitch

def laplace (σ k carrier : 𝓡) (g : Row) (y : 𝓡) :=
  (intervalIntegral 0 1 fun z => wilt (k * z) (σ * carrier * z) * g (y - σ * z)) /
    (1 - wilt k (σ * carrier))

/-- One of the two first-order resolvents. -/
def R (b : Bed) (s : State) (p : Pitch) (σ : 𝓡) (g : Row) (y : 𝓡) :=
  wave (p.chirp b s y) *
    laplace σ (p.k s) (p.carrier s) (fun y => wave (-p.chirp b s y) * g y) y

/-- `(k + σ • ∇) u = g`, with sheared derivative `∇ = d/dy - i drift` (σ a sign). -/
def Resolves (b : Bed) (s : State) (p : Pitch) (σ : 𝓡) (g u : Row) :=
  ∀ y, HasDerivAt u
    (cI * p.drift b s y * u y + σ • (g y - p.k s • u y)) y

def Channel.pipe (c : Channel) (p : Pitch) (σ : 𝓡) (g : Cloth 𝓒) (t : 𝓡) :=
  R c.toBed (c.s t) p σ (g t)

section
variable [Params]

/-- Inverse vertical curl. -/
def vertical (g : Row) (y : 𝓡) :=
  (-α₂⁻¹) • laplace 1 0 (mu / α₂) g y

end

open scoped ComplexConjugate

/-! ## Contours -/

section

def Bed.charge (b : Bed) (f : Row) (y : 𝓡) := b.edge y • f y

/-- Indefinite contour pairing; conserved for homogeneous trajectories. -/
def Bed.pair (b : Bed) (f g : Row) := intervalIntegral 0 1 fun y => conj (b.charge f y) * g y

/-- Scalar Hamiltonian (on contour displacements). -/
def H (b : Bed) (s : State) (p : Pitch) (f : Row) (y : 𝓡) :=
  s.D • ((R b s p 1 (b.charge f) y + R b s p (-1) (b.charge f) y) / 2)

def Channel.drive (c : Channel) (p : Pitch) (f : Cloth 𝓒) (t y : 𝓡) :=
  -cI * H c.toBed (c.s t) p (f t) y

/-- A rig: channel with the controls for amplifying and sensing. -/
structure Rig extends Channel where
  start : 𝓡
  stop : 𝓡
  focus : 𝓡
  /-- Normalized modes. `true` is plus. -/
  mode : Bool → Cloth 𝓒
  clip : Bool → 𝓡 → 𝓡
  /-- Controlled contour response (positive harmonic). -/
  answer : ℕ → Cloth 𝓒 → Cloth 𝓒

variable [Params]

/-- Probe harmonic. -/
def harmonic (n : ℕ) : Pitch := ⟨n * mu, 0⟩

/-- Probe harmonic with Floquet shift along vertical. -/
def swift (m ρ : 𝓡) : Pitch := ⟨m * mu + ρ * α₂, ρ⟩

/-- Weight for a normalized mode, large to the left or right respectively
for minus (false) or plus (true). -/
def weight (focus : 𝓡) (h : Bool) (t : 𝓡) :=
  if h then ‖rise focus t‖ / ‖gain‖ else ‖rise focus t‖⁻¹

namespace Rig
variable (d : Rig)

def gainAt (t : 𝓡) := ‖rise d.focus t‖

def weight (h : Bool) (t : 𝓡) := Cell.weight d.focus h t

def discount (m t s : 𝓡) := cexp (Λ * (bump m d.focus t - bump m d.focus s))

/-- Scaled cross pairing (evaluate at fixed stop). -/
def bridge : 𝓒 :=
  gain • d.pair (d.mode false d.stop) (d.mode true d.stop)

/-- Seed adjustment coefficient (amplification apart). -/
def coeff (n : ℕ) (g : Cloth 𝓒) : 𝓒 :=
  if n = 1 then
    intervalIntegral d.start d.stop (fun t => d.pair (d.mode false t) (g t)) / d.bridge
  else 0

structure Fitted (I : Set 𝓡) : Prop extends d.toChannel.OK I where
  ord : I.OrdConnected
  start : d.start ∈ I
  stop : d.stop ∈ I
  le : d.start ≤ d.stop
  short : ∀ t ∈ I, ∀ u ∈ I, ‖t - u‖ ≤ 1
  shape : ∀ t ∈ I, ‖(d.s t, (d.s t).Q⁻¹, (d.s t).D⁻¹)‖ ≤ cap 811.66
  bed_price (y) : ‖(d.P y, d.W y, d.edge y)‖ ≤ cap 742

/-- Allowed discounted probes for forward stability. -/
inductive Strike : 𝓡 → (𝓡 → ℝ) → (𝓡 → 𝓡 → 𝓡) → Prop
| std (n : ℕ) : 1 ≤ n → Strike n d.gainAt (fun _ _ => 1)
| high (m : 𝓡) : 2 ≤ m → m ≤ sp 1.28 → Strike m (fun _ => 1) (d.discount m)

/-- Forward estimate for a price and discount, through time `q`. -/
structure Resilient (q : 𝓡) (p : Pitch) (w : 𝓡 → ℝ) (δ : 𝓡 → 𝓡 → 𝓡) : Prop where
  pitch : 0 < p.ν
  norm : ‖p.ν‖ ∈ Icc (cap 800.01)⁻¹ (cap 800.01)
  shift : ‖p.ρ‖ ≤ cap 796.75
  one (t) : 1 ≤ w t
  mono : Monotone w
  disc_ni (t) : NearlyInternalOn (δ t) (Iic t)
  disc_le (t s) : s ≤ t → ‖δ t s‖ ≤ 1
  bound {g f : Cloth 𝓒} {M} :
    Wrap (Icc d.start q) g → Wrap (Icc d.start q) f →
    (∀ t ∈ Icc d.start q, ∀ y, ‖g t y‖ ≤ M * w t) →
    (∀ t ∈ Icc d.start q, ∀ y,
      f t y = intervalIntegral d.start t (fun u => δ t u • (d.drive p f u y + g u y))) →
      ∀ t ∈ Icc d.start q, ∀ y, ‖f t y‖ ≤ cap 811.72 * M * w t

/-- Forward stability, including high harmonics. -/
def Armored : Prop :=
  ∀ q ∈ Icc d.start d.stop, ∀ m w δ, d.Strike m w δ →
    ∀ ρ, ‖ρ‖ ≤ cap 796.75 → d.Resilient q (swift m ρ) w δ

/-- Controlled response to a source, across the stage. -/
structure Played (I : Set 𝓡) (n : ℕ) (g : Cloth 𝓒) : Prop where
  wrap : Wrap I (d.answer n g)
  eqn : ∀ t ∈ I, ∀ y, d.answer n g t y =
    -(gain * d.coeff n g) * d.mode true d.start y +
      intervalIntegral d.start t (fun u => d.drive (harmonic n) (d.answer n g) u y + g u y)
  bound {M} : Within I g M →
    ‖d.coeff n g‖ ≤ cap 811.72 * M ∧ Within I (d.answer n g) (cap 811.72 * M)

/-- The two normalized modes and the solver tuned by those modes. -/
structure Primed (I : Set 𝓡) : Prop where
  start : d.gainAt d.start = 1
  stop : d.gainAt d.stop = ‖gain‖
  bridge : ‖d.bridge‖ ∈ Icc (cap 742)⁻¹ (cap 742)
  clip_ni (h) : NearlyInternalOn (d.clip h) I
  clip (h) : ∀ t ∈ I, ‖d.clip h t‖ ≤ 1 ∧
    (d.clip h t ≠ 1 → (d.weight h t) ^ 2 ≤ ‖gain‖⁻¹)
  wrap (h) : Wrap I (d.mode h)
  eqn (h) : ∀ t ∈ I, ∀ y, d.mode h t y =
    d.mode h d.start y + intervalIntegral d.start t (fun u => d.drive (harmonic 1) (d.mode h) u y)
  bound (h) : ∀ t ∈ I, ∀ y, ‖d.mode h t y‖ ≤ cap 811.72 * d.weight h t
  plays {n g} : 1 ≤ n → Wrap I g → Bdd I g → d.Played I n g
  linear {n g f k} (a b : 𝓒) : 1 ≤ n → Wrap I g → Bdd I g → Wrap I f → Bdd I f →
    EqOn k (a • g + b • f) I →
      d.coeff n k = a * d.coeff n g + b * d.coeff n f ∧
      EqOn (d.answer n k) (a • d.answer n g + b • d.answer n f) I

end Rig
end

/-! ## Loop operations -/

variable {E F : Type} {E₀ F₀ : ℕ → Type} [Model E E₀] [Model F F₀]

variable {I J : Set 𝓡} {t : 𝓡}
variable {𝕜 : Type} [RCLike 𝕜]

namespace Wrap

variable {f g : Cloth E}

lemma mono (hf : Wrap I f) (h : J ⊆ I) : Wrap J f :=
  ⟨hf.ni.mono (fun _ p => ⟨h p.1, p.2⟩), fun _ ht => hf.periodic _ (h ht)⟩

lemma congr (hf : Wrap I f) (h : EqOn g f I) : Wrap I g :=
  ⟨hf.ni.congr (fun _ p => congrFun (h p.1) _), fun _ ht => h ht ▸ hf.periodic _ ht⟩

lemma pull (hf : Wrap I f) {S : Set F} {t y : F → 𝓡}
    (nt : NearlyInternalOn t S) (ny : NearlyInternalOn y S) (m : MapsTo t S I) :
    NearlyInternalOn (fun x => f (t x) (y x)) S :=
  hf.ni.comp (nt.prod ny) fun _ hx => ⟨m hx, trivial⟩

lemma time (hf : Wrap I f) (y) : NearlyInternalOn (fun t => f t y) I :=
  hf.ni.holdRight (mem_univ y)

lemma loop (hf : Wrap I f) (ht : t ∈ I) : Loop (f t) :=
  ⟨hf.ni.holdLeft ht, hf.periodic t ht⟩

lemma liftT {f : 𝓡 → E} (hf : NearlyInternalOn f I) : Wrap I (fun t _ => f t) :=
  ⟨hf.liftLeft, fun _ _ _ => rfl⟩

lemma liftY {f : 𝓡 → E} (hf : Loop f) : Wrap I (fun _ => f) :=
  ⟨hf.ni.liftRight, fun _ _ => hf.periodic⟩

lemma const (v : E) : Wrap I (fun _ _ => v) := liftT (.const _)

lemma map {φ : E → F} (hf : Wrap I f) (h : NearlyInternal φ) : Wrap I (fun t y => φ (f t y)) :=
  ⟨h.comp hf.ni (fun _ _ => trivial), fun t ht y => congrArg φ (hf.periodic t ht y)⟩

lemma prod {g : Cloth F} (hf : Wrap I f) (hg : Wrap I g) :
    Wrap I (fun t y => (f t y, g t y)) :=
  ⟨hf.ni.prod hg.ni, fun t ht y => by rw [hf.periodic t ht y, hg.periodic t ht y]⟩

lemma fst {f : Cloth (E × F)} (hf : Wrap I f) : Wrap I (fun t y => (f t y).1) :=
  hf.map NearlyInternalOn.id.fst

lemma snd {f : Cloth (E × F)} (hf : Wrap I f) : Wrap I (fun t y => (f t y).2) :=
  hf.map NearlyInternalOn.id.snd

lemma ofReal {f : Cloth 𝓡} (hf : Wrap I f) : Wrap I (fun t y => (f t y : 𝓒)) :=
  hf.map NearlyInternalOn.id.ofReal

lemma mul {f g : Cloth (Col 𝕜)} (hf : Wrap I f) (hg : Wrap I g) :
    Wrap I (fun t y => f t y * g t y) :=
  (hf.prod hg).map (NearlyInternalOn.id.fst.mul NearlyInternalOn.id.snd)

lemma div_const {f : Cloth (Col 𝕜)} (hf : Wrap I f) (c : Col 𝕜) :
    Wrap I (fun t y => f t y / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

variable [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

lemma add (hf : Wrap I f) (hg : Wrap I g) : Wrap I (fun t y => f t y + g t y) :=
  (hf.prod hg).map (NearlyInternalOn.id.fst.add NearlyInternalOn.id.snd)

lemma sub (hf : Wrap I f) (hg : Wrap I g) : Wrap I (fun t y => f t y - g t y) :=
  (hf.prod hg).map (NearlyInternalOn.id.fst.sub NearlyInternalOn.id.snd)

lemma neg (hf : Wrap I f) : Wrap I (fun t y => -f t y) :=
  hf.map NearlyInternalOn.id.neg

lemma smul {a : Cloth 𝓡} (ha : Wrap I a) (hf : Wrap I f) :
    Wrap I (fun t y => a t y • f t y) :=
  (ha.prod hf).map (NearlyInternalOn.id.fst.smul NearlyInternalOn.id.snd)

lemma ci {l r : 𝓡 → 𝓡} (hf : Wrap I f)
    (hl : NearlyInternalOn l J) (hr : NearlyInternalOn r J) (m : ∀ t ∈ J, uIcc (l t) (r t) ⊆ I) :
    Wrap J (fun t y => intervalIntegral (l t) (r t) (fun u => f u y)) := by
  constructor
  · refine NearlyInternalOn.ci (S := J ×ˢ univ) (F := fun p u => f u p.2) ?_
      hl.liftLeft hr.liftLeft
    exact hf.pull NearlyInternalOn.id.snd NearlyInternalOn.id.fst.snd (fun _ h => m _ h.1.1 h.2)
  · exact fun _ ht _ => intervalIntegral_congr fun _ hu => hf.periodic _ (m _ ht hu) _

lemma prim (hf : Wrap I f) {a} (ha : a ∈ I) (ord : I.OrdConnected) :
    Wrap I (fun t y => AsymptoticField.intervalIntegral a t (fun u => f u y)) :=
  hf.ci (.const _) .id (fun _ ht => ord.uIcc_subset ha ht)

lemma integral (hf : Wrap I f) {a b} (m : uIcc a b ⊆ I) :
    Loop (fun y => AsymptoticField.intervalIntegral a b (fun u => f u y)) :=
  (hf.ci (.const _) (.const _) (fun _ _ => m)).loop (mem_univ 0)

end Wrap

namespace Loop

lemma wrap {f : 𝓡 → E} (hf : Loop f) : Wrap univ (fun _ => f) := .liftY hf

lemma const (v : E) : Loop (fun _ => v) := ⟨.const _, fun _ => rfl⟩

lemma ofReal {f : 𝓡 → 𝓡} (hf : Loop f) : Loop (fun y => (f y : 𝓒)) :=
  hf.wrap.ofReal.loop (mem_univ 0)

lemma mul {f g : 𝓡 → Col 𝕜} (hf : Loop f) (hg : Loop g) :
    Loop (fun y => f y * g y) :=
  (hf.wrap.mul hg.wrap).loop (mem_univ 0)

lemma div_const {f : 𝓡 → Col 𝕜} (hf : Loop f) (c : Col 𝕜) :
    Loop (fun y => f y / c) :=
  (hf.wrap.div_const c).loop (mem_univ 0)

variable [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable {f g : 𝓡 → E}

lemma add (hf : Loop f) (hg : Loop g) : Loop (fun y => f y + g y) :=
  (hf.wrap.add hg.wrap).loop (mem_univ 0)

lemma sub (hf : Loop f) (hg : Loop g) : Loop (fun y => f y - g y) :=
  (hf.wrap.sub hg.wrap).loop (mem_univ 0)

lemma neg (hf : Loop f) : Loop (fun y => -f y) :=
  hf.wrap.neg.loop (mem_univ 0)

lemma smul {a : 𝓡 → 𝓡} (ha : Loop a) (hf : Loop f) : Loop (fun y => a y • f y) :=
  (ha.wrap.smul hf.wrap).loop (mem_univ 0)

lemma base (hf : Loop f) (a y : 𝓡) : ∃ x ∈ uIcc a (a + 1), f y = f x := by
  obtain ⟨x, h, e⟩ := exists_Ico_period hf.ni hf.periodic zero_lt_one a y
  exact ⟨x, Icc_subset_uIcc (Ico_subset_Icc_self h), e⟩

lemma bdd (hf : Loop f) : ∃ M, ∀ y, ‖f y‖ ≤ M := by
  obtain ⟨M, h⟩ := (hf.ni.mono (subset_univ (uIcc 0 (0 + 1)))).interval_bounded
  refine ⟨M, fun y => ?_⟩
  obtain ⟨x, k, e⟩ := hf.base 0 y
  exact e ▸ h _ k

end Loop

variable {x : 𝓡}

/-- Differentiation under a contour integral. -/
lemma derive_intervalIntegral [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {a b : 𝓡} {f g : Cloth E}
    (hI : I.OrdConnected)
    (hf : NearlyInternalOn (Function.uncurry f) (I ×ˢ uIcc a b))
    (hg : NearlyInternalOn (Function.uncurry g) (I ×ˢ uIcc a b))
    (hd : ∀ t ∈ I, ∀ y ∈ uIcc a b, HasDerivWithinAt (fun r => f r y) (g t y) I t)
    (hx : x ∈ I) :
    HasDerivWithinAt (fun t => intervalIntegral a b (f t)) (intervalIntegral a b (g x)) I x := by
  obtain ⟨L, hL, h⟩ := (isNIFunctional_intervalIntegral a b).hasFDerivWithinAt
    (.of_convex hI.convex) hf
    (fun t ht y hy => (hd t ht y hy).hasFDerivWithinAt)
    (fun v => (NearlyInternalOn.const v).smul hg) hx
  simpa [h] using hL.hasDerivWithinAt

end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes
