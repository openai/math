module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Mixer.APIMixerDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWingDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBroad

/-!
# Angular kernel, basic calculus

For the column estimates and two-width asymptotics of ADS qpack.
Here we work with the ordered angular kernel on twin states.
Its exact relation to `Pack.B` is handled separately.

* `RotationLaws`: rotations, commuting across the two axes even with
  compression; also their purely bosonic versions. Includes the
  Cayley (midpoint or Weyl symbol) formula for those.
* Mirror operations: one-leg operations such as the isometric embedding `double`.
* `KoLaws`: properties of the ordered angular kernel pairing `koKip`.
  Smooth radial kernels. Equivalently gives a vector operator.
* `BendLaws`: changes of angular variable.
* `ModelLaws`: for asymptotics, work with a radial model whose integral
  approximates the kernel pairing. Axis tail bound by disjointness.

Collectively `MixerTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ComplexConjugate

namespace Mixer

variable [Zoom]

/-! ## Rotations -/

/-- Isometry for the bottom left block of the generator. -/
def arm (d : Bool) (φ : K) (z : Sp) : Sp :=
  KSpin.phase φ (if d then KSpin.flip z else z)

/-- `exp(θ/2 rotJ)` acts on the positions. -/
def rotJ (d : Bool) (φ : K) (z : Duo) : Duo :=
  (-arm d (if d then φ else -φ) z.2, arm d φ z.1)

/-- Split the pair phase space by leg. -/
def leg1 (v : Duo × Duo) : Zond := (v.1.1,v.2.1)
def leg2 (v : Duo × Duo) : Zond := (v.1.2,v.2.2)

/-- Moment of the angular generator. -/
def rotMoment (d : Bool) (φ : K) (Z W : Zond) : K :=
  (conj (KC.phase φ) * (if d then twY Z W else twX Z W)).re

/-- Band-preserving linear family, parametrized by two angles.
Angles varying within price width twice the bandwidth give
holomorphic variation. -/
structure RotorSmooth (op : K → K → Twin → Twin) : Prop where
  linear (θ φ : K) : IsLinearMap KC (op θ φ)
  zero (φ : K) (a : Twin) : op 0 φ a = a
  soft {a : Twin} (ha : SoftZ a) (θ φ : K) : SoftZ (op θ φ a)
  band {a : Twin} {p : ℝ} (ha : Band p a) (θ φ : K) : Band p (op θ φ a)
  kip {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) (θ φ : K) :
    kip2 b (op θ φ a) = kip2 (op (-θ) φ b) a
  price_norm {a : Twin} {m : ℝ} (ha : SoftZ a) (hn : Price m (knorm2 a)) (θ φ : K) :
    Price m (knorm2 (op θ φ a))

  lifts {X R : Type} [Reps X R] {s : Set X} {a : X → Twin} {θ φ : X → K}
      (ha : LiftPacket a s) (hθ : LiftsOn θ s) (hφ : LiftsOn φ s) :
    LiftPacket (fun t => op (θ t) (φ t) (a t)) s
  arc {p : ℝ} (hp : 0 ≤ p) {a : K → Twin} {θ φ : K → K}
      (ba : ∀ t ∈ delta, Band p (a t))
      (dθ : ∀ t ∈ delta, High (2*p) (θ t - θ 0))
      (dφ : ∀ t ∈ delta, High (2*p) (φ t - φ 0))
      (ha : Arc a) (hθ : Arc θ) (hφ : Arc φ) :
    Arc (fun t => op (θ t) (φ t) (a t))

structure RotationLaws : Prop where
  -- Geometry.
  kOrth_arm (d : Bool) (φ : K) : KOrth (arm d φ)
  kOrth_rotJ (d : Bool) (φ : K) : KOrth (rotJ d φ)
  square_rotJ (d : Bool) (φ : K) (z : Duo) : rotJ d φ (rotJ d φ z) = -z
  pair_rotJ (d : Bool) (φ : K) (v : Duo × Duo) :
    pairZ (rotJ d φ v.1) v.2 = 2 * rotMoment d φ (leg1 v) (leg2 v)
  pt (d : Bool) (θ φ : K) (z : Duo) :
    rotPt d θ φ z = K.cos (θ/2) • z + K.sin (θ/2) • rotJ d φ z
  pt_add (d : Bool) (θ τ φ : K) (z : Duo) :
    rotPt d (θ+τ) φ z = rotPt d θ φ (rotPt d τ φ z)
  pt_orth (d : Bool) (θ φ : K) : KOrth (rotPt d θ φ)
  pt_comm (θ φ τ ψ : K) (z : Duo) :
    rotPt false θ φ (rotPt true τ ψ z) = rotPt true τ ψ (rotPt false θ φ z)
  pt_lifts (d : Bool) :
    Lifts (fun z : (K × K) × Duo => rotPt d z.1.1 z.1.2 z.2)
  pt_hol (d : Bool) (θ φ : K) :
    Hol (fun z : (K × K) × Duo => rotPt d z.1.1 z.1.2 z.2)
      (disc 0 (θ,φ) ×ˢ Set.univ)
  hel_lifts (d : Bool) :
    Lifts (fun z : (K × K) × HH => rotHel d z.1.1 z.1.2 z.2)
  hel_hol (d : Bool) (θ φ : K) :
    Hol (fun z : (K × K) × HH => rotHel d z.1.1 z.1.2 z.2)
      (disc 0 (θ,φ) ×ˢ Set.univ)
  hel_linear (d : Bool) (θ φ : K) : IsLinearMap KC (rotHel d θ φ)

  -- Operators. Only the bosonic rotor has the group law.
  bos (d : Bool) : RotorSmooth (rotBos d)
  compressed (d : Bool) : RotorSmooth (rot d)
  bos_add (d : Bool) (θ τ φ : K) (a : Twin) :
    rotBos d (θ+τ) φ a = rotBos d θ φ (rotBos d τ φ a)
  bos_comm (θ φ τ ψ : K) (a : Twin) :
    rotBos false θ φ (rotBos true τ ψ a) = rotBos true τ ψ (rotBos false θ φ a)
  comm (θ φ τ ψ : K) (a : Twin) :
    rot false θ φ (rot true τ ψ a) = rot true τ ψ (rot false θ φ a)
  both (θ φ τ ψ : K) (a : Twin) :
    rotBoth θ φ τ ψ a = rot true τ ψ (rot false θ φ a)

  /-- The compressed fiber motion is second order. -/
  price_sub {a : Twin} (ha : SoftZ a) {p m : ℝ} (hn : Price m (knorm2 a))
      (d : Bool) {θ : K} (hθ : Price p θ) (φ : K) :
    Price (m+2*p) (knorm2 (rot d θ φ a - rotBos d θ φ a))

  /-- Exact Cayley symbol on the two-particle phase space. -/
  cayley {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) {θ τ : K}
      (hne : cayDen θ τ ≠ 0) (φ ψ : K) :
    kip2 b (rotBos true τ ψ (rotBos false θ φ a)) =
      cayJac θ τ • ∫ᶻ v, feather (cayFreq θ φ τ ψ) (leg1 v) (leg2 v) * kwig a b v

  /-- Infinitesimal version. -/
  dif_cayley {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) (θ φ τ ψ : K) :
    HasDifZ (fun s => kip2 b (rotBos true (s*τ) ψ (rotBos false (s*θ) φ a))) 0 1
      (KC.I * ∫ᶻ v, (θ * rotMoment false φ (leg1 v) (leg2 v) +
                       τ * rotMoment true ψ (leg1 v) (leg2 v)) • kwig a b v)

/-! ## Mirror operations -/

section

variable {p : ℝ} {x y : Rad} {a b : WallOsc}

theorem mirRight_pair (x y : Rad) : mirRight (pair x y) = pair x (mirror y) := rfl

theorem linear_mirror : IsLinearMap KC mirror := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem linear_mirRight : IsLinearMap KC mirRight := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem kOrth_flipRight : KOrth flipRight := by
  intro x y
  simp only [flipRight, pairZ_prod, kOrth_flip _ _]

theorem band_mirRight {a : Twin} (ha : Band p a) : Band p (mirRight a) :=
  PhaseBand.pi fun i => PhaseBand.pi fun j =>
    ((kOrth_flipRight.band_comp ha).apply i).apply j.rev

theorem soft_mirRight {a : Twin} (ha : SoftZ a) : SoftZ (mirRight a) :=
  let ⟨_,h⟩ := ha
  (band_mirRight h).softZ

theorem flipRight_flipRight (x : Duo) : flipRight (flipRight x) = x :=
  Prod.ext rfl (KSpin.flip_flip _)

theorem mirRight_mirRight (a : Twin) : mirRight (mirRight a) = a := by
  funext z i j
  change a (flipRight (flipRight z)) i j.rev.rev = _
  rw [flipRight_flipRight, Fin.rev_rev]

theorem mirror_mirror (x : Rad) : mirror (mirror x) = x := by
  funext z i
  rw [mirror, mirror, KSpin.flip_flip, Fin.rev_rev]

theorem double_apply (a : WallOsc) (z : Sp) (i : Fin 2) :
    double a z i = (K.sqrt 2)⁻¹ • (if i = 0 then a z else a (KSpin.flip z)) := by
  fin_cases i <;> rfl

theorem mirror_double (a : WallOsc) : mirror (double a) = double a := by
  funext z i
  rw [mirror, double_apply, KSpin.flip_flip, double_apply]
  fin_cases i <;> rfl

theorem linear_double : IsLinearMap KC double where
  map_add a b := by
    funext z i
    simp only [double_apply, Pi.add_apply]
    split <;> rw [smul_add]
  map_smul c a := by
    funext z i
    simp only [double_apply, Pi.smul_apply]
    split <;> rw [smul_comm]

theorem double_inst (q u : K) (x : Rad) :
    double (inst q u x) = (K.sqrt 2)⁻¹ • (pre q u x + mirror (pre q u x)) := by
  funext z i
  rw [double_apply, inst]
  simp only [Pi.smul_apply, Pi.add_apply, mirror, wflip, Function.comp_apply, KSpin.flip_flip]
  congr 1
  fin_cases i
  · rfl
  · exact add_comm ..

theorem band_mirror (hx : Band p x) : Band p (mirror x) :=
  PhaseBand.pi fun i => (kOrth_flip.band_comp hx).apply i.rev

theorem soft_mirror (hx : SoftZ x) : SoftZ (mirror x) :=
  let ⟨_,h⟩ := hx
  (band_mirror h).softZ

theorem band_double (ha : Band p a) : Band p (double a) := by
  refine PhaseBand.pi ?_
  intro i
  fin_cases i
  · exact ha.const_smul (K.sqrt 2)⁻¹
  · exact (kOrth_flip.band_comp ha).const_smul (K.sqrt 2)⁻¹

theorem soft_double (ha : SoftZ a) : SoftZ (double a) :=
  let ⟨_,h⟩ := ha
  (band_double h).softZ

theorem arc_double {a : K → WallOsc} (ha : Arc a) : Arc (fun t => double (a t)) := by
  intro z i
  fin_cases i
  · exact (Arc.const (K.sqrt 2)⁻¹).smul (ha z)
  · exact (Arc.const (K.sqrt 2)⁻¹).smul (ha (KSpin.flip z))

theorem lifts_double {X R : Type} [Reps X R] {s : Set X} {a : X → WallOsc}
    (ha : LiftPacket a s) : LiftPacket (fun t => double (a t)) s := by
  refine LiftsOn.pi ?_
  intro i
  fin_cases i
  · exact (LiftsOn.const (K.sqrt 2)⁻¹).smul ha
  · exact (LiftsOn.const (K.sqrt 2)⁻¹).smul (ha.comp
      (LiftsOn.id.fst.pair (LiftsOn.id.snd.linear kOrth_flip.linear.mk')) (fun _ => id))

section
variable [IntegrationTheory] [LinChangeTheory]

theorem kip2_mirror (hx : SoftZ x) (hy : SoftZ y) :
    kip2 (mirror x) (mirror y) = kip2 x y := by
  rw [← kOrth_flip.kip2_comp hx hy, kip2_pi, kip2_pi,
    Fin.sum_univ_two, Fin.sum_univ_two]
  exact add_comm ..

theorem kip2_double (ha : SoftZ a) (hb : SoftZ b) :
    kip2 (double a) (double b) = kip2 a b := by
  rw [kip2_pi, Fin.sum_univ_two]
  let c := (K.sqrt 2)⁻¹
  change kip2 (c • a) (c • b) + kip2 (c • (a ∘ KSpin.flip)) (c • (b ∘ KSpin.flip)) = _
  simp only [kip2_real_left, kip2_real_right]
  rw [kOrth_flip.kip2_comp ha hb, smul_smul, ← sq,
    inv_pow, K.sq_sqrt zero_le_two, ← add_smul]
  norm_num

theorem knorm2_mirror (hx : SoftZ x) : knorm2 (mirror x) = knorm2 x := by
  rw [knorm2, knorm2, ← kip2_re, ← kip2_re, kip2_mirror hx hx]

theorem knorm2_double (ha : SoftZ a) : knorm2 (double a) = knorm2 a := by
  rw [knorm2, knorm2, ← kip2_re, ← kip2_re, kip2_double ha ha]

end

theorem price_double (ha : Price p a) : Price p (double a) := by
  have h : 1 ≤ K.sqrt 2 := by
    rw [← sq_le_sq₀ zero_le_one (K.sqrt_nonneg _), K.sq_sqrt zero_le_two]
    norm_num
  have pc := Price.one.of_le
    (inv_nonneg.mpr (K.sqrt_nonneg _)) (inv_le_one_of_one_le₀ h)
  intro z i
  rw [double_apply, ← zero_add p]
  apply pc.smul
  split <;> exact ha _

variable [InstallTheory] {u : K}

theorem band_pre {U : ℝ} (hp : 0 ≤ p) (hx : Band p x)
    (q : K) (hu : 0 < u) (eu : ExactPrice U u) :
    Band (p + |U|/2) (pre q u x) :=
  PhaseBand.pi fun i => (install q hu).pre_band hp eu (hx.apply i)

theorem soft_pre (hx : SoftZ x) (q : K) (hu : 0 < u) : SoftZ (pre q u x) :=
  SoftZ.pi fun i => (install q hu).pre.soft (hx.apply i)

theorem kip2_pre (hx : SoftZ x) (hy : SoftZ y) (q : K) (hu : 0 < u) :
    kip2 (pre q u x) (pre q u y) = kip2 x y := by
  rw [kip2_pi, kip2_pi]
  exact Finset.sum_congr rfl fun i _ => (install q hu).pre.kip (hx.apply i) (hy.apply i)

theorem knorm2_pre (hx : SoftZ x) (q : K) (hu : 0 < u) :
    knorm2 (pre q u x) = knorm2 x := by
  rw [knorm2, knorm2, ← kip2_re, ← kip2_re, kip2_pre hx hx q hu]

theorem pre_lin (q : K) (hu : 0 < u) : CLinOn SoftZ (pre q u) where
  zero := by
    funext z i
    exact congrFun (install q hu).pre.lin.zero z
  combo hx hy c d := by
    funext z i
    exact congrFun ((install q hu).pre.lin.combo (hx.apply i) (hy.apply i) c d) z

theorem double_eq_pre (ha : SoftZ a) (q : K) (hu : 0 < u) :
    double a = (K.sqrt 2)⁻¹ • pre q u (instAdj q u a) := by
  funext z i
  rw [double_apply, Pi.smul_apply, Pi.smul_apply]
  congr 1
  fin_cases i
  · exact (congrFun ((install q hu).right_inv ha) z).symm
  · exact (congrFun ((install q hu).right_inv (osc_laws.flip.soft ha)) z).symm

end

/-! ## Kernel

`koTwin` is the vector form of `koKip`. Only needed for soft
inputs; specify by test to avoid committing to its representation.
-/

/-- Vector angular kernel, with a zeroth order term parametrized by `c`. -/
def koTwin (c : K) (a : Twin) : Twin :=
  Classical.epsilon fun f => SoftZ f ∧ ∀ b, SoftZ b → kip2 b f = koKip c a b

structure KoLaws : Prop where
  -- Angular dependence; regularity at twice input band.
  lifts_raw {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) :
    Lifts (fun z : (K × K) × (K × K) => raw a b z.1.1 z.1.2 z.2.1 z.2.2)

  regular_mixShell {a b : Twin} {p : ℝ} (hp : 0 ≤ p)
      (ha : Band p a) (hb : SoftZ b) :
    RegularZ (2*p) (Function.uncurry (mixShell a b)) Set.univ
  smooth_mixShell {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) :
    SmoothZ (Function.uncurry (mixShell a b)) Set.univ
  even_mixShell {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) (θ τ : K) :
    mixShell a b (-θ) τ = mixShell a b θ τ ∧ mixShell a b θ (-τ) = mixShell a b θ τ
  price_mixShell {a b : Twin} (ha : SoftZ a) (hb : SoftZ b)
      {m n : ℝ} (pa : Price m (knorm2 a)) (pb : Price n (knorm2 b)) (θ τ : K) :
    Price (m+n) (mixShell a b θ τ)

  /-- Removable radial singularity. -/
  smooth_kernel {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) :
    SmoothZ (koOp (mixShell a b)) (Set.Icc 0 (K.pi/2))

  -- Ordered kernel.
  swap {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) (c : K) :
    koKip c (twSwap a) (twSwap b) = koKip c a b
  reflect {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) (c : K) :
    koKip c (mirRight a) (mirRight b) = koKip c a b
  hermitian {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) (c : K) :
    conj (koKip c a b) = koKip c b a
  lin_left {b : Twin} (hb : SoftZ b) (c : K) :
    CLinOn SoftZ (fun a => koKip c a b)
  anti_right {a : Twin} (ha : SoftZ a) (c : K) :
    CAntiOn SoftZ (koKip c a)

  -- Equivalent vector form
  kip {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) (c : K) :
    kip2 b (koTwin c a) = koKip c a b
  soft {a : Twin} (ha : SoftZ a) (c : K) : SoftZ (koTwin c a)
  band {a : Twin} {p : ℝ} (hp : 0 ≤ p) (ha : Band p a) (c : K) :
    Band p (koTwin c a)
  price {a : Twin} {p : ℝ} (hp : 0 ≤ p) (ha : Band p a)
      {c : K} (hc : Price 0 c) {m : ℝ} (pa : Price m a) :
    Price (m-8*p) (koTwin c a)
  lin (c : K) : CLinOn SoftZ (koTwin c)

  arc {a : K → Twin} {p : ℝ}
      (ba : ∀ t ∈ delta, Band p (a t)) (aa : Arc a) (c : K) :
    Arc (fun t => koTwin c (a t))
  lifts {X R : Type} [Reps X R] {s : Set X} {a : X → Twin} {p : ℝ}
      (ba : ∀ t ∈ s, Band p (a t)) (la : LiftPacket a s) (c : K) :
    LiftPacket (fun t => koTwin c (a t)) s

/-! ## Angle changes -/

structure BendLaws : Prop where
  regular (k : Bool) : RegularZ 0 (bend k) Set.univ
  dif (k : Bool) (x : K) :
    HasDifZ (bend k) x 1 (1 + (x / if k then 4 else 2)^2)⁻¹
  price_sub (k : Bool) {x y : K} {p : ℝ} (h : Price p (x-y)) :
    Price p (bend k x - bend k y)
  price_error (k : Bool) {x : K} {p : ℝ} (h : Price p x) :
    Price (3*p) (bend k x - x)
  zero (k : Bool) : bend k 0 = 0
  neg (k : Bool) (x : K) : bend k (-x) = -bend k x
  mono (k : Bool) : StrictMono (bend k)
  stop (k : Bool) : bend k (bendStop k) = K.pi/2
  pos (k : Bool) : 0 < bendStop k
  exact_stop (k : Bool) : ExactPrice 0 (bendStop k)
  sin_false (x : K) : K.sin (bend false x) = x / (1 + (x/2)^2)
  sin_true (x : K) : K.sin (bend true x / 2) = x/2 / (1 + (x/4)^2)
  cos_true (x : K) : K.cos (bend true x / 2) = (1 - (x/4)^2) / (1 + (x/4)^2)
  lifts_jac (k : Bool) : LiftsOn (bendJac k) (Set.Icc 0 (bendStop k))

/-- Euclidean model with bent angles (and bent radial Jacobian if k is true).
This has the form used for the asymptotic comparisons. -/
def koModel (k : Bool) (η : K) (a b : Twin) : KC :=
  ∫ᶻ s in 0..bendStop k / η, bendJac k (η*s) • haze (bent k η a b) s

structure ModelLaws : Prop where
  smooth_bent {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) (k : Bool) (η : K) :
    SmoothZ (Function.uncurry (bent k η a b)) Set.univ
  even_bent {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) (k : Bool) (η s t : K) :
    bent k η a b (-s) t = bent k η a b s t ∧ bent k η a b s (-t) = bent k η a b s t

  price_sub {a b : Twin} (ha : SoftZ a) (hb : SoftZ b)
      {m n : ℝ} (pa : Price m (knorm2 a)) (pb : Price n (knorm2 b))
      (k : Bool) {η c : K} (hη : 0 < η) {E : ℝ} (pη : Price E η) (pc : Price 0 c) :
    Price (2*E+m+n) (η^2 • koKip c a b - koModel k η a b)

  /-- Integrated axis tails (two-chart case). Uses the Price of 1/T
  and square-integrability, gaining half that Price. -/
  axis_tail {p U V : ℝ} (hp : 0 < p)
      {q r u v : K} (ha : Across p q r)
      (hu : Narrow (10^6*p) U u) (hv : Narrow (10^6*p) V v)
      {x y : Rad} (hx : RadBand p x) (hy : RadBand p y)
      {b : Twin} (hb : SoftZ b)
      {m n : ℝ}
      (pa : Price m (knorm2 (pair (pre q u x) (pre r v y))))
      (pb : Price n (knorm2 b))
      {η T : K} (hη : η = K.sqrt u * K.sqrt v) (hT : 0 < T) (leT : T ≤ 2 / η)
      {h : ℝ} (pT : Price h T⁻¹) (t : K) :
    let g := bent false η (pair (pre q u x) (pre r v y)) b
    Price (m+n+(h-100*p)/2) (∫ᶻ s in T..2/η, s⁻¹ • g s t) ∧
    Price (m+n+(h-100*p)/2) (∫ᶻ s in T..2/η, s⁻¹ • g t s)

end Mixer

class MixerTheory : Prop where
  rotation_laws [Zoom] : Mixer.RotationLaws
  ko_laws [Zoom] : Mixer.KoLaws
  bend_laws [Zoom] : Mixer.BendLaws
  model_laws [Zoom] : Mixer.ModelLaws

  regular_fog [Zoom] {G : K → K → KC} {p : ℝ}
      (hr : RegularZ p (Function.uncurry G) Set.univ)
      (he : ∀ t s, G t (-s) = G t s) :
    RegularZ p (fog G) Set.univ
  smooth_haze [Zoom] {G : K → K → KC}
      (hr : SmoothZ (Function.uncurry G) Set.univ)
      (he : ∀ t s, G (-t) s = G t s ∧ G t (-s) = G t s) :
    SmoothZ (haze G) Set.univ
  lifts_fog [Zoom] {X R : Type} [Reps X R] {s : Set X}
      {G : X → K → K → KC} {p : ℝ}
      (hr : ∀ x ∈ s, RegularZ p (Function.uncurry (G x)) Set.univ)
      (he : ∀ x ∈ s, ∀ t r, G x t (-r) = G x t r)
      (hl : LiftPacket (fun x => Function.uncurry (G x)) s) :
    LiftPacket (fun x => fog (G x)) s

export MixerTheory (rotation_laws ko_laws bend_laws model_laws regular_fog smooth_haze lifts_fog)

/-! ## Integration interchange

The following rules (not requiring the kernel theory) allow us
to interchange a radial kernel and an integral by local holomorphy
at the axis.
-/

variable [Zoom] [ArcTheory] [IntegrationTheory]

section

variable {α R : Type} [Reps α R] {μ : MeasureZ α} [μ.Local] [μ.Exhaust]

private theorem iter_integral_arc {f : α → K → KC}
    (ha : ∀ x ∈ μ.set, Arc (f x))
    (hi : ∀ t ∈ delta, IntegrableZ (fun x => f x t) μ)
    (n : ℕ) (v : Fin n → K) :
    iterZ n (fun y => ∫ᶻ x, f x y ∂μ) 0 v = ∫ᶻ x, iterZ n (f x) 0 v ∂μ := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [iterZ_succ']
    let g x t := difZ (f x) t (v (Fin.last n))
    refine (iterZ_congr ?_ n _).trans (ih (f := g) ?_ ?_ _)
    · refine Filter.eventually_of_mem
        (show delta ∈ nhdsZ 0 by rw [delta_eq_disc, mem_nhdsZ]; exact .disc ..) fun t ht => ?_
      exact (hasDifZ_integralZ_arc _ ha hi ht).difZ
    · intro x hx
      exact ((ha x hx).hol.hol_difZ_const .delta _).arc .id (fun _ h => h)
    · intro t ht
      exact integrableZ_difZ_arc _ ha hi ht

theorem iter_integral_disc {f : α → K → KC} {r : ℝ}
    (ha : ∀ x ∈ μ.set, Hol (f x) (disc r 0))
    (hi : ∀ t ∈ disc r 0, IntegrableZ (fun x => f x t) μ)
    (n : ℕ) (v : Fin n → K) :
    iterZ n (fun y => ∫ᶻ x, f x y ∂μ) 0 v = ∫ᶻ x, iterZ n (f x) 0 v ∂μ := by
  have shift (g : K → KC) :
      iterZ n (fun y => g (0 + y • mon r)) 0 (fun i => v i / mon r) = iterZ n g 0 v := by
    rw [iterZ_change (P := fun y : K => 0 + y • mon r) (w := v), zero_smul, add_zero]
    intro i x t
    simp only [smul_eq_mul, zero_add, add_mul, mul_assoc, div_mul_cancel₀ _ (mon_pos r).ne']
  simp_rw [← shift]
  exact iter_integral_arc (fun x hx => (ha x hx).line (.mon r))
    (fun _ ht => hi _ (mapsTo_line_disc _ (.mon r) ht)) _ _

theorem fog_integral {f : α → K → K → KC} {r : ℝ} {t : K}
    (ha : ∀ x ∈ μ.set, Hol (f x t) (disc r 0))
    (hi : ∀ s ∈ disc r 0, IntegrableZ (fun x => f x t s) μ) :
    fog (fun t s => ∫ᶻ x, f x t s ∂μ) t = ∫ᶻ x, fog (f x) t ∂μ := by
  simp only [fog, iter_integral_disc ha hi, integralZ_smul, integralZ_sub]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
