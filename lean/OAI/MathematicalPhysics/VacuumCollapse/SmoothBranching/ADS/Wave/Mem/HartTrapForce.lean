module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapQuad

/-!
# Force estimates

ADS, membrane. Bounds on the force kernel of the Hartree interaction, all
at a **single angle**. The integrated estimates are downstream.

We give:

* **Point comparison** (important for a relatively *broad receiver*).
  Replacing the source by a point mass, with control also on derivatives
  in both widths. Optionally correcting too for the dipole moment, one
  gets superlinear error. In these estimates the factors `qSize` involving
  a single state will cost just its L² norm after integrating in angle.
* **Narrow receiver bounds**. Subtract a scalar from the potential (center
  it); for reflection-even density this gains two powers of the width ratio
  in estimates allowing two extra moments. There's a matching pinning lower
  bound under radiality and a mass condition. We also allow higher-order
  subtractions.
* **Coarser estimates** as needed for modulated profiles. Fixed Sobolev
  regularity for the perturbation of trap when log growth is matched, or
  even when taking a width derivative. And the gain of one order on a rough
  source interacting with a smoother receiver (an exchange term).

Notation for the trap follows the menu: `s` target width and `t` source width;
input `u` and source density matrix with ket `w` and bra `v`. Hence the charge,
or total mass, generating the potential is `kip2 v w`.

Here and below `sob j` denotes oscillator Sobolev norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

open Ultra

section
variable [Zoom]

/-! ## Point comparison -/

/-- L² norm plus L⁴ norm in rotated quadrature. -/
def qSize (θ : K) (u : Y → KC) : K :=
  knorm2 u + K.sqrt (K.sqrt (∫ᶻ y, (qRot (-θ) u y).abs ^ 4))

/-- Testing point-source potential `log |y|`. -/
def qTest (θ : K) (u z : Y → KC) : KC := logPair (qCross θ u z)

/-- Test against its gradient. -/
def qDip (θ : K) (i : Fin 2) (u z : Y → KC) : KC :=
  gradPair (yAxis i) (qCross θ u z)

/-- Dipole moment of the source, before scaling by width. -/
def qMoment (θ : K) (i : Fin 2) (w v : Y → KC) : KC :=
  ∫ᶻ y, y i • qCross θ w v y

/-- Cost of point approximation: `log (1 + |r|^0.75)` at
relative source width `r`. -/
def qFee (r : K) : K := K.log (1 + K.sqrt (K.sqrt (|r| ^ 3)))

/-- Cost of point-plus-dipole approximation: `|r|^1.125`. -/
def qDipFee (r : K) : K := |r| * K.sqrt (K.sqrt (K.sqrt |r|))

/-- Point approximation discrepancy in a matrix element;
or a mixed width derivative thereof (`d` should have no angle derivatives). -/
def qError (d : List TrapD) (s t θ : K) (w v u z : Y → KC) : KC :=
  kip2 z (logTrapβ d s t θ w v u) -
  kip2 v w * (if d = [] then qTest θ u z + K.log s • kip2 z u else
    if d = [.s] then kip2 z u else 0)

/-! ## Potentials as fields -/

/-- Analyticity on a field resolution. -/
structure QField (p : ℝ) (V : Y → KC) : Prop where
  lifts : Lifts V
  hol (y) : Hol V (disc p y)

/-- Operator associated to a quadrature and potential field. -/
def qAct (θ : K) (V u : Y → KC) : Y → KC :=
  qRot θ (V * qRot (-θ) u)

/-- Field gradient component. -/
def qGrad (i : Fin 2) (V : Y → KC) : Y → KC :=
  fun y => difZ V y (yAxis i)

/-- Field Taylor sum of orders less than k. -/
def qTaylor (k : ℕ) (V : Y → KC) : Y → KC :=
  fun y => ∑ n ∈ Finset.range k, (n.factorial : K)⁻¹ • iterZ n V 0 (fun _ => y)

/-- Field bounds to order j, with weight k and rate B. -/
def QFieldBound (j k : ℕ) (B : K) (V : Y → KC) : Prop :=
  ∀ l : ℕ, l ≤ j → ∀ x z,
    (iterZ l V x z).abs ≲ₖ B * (1 + knorm x) ^ k * ∏ i, knorm (z i)

/-- Trap potential centered to vanish at the quadrature origin. -/
def qCPot (s t θ : K) (w v : Y → KC) : Y → KC :=
  fun y => qPot s t θ w v y - qPot s t θ w v 0

/-- Reference pinning potential at relative receiver width r:
`(1/2) log (1 + |r y|²)`. -/
def qPin (r : K) (y : Y) : K := regLog 1 (r • y)

/-- Field value at the origin and width derivatives thereof. Here and below
we use only words d with no angle derivatives. -/
def qAt (d : List TrapD) (t θ : K) (w v : Y → KC) : KC :=
  if d = [] then qTest θ w v + K.log t • kip2 v w
  else if d = [.t] then kip2 v w else 0

/-- Centered trap and width derivatives thereof. -/
def qCenterβ (d : List TrapD) (s t θ : K) (w v u : Y → KC) : Y → KC :=
  logTrapβ d s t θ w v u - qAt d t θ w v • u

/-- Matching parity of two states. Sufficient for even quadrature density. -/
def QTwin (w v : Y → KC) : Prop :=
  ∃ c : K, c ^ 2 = 1 ∧ (∀ y, w (-y) = c • w y) ∧ (∀ y, v (-y) = c • v y)

/-! ## Identities -/

theorem knorm2_le_qSize (θ : K) (u : Y → KC) :
    knorm2 u ≤ qSize θ u := le_add_of_nonneg_right (K.sqrt_nonneg _)

theorem qSize_nonneg (θ : K) (u : Y → KC) : 0 ≤ qSize θ u :=
  (knorm2_nonneg u).trans (knorm2_le_qSize ..)

theorem qDipFee_nonneg (r : K) : 0 ≤ qDipFee r :=
  mul_nonneg (abs_nonneg _) (K.sqrt_nonneg _)

theorem logTrap_qAct (s t θ : K) (w v u : Y → KC) :
    logTrap s t θ w v u = qAct θ (qPot s t θ w v) u := rfl

def qActLinear (θ : K) : (Y → KC) →ₗ[KC] (Y → KC) →ₗ[KC] (Y → KC) :=
  .mk₂ KC (qAct θ)
    (by intros; simp only [qAct, add_mul, qRot_add_state])
    (by intros; simp only [qAct, smul_mul_assoc, qRot_smul])
    (by intros; simp only [qAct, mul_add, qRot_add_state])
    (by intros; simp only [qAct, mul_smul_comm, qRot_smul])

@[simp] theorem qActLinear_apply (θ : K) (V u : Y → KC) :
    qActLinear θ V u = qAct θ V u := rfl

def qCrossLinear (θ : K) : (Y → KC) →ₗ[K] (Y → KC) →ₗ[K] (Y → KC) :=
  let R := (qRotLinear (-θ)).restrictScalars K
  let C := (starLinearEquiv K (A := Y → KC)).toLinearMap
  ((LinearMap.mul K _).flip.comp R).compl₂ (C.comp R)

@[simp] theorem qCrossLinear_apply (θ : K) (w v : Y → KC) :
    qCrossLinear θ w v = qCross θ w v := rfl

def qPotLinear (s t θ : K) : (Y → KC) →ₗ[K] (Y → KC) →ₗ[K] (Y → KC) :=
  (qCrossLinear θ).compr₂
    ((LinearMap.pi (fun y => LinearMap.proj (s • y))).comp
      ((logScaledLinear t).restrictScalars K))

@[simp] theorem qPotLinear_apply (s t θ : K) (w v : Y → KC) :
    qPotLinear s t θ w v = qPot s t θ w v := rfl

def qCPotLinear (s t θ : K) : (Y → KC) →ₗ[K] (Y → KC) →ₗ[K] (Y → KC) :=
  (qPotLinear s t θ).compr₂ ((LinearMap.id : (Y → KC) →ₗ[K] (Y → KC)) -
    LinearMap.const.comp (LinearMap.proj 0))

@[simp] theorem qCPotLinear_apply (s t θ : K) (w v : Y → KC) :
    qCPotLinear s t θ w v = qCPot s t θ w v := rfl

def qTestLinear (θ : K) : (Y → KC) →ₗ[K] (Y → KC) →ₗ[K] KC :=
  (qCrossLinear θ).compr₂ logPairLinear

@[simp] theorem qTestLinear_apply (θ : K) (w v : Y → KC) :
    qTestLinear θ w v = qTest θ w v := rfl

def qAtLinear (d : List TrapD) (t θ : K) : (Y → KC) →ₗ[K] (Y → KC) →ₗ[K] KC :=
  if d = [] then qTestLinear θ + K.log t • kip2Linear.flip
  else if d = [.t] then kip2Linear.flip else 0

@[simp] theorem qAtLinear_apply (d : List TrapD) (t θ : K) (w v : Y → KC) :
    qAtLinear d t θ w v = qAt d t θ w v := by
  unfold qAtLinear qAt
  split_ifs <;> rfl

def qCenterβLinear (d : List TrapD) (s t θ : K) :
    (Y → KC) →ₗ[K] (Y → KC) →ₗ[K] (Y → KC) →ₗ[K] (Y → KC) :=
  let qsmul : KC →ₗ[K] (Y → KC) →ₗ[K] (Y → KC) :=
    .mk₂ K (fun (c : KC) (u : Y → KC) => c • u)
      add_smul smul_assoc smul_add (fun a c => smul_comm c a)
  logTrapβLinear d s t θ + (-1 : K) • (qAtLinear d t θ).compr₂ qsmul

@[simp] theorem qCenterβLinear_apply (d : List TrapD) (s t θ : K) (w v u : Y → KC) :
    qCenterβLinear d s t θ w v u = qCenterβ d s t θ w v u := by
  rw [qCenterβ, ← qAtLinear_apply]
  exact (congrArg (logTrapβ d s t θ w v u + ·)
    (neg_one_smul K ((qAtLinear d t θ w v) • u))).trans (sub_eq_add_neg ..).symm

namespace QField

variable {p q : ℝ} {V W : Y → KC}

theorem mono (h : QField p V) (h' : p ≤ q) : QField q V :=
  ⟨h.lifts, fun _ => (h.hol _).mono (disc_anti h')⟩

theorem const (c : KC) : QField p (fun _ => c) :=
  ⟨.const c, fun _ => .const c⟩

theorem add (h : QField p V) (h' : QField p W) : QField p (V + W) :=
  ⟨h.lifts.add h'.lifts, fun _ => (h.hol _).add (h'.hol _)⟩

theorem sub (h : QField p V) (h' : QField p W) : QField p (V - W) :=
  ⟨h.lifts.sub h'.lifts, fun _ => (h.hol _).sub (h'.hol _)⟩

theorem mul (h : QField p V) (h' : QField p W) : QField p (V * W) :=
  ⟨h.lifts.mul h'.lifts, fun _ => (h.hol _).mul (h'.hol _)⟩

theorem csmul (h : QField p V) (c : KC) : QField p (c • V) :=
  (const c).mul h

theorem smul (h : QField p V) (c : K) : QField p (c • V) :=
  ⟨.smul (.const c) h.lifts, fun _ => .smul (.const c) (h.hol _)⟩

theorem band_mul {u : Y → KC} (h : QField p V) (hu : Band p u) : Band p (V * u) :=
  ⟨h.lifts.mul hu.lifts, fun _ hx => hu.support _ (right_ne_zero_of_mul hx),
    fun _ => (h.hol _).mul (hu.hol _)⟩

theorem soft_mul {u : Y → KC} (h : QField p V) (hu : SoftZ u) : SoftZ (V * u) :=
  let ⟨q, hu⟩ := hu
  ((h.mono (le_max_left p q)).band_mul (hu.mono (le_max_right ..) (le_max_right ..))).softZ

end QField
end

local macro "∀soft2 " w:ident v:ident s:ident t:ident ", " b:term : term =>
  `(∀ [Zoom] {$w $v : Y → KC} {$s $t : K},
    SoftZ $w → SoftZ $v → $s ≠ 0 → $t ≠ 0 → $b)

local macro "∀soft3 " w:ident v:ident u:ident s:ident t:ident ", " b:term : term =>
  `(∀ [Zoom] {$w $v $u : Y → KC} {$s $t : K},
    SoftZ $w → SoftZ $v → SoftZ $u → $s ≠ 0 → $t ≠ 0 → $b)

local macro "∀soft4 " w:ident v:ident u:ident z:ident s:ident t:ident ", " b:term : term =>
  `(∀ [Zoom] {$w $v $u $z : Y → KC} {$s $t : K},
    SoftZ $w → SoftZ $v → SoftZ $u → SoftZ $z → $s ≠ 0 → $t ≠ 0 → $b)

class ForceTheory : Prop where
  /- Point tests and charges -/
  lifts_qSize : ∀ [Zoom] {u : Y → KC}, SoftZ u → Lifts (fun θ => qSize θ u)

  soft_qCross : ∀ [Zoom] {w v : Y → KC}, SoftZ w → SoftZ v → ∀ θ, SoftZ (qCross θ w v)

  twin_qCross : ∀ [Zoom] {w v : Y → KC}, SoftZ w → SoftZ v → QTwin w v → ∀ θ y,
    qCross θ w v (-y) = qCross θ w v y

  integralZ_qCross : ∀ [Zoom] {w v : Y → KC}, SoftZ w → SoftZ v → ∀ θ,
    (∫ᶻ y, qCross θ w v y) = kip2 v w

  liftsOn_qTest : ∀ [Zoom] {α R : Type} [Reps α R] {S : Set α}
    {w v : α → Y → KC} {θ : α → K} {p : ℝ},
    LiftsOn (Function.uncurry w) (S ×ˢ Set.univ) →
    LiftsOn (Function.uncurry v) (S ×ˢ Set.univ) →
    (∀ x ∈ S, Band p (w x)) → (∀ x ∈ S, Band p (v x)) → LiftsOn θ S →
    LiftsOn (fun x => qTest (θ x) (w x) (v x)) S

  lifts_qMoment : ∀ [Zoom] {w v : Y → KC}, SoftZ w → SoftZ v →
    ∀ i, Lifts (fun θ => qMoment θ i w v)

  lifts_qDip : ∀ [Zoom] {w v : Y → KC}, SoftZ w → SoftZ v →
    ∀ i, Lifts (fun θ => qDip θ i w v)

  arc_qTest : ∀ [Zoom] {w v : K → Y → KC} {θ : K → K} {p : ℝ},
    Arc w → Arc v → Arc θ →
    (∀ x ∈ delta, Band p (w x)) → (∀ x ∈ delta, Band p (v x)) →
    0 ≤ p → (∀ x ∈ delta, High (2 * p) (θ x - θ 0)) →
    Arc (fun x => qTest (θ x) (w x) (v x))

  abs_qTest : ∀ [Zoom] {u z : Y → KC}, SoftZ u → SoftZ z → ∀ θ,
    (qTest θ u z).abs ≲ₖ sob 2 u * knorm2 z

  abs_qDip : ∀ [Zoom] {u z : Y → KC}, SoftZ u → SoftZ z → ∀ θ i,
    (qDip θ i u z).abs ≲ₖ sob 2 u * qSize θ z

  abs_qMoment : ∀ [Zoom] {w v : Y → KC}, SoftZ w → SoftZ v → ∀ θ i,
    (qMoment θ i w v).abs ≲ₖ sob 1 w * knorm2 v

  qMoment_zero : ∀ [Zoom] {w v : Y → KC}, SoftZ w → SoftZ v → QTwin w v → ∀ θ i,
    qMoment θ i w v = 0

  /- Point approximation at one angle -/
  qFee_nonneg : ∀ [Zoom] (r : K), 0 ≤ qFee r

  qFee_sqrt : ∀ [Zoom] (r : K), qFee r ≲ₖ K.sqrt |r|

  qFee_log : ∀ [Zoom] (r : K), qFee r ≲ₖ 1 + |K.log r|

  abs_qError : ∀soft4 w v u z s t, ∀ {d : List TrapD}, .angle ∉ d →
    ∀ j k : ℕ, 1 ≤ max j k → ∀ θ,
    (qError d s t θ w v u z).abs ≲ₖ qFee (t / s) *
      sob (j + 2 * d.length) w * sob (k + 2 * d.length) v * qSize θ u * qSize θ z

  abs_qError_smooth : ∀soft4 w v u z s t, ∀ {d : List TrapD}, .angle ∉ d →
    ∀ j k : ℕ, 1 ≤ max j k → ∀ θ,
    (qError d s t θ w v u z).abs ≲ₖ qFee (t / s) *
      sob (j + 2 * d.length) w * sob (k + 2 * d.length) v * sob 2 u * knorm2 z

  abs_qError_dip : ∀soft4 w v u z s t, ∀ j k : ℕ, 2 ≤ max j k → ∀ θ,
    (qError [] s t θ w v u z +
      (t / s) • ∑ i, qDip θ i u z * qMoment θ i w v).abs ≲ₖ
    qDipFee (t / s) * sob j w * sob k v * sob 2 u * qSize θ z

  abs_qError_twin : ∀soft4 w v u z s t, QTwin w v →
    ∀ {d : List TrapD}, .angle ∉ d →
    ∀ j k : ℕ, 2 ≤ max j k → ∀ θ,
    (qError d s t θ w v u z).abs ≲ₖ qDipFee (t / s) *
      sob (j + 2 * d.length) w * sob (k + 2 * d.length) v * sob 2 u * qSize θ z

  /- Potential laws -/
  field_qPot : ∀ [Zoom] {w v : Y → KC} {s t : K} {p q : ℝ},
    Band p w → Band p v → 0 ≤ p → t ≠ 0 → Price (p - q) (s / t) →
    ∀ θ, QField q (qPot s t θ w v)

  liftsOn_qPot : ∀ [Zoom] {α R : Type} [Reps α R] {S : Set α}
    {w v : α → Y → KC} {s t θ : α → K} {p : ℝ},
    LiftsOn (Function.uncurry w) (S ×ˢ Set.univ) →
    LiftsOn (Function.uncurry v) (S ×ˢ Set.univ) →
    (∀ x ∈ S, Band p (w x)) → (∀ x ∈ S, Band p (v x)) →
    LiftsOn s S → LiftsOn t S → LiftsOn θ S → (∀ x ∈ S, t x ≠ 0) →
    LiftsOn (Function.uncurry (fun x => qPot (s x) (t x) (θ x) (w x) (v x))) (S ×ˢ Set.univ)

  qPot_eq : ∀soft2 w v s t, ∀ θ y,
    qPot s t θ w v y =
      logPotential (qCross θ w v) ((s / t) • y) + K.log t • kip2 v w

  qPot_zero : ∀soft2 w v s t, ∀ θ, qPot s t θ w v 0 = qAt [] t θ w v

  qPot_orth : ∀soft2 w v s t, ∀ {e : Y → Y}, KOrth e → ∀ θ,
    qPot s t θ (w ∘ e) (v ∘ e) = qPot s t θ w v ∘ e

  twin_qPot : ∀soft2 w v s t, QTwin w v → ∀ θ y,
    qPot s t θ w v (-y) = qPot s t θ w v y

  conj_qPot : ∀soft2 w v s t, ∀ θ y,
    conj (qPot s t θ w v y) = qPot s t θ v w y

  qPot_mul_t : ∀soft2 w v s t, ∀ {c : K}, c ≠ 0 → ∀ θ,
    qPot s (c * t) θ w v =
    qPot s t θ (qRot θ (qDil c (qRot (-θ) w))) (qRot θ (qDil c (qRot (-θ) v)))

  qPot_mul : ∀soft2 w v s t, ∀ {c : K}, c ≠ 0 → ∀ θ y,
    qPot (c * s) (c * t) θ w v y = qPot s t θ w v y + K.log c • kip2 v w

  /- Multiplier calculus -/
  band_qAct : ∀ [Zoom] {V u : Y → KC} {p : ℝ}, QField p V → Band p u → 0 ≤ p →
    ∀ θ, Band p (qAct θ V u)

  soft_qAct : ∀ [Zoom] {V u : Y → KC} {p : ℝ}, QField p V → SoftZ u →
    ∀ θ, SoftZ (qAct θ V u)

  liftsOn_qAct : ∀ [Zoom] {α R : Type} [Reps α R] {S : Set α}
    {V u : α → Y → KC} {θ : α → K} {p q : ℝ},
    LiftsOn (Function.uncurry V) (S ×ˢ Set.univ) →
    LiftsOn (Function.uncurry u) (S ×ˢ Set.univ) →
    (∀ x ∈ S, QField p (V x)) → (∀ x ∈ S, Band q (u x)) →
    LiftsOn θ S →
    LiftsOn (Function.uncurry (fun x => qAct (θ x) (V x) (u x))) (S ×ˢ Set.univ)

  field_qGrad : ∀ [Zoom] {V : Y → KC} {p : ℝ}, QField p V →
    ∀ i, QField p (qGrad i V)

  field_qTaylor : ∀ [Zoom] {V : Y → KC} {p : ℝ}, QField p V →
    ∀ q k, QField q (qTaylor k V)

  qGrad_qTaylor : ∀ [Zoom] {V : Y → KC} {p : ℝ}, QField p V →
    ∀ i k, qGrad i (qTaylor (k + 1) V) = qTaylor k (qGrad i V)

  qAct_const : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ θ c,
    qAct θ (fun _ => c) u = c • u

  kip2_qAct : ∀ [Zoom] {V u z : Y → KC} {p : ℝ}, QField p V → SoftZ u → SoftZ z →
    ∀ θ, kip2 z (qAct θ V u) = ∫ᶻ y, qCross θ u z y * V y

  kAnnih_qAct : ∀ [Zoom] {V u : Y → KC} {p : ℝ}, QField p V → SoftZ u →
    ∀ θ i, kAnnih 1 i (qAct θ V u) =
      qAct θ V (kAnnih 1 i u) + (KC.phase (-θ) / K.sqrt 2) • qAct θ (qGrad i V) u

  sob_field_mul : ∀ [Zoom] {V u : Y → KC} {p : ℝ} {j k : ℕ} {B : K},
    QField p V → SoftZ u → QFieldBound j k B V →
    sob j (V * u) ≲ₖ B * sob (j + k) u

  sob_qAct : ∀ [Zoom] {V u : Y → KC} {p : ℝ} {j k : ℕ} {B : K},
    QField p V → SoftZ u → QFieldBound j k B V →
    ∀ θ, sob j (qAct θ V u) ≲ₖ B * sob (j + k) u

  /- Centering -/
  qCenterβ_nil : ∀soft3 w v u s t, ∀ θ,
    qCenterβ [] s t θ w v u = qAct θ (qCPot s t θ w v) u

  qCenterβ_s : ∀soft3 w v u s t, ∀ {d : List TrapD}, .angle ∉ d → ∀ θ,
    qCenterβ (.s :: d) s t θ w v u = -qCenterβ (.t :: d) s t θ w v u

  qCenterβ_t : ∀soft3 w v u s t, ∀ {d : List TrapD}, .angle ∉ d → ∀ θ,
    qCenterβ (.t :: d) s t θ w v u =
      qCenterβ d s t θ (qRot θ (qDilGen (qRot (-θ) w))) v u +
      qCenterβ d s t θ w (qRot θ (qDilGen (qRot (-θ) v))) u

  qRot_qCenterβ : ∀soft3 w v u s t, ∀ d θ h,
    qRot h (qCenterβ d s t θ w v u) =
      qCenterβ d s t (θ + h) (qRot h w) (qRot h v) (qRot h u)

  arc_qCenterβ : ∀ [Zoom] {s t θ : K → K} {w v u : K → Y → KC} {p q : ℝ},
    Arc w → Arc v → Arc u → Arc s → Arc t → Arc θ →
    (∀ x ∈ delta, Band p (w x)) → (∀ x ∈ delta, Band p (v x)) →
    (∀ x ∈ delta, Band q (u x)) → 0 ≤ p → 0 ≤ q → Price (p - q) (s 0 / t 0) →
    (∀ x ∈ delta, High (2 * p) (s x / s 0 - 1)) →
    (∀ x ∈ delta, High (2 * p) (t x / t 0 - 1)) →
    (∀ x ∈ delta, High (2 * max p q) (θ x - θ 0)) →
    ∀ d, Arc (fun x => qCenterβ d (s x) (t x) (θ x) (w x) (v x) (u x))

  hasDifZ_qCenterβ_arc : ∀ [Zoom] {s t θ : K → K} {w v u : K → Y → KC} {x : K},
    Arc w → Arc v → Arc u → Arc s → Arc t → Arc θ →
    (∀ r ∈ delta, SoftZ (w r)) → (∀ r ∈ delta, SoftZ (v r)) →
    (∀ r ∈ delta, SoftZ (u r)) → x ∈ delta → s x ≠ 0 → t x ≠ 0 →
    ∀ {d : List TrapD}, .angle ∉ d → ∀ c,
    let F := fun e => qCenterβ e (s x) (t x) (θ x)
    let rot := fun z => difZ z x c - difZ θ x c • qRotGen (z x)
    HasDifZ (fun r => qCenterβ d (s r) (t r) (θ r) (w r) (v r) (u r)) x c
      (F d (rot w) (v x) (u x) +
       F d (w x) (rot v) (u x) +
       F d (w x) (v x) (rot u) +
       (difZ s x c / s x) • F (.s :: d) (w x) (v x) (u x) +
       (difZ t x c / t x) • F (.t :: d) (w x) (v x) (u x) +
       difZ θ x c • qRotGen (F d (w x) (v x) (u x)))

  /- Estimates for a narrow receiver -/
  qPin_nonneg : ∀ [Zoom] (r : K) (y : Y), 0 ≤ qPin r y

  qPin_le : ∀ [Zoom] (r : K) (y : Y), qPin r y ≤ (r * knorm y) ^ 2

  qPin_lower : ∀ [Zoom] {r : K}, |r| ≤ 1 → ∀ y,
    r ^ 2 * qPin 1 y ≤ qPin r y

  qCPot_upper : ∀soft2 w v s t, QTwin w v → ∀ θ y,
    (qCPot s t θ w v y).abs ≲ₖ qPin (s / t) y * sob 4 w * sob 4 v

  dif_qCPot_upper : ∀soft2 w v s t, QTwin w v → ∀ θ y z,
    (difZ (qCPot s t θ w v) y z).abs ≲ₖ
    |s / t| * K.sqrt (qPin (s / t) y) * sob 4 w * sob 4 v * knorm z

  iter_qPot : ∀soft2 w v s t, ∀ θ (l : ℕ), 1 ≤ l → ∀ y z,
    (iterZ l (qPot s t θ w v) y z).abs ≲ₖ
    |s / t| ^ l * sob (max l 4) w * sob (max l 4) v * ∏ i, knorm (z i)

  qCPot_lower : ∀ [Zoom] {w : Y → KC} {s t θ : K}, SoftZ w → s ≠ 0 → t ≠ 0 →
    (∀ y z, knorm y = knorm z → qCross θ w w y = qCross θ w w z) →
    sob 4 w ≲ₖ 1 → 1 ≲ₖ (qRot (-θ) w 0).abs →
    ∀ y, 0 ≤ (qCPot s t θ w w y).re ∧ qPin (s / t) y ≲ₖ (qCPot s t θ w w y).re

  fieldBound_qCPot : ∀soft2 w v s t, QTwin w v → |s / t| ≤ 1 → ∀ θ j,
    QFieldBound j 2 ((s / t) ^ 2 * sob (max j 4) w * sob (max j 4) v)
      (qCPot s t θ w v)

  fieldBound_qPot_tail : ∀soft2 w v s t, |s / t| ≤ 1 →
    ∀ k : ℕ, 1 ≤ k → ∀ θ j,
    QFieldBound j k (|s / t| ^ k * sob (max (max j k) 4) w * sob (max (max j k) 4) v)
      (qPot s t θ w v - qTaylor k (qPot s t θ w v))

  sob_qCenterβ : ∀soft3 w v u s t, QTwin w v → |s / t| ≤ 1 →
    ∀ {d : List TrapD}, .angle ∉ d → ∀ θ j,
    sob j (qCenterβ d s t θ w v u) ≲ₖ
      (s / t) ^ 2 * sob (max j 4 + 2 * d.length) w * sob (max j 4 + 2 * d.length) v *
        sob (j + 2) u

  /- Coarser estimates -/
  fieldBound_qPot : ∀soft2 w v s t, ∀ θ j,
    QFieldBound j 1 ((1 + |s / t|) ^ j *
      (1 + |K.log s| + |K.log t|) * sob (max j 4) w * sob (max j 4) v)
      (qPot s t θ w v)

  fieldBound_qPot_ref : ∀soft2 w v s t, ∀ {a : Y → KC}, SoftZ a → kip2 a a = 1 →
    ∀ θ j,
    QFieldBound j 0
      ((1 + |s / t|) ^ j * (1 + |K.log (s / t)| + sob (max j 4) a ^ 2) *
        sob (max j 4) w * sob (max j 4) v)
      (fun y => qPot s t θ w v y -
        kip2 v w * (K.log t + qPot 1 1 θ a a y : KC))

  sob_logTrap_width : ∀soft3 w v u s t, ∀ (i : TrapD), i ≠ .angle →
    ∀ j a b c : ℕ, j ≤ a → j ≤ b → j ≤ c →
    j + 8 ≤ a + b → j + 8 ≤ b + c → j + 8 ≤ c + a → ∀ θ,
    sob j (logTrapβ [i] s t θ w v u) ≲ₖ
      (1 + |s / t|) ^ j * (1 + |K.log (s / t)|) * (1 + |t / s|) * sob a w * sob b v * sob c u

  sob_logTrap_gain : ∀soft3 w v u s t,
    ∀ j a b : ℕ, j ≤ a → j ≤ b → j + 8 ≤ a + b → ∀ θ,
    sob (j + 1) (logTrap s t θ w v u) ≲ₖ
      (1 + |s / t|) ^ j * (1 + |K.log s| + |K.log t|) *
        sob a w * sob b v * sob (j + 8) u

export ForceTheory (
  lifts_qSize soft_qCross twin_qCross integralZ_qCross liftsOn_qTest lifts_qMoment lifts_qDip
  arc_qTest abs_qTest abs_qDip abs_qMoment qMoment_zero qFee_nonneg qFee_sqrt qFee_log abs_qError
  abs_qError_smooth abs_qError_dip abs_qError_twin field_qPot liftsOn_qPot qPot_eq qPot_zero
  qPot_orth twin_qPot conj_qPot qPot_mul_t qPot_mul band_qAct soft_qAct liftsOn_qAct field_qGrad
  field_qTaylor qGrad_qTaylor qAct_const kip2_qAct kAnnih_qAct sob_field_mul sob_qAct qCenterβ_nil
  qCenterβ_s qCenterβ_t qRot_qCenterβ arc_qCenterβ hasDifZ_qCenterβ_arc qPin_nonneg qPin_le
  qPin_lower qCPot_upper dif_qCPot_upper iter_qPot qCPot_lower fieldBound_qCPot
  fieldBound_qPot_tail sob_qCenterβ fieldBound_qPot fieldBound_qPot_ref sob_logTrap_width
  sob_logTrap_gain)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
