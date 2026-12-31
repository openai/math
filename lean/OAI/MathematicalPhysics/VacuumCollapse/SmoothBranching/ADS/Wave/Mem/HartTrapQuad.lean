module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapSob

/-!
# Quadratures and traps

ADS, membrane calculations. Basic interface for the quadratures and
Hartree trap kernels in the menu. See also the estimates layer, where one
needs finer control as width ratios become large or small.

Here we specify

* dilation `qDil` and oscillator rotation `qRot` (the latter benefits from
  the more general unitary-rotation theory in Pack);
* quadrature density `qDens`, its covariance, estimates and pushforward
  characterization;
* `logTrap` and its derivatives `logTrapβ`. These are the operators for a
  *single* angle, before averaging in longitude. We give pricing,
  regularity and symmetry laws, including precise bandwidth on both
  spatial and parameter dependence. At mismatched resolutions the
  ratio `s/t` of target to source widths governs how bandwidth of the source
  feeds into the target.

The regimes include soft states in general, bandlimits, and low-frequency
states with haze bounds (i.e., subpower losses with respect to
`K.logSize`; see LowTame).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

open Ultra

/-! ## Trap derivatives -/

/-- Trap derivative directions in normalized scales and angle. -/
inductive TrapD where
  | s | t | angle
deriving DecidableEq

/-- Exchange target / source. -/
@[simp] def TrapD.swap : TrapD → TrapD
  | .s => .t
  | .t => .s
  | .angle => .angle

section
variable [Zoom]

/-- Vector field in coordinates `(s,t,θ)` = target scale, source scale, angle. -/
def TrapD.field (i : TrapD) (s t : K) : K × K × K := match i with
  | .s => (s, 0, 0)
  | .t => (0, t, 0)
  | .angle => (0, 0, 1)

section

variable {X : Type} [Add X] [SMul K X]

theorem exists_difExtend (x v : X) :
    ∃ L : (X → KC) →ₗ[KC] KC, ∀ f b, HasDifZ f x v b → L f = b := by
  let S : Submodule KC (X → KC) :=
    { carrier := {f | ∃ b, HasDifZ f x v b}
      zero_mem' := ⟨_, .const 0⟩
      add_mem' := fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, hf.add hg⟩
      smul_mem' := fun c _ ⟨_, hf⟩ => ⟨_, hf.linear (LinearMap.mulLeft K c)⟩ }
  have hd (f : S) : HasDifZ f.1 x v (difZ f.1 x v) := by
    obtain ⟨_, h⟩ := f.2
    rw [h.difZ]
    exact h
  let D : S →ₗ[KC] KC :=
    { toFun := fun f => difZ f.1 x v
      map_add' := fun f g => ((hd f).add (hd g)).difZ
      map_smul' := fun c f => ((hd f).linear (LinearMap.mulLeft K c)).difZ }
  obtain ⟨L, hL⟩ := D.exists_extend
  refine ⟨L, fun f b h => ?_⟩
  have e := LinearMap.congr_fun hL ⟨f, b, h⟩
  exact e.trans h.difZ

/-- A linear extension of differentiation. This lets us have linearity in
the state variables without additional hypotheses, just as for the integral. -/
def difExtend (x v : X) : (X → KC) →ₗ[KC] KC := (exists_difExtend x v).choose

theorem difExtend_spec {x v : X} {f : X → KC} {b : KC} (h : HasDifZ f x v b) :
    difExtend x v f = b :=
  (exists_difExtend x v).choose_spec f b h

end

/-- Trap and mixed derivatives indexed by words (first letter outermost).
These use normalized width derivatives `s∂s`, `t∂t`. -/
def logTrapβ : List TrapD → K → K → K → (Y → KC) → (Y → KC) → (Y → KC) → Y → KC
  | [] => logTrap
  | i :: d => fun s t θ w v u y =>
      difExtend (s, t, θ) (i.field s t) (fun z => logTrapβ d z.1 z.2.1 z.2.2 w v u y)

@[simp] theorem logTrapβ_nil : logTrapβ [] = logTrap := rfl

/-- Generator of unitary dilations, `−1−y·∂y`. -/
def qDilGen (u : Y → KC) : Y → KC := fun y => -(u y + difZ u y y)

/-- Generator of the oscillator rotation, minus i times number operator. -/
def qRotGen (u : Y → KC) : Y → KC := (-KC.I) • kNumber u

/-! ## Linearity -/

def qDilLinear (s : K) : (Y → KC) →ₗ[KC] (Y → KC) where
  toFun := qDil s
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' c u := funext fun y => smul_comm s⁻¹ c (u (s⁻¹ • y))

def qRotLinear (θ : K) : (Y → KC) →ₗ[KC] (Y → KC) :=
  kRotateLinear (phaseRot (-θ))

@[simp] theorem qDilLinear_apply (t : K) (u : Y → KC) : qDilLinear t u = qDil t u := rfl

@[simp] theorem qDil_zero_state (t : K) : qDil t 0 = 0 := map_zero (qDilLinear t)

theorem qDil_add_state (t : K) (u v : Y → KC) :
    qDil t (u + v) = qDil t u + qDil t v := map_add (qDilLinear t) u v

theorem qDil_sub_state (t : K) (u v : Y → KC) :
    qDil t (u - v) = qDil t u - qDil t v := map_sub (qDilLinear t) u v

theorem qDil_smul (t : K) (c : KC) (u : Y → KC) :
    qDil t (c • u) = c • qDil t u :=
  map_smul (qDilLinear t) c u

theorem qDil_smulK (t : K) (c : K) (u : Y → KC) :
    qDil t (c • u) = c • qDil t u :=
  LinearMap.map_smul_of_tower (qDilLinear t) c u

@[simp] theorem qRotLinear_apply (t : K) (u : Y → KC) : qRotLinear t u = qRot t u := rfl

@[simp] theorem qRot_zero_state (t : K) : qRot t 0 = 0 := map_zero (qRotLinear t)

theorem qRot_add_state (t : K) (u v : Y → KC) :
    qRot t (u + v) = qRot t u + qRot t v := map_add (qRotLinear t) u v

theorem qRot_sub_state (t : K) (u v : Y → KC) :
    qRot t (u - v) = qRot t u - qRot t v := map_sub (qRotLinear t) u v

theorem qRot_smul (t : K) (c : KC) (u : Y → KC) :
    qRot t (c • u) = c • qRot t u :=
  map_smul (qRotLinear t) c u

theorem qRot_smulK (t : K) (c : K) (u : Y → KC) :
    qRot t (c • u) = c • qRot t u :=
  LinearMap.map_smul_of_tower (qRotLinear t) c u

@[simp] theorem qDil_one (u : Y → KC) : qDil 1 u = u := by funext y; simp [qDil]

theorem qDil_mul (s t : K) (u : Y → KC) :
    qDil (s * t) u = qDil s (qDil t u) := by
  funext y
  simp only [qDil, mul_inv_rev, ← mul_smul]
  rw [mul_comm s⁻¹]

theorem qDens_add_left (a b : K) (u u' v : Y → KC) :
    qDens a b (u + u') v = qDens a b u v + qDens a b u' v := by
  funext y; simp only [qDens, kwig_add_left, Pi.add_apply, integralZ_add]

theorem qDens_add_right (a b : K) (u v v' : Y → KC) :
    qDens a b u (v + v') = qDens a b u v + qDens a b u v' := by
  funext y; simp only [qDens, kwig_add_right, Pi.add_apply, integralZ_add]

theorem qDens_smul_left (a b : K) (c : KC) (u v : Y → KC) :
    qDens a b (c • u) v = c • qDens a b u v := by
  funext y; simp only [qDens, kwig_smul_left, Pi.smul_apply, integralZ_csmul]

theorem qDens_smul_right (a b : K) (c : KC) (u v : Y → KC) :
    qDens a b u (c • v) = conj c • qDens a b u v := by
  funext y; simp only [qDens, kwig_smul_right, Pi.smul_apply, integralZ_csmul]

theorem qDens_smulK_left (a b : K) (c : K) (u v : Y → KC) :
    qDens a b (c • u) v = c • qDens a b u v := by
  rw [← algebraMap_smul KC c u, qDens_smul_left, algebraMap_smul]

theorem qDens_smulK_right (a b : K) (c : K) (u v : Y → KC) :
    qDens a b u (c • v) = c • qDens a b u v := by
  rw [← algebraMap_smul KC c v, qDens_smul_right,
    show conj (algebraMap K KC c) = algebraMap K KC c from KC.conj_ofK c, algebraMap_smul]

def qDensLinear (a b : K) : (Y → KC) →ₗ[K] (Y → KC) →ₗ[K] (Y → KC) :=
  .mk₂ K (qDens a b) (qDens_add_left a b) (qDens_smulK_left a b)
    (qDens_add_right a b) (qDens_smulK_right a b)

@[simp] theorem qDensLinear_apply (a b : K) (u v : Y → KC) :
    qDensLinear a b u v = qDens a b u v := rfl

def logScaledLinear (t : K) : (Y → KC) →ₗ[KC] (Y → KC) where
  toFun := logScaled t
  map_add' _ _ := by
    funext y; simp only [logScaled, logPotential, Pi.add_apply]
    rw [← smul_add, ← logPair_add]; rfl
  map_smul' c u := by
    funext y
    simp only [logScaled, logPotential, Pi.smul_apply, RingHom.id_apply]
    rw [smul_comm c]
    exact congrArg (_ • ·) (map_logPair (LinearMap.mulLeft K c) _).symm

private def scaleTestLinear (s t : K) : (Y → KC) →ₗ[KC] Y → KC where
  toFun u y := logScaledLinear t u (s • y)
  map_add' u v := by funext y; simp
  map_smul' c u := by funext y; simp

private theorem logTrap_pi (s t θ : K) (w v u : Y → KC) :
    logTrap s t θ w v u =
      qRot θ (scaleTestLinear s t (star (qRot (-θ) v) * qRot (-θ) w) * qRot (-θ) u) := rfl

theorem logTrapβ_add_w (d : List TrapD) (s t θ : K) (w w' v u : Y → KC) :
    logTrapβ d s t θ (w + w') v u =
    logTrapβ d s t θ w v u + logTrapβ d s t θ w' v u := by
  induction d generalizing s t θ with
  | nil =>
    simp only [logTrapβ_nil, logTrap_pi, qRot_add_state, mul_add, map_add, add_mul]
  | cons i d ih =>
    funext y
    simp only [logTrapβ, ih, Pi.add_apply]
    rw [← map_add]; rfl

theorem logTrapβ_smul_w (d : List TrapD) (s t θ : K) (c : KC) (w v u : Y → KC) :
    logTrapβ d s t θ (c • w) v u = c • logTrapβ d s t θ w v u := by
  induction d generalizing s t θ with
  | nil =>
    simp only [logTrapβ_nil, logTrap_pi, qRot_smul, mul_smul_comm, map_smul, smul_mul_assoc]
  | cons i d ih =>
    funext y
    simp only [logTrapβ, ih, Pi.smul_apply]
    rw [← map_smul]; rfl

theorem logTrapβ_add_v (d : List TrapD) (s t θ : K) (w v v' u : Y → KC) :
    logTrapβ d s t θ w (v + v') u =
    logTrapβ d s t θ w v u + logTrapβ d s t θ w v' u := by
  induction d generalizing s t θ with
  | nil =>
    simp only [logTrapβ_nil, logTrap_pi, qRot_add_state, star_add, map_add, add_mul]
  | cons i d ih =>
    funext y
    simp only [logTrapβ, ih, Pi.add_apply]
    rw [← map_add]; rfl

theorem logTrapβ_smul_v (d : List TrapD) (s t θ : K) (c : KC) (w v u : Y → KC) :
    logTrapβ d s t θ w (c • v) u = conj c • logTrapβ d s t θ w v u := by
  induction d generalizing s t θ with
  | nil =>
    simp only [logTrapβ_nil, logTrap_pi, qRot_smul, star_smul, map_smul, smul_mul_assoc]
    rfl
  | cons i d ih =>
    funext y
    simp only [logTrapβ, ih, Pi.smul_apply]
    rw [← map_smul]; rfl

theorem logTrapβ_add_u (d : List TrapD) (s t θ : K) (w v u u' : Y → KC) :
    logTrapβ d s t θ w v (u + u') =
    logTrapβ d s t θ w v u + logTrapβ d s t θ w v u' := by
  induction d generalizing s t θ with
  | nil =>
    simp only [logTrapβ_nil, logTrap_pi, qRot_add_state, mul_add]
  | cons i d ih =>
    funext y
    simp only [logTrapβ, ih, Pi.add_apply]
    rw [← map_add]; rfl

theorem logTrapβ_smul_u (d : List TrapD) (s t θ : K) (c : KC) (w v u : Y → KC) :
    logTrapβ d s t θ w v (c • u) = c • logTrapβ d s t θ w v u := by
  induction d generalizing s t θ with
  | nil =>
    simp only [logTrapβ_nil, logTrap_pi, qRot_smul, mul_smul_comm]
  | cons i d ih =>
    funext y
    simp only [logTrapβ, ih, Pi.smul_apply]
    rw [← map_smul]; rfl

theorem logTrapβ_smulK_w (d : List TrapD) (s t θ c : K) (w v u : Y → KC) :
    logTrapβ d s t θ (c • w) v u = c • logTrapβ d s t θ w v u := by
  rw [← algebraMap_smul KC c w, logTrapβ_smul_w, algebraMap_smul]

theorem logTrapβ_smulK_v (d : List TrapD) (s t θ c : K) (w v u : Y → KC) :
    logTrapβ d s t θ w (c • v) u = c • logTrapβ d s t θ w v u := by
  rw [← algebraMap_smul KC c v, logTrapβ_smul_v,
    show conj (algebraMap K KC c) = algebraMap K KC c from KC.conj_ofK c, algebraMap_smul]

theorem logTrapβ_smulK_u (d : List TrapD) (s t θ c : K) (w v u : Y → KC) :
    logTrapβ d s t θ w v (c • u) = c • logTrapβ d s t θ w v u := by
  rw [← algebraMap_smul KC c u, logTrapβ_smul_u, algebraMap_smul]

def logTrapβLinear (d : List TrapD) (s t θ : K) :
    (Y → KC) →ₗ[K] (Y → KC) →ₗ[K] (Y → KC) →ₗ[K] (Y → KC) where
  toFun w := .mk₂ K (logTrapβ d s t θ w)
    (logTrapβ_add_v d s t θ w)
    (fun c => logTrapβ_smulK_v d s t θ c w)
    (logTrapβ_add_u d s t θ w)
    (fun c => logTrapβ_smulK_u d s t θ c w)
  map_add' _ _ := LinearMap.ext (fun _ => LinearMap.ext (fun _ => logTrapβ_add_w ..))
  map_smul' _ _ := LinearMap.ext (fun _ => LinearMap.ext (fun _ => logTrapβ_smulK_w ..))

@[simp] theorem logTrapβLinear_apply (d : List TrapD) (s t θ : K) (w v u : Y → KC) :
    logTrapβLinear d s t θ w v u = logTrapβ d s t θ w v u := rfl

/-- Density in rotated quadrature. -/
def qCross (θ : K) (w v : Y → KC) (y : Y) : KC :=
  conj (qRot (-θ) v y) * qRot (-θ) w y

/-- The potential multiplier of a trap, before sandwiching with rotations. -/
def qPot (s t θ : K) (w v : Y → KC) (y : Y) : KC :=
  logScaled t (qCross θ w v) (s • y)

theorem logTrap_qPot (s t θ : K) (w v u : Y → KC) :
    logTrap s t θ w v u = qRot θ (qPot s t θ w v * qRot (-θ) u) := rfl

end

/-! ## Quadrature theory -/

local macro "∀soft " w:ident v:ident u:ident s:ident t:ident ", " b:term : term =>
  `(∀ [Zoom] {$w $v $u : Y → KC} {$s $t : K},
    SoftZ $w → SoftZ $v → SoftZ $u → $s ≠ 0 → $t ≠ 0 → $b)

class QuadTheory : Prop where
  /- Oscillator rotation -/
  qRot_zero : ∀ [Zoom] {u : Y → KC}, SoftZ u → qRot 0 u = u

  qRot_add : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ s t,
    qRot (s + t) u = qRot s (qRot t u)

  qRot_pi : ∀ [Zoom] {u : Y → KC}, SoftZ u →
    qRot K.pi u = fun y => u (-y)

  periodic_qRot : ∀ [Zoom] (u : Y → KC),
    PeriodicAngle (fun θ => qRot θ u)

  soft_qRot : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ θ, SoftZ (qRot θ u)

  band_qRot : ∀ [Zoom] {p : ℝ} {u : Y → KC}, Band p u → 0 ≤ p →
    ∀ θ, Band p (qRot θ u)

  lowTame_qRot : ∀ [Zoom] {u : Y → KC}, LowTame u → ∀ θ, LowTame (qRot θ u)

  knorm2_qRot : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ θ,
    knorm2 (qRot θ u) = knorm2 u

  kip2_qRot : ∀ [Zoom] {u v : Y → KC}, SoftZ u → SoftZ v → ∀ θ,
    kip2 (qRot θ u) (qRot θ v) = kip2 u v

  kip2_qRot_right : ∀ [Zoom] {u v : Y → KC}, SoftZ u → SoftZ v → ∀ θ,
    kip2 u (qRot θ v) = kip2 (qRot (-θ) u) v

  qRot_conj : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ θ,
    qRot θ (fun y => conj (u y)) = fun y => conj (qRot (-θ) u y)

  qRot_orth : ∀ [Zoom] {u : Y → KC} {e : Y → Y}, SoftZ u → KOrth e → ∀ θ,
    qRot θ (u ∘ e) = qRot θ u ∘ e

  kNumber_qRot : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ θ,
    kNumber (qRot θ u) = qRot θ (kNumber u)

  kAnnih_qRot : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ θ i,
    kAnnih 1 i (qRot θ u) = KC.phase (-θ) • qRot θ (kAnnih 1 i u)

  kCreate_qRot : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ θ i,
    kCreate 1 i (qRot θ u) = KC.phase θ • qRot θ (kCreate 1 i u)

  hasDifZ_state_arc : ∀ [Zoom] {u : K → Y → KC} {t : K}, Arc u →
    (∀ r ∈ delta, SoftZ (u r)) → t ∈ delta → ∀ c,
    HasDifZ u t c (fun y => difZ (fun r => u r y) t c)

  liftsOn_qRot : ∀ [Zoom] {α R : Type} [Reps α R] {s : Set α} {p : ℝ}
    {θ : α → K} {u : α → Y → KC},
    LiftsOn θ s → LiftsOn (Function.uncurry u) (s ×ˢ Set.univ) →
    (∀ t ∈ s, Band p (u t)) →
    LiftsOn (fun z : α × Y => qRot (θ z.1) (u z.1) z.2) (s ×ˢ Set.univ)

  arc_qRot : ∀ [Zoom] {p : ℝ} {θ : K → K} {u : K → Y → KC},
    Arc θ → Arc u → (∀ t ∈ delta, Band p (u t)) →
    0 ≤ p → (∀ t ∈ delta, High (2 * p) (θ t - θ 0)) →
    Arc (fun t => qRot (θ t) (u t))

  hasDifZ_qRot : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ θ,
    HasDifZ (fun t => qRot t u) θ 1 (qRot θ (qRotGen u))

  hasDifZ_qRot_arc : ∀ [Zoom] {θ : K → K} {u : K → Y → KC} {t : K},
    Arc θ → Arc u → (∀ r ∈ delta, SoftZ (u r)) → t ∈ delta → ∀ c,
    HasDifZ (fun r => qRot (θ r) (u r)) t c
      (qRot (θ t) (difZ u t c + difZ θ t c • qRotGen (u t)))

  sob_qRot_sub : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ s t j,
    sob j (qRot s u - qRot t u) ≤ |s - t| * sob (j + 2) u

  qRot_integral : ∀ [Zoom] {α R : Type} [Reps α R] {p : ℝ}
    {μ : MeasureZ α} [μ.Finite] {u : α → Y → KC},
    LiftsOn (Function.uncurry u) (μ.set ×ˢ Set.univ) →
    (∀ t ∈ μ.set, Band p (u t)) → ∀ θ,
    qRot θ (fun y => ∫ᶻ t, u t y ∂μ) = fun y => ∫ᶻ t, qRot θ (u t) y ∂μ

  /- Dilation -/
  soft_qDil : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ s, SoftZ (qDil s u)

  knorm2_qDil : ∀ [Zoom] {u : Y → KC} {s : K}, SoftZ u → s ≠ 0 →
    knorm2 (qDil s u) = knorm2 u

  kip2_qDil : ∀ [Zoom] {u v : Y → KC} {s : K}, SoftZ u → SoftZ v → s ≠ 0 →
    kip2 (qDil s u) (qDil s v) = kip2 u v

  phaseBand_qDil : ∀ [Zoom] {u : Y → KC} {s : K} {p q a : ℝ},
    PhaseBand p q u → ExactPrice a s → PhaseBand (p - a) (q + a) (qDil s u)

  band_qDil : ∀ [Zoom] {u : Y → KC} {s : K} {p a : ℝ},
    Band p u → Price (-a) s → Low a s → Band (p + a) (qDil s u)

  lowTame_qDil : ∀ [Zoom] {u : Y → KC} {s : K},
    LowTame u → s ≐ₖ[haze] 1 → LowTame (qDil s u)

  price_qDil : ∀ [Zoom] {u : Y → KC} {s : K} {a b : ℝ},
    Price b u → Low a s → Price (b - a) (qDil s u)

  liftsOn_qDil : ∀ [Zoom] {α R : Type} [Reps α R] {S : Set α}
    {s : α → K} {u : α → Y → KC},
    LiftsOn s S → LiftsOn (Function.uncurry u) (S ×ˢ Set.univ) →
    (∀ t ∈ S, s t ≠ 0) →
    LiftsOn (fun z : α × Y => qDil (s z.1) (u z.1) z.2) (S ×ˢ Set.univ)

  arc_qDil : ∀ [Zoom] {p q : ℝ} {s : K → K} {u : K → Y → KC},
    Arc s → Arc u → (∀ t ∈ delta, PhaseBand p q (u t)) →
    0 ≤ p + q → (∀ t ∈ delta, High (p + q) (s t / s 0 - 1)) →
    Arc (fun t => qDil (s t) (u t))

  hasDifZ_qDil : ∀ [Zoom] {u : Y → KC} {s : K}, SoftZ u → s ≠ 0 →
    HasDifZ (fun t => qDil t u) s s (qDil s (qDilGen u))

  hasDifZ_qDil_arc : ∀ [Zoom] {s : K → K} {u : K → Y → KC} {t : K},
    Arc s → Arc u → (∀ r ∈ delta, SoftZ (u r)) → t ∈ delta → s t ≠ 0 → ∀ c,
    HasDifZ (fun r => qDil (s r) (u r)) t c
      (qDil (s t) (difZ u t c + (difZ s t c / s t) • qDilGen (u t)))

  sob_qDil : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ s j,
    sob j (qDil s u) ≲ₖ (|s| + |s|⁻¹) ^ j * sob j u

  sob_qDil_sub : ∀ [Zoom] {u : Y → KC} {s : K}, SoftZ u → |s - 1| ≤ 1 / 2 → ∀ j,
    sob j (qDil s u - u) ≲ₖ |s - 1| * sob (j + 2) u

  phaseBand_qDilGen : ∀ [Zoom] {u : Y → KC} {p q : ℝ},
    PhaseBand p q u → PhaseBand p q (qDilGen u)

  soft_qDilGen : ∀ [Zoom] {u : Y → KC}, SoftZ u → SoftZ (qDilGen u)

  sob_qDilGen : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ j,
    sob j (qDilGen u) ≲ₖ sob (j + 2) u

  kip2_qDilGen : ∀ [Zoom] {u v : Y → KC}, SoftZ u → SoftZ v →
    kip2 (qDilGen u) v = -kip2 u (qDilGen v)

  liftsOn_qDilGen : ∀ [Zoom] {α R : Type} [Reps α R] {S : Set α}
    {p : ℝ} {u : α → Y → KC},
    LiftsOn (Function.uncurry u) (S ×ˢ Set.univ) → (∀ t ∈ S, Band p (u t)) →
    LiftsOn (fun z : α × Y => qDilGen (u z.1) z.2) (S ×ˢ Set.univ)

  arc_qDilGen : ∀ [Zoom] {u : K → Y → KC},
    Arc u → (∀ t ∈ delta, SoftZ (u t)) → Arc (fun t => qDilGen (u t))

  kwig_qDil : ∀ [Zoom] {u v : Y → KC} {s : K}, SoftZ u → SoftZ v → s ≠ 0 → ∀ y ξ,
    kwig (qDil s u) (qDil s v) (y, ξ) = kwig u v (s⁻¹ • y, s • ξ)

  /- Quadrature density -/
  integralZ_mul_qDens : ∀ [Zoom] {u v f : Y → KC} {a b : K},
    SoftZ u → SoftZ v → Lifts f → (a, b) ≠ 0 →
    (∫ᶻ y, f y * qDens a b u v y) =
      ∫ᶻ z, f (a • z.1 + b • z.2) * kwig u v z

  qDens_eq : ∀ [Zoom] {u v : Y → KC} {s : K}, SoftZ u → SoftZ v → s ≠ 0 → ∀ θ y,
    qDens (s * K.cos θ) (s * K.sin θ) u v y =
      conj (qDil s (qRot θ v) y) * qDil s (qRot θ u) y

  qDens_qDil : ∀ [Zoom] {u v : Y → KC} {a b s : K},
    SoftZ u → SoftZ v → (a, b) ≠ 0 → s ≠ 0 →
    qDens a b (qDil s u) (qDil s v) = qDens (a * s) (b / s) u v

  qDens_orth : ∀ [Zoom] {u v : Y → KC} {a b : K} {e : Y → Y},
    SoftZ u → SoftZ v → (a, b) ≠ 0 → KOrth e →
    qDens a b (u ∘ e) (v ∘ e) = qDens a b u v ∘ e

  qDens_neg : ∀ [Zoom] {u v : Y → KC} {a b : K}, SoftZ u → SoftZ v → (a, b) ≠ 0 → ∀ y,
    qDens (-a) (-b) u v y = qDens a b u v (-y)

  conj_qDens : ∀ [Zoom] {u v : Y → KC} {a b : K}, SoftZ u → SoftZ v → (a, b) ≠ 0 → ∀ y,
    conj (qDens a b u v y) = qDens a b v u y

  integralZ_qDens : ∀ [Zoom] {u v : Y → KC} {a b : K}, SoftZ u → SoftZ v → (a, b) ≠ 0 →
    (∫ᶻ y, qDens a b u v y) = kip2 v u

  abs_qDens : ∀ [Zoom] {u v : Y → KC} {a b : K}, SoftZ u → SoftZ v → (a, b) ≠ 0 →
    (∫ᶻ y, (qDens a b u v y).abs) ≤ knorm2 u * knorm2 v

  soft_qDens : ∀ [Zoom] {u v : Y → KC} {a b : K}, SoftZ u → SoftZ v → (a, b) ≠ 0 →
    SoftZ (qDens a b u v)

  phaseBand_qDens : ∀ [Zoom] {u v : Y → KC} {a b : K} {p q : ℝ},
    Band p u → Band p v → 0 ≤ p → ExactPrice q (a, b) →
    PhaseBand (p - q) (p + q) (qDens a b u v)

  band_qDens : ∀ [Zoom] {u v : Y → KC} {a b : K} {p q : ℝ},
    Band p u → Band p v → 0 ≤ p → Price (-q) (a, b) → Low q (a, b) →
    Band (p + q) (qDens a b u v)

  price_qDens : ∀ [Zoom] {u v : Y → KC} {a b : K} {p q r s : ℝ},
    Band p u → Band p v → 0 ≤ p → Low q (a, b) → Price r u → Price s v →
    Price (r + s - 4 * p - 2 * q) (qDens a b u v)

  lowTame_qDens : ∀ [Zoom] {u v : Y → KC} {a b : K},
    LowTame u → LowTame v → knorm (a, b) ≐ₖ[haze] 1 →
    LowTame (qDens a b u v)

  liftsOn_qDens : ∀ [Zoom] {α R : Type} [Reps α R] {S : Set α} {p : ℝ}
    {a b : α → K} {u v : α → Y → KC},
    LiftsOn a S → LiftsOn b S →
    LiftsOn (Function.uncurry u) (S ×ˢ Set.univ) →
    LiftsOn (Function.uncurry v) (S ×ˢ Set.univ) →
    (∀ t ∈ S, Band p (u t)) → (∀ t ∈ S, Band p (v t)) →
    (∀ t ∈ S, (a t, b t) ≠ 0) →
    LiftsOn (fun z : α × Y => qDens (a z.1) (b z.1) (u z.1) (v z.1) z.2) (S ×ˢ Set.univ)

  arc_qDens : ∀ [Zoom] {a b : K → K} {u v : K → Y → KC} {p q : ℝ},
    Arc a → Arc b → Arc u → Arc v →
    (∀ t ∈ delta, Band p (u t)) → (∀ t ∈ delta, Band p (v t)) →
    0 ≤ p → Low q (a 0, b 0) →
    (∀ t ∈ delta, High (2 * p + q) (a t - a 0, b t - b 0)) →
    Arc (fun t => qDens (a t) (b t) (u t) (v t))

  hasDifZ_qDens : ∀ [Zoom] {u v : Y → KC} {z : K × K},
    SoftZ u → SoftZ v → z ≠ 0 → ∀ d : K × K,
    HasDifZ (fun z => qDens z.1 z.2 u v) z d (difZ (fun z => qDens z.1 z.2 u v) z d)

  lowTame_difZ_qDens : ∀ [Zoom] {u v : Y → KC} {z d : K × K},
    LowTame u → LowTame v → knorm z ≐ₖ[haze] 1 → knorm d ≲ₖ[haze] 1 →
    LowTame (difZ (fun z => qDens z.1 z.2 u v) z d)

  abs_qDens_sub : ∀ [Zoom] {u v : Y → KC} {a b a' b' : K},
    SoftZ u → SoftZ v → (a, b) ≠ 0 → (a', b') ≠ 0 →
    (∫ᶻ y, (qDens a b u v y - qDens a' b' u v y).abs) ≲ₖ
      (knorm (a - a', b - b') / knorm (a, b)) *
      (sob 2 u * knorm2 v + knorm2 u * sob 2 v)

  /- Traps -/
  kip2_logTrap : ∀soft w v u s t, ∀ {z : Y → KC}, SoftZ z → ∀ θ,
    kip2 z (logTrap s t θ w v u) = ∫ᶻ y, qCross θ u z y * qPot s t θ w v y

  kip2_logTrap_qDens : ∀soft w v u s t, ∀ {z : Y → KC}, SoftZ z → ∀ θ,
    kip2 z (logTrap s t θ w v u) =
      ∫ᶻ y, qDens (s * K.cos θ) (-s * K.sin θ) u z y *
        logPotential (qDens (t * K.cos θ) (-t * K.sin θ) w v) y

  kip2_logTrap_std : ∀ [Zoom] {a b : Bowl} {u z w v : Pattern KC} {ψ φ : K},
    SoftZ (u ψ) → SoftZ (z ψ) → SoftZ (w φ) → SoftZ (v φ) →
    a.Opp b → a.β ≠ 0 → 0 < a.f ψ → 0 < b.f φ → ∀ θ,
    kip2 (a.std z ψ) (logTrap (a.width ψ) (b.width φ) (a.sign * θ)
      (b.std w φ) (b.std v φ) (a.std u ψ)) =
    (a.f ψ * b.f φ) •
      ∫ᶻ y, qDens (a.β * K.cos θ) (-K.sin θ / a.f ψ) (u ψ) (z ψ) y *
        logPotential (qDens (a.β * K.cos θ) (-K.sin θ / b.f φ) (w φ) (v φ)) y

  soft_logTrapβ : ∀soft w v u s t, ∀ d θ, SoftZ (logTrapβ d s t θ w v u)

  band_logTrapβ : ∀ [Zoom] {w v u : Y → KC} {s t : K} {p q : ℝ},
    Band p w → Band p v → Band q u → 0 ≤ p → 0 ≤ q →
    s ≠ 0 → t ≠ 0 → Price (p - q) (s / t) → ∀ d θ,
    Band q (logTrapβ d s t θ w v u)

  price_knorm2_logTrap : ∀soft w v u s t, ∀ {a b c : ℝ},
    Price a (knorm2 w) → Price b (knorm2 v) → Price c (knorm2 u) → ∀ θ,
    Price (a + b + c) (knorm2 (logTrap s t θ w v u))

  price_knorm2_logTrapβ : ∀ [Zoom] {w v u : Y → KC} {s t : K} {a b c p q : ℝ},
    Band p w → Band p v → Band q u → 0 ≤ p → 0 ≤ q →
    s ≠ 0 → t ≠ 0 → Price (p - q) (s / t) →
    Price a (knorm2 w) → Price b (knorm2 v) → Price c (knorm2 u) →
    ∀ (d : List TrapD) (θ : K),
    Price (a + b + c - 2 * d.length * max p q) (knorm2 (logTrapβ d s t θ w v u))

  price_logTrapβ : ∀ [Zoom] {w v u : Y → KC} {s t : K} {a b c p q : ℝ},
    Band p w → Band p v → Band q u → 0 ≤ p → 0 ≤ q →
    s ≠ 0 → t ≠ 0 → Price (p - q) (s / t) →
    Price a w → Price b v → Price c u →
    ∀ (d : List TrapD) (θ : K),
    Price (a + b + c - 2 * d.length * max p q - 2 * (p + q)) (logTrapβ d s t θ w v u)

  lowTame_logTrapβ : ∀ [Zoom] {w v u : Y → KC} {s t : K},
    LowTame w → LowTame v → LowTame u → s ≐ₖ[haze] 1 → t ≐ₖ[haze] 1 →
    ∀ d θ, LowTame (logTrapβ d s t θ w v u)

  liftsOn_logTrapβ : ∀ [Zoom] {α R : Type} [Reps α R] {S : Set α}
    {s t θ : α → K} {w v u : α → Y → KC} {p r : ℝ},
    LiftsOn (Function.uncurry w) (S ×ˢ Set.univ) →
    LiftsOn (Function.uncurry v) (S ×ˢ Set.univ) →
    LiftsOn (Function.uncurry u) (S ×ˢ Set.univ) →
    LiftsOn s S → LiftsOn t S → LiftsOn θ S →
    (∀ x ∈ S, Band p (w x)) → (∀ x ∈ S, Band p (v x)) → (∀ x ∈ S, Band p (u x)) →
    (∀ x ∈ S, s x ≠ 0) → (∀ x ∈ S, t x ≠ 0) → (∀ x ∈ S, Price r (s x / t x)) →
    ∀ d, LiftsOn (Function.uncurry
      (fun x => logTrapβ d (s x) (t x) (θ x) (w x) (v x) (u x))) (S ×ˢ Set.univ)

  arc_logTrapβ : ∀ [Zoom] {s t θ : K → K} {w v u : K → Y → KC} {p q : ℝ},
    Arc w → Arc v → Arc u → Arc s → Arc t → Arc θ →
    (∀ x ∈ delta, Band p (w x)) → (∀ x ∈ delta, Band p (v x)) →
    (∀ x ∈ delta, Band q (u x)) → 0 ≤ p → 0 ≤ q → Price (p - q) (s 0 / t 0) →
    (∀ x ∈ delta, High (2 * p) (s x / s 0 - 1)) →
    (∀ x ∈ delta, High (2 * p) (t x / t 0 - 1)) →
    (∀ x ∈ delta, High (2 * max p q) (θ x - θ 0)) →
    ∀ d, Arc (fun x => logTrapβ d (s x) (t x) (θ x) (w x) (v x) (u x))

  logTrap_mul : ∀soft w v u s t, ∀ {c : K}, c ≠ 0 → ∀ θ,
    logTrap (c * s) (c * t) θ w v u = logTrap s t θ w v u + K.log c • kip2 v w • u

  logTrapβ_mul : ∀soft w v u s t, ∀ {c : K}, c ≠ 0 → ∀ d θ,
    logTrapβ d (c * s) (c * t) θ w v u =
      logTrapβ d s t θ w v u + (if d = [] then K.log c • kip2 v w • u else 0)

  logTrapβ_mul_t : ∀soft w v u s t, ∀ {c : K}, c ≠ 0 →
    ∀ {d : List TrapD}, .angle ∉ d → ∀ θ,
    logTrapβ d s (c * t) θ w v u =
      logTrapβ d s t θ (qRot θ (qDil c (qRot (-θ) w))) (qRot θ (qDil c (qRot (-θ) v))) u

  kip2_logTrapβ_adj : ∀soft w v u s t, ∀ {z : Y → KC}, SoftZ z → ∀ d θ,
    kip2 z (logTrapβ d s t θ w v u) = kip2 (logTrapβ d s t θ v w z) u

  kip2_logTrapβ_swap : ∀soft w v u s t, ∀ {z : Y → KC}, SoftZ z → ∀ d θ,
    kip2 z (logTrapβ d s t θ w v u) = kip2 v (logTrapβ (d.map TrapD.swap) t s θ u z w)

  logTrapβ_orth : ∀soft w v u s t, ∀ {e : Y → Y}, KOrth e → ∀ d θ,
    logTrapβ d s t θ (w ∘ e) (v ∘ e) (u ∘ e) = logTrapβ d s t θ w v u ∘ e

  logTrapβ_conj : ∀soft w v u s t, ∀ d θ,
    logTrapβ d s t θ (fun y => conj (w y)) (fun y => conj (v y)) (fun y => conj (u y)) =
    ((-1 : K) ^ d.count .angle) • (fun y => conj (logTrapβ d s t (-θ) w v u y))

  qRot_logTrapβ : ∀soft w v u s t, ∀ d θ h,
    qRot h (logTrapβ d s t θ w v u) =
      logTrapβ d s t (θ + h) (qRot h w) (qRot h v) (qRot h u)

  periodic_logTrapβ : ∀soft w v u s t, ∀ d θ {k : K}, IntK k →
    logTrapβ d s t (θ + K.pi * k) w v u = logTrapβ d s t θ w v u

  logTrapβ_perm : ∀soft w v u s t, ∀ {d d' : List TrapD}, d.Perm d' → ∀ θ,
    logTrapβ d s t θ w v u = logTrapβ d' s t θ w v u

  holAt_logTrapβ : ∀soft w v u s t, ∀ d θ,
    HolAt (fun z : K × K × K => logTrapβ d z.1 z.2.1 z.2.2 w v u) (s, t, θ)

  hasDifZ_logTrapβ : ∀soft w v u s t, ∀ d θ i,
    HasDifZ (fun z : K × K × K => logTrapβ d z.1 z.2.1 z.2.2 w v u)
      (s, t, θ) (i.field s t) (logTrapβ (i :: d) s t θ w v u)

  logTrapβ_angle : ∀soft w v u s t, ∀ d θ,
    logTrapβ (.angle :: d) s t θ w v u =
      qRotGen (logTrapβ d s t θ w v u)
      - logTrapβ d s t θ (qRotGen w) v u
      - logTrapβ d s t θ w (qRotGen v) u
      - logTrapβ d s t θ w v (qRotGen u)

  logTrapβ_s : ∀soft w v u s t, ∀ d θ,
    logTrapβ (.s :: d) s t θ w v u =
      (if d = [] then kip2 v w • u else 0) - logTrapβ (.t :: d) s t θ w v u

  logTrapβ_t : ∀soft w v u s t, ∀ {d : List TrapD}, .angle ∉ d → ∀ θ,
    logTrapβ (.t :: d) s t θ w v u =
      logTrapβ d s t θ (qRot θ (qDilGen (qRot (-θ) w))) v u +
      logTrapβ d s t θ w (qRot θ (qDilGen (qRot (-θ) v))) u

  hasDifZ_logTrapβ_arc : ∀ [Zoom] {s t θ : K → K} {w v u : K → Y → KC} {x : K},
    Arc w → Arc v → Arc u → Arc s → Arc t → Arc θ →
    (∀ r ∈ delta, SoftZ (w r)) → (∀ r ∈ delta, SoftZ (v r)) →
    (∀ r ∈ delta, SoftZ (u r)) → x ∈ delta → s x ≠ 0 → t x ≠ 0 →
    ∀ d c,
    let F := fun e => logTrapβ e (s x) (t x) (θ x)
    HasDifZ (fun r => logTrapβ d (s r) (t r) (θ r) (w r) (v r) (u r)) x c
      (F d (difZ w x c) (v x) (u x) +
       F d (w x) (difZ v x c) (u x) +
       F d (w x) (v x) (difZ u x c) +
       (difZ s x c / s x) • F (.s :: d) (w x) (v x) (u x) +
       (difZ t x c / t x) • F (.t :: d) (w x) (v x) (u x) +
       difZ θ x c • F (.angle :: d) (w x) (v x) (u x))

export QuadTheory (
  qRot_zero qRot_add qRot_pi periodic_qRot soft_qRot band_qRot lowTame_qRot knorm2_qRot kip2_qRot
  kip2_qRot_right qRot_conj qRot_orth kNumber_qRot kAnnih_qRot kCreate_qRot hasDifZ_state_arc
  liftsOn_qRot arc_qRot hasDifZ_qRot hasDifZ_qRot_arc sob_qRot_sub qRot_integral soft_qDil
  knorm2_qDil kip2_qDil phaseBand_qDil band_qDil lowTame_qDil price_qDil liftsOn_qDil arc_qDil
  hasDifZ_qDil hasDifZ_qDil_arc sob_qDil sob_qDil_sub phaseBand_qDilGen soft_qDilGen sob_qDilGen
  kip2_qDilGen liftsOn_qDilGen arc_qDilGen kwig_qDil integralZ_mul_qDens qDens_eq qDens_qDil
  qDens_orth qDens_neg conj_qDens integralZ_qDens abs_qDens soft_qDens phaseBand_qDens band_qDens
  price_qDens lowTame_qDens liftsOn_qDens arc_qDens hasDifZ_qDens lowTame_difZ_qDens abs_qDens_sub
  kip2_logTrap kip2_logTrap_qDens kip2_logTrap_std soft_logTrapβ band_logTrapβ
  price_knorm2_logTrap price_knorm2_logTrapβ price_logTrapβ lowTame_logTrapβ liftsOn_logTrapβ
  arc_logTrapβ logTrap_mul logTrapβ_mul logTrapβ_mul_t kip2_logTrapβ_adj kip2_logTrapβ_swap
  logTrapβ_orth logTrapβ_conj qRot_logTrapβ periodic_logTrapβ logTrapβ_perm holAt_logTrapβ
  hasDifZ_logTrapβ logTrapβ_angle logTrapβ_s logTrapβ_t hasDifZ_logTrapβ_arc)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
