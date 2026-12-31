module

public import OAI.Analysis.AsymptoticField.Entropy.Definition
public import OAI.Analysis.AsymptoticField.Array
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Labels
public import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.Magnitude
import Mathlib.Analysis.Calculus.FDeriv.Add


open OAI.Analysis.AsymptoticField.Entropy
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ResponseSwitch

def sign (b : Bool) : ℝ := if b then 1 else -1

lemma sign_norm_real (i : Bool) : ‖sign i‖ = 1 := by
  cases i <;> simp [sign]

lemma sign_norm (i : Bool) : ‖(sign i : ℂ)‖ = 1 := by
  rw [Complex.norm_real, sign_norm_real]

/-- Row-wise correlation of a pair of sheets. -/
def corr {A : Type} {R : ℕ} (s t : A × Fin R → Bool) (r : A) : ℝ :=
  (∑ j, sign (s (r, j)) * sign (t (r, j))) / R

end StableCascade.ResponseSwitch

namespace StableCascade.ResponseInvariance

open Analysis.AsymptoticField

structure Bank where
  Row : ℕ → Type
  [fin : ∀ i, Fintype (Row i)]
  [nonempty : ∀ i, Nonempty (Row i)]
  [dec : ∀ i, DecidableEq (Row i)]
  reps : RepresentativeSequence ℕ
  depth : RepresentativeSequence ℕ
  [reps_ne : ∀ i, NeZero (reps i)]
  [depth_ne : ∀ i, NeZero (depth i)]

attribute [instance] Bank.dec Bank.fin Bank.nonempty Bank.reps_ne Bank.depth_ne

namespace Bank

variable (B : Bank)

abbrev Bits (i : ℕ) := B.Row i × Fin (B.reps i) → Bool
abbrev Sheet (i : ℕ) := Fin (B.depth i) × Bool
abbrev Setting (i : ℕ) := B.Sheet i → B.Bits i
abbrev Settings := Ultra B.Setting

/-- Actual dial data, on a fixed record. Each digit may depend on the two
entire sheets at that digit index, but must be rather close to a
correlation. The per-digit tolerance also allows attenuation errors. -/
structure Dials where
  digit : ∀ i, Fin (B.depth i) → B.Bits i → B.Bits i → B.Row i → ℝ
  close : Ev i, ∀ k s t r, |digit i k s t r - ResponseSwitch.corr s t r| ≤ 1 / 20

def Dials.raw {B : Bank} (D : B.Dials) (i : ℕ) (σ : B.Setting i) (r : B.Row i) : ℝ :=
  ∑ k : Fin (B.depth i), (7 / 10) ^ (k : ℕ) * D.digit i k (σ (k, false)) (σ (k, true)) r

variable [Scale]

abbrev Target := ColArray B.Row (fun _ => ℝ)

def Fits (x : B.Target) : Prop :=
  ∀ r, |cget x r| ≤ 2

def Dials.Hits {B : Bank} (D : B.Dials) (σ : B.Settings) (x : B.Target) : Prop :=
  Represents (fun i => D.raw i (reprSeq σ i)) x

abbrev Test := ColArray (fun i => B.Sheet i × B.Bits i) (fun _ => ℝ)

def Pass (σ : B.Settings) (t : B.Test) : Prop :=
  ∀ s : ∀ i, B.Sheet i, cget t (Ultra.mk (fun i => (s i, reprSeq σ i (s i)))) = 0

/-- A seed which is easy to replace on any short list. -/
def Reserve (b : ℝ) (S : Set B.Test) (seed : B.Settings) : Prop :=
  ∀ (D : B.Dials) (x : B.Target), B.Fits x →
    ∀ {T}, LowBits b T .count → T ⊆ S → (∀ t ∈ T, B.Pass seed t) →
      ∃ σ, D.Hits σ x ∧ ∀ t ∈ T, B.Pass σ t

/-- Sufficient space (one can take replication a *small* power, by making
with ample slack the number of rows, the entropy bound exponent `d` and
the test list exponent `b` even smaller); and enough digits. No upper
bound needed here even though in the application we have one. -/
structure Feasible (d b : ℝ) : Prop where
  d_nonneg : 0 ≤ d
  /-- Power margin: the constant 400 covers the correlation argument once
  we've spent the margin down to the auxiliary exponent `c`. -/
  space : ∃ c > d + b,
    Ev i, (400 : ℝ) * Fintype.card (B.Row i) * scalePower c i < B.reps i
  decay : Rapid (fun i => (7 / 10 : ℝ) ^ B.depth i)

end Bank

/-- The GS programming lemma for replay. -/
class Theory : Prop where
  exists_reserve [Scale] {B : Bank} {d b : ℝ} {S : Set B.Test}
    (h : B.Feasible d b) (hS : LowBits d S) : ∃ seed, B.Reserve b S seed

export Theory (exists_reserve)

end StableCascade.ResponseInvariance


namespace StableCascade.ResponseSwitch

open Analysis.AsymptoticField

open scoped FastCol

def ratio : ℝ := 7 / 10

namespace Dim

variable (m : Dim)

def menuDigits : m.Menu ≃ (m.Depth → Bool) :=
  (Fintype.equivFinOfCardEq (by rw [bits, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool])).symm

def tail : ℝ := ratio ^ m.K * (21 / 10)

/-- A menu choice giving a given sign-weighted sum to tail accuracy,
when possible. -/
def anchor (c : ℝ) : m.Menu :=
  Classical.epsilon fun j => |(∑ k : m.Depth, ratio ^ k.val * sign (m.menuDigits j k)) - c| ≤
    m.tail

end Dim

structure Deck {m : Dim} {p : Phase}
    (t : m.Entry p → m.Menu → ℝ) (g : m.Row p → m.Menu → ℝ)
    (l : m.Setting p → m.Entry p → ℝ) (k : m.Setting p → m.Row p → ℝ) : Prop where
  boundGoal r j : |g r j| ≤ 2
  anchor c : |c| ≤ 1 → ∀ e, |t e (m.anchor c) - c| ≤ 1 / 1000
  reach c : |c| ≤ 2 → ∀ e, ∃ j, |t e j - c| ≤ m.tail
  quadratic σ (s : m.Entry p → m.Menu) :
    ‖l σ - fun e => t e (s e)‖ ≤ 10 ^ 8 * ‖k σ - fun r => g r (s r.1)‖ ^ 2
  dials : ∃ f : m.Depth → m.Bits p → m.Bits p → m.Row p → ℝ,
    (∀ a s t r, |f a s t r - corr s t r| ≤ 1 / 20) ∧ ∀ σ r, k σ r =
      ∑ a, ratio ^ a.val * f a (σ (a, false)) (σ (a, true)) r

variable (p : Phase) (d : ℕ → Dim)

abbrev bank : ResponseInvariance.Bank where
  Row i := (d i).Row p
  reps i := (d i).R
  depth i := (d i).K

abbrev Settings := (bank p d).Settings

abbrev Entry := Ultra fun i => (d i).Entry p
abbrev Menu := Ultra fun i => (d i).Menu
abbrev Selection := Ultra fun i => (d i).Entry p → (d i).Menu

def anchor (c : ℝ) : Menu d := Ultra.mk fun i => (d i).anchor c

variable [Scale]

/-- Public menu coefficients. -/
abbrev Table := DCol fun i => (d i).Entry p → (d i).Menu → ℝ

/-- Auxiliary programming targets. -/
abbrev Target := DCol fun i => (d i).Row p → (d i).Menu → ℝ

/-- Literal coefficients (same type also used for the selected oracles). -/
abbrev Lit := DCol fun i => (d i).Entry p → ℝ

/-- Auxiliary literal dial settings. -/
abbrev Knob := DCol fun i => (d i).Row p → ℝ

variable {p d}

/-- Pointwise condition for calibration. The raw decks can be chosen
independently at each public record. -/
def Valid (t : Table p d) (g : Target p d)
    (l : Settings p d → Lit p d) (k : Settings p d → Knob p d) : Prop :=
  ∃ t₀ g₀, ∃ (l₀ : ∀ i, (d i).Setting p → (d i).Entry p → ℝ)
      (k₀ : ∀ i, (d i).Setting p → (d i).Row p → ℝ),
    Represents t₀ t ∧ Represents g₀ g ∧
    (∀ σ, Represents (fun i => l₀ i (reprSeq σ i)) (l σ)) ∧
    (∀ σ, Represents (fun i => k₀ i (reprSeq σ i)) (k σ)) ∧
    (Ev i, Deck (t₀ i) (g₀ i) (l₀ i) (k₀ i))

/-! ### Pointwise selection of coefficients -/

section

variable {I J : ℕ → Type}

def app (s : Ultra fun i => I i → J i) (e : Ultra I) : Ultra J :=
  Ultra.mk fun i => reprSeq s i (reprSeq e i)

omit [Scale] in
lemma app_represents {s : Ultra fun i => I i → J i} {e : Ultra I} {s₀ e₀}
    (hs : Represents s₀ s) (he : Represents e₀ e) : Represents (fun i => s₀ i (e₀ i)) (app s e) := by
  refine Ultra.mk_eq_mk.mpr ?_
  have h := Ultra.ev_eq hs (represents_reprSeq s)
  have h' := Ultra.ev_eq he (represents_reprSeq e)
  internal i; rw [h, h']

variable [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

def along (s : Ultra fun i => I i → J i)
    (t : ColArray I (fun i => J i → ℝ)) : ColArray I (fun _ => ℝ) :=
  ColArray.ofFn fun e => cget (cget t e) (app s e)

variable [∀ i, Nonempty (I i)]

lemma along_get (s : Ultra fun i => I i → J i)
    (t : ColArray I (fun i => J i → ℝ)) (e : Ultra I) :
    cget (along s t) e = cget (cget t e) (app s e) := by
  refine congrFun (ColArray.cget_ofFn ?_) e
  exact ⟨fun i a => reprSeq t i a (reprSeq s i a), fun _ _ _ h =>
    ((represents_reprSeq t).cget h).cget (app_represents (represents_reprSeq s) h)⟩

lemma along_norm (s : Ultra fun i => I i → J i)
    (t : ColArray I (fun i => J i → ℝ)) : ‖along s t‖ ≤ ‖t‖ := by
  refine ColArray.norm_le_iff.mpr fun e => ?_
  rw [along_get]
  exact (norm_cget_le ..).trans (norm_cget_le ..)

/-- Pointwise selection on an array of arrays. -/
def selector (s : Ultra fun i => I i → J i) :
    ColArray I (fun i => J i → ℝ) →L[𝓡] ColArray I (fun _ => ℝ) :=
  LinearMap.mkContinuous
    { toFun := along s
      map_add' := fun _ _ => ColArray.ext fun _ => by simp only [along_get, cget_add]
      map_smul' := fun _ _ => ColArray.ext fun _ => by
        simp only [along_get, cget_smul, RingHom.id_apply] }
    1 fun t => (along_norm s t).trans_eq (one_mul _).symm

lemma selector_get (s : Ultra fun i => I i → J i)
    (t : ColArray I (fun i => J i → ℝ)) (e : Ultra I) :
    cget (selector s t) e = cget (cget t e) (app s e) :=
  along_get ..

lemma selector_represents {s : Ultra fun i => I i → J i}
    {t : ColArray I (fun i => J i → ℝ)} {s₀ t₀}
    (hs : Represents s₀ s) (ht : Represents t₀ t) :
    Represents (fun i e => t₀ i e (s₀ i e)) (selector s t) := by
  refine ColArray.represents_iff.mpr fun e => ?_
  rw [selector_get]
  exact (ht.cget (Ultra.represents_mk e)).cget (app_represents hs (Ultra.represents_mk e))

end

/-- Select one menu index for each coefficient. -/
def select (s : Selection p d) : Table p d →L[𝓡] Lit p d := selector s

lemma select_norm (s : Selection p d) : ‖select s‖ ≤ 1 :=
  (select s).opNorm_le_bound (by norm_num) fun t =>
    (along_norm s t).trans_eq (one_mul _).symm

lemma select_get (s : Selection p d) (t : Table p d) (e : Entry p d) :
    cget (select s t) e = cget (cget t e) (app s e) :=
  selector_get ..

lemma select_represents {s : Selection p d} {t : Table p d} {s₀ t₀}
    (hs : Represents s₀ s) (ht : Represents t₀ t) :
    Represents (fun i e => t₀ i e (s₀ i e)) (select s t) :=
  selector_represents hs ht

/-! ### Pointwise consequences -/

namespace Valid

variable {t : Table p d} {g : Target p d}
  {l : Settings p d → Lit p d} {k : Settings p d → Knob p d}

theorem near (h : Valid t g l k) {c : ℝ} (hc : |c| ≤ 1) (e : Entry p d) :
    |cget (cget t e) (anchor d c) - fixed c| ≤ 1 / 1000 := by
  obtain ⟨_, _, _, _, ht, -, -, -, H⟩ := h
  have hj := Ultra.represents_mk (fun i => (d i).anchor c)
  refine (((ht.cget (represents_reprSeq e)).cget hj).sub (represents_fixed c)).abs.le
    (Represents.one.div (Represents.natCast 1000) (by norm_num)) ?_
  exact H.mono fun _ w => w.anchor c hc _

/-- With sufficiently many digit levels the noise-tolerant reachability
becomes exact. -/
theorem reach_one (h : Valid t g l k) (tail : Rapid fun i => (d i).tail)
    {x : 𝓡} (hx : |x| ≤ 1) (e : Entry p d) :
    ∃ j, cget (cget t e) j = x := by
  obtain ⟨_, _, _, _, ht, -, -, -, H⟩ := h
  have ev := (represents_reprSeq x).abs.lt (Represents.natCast 2) (hx.trans_lt (by norm_num))
  obtain ⟨j, hj⟩ := holds_exists_dep.mp ((H.and ev).mono
    fun i ⟨w, hi⟩ => w.reach _ hi.le (reprSeq e i))
  refine ⟨Ultra.mk j, (((ht.cget (represents_reprSeq e)).cget
    (Ultra.represents_mk j)).eq_iff (represents_reprSeq x)).mpr ?_⟩
  exact tail.mono (hj.mono fun _ hi => hi.trans (le_abs_self _))

/-- Menu target projected onto required rows. -/
def goal (s : Selection p d) : Target p d →L[𝓡] Knob p d :=
  selector (Ultra.mk fun i r => reprSeq s i r.1)

lemma goal_represents {g₀} (hg : Represents g₀ g) (s : Selection p d) :
    Represents (fun i r => g₀ i r (reprSeq s i r.1)) (goal s g) :=
  selector_represents (Ultra.represents_mk fun i (r : (d i).Row p) => reprSeq s i r.1) hg

lemma quadratic (h : Valid t g l k) (s : Selection p d) (σ : Settings p d) :
    ‖l σ - select s t‖ ≤ ‖k σ - goal s g‖ ^ 2 := by
  obtain ⟨_, _, _, _, ht, hg, hl, hk, H⟩ := h
  have hx := (hl σ).sub (select_represents (represents_reprSeq s) ht)
  have hy := (hk σ).sub (goal_represents hg s)
  have bound := norm_mono_cmag (hx.cmag.le ((represents_fixed (10 ^ 8 : ℝ)).mul (hy.cmag.pow 2))
    (H.mono fun _ w => w.quadratic ..))
  rwa [norm_mul, norm_fixed (by norm_num), one_mul, norm_pow, norm_cmag] at bound

lemma goal_fits (h : Valid t g l k) (s : Selection p d) :
    (bank p d).Fits (goal s g) := by
  obtain ⟨_, _, _, _, -, hg, -, -, H⟩ := h
  intro r
  exact ((goal_represents hg s).cget (represents_reprSeq r)).abs.le (Represents.natCast 2)
    (H.mono fun _ w => w.boundGoal ..)

lemma dials (h : Valid t g l k) :
    ∃ D : (bank p d).Dials, ∀ {σ target}, D.Hits σ target → k σ = target := by
  obtain ⟨_, _, _, _, -, -, -, hk, H⟩ := h
  obtain ⟨f, Hf⟩ := holds_exists_dep.mp (H.mono fun _ w => w.dials)
  let D : (bank p d).Dials := ⟨f, Hf.mono fun _ w => w.1⟩
  refine ⟨D, fun {σ target} h => ?_⟩
  unfold ResponseInvariance.Bank.Dials.Hits at h
  exact ((hk σ).congr (y := fun i => D.raw i (reprSeq σ i))
    (Hf.mono fun _ w => funext (w.2 _))).eq h

end Valid

/-! ### Installing even through first variation -/

open Filter Asymptotics
open scoped Topology

variable {PV : Type*} [NormedAddCommGroup PV] [NormedSpace 𝓡 PV]

private lemma touch {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    [NormedAddCommGroup F] [NormedSpace 𝓡 F]
    {f g : PV → E} {f' g' : PV →L[𝓡] E} {k : PV → F} {x : PV}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hk : DifferentiableAt 𝓡 k x)
    (quad : ∀ᶠ y in 𝓝 x, ‖f y - g y‖ ≤ ‖k y‖ ^ 2) (hit : k x = 0) :
    f x = g x ∧ f' = g' := by
  have he : f x - g x = 0 :=
    norm_le_zero_iff.mp (by simpa [hit] using quad.self_of_nhds)
  refine ⟨sub_eq_zero.mp he, sub_eq_zero.mp ((hf.sub hg).unique ?_)⟩
  have hh : Tendsto (fun y => ‖k y‖) (𝓝 x) (𝓝 0) :=
    by simpa [hit] using hk.continuousAt.norm.tendsto
  have h₁ : (fun y => ‖k y‖ ^ 2) =o[𝓝 x] k :=
    IsLittleO.of_norm_right ((isLittleO_pow_id (by decide : 1 < 2)).comp_tendsto hh)
  have h₂ : (f - g) =O[𝓝 x] fun y => ‖k y‖ ^ 2 := by
    apply isBigO_iff.mpr
    exact ⟨1, quad.mono fun y h => by simpa using h⟩
  rw [hasFDerivAt_iff_isLittleO]
  simp only [Pi.sub_apply, he, zero_apply, sub_zero]
  exact (h₂.trans_isLittleO h₁).trans_isBigO (by simpa only [hit, sub_zero] using hk.isBigO_sub)

/-- Program a whole panel at once, at a given point of the public
view. A hit by settings σ equates all coefficients with their oracle
values through first variation. GS.Theory can obtain such hits
even while preserving tests. -/
theorem install
    {t : PV → Table p d} {g : PV → Target p d}
    {l : Settings p d → PV → Lit p d} {k : Settings p d → PV → Knob p d}
    {x : PV}
    (ht : DifferentiableAt 𝓡 t x) (hg : DifferentiableAt 𝓡 g x)
    (hl : ∀ σ, DifferentiableAt 𝓡 (l σ) x) (hk : ∀ σ, DifferentiableAt 𝓡 (k σ) x)
    (h : ∀ᶠ y in 𝓝 x, Valid (t y) (g y) (l · y) (k · y))
    (s : Selection p d) :
    ∃ (D : (bank p d).Dials) (target : Knob p d), (bank p d).Fits target ∧
      ∀ σ, D.Hits σ target →
        l σ x = select s (t x) ∧
        fderiv 𝓡 (l σ) x = (select s).comp (fderiv 𝓡 t x) := by
  obtain ⟨D, hD⟩ := h.self_of_nhds.dials
  refine ⟨D, _, h.self_of_nhds.goal_fits s, fun σ hit => ?_⟩
  exact touch (hl σ).hasFDerivAt ((select s).hasFDerivAt.comp x ht.hasFDerivAt)
    ((hk σ).sub ((Valid.goal s).differentiableAt.comp x hg))
    (h.mono fun _ hy => hy.quadratic s σ) (sub_eq_zero.mpr (hD hit))

end StableCascade.ResponseSwitch

end

end OAI.MathematicalPhysics.NavierStokes
