module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.BurstCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WKB
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Probe carrier

Basic WKB conventions at positive frequency K. Modulation `exp(i K φ)`;
demodulation with its complex conjugate. All amplitudes complex. The
exact signed WKB formula for this convention is `resid_modulate`. `l` is
always a coefficient list in the WaveJet convention (principal scalar
operator diagonal on wave components).

Also the finite-regularity building blocks:
* `FadesAPI`: nonstationary phase for local weak probes and finite tests.
* `SolverAPI`: improve residual accuracy by transport, with the usual
  derivative loss. Here in any regular single-phase region, not
  necessarily on a cone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter WJ Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

abbrev Wave (ι : Type*) := V 4 → ι → ℂ

section

variable [UIdx]

def tone (t : ℝ) : ℂ := Complex.exp (((K * t : ℝ) : ℂ) * Complex.I)
def untone (t : ℝ) : ℂ := Complex.exp ((-((K * t : ℝ) : ℂ)) * Complex.I)

variable {E F : Type*}

def modulate [SMul ℂ F] (φ : E → ℝ) (a : E → F) (x : E) : F := tone (φ x) • a x

def demod [SMul ℂ F] (φ : E → ℝ) (u : E → F) (x : E) : F := untone (φ x) • u x

lemma norm_tone (t : ℝ) : ‖tone t‖ = 1 := by simp [tone, Complex.norm_exp]

lemma tone_neg (t : ℝ) : tone (-t) = untone t := by simp [tone, untone]

lemma tone_add (s t : ℝ) : tone (s+t) = tone s * tone t := by
  simp [tone, mul_add, add_mul, Complex.exp_add]

lemma tone_mul_untone (t : ℝ) : tone t * untone t = 1 := by
  rw [← tone_neg, ← tone_add]; simp [tone]

lemma untone_mul_tone (t : ℝ) : untone t * tone t = 1 := by
  rw [mul_comm, tone_mul_untone]

lemma demod_eq [SMul ℂ F] (φ : E → ℝ) (u : E → F) :
    demod φ u = modulate (-φ) u :=
  funext fun x => by rw [demod, modulate, Pi.neg_apply, tone_neg]

@[simp] lemma demod_modulate [MulAction ℂ F] (φ : E → ℝ) (a : E → F) :
    demod φ (modulate φ a) = a :=
  funext fun x => by rw [demod, modulate, smul_smul, untone_mul_tone, one_smul]

@[simp] lemma modulate_demod [MulAction ℂ F] (φ : E → ℝ) (u : E → F) :
    modulate φ (demod φ u) = u :=
  funext fun x => by rw [modulate, demod, smul_smul, tone_mul_untone, one_smul]

variable {n : ℕ∞ω}

lemma tone_cd : ContDiff ℝ n tone :=
  (((Complex.ofRealCLM).contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

lemma tone_deriv (t : ℝ) : HasDerivAt tone ((K : ℂ) * Complex.I * tone t) t := by
  rw [mul_comm]
  simpa only [tone, mul_one] using! (((hasDerivAt_id' t).const_mul K).ofReal_comp.mul_const Complex.I).cexp

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {x : E} {φ : E → ℝ} {u : E → F}

lemma modulate_cd (hp : ContDiffAt ℝ n φ x) (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (modulate φ u) x :=
  (tone_cd.contDiffAt.comp x hp).smul hu

lemma demod_cd (hp : ContDiffAt ℝ n φ x) (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (demod φ u) x := by
  rw [demod_eq]
  exact modulate_cd hp.neg hu

end

section

lemma one_le_K [UIdx] : 1 ≤ K := le_max_of_le_left (by norm_num)
lemma K_pos [UIdx] : 0 < K := zero_lt_one.trans_le one_le_K

lemma tone_jet (b : Budget) (k : ℕ) (t : Hy ℝ) : JetAt b k (K ^ k) tone t := by
  induction k with
  | zero =>
    rw [show (fun _ : UIdx => K ^ (0:ℕ)) = fun _ => (1:ℝ) by simp]
    refine JetAt.of_order_zero (.of_forall tone_cd.contDiffAt) ?_
    simp only [norm_tone]
    exact .rfl
  | succ k ih =>
    have hc : JetAt b k K (fun _ => (K:ℂ) * Complex.I) t := by
      refine JetAt.const ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]
      exact .of_le (.of_forall (abs_nonneg _)) (.of_forall (abs_of_pos K_pos).le)
    have j : JetAt b k (K ^ (k + 1)) (fun t => (K:ℂ) * Complex.I * tone t) t := by
      simp_rw [pow_succ']
      exact hc.mul ih (.const _)
    let L := ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)
    refine JetAt.of_hasFDerivAt (j.map L) ?_ (.of_forall <|
      Eventually.of_forall fun t => (tone_deriv t).hasFDerivAt)
    simp only [norm_tone]
    exact .of_le (.of_forall zero_le_one) (.of_forall <| one_le_pow₀ one_le_K)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {b : Budget} {k : ℕ} {A : Hy ℝ} {φ : Hy (E → ℝ)} {u : Hy (E → F)} {x : Hy E}

lemma modulate_jet (hp : JetAt b k 1 φ x) (hu : JetAt b k A u x) :
    JetAt b k (K ^ k * A) (modulate φ u) x :=
  JetAt.bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
    (hp.comp_left (tone_jet b k (φ x)) (.const _)) hu (.const _)

lemma demod_jet (hp : JetAt b k 1 φ x) (hu : JetAt b k A u x) :
    JetAt b k (K ^ k * A) (demod φ u) x := by
  simp only [demod_eq]
  exact modulate_jet hp.neg hu

lemma modulate_all (hp : AllJetAt poly 1 φ x) (hu : AllJetAt poly A u x) :
    AllJetAt poly A (modulate φ u) x :=
  fun k => (modulate_jet (hp k) (hu k)).mono (.mul_left ((Budget.PowClosed.const k) K_poly) .rfl)

lemma demod_all (hp : AllJetAt poly 1 φ x) (hu : AllJetAt poly A u x) :
    AllJetAt poly A (demod φ u) x := by
  simp only [demod_eq]
  exact modulate_all hp.neg hu

end

section
open SmoothBranching.Extensions

variable [UIdx]

def iK : ℂ := (K:ℂ) * Complex.I

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {φ : V 4 → ℝ} {u : V 4 → E} {x : V 4}

lemma pd_modulate (hp : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x)
    (i : Fin 4) :
    pd i (modulate φ u) x = tone (φ x) • (pd i u x + iK • pd i φ x • u x) := by
  have d := ((tone_deriv _).hasFDerivAt.comp x hp.hasFDerivAt).smul hu.hasFDerivAt
  unfold pd
  rw [show modulate φ u = (tone ∘ φ) • u from rfl, d.fderiv]
  simp [smul_add]
  rw [mul_comm, mul_comm _ (tone _), mul_smul, mul_smul, Complex.coe_smul]
  rfl

lemma j2_modulate (hp : ContDiffAt ℝ 2 φ x) (hu : ContDiffAt ℝ 2 u x) :
    j2 (modulate φ u) x =
      tone (φ x) •
        (j2 u x + iK • crossJet (jCov φ x) (j1 u x) +
          iK ^ 2 • ((0, topHess (grad φ x) (u x)) : Jet2 E)) := by
  have pd2 (i j : Fin 4) : pd i (pd j (modulate φ u)) x =
      tone (φ x) • (pd i (pd j u) x +
        iK • (pd i φ x • pd j u x + pd j φ x • pd i u x + pd i (pd j φ) x • u x) +
        iK^2 • (pd i φ x * pd j φ x) • u x) := by
    have eq : pd j (modulate φ u) =ᶠ[𝓝 x]
        modulate φ (pd j u + iK • (pd j φ • u)) := by
      filter_upwards [hp.eventually (by decide), hu.eventually (by decide)] with y hp hu
      exact pd_modulate (hp.differentiableAt (by decide)) (hu.differentiableAt (by decide)) _
    have k := (hu.pd j (m := 1) (by decide)).differentiableAt (by decide)
    have h := (hp.pd j (m := 1) (by decide)).differentiableAt (by decide)
    have m := hu.differentiableAt (by decide)
    have r := (h.smul m).const_smul iK
    rw [(eq.pd i).self_of_nhds,
      pd_modulate (hp.differentiableAt (by decide)) (k.add r), pd_add k r]
    have q : pd i (iK • (pd j φ • u)) x = iK • pd i (pd j φ • u) x := by
      exact DFunLike.congr_fun ((h.smul m).hasFDerivAt.const_smul iK).fderiv _
    rw [q, pd_smul h m]
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_add, pow_two, mul_smul]
    rw [smul_comm (pd i φ x) iK]
    abel
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => funext fun j => pd2 i j)
  · change modulate φ u x = tone (φ x) • (u x + iK • (0:E) + iK^2 • (0:E))
    simp [modulate]
  · funext i
    change pd i (modulate φ u) x = tone (φ x) • (pd i u x +
      iK • pd i φ x • u x + iK^2 • (0:E))
    rw [smul_zero, add_zero]
    exact pd_modulate (hp.differentiableAt (by decide)) (hu.differentiableAt (by decide)) _

variable {ι : Type*} [Fintype ι] {u : Wave ι}

lemma resid_modulate (hp : ContDiffAt ℝ 2 φ x) (hu : ContDiffAt ℝ 2 u x)
    (l : LC ι ℂ) :
    l.resid (j2 (modulate φ u) x) = tone (φ x) •
      (l.resid (j2 u x) + iK • l.transport (jCov φ x) (j1 u x) -
        iK^2 • symb l.a (grad φ x) • u x) := by
  have h : l.lower 0 = 0 := by simp [LC.lower]
  rw [j2_modulate hp hu, LC.resid_smul, LC.resid_add, LC.resid_add,
    LC.resid_smul, LC.resid_smul]
  unfold LC.transport LC.resid
  rw [boxJet_topHess, h, add_zero]
  rw [smul_neg (iK^2), sub_eq_add_neg]

end

/-- Demodulated linear wave residual for a modulated field. -/
def accelerator [UIdx] {ι : Type*} [Fintype ι] (φ : V 4 → ℝ) (l : V 4 → LC ι ℝ)
    (a : Wave ι) : Wave ι :=
  demod φ (emit l (modulate φ a))

lemma accelerator_eq [UIdx] {ι : Type*} [Fintype ι] {φ : V 4 → ℝ} {x} {a : Wave ι}
    (hp : ContDiffAt ℝ 2 φ x) (ha : ContDiffAt ℝ 2 a x) (l : V 4 → LC ι ℝ) :
    accelerator φ l a x =
      emit l a x + iK • (l x).toComplex.transport (jCov φ x) (j1 a x) -
        iK^2 • symb (l x).a (grad φ x) • a x := by
  rw [accelerator, demod, emit, resid_modulate hp ha, smul_smul, untone_mul_tone, one_smul]
  rfl

class FadesAPI : Prop where
  /-- Smooth tests of a wave. -/
  nonstationary {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {f : Hy (V 4 → E)} {x : V 4} {φ : V 4 → ℝ} {A : Hy ℝ}
      (hφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y) (hgrad : grad φ x ≠ 0)
      (hA : A ≲[poly] 1)
      (ha : ∀ᶠ y in 𝓝 x, ∀ z : Hy (V 4), Near (𝓝 y) z →
        AllJetAt .base A (demod φ f) z) :
    Fades f x
  estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {φ : Hy (V 4 → ℝ)} {A : Hy ℝ} {f : Hy (V 4 → E)}
      {test : Hy (V 4 → E →L[ℝ] ℝ)} {S : Set (V 4)} {k : ℕ} (hS : IsCompact S)
      (hs : Ev (∀ x, test x ≠ 0 → f x ≠ 0 → x ∈ S))
      (h : ∀ x : Hy (V 4), Ev (x ∈ S) →
        JetAt .base (k+1) 1 φ x ∧ 1 ≲ ‖fderiv ℝ φ x‖ ∧
        JetAt .base k A (demod φ f) x ∧ JetAt .base k 1 test x) :
    (∫ x, test x (f x)) ≲ A / K ^ k

/-! ## Finite retarded correction -/

def LocalJet {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set X)
    (k : ℕ) (A : Hy ℝ) (a : Hy (X → E)) : Prop :=
  ∀ x ∈ U, ∀ y : Hy X, Near (𝓝 x) y → JetAt .base k A a y

/-- Region ready to solve transport. The age increases at unit speed,
and one can follow every point to the age-zero section. -/
structure Route (ι : Type) where
  U : Set (V 4)
  φ : V 4 → ℝ
  l : V 4 → LC ι ℝ
  age : V 4 → ℝ
  track : V 4 → ℝ → V 4

namespace Route

variable {ι : Type} [Fintype ι] (r : Route ι)

def vel (x : V 4) : V 4 := (r.l x).vel (grad r.φ x)

structure OK (m : ℕ) : Prop where
  isOpen : IsOpen r.U
  φ : ContDiffOn ℝ m r.φ r.U
  l : ContDiffOn ℝ m r.l r.U
  eik : ∀ x ∈ r.U, symb (r.l x).a (grad r.φ x) = 0
  tc : ∀ x ∈ r.U, (r.l x).tc (grad r.φ x) ≠ 0
  age : ContDiffOn ℝ m r.age r.U
  rate : ∀ x ∈ r.U, fderiv ℝ r.age x (r.vel x) = 1
  here : ∀ x ∈ r.U, r.track x (r.age x) = x
  back : ∀ x ∈ r.U, ∀ t ∈ uIcc 0 (r.age x), r.track x t ∈ r.U ∧
    HasDerivWithinAt (r.track x) (r.vel (r.track x t)) (uIcc 0 (r.age x)) t

structure Back (Z : Set (V 4)) : Prop where
  isOpen : IsOpen Z
  sub : Z ⊆ r.U
  back : ∀ x ∈ Z, ∀ t ∈ uIcc 0 (r.age x), r.track x t ∈ Z

structure Repeat (p : V 4) : Prop where
  carrier : ∀ x, x + p ∈ r.U ↔ x ∈ r.U
  φ : ∀ x ∈ r.U, r.φ (x+p) = r.φ x
  l : ∀ x ∈ r.U, r.l (x+p) = r.l x
  age : ∀ x ∈ r.U, r.age (x+p) = r.age x

structure Correction (f b : Hy (Wave ι)) (k n : ℕ) : Prop where
  jet : LocalJet r.U k 1 b
  error : LocalJet r.U k ((K ^ n)⁻¹) (accelerator r.φ r.l b - K • f)
  back {Z} : r.Back Z → Ev (∀ x ∈ Z, f x = 0) → Ev (∀ x ∈ Z, b x = 0)
  periodic {p} : r.Repeat p → Ev (∀ x ∈ r.U, f (x+p) = f x) → Ev (Function.Periodic b p)

end Route

/-- Given a slow amplitude f, find b with demodulated residual K f,
up to a prescribed negative-power error. (Thus we can cancel such
a residual by subtracting the modulated b.) No leakage to a
backward-stable open region of silence. -/
class SolverAPI : Prop where
  solve {ι : Type} [Fintype ι] {r : Route ι}
      {m : ℕ} (k n : ℕ) (hm : k + 2*n + 8 ≤ m) (hr : r.OK m) {f : Hy (Wave ι)}
      (hf : LocalJet r.U m 1 f) :
    ∃ b : Hy (Wave ι), r.Correction f b k n
  accelerator_bound {ι : Type} [Fintype ι] {k : ℕ} {A : Hy ℝ}
      {φ : Hy (V 4 → ℝ)} {l : Hy (V 4 → LC ι ℝ)}
      {a : Hy (Wave ι)} {x : Hy (V 4)}
      (hp : JetAt .base (k+2) 1 φ x) (hl : JetAt .base k 1 l x)
      (he : Ev (∀ᶠ y in 𝓝 x, symb (l y).a (grad φ y) = 0))
      (ha : JetAt .base (k+2) A a x) :
    JetAt .base k (K * A) (accelerator φ l a) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus
