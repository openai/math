module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.Core.SecondFoundryGateAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCarvePayload
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.CarveStereo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Interp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Null-plane spanning for gate tests

Our readings in the `Foundry` are metric-jet projections. We first give
an elementary duality proof that the corresponding flat-space projections
of plane symbols span, in each individual degree (`annihilator_zero`).
We then assemble all the rows, allowing a set of harmonics (`sound_span`).
This is needed in `Strike` (nonlinear steering) and for linear cluster columns.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.Core

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open scoped TensRing

/-!
## Flat annihilator problem

This is the crucial point of the gate mechanism (Foundry.2). We give
an elementary real-variable proof for our metric-jet version.

Suppose a functional on readings annihilates plane symbols for wave
covectors in a relatively open patch of the null cone. Via the definition
of readings it corresponds to a target tensor; suppose its homogeneous
degree is `m ≥ 2`. The perpendicular-to-gauge condition says that
as a metric field `H(x)` it is in radial gauge. The linear Ricci equation
then shows it has zero trace, divergence, and box. Testing against plane
waves of covector `x` says that both-tangential components of `H(x)`
vanish there.

On the cone patch, divergence and homogeneity now give successively that
components with one tangential index, then all components vanish. Finally
each component is a homogeneous wave vanishing on the patch, so all its
partials up to degree `m` vanish there as well, giving zero. Both steps
use the same elementary radial-divergence identity.
-/

section
open scoped Est PD Price

open Set Filter Topology

def q (a : I) (x : X 4) : ℝ := ∑ i, η a i * x i

theorem q_reg (a : I) (x : X 4) : CAt ⊤ (q a) x := by unfold q; est

theorem q_pd (x : X 4) (a b : I) : pd b (q a) x = η a b := by
  unfold q
  pdiff
  simp only [axis_apply]
  tens_ring

def Q (x : X 4) : ℝ := η.bil x x

theorem Q_pd (x : X 4) (a : I) : pd a Q x = 2 * q a x := by
  unfold Q q Mat.bil
  pdiff
  simp only [axis_apply]
  tens_ring [η_symm]

/-- Relatively open patch of the punctured null cone. -/
structure Patch (s : Set (X 4)) : Prop where
  nonzero {x} : x ∈ s → x ≠ 0
  null {x} : x ∈ s → Q x = 0
  neigh {x} : x ∈ s → ∀ᶠ y in 𝓝 x, Q y = 0 → y ∈ s

variable {s : Set (X 4)} {x : X 4}

theorem Patch.tangent (hs : Patch s) (hx : x ∈ s)
    {f : X 4 → ℝ} (hr : CAt ⊤ f x) (hf : ∀ y ∈ s, f y = 0) (a c : I) :
    q c x * pd a f x = q a x * pd c f x := by
  have hex : IsLocalExtrOn f {y | Q y = Q x} x := by
    left
    refine eventually_nhdsWithin_iff.mpr ((hs.neigh hx).mono ?_)
    intro y hy he
    rw [hf x hx, hf y (hy (he.trans (hs.null hx)))]
  have hQ : CAt ⊤ Q x := by unfold Q Mat.bil; est
  obtain ⟨r, t, hne, h⟩ := hex.exists_multipliers_of_hasStrictFDerivAt_1d
    (hQ.hasStrictFDerivAt (by simp)) (hr.hasStrictFDerivAt (by simp))
  have eq (i : I) : r * (2 * q i x) + t * pd i f x = 0 := by
    rw [← Q_pd]
    exact DFunLike.congr_fun h (axis _ i)
  have hor : r ≠ 0 ∨ t ≠ 0 :=
    not_and_or.mp (fun h => hne (Prod.ext h.1 h.2))
  rcases hor with hr | ht
  · apply mul_left_cancel₀ hr
    tens_ring [eq]
  · apply mul_left_cancel₀ ht
    tens_ring [eq]

theorem η_inv (a b : I) :
    ∑ i, η a i * η i b = if a = b then 1 else 0 := by
  simpa only [η, mink_inv] using Mat.mm_inv_sum η_det a b

theorem raise_q (x : X 4) (a : I) :
    ∑ b, η a b * q b x = x a := by
  unfold q
  tens_ring [η_inv]

theorem q_null (hx : Q x = 0) : ∑ a, x a * q a x = 0 := by
  unfold q
  unfold Q Mat.bil at hx
  tens_ring [hx]

/-- Radial-divergence identity. `F` is homogeneous, divergence-free, annihilates
the radius on the patch (and has an additional law `hrd` giving behavior normal
to the cone). If proportional to the conormal there, it must actually vanish.

Apply a rotational derivative tangent to the cone to a vanishing component of
`q ∧ F` and take a trace. Both the gradient of a homogeneous wave vanishing on
the patch and various radial fields constructed from the tensor will fit. -/
theorem Patch.kill (hs : Patch s) (hx : x ∈ s)
    (F : I → X 4 → ℝ) (m l : ℝ) (hm : m + l + 2 ≠ 0)
    (hreg : ∀ a, CAt ⊤ (F a) x)
    (hrad : ∑ a, x a * F a x = 0)
    (hrd : ∀ c, ∑ a, x a * pd c (F a) x = l * F c x)
    (hom : ∀ c, ∑ a, x a * pd a (F c) x = m * F c x)
    (hdiv : ∑ a, ∑ b, η a b * pd b (F a) x = 0)
    (hpar : ∀ y ∈ s, ∀ a c, q c y * F a y = q a y * F c y)
    (a : I) : F a x = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, q c x ≠ 0 := by
    by_contra! h
    apply hs.nonzero hx
    funext i
    simp only [Pi.zero_apply]
    rw [← raise_q x i]
    simp [h]
  let D (i : I) (y : X 4) := q c y * F i y - q i y * F c y
  have hQ (i : I) := q_reg i x
  have e : (m + l + 2) * q c x * F c x = 0 := calc
    _ = ∑ i, ∑ j, η i j * (q j x * pd c (D i) x - q c x * pd j (D i) x) := by
      unfold D
      pdiff
      tens_ring [q_pd x, η_symm, η_inv, raise_q x, q_null (hs.null hx), hrad, hrd, hom, hdiv]
    _ = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [hs.tangent hx (by est)
        (fun y hy => sub_eq_zero.mpr (hpar y hy i c)) c j, sub_self, mul_zero]
  have ec := (mul_eq_zero.mp e).resolve_left (mul_ne_zero hm hc)
  apply mul_left_cancel₀ hc
  rw [hpar x hx a c, ec, mul_zero, mul_zero]

theorem Patch.kill_radial (hs : Patch s) (hx : x ∈ s)
    (F : I → X 4 → ℝ) (m : ℝ) (hm : 0 < m)
    (hreg : ∀ a, CAt ⊤ (F a) x)
    (hrad : ∀ y, ∑ a, y a * F a y = 0)
    (hom : ∀ c, ∑ a, x a * pd a (F c) x = m * F c x)
    (hdiv : ∑ a, ∑ b, η a b * pd b (F a) x = 0)
    (hpar : ∀ y ∈ s, ∀ a c, q c y * F a y = q a y * F c y)
    (a : I) : F a x = 0 := by
  refine hs.kill hx F m (-1) (by price) hreg (hrad x) ?_ hom hdiv hpar a
  intro c
  have e := congrArg (fun f => pd c f x) (funext hrad)
  pdiff at e
  simp only [axis_apply] at e
  tens_ring [e]

theorem pd_eq {f g : X 4 → ℝ} (x : X 4) (i : I) (h : ∀ y, f y = g y) :
    pd i f x = pd i g x :=
  congrArg (fun f => pd i f x) (funext h)

def Euler (m : ℝ) (f : X 4 → ℝ) : Prop :=
  ∀ y, ∑ a, y a * pd a f y = m * f y

theorem Euler.deriv {m : ℝ} {f : X 4 → ℝ} (hf : Euler m f)
    (hr : ∀ y, CAt ⊤ f y) (i : I) : Euler (m-1) (pd i f) := by
  intro x
  have e := pd_eq x i hf
  pdiff at e
  simp only [axis_apply] at e
  tens_ring [fun i j => pd_comm i j ((hr x).lower le_top), e]

def Wave (f : X 4 → ℝ) : Prop :=
  ∀ y, ∑ a, ∑ b, η a b * pd b (pd a f) y = 0

theorem Wave.deriv {f : X 4 → ℝ} (hf : Wave f)
    (hr : ∀ y, CAt ⊤ f y) (i : I) : Wave (pd i f) := by
  intro x
  have e := pd_eq x i hf
  pdiff at e
  have perm (a b : I) : pd b (pd a (pd i f)) x = pd i (pd b (pd a f)) x :=
    pds_perm (List.perm_append_comm (l₁ := [b, a]) (l₂ := [i]))
      ((hr x).lower le_top)
  tens_ring [perm, e]

/-- Uniqueness for homogeneous scalar waves. -/
theorem Patch.wave_zero (hs : Patch s) (hx : x ∈ s) (k : ℕ)
    {f : X 4 → ℝ} (hr : ∀ y, CAt ⊤ f y) (he : Euler k f) (hw : Wave f)
    (hf : ∀ y ∈ s, f y = 0) : htape k f x = 0 := by
  induction k generalizing f with
  | zero =>
    funext a
    simpa [htape] using hf x hx
  | succ k ih =>
    have hm (i : I) : Euler k (pd i f) := by simpa using he.deriv hr i
    refine HTape.ext_slice fun i => ?_
    rw [slice_htape ((hr x).lower le_top)]
    refine ih (by intro; est) (hm i) (hw.deriv hr i) fun y hy => ?_
    refine hs.kill hy (fun i => pd i f) k k (by price) (by intro; est) ?_ ?_
      (fun i => hm i y) (hw y) (fun z hz => hs.tangent hz (hr z) hf) i
    · rw [he y, hf y hy, mul_zero]
    · intro i
      tens_ring [hm i y, fun i j => pd_comm i j ((hr y).lower le_top)]

/-- Smooth radial-gauge homogeneous solution of linear Ricci. -/
structure RadVac (m : ℝ) (u : I → I → X 4 → ℝ) : Prop where
  pos : 0 < m
  reg : ∀ i j x, CAt ⊤ (u i j) x
  symm : ∀ x i j, u i j x = u j i x
  hom : ∀ i j, Euler m (u i j)
  radial : ∀ x j, ∑ i, x i * u i j x = 0
  vac : ∀ x i j, ∑ r, ∑ s, η r s * (
    pd i (pd r (u j s)) x + pd j (pd r (u i s)) x -
    pd s (pd r (u i j)) x - pd j (pd i (u r s)) x) = 0

namespace RadVac

variable {m : ℝ} {u : I → I → X 4 → ℝ}
variable (h : RadVac m u)
include h

theorem symm1 (x : X 4) (k i j : I) :
    pd k (u i j) x = pd k (u j i) x :=
  pd_eq x k fun y => h.symm y i j

theorem radial1 (x : X 4) (i j : I) :
    ∑ a, x a * pd i (u a j) x = - u i j x := by
  have hr := h.reg
  have e := pd_eq x i fun y => h.radial y j
  pdiff at e
  simp only [axis_apply] at e
  tens_ring [e]

theorem radial2 (x : X 4) (k i j : I) :
    ∑ a, x a * pd k (pd i (u a j)) x =
      - pd k (u i j) x - pd i (u k j) x := by
  have hr := h.reg
  have e := pd_eq x k fun y => h.radial1 y i j
  pdiff at e
  simp only [axis_apply] at e
  tens_ring [e]

theorem div_trace (x : X 4) (j : I) :
    ∑ r, ∑ s, η r s * pd r (u s j) x = ∑ r, ∑ s, η r s * pd j (u r s) x := by
  apply mul_left_cancel₀ (ne_of_gt h.pos)
  rw [← sub_eq_zero]
  calc
    _ = ∑ i, x i * ∑ r, ∑ s, η r s * (
        pd i (pd r (u j s)) x + pd j (pd r (u i s)) x -
        pd s (pd r (u i j)) x - pd j (pd i (u r s)) x) := by
      tens_ring [η_symm, h.symm1 x, h.radial2 x,
        fun i j r s => pd_comm i j ((h.reg r s x).lower le_top),
        fun i j a => (h.hom i j).deriv (h.reg i j) a x]
    _ = 0 := Finset.sum_eq_zero fun i _ => by rw [h.vac x i j, mul_zero]

theorem trace_zero (x : X 4) :
    ∑ r, ∑ s, η r s * u r s x = 0 := by
  apply mul_left_cancel₀ (show m + 1 ≠ 0 by price only [h.pos])
  calc
    _ = ∑ j, x j * (∑ r, ∑ s, η r s * pd j (u r s) x -
          ∑ r, ∑ s, η r s * pd r (u s j) x) := by
      tens_ring [h.symm1 x, h.radial1 x, fun r s => h.hom r s x]
    _ = (m + 1) * 0 := by
      rw [mul_zero]
      exact Finset.sum_eq_zero fun j _ => by rw [h.div_trace x j, sub_self, mul_zero]

theorem trace_zero1 (x : X 4) (i : I) :
    ∑ r, ∑ s, η r s * pd i (u r s) x = 0 := by
  have hr := h.reg
  have e := pd_eq x i h.trace_zero
  pdiff at e
  tens_ring [e]

theorem div_zero (x : X 4) (j : I) :
    ∑ r, ∑ s, η r s * pd r (u j s) x = 0 := by
  tens_ring [h.symm1 x, h.div_trace x j, h.trace_zero1 x j]

theorem wave (i j : I) : Wave (u i j) := by
  intro x
  have hr := h.reg
  have e₁ := pd_eq x i fun y => h.div_zero y j
  have e₂ := pd_eq x j fun y => h.div_zero y i
  have e₃ := pd_eq x j fun y => h.trace_zero1 y i
  pdiff at e₁ e₂ e₃
  tens_ring [h.vac x i j, e₁, e₂, e₃]

end RadVac

/-- Flat linear Lorenz symbol condition. -/
@[expose] public def Lorenz (x : X 4) (A : Mat 4) : Prop :=
  ∀ c, ∑ a, ∑ b, η a b * (x a * A b c - x c * A a b / 2) = 0

namespace RadVac

variable {m : ℝ} {u : I → I → X 4 → ℝ}
variable (h : RadVac m u)
include h

def Orth (_ : RadVac m u) (x : X 4) : Prop :=
  ∀ A : Mat 4, A.Symm → Lorenz x A → (∑ i, ∑ j, u i j x * A i j) = 0

/-- Test with the trace reversal of the symmetric product. -/
theorem tangential (ho : h.Orth x) (v w : X 4)
    (hv : ∑ i, q i x * v i = 0) (hw : ∑ i, q i x * w i = 0) :
    ∑ i, ∑ j, u i j x * v i * w j = 0 := by
  let A : Mat 4 := fun i j => v i * w j + v j * w i - η i j * η.bil v w
  have hs : A.Symm := fun i j => by unfold A; tens_ring [η_symm]
  have hl : Lorenz x A := by
    intro c
    unfold q at hv hw
    unfold A Mat.bil
    tens_ring [η_symm, η_inv, hv, hw]
  have e := ho A hs hl
  unfold A at e
  tens_ring [h.symm x, e, h.trace_zero x]

theorem tangential2 (ho : h.Orth x) (a b i j : I) :
    q b x * (q i x * u j a x - q j x * u i a x) =
      q a x * (q i x * u j b x - q j x * u i b x) := by
  let v (i j : I) : X 4 := fun k =>
    q i x * (if k = j then 1 else 0) - q j x * (if k = i then 1 else 0)
  have hv (i j : I) : ∑ k, q k x * v i j k = 0 := by unfold v; tens_ring
  have e := h.tangential ho _ _ (hv i j) (hv b a)
  unfold v at e
  tens_ring [e]

theorem tangential1 (hs : Patch s) (ho : ∀ y ∈ s, h.Orth y) (hx : x ∈ s) (i j k : I) :
    q i x * u j k x = q j x * u i k x := by
  have hr := h.reg
  have hq (a : I) := q_reg a x
  apply sub_eq_zero.mp
  refine hs.kill_radial hx (fun k y => q i y * u j k y - q j y * u i k y)
    (m+1) (by price only [h.pos]) (by intro; est) ?_ ?_ ?_
    (fun y hy a b => h.tangential2 (ho y hy) a b i j) k
  · intro y
    tens_ring [h.symm y, h.radial y]
  · intro c
    have he (i : I) : ∑ a, x a * η i a = q i x := by unfold q; tens_ring
    pdiff
    tens_ring [q_pd x, he, fun i j => h.hom i j x]
  · pdiff
    tens_ring [q_pd x, η_symm, η_inv, h.symm x, h.div_zero x]

theorem patch_zero (hs : Patch s) (ho : ∀ y ∈ s, h.Orth y) (hx : x ∈ s) (i j : I) :
    u i j x = 0 := by
  refine hs.kill_radial hx (fun i => u i j) m h.pos (fun i => h.reg i j x)
    (fun y => h.radial y j) (fun i => h.hom i j x) ?_
    (fun _ hy a b => h.tangential1 hs ho hy b a j) i
  tens_ring [η_symm, h.symm1 x, h.div_zero x]

end RadVac

variable {k : ℕ}

def entry (h : H k) (i j : I) : HTape I ℝ k := fun a => h a i j

theorem entry_symm {h : H k} (hh : h.Symm) (i j : I) : (entry h i j).Symm :=
  fun _ _ hp => congrArg (fun A => A i j) (hh hp)

/-- Interpret metric coefficient as homogeneous field. -/
def emit (h : H k) (i j : I) : X 4 → ℝ :=
  (entry h i j).eval

theorem emit_eq (h : H k) (x : X 4) (i j : I) :
    emit h i j x = h.eval x i j := by
  simp only [emit, HTape.eval, entry, Pi.smul_apply, Finset.sum_apply]

theorem hom_eval {t : HTape I ℝ (k+1)} (ht : t.Symm) :
    Euler (k+1 : ℕ) t.eval := by
  intro x
  simp only [HTape.pd_eval ht]
  rw [t.eval_succ, Nat.cast_add, Nat.cast_one, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]
  rfl

theorem emit_pd {h : H (k+1)} (hh : h.Symm) (i j a : I) :
    pd a (emit h i j) = emit (h.slice a) i j :=
  funext fun x => HTape.pd_eval (entry_symm hh i j) x a

theorem emit_vac {h : H (k+2)} (hh : h ∈ target k) :
    RadVac (k+2 : ℕ) (emit h) := by
  obtain ⟨hr, he⟩ := (target_iff _).mp hh
  refine ⟨by positivity, fun i j => HTape.cAt_eval _, ?_,
    fun i j => hom_eval (entry_symm hr.symm i j), ?_, ?_⟩
  · intro x i j
    rw [emit_eq, emit_eq]
    exact hr.eval_symm x i j
  · intro x j
    simpa only [emit_eq] using hr.radial x j
  · intro x i j
    simp only [emit_pd hr.symm, emit_pd (hr.symm.slice _)]
    calc
      _ = emit (linRic h) i j x := by
        unfold emit HTape.eval entry linRic
        tens_ring!
      _ = 0 := by
        rw [he]
        simp [emit, HTape.eval, entry]

theorem zero_on_patch (hs : Patch s) (hx : x ∈ s)
    {h : H (k+2)} (hh : h ∈ target k)
    (ho : ∀ y ∈ s, ∀ A : Mat 4, A.Symm → Lorenz y A →
      pair h (HTape.pure (k+2) y A) = 0) :
    h = 0 := by
  have v := emit_vac hh
  have hoc (y : X 4) (hy : y ∈ s) : v.Orth y := by
    intro A ha hl
    simp only [emit_eq, eval_pair, ho y hy A ha hl, mul_zero]
  funext a i j
  have e : entry h i j = 0 := by
    rw [← HTape.htape_eval (entry_symm ((target_iff _).mp hh).1.symm i j) x]
    exact hs.wave_zero hx _ (v.reg i j) (v.hom i j) (v.wave i j)
      (fun y hy => v.patch_zero hs hoc hy i j)
  exact congrFun e a

theorem transpose {E : Type} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin k) ℝ E) (C : X k →ₗ[ℝ] ℝ) :
    ∃ v : E, (∀ p : E →ₗ[ℝ] ℝ, p v = C (fun i => p (b i))) ∧ (v = 0 → C = 0) := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let coord : Module.Dual ℝ E ≃ₗ[ℝ] X k := (b.constr ℝ).symm
  obtain ⟨v, eq⟩ := (Module.evalEquiv ℝ E).surjective (C.comp coord.toLinearMap)
  have e (p : Module.Dual ℝ E) : p v = C (coord p) := LinearMap.congr_fun eq p
  refine ⟨v, e, fun hv => LinearMap.ext fun x => ?_⟩
  obtain ⟨p, rfl⟩ := coord.surjective x
  rw [← e, hv, p.map_zero]
  rfl

theorem dual_target (C : X (rowRank k) →ₗ[ℝ] ℝ) :
    ∃ h ∈ target k, (∀ g, pair h g = C (sense g)) ∧ (h = 0 → C = 0) := by
  obtain ⟨h, e, back⟩ := transpose (basis k) C
  exact ⟨h, h.2, fun g => e ((pairL g).comp (target k).subtype), fun hz => back (Subtype.ext hz)⟩

/-- No nonzero row functional annihilates all Lorenz plane symbols in a patch. -/
public theorem annihilator_zero (hx : η.bil x x = 0) (hne : x ≠ 0)
    (C : X (rowRank k) →ₗ[ℝ] ℝ)
    (hp : ∀ᶠ y in 𝓝 x, η.bil y y = 0 →
      ∀ A : Mat 4, A.Symm → Lorenz y A →
      C (sense (HTape.pure (k+2) y A)) = 0) :
    C = 0 := by
  obtain ⟨t, ht, op, hxt⟩ := mem_nhds_iff.mp (hp.and (eventually_ne_nhds hne))
  have hs : Patch (t ∩ {y | Q y = 0}) :=
    ⟨fun hy => (ht hy.1).2, fun hy => hy.2,
      fun hy => (op.eventually_mem hy.1).mono fun _ he hq => ⟨he, hq⟩⟩
  obtain ⟨h, hh, eq, back⟩ := dual_target C
  exact back (zero_on_patch hs (x := x) ⟨hxt, hx⟩ hh fun _ hy A ha hl =>
    (eq _).trans ((ht hy.1).1 hy.2 A ha hl))

end

section

open Filter Topology ER Carve

variable {d k : ℕ}

/-! ## The principal symbol of readings -/

@[expose] public section

def soundCoord (g : Mat 4) (x : Tower d) (a : Coord d) : ℝ :=
  probeL g (floorJet x (j := a.1.val+2) (by have := a.1.isLt; omega)) a.2

/-- Principal part map on towers — what we hear at high frequency. -/
def sound (g : Mat 4) : Tower d →ₗ[ℝ] X (rank d) where
  toFun x i := soundCoord g x (idx d i)
  map_add' x y := by
    funext i
    simp only [soundCoord, floorJet, Pi.add_apply, map_add]
  map_smul' r x := by
    funext i
    simp only [soundCoord, floorJet, Pi.smul_apply, map_smul, RingHom.id_apply]

theorem sound_subidx (g : Mat 4) (x : Tower d)
    (h : k+2 ≤ d) (i : Fin (rowRank k)) :
    sound g x (subidx h i) = probeL g (floorJet x h) i := by
  change soundCoord g x (idx d _) = _
  rw [idx_subidx]
  rfl

end

/-! ## Vandermonde separation -/

def block (h : k+2 ≤ d) : X (rowRank k) →ₗ[ℝ] X (rank d) where
  toFun x := ∑ i, Pi.single (subidx h i) (x i)
  map_add' _ _ := by simp only [Pi.add_apply, Pi.single_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, Pi.single_smul, Finset.smul_sum, RingHom.id_apply]

theorem block_def (h : k+2 ≤ d) (x : X (rowRank k)) :
    block h x = ∑ i, Pi.single (subidx h i) (x i) := rfl

theorem block_here (h : k+2 ≤ d) (x : X (rowRank k)) (i : Fin (rowRank k)) :
    block h x (subidx h i) = x i := by
  have hi : Function.Injective (subidx h) := fun a b hab =>
    eq_of_heq (Sigma.mk.inj ((idx d).symm.injective hab)).2
  simp [block_def, Finset.sum_apply, Pi.single_apply, hi.eq_iff]

theorem block_else {l : ℕ} (ne : k ≠ l) (h : k+2 ≤ d) (x : X (rowRank k))
    (h' : l+2 ≤ d) (i : Fin (rowRank l)) :
    block h x (subidx h' i) = 0 := by
  have hne (a : Fin (rowRank k)) : subidx h' i ≠ subidx h a := fun eq =>
    ne (congrArg (fun v => v.1.val) ((idx d).symm.injective eq.symm))
  simp [block_def, Finset.sum_apply, hne]

theorem top_of_blocks (S : Submodule ℝ (X (rank d)))
    (hs : ∀ (k : ℕ) (h : k+2 ≤ d), S.comap (block h) = ⊤) :
    S = ⊤ := by
  refine top_unique fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine S.sum_mem fun i _ => ?_
  obtain ⟨k, h, j, rfl⟩ := cover i
  generalize x (subidx h j) = a
  have hm : Pi.single j a ∈ S.comap (block h) := by rw [hs]; trivial
  have hm' : block h (Pi.single j a) ∈ S := hm
  rw [block_def, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun i _ ne => by rw [Pi.single_eq_of_ne ne, Pi.single_zero]), Pi.single_eq_same] at hm'
  exact hm'

theorem sound_tone (g : Mat 4) (w : ℝ) (q : X 4) (v : Ten ℝ) (c : ℂ)
    (h : k+2 ≤ d) (i : Fin (rowRank k)) :
    sound g (tone d w q v c) (subidx h i) =
      w ^ (k+2) * ((c * Complex.I ^ (k+2)).re *
        probeL g (HTape.pure (k+2) q (unpack v)) i) := by
  rw [sound_subidx]
  simp only [floorJet, tone, planeJet, mul_pow, ← mul_assoc, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    map_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Extract the `k`-th row block from all harmonic tones of a single direction
and polarization. -/
theorem tone_extract (S : Submodule ℝ (X (rank d)))
    (g : Mat 4) (q : X 4) (v : Ten ℝ)
    (hs : ∀ (j : Fin d) (c : ℂ), sound g (tone d (harmonic j) q v c) ∈ S)
    (h : k+2 ≤ d) :
    probeL g (HTape.pure (k+2) q (unpack v)) ∈ S.comap (block h) := by
  let z (j : Fin (d+1)) : ℝ := 2 * ↑j.val
  have hz : Function.Injective z := fun _ _ he => Fin.ext
    (Nat.cast_injective (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) he))
  let c := (Complex.I ^ (k+2))⁻¹
  let b : Fin (d+1) := ⟨k+2, by omega⟩
  have hm : ∑ j, Poly.dual z b j • sound g (tone d (z j) q v c) ∈ S := by
    refine S.sum_mem fun j _ => S.smul_mem _ ?_
    refine Fin.cases ?_ (fun l => ?_) j
    · have e : sound g (tone d (z 0) q v c) = 0 := by
        funext i
        obtain ⟨_, _, _, rfl⟩ := cover i
        rw [sound_tone]
        simp [z]
      rw [e]
      exact S.zero_mem
    · have e : z l.succ = (harmonic l : ℝ) := by simp [z, harmonic]
      rw [e]
      exact hs l c
  -- Dual Vandermonde gives a single surviving row.
  refine (S.mem_comap).mpr ?_
  convert hm using 1
  funext i
  obtain ⟨l, r, j, rfl⟩ := cover i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sound_tone]
  simp_rw [← mul_assoc]
  have e := Poly.dual_mono hz b ⟨l+2, by omega⟩
  change (∑ j, Poly.dual z b j * z j ^ (l+2)) = _ at e
  rw [← Finset.sum_mul, ← Finset.sum_mul, e]
  by_cases he : k = l
  · subst l
    rw [block_here, ite_eq_left (by rfl)]
    simp [c]
  · have ne : b ≠ ⟨l+2, by omega⟩ := fun h => he (Nat.add_right_cancel (congrArg Fin.val h))
    rw [block_else he, ite_eq_right ne, zero_mul, zero_mul]

/-! ## Polarizations and coordinates -/

/-- One row's plane symbol (at unit harmonic, without phase factor). -/
def pureProbe (k : ℕ) (g : Mat 4) (q : X 4) : Ten ℝ →ₗ[ℝ] X (rowRank k) :=
  (probeL g).toLinearMap.comp
    ({ toFun v := HTape.pure _ q (unpack v)
       map_add' a b := funext fun _ => smul_add _ (unpack a) (unpack b)
       map_smul' r a := funext fun _ => smul_comm (_ : ℝ) r (unpack a) } :
        Ten ℝ →ₗ[ℝ] H (k+2))

theorem pull_pure (F : Mat 4) (k : ℕ) (q : X 4) (A : Mat 4) :
    pull F (HTape.pure k q A) = HTape.pure k (F.tp.mv q) (A.pull F) := by
  funext a
  unfold pull
  rw [HTape.pre_pure, HTape.pure, HTape.pure, Mat.smul_pull]
  rfl

theorem pureProbe_eq (k : ℕ) (g : Mat 4) (q : X 4) (v : Ten ℝ) :
    pureProbe k g q v =
      sense (HTape.pure (k+2) ((frame g).tp.mv q) (Mat.pull (unpack v) (frame g))) := by
  rw [← pull_pure]
  rfl

theorem pull_symMul (F : Mat 4) (q b : X 4) :
    Mat.pull (unpack (Raw.symMul q b)) F =
      fun i j => F.tp.mv q i * ((half : ℝ) • F.tp.mv b) j +
        F.tp.mv q j * ((half : ℝ) • F.tp.mv b) i := by
  funext i j
  simp only [Mat.pull, Mat.mm, Mat.tp, Mat.mv, Raw.symMul, Pi.smul_apply, unpack_pack]
  tens_ring

theorem pureProbe_symMul (k : ℕ) (g : Mat 4) (q b : X 4) :
    pureProbe k g q (Raw.symMul q b) = 0 := by
  rw [pureProbe_eq, pull_symMul, ← gauge_pure]
  exact sense_gauge _ (HTape.pure_symm ..)

theorem pureProbe_smul (k : ℕ) (g : Mat 4) (q : X 4) (r : ℝ) (v : Ten ℝ) :
    pureProbe k g (r • q) v = (r ^ (k+2)) • pureProbe k g q v := by
  have e : HTape.pure (k+2) (r • q) (unpack v) = r ^ (k+2) • HTape.pure (k+2) q (unpack v) := by
    funext a
    simp only [HTape.pure, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_smul]
  change probeL g (HTape.pure (k+2) _ _) = _ • probeL g (HTape.pure (k+2) _ _)
  rw [e, map_smul]

def cf (g : Ten ℝ) := Mat.coframe (unpack g)

variable {g : Ten ℝ}

theorem cf_dual (hg : Temporal (unpack g)) :
    (Mat.inv (unpack g)).pull (cf g).tp = η := by
  have e := congrArg Mat.inv hg.pull_coframe_inv
  rw [Mat.inv_pull, Mat.inv_inv hg.det_coframe_pos.ne', mink_inv] at e
  exact e

theorem cf_bil (hg : Temporal (unpack g)) (x : X 4) :
    (Mat.inv (unpack g)).bil ((cf g).tp.mv x) ((cf g).tp.mv x) = η.bil x x := by
  rw [← Mat.pull_bil, cf_dual hg]

theorem cf_lorenz (hg : Temporal (unpack g)) {x : X 4} {A : Mat 4}
    (ha : A.Symm) (hl : Lorenz x A) (r : ℝ) :
    Raw.symC (invTen g) (r • (cf g).tp.mv x) (pack (A.pull (cf g))) = 0 := by
  funext i
  simp only [Raw.symC, Pi.sub_apply, Pi.smul_apply, Raw.mv, Raw.tr, invTen_unpack,
    unpack_pack_eq (ha.pull (cf g)), Pi.zero_apply]
  rw [show (half : ℝ) = 1/2 by norm_num [half]]
  have e := congrFun₂ (cf_dual hg)
  unfold Lorenz at hl
  simp only [Mat.pull, Mat.mv, Mat.mm, Mat.tp] at e ⊢
  tens_ring [η_symm, ha, hl, e]

theorem pureProbe_cf (k : ℕ) (hg : Temporal (unpack g)) (x : X 4) {A : Mat 4} (ha : A.Symm) :
    pureProbe k (unpack g) ((cf g).tp.mv x) (pack (A.pull (cf g))) =
      sense (HTape.pure (k+2) x A) := by
  rw [pureProbe_eq, unpack_pack_eq (ha.pull _)]
  have hd := hg.det_coframe_pos.ne'
  unfold cf frame
  rw [Mat.pull_inv_cancel _ hd, ← Mat.mm_mv, ← Mat.tp_mm, Mat.mm_inv hd,
    Mat.tp_one, Mat.one_mv]

theorem stereo_probe (hg : Temporal (unpack g))
    {q : X 4} (hq : (Mat.inv (unpack g)).bil q q = 0) (hne : q ≠ 0)
    {v : Fin 2 → Ten ℝ} (hv : Stereo g q v)
    (S : Submodule ℝ (X (rowRank k)))
    (hs : ∀ i, pureProbe k (unpack g) q (v i) ∈ S)
    {t : Ten ℝ} (ht : Raw.symC (invTen g) q t = 0) :
    pureProbe k (unpack g) q t ∈ S := by
  have quad : Raw.quad (invTen g) q = 0 := by
    unfold Raw.quad Raw.bil
    rw [invTen_unpack]
    exact hq
  obtain ⟨a, b, rfl⟩ := hv.span hg quad hne ht
  rw [map_add, pureProbe_symMul, add_zero, map_sum]
  exact S.sum_mem fun i _ => by rw [map_smul]; exact S.smul_mem _ (hs i)

/-- The sound symbols span from any open sky patch with two polarizations. -/
public theorem sound_span (hg : Temporal (unpack g)) {ξ : X 4}
    (hne : ξ ≠ 0) (hx : (Mat.inv (unpack g)).bil ξ ξ = 0)
    (S : Submodule ℝ (X (rank d)))
    (hs : ∀ᶠ q in 𝓝 ξ, (Mat.inv (unpack g)).bil q q = 0 →
      ∃ (a : ℝ) (v : Fin 2 → Ten ℝ), a ≠ 0 ∧ Stereo g (a • q) v ∧
        ∀ (i : Fin 2) (j : Fin d) (c : ℂ),
        sound (unpack g) (tone d (harmonic j) (a • q) (v i) c) ∈ S) :
    S = ⊤ := by
  refine top_of_blocks S fun k h => Submodule.dualAnnihilator_eq_bot_iff.mp ?_
  refine bot_unique fun C hC => ?_
  have hd : (cf g).tp.det ≠ 0 := (Mat.det_tp _).symm ▸ hg.det_coframe_pos.ne'
  obtain ⟨y, rfl⟩ := Mat.mv_surjective hd ξ
  have hy : y ≠ 0 := by rintro rfl; simp at hne
  rw [cf_bil hg] at hx
  -- Use the row-wise spanning criterion in flat coordinates.
  refine Submodule.mem_bot _ |>.mpr (annihilator_zero hx hy C ?_)
  have hc : ContinuousAt (cf g).tp.mv y := (cf g).tp.clm.continuous.continuousAt
  filter_upwards [hc (hs.and (eventually_ne_nhds hne))] with x hp
  intro hox A ha hl
  have hq := (cf_bil hg x).trans hox
  obtain ⟨a, v, hne', hv, hvS⟩ := hp.1 hq
  rw [← pureProbe_cf k hg x ha]
  -- Reduce an arbitrary Lorenz symbol to a Stereo pair.
  refine (Submodule.mem_dualAnnihilator _).mp hC _ ?_
  rw [← Submodule.smul_mem_iff _ (pow_ne_zero (k+2) hne'), ← pureProbe_smul]
  exact stereo_probe hg (by rw [Mat.bil_smul_left, Mat.bil_smul_right, hq]; simp)
    (smul_ne_zero hne' hp.2) hv _
    (fun i => tone_extract S _ _ _ (hvS i) h) (cf_lorenz hg ha hl a)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.Core
