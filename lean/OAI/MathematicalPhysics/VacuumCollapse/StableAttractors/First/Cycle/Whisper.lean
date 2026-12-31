module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Ice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import Mathlib.Analysis.Normed.Module.HahnBanach

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

open scoped Accelerate
open Filter Topology Red

/-!
# Transport inversion near zero drift

On punctured space (sphere by sphere), consider
`res u = u + A u + d u (v)` where A, v are tiny through k derivatives and v tangent.
If this is tiny through k derivatives then so is u (`solve`).

Proof: estimate values at a maximum. Differentiate the equation to improve
the derivative count — the matrix term lets the induction absorb all the
top-order terms.

Apply after subtracting off the expected limit (`whisper`).
-/

open DifferentiableAt

namespace Whisper
open Extensions
open scoped FastCLM
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem atMax {u : X 3 → E} {x v : X 3} {a : E →L[ℝ] E}
    (hx : x ≠ 0) (du : DifferentiableAt ℝ u x)
    (mx : ∀ y, len y = len x → ‖u y‖ ≤ ‖u x‖)
    (hv : ang x ⬝ᵥ v = 0) (ha : ‖a‖ < 1 / 2) :
    ‖u x‖ ≤ 2 * ‖u x + a (u x) + fderiv ℝ u x v‖ := by
  obtain ⟨L, onorm, e⟩ := exists_dual_vector'' ℝ (u x)
  change L (u x) = ‖u x‖ at e
  have le z : L z ≤ ‖z‖ := le_trans (le_abs_self _)
    ((L.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) onorm))
  let p := fun t : ℝ => len x • ang (x + t • v)
  have d : HasDerivAt p v 0 := by
    have d := (DifferentiableAt.along_line (differentiableAt_ang hx) v).const_smul (len x)
    rwa [fderiv_ang hx, tanPart_of_dot hv, smul_inv_smul₀ (len_pos.mpr hx).ne'] at d
  have p0 : p 0 = x := by simp [p]
  have dm := L.hasFDerivAt.comp_hasDerivAt 0 (du.along_path d p0)
  have nz : ∀ᶠ t in 𝓝 (0:ℝ), x + t • v ≠ 0 :=
    (show ContinuousAt (fun t : ℝ => x + t • v) 0 by fun_prop).eventually
      (eventually_ne_nhds (by simpa using hx))
  have m : IsLocalMax (fun t => L (u (p t))) 0 := by
    filter_upwards [nz] with t nt
    rw [p0, e]
    exact (le _).trans (mx _ (by simp [p, len_smul, len_ang nt,
      abs_of_pos (len_pos.mpr hx)]))
  have z := m.hasDerivAt_eq_zero dm
  have b := le (u x + a (u x) + fderiv ℝ u x v)
  rw [map_add, map_add, e, z] at b
  have h := le (-(a (u x)))
  rw [map_neg, norm_neg] at h
  linarith only [h, b, a.le_opNorm (u x),
    mul_le_mul_of_nonneg_right ha.le (norm_nonneg (u x))]

def res (u : X 3 → E) (A : X 3 → E →L[ℝ] E) (v : X 3 → X 3) (x : X 3) :=
  u x + A x (u x) + fderiv ℝ u x (v x)

structure Small (k : ℕ∞) (u : ℋ (X 3 → E)) (A : ℋ (X 3 → E →L[ℝ] E))
    (v : ℋ (X 3 → X 3)) : Prop where
  reg : Ev (∀ x ≠ 0, CAt (k+1) u x)
  mat : Frost k A 0
  vec : Frost k v 0
  tan : ∀ x₀ ≠ 0, ∀ x : ℋ (X 3), Cv x x₀ → Ev (ang x ⬝ᵥ v x = 0)
  rhs : Frost k (res u A v) 0

variable {k : ℕ∞} {u : ℋ (X 3 → E)} {A : ℋ (X 3 → E →L[ℝ] E)}
    {v : ℋ (X 3 → X 3)} {x : ℋ (X 3)} {x₀ : X 3}

theorem val (h : Small k u A v) (nx : x₀ ≠ 0) (cx : Cv x x₀) : Cv (u x) 0 := by
  -- Work on a fixed compact annulus around x₀.
  have pos := len_pos.mpr nx
  let S := {y : X 3 | len y ∈ Set.Icc (len x₀ / 2) (len x₀ + 1)}
  have cs : IsCompact S :=
    (isCompact_len_le 3 _).of_isClosed_subset
      (isClosed_Icc.preimage (by fun_prop)) (fun _ h => h.2)
  have ne {y} (hy : y ∈ S) : y ≠ 0 := len_pos.mp ((half_pos pos).trans_le hy.1)
  have mx : Ev (x ∈ S) := (cx.post (f := len) (by fun_prop)).eventually
    (Icc_mem_nhds (half_lt_self pos) (lt_add_one _))
  have m : Ev (∃ y ∈ S, IsMaxOn (fun z => ‖u z‖) S y) := by
    evt [mx, h.reg] with hx r
    exact cs.exists_isMaxOn ⟨_, hx⟩ (fun z hz => (r z (ne hz)).continuousAt.norm.continuousWithinAt)
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp m
  obtain ⟨y₀, my, cy⟩ := exists_cv_mem cs (Ev.and_iff.mp hy).1
  have ny := ne my
  have ha : Ev (‖A y‖ < 1 / 2) := (h.mat _ ny _ cy).val.norm.eventually
    (gt_mem_nhds (by simp))
  have c : Cv (2 * ‖res u A v y‖) 0 := by
    simpa using (h.rhs _ ny _ cy).val.norm.const_mul 2
  refine squeeze_zero_norm' ?_ c
  evt [mx, hy, h.reg, h.tan _ ny _ cy, ha] with hx m r t a
  refine (m.2 hx).trans (atMax (ne m.1) ((r _ (ne m.1)).diff le_add_self) ?_ t a)
  intro z e
  apply m.2
  simpa [S, e] using m.1

open ContinuousLinearMap

/-- New coefficient acting on first derivatives; absorbs the commutator. -/
def ampli (A : X 3 → E →L[ℝ] E) (v : X 3 → X 3) (x : X 3) :=
  compL ℝ (X 3) E E (A x) + (compL ℝ (X 3) (X 3) E).flip (fderiv ℝ v x)

theorem amplify {u : X 3 → E} {A : X 3 → E →L[ℝ] E} {v : X 3 → X 3} {x : X 3}
    (hu : CAt 2 u x) (ha : DifferentiableAt ℝ A x) (hv : DifferentiableAt ℝ v x) :
    res (fderiv ℝ u) (ampli A v) v x = fderiv ℝ (res u A v) x -
      (fderiv ℝ A x).flip (u x) := by
  ext w
  have du := hu.diff (by decide)
  have ddu := (hu.fderiv_c (by decide)).diff1
  unfold res
  rw [fderiv_fun_add (du.fun_add (ha.clm_apply du)) (ddu.clm_apply hv),
    fderiv_fun_add du (ha.clm_apply du)]
  simp only [ampli, add_apply, compL_apply, flip_apply, comp_apply, fderiv_clm_apply ha du,
    fderiv_clm_apply ddu hv, sub_apply]
  rw [(hu.isSymmSndFDerivAt (by simp)) w]
  abel

theorem lower (h : Small (k+1) u A v) : Small k u A v where
  reg := by
    evt [h.reg] with r
    exact fun y ny => (r y ny).lower le_self_add
  mat := fun _ n _ c => (h.mat _ n _ c).lower le_self_add
  vec := fun _ n _ c => (h.vec _ n _ c).lower le_self_add
  tan := h.tan
  rhs := fun _ n _ c => (h.rhs _ n _ c).lower le_self_add

theorem step (h : Small (k+1) u A v) (ih : Frost k u 0) :
    Small k (fderiv ℝ u) (ampli A v) v where
  reg := by
    evt [h.reg] with r
    exact fun y ny => (r y ny).fderiv_c le_rfl
  tan := h.tan
  vec := (lower h).vec
  mat := by
    intro _ n _ c
    simpa [ampli, ContinuousLinearMap.map_zero] using!
      (((lower h).mat _ n _ c).clm (compL ℝ (X 3) E E)).add
        (((h.vec _ n _ c).fderivJet le_rfl).clm (compL ℝ (X 3) (X 3) E).flip)
  rhs := by
    intro x₀ n x c
    let L := (flipₗᵢ ℝ (X 3) E E).toContinuousLinearEquiv.toContinuousLinearMap
    apply (((h.rhs _ n _ c).fderivJet le_rfl).sub
      ((((h.mat _ n _ c).fderivJet le_rfl).clm L).eval (ih _ n _ c))).congr
    · refine Spillover.germ (fun y cy => ?_) c
      evt [cy.ev (eventually_ne_nhds n), h.reg, (h.mat _ n _ cy).uc 1 le_add_self,
        (h.vec _ n _ cy).uc 1 le_add_self] with ny r a b
      exact amplify ((r y ny).lower (by rw [add_assoc]; exact le_add_self)) a.diff1 b.diff1
    · filter_upwards with y; simp [ContinuousLinearMap.map_zero]

theorem uc (h : Small k u A v) (n : x₀ ≠ 0) (c : Cv x x₀) : UCAt k u x := by
  intro m hm
  evt [c.ev (eventually_ne_nhds n), h.reg] with nx r
  exact (r _ nx).lower (hm.trans le_self_add)

theorem solve {k : ℕ} (h : Small k u A v) : Frost k u 0 := by
  induction k generalizing E with
  | zero =>
    intro x₀ n x c
    exact CvJet.of_zero (uc h n c) contDiffAt_const (val h n c)
  | succ k ih =>
    rw [Nat.cast_succ] at h ⊢
    have dh := ih (step h (ih (lower h)))
    intro x₀ n x c
    apply CvJet.of_pd (uc h n c) contDiffAt_const (val h n c)
    intro i
    unfold pd
    simpa using! (dh _ n _ c).eval
      (CvJet.const (cv_const (a := axis (X 3) i)))

end Whisper

/-- Pass to the limit on `u + d u (v) = q` (assuming v tiny).
There is no size hypothesis on u or its derivatives. -/
public theorem whisper {k : ℕ} {u : ℋ (X 3 → ℝ)} {z : X 3 → ℝ}
    (v : ℋ (X 3 → X 3)) (q : ℋ (X 3 → ℝ))
    (ru : Ev (∀ x ≠ 0, CAt ((k : ℕ∞)+1) u x))
    (rz : ∀ x ≠ 0, CAt ((k : ℕ∞)+1) z x)
    (hv : Frost k v 0) (hq : Frost k q z)
    (eq : ∀ x₀ ≠ 0, ∀ x : ℋ (X 3), Cv x x₀ →
      Ev (ang x ⬝ᵥ v x = 0 ∧ u x + fderiv ℝ u x (v x) = q x)) :
    Frost k u z := by
  have s : Whisper.Small k (u-z) 0 v := by
    refine ⟨?_, fun _ _ _ _ => CvJet.const cv_const, hv,
      fun _ n _ c => (Ev.and_iff.mp (eq _ n _ c)).1, ?_⟩
    · evt [ru]; exact fun x nx => (ru x nx).sub (rz x nx)
    intro x₀ n x c
    have i := CvJet.fixed (rz _ n) c
    apply ((hq _ n _ c).sub ((i.lower le_self_add).add
      ((i.fderivJet le_rfl).eval (hv _ n _ c)))).congr
    · refine Spillover.germ (fun y cy => ?_) c
      evt [ru, cy.ev (eventually_ne_nhds n), eq _ n _ cy] with r ny e
      simp [Whisper.res, fderiv_sub ((r _ ny).diff le_add_self)
        ((rz _ ny).diff le_add_self), ← e.2]
      abel
    · filter_upwards with y; simp
  intro x₀ n x c
  simpa using! (Whisper.solve s _ n _ c).add ((CvJet.fixed (rz _ n) c).lower le_self_add)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
