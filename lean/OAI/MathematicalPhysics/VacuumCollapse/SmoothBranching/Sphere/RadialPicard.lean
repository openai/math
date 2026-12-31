module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.RadialSolver.RadialSolver
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Smooth Picard iteration with transport and integral terms

An operator calculus used to solve the spherical radial systems. It
suffices to estimate the principal (top derivative) operator cost
through each order, not the remainders. For example, a single term

`Tf x = ∫ t, M(x, t) f(φ(x, t))`

has cost `B P^m` for the `C^m` problem if `P ≥ 1` bounds `‖Dₓφ‖`
and `B` bounds `∫ t, ‖M(x, t)‖`. We can add and compose such terms;
all pulls must preserve a suitable family of subdomains ("zones").
The operator regularity/convergence hypotheses are recursive to
allow differentiating the Picard recurrence.

* `Sphere.Picard.Cost` and `Cost.solve`: estimates and fixed points.
* `Sphere.RadialSolver`: specialization to boxes; steps,
  splicing and `solve_of_local`; cost of the ordinary radial integral.
  Later files add specialized drivers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Picard
open SmoothBranching.Extensions

open _root_.Filter Set
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-- Iteration domain. -/
structure Domain (E : Type) [TopologicalSpace E] where
  Ω : Set E
  zone : Set E → Prop
  sub {K : Set E} : zone K → K ⊆ Ω
  cover {x : E} : x ∈ Ω → ∃ K, zone K ∧ IsCompact K ∧ K ∈ 𝓝 x

abbrev Op (E F : Type) := (E → F) → E → F

def Bound {E F : Type} [Norm F] (K : Set E) (M : ℝ) (f : E → F) : Prop :=
  ∀ x ∈ K, ‖f x‖ ≤ M

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : Domain E} {n : ℕ} {T S : Op E F} {c d : ℝ} {f : E → F}

def Reg (D : Domain E) (n : ℕ) (f : E → F) : Prop :=
  ∀ x ∈ D.Ω, ContDiffAt ℝ n f x

def Cvt (D : Domain E) (n : ℕ) (f : ℕ → E → F) (g : E → F) : Prop :=
  ∀ x ∈ D.Ω, TendsCAt n atTop f g x

def Tame (D : Domain E) (n : ℕ) (T : (E → F) → E → G) : Prop :=
  ∀ ⦃f g⦄, Cvt D n f g → Cvt D n (fun i => T (f i)) (T g)

structure Base (D : Domain E) (c : ℝ) (T : Op E F) : Prop where
  nonneg : 0 ≤ c
  tame : Tame D 0 T
  add {f g h} : Reg D 0 f → Reg D 0 g → Reg D 0 h →
    (∀ x ∈ D.Ω, f x = g x + h x) → ∀ x ∈ D.Ω, T f x = T g x + T h x
  bound {f K M} : Reg D 0 f → D.zone K → 0 ≤ M → Bound K M f → Bound K (c*M) (T f)

/-- Cost estimate through order `n`, with the needed regularity. -/
def Cost (D : Domain E) (n : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (T : Op E F) : Prop :=
  match n with
  | 0 => Base D c T
  | k+1 =>
    Cost D k c T ∧ Tame D (k+1) T ∧
      ∃ (U : Op E (E →L[ℝ] F)) (R : (E → F) → E → E →L[ℝ] F),
        Cost D k c U ∧ Tame D k R ∧ ∀ f, Reg D (k+1) f →
          ∀ x ∈ D.Ω, fderiv ℝ (T f) x = U (fderiv ℝ f) x + R f x

section Basic

omit [NormedSpace ℝ E] in
lemma Domain.nhds {x : E} (hx : x ∈ D.Ω) : D.Ω ∈ 𝓝 x := by
  obtain ⟨K, h, -, hx⟩ := D.cover hx
  exact mem_of_superset hx (D.sub h)

lemma Cost.base (h : Cost D n c T) : Base D c T := by
  induction n with
  | zero => rwa [Cost] at h
  | succ n ih =>
    rw [Cost] at h
    exact ih h.1

lemma Cost.tame (h : Cost D n c T) : Tame D n T := by
  cases n with
  | zero => exact h.base.tame
  | succ n =>
    rw [Cost] at h
    exact h.2.1

lemma Reg.cvt (h : Reg D n f) : Cvt D n (fun _ => f) f :=
  fun x hx => (h x hx).tendsCAt

lemma Reg.down (h : Reg D n f) {k : ℕ} (hk : k ≤ n) : Reg D k f :=
  fun x hx => (h x hx).of_le (by exact_mod_cast hk)

lemma Reg.low (h : Reg D n f) : Reg D 0 f := h.down (Nat.zero_le _)

lemma Reg.diff (h : Reg D (n+1) f) {x} (hx : x ∈ D.Ω) : DifferentiableAt ℝ f x :=
  (h x hx).differentiableAt (by simp)

lemma Reg.der (h : Reg D (n+1) f) : Reg D n (fderiv ℝ f) :=
  fun x hx => (h x hx).fderiv_right (by simp)

lemma Reg.cont (h : Reg D n f) : ContinuousOn f D.Ω :=
  fun x hx => (h x hx).continuousAt.continuousWithinAt

lemma Reg.add {g} (h : Reg D n f) (k : Reg D n g) : Reg D n (fun x => f x + g x) :=
  fun x hx => (h x hx).add (k x hx)

lemma Cvt.add {a b g} (h : Cvt D n a f) (k : Cvt D n b g) :
    Cvt D n (fun i x => a i x + b i x) (fun x => f x + g x) :=
  fun x hx => (h x hx).add (k x hx)

lemma Cvt.reg {a} (h : Cvt D n a f) : Reg D n f :=
  fun x hx => (h x hx).contDiffAt

lemma Tame.reg {T : (E → F) → E → G} (h : Tame D n T) (hf : Reg D n f) :
    Reg D n (T f) := (h hf.cvt).reg

lemma Cost.mono (h : Cost D n c T) (hle : c ≤ d) : Cost D n d T := by
  induction n generalizing F with
  | zero =>
    rw [Cost] at *
    exact ⟨h.nonneg.trans hle, h.tame, h.add, fun hf hK hM hb x hx =>
      (h.bound hf hK hM hb x hx).trans (mul_le_mul_of_nonneg_right hle hM)⟩
  | succ n ih =>
    rw [Cost] at h ⊢
    obtain ⟨p, q, U, R, r, s, t⟩ := h
    exact ⟨ih p, q, U, R, ih r, s, t⟩

lemma Cost.add (h : Cost D n c T) (k : Cost D n d S) :
    Cost D n (c+d) (fun f x => T f x + S f x) := by
  induction n generalizing F with
  | zero =>
    rw [Cost] at h k ⊢
    refine ⟨add_nonneg h.nonneg k.nonneg, fun _ _ hf => (h.tame hf).add (k.tame hf),
      fun ha hb hc he x hx => ?_, fun ha hz hm hb x hx => ?_⟩
    · rw [h.add ha hb hc he x hx, k.add ha hb hc he x hx, add_add_add_comm]
    · rw [add_mul]
      exact (norm_add_le _ _).trans
        (add_le_add (h.bound ha hz hm hb x hx) (k.bound ha hz hm hb x hx))
  | succ n ih =>
    rw [Cost] at h k ⊢
    obtain ⟨p, q, U, R, r, s, t⟩ := h
    obtain ⟨p', q', U', R', r', s', t'⟩ := k
    refine ⟨ih p p', fun _ _ hf => (q hf).add (q' hf), _,
      fun f x => R f x + R' f x, ih r r',
      fun _ _ hf => (s hf).add (s' hf), fun f hf x hx => ?_⟩
    rw [fderiv_fun_add ((q.reg hf).diff hx) ((q'.reg hf).diff hx),
      t f hf x hx, t' f hf x hx, add_add_add_comm]

lemma Cost.comp (h : Cost D n c T) (k : Cost D n d S) :
    Cost D n (c*d) (fun f => T (S f)) := by
  induction n generalizing F with
  | zero =>
    rw [Cost] at h k ⊢
    refine ⟨mul_nonneg h.nonneg k.nonneg, fun _ _ hf => h.tame (k.tame hf),
      fun ha hb hc he => h.add (k.tame.reg ha) (k.tame.reg hb) (k.tame.reg hc) (k.add ha hb hc he),
      fun ha hz hm hb => ?_⟩
    rw [mul_assoc]
    exact h.bound (k.tame.reg ha) hz (mul_nonneg k.nonneg hm) (k.bound ha hz hm hb)
  | succ n ih =>
    rw [Cost] at h k ⊢
    obtain ⟨p, q, U, R, r, s, t⟩ := h
    obtain ⟨p', q', U', R', r', s', t'⟩ := k
    refine ⟨ih p p', fun _ _ hf => q (q' hf), _,
      fun f x => U (R' f) x + R (S f) x, ih r r',
      fun _ _ hf => (r.tame (s' hf)).add (s (p'.tame hf)), fun f hf x hx => ?_⟩
    rw [t _ (q'.reg hf) x hx]
    have hR := s'.reg (hf.down (Nat.le_succ n))
    rw [r.base.add (q'.reg hf).der.low (r'.tame.reg hf.der).low hR.low (t' f hf) x hx, add_assoc]

end Basic

section Convergence

variable {a z : ℕ → E → F}

private lemma Base.dist_le (h : Base D c T) {K : Set E} (hz : D.zone K) {M : ℝ} (hM : 0 ≤ M)
    {g} (hf : Reg D 0 f) (hg : Reg D 0 g) (hb : ∀ x ∈ K, dist (f x) (g x) ≤ M) :
    ∀ x ∈ K, dist (T f x) (T g x) ≤ c*M := by
  have hs : Reg D 0 (fun x => f x - g x) := fun x hx => (hf x hx).sub (hg x hx)
  intro x hx
  rw [h.add hf hs hg (fun y _ => (sub_add_cancel _ _).symm) x (D.sub hz hx),
    dist_eq_norm_sub, add_sub_cancel_right]
  exact h.bound hs hz hM (fun y hy => dist_eq_norm_sub (f y) (g y) ▸ hb y hy) x hx

-- Cauchy on each compact zone. Once the forcing tail from N has
-- oscillation ≤ (1-c) ε/2, the solution tail is bounded (compare
-- each term with the term at N). Its oscillation from N+k is then
-- ≤ ε/2 + O(c^k).

private lemma Base.cauchy (h : Base D c T) (hc : c < 1)
    (ha : Cvt D 0 a f) (hr : ∀ i, Reg D 0 (z i))
    (he : ∀ i, ∀ x ∈ D.Ω, z (i+1) x = T (z i) x + a i x)
    {K : Set E} (hz : D.zone K) (hK : IsCompact K) :
    UniformCauchySeqOn z atTop K := by
  have sub := D.sub hz
  have hu := (TendsCOn.tendstoUniformlyOn (fun x hx => ha x (sub hx)) hK).uniformCauchySeqOn
  rw [Metric.uniformCauchySeqOn_iff] at hu ⊢
  intro ε hε
  have hε' : 0 < (1-c)*(ε/2) := mul_pos (sub_pos.mpr hc) (half_pos hε)
  obtain ⟨N, hN⟩ := hu _ hε'
  have step {i j} (hi : N ≤ i) (hj : N ≤ j) {M} (hM : 0 ≤ M)
      (hb : ∀ x ∈ K, dist (z i x) (z j x) ≤ M) :
      ∀ x ∈ K, dist (z (i+1) x) (z (j+1) x) ≤ c*M + (1-c)*(ε/2) := by
    intro x hx
    rw [he i x (sub hx), he j x (sub hx)]
    exact (dist_add_add_le ..).trans (add_le_add
      (h.dist_le hz hM (hr i) (hr j) hb x hx) (hN i hi j hj x hx).le)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (((hr (N+1)).cont.sub (hr N).cont).mono sub)
  let M := ((1-c)*(ε/2) + |B|)/(1-c)
  have hM : 0 ≤ M := div_nonneg (add_nonneg hε'.le (abs_nonneg _)) (sub_nonneg.mpr hc.le)
  have hMe : M*(1-c) = (1-c)*(ε/2) + |B| := div_mul_cancel₀ _ (sub_pos.mpr hc).ne'
  have init i (hi : N ≤ i) : ∀ x ∈ K, dist (z i x) (z N x) ≤ M := by
    induction i, hi using Nat.le_induction with
    | base => intro _ _; rw [dist_self]; exact hM
    | succ i hi ih =>
      intro x hx
      refine (dist_triangle _ (z (N+1) x) _).trans ((add_le_add
        (step hi le_rfl hM ih x hx)
        (show dist _ _ ≤ B by rw [dist_eq_norm_sub]; exact hB x hx)).trans ?_)
      linarith only [hMe, le_abs_self B]
  have c0 := h.nonneg
  have bound k : ∀ i ≥ N+k, ∀ j ≥ N+k, ∀ x ∈ K,
      dist (z i x) (z j x) ≤ ε/2 + c^k * (M+M) := by
    induction k with
    | zero =>
      intro i hi j hj x hx
      rw [pow_zero, one_mul]
      exact ((dist_triangle_right _ _ (z N x)).trans
        (add_le_add (init _ hi x hx) (init _ hj x hx))).trans
        (le_add_of_nonneg_left (half_pos hε).le)
    | succ k ih =>
      rintro (_|i) hi; · omega
      rintro (_|j) hj; · omega
      replace hi := Nat.le_of_succ_le_succ hi
      replace hj := Nat.le_of_succ_le_succ hj
      intro x hx
      have hNk : N ≤ N+k := Nat.le_add_right ..
      refine (step (hNk.trans hi) (hNk.trans hj) ?_ (ih i hi j hj) x hx).trans ?_
      · positivity
      · rw [pow_succ]
        exact le_of_eq (by ring)
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one c0 hc).mul_const (M+M)).eventually
    (gt_mem_nhds (by rw [zero_mul]; exact half_pos hε))).exists
  exact ⟨N+k, fun i hi j hj x hx => (bound k i hi j hj x hx).trans_lt
    ((add_lt_add_right hk _).trans_eq (add_halves ε))⟩

lemma Cvt.point (h : Cvt D n a f) {x} (hx : x ∈ D.Ω) :
    Tendsto (fun i => a i x) atTop (𝓝 (f x)) :=
  (h x hx).tendsto_apply tendsto_const_nhds

lemma Cvt.succ (h : Cvt D n a f) {f'} (h' : Cvt D n (fun i => fderiv ℝ (a i)) f')
    (hr : ∀ i, Reg D (n+1) (a i)) : Cvt D (n+1) a f := by
  have he x (hx : x ∈ D.Ω) : ∀ᶠ y in atTop ×ˢ 𝓝 x,
      HasFDerivAt (a y.1) (fderiv ℝ (a y.1) y.2) y.2 :=
    eventually_of_mem (tendsto_snd (D.nhds hx)) fun _ hy => ((hr _).diff hy).hasFDerivAt
  intro x hx
  rw [Nat.cast_add, Nat.cast_one]
  exact TendsCAt.succ_of_hasFDerivAt (h x hx).tendsto (he x hx)
    (eventually_of_mem (D.nhds hx) fun y hy =>
      hasFDerivAt_of_tendstoUniformlyOnFilter (h' y hy).uniform (he y hy)
        (eventually_of_mem (D.nhds hy) fun _ => h.point)) (h' x hx)

variable [CompleteSpace F]

/-- Regularity and convergence of a Picard recurrence even with
a converging source sequence. -/
theorem Cost.convergence (h : Cost D n c T) (hc : c < 1)
    (ha : Cvt D n a f) (hs : ∀ i, Reg D n (a i)) (hr : ∀ i, Reg D n (z i))
    (he : ∀ i, ∀ x ∈ D.Ω, z (i+1) x = T (z i) x + a i x) :
    ∃ g, Cvt D n z g := by
  induction n generalizing F with
  | zero =>
    let g x := limUnder atTop (fun i => z i x)
    refine ⟨g, fun x hx => ?_⟩
    obtain ⟨K, hz, hK, hxK⟩ := D.cover hx
    have hw := h.base.cauchy hc ha hr he hz hK
    have hu : TendstoUniformlyOn z g atTop K :=
      hw.tendstoUniformlyOn_of_tendsto fun _ hy => (hw.cauchySeq hy).tendsto_limUnder
    have hcont := hu.continuousOn (Eventually.of_forall
      (fun i => (hr i).cont.mono (D.sub hz))).frequently
    rw [Nat.cast_zero]
    exact .zero ((tendstoUniformlyOnFilter_iff (hcont.continuousAt hxK)).mp
      (hu.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr hxK)))
      (eventually_of_mem (tendsto_snd (D.nhds hx)) fun _ hy => (hr _ _ hy).continuousAt)
      ((eventually_eventually_nhds.mpr hxK).mono fun _ hy => hcont.continuousAt hy)
  | succ n ih =>
    rw [Cost] at h
    obtain ⟨p, q, U, R, r, s, t⟩ := h
    have ha' : Cvt D n a f := fun x hx => (ha x hx).of_le (by exact_mod_cast Nat.le_succ _)
    -- Lower regularity first; then the differentiated recurrence.
    have hr' i := (hr i).down (Nat.le_succ n)
    obtain ⟨g, hg⟩ := ih p ha' (fun i => (hs i).down (Nat.le_succ n)) hr' he
    have hd : Cvt D n (fun i => fderiv ℝ (a i)) (fderiv ℝ f) :=
      fun x hx => (ha x hx).fderiv_right (by simp)
    obtain ⟨g', hg'⟩ := ih (z := fun i => fderiv ℝ (z i)) r ((s hg).add hd)
      (fun i => (s.reg (hr' i)).add (hs i).der) (fun i => (hr i).der) (by
        intro i x hx
        have heq : z (i+1) =ᶠ[𝓝 x] fun y => T (z i) y + a i y :=
          eventually_of_mem (D.nhds hx) fun y => he i y
        rw [heq.fderiv_eq, fderiv_fun_add ((q.reg (hr i)).diff hx) ((hs i).diff hx),
          t _ (hr i) x hx, add_assoc])
    exact ⟨g, hg.succ hg' hr⟩

/-- Existence with bounds on every zone. -/
theorem Cost.fixed (h : Cost D n c T) (hc : c < 1) (hf : Reg D n f) :
    ∃ g, Reg D n g ∧ (∀ x ∈ D.Ω, g x = T g x + f x) ∧
      ∀ ⦃K⦄, D.zone K → ∀ ⦃M⦄, 0 ≤ M → Bound K M f → Bound K (M/(1-c)) g := by
  let z : ℕ → E → F := Nat.rec (fun _ => 0) (fun _ w x => T w x + f x)
  have hr i : Reg D n (z i) := by
    induction i with
    | zero => exact fun _ _ => contDiffAt_const
    | succ i ih => exact (h.tame.reg ih).add hf
  obtain ⟨g, hg⟩ := h.convergence hc hf.cvt (fun _ => hf) hr (fun _ _ _ => rfl)
  refine ⟨g, hg.reg, fun x hx => tendsto_nhds_unique
      ((hg.point hx).comp (tendsto_add_atTop_nat 1)) (((h.tame hg).add hf.cvt).point hx), ?_⟩
  intro K hz M hM hb
  have hB := div_nonneg hM (sub_nonneg.mpr hc.le)
  have hz' i : Bound K (M/(1-c)) (z i) := by
    induction i with
    | zero => exact fun _ _ => le_trans (norm_zero (E := F)).le hB
    | succ i ih =>
      intro x hx
      refine (norm_add_le _ _).trans ((add_le_add
        (h.base.bound (hr i).low hz hB ih x hx) (hb x hx)).trans ?_)
      linarith only [div_mul_cancel₀ M (sub_pos.mpr hc).ne']
  exact fun x hx => le_of_tendsto (hg.point (D.sub hz hx)).norm
    (Eventually.of_forall fun i => hz' i x hx)

/-- Composed form, with a source operator followed by a transport. -/
theorem Cost.solve {B L : Op E F} {b l : ℝ} (hb : Cost D n b B) (ht : Cost D n c T)
    (hl : Cost D n l L) (hc : b + c*l < 1) (hf : Reg D n f) :
    ∃ g, Reg D n g ∧ (∀ x ∈ D.Ω, g x = B g x + T (fun y => L g y + f y) x) ∧
      ∀ ⦃K⦄, D.zone K → ∀ ⦃M⦄, 0 ≤ M → Bound K M f →
        Bound K (c/(1-(b+c*l))*M) g := by
  obtain ⟨g, hg, he, hbound⟩ := (hb.add (ht.comp hl)).fixed hc (ht.tame.reg hf)
  refine ⟨g, hg, fun x hx => (he x hx).trans ?_, fun K hz M hM hMf => ?_⟩
  · have hr := (hl.tame.reg hg).low
    rw [ht.base.add (hr.add hf.low) hr hf.low (fun _ _ => rfl) x hx, add_assoc]
  · rw [div_mul_eq_mul_div]
    exact hbound hz (mul_nonneg ht.base.nonneg hM) (ht.base.bound hf.low hz hM hMf)

end Convergence

section Driver

open MeasureTheory

variable {a b P B : ℝ}

def driver (a b : ℝ) (M : E × ℝ → F →L[ℝ] G) (φ : E × ℝ → E)
    (f : E → F) (x : E) : G :=
  ∫ t in a..b, M (x, t) (f (φ (x, t)))

/-- Regularity over the integration interval. -/
def Over (D : Domain E) (n : ℕ) (a b : ℝ) (f : E × ℝ → F) : Prop :=
  ∀ x ∈ D.Ω, ∀ t ∈ Icc a b, ContDiffAt ℝ n f (x, t)

structure Pull (D : Domain E) (n : ℕ) (a b P : ℝ) (φ : E × ℝ → E) : Prop where
  reg : Over D n a b φ
  maps ⦃K⦄ : D.zone K → ∀ x ∈ K, ∀ t ∈ Icc a b, φ (x, t) ∈ K
  der : ∀ x ∈ D.Ω, ∀ t ∈ Icc a b, ‖fderiv ℝ (fun y => φ (y, t)) x‖ ≤ P

variable {φ : E × ℝ → E}

lemma Pull.mem (h : Pull D n a b P φ) {x : E} (hx : x ∈ D.Ω) {t} (ht : t ∈ Icc a b) :
    φ (x, t) ∈ D.Ω := by
  obtain ⟨K, hK, -, hxK⟩ := D.cover hx
  exact D.sub hK (h.maps hK x (mem_of_mem_nhds hxK) t ht)

section Over
variable {r : E × ℝ → F}

lemma Over.down (h : Over D (n+1) a b r) : Over D n a b r :=
  fun x hx t ht => (h x hx t ht).of_le (by exact_mod_cast Nat.le_succ n)

lemma Over.integrable (h : Over D n a b r) (hab : a ≤ b) {x} (hx : x ∈ D.Ω) :
    IntervalIntegrable (fun t => r (x, t)) volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab fun t ht =>
    ((h x hx t ht).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

lemma Over.der (h : Over D (n+1) a b r) :
    Over D n a b (fun p => fderiv ℝ (fun y => r (y, p.2)) p.1) := by
  intro x hx t ht
  exact ContDiffAt.fderiv (f := fun p : E × ℝ => fun y => r (y, p.2))
    ((h x hx t ht).comp ((x, t), x) (contDiffAt_snd.prodMk contDiffAt_fst.snd)) contDiffAt_fst (by simp)

lemma Over.diff (h : Over D (n+1) a b r) {x} (hx : x ∈ D.Ω) {t} (ht : t ∈ Icc a b) :
    DifferentiableAt ℝ (fun y => r (y, t)) x :=
  ((h x hx t ht).comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)

lemma Over.der_integral (h : Over D (n+1) a b r) (hab : a ≤ b) {x} (hx : x ∈ D.Ω) :
    fderiv ℝ (fun y => ∫ t in a..b, r (y, t)) x
      = ∫ t in a..b, fderiv ℝ (fun y => r (y, t)) x := by
  simp only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact (hasFDerivAt_setIntegral_compact isCompact_Icc fun t ht =>
    (h x hx t ht).of_le (by exact_mod_cast Nat.succ_pos _)).fderiv

end Over

lemma Pull.integrand (h : Pull D n a b P φ) {M : E × ℝ → F →L[ℝ] G}
    (hM : Over D n a b M) (hf : Reg D n f) :
    Over D n a b (fun p => M p (f (φ p))) :=
  fun x hx t ht => (hM x hx t ht).clm_apply
    ((hf _ (h.mem hx ht)).comp (x, t) (h.reg x hx t ht))

lemma Pull.tame (h : Pull D n a b P φ) (hab : a ≤ b) {M : E × ℝ → F →L[ℝ] G}
    (hM : Over D n a b M) : Tame D n (driver a b M φ) := by
  intro f g hf x hx
  refine TendsCAt.integral (r := fun i p => M p (f i (φ p))) (r₀ := fun p => M p (g (φ p)))
    contDiffAt_const.tendsCAt contDiffAt_const.tendsCAt ?_ (by simp)
  rw [uIcc_of_le hab]
  exact fun t ht => (hM x hx t ht).tendsCAt.clm_apply
    ((h.reg x hx t ht).tendsCAt.andThen (hf _ (h.mem hx ht)))

open ContinuousLinearMap

variable {M : E × ℝ → F →L[ℝ] F}

private def lead (M : E × ℝ → F →L[ℝ] F) (φ : E × ℝ → E) (p : E × ℝ) :
    (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F :=
  (compL ℝ E F F (M p)) ∘L
    ((compL ℝ E E F).flip (fderiv ℝ (fun y => φ (y, p.2)) p.1))

private lemma lead_apply (p) (v : E →L[ℝ] F) :
    lead M φ p v = M p ∘L (v ∘L fderiv ℝ (fun y => φ (y, p.2)) p.1) := rfl

private lemma over_lead (h : Pull D (n+1) a b P φ) (hM : Over D (n+1) a b M) :
    Over D n a b (lead M φ) :=
  fun x hx t ht =>
    ((compL ℝ E F F).contDiff.contDiffAt.comp (x, t) (hM.down x hx t ht)).clm_comp
      ((compL ℝ E E F).flip.contDiff.contDiffAt.comp (x, t) (h.reg.der x hx t ht))

private def lower (M : E × ℝ → F →L[ℝ] F) (p : E × ℝ) : F →L[ℝ] E →L[ℝ] F :=
  (fderiv ℝ (fun y => M (y, p.2)) p.1).flip

private lemma over_lower (hM : Over D (n+1) a b M) : Over D n a b (lower M) :=
  fun x hx t ht =>
    (flipₗᵢ ℝ E F F).contDiff.contDiffAt.comp (x, t) (hM.der x hx t ht)

private lemma Pull.down (h : Pull D (n+1) a b P φ) : Pull D n a b P φ :=
  ⟨h.reg.down, h.maps, h.der⟩

private lemma deriv_driver (h : Pull D (n+1) a b P φ) (hab : a ≤ b)
    (hM : Over D (n+1) a b M) (hf : Reg D (n+1) f) {x} (hx : x ∈ D.Ω) :
    fderiv ℝ (driver a b M φ f) x =
      driver a b (lead M φ) φ (fderiv ℝ f) x + driver a b (lower M) φ f x := by
  refine ((h.integrand hM hf).der_integral hab hx).trans ?_
  rw [driver, driver, ← intervalIntegral.integral_add
    ((h.down.integrand (over_lead h hM) hf.der).integrable hab hx)
    ((h.down.integrand (over_lower hM) (hf.down (Nat.le_succ n))).integrable hab hx)]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le hab]
  intro t ht
  dsimp only
  rw [lead_apply]
  have hdf := hf.diff (h.mem hx ht)
  exact ((hM.diff hx ht).hasFDerivAt.clm_apply
    (hdf.hasFDerivAt.comp x (h.reg.diff hx ht).hasFDerivAt)).fderiv

private lemma int_mul_le {f g : ℝ → ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hB : (∫ t in a..b, g t) ≤ B) (h : ∀ t ∈ Icc a b, f t ≤ g t * d) :
    (∫ t in a..b, f t) ≤ B*d := by
  refine (intervalIntegral.integral_mono_on hab hf (hg.mul_const d) h).trans ?_
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right hB hd

private lemma base_driver (h : Pull D 0 a b P φ) (hab : a ≤ b) (hB : 0 ≤ B)
    (hM : Over D 0 a b M) (hb : ∀ x ∈ D.Ω, (∫ t in a..b, ‖M (x, t)‖) ≤ B) :
    Base D B (driver a b M φ) := by
  refine ⟨hB, h.tame hab hM, fun hf hg hk he x hx => ?_, fun hf hz hd hbd x hx => ?_⟩
  · unfold driver
    rw [← intervalIntegral.integral_add
      ((h.integrand hM hg).integrable hab hx) ((h.integrand hM hk).integrable hab hx)]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hab]
    intro t ht
    dsimp only
    rw [he _ (h.mem hx ht), map_add]
  · have hx' := D.sub hz hx
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans (int_mul_le hab hd
      ((h.integrand hM hf).integrable hab hx').norm (hM.integrable hab hx').norm
      (hb x hx') fun t ht => ?_)
    exact (le_opNorm ..).trans
      (mul_le_mul_of_nonneg_left (hbd _ (h.maps hz x hx t ht)) (norm_nonneg _))

/-- Operator estimate for one transported integral term. -/
lemma Pull.cost (h : Pull D n a b P φ) (hab : a ≤ b) (hP : 1 ≤ P) (hB : 0 ≤ B)
    (hM : Over D n a b M) (hb : ∀ x ∈ D.Ω, (∫ t in a..b, ‖M (x, t)‖) ≤ B) :
    Cost D n (B * P^n) (driver a b M φ) := by
  induction n generalizing B F with
  | zero =>
    rw [pow_zero, mul_one, Cost]
    exact base_driver h hab hB hM hb
  | succ n ih =>
    have hP0 := zero_le_one.trans hP
    rw [Cost]
    refine ⟨(ih h.down hB hM.down hb).mono (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hP (Nat.le_succ _)) hB), h.tame hab hM,
      driver a b (lead M φ) φ, _, ?_, h.down.tame hab (over_lower hM),
      fun _ hf _ hx => deriv_driver h hab hM hf hx⟩
    rw [pow_succ', ← mul_assoc]
    refine ih h.down (mul_nonneg hB hP0) (over_lead h hM) fun x hx =>
      int_mul_le hab hP0 ((over_lead h hM).integrable hab hx).norm
        (hM.integrable hab hx).norm (hb x hx) fun t ht =>
        opNorm_le_bound _ (mul_nonneg (norm_nonneg _) hP0) fun v => ?_
    rw [lead_apply, mul_assoc, mul_comm P]
    exact (opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_left
      ((opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_left (h.der _ hx _ ht) (norm_nonneg _)))
      (norm_nonneg _))

variable [CompleteSpace F]

lemma cost_point {φ : E → E} {M : E → F →L[ℝ] F}
    (hP : 1 ≤ P) (hB : 0 ≤ B)
    (hφ : Reg D n φ) (hz : ∀ ⦃K⦄, D.zone K → MapsTo φ K K)
    (hd : ∀ x ∈ D.Ω, ‖fderiv ℝ φ x‖ ≤ P)
    (hM : Reg D n M) (hb : ∀ x ∈ D.Ω, ‖M x‖ ≤ B) :
    Cost D n (B * P^n) (fun f x => M x (f (φ x))) := by
  have h : Pull D n 0 1 P (fun p => φ p.1) :=
    ⟨fun x hx t _ => (hφ x hx).comp (x, t) contDiffAt_fst,
      fun _ hK _ hx _ _ => hz hK hx, fun x hx _ _ => hd x hx⟩
  have e : driver 0 1 (fun p => M p.1) (fun p => φ p.1) = (fun f x => M x (f (φ x))) := by
    funext f x
    simp only [driver, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [← e]
  refine h.cost zero_le_one hP hB (fun x hx t _ => (hM x hx).comp (x, t) contDiffAt_fst)
    fun x hx => ?_
  dsimp only
  rw [intervalIntegral.integral_const, sub_zero, one_smul]
  exact hb x hx

lemma cost_local {M : E → F →L[ℝ] F} (hB : 0 ≤ B)
    (hM : Reg D n M) (hb : ∀ x ∈ D.Ω, ‖M x‖ ≤ B) :
    Cost D n B (fun f x => M x (f x)) := by
  simpa only [one_pow, mul_one] using cost_point (φ := fun x => x) (P := 1) le_rfl hB
    (fun _ _ => contDiffAt_id) (fun _ _ _ hx => hx)
    (fun _ _ => by rw [fderiv_fun_id]; exact norm_id_le) hM hb

lemma cost_zero : Cost D n 0 (fun _ _ => (0 : F)) := by
  simpa only [zero_apply] using cost_local (D := D) (n := n) (M := fun _ => (0 : F →L[ℝ] F))
    le_rfl (fun _ _ => contDiffAt_const) (fun _ _ => norm_zero.le)

end Driver

end Picard
end

section
namespace Picard
open ContinuousLinearMap
open scoped FastInstances FastInstances.Normed

lemma Cost.pair {E U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {D : Domain E} {n : ℕ} {a b : ℝ} {T S : Op E (U × V)}
    (h : Cost D n a T) (k : Cost D n b S) :
    Cost D n (a+b) (fun f x => ((T f x).1, (S f x).2)) := by
  let A : U × V →L[ℝ] U × V := (fst ℝ U V).prod 0
  let B : U × V →L[ℝ] U × V := ContinuousLinearMap.prod 0 (snd ℝ U V)
  have hA : ‖A‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one (fun x => ?_)
    rw [one_mul]
    exact max_le (le_max_left ..) ((norm_zero (E := V)).le.trans (norm_nonneg _))
  have hB : ‖B‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one (fun x => ?_)
    rw [one_mul]
    exact max_le ((norm_zero (E := U)).le.trans (norm_nonneg _)) (le_max_right ..)
  have hp : (fun f x => A (T f x) + B (S f x)) =
      (fun f x => ((T f x).1, (S f x).2)) :=
    funext fun f => funext fun x => Prod.ext (add_zero (T f x).1) (zero_add (S f x).2)
  rw [← hp]
  have h₁ := (cost_local (M := fun _ => A) zero_le_one (fun _ _ => contDiffAt_const)
    (fun _ _ => hA)).comp h
  have h₂ := (cost_local (M := fun _ => B) zero_le_one (fun _ _ => contDiffAt_const)
    (fun _ _ => hB)).comp k
  exact (h₁.add h₂).mono (by rw [one_mul, one_mul])

end Picard
end

section
namespace RadialSolver

open Filter Set Picard
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-! ## Picard zones on an increasing slab

The boxes use a margin `d > 0`, eventually arbitrarily small. We
work here with `S.a < S.b`. A guard `G p t` allows declaring a
prefix through `t` (at parameter `p`) as a Picard zone.
-/

abbrev Guard := ℝ → ℝ → Prop

namespace Slab

def par (S : Slab) (d : ℝ) := Ioo (S.p-d) (S.p+d)
def lab (S : Slab) (d : ℝ) := Ioo (S.l-d) (S.r+d)

def win (S : Slab) (d : ℝ) : Set Dom :=
  S.par d ×ˢ Ioo (S.a-d) (S.b+d) ×ˢ S.lab d

def region (S : Slab) (P : Set ℝ) (e t : ℝ) : Set Dom :=
  P ×ˢ Icc (S.a-e) t ×ˢ Icc (S.l-e) (S.r+e)

def Zone (S : Slab) (G : Guard) (d : ℝ) (K : Set Dom) : Prop :=
  ∃ P, ∃ e ∈ Ico 0 d, ∃ t < S.b+d, K = S.region P e t ∧ P ⊆ S.par d ∧
    (S.b ≤ t ∨ (S.a ≤ t ∧ ∀ p ∈ P, G p t))

variable {S : Slab} {d : ℝ} {G : Guard} {K : Set Dom}

lemma win_nhds {x} (hx : x ∈ S.win d) : S.win d ∈ 𝓝 x :=
  (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds hx

lemma band_sub (S : Slab) (hd : 0 < d) : S.band ⊆ S.lab d :=
  Icc_subset_Ioo (sub_lt_self _ hd) (lt_add_of_pos_right _ hd)

lemma core_sub (hab : S.a < S.b) (hd : 0 < d) : S.core ⊆ S.win d := by
  unfold core seg
  rw [uIcc_of_le hab.le]
  exact prod_mono (singleton_subset_iff.mpr ⟨sub_lt_self _ hd, lt_add_of_pos_right _ hd⟩)
    (prod_mono (Icc_subset_Ioo (sub_lt_self _ hd) (lt_add_of_pos_right _ hd)) (band_sub _ hd))

lemma compact_core (S : Slab) : IsCompact S.core :=
  isCompact_singleton.prod (isCompact_uIcc.prod isCompact_Icc)

lemma smaller {x} (hx : x ∈ S.win d) : ∃ e ∈ Ico 0 d, x ∈ S.win e := by
  have hd : 0 < d := by linarith only [hx.1.1, hx.1.2]
  have aux (a b y : ℝ) : IsOpen ({e | a-e < y} ∩ {e | y < b+e}) :=
    (isOpen_lt (continuous_const.sub continuous_id) continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.add continuous_id))
  have hopen : IsOpen {e | x ∈ S.win e} :=
    (aux S.p S.p x.1).inter ((aux S.a S.b _).inter (aux S.l S.r _))
  exact (Eventually.and (Ico_mem_nhdsLT hd) (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hx))).exists

def box (S : Slab) (G : Guard) (d : ℝ) : Picard.Domain Dom where
  Ω := S.win d
  zone := S.Zone G d
  sub := by
    rintro _ ⟨P, e, he, t, ht, rfl, hP, -⟩
    exact prod_mono hP (prod_mono (Icc_subset_Ioo (by gcongr; exact he.2) ht)
      (Icc_subset_Ioo (by gcongr; exact he.2) (by gcongr; exact he.2)))
  cover := by
    intro x hx
    obtain ⟨e, he, hw⟩ := smaller hx
    refine ⟨S.region (Icc (S.p-e) (S.p+e)) e (S.b+e),
      ⟨_, e, he, _, by gcongr; exact he.2, rfl, Icc_subset_Ioo
        (by gcongr; exact he.2) (by gcongr; exact he.2),
        Or.inl (le_add_of_nonneg_right he.1)⟩,
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), ?_⟩
    exact mem_of_superset (win_nhds hw)
      (prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

lemma Zone.all (h : S.Zone G d K) : S.Zone (fun _ _ => True) d K := by
  obtain ⟨P, e, he, t, ht, rfl, hP, h⟩ := h
  exact ⟨_, _, he, _, ht, rfl, hP, h.imp_right fun ha => ⟨ha.1, fun _ _ => trivial⟩⟩

/-- A core neighborhood covers all sufficiently thin boxes. -/
lemma around {Q : Dom → Prop} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ {S.p} ×ˢ Icc a b ×ˢ S.band, ∀ᶠ y in 𝓝 x, Q y) :
    ∀ᶠ d in 𝓝[>] 0, ∀ x ∈ S.par d ×ˢ Icc (a-d) (b+d) ×ˢ S.lab d, Q x := by
  have hc : IsCompact ({S.p} ×ˢ Icc a b ×ˢ S.band) :=
    isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨r, hr, hs⟩ := hc.exists_thickening_subset_open (t := interior {y | Q y})
    isOpen_interior (fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx))
  filter_upwards [Ioo_mem_nhdsGT hr] with d hd
  have aux {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Icc (a-d) (b+d)) :
      ∃ y ∈ Icc a b, dist x y < r := by
    rcases lt_or_ge x a with ha|ha
    · refine ⟨a, left_mem_Icc.mpr hab, ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha)]
      linarith only [hx.1, hd.2]
    rcases lt_or_ge b x with hb|hb
    · refine ⟨b, right_mem_Icc.mpr hab, ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hb)]
      linarith only [hx.2, hd.2]
    · exact ⟨x, ⟨ha, hb⟩, by rw [dist_self]; exact hr⟩
  rintro ⟨p, x, t⟩ ⟨hp, hx, ht⟩
  obtain ⟨y, hy, hy'⟩ := aux hab hx
  obtain ⟨s, hs', hs''⟩ := aux S.lr.le (Ioo_subset_Icc_self ht)
  have hp' : dist p S.p < d := by
    rw [Real.dist_eq, abs_lt]
    change p ∈ Ioo _ _ at hp
    constructor <;> linarith only [hp.1, hp.2]
  exact interior_subset (hs (Metric.mem_thickening_iff.mpr
    ⟨(S.p, y, s), ⟨rfl, hy, hs'⟩, max_lt (hp'.trans hd.2) (max_lt hy' hs'')⟩))

lemma around_core {Q : Dom → Prop} (hab : S.a < S.b)
    (h : ∀ x ∈ S.core, ∀ᶠ y in 𝓝 x, Q y) :
    ∀ᶠ d in 𝓝[>] 0, ∀ x ∈ S.win d, Q x := by
  rw [core, seg, uIcc_of_le hab.le] at h
  exact (around hab.le h).mono fun _ hd x hx => hd x ⟨hx.1, Ioo_subset_Icc_self hx.2.1, hx.2.2⟩

end Slab

lemma uniform_margin {X : Type*} [TopologicalSpace X] {K : Set X}
    {Y : Type*} [NormedAddCommGroup Y] {f : X → Y} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContinuousAt f x) :
    ∃ M, 0 < M ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (fun x hx => (hf x hx).continuousWithinAt)
  exact ⟨max B 0 + 1, by positivity, fun x hx => (hf x hx).norm
    (ge_mem_nhds (((hB x hx).trans (le_max_left _ _)).trans_lt (lt_add_one _)))⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {S : Slab} {G : Guard} {d : ℝ} {x : Dom}

/-- Replace the label only. -/
def setLab (x : Dom) (t : ℝ) : Dom := (x.1, x.2.1, t)

lemma setLab_win (hd : 0 < d) (hx : x ∈ S.win d) {t} (ht : t ∈ S.band) :
    setLab x t ∈ S.win d :=
  ⟨hx.1, hx.2.1, S.band_sub hd ht⟩

lemma setLab_zone {K} (h : S.Zone G d K) (hx : x ∈ K) {t} (ht : t ∈ S.band) :
    setLab x t ∈ K := by
  obtain ⟨P, e, he, u, -, rfl, -⟩ := h
  exact ⟨hx.1, hx.2.1, (sub_le_self _ he.1).trans ht.1, ht.2.trans (le_add_of_nonneg_right he.1)⟩

lemma setLab_der (x t) : ‖fderiv ℝ (fun y => setLab y t) x‖ ≤ 1 := by
  refine norm_fderiv_le_of_lipschitz (C := 1) ℝ (LipschitzWith.of_dist_le_mul fun y z => ?_)
  rw [NNReal.coe_one, one_mul]
  exact max_le (le_max_left ..) (max_le ((le_max_left ..).trans (le_max_right ..))
    ((dist_self t).le.trans dist_nonneg))

/-! ## Moment operator -/

structure Moment (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  A : Dom → F →L[ℝ] F
  B : Dom → F →L[ℝ] F
  K : Dom × ℝ → F →L[ℝ] F

namespace Moment

def run (M : Moment F) (S : Slab) (z : Dom → F) (x : Dom) : F :=
  M.A x (z x) + M.B x (z (setLab x S.e₀)) +
    ∫ t in S.l..S.r, M.K (x, t) (z (setLab x t))

structure Smooth (M : Moment F) (S : Slab) (n : ℕ) (x : Dom) : Prop where
  A : ContDiffAt ℝ n M.A x
  B : ContDiffAt ℝ n M.B x
  K : ∀ t ∈ S.band, ContDiffAt ℝ n M.K (x, t)

/-- Small pointwise coefficient cost (strict, to permit shrinking). -/
def Small (M : Moment F) (S : Slab) (B : ℝ) (x : Dom) : Prop :=
  ‖M.A x‖ < B ∧ ‖M.B x‖ < B ∧
    ∀ t ∈ S.band, ‖M.K (x, t)‖ < B/(S.r-S.l)

variable {M : Moment F} {c : ℝ}

lemma Smooth.around (h : M.Smooth S n x) : ∀ᶠ y in 𝓝 x, M.Smooth S n y := by
  have hK : ∀ᶠ y in 𝓝 x, ∀ t ∈ S.band, ContDiffAt ℝ n M.K (y, t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (h.K t ht).eventually (by simp)
  filter_upwards [h.A.eventually (by simp), h.B.eventually (by simp), hK]
    with y a b k using ⟨a, b, k⟩

lemma Small.around (h : M.Small S c x) (hs : M.Smooth S n x) :
    ∀ᶠ y in 𝓝 x, M.Small S c y :=
  (Eventually.and (hs.A.continuousAt.norm (gt_mem_nhds h.1)) (Eventually.and
    (hs.B.continuousAt.norm (gt_mem_nhds h.2.1))
    (isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (hs.K t ht).continuousAt.norm (gt_mem_nhds (h.2.2 t ht)))))

lemma exists_small (h : ∀ x ∈ S.core, M.Smooth S n x) :
    ∃ c, 0 < c ∧ ∀ x ∈ S.core, M.Small S c x := by
  obtain ⟨a, ha⟩ := S.compact_core.exists_bound_of_continuousOn
    (fun x hx => (h x hx).A.continuousAt.continuousWithinAt)
  obtain ⟨b, hb⟩ := S.compact_core.exists_bound_of_continuousOn
    (fun x hx => (h x hx).B.continuousAt.continuousWithinAt)
  obtain ⟨k, hk⟩ := (S.compact_core.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := M.K) (fun x hx => ((h x.1 hx.1).K x.2 hx.2).continuousAt.continuousWithinAt)
  obtain ⟨c, hc⟩ := exists_gt (max (max 0 a) (max b (k*(S.r-S.l))))
  simp only [max_lt_iff] at hc
  exact ⟨c, hc.1.1, fun x hx =>
    ⟨(ha x hx).trans_lt hc.1.2, (hb x hx).trans_lt hc.2.1, fun t ht =>
      (hk (x, t) ⟨hx, ht⟩).trans_lt ((lt_div_iff₀ (sub_pos.mpr S.lr)).mpr hc.2.2)⟩⟩

lemma cost [CompleteSpace F] (hs : ∀ y ∈ S.win d, M.Smooth S n y)
    (hc : 0 ≤ c) (hb : ∀ y ∈ S.win d, M.Small S c y) :
    Cost (S.box G d) n (3*c) (M.run S) := by
  have hA := cost_local (D := S.box G d) hc
    (fun y hy => (hs y hy).A) (fun y hy => (hb y hy).1.le)
  have hB := cost_point (D := S.box G d) (φ := fun y => setLab y S.e₀) (P := 1) le_rfl hc
    (fun _ _ => contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_const))
    (fun _ h _ hy => setLab_zone h hy S.mem)
    (fun _ _ => setLab_der ..) (fun y hy => (hs y hy).B) (fun y hy => (hb y hy).2.1.le)
  have hp : Pull (S.box G d) n S.l S.r 1 (fun p => setLab p.1 p.2) :=
    ⟨fun _ _ _ _ => contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd),
      fun _ h _ hy _ ht => setLab_zone h hy ht, fun _ _ _ _ => setLab_der ..⟩
  have hK : ∀ y ∈ S.win d, (∫ t in S.l..S.r, ‖M.K (y, t)‖) ≤ c := by
    intro y hy
    refine ((le_abs_self _).trans (Real.norm_eq_abs _).ge).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
      (C := c/(S.r-S.l)) ?_).trans ?_)
    · rw [uIoc_of_le S.lr.le]
      exact fun t ht => (norm_norm _).le.trans ((hb y hy).2.2 t ⟨ht.1.le, ht.2⟩).le
    · rw [abs_of_pos (sub_pos.mpr S.lr), div_mul_cancel₀ _ (sub_pos.mpr S.lr).ne']
  exact ((hA.add hB).add (hp.cost S.lr.le le_rfl hc (fun y hy => (hs y hy).K) hK)).mono
    (by rw [one_pow]; exact le_of_eq (by ring))

lemma run_zero {z : Dom → F} (hx : z x = 0) (h : ∀ t ∈ S.band, z (setLab x t) = 0) :
    M.run S z x = 0 := by
  have : (∫ t in S.l..S.r, M.K (x, t) (z (setLab x t))) =
      ∫ _t in S.l..S.r, (0:F) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le S.lr.le]
    intro t ht
    dsimp only
    rw [h t ht, map_zero]
  rw [run, hx, h _ S.mem, this, map_zero, map_zero, add_zero, zero_add, intervalIntegral.integral_zero]

lemma run_smul (M : Moment F) (S : Slab) (χ : ℝ → ℝ) (z : Dom → F) (x : Dom) :
    M.run S (fun y => χ y.2.1 • z y) x = χ x.2.1 • M.run S z x := by
  simp only [run, map_smul, setLab, smul_add, intervalIntegral.integral_smul]

lemma eventual_cost [CompleteSpace F] (hab : S.a < S.b) (h : ∀ x ∈ S.core, M.Smooth S n x) :
    ∃ c, 0 < c ∧ ∀ᶠ d in 𝓝[>] 0, ∀ G, Cost (S.box G d) n c (M.run S) := by
  obtain ⟨c, hc, hb⟩ := exists_small h
  refine ⟨3*c, by positivity, ?_⟩
  filter_upwards [Slab.around_core hab (fun x hx => (h x hx).around),
    Slab.around_core hab (fun x hx => (hb x hx).around (h x hx))]
    with d hs hk G using cost hs hc.le hk

end Moment

/-! ## Steps and splicing

The operator equation is `P dz = Mz + f`. A step from `lo` to
`hi` means we can turn any source `f` vanishing through `lo+d` into
a solution through the open prefix ending at `hi`; functions are
always defined on the whole box. We control the solution on every
zone (even if it goes beyond that prefix), with a constant independent
of the margin `d` and of `f`.
-/

abbrev Principal (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  Dom → (Dom →L[ℝ] F) →L[ℝ] F

def Vanish (S : Slab) (d lo : ℝ) (z : Dom → F) : Prop :=
  ∀ x ∈ S.win d, x.2.1 ≤ lo+d → z x = 0

def Step (n : ℕ) (S : Slab) (M : Moment F) (P : Principal F)
    (G : Guard) (lo hi : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d in 𝓝[>] 0,
    ∀ f, Reg (S.box G d) n f → Vanish S d lo f →
      ∃ z, Reg (S.box G d) n z ∧ Vanish S d lo z ∧
        (∀ x ∈ S.win d, x.2.1 < hi →
          P x (fderiv ℝ z x) = M.run S z x + f x) ∧
        (∀ ⦃K⦄, S.Zone G d K → ∀ ⦃B⦄, 0 ≤ B →
          Bound K B f → Bound K (C*B) z)

variable {M : Moment F} {P : Principal F} {lo hi : ℝ}

lemma Step.weaken (h : Step n S M P (fun _ _ => True) lo hi) :
    Step n S M P G lo hi := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, h.mono fun d hd f hf hv => ?_⟩
  obtain ⟨z, hz, hv, he, hb⟩ := hd f hf hv
  exact ⟨z, hz, hv, he, fun _ hK => hb hK.all⟩

/-- Build a step from Picard inverses. The estimate gives early
vanishing; only need to verify the equation on the local interval. -/
lemma build_step [CompleteSpace F] {b c l : ℝ}
    (hlo : lo ∈ Ico S.a S.b)
    (hg : ∀ᶠ d in 𝓝[>] 0, ∀ p ∈ S.par d, G p (lo+d))
    (hc : b + c*l < 1) (hc0 : 0 ≤ c)
    (h : ∀ᶠ d in 𝓝[>] 0, ∃ B T L : Op Dom F,
      Cost (S.box G d) n b B ∧ Cost (S.box G d) n c T ∧ Cost (S.box G d) n l L ∧
      ∀ f z, Reg (S.box G d) n f → Reg (S.box G d) n z →
        (∀ x ∈ S.win d, z x = B z x + T (fun y => L z y + f y) x) →
        ∀ x ∈ S.win d, x.2.1 ∈ Ico (lo+d) hi →
          P x (fderiv ℝ z x) = M.run S z x + f x) :
    Step n S M P G lo hi := by
  refine ⟨_, div_nonneg hc0 (sub_pos.mpr hc).le, ?_⟩
  filter_upwards [h, hg, self_mem_nhdsWithin] with d hw hg (hd : 0 < d) f hf hv
  obtain ⟨B, T, L, hB, hT, hL, hverify⟩ := hw
  obtain ⟨z, hz, he, hb⟩ := hB.solve hT hL hc hf
  have hz0 : Vanish S d lo z := by
    intro x hx hx'
    obtain ⟨e, he, hxw⟩ := Slab.smaller hx
    have hk : (S.box G d).zone (S.region (S.par d) e (lo+d)) :=
      ⟨_, _, he, _, by gcongr; exact hlo.2, rfl, Subset.rfl,
        Or.inr ⟨hlo.1.trans (le_add_of_nonneg_right hd.le), hg⟩⟩
    have hh := hb hk (le_refl 0) (fun y hy => by
      rw [hv y ((S.box G d).sub hk hy) hy.2.1.2, norm_zero])
      x ⟨hx.1, ⟨hxw.2.1.1.le, hx'⟩, Ioo_subset_Icc_self hxw.2.2⟩
    rw [mul_zero, norm_le_zero_iff] at hh
    exact hh
  refine ⟨z, hz, hz0, fun x hx hhi => ?_, hb⟩
  rcases lt_or_ge x.2.1 (lo+d) with hx'|hx'
  · have h0 : z =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Slab.win_nhds hx, continuousAt_snd.fst (ge_mem_nhds hx')]
        with y hy hy' using hz0 y hy hy'
    rw [h0.fderiv_eq, fderiv_fun_const, Pi.zero_apply, map_zero, hv x hx hx'.le,
      Moment.run_zero (hz0 x hx hx'.le) (fun _ ht => hz0 _ (setLab_win hd hx ht) hx'.le), add_zero]
  · exact hverify f z hf hz he x hx ⟨hx', hhi⟩

private lemma taper {l r : ℝ} (h : l < r) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, χ t ∈ Icc 0 1) ∧
      (∀ t ≤ l, χ t = 1) ∧ (∀ t ≥ r, χ t = 0) := by
  exact ⟨fun t => Real.smoothTransition ((r-t)/(r-l)),
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _),
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun t ht => Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)),
    fun t ht => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr h.le))⟩

variable [CompleteSpace F]

open ContinuousLinearMap in
lemma Step.splice {l r : ℝ} (hn : 1 ≤ n) (hab : S.a < S.b)
    (hM : ∀ x ∈ S.core, M.Smooth S n x) (hP : ∀ x ∈ S.core, ContDiffAt ℝ n P x)
    (h₁ : Step n S M P G lo r) (h₂ : Step n S M P G l hi)
    (hl : lo ≤ l) (hlr : l < r) :
    Step n S M P G lo hi := by
  obtain ⟨u, hu, hu'⟩ := exists_between hlr
  obtain ⟨χ, hχ, hχb, hχl, hχr⟩ := taper hu'
  let θ (x : Dom) := χ x.2.1
  have hθ : ContDiff ℝ ∞ θ := hχ.comp (contDiff_fst.comp contDiff_snd)
  let A (x : Dom) := P x ∘L ((smulRightL ℝ Dom F) (fderiv ℝ θ x))
  have hA x (hx : x ∈ S.core) : ContDiffAt ℝ n A x :=
    (hP x hx).clm_comp ((smulRightL ℝ Dom F).contDiff.contDiffAt.comp x
      (hθ.contDiffAt.fderiv_right (by exact_mod_cast (show (n:ℕ∞)+1 ≤ ⊤ from le_top))))
  obtain ⟨C, hC, hC'⟩ := uniform_margin S.compact_core (fun x hx => (hA x hx).continuousAt)
  obtain ⟨D, hD, h₁⟩ := h₁
  obtain ⟨E, hE, h₂⟩ := h₂
  obtain ⟨_, _, hm⟩ := M.eventual_cost hab hM
  refine ⟨D + E*(1+C*D), by positivity, ?_⟩
  filter_upwards [h₁, h₂, hm, Ioo_mem_nhdsGT (sub_pos.mpr hu),
    Slab.around_core hab hC',
    Slab.around_core hab (fun x hx => (hA x hx).eventually (by simp))]
    with d h₁ h₂ hm hd ha hr f hf hv
  obtain ⟨z, hz, hzv, hze, hzb⟩ := h₁ f hf hv
  have hθn : ContDiff ℝ n θ := hθ.of_le (by exact_mod_cast (show (n:ℕ∞) ≤ ⊤ from le_top))
  -- Force the correction, including the derivative of the cutoff.
  let g (x : Dom) := (1-θ x) • f x - A x (z x)
  have hg : Reg (S.box G d) n g := fun x hx =>
    ((contDiffAt_const.sub hθn.contDiffAt).smul (hf x hx)).sub ((hr x hx).clm_apply (hz x hx))
  have hgv : Vanish S d l g := by
    intro x _ hx
    have hx' : x.2.1 < u := hx.trans_lt (by linarith only [hd.2])
    have he : θ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [continuousAt_snd.fst (ge_mem_nhds hx')] with y hy using hχl _ hy
    dsimp only [g, A]
    rw [he.self_of_nhds, he.fderiv_eq, fderiv_fun_const, Pi.zero_apply, map_zero, comp_zero,
      zero_apply, sub_self, zero_smul, sub_zero]
  obtain ⟨w, hw, hwv, hwe, hwb⟩ := h₂ g hg hgv
  let v (x : Dom) := θ x • z x
  have hvr : Reg (S.box G d) n v := fun x hx => hθn.contDiffAt.smul (hz x hx)
  refine ⟨_, hvr.add hw, fun x hx ht => ?_, fun x hx ht => ?_, fun K hK B hB hb => ?_⟩
  · dsimp only [v]
    rw [hwv x hx (ht.trans (by gcongr)), hzv x hx ht, smul_zero, add_zero]
  · have hvM : M.run S v x = θ x • M.run S z x := M.run_smul S χ z x
    have hwgt : θ x • P x (fderiv ℝ z x) = M.run S v x + θ x • f x := by
      rw [hvM, ← smul_add]
      rcases lt_or_ge x.2.1 r with h|h
      · rw [hze x hx h]
      · rw [show θ x = 0 from hχr _ h, zero_smul, zero_smul]
    have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hder : P x (fderiv ℝ v x) = θ x • P x (fderiv ℝ z x) + A x (z x) := by
      unfold v
      rw [fderiv_fun_smul (hθn.contDiffAt.differentiableAt hn') ((hz x hx).differentiableAt hn'),
        map_add, map_smul]
      rfl
    rw [fderiv_fun_add ((hvr x hx).differentiableAt hn') ((hw x hx).differentiableAt hn'),
      map_add, hder, hwgt, hwe x hx ht,
      (hm G).base.add (hvr.add hw).low hvr.low hw.low (fun _ _ => rfl) x hx]
    unfold g
    rw [sub_smul, one_smul]
    abel
  · have aux (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (y : F) : ‖t • y‖ ≤ ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hz' := hzb hK hB hb
    have hg' : Bound K ((1+C*D)*B) g := by
      intro x hx
      have hv : 1-θ x ∈ Icc (0:ℝ) 1 :=
        ⟨sub_nonneg.mpr (hχb _).2, sub_le_self _ (hχb _).1⟩
      rw [add_mul, one_mul, mul_assoc]
      exact (norm_sub_le ..).trans (add_le_add ((aux _ hv _).trans (hb x hx))
        ((le_opNorm ..).trans (mul_le_mul (ha x ((S.box G d).sub hK hx)) (hz' x hx)
          (norm_nonneg _) hC.le)))
    intro x hx
    rw [add_mul, mul_assoc]
    exact (norm_add_le ..).trans (add_le_add ((aux _ (hχb _) _).trans (hz' x hx))
      (hwb hK (by positivity) hg' x hx))

def LocalStep (n : ℕ) (S : Slab) (M : Moment F) (P : Principal F)
    (G : Guard) (y : ℝ) : Prop :=
  ∃ lo hi, (lo = S.a ∨ lo ∈ Ico S.a y) ∧ y < hi ∧ Step n S M P G lo hi

lemma steps (hn : 1 ≤ n) (hab : S.a < S.b)
    (hM : ∀ x ∈ S.core, M.Smooth S n x) (hP : ∀ x ∈ S.core, ContDiffAt ℝ n P x)
    (h : ∀ y ∈ Icc S.a S.b, LocalStep n S M P G y) :
    ∃ r > S.b, Step n S M P G S.a r := by
  by_contra he
  let R := {r | Step n S M P G S.a r}
  obtain ⟨l, r, hl, hr, h₁⟩ := h _ (left_mem_Icc.mpr hab.le)
  have e : l = S.a := hl.resolve_right fun hx => not_lt_of_ge hx.1 hx.2
  subst l
  have hne : R.Nonempty := ⟨_, h₁⟩
  have hb : S.b ∈ upperBounds R := fun x hx => le_of_not_gt fun h => he ⟨x, h, hx⟩
  have hbd : BddAbove R := ⟨_, hb⟩
  obtain ⟨u, v, hu, hv, h₂⟩ := h (sSup R)
    ⟨hr.le.trans (le_csSup hbd h₁), csSup_le hne hb⟩
  have hu' : u ∈ Ico S.a (sSup R) :=
    hu.elim (fun e => ⟨e.ge, e.trans_lt (hr.trans_le (le_csSup hbd h₁))⟩) id
  obtain ⟨w, hw, hw'⟩ := exists_lt_of_lt_csSup hne hu'.2
  exact hv.not_ge (le_csSup hbd (Step.splice hn hab hM hP hw h₂ hu'.1 hw'))

theorem solve_of_local (hn : 1 ≤ n) (hab : S.a < S.b)
    (hM : ∀ x ∈ S.core, M.Smooth S n x) (hP : ∀ x ∈ S.core, ContDiffAt ℝ n P x)
    (h : ∀ y ∈ Icc S.a S.b, LocalStep n S M P G y) :
    ∃ C : ℝ, 0 < C ∧ ∀ f, Data n S f →
      ∃ z, Data n S z ∧
        (∀ x ∈ S.core, ∀ᶠ y in 𝓝 x, P y (fderiv ℝ z y) = M.run S z y + f y) ∧
        ∀ᶠ p in 𝓝 S.p, ∀ t ∈ S.seg, (G p t ∨ t = S.b) →
          ∀ B, 0 ≤ B → BoundAt S p t B f → BoundAt S p t (C*B) z := by
  obtain ⟨r, hr, C, hC, hs⟩ := steps hn hab hM hP h
  refine ⟨C+1, by positivity, fun f hf => ?_⟩
  have hv : ∀ᶠ d in 𝓝[>] 0, Vanish S d S.a f := by
    have hz := hf.zero
    rw [Slab.start, ← Icc_self S.a] at hz
    exact (Slab.around le_rfl hz).mono fun d hd x hx hx' =>
      hd x ⟨hx.1, ⟨hx.2.1.1.le, hx'⟩, hx.2.2⟩
  have hw := Slab.around_core hab (fun x hx => (hf.reg x hx).eventually (by simp))
  obtain ⟨d, hs, hv, hw, (hd : 0 < d)⟩ := (hs.and (hv.and (hw.and self_mem_nhdsWithin))).exists
  obtain ⟨z, hz, hzv, hze, hzb⟩ := hs f hw hv
  have sub := Slab.core_sub hab hd
  have si : S.seg = Icc S.a S.b := uIcc_of_le hab.le
  refine ⟨z, ⟨fun x hx => hz x (sub hx), fun x hx => ?_⟩, fun x hx => ?_, ?_⟩
  · have hxa : x.2.1 = S.a := hx.2.1
    have hxw := sub (show x ∈ S.core from ⟨hx.1, hxa.symm ▸ left_mem_uIcc, hx.2.2⟩)
    filter_upwards [Slab.win_nhds hxw, continuousAt_snd.fst
      (ge_mem_nhds (hxa.trans_lt (lt_add_of_pos_right _ hd)))] with y hy ht
    exact hzv y hy ht
  · have ht : x.2.1 < r := (show x.2.1 ∈ Icc S.a S.b from si ▸ hx.2.1).2.trans_lt hr
    filter_upwards [Slab.win_nhds (sub hx), continuousAt_snd.fst (gt_mem_nhds ht)]
      with y hy ht using hze y hy ht
  · have hp : S.par d ∈ 𝓝 S.p :=
      Ioo_mem_nhds (sub_lt_self _ hd) (lt_add_of_pos_right _ hd)
    filter_upwards [hp] with p hp t ht hg B hB hb
    rw [si] at ht
    have hk : S.Zone G d ({p} ×ˢ uIcc S.a t ×ˢ S.band) := by
      refine ⟨{p}, 0, ⟨le_rfl, hd⟩, t, ht.2.trans_lt (lt_add_of_pos_right _ hd), ?_,
        singleton_subset_iff.mpr hp, ?_⟩
      · rw [Slab.region, sub_zero, sub_zero, add_zero, Slab.band, uIcc_of_le ht.1]
      · rcases hg with hg|hg
        · right; exact ⟨ht.1, by simpa using hg⟩
        · left; exact hg.ge
    have hh := hzb hk hB (by
      rintro ⟨q, x, e⟩ ⟨(rfl : q = p), hx, he⟩
      exact hb x hx e he)
    exact fun x hx e he => (hh (p, x, e) ⟨rfl, hx, he⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB)

end RadialSolver
end

/-! ## The ordinary radial integral as a driver -/

namespace RadialSolver

open Filter Set Picard MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-- A short-duration bound, using the spread of points where the
integrand is nonzero. -/
lemma duration {Y : Type} [NormedAddCommGroup Y] {g : ℝ → Y} {L B δ : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖g t‖ ≤ L*B)
    (hd : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, g s ≠ 0 → g t ≠ 0 → L*|t-s| ≤ 2*δ) :
    (∫ t in (0:ℝ)..1, ‖g t‖) ≤ 4*δ*B := by
  by_cases hz : ∀ t ∈ Icc (0:ℝ) 1, g t = 0
  · have he : (∫ t in (0:ℝ)..1, ‖g t‖) = ∫ _t in (0:ℝ)..1, (0:ℝ) := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le zero_le_one]
      exact fun t ht => norm_eq_zero.mpr (hz t ht)
    rw [he, intervalIntegral.integral_zero]
    positivity
  push Not at hz
  obtain ⟨s, hs, hne⟩ := hz
  have hL' : 0 < L := hL.lt_of_ne (by
    rintro rfl; exact ((norm_pos_iff.mpr hne).trans_le (hb s hs)).ne (zero_mul _).symm)
  let r := 2*δ/L
  let K := Icc (0:ℝ) 1 ∩ Icc (s-r) (s+r)
  have hzero : ∀ t ∈ Icc (0:ℝ) 1 \ K, ‖g t‖ = 0 := by
    rintro t ⟨ht, hk⟩
    rw [norm_eq_zero]
    by_contra hne'
    have he := abs_le.mp (show |t-s| ≤ r from
      (le_div_iff₀' hL').mpr (hd s hs t ht hne hne'))
    exact hk ⟨ht, by constructor <;> linarith only [he.1, he.2]⟩
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc inter_subset_left hzero]
  have hv : volume K < ⊤ := (isCompact_Icc.inter isCompact_Icc).measure_lt_top
  calc
    _ ≤ L*B * volume.real K := (le_abs_self _).trans
      ((Real.norm_eq_abs _).ge.trans
        (norm_setIntegral_le_of_norm_le_const hv (fun t ht => (norm_norm _).le.trans (hb t ht.1))))
    _ ≤ L*B * volume.real (Icc (s-r) (s+r)) :=
      mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right isCompact_Icc.measure_lt_top.ne) (mul_nonneg hL hB)
    _ = 4*δ*B := by
      have hr : 0 ≤ r := div_nonneg (by positivity) hL
      rw [Real.volume_real_Icc, max_eq_left (by linarith only [hr])]
      have he : r*L = 2*δ := div_mul_cancel₀ _ hL'.ne'
      calc
        _ = (r*L) * (2*B) := by ring
        _ = _ := by rw [he]; ring

def setPos (x : Dom) (s : ℝ) : Dom := (x.1, s, x.2.2)

def dr : Dom := (0, 1, 0)

lemma setPos_der (x : Dom) : HasDerivAt (setPos x) dr x.2.1 :=
  (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {S : Slab} {G : Guard} {d : ℝ} {x : Dom}
    {M : Dom → F →L[ℝ] F}

/-- Integral operator along position at fixed label. -/
def radial (S : Slab) (M : Dom → F →L[ℝ] F) : Op Dom F :=
  fun f x => ∫ s in S.a..x.2.1, M (setPos x s) (f (setPos x s))

private def line (S : Slab) (p : Dom × ℝ) : Dom :=
  setPos p.1 ((p.1.2.1-S.a)*p.2+S.a)

private lemma line_lip {t} (ht : t ∈ Icc (0:ℝ) 1) :
    LipschitzWith 1 (fun x => line S (x, t)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  have h : dist ((x.2.1-S.a)*t+S.a) ((y.2.1-S.a)*t+S.a) ≤ dist x.2.1 y.2.1 := by
    rw [dist_add_right, Real.dist_eq, ← sub_mul, sub_sub_sub_cancel_right, Real.dist_eq,
      abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht.2
  exact max_le_max le_rfl (max_le_max h le_rfl)

private lemma line_pull (hab : S.a < S.b) :
    Pull (S.box G d) n 0 1 1 (line S) := by
  refine ⟨fun _ _ _ _ => contDiffAt_fst.fst.prodMk
      ((((contDiffAt_fst.snd.fst.sub contDiffAt_const).mul contDiffAt_snd).add
        contDiffAt_const).prodMk contDiffAt_fst.snd.snd),
    ?_, fun _ _ _ ht => norm_fderiv_le_of_lipschitz _ (line_lip ht)⟩
  rintro _ ⟨P, e, he, u, -, rfl, -, hg⟩ x hx t ht
  have ha : S.a ∈ Icc (S.a-e) u :=
    ⟨sub_le_self _ he.1, hg.elim (hab.le.trans ·) And.left⟩
  have hm := convex_Icc _ _ hx.2.1 ha ht.1 (sub_nonneg.mpr ht.2)
    (show t + (1-t) = 1 by ring)
  refine ⟨hx.1, ?_, hx.2.2⟩
  change (x.2.1-S.a)*t+S.a ∈ _
  rwa [show (x.2.1-S.a)*t+S.a = t*x.2.1 + (1-t)*S.a by ring]

lemma cost_radial (hab : S.a < S.b)
    {y δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hM : Reg (S.box G d) n M)
    (hb : ∀ x ∈ S.win d, ‖M x‖ ≤ B)
    (hs : ∀ x ∈ S.win d, M x ≠ 0 → |x.2.1-y| ≤ δ) :
    Cost (S.box G d) n (4*δ*B) (radial S M) := by
  have hp := line_pull (G := G) (d := d) (n := n) hab
  let L (p : Dom × ℝ) := (p.1.2.1-S.a) • M (line S p)
  have he : radial S M = driver 0 1 L (line S) := by
    funext f x
    symm
    simp only [driver, L, line, smul_apply, intervalIntegral.integral_smul]
    exact (intervalIntegral.smul_integral_comp_mul_add
      (fun t => M (setPos x t) (f (setPos x t))) _ _).trans
      (by rw [mul_zero, zero_add, mul_one, sub_add_cancel]; rfl)
  rw [he]
  refine (hp.cost (M := L) zero_le_one le_rfl (B := 4*δ*B) (by positivity)
    (fun x hx t ht => (contDiffAt_fst.snd.fst.sub contDiffAt_const).smul
      ((hM _ (hp.mem hx ht)).comp (x, t) (hp.reg x hx t ht))) ?_).mono (by rw [one_pow, mul_one])
  intro x hx
  have near t ht (ht' : L (x, t) ≠ 0) : |(x.2.1-S.a)*t+S.a-y| ≤ δ :=
    hs _ (hp.mem hx ht) fun h => ht' (by dsimp only [L]; rw [h, smul_zero])
  refine duration (abs_nonneg (x.2.1-S.a)) hB hδ (fun t ht => ?_)
    (fun s hs t ht hs' ht' => ?_)
  · dsimp only [L]
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb _ (hp.mem hx ht)) (abs_nonneg _)
  · rw [← abs_mul, abs_le]
    have a := abs_le.mp (near s hs hs')
    have b := abs_le.mp (near t ht ht')
    constructor <;> linarith only [a.1, a.2, b.1, b.2]

lemma radial_der [CompleteSpace F] (hab : S.a < S.b) (hd : 0 < d)
    {f} (hM : Reg (S.box G d) n M) (hf : Reg (S.box G d) n f)
    (hx : x ∈ S.win d) :
    HasDerivAt (fun t => radial S M f (setPos x t)) (M x (f x)) x.2.1 := by
  have ha : S.a ∈ Ioo (S.a-d) (S.b+d) :=
    ⟨sub_lt_self _ hd, hab.trans (lt_add_of_pos_right _ hd)⟩
  have hc : ContinuousOn (fun t => M (setPos x t) (f (setPos x t))) (Ioo (S.a-d) (S.b+d)) :=
    (hM.cont.clm_apply hf.cont).comp
      (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
      (fun _ ht => ⟨hx.1, ht, hx.2.2⟩)
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (ordConnected_Ioo.uIcc_subset ha hx.2.1)).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ hx.2.1)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx.2.1))

lemma pos_der {f : Dom → F} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t => f (setPos x t)) (fderiv ℝ f x dr) x.2.1 :=
  hf.hasFDerivAt.comp_hasDerivAt _ (setPos_der x)

end RadialSolver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
