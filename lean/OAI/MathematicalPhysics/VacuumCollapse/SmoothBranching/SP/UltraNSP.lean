module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP.NSP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubePath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Nonstationary phase in the ultrapower

Single-budget wrapper, allowing a hyperfinite number of integrations
by parts (and cube dimension), with power closure.

* `QB`: jets along a family of directions, through a single order, in
  cube norm. Quantifies over all internal words. Algebra estimates.
* `QSlope`: slope-gap hypotheses, in terms of `QB`.
* `N_ibp_bound`: pointwise decay.
* `nsp`: bound the integral via an integrable envelope.
* Supporting estimates for cubes of functions on Euclidean space with
  regularity assumed via `QB`: `N_gap_bound`, `N_bound_of_pd`,
  `QB.vanish_scale` (gain for a vanishing jet at the origin).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll

open scoped FastInstances FastInstances.Normed
open Ultra Micro Filter Topology

variable {ι : Type} {E F G H : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedAddCommGroup H] [NormedSpace ℝ E]
  {B : Budget} {b : Hy Box} {v : HC (ι → E)} {k : Hy ℕ} {x : HC E}
  {A C : Hy ℝ}

section

variable [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedSpace ℝ H]
  {f g : HC (E → F)}

structure QB (B : Budget) (b : Hy Box) (v : HC (ι → E)) (k : Hy ℕ)
    (x : HC E) (f : HC (E → F)) (A : Hy ℝ) : Prop where
  cd : Ev (b.At (ContDiffAt ℝ k f x))
  bound : ∀ l : Hy (List ι), Ev (l.length ≤ k) → b.N (Ds v l f x) ≲[B] A

namespace QB

theorem value (h : QB B b v k x f A) : b.N (f x) ≲[B] A :=
  h.bound [] (.of_forall (Nat.zero_le _))

theorem mono (h : QB B b v k x f A) (hAC : A ≲[B] C) : QB B b v k x f C :=
  ⟨h.cd, fun l hl => (h.bound l hl).trans hAC⟩

theorem out (h : QB B b v k x f A) :
    ∃ D : Hy ℝ, D ≲[B] A ∧ Ev (QJet b v k 1 x f D) := by
  obtain ⟨C, hC, -, hu⟩ := B.uniform (α := List ι)
    (fun l => l.length ≤ k) (fun l => b.N (Ds v l f x)) (fun _ => A) h.bound
  refine ⟨C * |A|, (B.bound_one.mpr hC).mul_left (.abs .rfl), ?_⟩
  filter_upwards [h.cd, hu] with _ hd hu
  refine ⟨zero_le_one, hd, fun l hl => ?_⟩
  rw [one_pow, one_mul]
  exact (le_abs_self _).trans (hu l hl)

theorem intro (hC : C ≲[B] A) (hq : Ev (QJet b v k 1 x f C)) :
    QB B b v k x f A := by
  refine ⟨filter_all _ => (¡hq).cd, fun l hl => .trans ?_ hC⟩
  apply Budget.Bound.of_le (.of_forall (b.N_nonneg _))
  filter_upwards [hq, hl] with _ hq hl
  simpa only [one_pow, one_mul] using hq.bound l hl

theorem of_le (h : QB B b v k x f A) {m : Hy ℕ} (hm : Ev (m ≤ k)) :
    QB B b v m x f A := by
  obtain ⟨_, hd, hq⟩ := h.out
  exact intro hd (filter_all _ => (¡hq).of_le ¡hm)

theorem congr (h : QB B b v k x f A) (he : Ev (b.At (f =ᶠ[𝓝 x] g))) :
    QB B b v k x g A := by
  obtain ⟨_, hd, hq⟩ := h.out
  exact intro hd (filter_all _ => (¡hq).congr ¡he)

theorem step (h : QB B b v (k+1) x f A) (i : Hy ι) :
    QB B b v k x (D (v i) f) A := by
  obtain ⟨_, hd, hq⟩ := h.out
  exact intro hd (filter_all _ => by simpa only [one_mul] using (¡hq).step i)

theorem const {c : HC F} (h : b.N c ≲[B] A) :
    QB B b v k x (fun _ => c) A :=
  intro h (.of_forall (QJet.const zero_le_one c))

theorem zero : QB B b v k x (fun _ => (0 : F)) A :=
  intro (.zero) (.of_forall (QJet.zero zero_le_one))

theorem add (h : QB B b v k x f A) (g' : QB B b v k x g A) :
    QB B b v k x (fun y => f y + g y) A := by
  obtain ⟨_, h1, q1⟩ := h.out
  obtain ⟨_, h2, q2⟩ := g'.out
  exact intro (h1.add h2) (filter_all _ => (¡q1).add ¡q2)

theorem neg (h : QB B b v k x f A) :
    QB B b v k x (fun y => - f y) A := by
  obtain ⟨_, hd, hq⟩ := h.out
  exact intro hd (filter_all _ => (¡hq).neg)

theorem sub (h : QB B b v k x f A) (g' : QB B b v k x g A) :
    QB B b v k x (fun y => f y - g y) A := by simp only [sub_eq_add_neg]; exact h.add g'.neg

theorem sum {α : Type*} {s : Finset α} {f : HC (α → E → F)}
    (h : ∀ i ∈ s, QB B b v k x (f i) A) :
    QB B b v k x (fun y => ∑ i ∈ s, f i y) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem clm (h : QB B b v k x f A) {L : Hy (F →L[ℝ] G)} (hL : ‖L‖ ≲[B] C) :
    QB B b v k x (fun y => L (f y)) (C * A) := by
  obtain ⟨_, hd, hq⟩ := h.out
  exact intro (hL.mul hd)
    (filter_all _ => (¡hq).clm L (norm_nonneg L) (L.le_opNorm))

theorem clm_const (h : QB B b v k x f A) (L : F →L[ℝ] G) :
    QB B b v k x (fun y => L (f y)) A := by
  simpa only [one_mul] using h.clm (L := L) (.const _)

theorem bilin {g : HC (E → G)} (h : QB B b v k x f A) (g' : QB B b v k x g C)
    (hk : B.PowClosed k) (L : F →L[ℝ] G →L[ℝ] H) :
    QB B b v k x (fun y => L (f y) (g y)) (A * C) := by
  obtain ⟨_, h1, q1⟩ := h.out
  obtain ⟨_, h2, q2⟩ := g'.out
  refine intro (hk.two_pow.mul_left (.mul_left (.const ‖L‖) (h1.mul h2))) ?_
  exact filter_all _ => (¡q1).bilin ¡q2 L (norm_nonneg L) (fun z w => by
    simpa only [mul_assoc] using L.le_opNorm₂ z w)

variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]

theorem smul [NormedSpace K F] [IsScalarTower ℝ K F]
    {f : HC (E → K)} (h : QB B b v k x f A) (g' : QB B b v k x g C)
    (hk : B.PowClosed k) :
    QB B b v k x (fun y => f y • g y) (A * C) :=
  h.bilin g' hk (ContinuousLinearMap.lsmul ℝ K)

theorem mul {f g : HC (E → K)} (h : QB B b v k x f A)
    (g' : QB B b v k x g C) (hk : B.PowClosed k) :
    QB B b v k x (fun y => f y * g y) (A * C) :=
  h.smul g' hk

theorem const_smul [NormedSpace K F] [IsScalarTower ℝ K F]
    (h : QB B b v k x f A) {c : Hy K} (hc : ‖c‖ ≲[B] C) :
    QB B b v k x (fun y => c • f y) (C * A) := by
  obtain ⟨_, hd, hq⟩ := h.out
  exact intro (hc.mul hd) (filter_all _ => (¡hq).const_smul c)

end QB
end

namespace NSP

theorem uniform_lower {f g : HC ℝ}
    (hg : Ev (b.At (0 ≤ g)))
    (h : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → vertex s f ≲[B] vertex s g) :
    ∃ C : Hy ℝ, C ≲[B] 1 ∧ Ev (0 ≤ C) ∧ Ev (b.At (f ≤ C * g)) := by
  obtain ⟨C, hc, hc0, h⟩ := B.uniform (α := Finset ℕ) (fun s => s ⊆ b.axes)
    (fun s => vertex s f) (fun s => vertex s g) h
  refine ⟨C, B.bound_one.mpr hc, hc0.mono (fun h => h.le), ?_⟩
  filter_upwards [hg, h] with _ hg h i hi
  have t : |f| ≤ C * |g| := h bits hi
  rw [abs_of_nonneg (show 0 ≤ g from hg hi)] at t
  exact (le_abs_self _).trans t

theorem loss_bound {d : Hy ℕ} (hk : B.PowClosed k) (hd : B.PowClosed d) (h : A ≲[B] 1) :
    QJet.loss k d A ≲[B] 1 := by
  have he := hd (Budget.Bound.add .rfl h)
  exact (hk (.add .rfl (.mul_left (hk.two_pow.mul_left hk.two_pow)
    (he.mul_left h)))).mul_left he

theorem stepCost_bound {d : Hy ℕ} (n : ℕ) (hk : B.PowClosed k) (hd : B.PowClosed d)
    (h : C ≲[B] 1) :
    stepCost n k d C ≲[B] 1 := by
  have hn : Nat.cast n ≲[B] 1 := .const _
  have hs : C^2 ≲[B] 1 := by simpa only [one_pow] using h.pow 2
  have ht := hk.two_pow
  have h1 : denCost n k C ≲[B] 1 := .add .rfl (hn.mul_left (ht.mul_left (h.mul_left h)))
  have h2 : invCost n k d C ≲[B] 1 := (loss_bound hk hd (hs.mul_left h1)).mul_left hs
  exact .mul_left (.add .rfl (hn.mul_left (ht.mul_left h))) (ht.mul_left h2)

end NSP

open NSP

namespace QB

variable [NormedSpace ℝ F]

private theorem out_fin_aux {α : Type*} {s : Finset α} {f : HC (α → E → F)}
    (h : ∀ i ∈ s, QB B b v k x (f i) A) :
    ∃ D : Hy ℝ, D ≲[B] A ∧ Ev (∀ i ∈ s, QJet b v k 1 x (f i) D) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, .zero, .of_forall (by simp)⟩
  | @insert i s hi ih =>
    obtain ⟨D, hd, qd⟩ := (h i (by simp)).out
    obtain ⟨C, hc, qc⟩ := ih (fun j hj => h j (by simp [hj]))
    refine ⟨max D C, hd.max hc, ?_⟩
    filter_upwards [qd, qc] with _ qd qc j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact qd.mono (le_max_left _ _)
    · exact (qc j hj).mono (le_max_right _ _)

theorem out_fin {α : Type*} [Fintype α] {f : HC (α → E → F)}
    (h : ∀ i, QB B b v k x (f i) A) :
    ∃ D : Hy ℝ, D ≲[B] A ∧ Ev (∀ i, QJet b v k 1 x (f i) D) := by
  simpa using out_fin_aux (s := .univ) (fun i _ => h i)

end QB

section
variable [Fintype ι] {φ : HC (E → ℝ)} {W : Hy ℝ}

/-- Slope hypotheses at a point (even at a cube of points). -/
structure QSlope (B : Budget) (b : Hy Box) (v : HC (ι → E)) (k : Hy ℕ)
    (x : HC E) (φ : HC (E → ℝ)) (W : Hy ℝ) : Prop where
  one : Ev (1 ≤ W)
  jet : ∀ i, QB B b v k x (D (v i) φ) W
  lower : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) →
    W ≲[B] vertex s (brk (slopeVec v φ x))

private theorem QSlope.out (h : QSlope B b v k x φ W) :
    ∃ C : Hy ℝ, C ≲[B] 1 ∧ Ev (∀ i, QJet b v k 1 x (D (v i) φ) (C * W)) ∧
      Ev (b.At (W ≤ C * brk (slopeVec v φ x))) := by
  obtain ⟨D, ⟨C, hC, _, hu⟩, hD⟩ := QB.out_fin h.jet
  obtain ⟨C', hC', _, hl⟩ := uniform_lower (f := W) (g := brk (slopeVec v φ x))
    (.of_forall (fun _ => (brk_pos _).le)) h.lower
  refine ⟨max C C', (B.bound_one.mpr hC).max hC', ?_, ?_⟩
  · filter_upwards [hu, hD, h.one] with _ hu hD hw i
    have hw0 := zero_le_one.trans hw
    rw [abs_of_nonneg hw0] at hu
    exact (hD i).mono (((le_abs_self _).trans hu).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0))
  · filter_upwards [hl] with _ hl i hi
    exact le_trans (hl hi) (mul_le_mul_of_nonneg_right (le_max_right _ _) (brk_pos _).le)

private theorem div_right (h : C ≲[B] A) (W : Hy ℝ) :
    C / W ≲[B] A / W := by
  simp only [div_eq_mul_inv]
  exact h.mul .rfl

variable [NormedSpace ℂ F] {a : HC (E → F)}

theorem QB.ibp (ha : QB B b v k x a A) (hp : QSlope B b v k x φ W)
    (hk : B.PowClosed k) (hd : B.PowClosed b.dim) {m n : Hy ℕ}
    (hm : Ev (m + n ≤ k)) :
    QB B b v m x (SP.ibp v φ a n) (A / W ^ n) := by
  obtain ⟨D, hD, qD⟩ := ha.out
  obtain ⟨C, hC, qC, hl⟩ := hp.out
  have hn : B.PowClosed n := hk.of_le (hm.mono (fun h => (Nat.le_add_left ..).trans h))
  have ht := hn (stepCost_bound (Fintype.card ι) hk hd hC)
  exact QB.intro (div_right (ht.mul_left hD) (W ^ n))
    (filter_all _ => (¡qD).ibp ¡hp.one ¡qC ¡hl ¡hm)

theorem N_ibp_bound (ha : QB B b v k x a A) (hp : QSlope B b v k x φ W)
    (hk : B.PowClosed k) (hd : B.PowClosed b.dim) :
    b.N (ibp v φ a k x) ≲[B] A / W ^ k :=
  (ha.ibp hp hk hd (m := 0) (n := k) (.of_forall (by simp))).value

theorem N_cis_ibp_bound (ha : QB B b v k x a A) (hp : QSlope B b v k x φ W)
    (hk : B.PowClosed k) (hd : B.PowClosed b.dim) :
    b.N (cis (φ x) • ibp v φ a k x) ≲[B] (1 + b.osc (φ x))^b.dim * (A / W^k) := by
  refine .trans (.of_le (.of_forall (b.N_nonneg _)) (.of_forall (b.N_smul_le ..))) ?_
  exact .mul (.of_le (.of_forall (b.N_nonneg _)) (.of_forall (N_cis_le ..)))
    (N_ibp_bound ha hp hk hd)

open MeasureTheory

private theorem N_integral_bound {α : Type*} [MeasurableSpace α] [Nonempty α]
    {μ : Hy (Measure α)} {f : HC (α → F)} {g : Hy (α → ℝ)}
    (hf : Ev (b.At (Integrable f μ))) (hg : Ev (Integrable g μ))
    (h : ∀ t : Hy α, b.N (f t) ≲[B] g t) :
    b.N (∫ t, f t ∂μ) ≲[B] ∫ t, |g t| ∂μ := by
  obtain ⟨C, hC, _, hu⟩ := B.uniform (fun _ => True) (fun t => b.N (f t)) g (fun t _ => h t)
  apply B.of_at hC
  filter_upwards [hf, hg, hu] with _ hf hg hu
  rw [abs_of_nonneg (b.N_nonneg _), abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _),
    ← integral_const_mul]
  exact (b.N_integral_le hf).trans (integral_mono (b.integrable_N hf)
    (hg.abs.const_mul _) (fun t => (le_abs_self _).trans (hu t trivial)))

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Nonstationary phase estimate in cube norm via an integrable envelope.
Suffices to check all pointwise jet and slope bounds on an internal
region Ω containing all supports. -/
theorem nsp {Ω : Hy (Set E)} {g : Hy (E → ℝ)}
    (hk : B.PowClosed k) (hd : B.PowClosed b.dim)
    (hs : Ev (b.At (HasCompactSupport a)))
    (hsΩ : Ev (b.At (tsupport a ⊆ Ω)))
    (hg : Ev (Integrable g μ))
    (hc : ∀ t : Hy E, Ev (t ∈ Ω) → Ev (b.At (ContDiffAt ℝ (k+1) φ t)))
    (h : ∀ t : Hy E, Ev (t ∈ Ω) →
      ∃ A W : Hy ℝ, QB B b v k t a A ∧ QSlope B b v k t φ W ∧
        (1 + b.osc (φ t))^b.dim * (A / W^k) ≲[B] g t) :
    b.N (∫ t, cis (φ t) • a t ∂μ) ≲[B] ∫ t, |g t| ∂μ := by
  have cd : Ev (∀ t ∈ Ω, b.At (ContDiffAt ℝ k a t ∧ ContDiffAt ℝ (k+1) φ t)) := by
    rw [ev_forall]
    intro t
    rw [ev_imp]
    intro ht
    obtain ⟨_, _, ha, -⟩ := h t ht
    filter_upwards [ha.cd, hc t ht] with _ ha hc
    exact fun _ hi => ⟨ha hi, hc hi⟩
  have ca : Ev (b.At (ContDiff ℝ k a)) := by
    filter_upwards [cd, hsΩ] with _ cd hsΩ i hi
    beta_reduce
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ tsupport a
    · exact (cd t (hsΩ hi ht) hi).1
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp ht)
  have cp : Ev (b.At (∀ t ∈ tsupport a, ContDiffAt ℝ (k+1) φ t)) := by
    filter_upwards [cd, hsΩ] with _ cd hsΩ i hi t ht
    exact (cd t (hsΩ hi ht) hi).2
  let f : HC (E → F) := fun t => cis (φ t) • ibp v φ a k t
  refine .trans (.of_ev_eq ?_) (N_integral_bound (b := b) (f := f) ?_ hg ?_)
  · filter_upwards [ca, hs, cp] with _ ca hs cp
    exact b.N_congr fun _ hi => (integral_ibp (ca hi) (hs hi) (cp hi)).symm
  · filter_upwards [ca, hs, cp] with _ ca hs cp i hi
    exact integrable_ibp (ca hi) (hs hi) (cp hi)
  · intro t
    by_cases ht : Ev (t ∈ Ω)
    · obtain ⟨_, _, ha, hp, hh⟩ := h t ht
      exact (N_cis_ibp_bound ha hp hk hd).trans hh
    refine .trans (.of_ev_eq ?_) .zero
    filter_upwards [ev_not.mpr ht, hsΩ] with _ ht hsΩ
    have hz : b.At (f t = 0) := by
      intro i hi
      have he : ibp v φ a k t = 0 :=
        image_eq_zero_of_notMem_tsupport fun he => ht (hsΩ hi (tsupport_ibp he))
      exact smul_eq_zero_of_right _ he
    rw [b.N_congr hz, Box.N_const, norm_zero]

end

/-! ## Jet estimates and dilations -/

section
variable [NormedSpace ℝ F]

theorem D_scale {f : E → F} {x : E} (t : ℝ)
    (hf : DifferentiableAt ℝ f (t • x)) (v) :
    D v (fun z => f (t • z)) x = t • D v f (t • x) := by
  refine (DFunLike.congr_fun (hf.hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul t)).fderiv v).trans ?_
  exact (fderiv ℝ f _).map_smul t v

theorem D_scale_eventually {f : E → F} {x : E} (t : ℝ)
    (hf : ContDiffAt ℝ 1 f (t • x)) (v) :
    D v (fun z => f (t • z)) =ᶠ[𝓝 x] fun z => t • D v f (t • z) := by
  have hc : ContinuousAt (fun z => t • z) x := continuousAt_const.smul continuousAt_id
  filter_upwards [hc.eventually (hf.eventually (by simp))] with y hy
  exact D_scale t (hy.differentiableAt one_ne_zero) v

theorem QJet.scale {b : Box} {v : Cu (ι → E)} {k : ℕ} {x : Cu E} {f : Cu (E → F)} {t A : ℝ}
    (h : QJet b v k 1 (t • x) f A) :
    QJet b v k ‖t‖ x (fun z => f (t • z)) A := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    refine QJet.build (norm_nonneg _) (fun _ hs => (h.cd hs).comp _
      (contDiffAt_const.smul contDiffAt_id)) h.value ?_
    rintro m rfl i
    have hi := h.step i
    rw [one_mul] at hi
    refine ((ih m (Nat.lt_succ_self m) hi).const_smul t).congr ?_
    intro _ hs
    exact (D_scale_eventually t ((h.cd hs).of_le (by exact_mod_cast Nat.succ_pos m)) _).symm

theorem QB.scale {f : HC (E → F)} {t : Hy ℝ} (h : QB B b v k (t • x) f A)
    (ht : t ≲[B] 1) (hk : B.PowClosed k) :
    QB B b v k x (fun z => f (t • z)) A := by
  obtain ⟨D, hD, q⟩ := h.out
  have hr : max 1 ‖t‖ ≲[B] 1 := .max .rfl ht.abs
  refine QB.intro ((hk hr).mul_left hD) ?_
  exact filter_all _ => ((¡q).scale.up (le_max_right _ _)).down (le_max_left _ _)

theorem QB.build [Fintype ι] {f : HC (E → F)}
    (hc : Ev (b.At (ContDiffAt ℝ (k+1) f x)))
    (hv : b.N (f x) ≲[B] A)
    (hd : ∀ i, QB B b v k x (D (v i) f) A) :
    QB B b v (k+1) x f A := by
  obtain ⟨D, hD, hd⟩ := QB.out_fin hd
  refine QB.intro (hv.max hD) ?_
  filter_upwards [hc, hd] with _ hc hd
  refine QJet.build zero_le_one (by simpa using hc) (le_max_left _ _) ?_
  rintro m he i
  cases Nat.succ.inj he
  rw [one_mul]
  exact (hd i).mono (le_max_right _ _)

theorem N_gap_bound {l r : Hy ℝ} {f f' : HC (ℝ → F)}
    (hlr : Ev (l ≤ r))
    (hd : Ev (∀ s ∈ Set.Icc l r, b.At (HasDerivAt f (f' s) s)))
    (hb : ∀ s : Hy ℝ, Ev (s ∈ Set.Icc l r) → b.N (f' s) ≲[B] A) :
    b.N (f r - f l) ≲[B] A * (r - l) := by
  obtain ⟨C, hC, _, hb⟩ := B.uniform (fun s => s ∈ Set.Icc l r)
    (fun s => b.N (f' s)) (fun _ => A) hb
  apply B.of_at hC
  filter_upwards [hlr, hd, hb] with _ hlr hd hb
  rw [abs_of_nonneg (b.N_nonneg _), abs_mul, abs_of_nonneg (sub_nonneg.mpr hlr),
    ← mul_assoc, mul_sub]
  refine b.N_sub_le_of_deriv (f' := f') (B := fun x => C * |A| * x) (B' := fun _ => C * |A|) hlr
    (fun s hs _ hi => (hd s hs hi).hasDerivWithinAt) (fun s _ => ?_)
    (fun s hs => (le_abs_self _).trans (hb s hs))
  apply HasDerivAt.hasDerivWithinAt
  simpa using (hasDerivAt_id' s).const_mul (C * |A|)

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
def axes (i : ι) : ι → ℝ := Pi.single i 1

theorem qb_axes {x : HC (ι → ℝ)} {f : HC ((ι → ℝ) → F)} :
    QB B b axes k x f A ↔
    Ev (b.At (ContDiffAt ℝ k f x)) ∧
    ∀ l : Hy (List ι), Ev (l.length ≤ k) → b.N (pds l f x) ≲[B] A := by
  unfold axes
  simp only [← Ds_coord]
  exact ⟨fun h => ⟨h.cd, h.bound⟩, fun h => ⟨h.1, h.2⟩⟩

omit [NormedSpace ℝ F] in
private theorem N_sum_bound {α : Type*} {s : Finset α} {f : HC (α → F)}
    (h : ∀ i ∈ s, b.N (f i) ≲[B] A) :
    b.N (∑ i ∈ s, f i) ≲[B] A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Box.N_const, norm_zero]
    exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine .trans (.of_le (.of_forall (b.N_nonneg _)) (.of_forall (b.N_add_le ..))) ?_
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem N_bound_of_pd {y : Hy (ι → ℝ)} {f : HC ((ι → ℝ) → F)}
    (h0 : Ev (b.At (f 0 = 0)))
    (hc : ∀ s : Hy ℝ, Ev (s ∈ Set.Icc (0 : ℝ) 1) → Ev (b.At (DifferentiableAt ℝ f (s • y))))
    (hb : ∀ s : Hy ℝ, Ev (s ∈ Set.Icc (0 : ℝ) 1) → ∀ i, b.N (pd i f (s • y)) ≲[B] A) :
    b.N (f y) ≲[B] ‖y‖ * A := by
  have hd : Ev (∀ s ∈ Set.Icc (0 : ℝ) 1, b.At (HasDerivAt (fun u : ℝ => f (u • y))
      (∑ i, y i • pd i f (s • y)) s)) := by
    rw [ev_forall]
    intro s
    rw [ev_imp]
    intro hs
    filter_upwards [hc s hs] with _ hc _ hi
    beta_reduce
    rw [← fderiv_apply_eq_sum_pd]
    have he : HasDerivAt (fun u : ℝ => u • y) y s := by
      simpa using (hasDerivAt_id' s).smul_const y
    exact (hc hi).hasFDerivAt.comp_hasDerivAt _ he
  have hg (s : Hy ℝ) (hs : Ev (s ∈ Set.Icc (0 : ℝ) 1)) :
      b.N (∑ i, y i • pd i f (s • y)) ≲[B] ‖y‖ * A := by
    apply N_sum_bound
    intro i _
    simp only [Box.N_const_smul]
    exact .mul (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm _ _))) (hb s hs i)
  have ht := N_gap_bound (.of_forall zero_le_one) hd hg
  simp only [one_smul, zero_smul, sub_zero, mul_one] at ht
  refine .trans (.of_ev_eq ?_) ht
  filter_upwards [h0] with _ h0
  exact b.N_congr fun _ hi => (sub_eq_self.mpr (h0 hi)).symm

omit [Fintype ι] in
def Vanish : ℕ → ((ι → ℝ) → F) → Prop
  | 0, _ => True
  | m+1, f => f 0 = 0 ∧ ∀ i, Vanish m (pd i f)

variable {t : Hy ℝ} {Ω : Hy (Set (ι → ℝ))} {f : HC ((ι → ℝ) → F)}

/-- Vanishing jets give gain upon dilation. The estimates are assumed on
an internal region Ω containing a budget-sized neighborhood of zero. -/
theorem QB.vanish_scale (hk : B.PowClosed k) (ht : t ≲[B] 1)
    (ho : ∀ z : Hy (ι → ℝ), ‖z‖ ≺[B] 1 → Ev (z ∈ Ω)) (m : ℕ)
    (h : ∀ z : Hy (ι → ℝ), Ev (z ∈ Ω) → QB B b axes (k+m) z f A)
    (hv : Ev (b.At (Vanish m f)))
    {R : Hy ℝ} (hR : 1 ≲[B] R) (y : Hy (ι → ℝ)) (hy : Ev (t • y ∈ Ω))
    (hyR : ‖y‖ ≲[B] R) :
    QB B b axes (k+m) y (fun z => f (t • z)) ((t * R)^m * A) := by
  induction m generalizing f y with
  | zero =>
    simp only [pow_zero, one_mul]
    exact (h _ hy).scale ht hk
  | succ m ih =>
    have hk' := hk.add (.const (m+1))
    by_cases hsmall : t * R ≺[B] 1
    swap
    · have hl : 1 ≲[B] (t * R)^(m+1) := by
        simpa only [one_pow] using (not_not.mp hsmall).pow (m+1)
      exact ((h _ hy).scale ht hk').mono (by simpa only [one_mul] using hl.mul (.refl A))
    have hin (z : Hy (ι → ℝ)) (hz : ‖z‖ ≲[B] R) : Ev (t • z ∈ Ω) := by
      apply ho
      simp only [norm_smul, Real.norm_eq_abs]
      exact fun h' => hsmall (h'.trans (.mul (.abs .rfl) hz))
    have hc (z : Hy (ι → ℝ)) (hz : ‖z‖ ≲[B] R) :
        Ev (b.At (ContDiffAt ℝ 1 f (t • z))) := by
      filter_upwards [(h _ (hin z hz)).cd] with _ hc i hi
      exact (hc hi).of_le (by exact_mod_cast Nat.succ_pos _)
    have hj (z : Hy (ι → ℝ)) (hz : ‖z‖ ≲[B] R) (i : ι) :
        QB B b axes (k+m) z (pd i (fun u => f (t • u))) (t * ((t * R)^m * A)) := by
      have hvi : Ev (b.At (Vanish m (pd i f))) := by
        filter_upwards [hv] with _ hv _ hi
        exact (hv hi).2 i
      have hi := ih (f := pd i f) (fun z hz => (h z hz).step i) hvi z (hin z hz) hz
      refine (hi.const_smul (c := t) (.abs .rfl)).congr ?_
      filter_upwards [hc z hz] with _ hc _ hu
      exact (D_scale_eventually t (hc hu) (axes i)).symm
    have hs (s : Hy ℝ) (hs : Ev (s ∈ Set.Icc (0 : ℝ) 1)) : ‖s • y‖ ≲[B] R := by
      have hb := Budget.Bound.of_le (b := B) hs.left hs.right
      simpa only [norm_smul, Real.norm_eq_abs] using hb.abs.mul_left hyR
    have hn : b.N (f (t • y)) ≲[B] ‖y‖ * (t * ((t * R)^m * A)) := by
      apply N_bound_of_pd (f := fun z => f (t • z))
      · simp only [smul_zero]
        filter_upwards [hv] with _ hv _ hi
        exact (hv hi).1
      · intro s hs'
        filter_upwards [hc _ (hs s hs')] with _ hc _ hi
        exact ((hc hi).differentiableAt one_ne_zero).comp _
          (differentiableAt_id.const_smul t)
      · exact fun s hs' i => (hj _ (hs s hs') i).value
    simp only [pow_succ', mul_assoc]
    rw [show (fun [UIdx] => t * (R * ((t * R)^m * A))) =
      (fun [UIdx] => R * (t * ((t * R)^m * A))) from funext fun _ => mul_left_comm ..]
    refine QB.build (k := k+m) ?_ (hn.trans (hyR.mul .rfl))
      (fun i => (hj y hyR i).mono ?_)
    · simpa only [Nat.add_assoc, Nat.cast_add, Nat.cast_one, add_assoc] using
        ((h _ hy).scale ht hk').cd
    · simpa only [one_mul] using hR.mul (.refl (t * ((t * R)^m * A)))

omit [DecidableEq ι] in
theorem QB.id (hx : b.N x ≲[B] A) (hv : ∀ i, b.N (v i) ≲[B] A) :
    QB B b v k x (fun y => y) A := by
  refine (QB.build (k := k) (f := fun y => y) (x := x)
      (.of_forall (by intro _ _ _; exact contDiffAt_id)) hx
    (fun i => (QB.const (hv i)).congr ?_)).of_le (.of_forall (Nat.le_succ _))
  exact .of_forall (by intro _ _ _; exact .of_forall (fun y => by simp [D]))

theorem QB.coord {x : HC (ι → ℝ)} (hx : b.N x ≲[B] A) (hA : 1 ≲[B] A) (i : ι) :
    QB B b axes k x (fun y => y i) A := by
  have hv (j : ι) : b.N (axes j) ≲[B] A := by
    simp only [Box.N_const]
    exact .trans (.const _) hA
  exact (QB.id hx hv).clm_const (ContinuousLinearMap.proj i)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP
