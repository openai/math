module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.RegTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Hölder calculus

The `HC` estimates (on any external domain) are particularly easy
to combine as standard constants need not be tracked.

In namespace `HC`:

* `precomp` for changes of variables. Special cases
  `affine`, `precomp_near` for composition with a fixed smooth function,
  `precomp_jet` for families uniformly bounded through one extra derivative.
* `postcomp` for smooth nonlinearities. Special cases `postcomp_near`
  for a fixed nonlinearity near a point and `postcomp_local` near each
  standard part. Also difference estimate `postcomp_sub`.
* `clm_apply` for applying operator fields. It gives the estimate at
  the *product* cost (use `of_one_mul`, `of_mul_one` to simplify).
  `clm` to estimate an operator field in finite dimensions via evaluating
  at fixed vectors. `map` for a fixed continuous linear map. `pi` to assemble
  components. `state`, `grad`, `hess`.
* `localize`: to prove an estimate on an external domain it suffices
  to treat the intersection with one halo at a time. `compact` for
  compact domains and halos of standard points.
* `jet` extracts pointwise bounds; `of_jet` to prove a Hölder estimate
  using an extra derivative on a convex domain.
* `interpolate` between different exponents (exponent zero amounts to
  the sup estimate on derivatives).
* `translate_sub`: finite difference estimate.

Also `exists_hb`, `exists_hc`, `exists_hc_on` to discharge hypotheses of
the form “some a priori regularity, with any internal cost” from mere
regularity through one extra derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Set Filter
open scoped Topology FastInstances FastInstances.Normed

variable {n m k : ℕ} {α β : ℝ}
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {U : Hy (V n) → Prop} {f g : Hy (V n → E)} {C D : Hy ℝ}

/-! ## Scalar auxiliaries -/

theorem bnd_mul_left {x y : Hy ℝ} (hx : x ≲ 1) (hy : y ≲ C) : x * y ≲ C := by
  simpa only [one_mul] using hx.mul hy

theorem bnd_mul_right {x y : Hy ℝ} (hx : x ≲ C) (hy : y ≲ 1) : x * y ≲ C := by
  simpa only [mul_one] using hx.mul hy

theorem bnd_rpow {x y : Hy ℝ} (hα : 0 ≤ α) (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y))
    (h : x ≲ y) : x ^ α ≲ y ^ α := by
  obtain ⟨c, hc, h⟩ := h
  refine .of_at (c ^ α) ?_
  filter_upwards [hx, hy, h] with _ hx hy he
  rw [abs_of_nonneg hx, abs_of_nonneg hy] at he
  rw [abs_of_nonneg (Real.rpow_nonneg hx _), abs_of_nonneg (Real.rpow_nonneg hy _),
    ← Real.mul_rpow hc.le hy]
  exact Real.rpow_le_rpow hx he hα

theorem tiny_rpow {x : Hy ℝ} (hα : 0 < α) (hx : x ≺ 1) : x ^ α ≺ 1 := by
  have h : Halo 0 x := by
    show dist x 0 ≺ 1
    simp only [Real.dist_eq, sub_zero]
    exact (abs_same x).1.trans_strict hx
  have h' : Near (𝓝 0) (x ^ α) := by
    rw [← Real.zero_rpow hα.ne']
    exact ((halo_std 0 x).mp h).map (Real.continuousAt_rpow_const _ _ (.inr hα.le))
  have h'' := (halo_std 0 _).mpr h'
  rw [Halo] at h''
  simp only [Real.dist_eq, sub_zero] at h''
  exact (abs_same _).2.trans_strict h''

/-- For a distance which isn't tiny, lower boundedness of its rpow. -/
theorem one_bnd_rpow {x : Hy ℝ} (hα : 0 ≤ α) (hx : Ev (0 ≤ x))
    (h : 1 ≲ x) : 1 ≲ x ^ α := by
  simpa only [Real.one_rpow] using bnd_rpow hα (.of_forall zero_le_one) hx h

omit [NormedSpace ℝ E] in
theorem bnd_norm_add {x y : Hy E} (hx : ‖x‖ ≲ C) (hy : ‖y‖ ≲ C) :
    ‖x + y‖ ≲ C :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (hx.add hy)

omit [NormedSpace ℝ E] in
theorem bnd_norm_sub {x y : Hy E} (hx : ‖x‖ ≲ C) (hy : ‖y‖ ≲ C) :
    ‖x - y‖ ≲ C :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..))) (hx.add hy)

theorem bnd_norm_apply {L : Hy (E →L[ℝ] F)} {x : Hy E}
    (hL : ‖L‖ ≲ C) (hx : ‖x‖ ≲ D) : ‖L x‖ ≲ C * D :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm _))) (hL.mul hx)

omit [NormedSpace ℝ E] in
/-- To bound a difference for all pairs it suffices to treat tiny gaps. -/
theorem bnd_of_tiny {r : Hy ℝ} {x y : Hy E} (hα : 0 ≤ α) (hr : Ev (0 ≤ r))
    (hx : ‖x‖ ≲ C) (hy : ‖y‖ ≲ C)
    (h : (r ≺ 1) → ‖x - y‖ ≲ C * r ^ α) : ‖x - y‖ ≲ C * r ^ α := by
  by_cases hl : 1 ≲ r
  · apply (bnd_norm_sub hx hy).trans
    simpa only [mul_one] using (Bound.refl C).mul (one_bnd_rpow hα hr hl)
  · exact h hl

namespace HC
open SmoothBranching.Extensions

theorem localize (hα : 0 ≤ α)
    (h : ∀ x : Hy (V n), U x → HC α k (fun y => Halo x y ∧ U y) f C) :
    HC α k U f C := by
  have val l (hl : List.length l ≤ k) (x : Hy (V n)) (hx : U x) :=
    (h x hx).bound l hl x ⟨.refl _, hx⟩
  refine ⟨fun x hx => (h x hx).cd x ⟨.refl _, hx⟩, val, ?_⟩
  intro l hl x hx y hy
  apply bnd_of_tiny hα (.of_forall dist_nonneg) (val l hl x hx) (val l hl y hy)
  exact fun ht => (h x hx).holder l hl x ⟨.refl _, hx⟩ y ⟨Halo.symm ht, hy⟩

theorem decrease (h : HC α k U f C) (hβ : 0 ≤ β) (hle : β ≤ α) :
    HC β k U f C := by
  refine ⟨h.cd, h.bound, ?_⟩
  intro l hl x hx y hy
  refine bnd_of_tiny hβ (.of_forall dist_nonneg) (h.bound l hl x hx) (h.bound l hl y hy)
    fun ht => (h.holder l hl x hx y hy).trans (Bound.rfl.mul ?_)
  refine .of_le (.of_forall (Real.rpow_nonneg dist_nonneg _)) ?_
  filter_upwards [Halo.ball ht zero_lt_one] with _ h
  exact Real.rpow_le_rpow_of_exponent_ge' dist_nonneg (Metric.mem_ball.mp h).le hβ hle

theorem halo (h : HC α k U f 1) (hα : 0 < α)
    {x y : Hy (V n)} (hx : U x) (hy : U y) (he : Halo x y) :
    Halo (f x) (f y) := by
  unfold Halo
  simp only [dist_eq_norm]
  apply (h.diff y hy x hx).trans_strict
  simpa only [one_mul] using tiny_rpow hα he

theorem order_zero
    (hd : ∀ x : Hy (V n), U x → Ev (ContDiffAt ℝ 0 f x))
    (hv : ∀ x : Hy (V n), U x → ‖f x‖ ≲ C)
    (ht : ∀ x : Hy (V n), U x → ∀ y : Hy (V n), U y →
      ‖f x - f y‖ ≲ C * dist x y ^ α) :
    HC α 0 U f C where
  cd := by simpa only [Nat.cast_zero] using hd
  bound l hl := by simp at hl; subst l; exact hv
  holder l hl := by simp at hl; subst l; exact ht

/-- Assemble from the order zero estimate and estimates on first partials. -/
theorem assembly
    (hd : ∀ x : Hy (V n), U x → Ev (ContDiffAt ℝ k f x))
    (hv : ∀ x : Hy (V n), U x → ‖f x‖ ≲ C)
    (ht : ∀ x : Hy (V n), U x → ∀ y : Hy (V n), U y →
      ‖f x - f y‖ ≲ C * dist x y ^ α)
    (hp : ∀ m, k = m+1 → ∀ i, HC α m U (pd i f) C) :
    HC α k U f C := by
  cases k with
  | zero => exact order_zero (by simpa only [Nat.cast_zero] using hd) hv ht
  | succ m =>
    refine ⟨hd, ?_, ?_⟩
    · intro l
      induction l using List.reverseRecOn with
      | nil => exact fun _ => hv
      | append_singleton l i =>
        intro hl
        simp only [pds_append]
        exact (hp m rfl i).bound l (by simpa using hl)
    · intro l
      induction l using List.reverseRecOn with
      | nil => exact fun _ => ht
      | append_singleton l i =>
        intro hl
        simp only [pds_append]
        exact (hp m rfl i).holder l (by simpa using hl)

theorem congr (h : HC α k U f C)
    (he : ∀ x : Hy (V n), U x → Ev (f =ᶠ[𝓝 x] g)) :
    HC α k U g C where
  cd x hx := by
    filter_upwards [h.cd x hx, he x hx] with _ hd he using hd.congr_of_eventuallyEq he.symm
  bound l hl x hx := (h.bound l hl x hx).congr
    ((he x hx).mono fun e => congrArg norm e.pds_eq) (.of_forall rfl)
  holder l hl x hx y hy := by
    refine (h.holder l hl x hx y hy).congr ?_ (.of_forall rfl)
    filter_upwards [he x hx, he y hy] with _ ex ey
    rw [ex.pds_eq, ey.pds_eq]

theorem congr_f (h : HC α k U f C) (he : Ev (f = g)) :
    HC α k U g C :=
  h.congr fun _ _ => he.mono fun e => e ▸ EventuallyEq.rfl

/-! ## Linear operations -/

theorem const {a : Hy E} (ha : ‖a‖ ≲ C) :
    HC α k U (fun _ => a) C := by
  have hb : Ev (HB α k (n := n) univ (fun _ => a) ‖a‖) :=
    .of_forall (hb_const le_rfl)
  exact ((of_ev hb).mono ha).subset fun _ _ => .of_forall trivial

theorem zero : HC α k U (fun _ => (0:E)) C :=
  const (by simp only [norm_zero]; exact .zero)

theorem add (hf : HC α k U f C) (hg : HC α k U g C) :
    HC α k U (fun x => f x + g x) C := by
  have he (l) (hl : List.length l ≤ k) (x : Hy (V n)) (hx : U x) :
      Ev (pds l (fun z => f z + g z) x = pds l f x + pds l g x) := by
    filter_upwards [(hf.lower hl).cd x hx, (hg.lower hl).cd x hx] with _ hf hg
    exact pds_fun_add hf hg
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    filter_upwards [hf.cd x hx, hg.cd x hx] with _ hf hg using hf.add hg
  · intro l hl x hx
    exact (bnd_norm_add (hf.bound l hl x hx) (hg.bound l hl x hx)).congr
      ((he l hl x hx).mono fun h => congrArg norm h.symm) (.of_forall rfl)
  · intro l hl x hx y hy
    refine (bnd_norm_add (hf.holder l hl x hx y hy) (hg.holder l hl x hx y hy)).congr
      ?_ (.of_forall rfl)
    filter_upwards [he l hl x hx, he l hl y hy] with _ ex ey
    rw [ex, ey, add_sub_add_comm]

theorem clm_map {L : Hy (E →L[ℝ] F)} (hf : HC α k U f C) (hL : ‖L‖ ≲ D) :
    HC α k U (fun x => L (f x)) (D * C) := by
  have he (l) (hl : List.length l ≤ k) (x : Hy (V n)) (hx : U x) :
      Ev (pds l (fun z => L (f z)) x = L (pds l f x)) :=
    ((hf.lower hl).cd x hx).mono (pds_clm_comp L)
  refine ⟨?_, ?_, ?_⟩
  · exact fun x hx => (hf.cd x hx).mono (L.contDiff.comp_contDiffAt x)
  · intro l hl x hx
    exact (bnd_norm_apply hL (hf.bound l hl x hx)).congr
      ((he l hl x hx).mono fun h => congrArg norm h.symm) (.of_forall rfl)
  · intro l hl x hx y hy
    simp only [mul_assoc]
    refine (bnd_norm_apply hL (hf.holder l hl x hx y hy)).congr ?_ (.of_forall rfl)
    filter_upwards [he l hl x hx, he l hl y hy] with _ ex ey
    rw [ex, ey, map_sub]

theorem map (L : E →L[ℝ] F) (hf : HC α k U f C) :
    HC α k U (fun x => L (f x)) C := by
  simpa only [one_mul] using hf.clm_map (L := L) (.const _)

theorem neg (hf : HC α k U f C) :
    HC α k U (fun x => -f x) C :=
  hf.map (-ContinuousLinearMap.id ℝ E)

theorem sub (hf : HC α k U f C) (hg : HC α k U g C) :
    HC α k U (fun x => f x - g x) C := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → V n → E)}
    (h : ∀ i ∈ s, HC α k U (f i) C) :
    HC α k U (fun x => ∑ i ∈ s, f i x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem fst {p : Hy (V n → E × F)} (h : HC α k U p C) :
    HC α k U (fun x => (p x).1) C :=
  h.map (.fst ℝ E F)

theorem snd {p : Hy (V n → E × F)} (h : HC α k U p C) :
    HC α k U (fun x => (p x).2) C :=
  h.map (.snd ℝ E F)

theorem prodMk {g : Hy (V n → F)} (hf : HC α k U f C) (hg : HC α k U g C) :
    HC α k U (fun x => (f x, g x)) C := by
  apply ((hf.map (.inl ℝ E F)).add (hg.map (.inr ℝ E F))).congr_f
  exact .of_forall (funext fun x => Prod.ext (add_zero _) (zero_add _))

section

variable {ι : Type*} [Fintype ι] {P : ι → Type*}
    [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)]
    {p : Hy (V n → ∀ i, P i)}

theorem apply (h : HC α k U p C) (i : ι) :
    HC α k U (fun x => p x i) C :=
  h.map (.proj i)

theorem pi (h : ∀ i, HC α k U (fun x => p x i) C) :
    HC α k U p C := by
  classical
  have hh : HC α k U (fun x => ∑ i, Pi.single i (p x i)) C :=
    sum (f := fun i x => Pi.single i (p x i)) fun i _ =>
      (h i).map (.single ℝ P i)
  simpa only [Finset.univ_sum_single] using hh

end

section

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {p : Hy (V n → Matrix ι κ E)}

theorem entry (h : HC α k U p C) (i : ι) (j : κ) :
    HC α k U (fun x => p x i j) C := by
  have hh : HC α k U (fun x (i : ι) (j : κ) => p x i j) C := h
  exact (hh.apply i).apply j

theorem matrix (h : ∀ i j, HC α k U (fun x => p x i j) C) :
    HC α k U p C := by
  have hh : HC α k U (fun x (i : ι) (j : κ) => p x i j) C :=
    pi fun i => pi (h i)
  exact hh

end

variable {L : Hy (V n → E →L[ℝ] F)}

theorem apply_const (h : HC α k U L C) (v : E) :
    HC α k U (fun x => L x v) C :=
  h.map (ContinuousLinearMap.apply ℝ F v)

/-- Control an operator field via its action on constant vectors. -/
theorem clm [FiniteDimensional ℝ E]
    (h : ∀ v : E, HC α k U (fun x => L x v) C) :
    HC α k U L C := by
  let b := Module.finBasis ℝ E
  let T (i) := ContinuousLinearMap.smulRightL ℝ E F
    (LinearMap.toContinuousLinearMap (b.coord i))
  have e (ℓ : E →L[ℝ] F) : ∑ i, T i (ℓ (b i)) = ℓ := by
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    change ∑ i, (b.repr v) i • ℓ (b i) = ℓ v
    simp only [← map_smul, ← map_sum, b.sum_repr]
  have hh : HC α k U (fun x => ∑ i, T i (L x (b i))) C :=
    sum (f := fun i x => T i (L x (b i))) fun i _ => (h (b i)).map (T i)
  simpa only [e] using hh

/-! ## Bilinear operations -/

theorem ev_diff (h : HC α (k+1) U f C) (x : Hy (V n)) (hx : U x) :
    Ev (∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z) := by
  filter_upwards [h.cd x hx] with _ hd
  exact (hd.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)

theorem clm_apply (hL : HC α k U L C) (hf : HC α k U f D) :
    HC α k U (fun x => L x (f x)) (C * D) := by
  induction k using Nat.strong_induction_on generalizing L f with
  | h k ih =>
    apply assembly
    · intro x hx
      filter_upwards [hL.cd x hx, hf.cd x hx] with _ hL hf using hL.clm_apply hf
    · exact fun x hx => bnd_norm_apply (hL.val x hx) (hf.val x hx)
    · intro x hx y hy
      have e : Ev (L x (f x) - L y (f y) =
          (L x - L y) (f x) + L y (f x - f y)) := .of_forall (by
        intro
        rw [sub_apply, map_sub, sub_add_sub_cancel])
      apply Bound.trans (.of_ev_eq (e.mono fun h => congrArg norm h))
      apply bnd_norm_add
      · exact (bnd_norm_apply (hL.diff x hx y hy) (hf.val x hx)).trans
          (.of_ev_eq (.of_forall (mul_right_comm ..)))
      · simp only [mul_assoc]
        exact bnd_norm_apply (hL.val y hy) (hf.diff x hx y hy)
    · rintro m rfl i
      have hh := (ih m (Nat.lt_succ_self m) (hL.pd i) (hf.lower (Nat.le_succ _))).add
        (ih m (Nat.lt_succ_self m) (hL.lower (Nat.le_succ _)) (hf.pd i))
      refine hh.congr fun x hx => ?_
      filter_upwards [hL.ev_diff x hx, hf.ev_diff x hx] with _ hL hf
      filter_upwards [hL, hf] with z hL hf using (pd_clm_apply hL hf).symm

theorem bilinear (B : E →L[ℝ] F →L[ℝ] G) {g : Hy (V n → F)}
    (hf : HC α k U f C) (hg : HC α k U g D) :
    HC α k U (fun x => B (f x) (g x)) (C * D) :=
  (hf.map B).clm_apply hg

theorem smul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [Module R E]
    [IsBoundedSMul R E] [IsScalarTower ℝ R E]
    {a : Hy (V n → R)} (ha : HC α k U a C) (hf : HC α k U f D) :
    HC α k U (fun x => a x • f x) (C * D) :=
  ha.bilinear (.lsmul ℝ R) hf

theorem mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {a b : Hy (V n → R)} (ha : HC α k U a C) (hb : HC α k U b D) :
    HC α k U (fun x => a x * b x) (C * D) :=
  ha.bilinear (.mul ℝ R) hb

theorem const_smul {a : Hy ℝ} (hf : HC α k U f C) (ha : a ≲ D) :
    HC α k U (fun x => a • f x) (D * C) :=
  (const ha.abs).smul hf

theorem of_one_mul (h : HC α k U f (1 * C)) : HC α k U f C := by
  simpa only [one_mul] using h

theorem of_mul_one (h : HC α k U f (C * 1)) : HC α k U f C := by
  simpa only [mul_one] using h

/-! ## Derivatives -/

protected theorem grad (h : HC α (k+1) U f C) :
    HC α k U (grad f) C :=
  pi h.pd

protected theorem hess (h : HC α (k+2) U f C) :
    HC α k U (hess f) C :=
  pi fun i => pi fun j => (h.pd j).pd i

protected theorem state (h : HC α (k+2) U f C) :
    HC α k U (state f) C :=
  (h.lower (Nat.le_add_right ..)).prodMk
    ((h.lower (Nat.le_succ (k+1))).grad.prodMk h.hess)

protected theorem fderiv (h : HC α (k+1) U f C) :
    HC α k U (fderiv ℝ f) C := by
  refine clm fun v => ?_
  simp only [fderiv_apply_eq_sum_pd]
  refine sum (f := fun i x => v i • pd i f x) fun i _ => ?_
  exact ((h.pd i).const_smul (.const (v i))).of_one_mul

end HC

/-! ## Precomposition

In its general version we don't assume a size bound on the
inner function, only on its derivatives.
-/

theorem pd_comp_eventually {p : V n → E} {q : E → F} {x : V n}
    (hp : ContDiffAt ℝ (k + 1 : ℕ) p x) (hq : ContDiffAt ℝ (k + 1 : ℕ) q (p x)) (i) :
    (fun y => fderiv ℝ q (p y) (pd i p y)) =ᶠ[𝓝 x] pd i (fun y => q (p y)) := by
  filter_upwards [hp.eventually (by simp), hp.continuousAt.eventually (hq.eventually (by simp))]
    with _ hp hq using (pd_comp (hq.differentiableAt (by simp))
      (hp.differentiableAt (by simp))).symm

section

theorem HC.precomp' {W : Hy (V m) → Prop} {f : Hy (V m → E)} {p : Hy (V n → V m)}
    (hf : HC α k W f C) (hα : 0 ≤ α)
    (hm : ∀ x : Hy (V n), U x → W (p x))
    (hd : ∀ x : Hy (V n), U x → Ev (ContDiffAt ℝ k p x))
    (hl : ∀ x : Hy (V n), U x → ∀ y : Hy (V n), U y →
      dist (p x) (p y) ≲ dist x y)
    (hp : ∀ i ℓ, ℓ + 1 ≤ k → HC α ℓ U (pd i p) 1) :
    HC α k U (fun x => f (p x)) C := by
  induction k using Nat.strong_induction_on generalizing E with
  | h k ih =>
    apply HC.assembly
    · intro x hx
      filter_upwards [hf.cd (p x) (hm x hx), hd x hx] with _ hf hd using hf.comp x hd
    · exact fun x hx => hf.val _ (hm x hx)
    · exact fun x hx y hy => (hf.diff _ (hm x hx) _ (hm y hy)).trans
        (Bound.rfl.mul (bnd_rpow hα (.of_forall dist_nonneg) (.of_forall dist_nonneg)
          (hl x hx y hy)))
    · rintro t rfl i
      have hr := ih t (Nat.lt_succ_self t) hf.fderiv
        (fun x hx => (hd x hx).mono fun h => h.of_le (by exact_mod_cast Nat.le_succ t))
        (fun i ℓ ht => hp i ℓ (ht.trans (Nat.le_succ _)))
      refine (hr.clm_apply (hp i t le_rfl)).of_mul_one.congr fun x hx => ?_
      filter_upwards [hd x hx, hf.cd (p x) (hm x hx)] with _ h₁ h₂ using pd_comp_eventually h₁ h₂ i

variable {W : Hy (V m) → Prop} {f' : Hy (V m → E)} {p : Hy (V n → V m)}

theorem HC.precomp (hf : HC α k W f' C) (hp : HC α k U p 1) (hα : 0 ≤ α)
    (hm : ∀ x : Hy (V n), U x → W (p x))
    (hl : ∀ x : Hy (V n), U x → ∀ y : Hy (V n), U y →
      dist (p x) (p y) ≲ dist x y) :
    HC α k U (fun x => f' (p x)) C :=
  hf.precomp' hα hm hp.cd hl (fun i _ h => (hp.lower h).pd i)

theorem HC.affine {L : Hy (V n →L[ℝ] V m)} {a : Hy (V m)}
    (hf : HC α k W f' C) (hα : 0 ≤ α) (hL : ‖L‖ ≲ 1)
    (hm : ∀ x : Hy (V n), U x → W (a + L x)) :
    HC α k U (fun x => f' (a + L x)) C := by
  apply hf.precomp' (p := fun x => a + L x) hα hm
  · exact fun _ _ => .of_forall (contDiffAt_const.add L.contDiff.contDiffAt)
  · intro x _ y _
    simp only [dist_add_left]
    simp only [dist_eq_norm, ← map_sub]
    simpa only [one_mul] using bnd_norm_apply hL (Bound.refl (‖x - y‖))
  · intro i _ _
    have hb := bnd_norm_apply hL (Bound.const ‖(Pi.single i (1:ℝ))‖)
    simp only [one_mul] at hb
    apply (HC.const hb).congr_f
    exact .of_forall (funext fun z => by rw [pd, fderiv_const_add, L.fderiv])

end

variable {W : Hy (V n) → Prop}

theorem HC.translate (hf : HC α k W f C) (a : Hy (V n)) (hα : 0 ≤ α)
    (hm : ∀ x : Hy (V n), U x → W (a + x)) :
    HC α k U (fun x => f (a + x)) C :=
  hf.affine (L := ContinuousLinearMap.id ℝ (V n)) hα (.const _) hm

theorem HC.comp_zoom (hf : HC α k W f C)
    (a : Hy (V n)) {r : Hy ℝ} (hα : 0 ≤ α) (hr : r ≲ 1)
    (hm : ∀ x : Hy (V n), U x → W (zoom a r x)) :
    HC α k U (fun x => f (zoom a r x)) C := by
  apply hf.affine (a := a) (L := r • ContinuousLinearMap.id ℝ (V n)) hα _ hm
  simp only [norm_smul, Real.norm_eq_abs]
  exact bnd_mul_left hr.abs (.const _)

/-! ## Mean value estimates -/

theorem bnd_mvt {p : Hy (E → F)} {x y : Hy E}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ p z) ∧ ‖fderiv ℝ p z‖ ≲ C) :
    ‖p x - p y‖ ≲ C * dist x y := by
  obtain ⟨d, hd, _, hb⟩ := Budget.base.uniform (· ∈ segment ℝ x y)
    (fun z => ‖fderiv ℝ p z‖) (fun _ => C)
    (fun z hz => Budget.bound_base.mpr (h z hz).2)
  have he : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ p z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).1
  apply Bound.trans _ ((bnd_mul_left hd (Bound.refl C).abs).mul .rfl)
  apply Bound.of_le (.of_forall (norm_nonneg _))
  filter_upwards [hb, he] with _ hb he
  rw [dist_eq_norm]
  exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le he
    (fun z hz => (le_abs_self _).trans (hb z hz)) (right_mem_segment ..) (left_mem_segment ..)

def SegClosed (S : Hy E → Prop) : Prop :=
  ∀ x : Hy E, S x → ∀ y : Hy E, S y → ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → S z

namespace SegClosed

theorem halo (a : Hy E) : SegClosed (Halo a) := by
  intro x hx y hy z hz
  refine halo_iff.mpr fun r hr => ?_
  filter_upwards [hx.ball hr, hy.ball hr, hz] with _ hx hy hz
  exact (convex_ball a r).segment_subset hx hy hz

theorem inter {S T : Hy E → Prop} (h : SegClosed S) (h' : SegClosed T) :
    SegClosed (fun x => S x ∧ T x) :=
  fun x hx y hy z hz => ⟨h x hx.1 y hy.1 z hz, h' x hx.2 y hy.2 z hz⟩

theorem convex {s : Hy (Set E)} (h : Ev (Convex ℝ s)) :
    SegClosed (fun x => Ev (x ∈ s)) := by
  intro x hx y hy z hz
  filter_upwards [h, hx, hy, hz] with _ h hx hy hz using h.segment_subset hx hy hz

protected theorem halfHalo (ν : Fin n) (a : Hy (V n)) : SegClosed (halfHalo ν a) :=
  (halo a).inter (convex (.of_forall (by intro; exact convex_half ν)))

end SegClosed

theorem HC.lip (h : HC α (k+1) U f C) (hs : SegClosed U)
    (x : Hy (V n)) (hx : U x) (y : Hy (V n)) (hy : U y) :
    ‖f x - f y‖ ≲ C * dist x y := by
  apply bnd_mvt
  intro z hz
  have hu := hs x hx y hy z hz
  exact ⟨(h.cd z hu).mono fun hd => hd.differentiableAt (by simp), h.fderiv.val z hu⟩

/-! ## Interaction with `Ultra.JetAt` -/

theorem HC.jet {x : Hy (V n)} (h : HC α k U f C) (hx : U x) :
    JetAt Budget.base k C f x := by
  induction k generalizing E with
  | zero =>
    exact JetAt.of_order_zero (by simpa only [Nat.cast_zero] using h.cd x hx)
      (Budget.bound_base.mpr (h.val x hx))
  | succ k ih =>
    apply JetAt.of_hasFDerivAt (ih h.fderiv) (Budget.bound_base.mpr (h.val x hx))
    exact (h.ev_diff x hx).mono fun e => e.mono fun _ d => d.hasFDerivAt

theorem diff_of_jet {p : Hy (E → F)} {x y : Hy E}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) →
      JetAt Budget.base (k+1) C p z) :
    ‖p x - p y‖ ≲ C * dist x y := by
  apply bnd_mvt
  intro z hz
  exact ⟨(h z hz).cd.mono fun hd => hd.differentiableAt (by simp),
    Budget.bound_base.mp (h z hz).fderiv.val⟩

/-- A one-order loss suffices on convex domains. -/
theorem HC.of_jet (hα : α ∈ Icc 0 1) (hs : SegClosed U)
    (h : ∀ x : Hy (V n), U x → JetAt Budget.base (k+1) C f x) :
    HC α k U f C := by
  suffices HC 1 k U f C from this.decrease hα.1 hα.2
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    apply HC.assembly
    · exact fun x hx => ((h x hx).of_le (.of_forall (Nat.le_succ _))).cd
    · exact fun x hx => Budget.bound_base.mp (h x hx).val
    · intro x hx y hy
      simp only [Real.rpow_one]
      exact diff_of_jet (fun z hz => h z (hs x hx y hy z hz))
    · rintro t rfl i
      exact ih t (Nat.lt_succ_self t) (fun x hx => (h x hx).pd i)

theorem HC.of_near {a : V n} {p : V n → E}
    (hα : α ∈ Icc 0 1) (hp : ContDiffAt ℝ (k + 1 : ℕ) p a)
    (h : ∀ x : Hy (V n), U x → Near (𝓝 a) x) :
    HC α k U p 1 :=
  (HC.of_jet hα (.halo a)
    (fun _ hx => JetAt.of_near hp ((halo_std _ _).mp hx))).subset
      fun x hx => (halo_std _ _).mpr (h x hx)

theorem hAt_of_cd {a : V n} {p : V n → E}
    (hα : α ∈ Icc 0 1) (hp : ContDiffAt ℝ (k + 1 : ℕ) p a) :
    HAt α k a p :=
  HC.of_near hα hp (fun _ => (halo_std _ _).mp)

omit [NormedSpace ℝ E] in
theorem Halo.bnd {x y : Hy E} (h : Halo x y) (hx : ‖x‖ ≲ 1) : ‖y‖ ≲ 1 := by
  have he := StrictBound.bound h
  simp only [dist_eq_norm] at he
  simpa only [sub_add_cancel] using bnd_norm_add he hx

protected theorem HC.id (hα : α ∈ Icc 0 1)
    (h : ∀ x : Hy (V n), U x → ‖x‖ ≲ 1) :
    HC α k U (fun x => x) 1 := by
  refine HC.localize hα.1 fun x hx => ?_
  have he : HAt α k x (fun y => y) :=
    HC.of_jet hα (.halo _) fun _ hy =>
      JetAt.id (Budget.bound_base.mpr (Halo.bnd hy (h x hx)))
  exact he.subset fun _ hy => hy.1

section

variable {W' : Hy (V m) → Prop} {g : Hy (V m → E)}

theorem HC.precomp_jet {p : Hy (V n → V m)}
    (hg : HC α k W' g C) (hα : α ∈ Icc 0 1) (hs : SegClosed U)
    (hp : ∀ x : Hy (V n), U x → JetAt Budget.base (k+1) 1 p x)
    (hm : ∀ x : Hy (V n), U x → W' (p x)) :
    HC α k U (fun x => g (p x)) C := by
  apply hg.precomp (.of_jet hα hs hp) hα.1 hm
  intro x hx y hy
  simpa only [dist_eq_norm, one_mul] using
    (diff_of_jet (fun z hz => hp z (hs x hx y hy z hz)))

theorem HC.precomp_near {a : V n} {p : V n → V m}
    (hg : HC α k W' g C) (hα : α ∈ Icc 0 1)
    (hp : ContDiffAt ℝ (k + 1 : ℕ) p a)
    (ha : ∀ x : Hy (V n), U x → Near (𝓝 a) x)
    (hm : ∀ x : Hy (V n), U x → W' (p x)) :
    HC α k U (fun x => g (p x)) C := by
  apply hg.precomp (.of_near hα hp ha) hα.1 hm
  intro x hx y hy
  simpa only [dist_eq_norm, one_mul] using
    (diff_of_jet (fun _ hz => JetAt.of_near hp ((ha x hx).of_segment (ha y hy) hz)))

end

theorem SegClosed.prod {S : Hy E → Prop} {T : Hy F → Prop}
    (h : SegClosed S) (h' : SegClosed T) :
    SegClosed (fun z : Hy (E × F) => S z.1 ∧ T z.2) := by
  intro x hx y hy z hz
  have hh : Ev (z.1 ∈ segment ℝ x.1 y.1 ∧ z.2 ∈ segment ℝ x.2 y.2) := by
    filter_upwards [hz] with _ hz
    rcases hz with ⟨a, b, ha, hb, hab, e⟩
    rw [← e]
    exact ⟨⟨a, b, ha, hb, hab, rfl⟩, ⟨a, b, ha, hb, hab, rfl⟩⟩
  exact ⟨h _ hx.1 _ hy.1 _ hh.left, h' _ hx.2 _ hy.2 _ hh.right⟩

/-! ## Smooth superposition -/

namespace HC

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Hy E → Prop} {f g : Hy (V n → E)} {p : Hy (E → F)}

theorem postcomp (hf : HC α k U f 1) (hs : SegClosed S)
    (hp : ∀ z : Hy E, S z → JetAt Budget.base (k+1) C p z)
    (hm : ∀ x : Hy (V n), U x → S (f x)) :
    HC α k U (fun x => p (f x)) C := by
  induction k using Nat.strong_induction_on generalizing F with
  | h k ih =>
    have hd (x : Hy (V n)) (hx : U x) : Ev (ContDiffAt ℝ k p (f x)) :=
      ((hp _ (hm x hx)).of_le (.of_forall (Nat.le_succ _))).cd
    apply assembly
    · intro x hx
      filter_upwards [hd x hx, hf.cd x hx] with _ hd hf using hd.comp _ hf
    · exact fun x hx => Budget.bound_base.mp (hp _ (hm x hx)).val
    · intro x hx y hy
      apply (diff_of_jet (fun z hz => hp z (hs _ (hm x hx) _ (hm y hy) z hz))).trans
      refine Bound.rfl.mul ?_
      simpa only [dist_eq_norm, one_mul] using hf.diff x hx y hy
    · rintro t rfl i
      have hr := ih t (Nat.lt_succ_self _) (hf.lower (Nat.le_succ _))
        (fun z hz => (hp z hz).fderiv)
      refine (hr.clm_apply (hf.pd i)).of_mul_one.congr fun x hx => ?_
      filter_upwards [hf.cd x hx, hd x hx] with _ h₁ h₂ using pd_comp_eventually h₁ h₂ i

theorem postcomp_near {q : E → F} {a : E} (hf : HC α k U f 1)
    (hq : ContDiffAt ℝ (k + 1 : ℕ) q a)
    (hm : ∀ x : Hy (V n), U x → Near (𝓝 a) (f x)) :
    HC α k U (fun x => q (f x)) 1 :=
  hf.postcomp (.halo a) (fun _ hz => JetAt.of_near hq ((halo_std _ _).mp hz))
    (fun x hx => (halo_std _ _).mpr (hm x hx))

/-- Smooth function near each standard part. -/
theorem postcomp_local {q : E → F} (hf : HC α k U f 1) (hα : 0 < α)
    (hq : ∀ x : Hy (V n), U x → ∃ a : E, Near (𝓝 a) (f x) ∧ ContDiffAt ℝ (k + 1 : ℕ) q a) :
    HC α k U (fun x => q (f x)) 1 := by
  refine localize hα.le fun x hx => ?_
  obtain ⟨a, ha, hd⟩ := hq x hx
  refine postcomp_near (hf.subset fun _ hy => hy.2) hd fun _ hy => ?_
  exact (halo_std _ _).mp (((halo_std _ _).mpr ha).trans (hf.halo hα hx hy.2 hy.1))

/-- Factorization of difference of compositions. -/
protected theorem chord (hf : HC α k U f 1) (hg : HC α k U g 1)
    (hs : SegClosed S)
    (hp : ∀ z : Hy E, S z → JetAt Budget.base (k+2) C p z)
    (hmf : ∀ x : Hy (V n), U x → S (f x))
    (hmg : ∀ x : Hy (V n), U x → S (g x)) :
    HC α k U (fun x => chord p (f x, g x)) C :=
  (hf.prodMk hg).postcomp (hs.prod hs)
    (fun _ hz => JetAt.chord (fun z h => hp z (hs _ hz.1 _ hz.2 z h)))
    (fun x hx => ⟨hmf x hx, hmg x hx⟩)

variable [CompleteSpace F]

theorem postcomp_sub (h : HC α k U (fun x => f x - g x) D)
    (hf : HC α k U f 1) (hg : HC α k U g 1)
    (hs : SegClosed S)
    (hp : ∀ z : Hy E, S z → JetAt Budget.base (k+2) C p z)
    (hmf : ∀ x : Hy (V n), U x → S (f x))
    (hmg : ∀ x : Hy (V n), U x → S (g x)) :
    HC α k U (fun x => p (f x) - p (g x)) (C * D) := by
  refine ((hf.chord hg hs hp hmf hmg).clm_apply h).congr fun x hx => ?_
  have hd : Ev (∀ z ∈ segment ℝ (f x) (g x), ContDiffAt ℝ 1 p z) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    filter_upwards [(hp z (hs _ (hmf x hx) _ (hmg x hx) z hz)).cd] with _ hd
    exact hd.of_le (by norm_cast; omega)
  filter_upwards [hd, (hf.prodMk hg).cd x hx] with _ hd hc
  exact hc.continuousAt.eventually (eventually_chord_apply_sub hd)

theorem postcomp_sub_near {q : E → F} {a : E}
    (h : HC α k U (fun x => f x - g x) D)
    (hf : HC α k U f 1) (hg : HC α k U g 1)
    (hq : ContDiffAt ℝ (k + 2 : ℕ) q a)
    (hmf : ∀ x : Hy (V n), U x → Near (𝓝 a) (f x))
    (hmg : ∀ x : Hy (V n), U x → Near (𝓝 a) (g x)) :
    HC α k U (fun x => q (f x) - q (g x)) D :=
  (h.postcomp_sub hf hg (.halo a)
    (fun _ hz => JetAt.of_near hq ((halo_std _ _).mp hz))
    (fun x hx => (halo_std _ _).mpr (hmf x hx))
    (fun x hx => (halo_std _ _).mpr (hmg x hx))).of_one_mul

end HC

/-! ## Interpolating the exponent -/

theorem bnd_interp {t : ℝ} (ht : t ∈ Icc 0 1) {x : Hy ℝ}
    (hx : Ev (0 ≤ x)) (hC : Ev (0 ≤ C)) (hD : Ev (0 ≤ D))
    (h : x ≲ C) (h' : x ≲ D) :
    x ≲ C ^ (1-t) * D ^ t := by
  have ht' := sub_nonneg.mpr ht.2
  refine .trans (.of_ev_eq ?_)
    ((bnd_rpow ht' hx hC h).mul (bnd_rpow ht.1 hx hD h'))
  filter_upwards [hx] with _ hx
  rw [← Real.rpow_add_of_nonneg hx ht' ht.1, sub_add_cancel, Real.rpow_one]

theorem HC.interpolate (h : HC α k U f C) (h' : HC β k U f D)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hC : Ev (0 ≤ C)) (hD : Ev (0 ≤ D))
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    HC (α * (1-t) + β * t) k U f (C ^ (1-t) * D ^ t) := by
  refine ⟨h.cd, ?_, ?_⟩
  · exact fun l hl x hx => bnd_interp ht (.of_forall (norm_nonneg _)) hC hD
      (h.bound l hl x hx) (h'.bound l hl x hx)
  · intro l hl x hx y hy
    refine (bnd_interp ht (.of_forall (norm_nonneg _))
      (hC.mono fun c => mul_nonneg c (Real.rpow_nonneg dist_nonneg _))
      (hD.mono fun d => mul_nonneg d (Real.rpow_nonneg dist_nonneg _))
      (h.holder l hl x hx y hy) (h'.holder l hl x hx y hy)).trans (.of_ev_eq ?_)
    filter_upwards [hC, hD] with _ hC hD
    rw [Real.mul_rpow hC (Real.rpow_nonneg dist_nonneg _),
      Real.mul_rpow hD (Real.rpow_nonneg dist_nonneg _),
      Real.rpow_add_of_nonneg dist_nonneg (mul_nonneg hα (sub_nonneg.mpr ht.2))
        (mul_nonneg hβ ht.1),
      Real.rpow_mul dist_nonneg, Real.rpow_mul dist_nonneg, mul_mul_mul_comm]

theorem HC.exponent_zero
    (hd : ∀ x : Hy (V n), U x → Ev (ContDiffAt ℝ k f x))
    (hv : ∀ l : List (Fin n), l.length ≤ k →
      ∀ x : Hy (V n), U x → ‖pds l f x‖ ≲ C) :
    HC 0 k U f C where
  cd := hd
  bound := hv
  holder l hl x hx y hy := by
    simp only [Real.rpow_zero, mul_one]
    exact bnd_norm_sub (hv l hl x hx) (hv l hl y hy)

theorem hc_zero_zero
    (hd : ∀ x : Hy (V n), U x → Ev (ContDiffAt ℝ 0 f x))
    (hv : ∀ x : Hy (V n), U x → ‖f x‖ ≲ C) :
    HC 0 0 U f C :=
  HC.order_zero hd hv fun x hx y hy => by
    simp only [Real.rpow_zero, mul_one]
    exact bnd_norm_sub (hv x hx) (hv y hy)

/-! ## Existence of some Hölder bound -/

theorem HC.compact {s : Set (V n)} (hα : 0 ≤ α) (hs : IsCompact s)
    (h : ∀ a ∈ s, HC α k (fun y => Halo a y ∧ Ev (y ∈ s)) f C) :
    HC α k (fun y => Ev (y ∈ s)) f C := by
  refine localize hα fun x hx => ?_
  obtain ⟨a, ha, he⟩ := hs.ultrafilter_le_nhds (ultra.map @x) (le_principal_iff.mpr hx)
  exact (h a ha).subset fun _ hy => ⟨((halo_std a x).mpr he).trans hy.1, hy.2⟩

theorem exists_hb {s : Set (V n)} {p : V n → E}
    (hα : α ∈ Icc 0 1) (hs : IsCompact s)
    (hp : ∀ a ∈ s, ContDiffAt ℝ (k + 1 : ℕ) p a) :
    ∃ C, HB α k s p C := by
  have h : HC α k (fun y => Ev (y ∈ s)) p 1 :=
    HC.compact hα.1 hs fun a ha => (hAt_of_cd hα (hp a ha)).subset fun _ hy => hy.1
  obtain ⟨_, _, e⟩ := hc_internal_iff.mp h
  exact ⟨_, ev_const.mp e⟩

theorem exists_hc_on {x : Hy (V n)} {s : Hy (Set (V n))}
    (hα : α ∈ Icc 0 1) (hs : Ev (IsClosed s))
    (hd : ∀ y : Hy (V n), (Halo x y ∧ Ev (y ∈ s)) → Ev (ContDiffAt ℝ (k + 1 : ℕ) f y)) :
    ∃ C, HC α k (fun y => Halo x y ∧ Ev (y ∈ s)) f C := by
  obtain ⟨r, hr, h⟩ := halo_saturate_on s (fun y => ContDiffAt ℝ (k + 1 : ℕ) f y) hd
  have e : Ev (∃ C, HB α k (Metric.closedBall x (r/2) ∩ s) f C) := by
    filter_upwards [h, hs] with _ h hs
    exact exists_hb hα ((isCompact_closedBall ..).inter_right hs) fun y hy =>
      h y ⟨Metric.closedBall_subset_ball (half_lt_self hr) hy.1, hy.2⟩
  obtain ⟨C, hc⟩ := ev_exists.mp e
  refine ⟨C, (HC.of_ev hc).subset fun _ hy => ?_⟩
  exact ((hy.1.ball (half_pos hr)).mono fun h => Metric.ball_subset_closedBall h).and hy.2

theorem exists_hc {x : Hy (V n)} (hα : α ∈ Icc 0 1)
    (hd : ∀ y : Hy (V n), Halo x y → Ev (ContDiffAt ℝ (k + 1 : ℕ) f y)) :
    ∃ C, HC α k (Halo x) f C := by
  obtain ⟨C, h⟩ := exists_hc_on hα (.of_forall isClosed_univ) (fun y hy => hd y hy.1)
  exact ⟨C, h.subset fun _ hy => ⟨hy, .of_forall trivial⟩⟩

/-! ## Translation differences -/

theorem pd_translate (p : V n → E) (i) (a x) :
    pd i (fun y => p (a+y)) x = pd i p (a+x) := by
  rw [pd, fderiv_comp_add_left]; rfl

namespace HC

/-- Control finite differences even on nonconvex sets, provided
the segments in the translation direction are allowed. -/
theorem translate_sub (h : HC α (k+1) W f C) (a b : Hy (V n))
    (hm : ∀ x : Hy (V n), U x →
      ∀ z : Hy (V n), Ev (z ∈ segment ℝ a b) → W (z+x)) :
    HC α k U (fun x => f (a+x) - f (b+x)) (C * dist a b) := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    have hd (x : Hy (V n)) (hx : U x) (z : Hy (V n)) (hz : Ev (z ∈ segment ℝ a b)) :
        Ev (ContDiffAt ℝ k (fun y => f (z+y)) x) := by
      filter_upwards [(h.lower (Nat.le_succ _)).cd _ (hm x hx z hz)] with _ hd
      exact hd.comp x (contDiffAt_const.add contDiffAt_id)
    have hd' (x : Hy (V n)) (hx : U x) (z : Hy (V n)) (hz : Ev (z ∈ segment ℝ a b)) :
        Ev (DifferentiableAt ℝ (fun y => f (y+x)) z) := by
      filter_upwards [h.cd _ (hm x hx z hz)] with _ hd
      exact (hd.differentiableAt (by simp)).comp z (differentiableAt_id.add_const x)
    have ha : Ev (a ∈ segment ℝ a b) := .of_forall (left_mem_segment ..)
    have hb : Ev (b ∈ segment ℝ a b) := .of_forall (right_mem_segment ..)
    apply assembly
    · intro x hx
      filter_upwards [hd x hx a ha, hd x hx b hb] with _ da db using da.sub db
    · intro x hx
      refine bnd_mvt (p := fun y => f (y+x)) fun z hz => ⟨hd' x hx z hz, ?_⟩
      simp only [fderiv_comp_add_right]
      exact h.fderiv.val _ (hm x hx z hz)
    · intro x hx y hy
      apply Bound.trans (.of_ev_eq (.of_forall (congrArg norm (sub_sub_sub_comm ..))))
      apply Bound.trans _ (.of_ev_eq (.of_forall (mul_right_comm ..)))
      refine bnd_mvt (p := fun z => f (z+x) - f (z+y)) fun z hz => ⟨?_, ?_⟩
      · filter_upwards [hd' x hx z hz, hd' y hy z hz] with _ dx dy using dx.sub dy
      · have bh := h.fderiv.diff _ (hm x hx z hz) _ (hm y hy z hz)
        simp only [dist_add_left] at bh
        refine bh.congr ?_ (.of_forall rfl)
        filter_upwards [hd' x hx z hz, hd' y hy z hz] with _ dx dy
        rw [fderiv_fun_sub dx dy, fderiv_comp_add_right, fderiv_comp_add_right]
    · rintro t rfl i
      refine (ih t (Nat.lt_succ_self _) (h.pd i)).congr fun x hx => ?_
      filter_upwards [hd x hx a ha, hd x hx b hb] with _ da db
      filter_upwards [da.eventually (by simp), db.eventually (by simp)] with _ da db
      rw [pd_fun_sub (da.differentiableAt (by simp)) (db.differentiableAt (by simp)),
        pd_translate, pd_translate]

end HC

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg
