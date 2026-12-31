module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Differential forms and Hamiltonian vector fields

Pointwise calculus for unbundled 1-forms and 2-forms in vector spaces.
Pullbacks, exterior derivative and Cartan formula. Hamiltonian vector
fields and their transformation. For the Lie bracket and Jacobi
identities see `Sharp`; for flows see `Flow`; for primitives see `Poincare`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed RealInnerProductSpace Topology ContDiff

set_option maxSynthPendingDepth 3

/-! ## Differential forms -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

open Filter

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {n m : ℕ∞ω}

/-! ### Some calculus helpers -/

theorem fderiv_eval {A : E → Lin F G} {f : E → F}
    (hA : DifferentiableAt ℝ A x) (hf : DifferentiableAt ℝ f x) (u : E) :
    fderiv ℝ (fun y => A y (f y)) x u =
      fderiv ℝ A x u (f x) + A x (fderiv ℝ f x u) := by
  rw [fderiv_clm_apply hA hf]
  exact add_comm _ _

theorem fderiv_eval_const {A : E → Lin F G} (hA : DifferentiableAt ℝ A x)
    (u : E) (v : F) :
    fderiv ℝ (fun y => A y v) x u = fderiv ℝ A x u v := by
  rw [fderiv_eval hA (differentiableAt_const _), fderiv_const_apply,
      zero_apply, map_zero, add_zero]

theorem fderiv_eval₂ {A : E → Bil F} {f g : E → F}
    (hA : DifferentiableAt ℝ A x)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : E) :
    fderiv ℝ (fun y => A y (f y) (g y)) x u =
      fderiv ℝ A x u (f x) (g x) + A x (fderiv ℝ f x u) (g x) +
        A x (f x) (fderiv ℝ g x u) := by
  rw [fderiv_eval (hA.clm_apply hf) hg, fderiv_eval hA hf, add_apply]

theorem fderiv_eval₂_const {A : E → Bil F} (hA : DifferentiableAt ℝ A x)
    (u : E) (v w : F) :
    fderiv ℝ (fun y => A y v w) x u = fderiv ℝ A x u v w := by
  rw [fderiv_eval_const (hA.clm_apply (differentiableAt_const v)), fderiv_eval_const hA]

theorem symm₂ {f : E → F} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
  hf.isSymmSndFDerivAt (by simp) u v

theorem diff₂ {f : E → F} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero

theorem contDiffAt_flip {c : E → Lin F (Lin G ℝ)} (hc : ContDiffAt ℝ n c x) :
    ContDiffAt ℝ n (fun y => (c y).flip) x :=
  (flipₗᵢ ℝ F G ℝ).toContinuousLinearEquiv.contDiff.contDiffAt.comp x hc

theorem differentiableAt_flip {c : E → Lin F (Lin G ℝ)} (hc : DifferentiableAt ℝ c x) :
    DifferentiableAt ℝ (fun y => (c y).flip) x :=
  (flipₗᵢ ℝ F G ℝ).toContinuousLinearEquiv.differentiableAt.comp x hc

/-! ### 1-forms -/

section
variable {α β : E → Lin E ℝ}

theorem isSkew_d1 (α : E → Lin E ℝ) (x : E) : IsSkew (d1 α x) :=
  isSkew_antisymmetrize2 _

theorem d1_congr (h : α =ᶠ[𝓝 x] β) : d1 α x = d1 β x :=
  congrArg antisymmetrize2 h.fderiv_eq

theorem d1_add (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) :
    d1 (α + β) x = d1 α x + d1 β x := by
  refine bil_ext fun u v => ?_
  rw [d1_apply, fderiv_add hα hβ]
  exact add_sub_add_comm ..

theorem d1_sub (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) :
    d1 (α - β) x = d1 α x - d1 β x := by
  refine bil_ext fun u v => ?_
  rw [d1_apply, fderiv_sub hα hβ]
  exact sub_sub_sub_comm ..

theorem d1_const_smul (c : ℝ) (α : E → Lin E ℝ) (x : E) :
    d1 (c • α) x = c • d1 α x := by
  refine bil_ext fun u v => ?_
  rw [d1_apply, fderiv_const_smul_field (𝕜 := ℝ) (f := α) c]
  exact (mul_sub c _ _).symm

theorem d1_smul {f : E → ℝ} (hf : DifferentiableAt ℝ f x)
    (hα : DifferentiableAt ℝ α x) :
    d1 (fun y => f y • α y) x = f x • d1 α x + wedge1 (fderiv ℝ f x) (α x) := by
  refine bil_ext fun u v => ?_
  rw [d1_apply, fderiv_fun_smul hf hα]
  exact helper (f x) ..
where
  helper (r a b p q : ℝ) : (r * a + p) - (r * b + q) = r * (a - b) + (p - q) := by
    rw [add_sub_add_comm, mul_sub]

theorem d1_fderiv {f : E → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    d1 (fderiv ℝ f) x = 0 := by
  refine bil_ext fun u v => ?_
  rw [d1_apply, symm₂ hf u v, sub_self]
  rfl

theorem contDiffAt_d1 (hα : ContDiffAt ℝ n α x) (h : m + 1 ≤ n) :
    ContDiffAt ℝ m (d1 α) x :=
  (hα.fderiv_right h).sub (contDiffAt_flip (hα.fderiv_right h))

end

theorem d1_along {f : E → F} {a : E → Lin F ℝ}
    (hf : ContDiffAt ℝ 2 f x) (ha : DifferentiableAt ℝ a x) (u v : E) :
    d1 (fun y => (a y).comp (fderiv ℝ f y)) x u v =
      fderiv ℝ a x u (fderiv ℝ f x v) - fderiv ℝ a x v (fderiv ℝ f x u) := by
  rw [d1_apply, fderiv_clm_comp ha (diff₂ hf)]
  exact cancel (congrArg (a x) (symm₂ hf u v)) _ _
where
  cancel {p q : ℝ} (h : p = q) (a b : ℝ) :
      p + a - (q + b) = a - b := by rw [h, add_sub_add_left_eq_sub]

section
variable {f : E → F} {α : F → Lin F ℝ}

theorem contDiffAt_pull1 (hα : ContDiffAt ℝ m α (f x))
    (hf : ContDiffAt ℝ n f x) (h : m + 1 ≤ n) :
    ContDiffAt ℝ m (pull1 α f) x :=
  (hα.comp x (hf.of_le (le_self_add.trans h))).clm_comp (hf.fderiv_right h)

theorem d1_pull1 (hα : DifferentiableAt ℝ α (f x))
    (hf : ContDiffAt ℝ 2 f x) :
    d1 (pull1 α f) x = pull2 (d1 α) f x := by
  have hf₁ := hf.differentiableAt two_ne_zero
  refine bil_ext fun u v => (d1_along hf (hα.comp x hf₁) u v).trans ?_
  rw [fderiv_comp x hα hf₁, comp_apply, comp_apply, pull2_apply, d1_apply]

end

/-! ### Closed 2-forms -/

section
variable {Ω : E → Bil E}

theorem IsClosedAt.skew (h : IsClosedAt Ω x) : IsSkew (Ω x) :=
  h.eventually_skew.self_of_nhds

theorem isSkew_fderiv {σ : E → Bil F} (h : DifferentiableAt ℝ σ x)
    (hs : ∀ᶠ y in 𝓝 x, IsSkew (σ y)) (u : E) : IsSkew (fderiv ℝ σ x u) := by
  refine isSkew_of_self fun v => ?_
  have he : (fun y => σ y v v) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
    hs.mono fun _ hy => hy.self v
  rw [← fderiv_eval₂_const h, he.fderiv_eq, fderiv_const_apply, zero_apply]

theorem IsClosedAt.skew_fderiv (h : IsClosedAt Ω x) (u : E) : IsSkew (fderiv ℝ Ω x u) :=
  isSkew_fderiv h.diff h.eventually_skew u

end

theorem isClosedAt_const {Ω : Bil E} (hs : IsSkew Ω) (x : E) :
    IsClosedAt (fun _ => Ω) x where
  diff := differentiableAt_const _
  eventually_skew := Eventually.of_forall fun _ => hs
  cyclic _ _ _ := by simp only [fderiv_const_apply, zero_apply, add_zero]

/-! ### Pullback of 2-forms -/

section
variable {σ : E → Bil G} {A : E → Lin F G}

theorem contDiffAt_pull (hs : ContDiffAt ℝ n σ x) (ha : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (fun y => pull (σ y) (A y)) x :=
  contDiffAt_flip ((contDiffAt_flip (hs.clm_comp ha)).clm_comp ha)

theorem differentiableAt_pull (hs : DifferentiableAt ℝ σ x) (ha : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y => pull (σ y) (A y)) x :=
  differentiableAt_flip ((differentiableAt_flip (hs.clm_comp ha)).clm_comp ha)

theorem fderiv_pull (hs : DifferentiableAt ℝ σ x) (ha : DifferentiableAt ℝ A x)
    (u : E) (v w : F) :
    fderiv ℝ (fun y => pull (σ y) (A y)) x u v w =
      fderiv ℝ σ x u (A x v) (A x w) +
      σ x (fderiv ℝ A x u v) (A x w) + σ x (A x v) (fderiv ℝ A x u w) := by
  rw [← fderiv_eval₂_const (differentiableAt_pull hs ha)]
  simp only [pull_apply]
  rw [fderiv_eval₂ hs (ha.clm_apply (differentiableAt_const v))
       (ha.clm_apply (differentiableAt_const w)), fderiv_eval_const ha, fderiv_eval_const ha]

end

section
variable {σ : F → Bil F} {f : E → F}

theorem contDiffAt_pull2 (hs : ContDiffAt ℝ m σ (f x))
    (hf : ContDiffAt ℝ n f x) (h : m + 1 ≤ n) :
    ContDiffAt ℝ m (pull2 σ f) x :=
  contDiffAt_pull (hs.comp x (hf.of_le (le_self_add.trans h))) (hf.fderiv_right h)

/-- Closedness is preserved by pullback. -/
theorem IsClosedAt.pull2 (hs : IsClosedAt σ (f x)) (hf : ContDiffAt ℝ 2 f x) :
    IsClosedAt (Symp.pull2 σ f) x := by
  have hf₁ := hf.differentiableAt two_ne_zero
  have hd := hs.diff.comp x hf₁
  refine ⟨differentiableAt_pull hd (diff₂ hf), ?_, ?_⟩
  · exact (hf.continuousAt.eventually hs.eventually_skew).mono fun _ hy => hy.pull _
  let A := fderiv ℝ f
  let e a b c := σ (f x) (fderiv ℝ A x a b) (A x c)
  have he (a b c) : fderiv ℝ (Symp.pull2 σ f) x a b c =
      fderiv ℝ σ (f x) (A x a) (A x b) (A x c) + e a b c + -e c a b := by
    refine (fderiv_pull hd (diff₂ hf) a b c).trans ?_
    rw [fderiv_comp x hs.diff hf₁, Function.comp_apply, symm₂ hf a c,
      hs.skew (fderiv ℝ f x b)]
    rfl
  intro u v w
  rw [he, he, he, cancel]
  exact hs.cyclic ..
where
  cancel (p q r a b c : ℝ) :
      p + a + -c + (q + b + -a) + (r + c + -b) = p + q + r := by abel

theorem pull2_comp (τ : G → Bil G) {g : F → G}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    pull2 τ (g ∘ f) x = pull2 (pull2 τ g) f x := by
  rw [pull2, fderiv_comp x hg hf, pull_comp]
  rfl

theorem preserves_fderiv_iff {Ω : Bil E} :
    Preserves Ω (σ (f x)) (fderiv ℝ f x) ↔ pull2 σ f x = Ω :=
  preserves_iff

end

/-! ### Preservation -/

section
variable {Ω : Bil E} {σ : Bil F} {τ : Bil G} {f : E → F} {g : F → G}

theorem Preserves.fderiv_comp
    (hg : Preserves σ τ (fderiv ℝ g (f x))) (hf : Preserves Ω σ (fderiv ℝ f x))
    (dg : DifferentiableAt ℝ g (f x)) (df : DifferentiableAt ℝ f x) :
    Preserves Ω τ (fderiv ℝ (g ∘ f) x) := by
  rw [_root_.fderiv_comp x dg df]
  exact hg.comp hf

theorem leftInverse_fderiv {r : F → E}
    (dr : DifferentiableAt ℝ r (f x)) (df : DifferentiableAt ℝ f x)
    (h : ∀ᶠ y in 𝓝 x, r (f y) = y) :
    Function.LeftInverse (fderiv ℝ r (f x)) (fderiv ℝ f x) := by
  change r ∘ f =ᶠ[𝓝 x] id at h
  intro v
  rw [← comp_apply, ← fderiv_comp x dr df, h.fderiv_eq, fderiv_id, id_apply]

end

section
variable {ι : Type*} {l : Filter ι} {Ω : ι → Bil E} {σ : ι → Bil F} {A : ι → Lin E F}
  {Ω₀ : Bil E} {σ₀ : Bil F} {A₀ : Lin E F}

theorem tendsto_eval {u : ι → E} {u₀ : E}
    (ha : Tendsto A l (𝓝 A₀)) (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun i => A i (u i)) l (𝓝 (A₀ u₀)) :=
  (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (ha.prodMk_nhds hu)

theorem preserves_of_tendsto [l.NeBot]
    (ho : Tendsto Ω l (𝓝 Ω₀)) (hs : Tendsto σ l (𝓝 σ₀)) (ha : Tendsto A l (𝓝 A₀))
    (hp : ∀ᶠ i in l, Preserves (Ω i) (σ i) (A i)) : Preserves Ω₀ σ₀ A₀ :=
  fun _ _ => tendsto_nhds_unique
    (tendsto_eval (tendsto_eval hs (tendsto_eval ha tendsto_const_nhds))
      (tendsto_eval ha tendsto_const_nhds))
    ((tendsto_eval (tendsto_eval ho tendsto_const_nhds) tendsto_const_nhds).congr'
      (hp.mono fun _ h => (h _ _).symm))

end

section
variable {Ω : Bil E} {σ : Bil F} [FiniteDimensional ℝ E]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

/-- A differentiable family of linear maps with constant pullback form:
its derivative post-composed by the symplectic adjoint belongs to sp. -/
theorem spAdj_fderiv_mem {f : P → Lin E F} (hs : IsSymp Ω) (ht : IsSkew σ)
    (hf : DifferentiableAt ℝ f p) {β : Bil E}
    (hp : ∀ᶠ q in 𝓝 p, Preserves β σ (f q)) (v : P) :
    (spAdj Ω σ (f p)).comp (fderiv ℝ f p v) ∈ spAlg Ω := by
  have he : (fun q => pull σ (f q)) =ᶠ[𝓝 p] fun _ => β :=
    hp.mono fun _ h => h.pull_eq
  rw [mem_spAlg]
  intro x y
  rw [comp_apply, comp_apply, hs.spAdj_left, hs.spAdj_right ht]
  apply eq_neg_of_add_eq_zero_left
  have h := fderiv_pull (differentiableAt_const σ) hf v x y
  simpa only [he.fderiv_eq, fderiv_const_apply, zero_apply, zero_add] using h.symm

end

/-! ### Contraction -/

/-- Cartan formula for a closed two-form. -/
theorem IsClosedAt.d1_contraction {Ω : E → Bil E} {X : E → E}
    (h : IsClosedAt Ω x) (hx : DifferentiableAt ℝ X x) (u v : E) :
    d1 (fun y => Ω y (X y)) x u v =
      fderiv ℝ Ω x (X x) u v + Ω x (fderiv ℝ X x u) v + Ω x u (fderiv ℝ X x v) := by
  rw [d1_apply, fderiv_eval h.diff hx, fderiv_eval h.diff hx,
    add_apply, add_apply, h.skew_fderiv u (X x) v, h.skew (fderiv ℝ X x v) u]
  exact helper (h.cyclic (X x) u v) _ _
where
  helper {a b c : ℝ} (h : a + b + c = 0) (d e : ℝ) :
      -b + d - (c + -e) = a + d + e := by
    linear_combination -h

theorem IsSkew.d1_comp {Ω : Bil E} {X : E → E}
    (hs : IsSkew Ω) (hx : DifferentiableAt ℝ X x) (u v : E) :
    d1 (Ω ∘ X) x u v = Ω (fderiv ℝ X x u) v + Ω u (fderiv ℝ X x v) := by
  simpa only [Function.comp_def, fderiv_const_apply, zero_apply, zero_add]
    using (isClosedAt_const hs x).d1_contraction hx u v

theorem fderiv_mem_spAlg_iff {Ω : Bil E} {X : E → E}
    (hs : IsSkew Ω) (hx : DifferentiableAt ℝ X x) :
    fderiv ℝ X x ∈ spAlg Ω ↔ d1 (Ω ∘ X) x = 0 := by
  rw [mem_spAlg]
  constructor
  · intro h
    refine bil_ext fun u v => ?_
    rw [hs.d1_comp hx, h u v, neg_add_cancel]
    rfl
  · intro h u v
    apply eq_neg_of_add_eq_zero_left
    rw [← hs.d1_comp hx, h]
    rfl

end OAI.MathematicalPhysics.NewtonianGravity.Symp

/-! ## Hamiltonian vector fields -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

open Filter

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : E → Bil E} {σ : F → Bil F} {x : E} {H K : E → ℝ}

/-! ### Defining equation -/

section
variable [FiniteDimensional ℝ E]

theorem ham_eq_iff (hs : IsSymp (Ω x)) {v : E} :
    ham Ω H x = v ↔ Ω x v = fderiv ℝ H x :=
  hs.inverse_eq_iff

theorem IsSymp.apply_ham (hs : IsSymp (Ω x)) (H : E → ℝ) :
    Ω x (ham Ω H x) = fderiv ℝ H x :=
  hs.apply_inverse _

theorem ham_eq (hs : IsSymp (Ω x)) {v : E}
    (h : HasFDerivAt H (Ω x v) x) : ham Ω H x = v :=
  (ham_eq_iff hs).mpr h.fderiv.symm

theorem hasFDerivAt_ham (hs : IsSymp (Ω x)) (hh : DifferentiableAt ℝ H x) :
    HasFDerivAt H (Ω x (ham Ω H x)) x := by
  rw [hs.apply_ham]
  exact hh.hasFDerivAt

theorem IsSymp.apply_ham_const {β : Bil E} (hs : IsSymp β) (H : E → ℝ) (x : E) :
    β (ham (fun _ => β) H x) = fderiv ℝ H x :=
  hs.apply_inverse _

theorem poisson_eq (hs : IsSymp (Ω x)) (H K : E → ℝ) :
    poisson Ω H K x = Ω x (ham Ω H x) (ham Ω K x) := by
  rw [hs.apply_ham]; rfl

theorem poisson_skew (hs : IsSymp (Ω x)) (H K : E → ℝ) :
    poisson Ω H K x = -poisson Ω K H x :=
  hs.inverse_skew _ _

end

/-! ### Algebra -/

section
variable (Ω : E → Bil E)

theorem ham_congr (h : H =ᶠ[𝓝 x] K) : ham Ω H x = ham Ω K x :=
  congrArg (Ω x).inverse h.fderiv_eq

@[simp] theorem ham_const (c : ℝ) : ham Ω (fun _ => c) = 0 := by
  funext x
  rw [ham, fderiv_const_apply, map_zero]
  rfl

theorem ham_clm (a : Lin E ℝ) (x : E) : ham Ω a x = (Ω x).inverse a :=
  congrArg (Ω x).inverse a.fderiv

theorem ham_add (hh : DifferentiableAt ℝ H x) (hk : DifferentiableAt ℝ K x) :
    ham Ω (H + K) x = ham Ω H x + ham Ω K x := by
  rw [ham, fderiv_add hh hk, map_add]
  rfl

theorem ham_sub (hh : DifferentiableAt ℝ H x) (hk : DifferentiableAt ℝ K x) :
    ham Ω (H - K) x = ham Ω H x - ham Ω K x := by
  rw [ham, fderiv_sub hh hk, map_sub]
  rfl

theorem ham_neg (H : E → ℝ) : ham Ω (-H) = -ham Ω H := by
  funext x
  rw [ham, fderiv_neg, map_neg]
  rfl

theorem ham_smul (c : ℝ) (H : E → ℝ) : ham Ω (c • H) = c • ham Ω H := by
  funext x
  rw [ham, fderiv_const_smul_field, Pi.smul_apply, map_smul]
  rfl

theorem ham_mul (hh : DifferentiableAt ℝ H x) (hk : DifferentiableAt ℝ K x) :
    ham Ω (H * K) x = H x • ham Ω K x + K x • ham Ω H x := by
  rw [ham, fderiv_mul hh hk, map_add, map_smul, map_smul]
  rfl

theorem ham_pow (hh : DifferentiableAt ℝ H x) (n : ℕ) :
    ham Ω (H ^ n) x = (n * H x ^ (n - 1)) • ham Ω H x := by
  rw [ham, fderiv_pow n hh, nsmul_eq_mul, map_smul]
  rfl

theorem ham_pow_clm (a : Lin E ℝ) (n : ℕ) (x : E) :
    ham Ω (fun x => a x ^ n) x = (n * a x ^ (n - 1)) • (Ω x).inverse a :=
  (ham_pow Ω a.differentiableAt n).trans (congrArg (_ • ·) (ham_clm ..))

end

/-! ### Change of variables -/

section
variable [FiniteDimensional ℝ E]
  {f : E → F} {G : F → ℝ}

/-- Test a putative value of the Hamiltonian field after pullback;
no surjectivity assumption. -/
theorem Preserves.ham_comp_eq (hp : Preserves (Ω x) (σ (f x)) (fderiv ℝ f x))
    (hs : IsSymp (Ω x)) (hf : DifferentiableAt ℝ f x)
    {v : E} (hg : HasFDerivAt G (σ (f x) (fderiv ℝ f x v)) (f x)) :
    ham Ω (G ∘ f) x = v := by
  rw [ham_eq_iff hs, (hg.comp x hf.hasFDerivAt).fderiv]
  exact ContinuousLinearMap.ext fun y => (hp v y).symm

variable [FiniteDimensional ℝ F]

theorem Preserves.map_ham (hp : Preserves (Ω x) (σ (f x)) (fderiv ℝ f x))
    (hs : IsSymp (Ω x)) (ht : IsSymp (σ (f x)))
    (hi : Function.Surjective (fderiv ℝ f x))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ G (f x)) :
    fderiv ℝ f x (ham Ω (G ∘ f) x) = ham σ G (f x) := by
  apply ht.ext_right
  intro y
  obtain ⟨y, rfl⟩ := hi y
  rw [hp, hs.apply_ham, ht.apply_ham, _root_.fderiv_comp x hg hf, comp_apply]

theorem Preserves.poisson_comp (hp : Preserves (Ω x) (σ (f x)) (fderiv ℝ f x))
    (hs : IsSymp (Ω x)) (ht : IsSymp (σ (f x)))
    (hi : Function.Surjective (fderiv ℝ f x))
    (hf : DifferentiableAt ℝ f x) {J : F → ℝ}
    (hg : DifferentiableAt ℝ G (f x)) (hj : DifferentiableAt ℝ J (f x)) :
    poisson Ω (G ∘ f) (J ∘ f) x = poisson σ G J (f x) := by
  rw [poisson, _root_.fderiv_comp x hg hf, comp_apply, hp.map_ham hs ht hi hf hj]
  rfl

end

theorem Preserves.map_ham_const [FiniteDimensional ℝ E]
    {β : Bil E} {f : E → E} (hp : Preserves β β (fderiv ℝ f x))
    (hs : IsSymp β) (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ H (f x)) :
    fderiv ℝ f x (ham (fun _ => β) (H ∘ f) x) = ham (fun _ => β) H (f x) :=
  hp.map_ham hs hs (hp.isInvertible hs).surjective hf hh

theorem ham_form_smul [FiniteDimensional ℝ E] (hs : IsSymp (Ω x))
    {c : ℝ} (hc : c ≠ 0) (H : E → ℝ) :
    ham (c • Ω) H x = c⁻¹ • ham Ω H x := by
  rw [ham, Pi.smul_apply, hs.inverse_smul hc, smul_apply]
  rfl

/-! ### Regularity -/

theorem eventually_isInvertible [CompleteSpace E] {A : Lin E F} (ha : A.IsInvertible) :
    ∀ᶠ B in 𝓝 A, B.IsInvertible :=
  ContinuousLinearEquiv.isOpen.mem_nhds ha

theorem eventually_isSymp [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι}
    {β : ι → Bil E} {β₀ : Bil E}
    (ht : Tendsto β l (𝓝 β₀)) (h₀ : IsSymp β₀) (hs : ∀ᶠ i in l, IsSkew (β i)) :
    ∀ᶠ i in l, IsSymp (β i) := by
  have := FiniteDimensional.complete ℝ E
  filter_upwards [hs, ht.eventually (eventually_isInvertible h₀.isInvertible)]
    with i h hi using ⟨h, hi.injective⟩

theorem IsClosedAt.eventually_isSymp [FiniteDimensional ℝ E]
    (h : IsClosedAt Ω x) (h₀ : IsSymp (Ω x)) :
    ∀ᶠ y in 𝓝 x, IsSymp (Ω y) :=
  Symp.eventually_isSymp h.diff.continuousAt h₀ h.eventually_skew

section
variable {m n : ℕ∞ω}

/-- Constant form version (simpler hypotheses; even if degenerate). -/
theorem contDiffAt_ham_const (β : Bil E)
    (hh : ContDiffAt ℝ n H x) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (ham (fun _ => β) H) x :=
  β.inverse.contDiff.contDiffAt.comp x (hh.fderiv_right hm)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem contDiffAt_inverse [CompleteSpace F] {A : E → Lin F G}
    (ha : ContDiffAt ℝ n A x) (hi : (A x).IsInvertible) :
    ContDiffAt ℝ n (fun y => (A y).inverse) x :=
  hi.contDiffAt_map_inverse.comp x ha

theorem differentiableAt_inverse [CompleteSpace F] {A : E → Lin F G}
    (ha : DifferentiableAt ℝ A x) (hi : (A x).IsInvertible) :
    DifferentiableAt ℝ (fun y => (A y).inverse) x :=
  (hi.contDiffAt_map_inverse.differentiableAt one_ne_zero).comp x ha

variable [FiniteDimensional ℝ E]

theorem contDiffAt_ham (hs : IsSymp (Ω x)) (ho : ContDiffAt ℝ m Ω x)
    (hh : ContDiffAt ℝ n H x) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (ham Ω H) x := by
  have := FiniteDimensional.complete ℝ E
  exact (contDiffAt_inverse ho hs.isInvertible).clm_apply (hh.fderiv_right hm)

theorem differentiableAt_ham (hs : IsSymp (Ω x)) (ho : DifferentiableAt ℝ Ω x)
    (hh : ContDiffAt ℝ 2 H x) :
    DifferentiableAt ℝ (ham Ω H) x := by
  have := FiniteDimensional.complete ℝ E
  exact (differentiableAt_inverse ho hs.isInvertible).clm_apply (diff₂ hh)

end

/-! ### Infinitesimal preservation -/

theorem d1_ham [FiniteDimensional ℝ E] (hs : ∀ᶠ y in 𝓝 x, IsSymp (Ω y))
    (hh : ContDiffAt ℝ 2 H x) :
    d1 (fun y => Ω y (ham Ω H y)) x = 0 :=
  (d1_congr (hs.mono fun _ h => h.apply_ham H)).trans (d1_fderiv hh)

theorem IsSymp.fderiv_ham_mem [FiniteDimensional ℝ E] {β : Bil E} (hs : IsSymp β)
    (hh : ContDiffAt ℝ 2 H x) :
    fderiv ℝ (ham (fun _ => β) H) x ∈ spAlg β := by
  have hd := (contDiffAt_ham_const β hh (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (fderiv_mem_spAlg_iff hs.skew hd).mpr (d1_ham (Eventually.of_forall fun _ => hs) hh)

/-! ### Global version -/

/-- Global smooth infinitesimally symplectic vector field, for a constant form.
These are exactly the smooth Hamiltonian vector fields on symplectic vector space
(finite-dimensional; see `isHam_iff`).
See `ham` for the Hamiltonian vector field associated to a function (also for
nonconstant symplectic forms). -/
structure IsHam (Ω : Bil E) (X : E → E) : Prop where
  smooth : ContDiff ℝ ∞ X
  mem (x : E) : fderiv ℝ X x ∈ spAlg Ω

section
variable {β : Bil E} {X Y : E → E}

theorem isHam_const (β : Bil E) (v : E) : IsHam β (fun _ => v) where
  smooth := contDiff_const
  mem _ := by rw [fderiv_const_apply]; exact (spAlg β).zero_mem

theorem IsHam.diff (h : IsHam β X) (x : E) : DifferentiableAt ℝ X x :=
  h.smooth.differentiable (by simp) x

theorem IsHam.add (h : IsHam β X) (h' : IsHam β Y) : IsHam β (X + Y) where
  smooth := h.smooth.add h'.smooth
  mem x := by
    rw [fderiv_add (h.diff x) (h'.diff x)]
    exact (spAlg β).add_mem (h.mem x) (h'.mem x)

theorem IsHam.smul (h : IsHam β X) (c : ℝ) : IsHam β (c • X) where
  smooth := h.smooth.const_smul c
  mem x := by
    rw [fderiv_const_smul (h.diff x)]
    exact (spAlg β).smul_mem c (h.mem x)

theorem IsHam.neg (h : IsHam β X) : IsHam β (-X) :=
  neg_one_smul ℝ X ▸ h.smul (-1)

theorem IsHam.sub (h : IsHam β X) (h' : IsHam β Y) : IsHam β (X - Y) :=
  sub_eq_add_neg X Y ▸ h.add h'.neg

/-- Subspace of smooth infinitesimally symplectic vector fields. -/
def hamSubmodule (β : Bil E) : Submodule ℝ (E → E) where
  carrier := {X | IsHam β X}
  zero_mem' := isHam_const β 0
  add_mem' := IsHam.add
  smul_mem' c _ h := IsHam.smul h c

theorem mem_hamSubmodule : X ∈ hamSubmodule β ↔ IsHam β X := Iff.rfl

theorem IsHam.d1 (h : IsHam β X) (hs : IsSkew β) (x : E) : d1 (β ∘ X) x = 0 :=
  (fderiv_mem_spAlg_iff hs (h.diff x)).mp (h.mem x)

theorem isHam_clm {A : Lin E E} (ha : A ∈ spAlg β) : IsHam β A where
  smooth := A.contDiff
  mem _ := by rw [A.fderiv]; exact ha

theorem contDiff_ham_const (β : Bil E) (hh : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (ham (fun _ => β) H) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_ham_const β hh.contDiffAt (by simp)

theorem isHam_ham [FiniteDimensional ℝ E] (hs : IsSymp β) (hh : ContDiff ℝ ∞ H) :
    IsHam β (ham (fun _ => β) H) where
  smooth := contDiff_ham_const β hh
  mem _ := hs.fderiv_ham_mem ((hh.of_le (WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))).contDiffAt)

end

/-! ### Product formulas -/

section
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E × F → G} {y : F}

theorem fderiv_slice_left (hf : DifferentiableAt ℝ f (x, y)) :
    fderiv ℝ (fun z => f (z, y)) x = (fderiv ℝ f (x, y)).comp (inl ℝ E F) :=
  (hf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const ..))).fderiv

theorem fderiv_slice_right (hf : DifferentiableAt ℝ f (x, y)) :
    fderiv ℝ (fun z => f (x, z)) y = (fderiv ℝ f (x, y)).comp (inr ℝ E F) :=
  (hf.hasFDerivAt.comp y ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id y))).fderiv

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem ham_prod {H : E × F → ℝ} (hs : IsSymp (Ω x)) (ht : IsSymp (σ y))
    (hh : DifferentiableAt ℝ H (x, y)) :
    ham (fun z => prodForm (Ω z.1) (σ z.2)) H (x, y) =
      (ham Ω (fun z => H (z, y)) x, ham σ (fun z => H (x, z)) y) := by
  unfold ham
  rw [fderiv_slice_left hh, fderiv_slice_right hh]
  exact inverse_prodForm hs ht _

end

section
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [FiniteDimensional ℝ Q]

theorem inner_ham_canon_fst (H : Q × Q → ℝ) (x : Q × Q) (v : Q) :
    ⟪(ham (fun _ => canon Q) H x).1, v⟫ = fderiv ℝ H x (0, v) :=
  (canon_eq_iff.mp ((isSymp_canon Q).apply_ham_const H x)).1 v

theorem inner_ham_canon_snd (H : Q × Q → ℝ) (x : Q × Q) (v : Q) :
    ⟪(ham (fun _ => canon Q) H x).2, v⟫ = -fderiv ℝ H x (v, 0) :=
  (canon_eq_iff.mp ((isSymp_canon Q).apply_ham_const H x)).2 v

end

theorem ham_canon_real (H : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    ham (fun _ => canon ℝ) H x = (fderiv ℝ H x (0, 1), -fderiv ℝ H x (1, 0)) :=
  inverse_canon_real _

end OAI.MathematicalPhysics.NewtonianGravity.Symp
