module

public import Mathlib.LinearAlgebra.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIDistFlow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreForm

/-!
# Local distributions in the quartic calculation

* `DistOn` tests locally a tempered distribution; its operations.
* `DistOn.ext_tile`: tensor-product tests suffice locally on quadruples.
* `deltaD` basic properties, including exact fiber testing.
* `DistAPI` adds integration by parts, continuity, Fourier calculation, and
  a support lemma for distributions of finite order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology Real ComplexConjugate FastInstances

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {U V : Set E}

namespace SameOn

variable {X : Type} {S T R : (E → F) → X}

protected theorem mono (h : SameOn U S T) (hVU : V ⊆ U) : SameOn V S T :=
  fun _ hf => h (hf.mono hVU)

protected theorem refl (U : Set E) (S : (E → F) → X) : SameOn U S S :=
  fun _ _ => rfl

protected theorem symm (h : SameOn U S T) : SameOn U T S :=
  fun _ hf => (h hf).symm

protected theorem trans (h : SameOn U S T) (h' : SameOn U T R) : SameOn U S R :=
  fun _ hf => (h hf).trans (h' hf)

end SameOn

/-- A distribution on `U`. We usually work on opens. Complex linearity is
required. For the local continuity assertion real-linear extensions suffice.
As with `RapObs`, no requirements are made on values off the tests. -/
structure DistOn (U : Set E) (T : (E → ℂ) → ℂ) : Prop where
  add ⦃f g⦄ : Test U f → Test U g → T (f + g) = T f + T g
  smul (c : ℂ) ⦃f⦄ : Test U f → T (c • f) = c • T f
  loc : ∀ x ∈ U, ∃ A ∈ 𝓝 x, ∃ R, RapObs R ∧ SameOn (U ∩ A) T R

section

variable {T S : (E → ℂ) → ℂ} {f g : E → ℂ}

theorem CRapObs.distOn (h : CRapObs T) (U : Set E) : DistOn U T :=
  ⟨fun _ _ hf hg => h.add hf.rapid hg.rapid, fun c _ hf => h.csmul c hf.rapid,
    fun _ _ => ⟨_, univ_mem, T, h.toRapObs, .refl ..⟩⟩

theorem distOn_zero : DistOn U (0 : (E → ℂ) → ℂ) :=
  CRapObs.distOn ⟨rapObs_zero, fun _ _ _ => (smul_zero _).symm⟩ U

namespace DistOn

theorem zero (h : DistOn U T) : T 0 = 0 := by simpa using h.smul 0 Test.zero

theorem neg (h : DistOn U T) (hf : Test U f) : T (-f) = -T f := by simpa using h.smul (-1) hf

theorem sub (h : DistOn U T) (hf : Test U f) (hg : Test U g) :
    T (f - g) = T f - T g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, h.add hf hg.neg, h.neg hg]

theorem mono (h : DistOn U T) (hVU : V ⊆ U) : DistOn V T where
  add _ _ hf hg := h.add (hf.mono hVU) (hg.mono hVU)
  smul c _ hf := h.smul c (hf.mono hVU)
  loc x hx := by
    obtain ⟨A, ha, R, hr, e⟩ := h.loc x (hVU hx)
    exact ⟨A, ha, R, hr, e.mono (inter_subset_inter_left _ hVU)⟩

theorem congr (h : DistOn U T) (e : SameOn U T S) : DistOn U S where
  add _ _ hf hg := by rw [← e (hf.add hg), ← e hf, ← e hg, h.add hf hg]
  smul c _ hf := by rw [← e (hf.smul c), ← e hf, h.smul c hf]
  loc x hx := by
    obtain ⟨A, ha, R, hr, e'⟩ := h.loc x hx
    exact ⟨A, ha, R, hr, (e.symm.mono inter_subset_left).trans e'⟩

theorem same_of_local [FiniteDimensional ℝ E] (h : DistOn U T) (k : DistOn U S)
    (e : ∀ x ∈ U, ∃ A ∈ 𝓝 x, SameOn (U ∩ A) T S) : SameOn U T S := by
  intro _ hf
  refine hf.induction (P := fun f => T f = S f) (by rw [h.zero, k.zero])
    (fun _ _ ha hb ea eb => ?_) (fun x hx => e x (hf.sub hx))
  rw [h.add ha hb, k.add ha hb, ea, eb]

theorem op_add (h : DistOn U T) (k : DistOn U S) : DistOn U (T + S) where
  add _ _ hf hg := by rw [Pi.add_apply, h.add hf hg, k.add hf hg, add_add_add_comm]; rfl
  smul c _ hf := by rw [Pi.add_apply, h.smul c hf, k.smul c hf, ← smul_add]; rfl
  loc x hx := by
    obtain ⟨A, ha, R, hr, e⟩ := h.loc x hx
    obtain ⟨B, hb, W, hw, e'⟩ := k.loc x hx
    exact ⟨_, inter_mem ha hb, _, hr.op_add hw, fun _ hf =>
      congrArg₂ (· + ·) (e (hf.mono (fun _ hx => ⟨hx.1, hx.2.1⟩)))
        (e' (hf.mono (fun _ hx => ⟨hx.1, hx.2.2⟩)))⟩

theorem op_smul (h : DistOn U T) (d : ℂ) : DistOn U (d • T) where
  add _ _ hf hg := by rw [Pi.smul_apply, h.add hf hg, smul_add]; rfl
  smul c _ hf := by rw [Pi.smul_apply, h.smul c hf, smul_comm]; rfl
  loc x hx := by
    obtain ⟨A, ha, R, hr, e⟩ := h.loc x hx
    exact ⟨_, ha, _, hr.op_smul d, fun _ hf => by rw [Pi.smul_apply, e hf]⟩

theorem op_neg (h : DistOn U T) : DistOn U (-T) := by
  simpa using h.op_smul (-1)

theorem op_sub (h : DistOn U T) (k : DistOn U S) : DistOn U (T - S) := by
  rw [sub_eq_add_neg]; exact h.op_add k.op_neg

theorem pre [SchAPI] (h : DistOn U T) (e : E ≃L[ℝ] F)
    {W : Set F} (hW : e ⁻¹' W ⊆ U) : DistOn W (fun f => T (f ∘ e)) where
  add _ _ hf hg := h.add ((hf.pre e).mono hW) ((hg.pre e).mono hW)
  smul c _ hf := h.smul c ((hf.pre e).mono hW)
  loc y hy := by
    obtain ⟨A, ha, R, hr, eq⟩ := h.loc (e.symm y) (hW (by simpa using hy))
    refine ⟨_, e.symm.continuous.continuousAt ha, _, hr.comp (rapOp_compCLE e), fun _ hf =>
      eq ((hf.pre e).mono (fun x hx => ⟨hW hx.1, ?_⟩))⟩
    have : e.symm (e x) ∈ A := hx.2
    simpa using this

theorem mul [SchAPI] [FiniteDimensional ℝ E] (h : DistOn U T) (hU : IsOpen U)
    {a : E → ℂ} (ha : ContDiffOn ℝ ∞ a U) :
    DistOn U (fun f => T (a * f)) := by
  have m x (hx : x ∈ U) := ha.contDiffAt (hU.mem_nhds hx)
  refine ⟨fun _ _ hf hg => ?_, fun c _ hf => ?_, fun x hx => ?_⟩
  · rw [mul_add, h.add (hf.mul_left m) (hg.mul_left m)]
  · rw [mul_smul_comm, h.smul c (hf.mul_left m)]
  obtain ⟨A, ha', R, hr, e⟩ := h.loc x hx
  obtain ⟨j, hj, _, he⟩ := test_cutoff isCompact_singleton hU (singleton_subset_iff.mpr hx)
  have op := rapOp_mul_left (hj.smul_right m).rapid.hasTemperateGrowth
  refine ⟨_, inter_mem ha' (he x rfl), _, hr.comp op, fun f hf => ?_⟩
  refine (e ((hf.mul_left (fun _ hx => m _ hx.1)).mono (fun _ hx => ⟨hx.1, hx.2.1⟩))).trans ?_
  apply congrArg R
  funext y
  by_cases hy : j y = 1
  · simp [hy]
  · have : f y = 0 := hf.out (fun h => hy h.2.2)
    simp [this]

theorem mul_real [SchAPI] [FiniteDimensional ℝ E] (h : DistOn U T) (hU : IsOpen U)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a U) :
    DistOn U (fun f => T (fun x => a x • f x)) := by
  simpa only [Complex.real_smul, Pi.mul_def] using
    h.mul hU (a := fun x => ↑(a x)) (Complex.ofRealCLM.contDiff.comp_contDiffOn ha)

variable {ι : Type*}

theorem sum {s : Finset ι} {f : ι → E → ℂ} (h : DistOn U T)
    (hf : ∀ i ∈ s, Test U (f i)) :
    T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih =>
    have ha j (hj : j ∈ s) := hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      h.add (hf _ (Finset.mem_insert_self ..)) (test_sum ha), ih ha]

protected theorem fderiv (h : DistOn U T) (v : E) :
    DistOn U (fun f => T (fun x => fderiv ℝ f x v)) where
  add _ _ hf hg := by
    rw [← h.add (hf.fderiv_apply v) (hg.fderiv_apply v)]
    apply congrArg T
    funext x
    rw [fderiv_add (hf.differentiable x) (hg.differentiable x)]
    rfl
  smul c _ hf := by
    rw [← h.smul c (hf.fderiv_apply v)]
    apply congrArg T
    funext x
    rw [fderiv_const_smul (hf.differentiable x)]
    rfl
  loc x hx := by
    obtain ⟨A, ha, R, hr, e⟩ := h.loc x hx
    exact ⟨_, ha, _, hr.comp (rapOp_fderiv_apply v), fun _ hf => e (hf.fderiv_apply v)⟩

end DistOn

theorem distOn_sum {ι : Type*} {s : Finset ι} {T : ι → (E → ℂ) → ℂ}
    (h : ∀ i ∈ s, DistOn U (T i)) :
    DistOn U (fun f => ∑ i ∈ s, T i f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact distOn_zero
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).op_add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem DistOn.vf [SchAPI] [FiniteDimensional ℝ E] (h : DistOn U T) (hU : IsOpen U)
    {v : E → E} (hv : ContDiffOn ℝ ∞ v U) :
    DistOn U (fun f => T (fun x => fderiv ℝ f x (v x))) := by
  let b := Module.finBasis ℝ E
  have m i := (b.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn hv
  refine (distOn_sum (s := Finset.univ)
    (fun i _ => (h.mul_real hU (m i)).fderiv (b i))).congr (fun f hf => ?_)
  beta_reduce
  rw [← h.sum (fun i _ => (hf.fderiv_apply (b i)).smul_left
    (fun x hx => (m i).contDiffAt (hU.mem_nhds hx)))]
  apply congrArg T
  funext x
  simp only [Finset.sum_apply, ← map_smul, ← map_sum]
  exact congrArg _ (b.sum_repr (v x))

end

/-! ### Tensor-product uniqueness -/

section

variable [SchAPI] [FiniteDimensional ℝ E]

private def grid4 (a b c d : E → ℂ) (x : ((E × E) × (E × E))) : ℂ :=
  (a x.1.1 * b x.1.2) * (c x.2.1 * d x.2.2)

variable {T S : (((E × E) × (E × E)) → ℂ) → ℂ}

private theorem rapid_ext_four (h : RapObs T) (k : RapObs S)
    (e : ∀ ⦃a b c d : E → ℂ⦄, Rapid a → Rapid b → Rapid c → Rapid d →
      T (grid4 a b c d) = S (grid4 a b c d)) :
    ∀ ⦃f⦄, Rapid f → T f = S f := by
  refine h.ext_tensor k (fun f g hf hg => ?_)
  refine (h.comp (rapOp_tensor_mul_left hf)).ext_tensor
    (k.comp (rapOp_tensor_mul_left hf)) (fun _ _ hc hd => ?_) hg
  exact (h.comp (rapOp_tensor_mul_right (hc.tensor_mul hd))).ext_tensor
    (k.comp (rapOp_tensor_mul_right (hc.tensor_mul hd)))
    (fun _ _ ha hb => e ha hb hc hd) hf

omit [SchAPI] in
private theorem grid_cut {A : Set E} {x : E} (ha : A ∈ 𝓝 x) :
    ∃ j : E → ℂ, Test A j ∧ j =ᶠ[𝓝 x] 1 := by
  obtain ⟨j, t, _, e⟩ := test_cutoff isCompact_singleton isOpen_interior
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr ha))
  exact ⟨_, (t.post Complex.ofRealCLM).mono interior_subset,
    (e x rfl).mono (by intro _ h; simp [h])⟩

private theorem grid_ext {W : Set ((E × E) × (E × E))}
    (h : DistOn W T) (k : DistOn W S) (hw : IsOpen W)
    (e : ∀ ⦃A B C D : Set E⦄, (A ×ˢ B) ×ˢ C ×ˢ D ⊆ W →
      ∀ ⦃a b c d : E → ℂ⦄, Test A a → Test B b → Test C c → Test D d →
        T (grid4 a b c d) = S (grid4 a b c d)) :
    SameOn W T S := by
  refine h.same_of_local k (fun x hx => ?_)
  obtain ⟨L, hl, R, hr, te⟩ := h.loc x hx
  obtain ⟨M, hm, P, hp, se⟩ := k.loc x hx
  obtain ⟨V, v, U, u, vu⟩ := mem_nhds_prod_iff.mp (inter_mem (hw.mem_nhds hx) (inter_mem hl hm))
  obtain ⟨A, a₀, B, b₀, ab⟩ := mem_nhds_prod_iff.mp v
  obtain ⟨C, c₀, D, d₀, cd⟩ := mem_nhds_prod_iff.mp u
  have sub := (prod_mono ab cd).trans vu
  obtain ⟨a, ha, ea⟩ := grid_cut a₀
  obtain ⟨b, hb, eb⟩ := grid_cut b₀
  obtain ⟨c, hc, ec⟩ := grid_cut c₀
  obtain ⟨d, hd, ed⟩ := grid_cut d₀
  let j := grid4 a b c d
  have hj : Test (W ∩ (L ∩ M)) j :=
    ((ha.tensor_mul hb).tensor_mul (hc.tensor_mul hd)).mono sub
  have ej : ∀ᶠ y in 𝓝 x, j y = 1 := by
    filter_upwards [ea.comp_tendsto (continuous_fst.continuousAt.comp continuous_fst.continuousAt),
      eb.comp_tendsto (continuous_snd.continuousAt.comp continuous_fst.continuousAt),
      ec.comp_tendsto (continuous_fst.continuousAt.comp continuous_snd.continuousAt),
      ed.comp_tendsto (continuous_snd.continuousAt.comp continuous_snd.continuousAt)]
    simp +contextual [j, grid4]
  have te' : ∀ ⦃f⦄, Rapid f → T (j*f) = R (j*f) :=
    fun _ hf => te ((hj.mul_right (fun _ _ => hf.smooth.contDiffAt)).mono
      (fun _ hx => ⟨hx.1, hx.2.1⟩))
  have se' : ∀ ⦃f⦄, Rapid f → S (j*f) = P (j*f) :=
    fun _ hf => se ((hj.mul_right (fun _ _ => hf.smooth.contDiffAt)).mono
      (fun _ hx => ⟨hx.1, hx.2.2⟩))
  have op := rapOp_mul_left hj.rapid.hasTemperateGrowth
  have obs := (hr.comp op).congr (T := fun f => T (j*f)) (fun _ hf => (te' hf).symm)
  have obs' := (hp.comp op).congr (T := fun f => S (j*f)) (fun _ hf => (se' hf).symm)
  refine ⟨_, ej, fun f hf => ?_⟩
  have ef : j*f = f := by
    funext y
    by_cases hy : j y = 1
    · simp [hy]
    · simp [hf.out (x := y) (fun h => hy h.2)]
  rw [← ef]
  refine rapid_ext_four obs obs' (fun g f l r hg hf hl hr => ?_) hf.rapid
  rw [show j * grid4 g f l r = grid4 (a*g) (b*f) (c*l) (d*r) by
    funext y
    simp only [j, grid4, Pi.mul_apply]
    ac_rfl]
  exact e (sub.trans inter_subset_left)
    (ha.mul_right (fun _ _ => hg.smooth.contDiffAt))
    (hb.mul_right (fun _ _ => hf.smooth.contDiffAt))
    (hc.mul_right (fun _ _ => hl.smooth.contDiffAt))
    (hd.mul_right (fun _ _ => hr.smooth.contDiffAt))

end

/-- On an open set, distributions are determined by tensors on rectangles.
Here we use conjugated output tests, matching `tile`. -/
theorem DistOn.ext_tile [SchAPI] {W : Set Quad} {T S : (Quad → ℂ) → ℂ}
    (h : DistOn W T) (k : DistOn W S) (hw : IsOpen W)
    (e : ∀ ⦃a b c d : GravOsc⦄,
      Test univ a → Test univ b → Test univ c → Test univ d →
      (tsupport a ×ˢ tsupport b) ×ˢ tsupport c ×ˢ tsupport d ⊆ W →
      ((tsupport a ×ˢ tsupport b) ×ˢ tsupport c ×ˢ tsupport d).Nonempty →
      T (tile (tensor a b) (tensor c d)) = S (tile (tensor a b) (tensor c d))) :
    SameOn W T S := by
  have e' : ∀ ⦃a b c d : GravOsc⦄,
      Test univ a → Test univ b → Test univ c → Test univ d →
      (tsupport a ×ˢ tsupport b) ×ˢ tsupport c ×ˢ tsupport d ⊆ W →
      T (tile (tensor a b) (tensor c d)) = S (tile (tensor a b) (tensor c d)) := by
    intro a b c d ha hb hc hd hsub
    by_cases hne : ((tsupport a ×ˢ tsupport b) ×ˢ tsupport c ×ˢ tsupport d).Nonempty
    · exact e ha hb hc hd hsub hne
    have t := (ha.on_tsupport.tensor_mul hb.on_tsupport).tensor_mul
      (hc.on_tsupport.tensor_mul hd.on_tsupport).conj
    rw [show tile (tensor a b) (tensor c d) = 0 from funext fun _ =>
      t.out (fun hx => hne ⟨_, hx⟩), h.zero, k.zero]
  refine grid_ext h k hw (fun A B C D hsub a b c d ha hb hc hd => ?_)
  rw [show grid4 a b c d = tile (tensor a b)
    (tensor (fun x => conj (c x)) (fun x => conj (d x))) by
      funext x
      simp [grid4, tile, tensor]]
  exact e' ha.univ hb.univ hc.conj.univ hd.conj.univ
    ((prod_mono (prod_mono ha.sub hb.sub) (prod_mono hc.conj.sub hd.conj.sub)).trans hsub)

/-! ### Delta derivatives -/

/-- Iterated negative directional derivative. -/
def negDirD (v : G) (j : ℕ) (g : G → F) : G → F :=
  (fun g : G → F => fun y => -(fderiv ℝ g y v))^[j] g

theorem negDirD_zero (v : G) (g : G → F) : negDirD v 0 g = g := rfl

theorem negDirD_succ (v : G) (j : ℕ) (g : G → F) :
    negDirD v (j+1) g = negDirD v j (fun y => -(fderiv ℝ g y v)) := rfl

theorem rapOp_negDirD (v : G) (j : ℕ) : RapOp (negDirD (F := F) v j) := by
  induction j with
  | zero => exact rapOp_id
  | succ j ih => exact ih.comp (rapOp_fderiv_apply v).op_neg

protected theorem Test.negDirD {W : Set G} {g : G → F} (hg : Test W g) (v : G) (j : ℕ) :
    Test W (negDirD v j g) := by
  induction j generalizing g with
  | zero => exact hg
  | succ j ih => exact ih (hg.fderiv_apply v).neg

theorem negDirD_post (v : G) (j : ℕ) {g : G → F} (hg : Rapid g) (L : F →L[ℝ] H) :
    negDirD v j (fun y => L (g y)) = (fun y => L (negDirD v j g y)) := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih =>
    rw [negDirD_succ, negDirD_succ]
    refine Eq.trans ?_ (ih (hg.fderiv_apply v).neg)
    congr 1
    funext y
    rw [show fderiv ℝ (fun y => L (g y)) y = _ from
      (L.hasFDerivAt.comp _ (hg.differentiable y).hasFDerivAt).fderiv]
    exact (map_neg L _).symm

private theorem negDirD_linear {g : G → F} (hg : Test univ g)
    (l : G →L[ℝ] ℝ) (v : G) (n : ℕ) :
    negDirD v (n+1) (fun y => l y • g y) 0 =
      (-((n : ℝ)+1) * l v) • negDirD v n g 0 := by
  let D f y := -(fderiv ℝ (f : G → F) y v)
  have step {f : G → F} (hf : Test univ f) (n : ℕ) :
      negDirD v (n+1) (fun y => l y • f y) 0 =
      negDirD v n (fun y => l y • D f y) 0 - l v • negDirD v n f 0 := by
    have eq : D (fun y => l y • f y) = (fun y => l y • D f y) - l v • f := by
      funext y
      simp [D, fderiv_fun_smul l.differentiableAt (hf.differentiable y), sub_eq_add_neg,
        add_comm]
    have t : Test univ (D f) := (hf.fderiv_apply v).neg
    change negDirD v n (D _) _ = _
    rw [eq, (rapOp_negDirD v n).sub
      (t.smul_left (fun _ _ => l.contDiff.contDiffAt)).rapid (hf.rapid.smul _),
      (rapOp_negDirD v n).smul _ hf.rapid]
    rfl
  induction n generalizing g with
  | zero => rw [step hg]; simp [negDirD_zero]
  | succ n ih =>
    have t : Test univ (D g) := (hg.fderiv_apply v).neg
    rw [step hg, ih t, ← show negDirD v (n+1) g = negDirD v n (D g) from rfl,
      ← sub_smul, Nat.cast_succ]
    congr 1; ring

section

variable [MeasureSpace E] [MeasureSpace G] {p : E → G} {f g : E → F}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem deltaD_eq (p : E → G) (v : G) (j : ℕ) (f : E → F) :
    deltaD p v j f = negDirD v j (pushD p f) 0 := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem deltaD_zero (p : E → G) (v : G) (f : E → F) :
    deltaD p v 0 f = pushD p f 0 := rfl

namespace Submerses

variable [SchAPI]
  [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]

theorem delta_add (hp : Submerses U p) (hf : Test U f) (hg : Test U g) (v : G) (j : ℕ) :
    deltaD p v j (f+g) = deltaD p v j f + deltaD p v j g := by
  rw [deltaD_eq, hp.push_add hf hg]
  exact congrFun ((rapOp_negDirD v j).add (hp.test_push hf).rapid (hp.test_push hg).rapid) _

theorem delta_post (hp : Submerses U p) (hf : Test U f) (v : G) (j : ℕ) (L : F →L[ℝ] H) :
    deltaD p v j (fun x => L (f x)) = L (deltaD p v j f) := by
  rw [deltaD_eq, hp.push_post hf, negDirD_post _ _ (hp.test_push hf).rapid]
  rfl

theorem delta_pre [MeasureSpace H] [BorelSpace H] [Measure.IsAddHaarMeasure (volume : Measure H)]
    (hp : Submerses U p) (hf : Test U f) (e : H ≃L[ℝ] E)
    (he : MeasurePreserving e volume volume) (v : G) (j : ℕ) :
    deltaD (p ∘ e) v j (f ∘ e) = deltaD p v j f := by
  rw [deltaD_eq, hp.push_pre hf e he, deltaD_eq]

theorem delta_out (hp : Submerses U p) (hf : Test U f)
    (h : ∀ x ∈ tsupport f, p x ≠ 0) (v : G) (j : ℕ) :
    deltaD p v j f = 0 := by
  refine ((hp.test_push hf).negDirD v j).out ?_
  rintro ⟨x, hx, e⟩
  exact h x hx e

/-- Multiplying by a linear form lowers the delta order. -/
theorem delta_lower (hp : Submerses U p) (hf : Test U f)
    (l : G →L[ℝ] ℝ) (v : G) (n : ℕ) :
    deltaD p v (n+1) (fun x => l (p x) • f x) =
      (-((n : ℝ)+1) * l v) • deltaD p v n f := by
  rw [deltaD_eq, hp.push_weight hf l.contDiff,
    negDirD_linear (hp.push hf).test, deltaD_eq]

theorem delta_zero_exact (hp : Submerses U p) {a : E → ℂ} (ha : ContDiffOn ℝ ∞ a U)
    (v : G) :
    (∀ ⦃f⦄, Test U f → deltaD p v 0 (a*f) = 0) ↔
      ∀ x ∈ U, p x = 0 → a x = 0 := by
  have hs x (hx : x ∈ U) := ha.contDiffAt (hp.isOpen.mem_nhds hx)
  constructor
  · intro h x hx hx'
    by_contra hn
    obtain ⟨A, hA, ho, hxA⟩ := mem_nhds_iff.mp
      (inter_mem (hp.isOpen.mem_nhds hx) ((hs x hx).continuousAt.eventually_ne hn))
    have hAU := hA.trans inter_subset_left
    obtain ⟨b, hb, b0, bx, _⟩ := test_mass ho hxA
    have hh := (hb.post Complex.ofRealCLM).mul_left (z := a⁻¹)
      (fun y hy => (hs y (hAU hy)).inv (hA hy).2)
    have ht := h (hh.mono hAU)
    have eq : a * (a⁻¹ * fun y => Complex.ofRealCLM (b y)) =
        (fun y => Complex.ofRealCLM (b y)) := by
      funext y
      by_cases hy : y ∈ A
      · exact mul_inv_cancel_left₀ (hA hy).2 _
      · simp [hb.out hy]
    rw [eq, hp.delta_post (hb.mono hAU), deltaD_zero, ← hx'] at ht
    exact (hp.push_pos (hb.mono hAU) b0 bx).ne' (Complex.ofReal_eq_zero.mp ht)
  · intro h f hf
    refine hp.push_vanish (hf.mul_left hs) (fun x hx' => ?_)
    by_cases hx : x ∈ U
    · simp [h x hx hx']
    · simp [hf.out hx]

end Submerses

end

/-! ### Vector fields acting on densities -/

/-- Divergence of a vector field. -/
def divD (v : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ v x).toLinearMap

/-- Infinitesimal transport of a density. -/
def transD (v : E → E) (f : E → F) (x : E) : F :=
  fderiv ℝ f x (v x) + divD v x • f x

theorem divD_clm (v : E →L[ℝ] E) (x : E) :
    divD v x = LinearMap.trace ℝ E v.toLinearMap := by
  rw [divD, v.hasFDerivAt.fderiv]

section

variable [FiniteDimensional ℝ E]

theorem smooth_divD {v : E → E} (hv : ContDiffOn ℝ ∞ v U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (divD v) U :=
  ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap.contDiff
    |>.comp_contDiffOn (hv.fderiv_of_isOpen hU (by simp))

protected theorem Test.transD {f : E → F} (hf : Test U f) (hU : IsOpen U)
    {v : E → E} (hv : ContDiffOn ℝ ∞ v U) :
    Test U (transD v f) :=
  (hf.vf (fun _ hx => hv.contDiffAt (hU.mem_nhds hx))).add
    (hf.smul_left (fun _ hx => (smooth_divD hv hU).contDiffAt (hU.mem_nhds hx)))

protected theorem DistOn.transD [SchAPI] {T : (E → ℂ) → ℂ}
    (h : DistOn U T) (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ ∞ v U) :
    DistOn U (fun f => T (transD v f)) :=
  ((h.vf hU hv).op_add (h.mul_real hU (smooth_divD hv hU))).congr (fun _ hf =>
    (h.add (hf.vf (fun _ hx => hv.contDiffAt (hU.mem_nhds hx)))
      (hf.smul_left (fun _ hx => (smooth_divD hv hU).contDiffAt (hU.mem_nhds hx)))).symm)

end

/-! ### Contract -/

/-- Oscillatory synthesis via the momentum map `p`. -/
def waveD [MeasureSpace E] [Cartesian G] [NormedSpace ℂ F]
    (p : E → G) (f : E → F) (y : G) : F :=
  ∫ x, Complex.exp (Complex.I * pairing (p x) y) • f x

-- Quantifiers over finite-dimensional spaces and (for ∀vol) Lebesgue-volume spaces.

local macro "∀fd" x:ident ", " t:term : term =>
  `(∀ {$x : Type} [NormedAddCommGroup $x] [NormedSpace ℝ $x] [FiniteDimensional ℝ $x], $t)
local macro "∀vol" x:ident ", " t:term : term =>
  `(∀fd $x, ∀ [MeasureSpace $x] [BorelSpace $x]
      [Measure.IsAddHaarMeasure (volume : Measure $x)], $t)

/-- Additional distribution API. Use with `SchAPI`. -/
class DistAPI : Prop where
  /-- Equivariance: the vector field `v` projects to `w`. -/
  push_ibp : ∀vol E, ∀vol G, ∀fd F,
    ∀ {U : Set E} {p : E → G} {f : E → F} {v : E → E} {w : G → G},
    Submerses U p → Test U f → ContDiffOn ℝ ∞ v U → ContDiff ℝ ∞ w →
    (∀ x ∈ U, fderiv ℝ p x (v x) = w (p x)) →
    pushD p (transD v f) = transD w (pushD p f)

  delta_ibp : ∀vol E, ∀vol G, ∀fd F,
    ∀ {U : Set E} {p : E → G} {f : E → F} {v : E → E} {a : E → ℝ} {u : G},
    Submerses U p → Test U f → ContDiffOn ℝ ∞ v U → ContDiffOn ℝ ∞ a U →
    (∀ x ∈ U, fderiv ℝ p x (v x) = a x • u) →
    ∀ j, deltaD p u j (transD v f) = -deltaD p u (j+1) (fun x => a x • f x)

  distOn_delta : ∀vol E, ∀vol G, ∀ {U : Set E} {p : E → G},
    Submerses U p → ∀ v j, DistOn U (deltaD p v j)

  rapid_wave_moment : ∀vol E, ∀fd F, ∀fd G,
    ∀ [MeasureSpace G] [BorelSpace G] [Cartesian G] [CartesianVol G] [NormedSpace ℂ F]
      {U : Set E} {p : E → G} {f : E → F},
    Submerses U p → Test U f → ∀ v (j : ℕ),
    Rapid (fun y => (Complex.I * pairing v y)^j • waveD p f y)

  moment_delta : ∀vol E, ∀fd F, ∀fd G,
    ∀ [MeasureSpace G] [BorelSpace G] [Cartesian G] [CartesianVol G] [NormedSpace ℂ F]
      {U : Set E} {p : E → G} {f : E → F},
    Submerses U p → Test U f → ∀ v (j : ℕ),
    (∫ y, (Complex.I * pairing v y)^j • waveD p f y) =
      (2 * π)^(Module.finrank ℝ G) • deltaD p v j f

  /-- Finite-order annihilation over the zero set of a smooth function.
  No regularity of the zero set is needed. -/
  rapObs_pow_zero : ∀fd E, ∀ {T : (E → ℂ) → ℂ} {U : Set E} {f : E → ℂ},
    RapObs T → ∀ {A : ℝ} {k : ℕ},
    (∀ ⦃h⦄, Rapid h → ‖T h‖ ≤ A * spn k h) → IsOpen U →
    ∀ {g : E → ℂ},
    SameOn (U ∩ {x | g x ≠ 0}) T 0 → ContDiffOn ℝ ∞ g U → Test U f →
    T (g^(k+1) * f) = 0

export DistAPI (rapObs_pow_zero)

namespace Submerses

export DistAPI (push_ibp delta_ibp distOn_delta rapid_wave_moment moment_delta)

variable [DistAPI]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
  [FiniteDimensional ℝ F] {p : E → G} {f : E → F}

theorem rapid_waveD [Cartesian G] [CartesianVol G] [NormedSpace ℂ F]
    (hp : Submerses U p) (hf : Test U f) : Rapid (waveD p f) := by
  simpa only [pow_zero, one_smul] using hp.rapid_wave_moment hf 0 0

theorem delta_zero_ibp [Measure.IsAddHaarMeasure (volume : Measure G)]
    (hp : Submerses U p) (hf : Test U f) {v : E → E} (hv : ContDiffOn ℝ ∞ v U)
    (L : G →L[ℝ] G) (e : ∀ x ∈ U, fderiv ℝ p x (v x) = L (p x)) (u : G) :
    deltaD p u 0 (transD v f) = LinearMap.trace ℝ G L.toLinearMap • deltaD p u 0 f := by
  rw [deltaD_zero, hp.push_ibp hf hv L.contDiff e, transD, divD_clm,
    deltaD_zero, map_zero, map_zero, zero_add]

end Submerses

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
