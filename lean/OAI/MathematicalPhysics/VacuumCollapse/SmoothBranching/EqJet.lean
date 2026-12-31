module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor

/-! # Equality of jets

`EqJet n f g x` bundles `C^n` regularity at x for f, g with equality of
their iterated derivatives there through n (including value). For maps
between real normed spaces.

We give lemmas to calculate directly with this predicate. They should
typically be usable without mentioning iterated derivatives or coordinates.
We also bridge to `Taylor.cut` and `Taylor.coeff` at zero in coordinate space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

open Filter
open scoped Topology ContDiff FastInstances

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Equality of jets through n (bundled with regularity at x). -/
structure EqJet (n : ℕ) (f g : E → F) (x : E) : Prop where
  left : ContDiffAt ℝ n f x
  right : ContDiffAt ℝ n g x
  eq (i) (hi : i ≤ n) : iteratedFDeriv ℝ i f x = iteratedFDeriv ℝ i g x

namespace EqJet

variable {n m : ℕ} {x : E} {f f' g g' h : E → F}

lemma refl (hf : ContDiffAt ℝ n f x) : EqJet n f f x :=
  ⟨hf, hf, fun _ _ => rfl⟩

lemma symm (h : EqJet n f g x) : EqJet n g f x :=
  ⟨h.right, h.left, fun _ hi => (h.eq _ hi).symm⟩

lemma trans (h₁ : EqJet n f g x) (h₂ : EqJet n g h x) : EqJet n f h x :=
  ⟨h₁.left, h₂.right, fun _ hi => (h₁.eq _ hi).trans (h₂.eq _ hi)⟩

lemma of_le (h : EqJet n f g x) (hm : m ≤ n) : EqJet m f g x :=
  ⟨h.left.of_le (by exact_mod_cast hm), h.right.of_le (by exact_mod_cast hm),
    fun _ hi => h.eq _ (hi.trans hm)⟩

lemma of_eventuallyEq (hf : ContDiffAt ℝ n f x) (he : f =ᶠ[𝓝 x] g) : EqJet n f g x :=
  ⟨hf, hf.congr_of_eventuallyEq he.symm, fun i _ => (he.iteratedFDeriv ℝ i).self_of_nhds⟩

lemma congr_left (h : EqJet n f g x) (hf : f' =ᶠ[𝓝 x] f) : EqJet n f' g x :=
  (of_eventuallyEq h.left hf.symm).symm.trans h

lemma congr_right (h : EqJet n f g x) (hg : g' =ᶠ[𝓝 x] g) : EqJet n f g' x :=
  h.trans (of_eventuallyEq h.right hg.symm)

lemma congr (h : EqJet n f g x) (hf : f' =ᶠ[𝓝 x] f) (hg : g' =ᶠ[𝓝 x] g) : EqJet n f' g' x :=
  (h.congr_left hf).congr_right hg

lemma value (h : EqJet n f g x) : f x = g x := by
  have he := h.eq 0 (Nat.zero_le n)
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp] at he
  exact (continuousMultilinearCurryFin0 ℝ E F).symm.injective he

lemma of_zero (hf : ContDiffAt ℝ 0 f x) (hg : ContDiffAt ℝ 0 g x) (h : f x = g x) :
    EqJet 0 f g x := by
  refine ⟨hf, hg, fun i hi => ?_⟩
  rw [Nat.eq_zero_of_le_zero hi, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
    Function.comp_apply, Function.comp_apply, h]

lemma of_succ (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) (hg : ContDiffAt ℝ (n + 1 : ℕ) g x)
    (h : f x = g x) (hd : EqJet n (fderiv ℝ f) (fderiv ℝ g) x) :
    EqJet (n + 1) f g x := by
  refine ⟨hf, hg, fun i hi => ?_⟩
  cases i with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, h]
  | succ i =>
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply, Function.comp_apply, hd.eq i (Nat.le_of_succ_le_succ hi)]

protected lemma fderiv (h : EqJet (n + 1) f g x) : EqJet n (fderiv ℝ f) (fderiv ℝ g) x := by
  refine ⟨h.left.fderiv_right (by simp), h.right.fderiv_right (by simp), fun i hi => ?_⟩
  have he := h.eq (i + 1) (Nat.succ_le_succ hi)
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right] at he
  exact (continuousMultilinearCurryRightEquiv' ℝ i E F).symm.injective he

lemma fderiv_eq (h : EqJet n f g x) (hn : 1 ≤ n) : fderiv ℝ f x = fderiv ℝ g x :=
  (h.of_le hn).fderiv.value

lemma comp {g g' : F → G} (hg : EqJet n g g' (f x)) (hf : EqJet n f f' x) :
    EqJet n (fun y => g (f y)) (fun y => g' (f' y)) x := by
  have hg' : ContDiffAt ℝ n g' (f' x) := hf.value ▸ hg.right
  refine ⟨hg.left.comp x hf.left, hg'.comp x hf.right, fun i hi => ?_⟩
  have hi' : (i : ℕ∞ω) ≤ n := by exact_mod_cast hi
  change iteratedFDeriv ℝ i (g ∘ f) x = iteratedFDeriv ℝ i (g' ∘ f') x
  rw [iteratedFDeriv_comp hg.left hf.left hi', iteratedFDeriv_comp hg' hf.right hi',
    ← hf.value, FormalMultilinearSeries.taylorComp, FormalMultilinearSeries.taylorComp]
  exact Finset.sum_congr rfl fun c _ =>
    congrArg₂ c.compAlongOrderedFinpartition (hg.eq _ (c.length_le.trans hi))
      (funext fun j => hf.eq _ ((c.partSize_le j).trans hi))

lemma comp_of_eq {g g' : F → G} {y : F} (hg : EqJet n g g' y) (hf : EqJet n f f' x)
    (he : f x = y) :
    EqJet n (fun z => g (f z)) (fun z => g' (f' z)) x := by
  subst y
  exact hg.comp hf

lemma post {g : F → G} (hf : EqJet n f f' x) (hg : ContDiffAt ℝ n g (f x)) :
    EqJet n (fun y => g (f y)) (fun y => g (f' y)) x :=
  (refl hg).comp hf

lemma prodMk {g g' : E → G} (hf : EqJet n f f' x) (hg : EqJet n g g' x) :
    EqJet n (fun y => (f y, g y)) (fun y => (f' y, g' y)) x := by
  refine ⟨hf.left.prodMk hg.left, hf.right.prodMk hg.right, fun i hi => ?_⟩
  have hi' : (i : ℕ∞ω) ≤ n := by exact_mod_cast hi
  rw [iteratedFDeriv_prodMk hf.left hg.left hi', iteratedFDeriv_prodMk hf.right hg.right hi',
    hf.eq i hi, hg.eq i hi]

lemma const (v : F) : EqJet n (fun _ => v) (fun _ => v) x :=
  refl contDiffAt_const

protected lemma id : EqJet n (fun y => y) (fun y => y) x :=
  refl contDiffAt_id

lemma fst {f f' : E → F × G} (hf : EqJet n f f' x) :
    EqJet n (fun y => (f y).1) (fun y => (f' y).1) x :=
  hf.post contDiffAt_fst

lemma snd {f f' : E → F × G} (hf : EqJet n f f' x) :
    EqJet n (fun y => (f y).2) (fun y => (f' y).2) x :=
  hf.post contDiffAt_snd

lemma clm (L : F →L[ℝ] G) (hf : EqJet n f f' x) :
    EqJet n (fun y => L (f y)) (fun y => L (f' y)) x :=
  hf.post L.contDiff.contDiffAt

lemma add (hf : EqJet n f f' x) (hg : EqJet n g g' x) :
    EqJet n (fun y => f y + g y) (fun y => f' y + g' y) x :=
  (hf.prodMk hg).post (contDiffAt_fst.add contDiffAt_snd)

lemma sub (hf : EqJet n f f' x) (hg : EqJet n g g' x) :
    EqJet n (fun y => f y - g y) (fun y => f' y - g' y) x :=
  (hf.prodMk hg).post (contDiffAt_fst.sub contDiffAt_snd)

lemma smul {f f' : E → ℝ}
    (hf : EqJet n f f' x) (hg : EqJet n g g' x) :
    EqJet n (fun y => f y • g y) (fun y => f' y • g' y) x :=
  (hf.prodMk hg).post (contDiffAt_fst.smul contDiffAt_snd)

lemma mul {f f' g g' : E → ℝ}
    (hf : EqJet n f f' x) (hg : EqJet n g g' x) :
    EqJet n (fun y => f y * g y) (fun y => f' y * g' y) x :=
  (hf.prodMk hg).post (contDiffAt_fst.mul contDiffAt_snd)

lemma clm_apply {f f' : E → (F →L[ℝ] G)}
    (hf : EqJet n f f' x) (hg : EqJet n g g' x) :
    EqJet n (fun y => f y (g y)) (fun y => f' y (g' y)) x :=
  (hf.prodMk hg).post (contDiffAt_fst.clm_apply contDiffAt_snd)

lemma clm_comp {f f' : E → (G →L[ℝ] H)} {g g' : E → (F →L[ℝ] G)}
    (hf : EqJet n f f' x) (hg : EqJet n g g' x) :
    EqJet n (fun y => (f y).comp (g y)) (fun y => (f' y).comp (g' y)) x :=
  (hf.prodMk hg).post (contDiffAt_fst.clm_comp contDiffAt_snd)

lemma neg (hf : EqJet n f f' x) : EqJet n (fun y => -f y) (fun y => -f' y) x :=
  hf.post contDiffAt_id.neg

lemma sum {ι : Type*} {f g : ι → E → F} {s : Finset ι}
    (h : ∀ i ∈ s, EqJet n (f i) (g i) x) :
    EqJet n (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, g i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

section Separating

variable {ι : Type*} {K : ι → Type*}
  [∀ i, NormedAddCommGroup (K i)] [∀ i, NormedSpace ℝ (K i)]

lemma of_separating (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (L : ∀ i, F →L[ℝ] K i) (hL : ∀ y z, (∀ i, L i y = L i z) → y = z)
    (h : ∀ i, EqJet n (fun y => L i (f y)) (fun y => L i (g y)) x) :
    EqJet n f g x := by
  refine ⟨hf, hg, fun j hj => ?_⟩
  have hj' : (j : ℕ∞ω) ≤ n := by exact_mod_cast hj
  ext v
  refine hL _ _ fun i => ?_
  have he : iteratedFDeriv ℝ j (L i ∘ f) x = iteratedFDeriv ℝ j (L i ∘ g) x := (h i).eq j hj
  rw [(L i).iteratedFDeriv_comp_left hf hj', (L i).iteratedFDeriv_comp_left hg hj'] at he
  exact DFunLike.congr_fun he v

lemma of_clm_apply {f g : E → (F →L[ℝ] G)}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (h : ∀ v, EqJet n (fun y => f y v) (fun y => g y v) x) :
    EqJet n f g x :=
  of_separating hf hg (fun v => ContinuousLinearMap.apply ℝ G v)
    (fun _ _ h => ContinuousLinearMap.ext h) h

variable [Fintype ι] {f g : E → ∀ i, K i}

lemma apply (h : EqJet n f g x) (i : ι) :
    EqJet n (fun y => f y i) (fun y => g y i) x :=
  h.clm (ContinuousLinearMap.proj i)

lemma pi (h : ∀ i, EqJet n (fun y => f y i) (fun y => g y i) x) :
    EqJet n f g x :=
  of_separating (contDiffAt_pi.mpr fun i => (h i).left)
    (contDiffAt_pi.mpr fun i => (h i).right)
    (fun i => ContinuousLinearMap.proj i) (fun _ _ h => funext h) h

end Separating

lemma translate {y : E} (h : EqJet n f g (x + y)) :
    EqJet n (fun z => f (x + z)) (fun z => g (x + z)) y :=
  h.comp ((const x).add .id)

lemma center (h : EqJet n f g x) :
    EqJet n (fun z => f (x + z)) (fun z => g (x + z)) 0 :=
  translate (by rwa [add_zero])

lemma of_center (h : EqJet n (fun z => f (x + z)) (fun z => g (x + z)) 0) :
    EqJet n f g x := by
  simpa only [add_neg_cancel_left] using
    h.comp_of_eq ((const (-x)).add .id) (neg_add_cancel x)

/-! ### Coordinate space -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g : (ι → ℝ) → F} {x : ι → ℝ}

protected lemma pd (h : EqJet (n + 1) f g x) (i : ι) :
    EqJet n (pd i f) (pd i g) x :=
  h.fderiv.clm_apply (const (Pi.single i 1))

lemma pds_eq (h : EqJet n f g x) {l : List ι} (hl : l.length ≤ n) :
    pds l f x = pds l g x := by
  rw [pds_eq_iteratedFDeriv (h.of_le hl).left, pds_eq_iteratedFDeriv (h.of_le hl).right,
    h.eq _ hl]

open Taylor

lemma coeff_eq (h : EqJet n f g 0) {s : Multiset ι} (hs : s.card ≤ n) :
    coeff f s = coeff g s := by
  induction s using Quotient.inductionOn with | _ l =>
  have hl : l.length ≤ n := hs
  exact (coeff_coe (h.of_le hl).left).trans
    ((h.pds_eq hl).trans (coeff_coe (h.of_le hl).right).symm)

lemma cut_eq (h : EqJet n f g 0) : cut n f = cut n g :=
  cut_eq_iff.mpr fun _ => h.coeff_eq

protected lemma cut (hf : ContDiffAt ℝ n f 0) : EqJet n f (cut n f) 0 :=
  ⟨hf, isPoly_cut.contDiffAt, fun _ hi => (iterated_cut_zero (hf.of_le (by exact_mod_cast hi)) hi).symm⟩

lemma of_cut_eq (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0)
    (h : cut n f = cut n g) :
    EqJet n f g 0 :=
  (EqJet.cut hf).trans (h.symm ▸ (EqJet.cut hg).symm)

lemma of_coeff_eq (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0)
    (h : ∀ s : Multiset ι, s.card ≤ n → coeff f s = coeff g s) :
    EqJet n f g 0 :=
  of_cut_eq hf hg (cut_eq_iff.mpr h)

omit [DecidableEq ι] in
private lemma cd_center (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => f (x + y)) 0 :=
  (refl hf).center.left

lemma tendsto_scale (h : EqJet n f g x) (v : ι → ℝ) :
    Tendsto (fun t : ℝ => (t ^ n)⁻¹ • (f (x + t • v) - g (x + t • v))) (𝓝[>] 0) (𝓝 0) :=
  tendsto_scale_of_isLittleO
    ((cut_congr_iff h.center.left h.center.right).mp h.center.cut_eq) v

lemma of_tendsto_scale (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (h : ∀ v, Tendsto (fun t : ℝ => (t ^ n)⁻¹ • (f (x + t • v) - g (x + t • v)))
      (𝓝[>] 0) (𝓝 0)) :
    EqJet n f g x := by
  apply of_center
  apply of_cut_eq (cd_center hf) (cd_center hg)
  funext v
  have e := cut_eq_of_tendsto_scale ((cd_center hf).sub (cd_center hg)) (h v)
  rw [cut_sub (cd_center hf) (cd_center hg)] at e
  exact sub_eq_zero.mp e

lemma of_common_scale (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (h : ∀ v, ∃ a,
      Tendsto (fun t : ℝ => (t ^ n)⁻¹ • f (x + t • v)) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun t : ℝ => (t ^ n)⁻¹ • g (x + t • v)) (𝓝[>] 0) (𝓝 a)) :
    EqJet n f g x := by
  apply of_tendsto_scale hf hg
  intro v
  obtain ⟨a, h₁, h₂⟩ := h v
  simpa only [sub_self, smul_sub] using h₁.sub h₂

/-- For a degree-n homogeneous polynomial f and g vanishing at x,
the jet of f(g(y)) just uses the differential of g. -/
lemma hom_comp {κ : Type*} [Fintype κ] [DecidableEq κ]
    {f : (κ → ℝ) → F} {g : (ι → ℝ) → κ → ℝ}
    (hf : IsHom n f) (hg : ContDiffAt ℝ n g x) (hz : g x = 0) :
    EqJet n (fun y => f (g y)) (fun y => f (fderiv ℝ g x (y - x))) x := by
  have h₁ : ContDiffAt ℝ n (fun y => f (g y)) x := hf.contDiffAt.comp x hg
  have h₂ : ContDiffAt ℝ n (fun y => f (fderiv ℝ g x (y - x))) x :=
    hf.contDiffAt.comp x
      ((fderiv ℝ g x).contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))
  rcases eq_or_ne n 0 with rfl|hn
  · exact of_zero h₁ h₂ (by simp [hz])
  apply of_common_scale h₁ h₂
  intro v
  refine ⟨f (fderiv ℝ g x v), ?_, ?_⟩
  · have hh : Tendsto (fun t : ℝ => t⁻¹ • g (x + t • v)) (𝓝[>] 0)
        (𝓝 (fderiv ℝ g x v)) := by
      simpa only [hz, sub_zero, inv_inv] using
        (hg.differentiableAt (by exact_mod_cast hn)).hasFDerivAt.lim v
          (tendsto_norm_atTop_atTop.comp tendsto_inv_nhdsGT_zero)
    simpa only [Function.comp_def, hf.scale, inv_pow] using
      ((hf.contDiff (k := 0)).continuous.tendsto _).comp hh
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [add_sub_cancel_left, map_smul, hf.scale,
      inv_smul_smul₀ (pow_ne_zero n (show 0 < t from ht).ne')]

end EqJet

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
