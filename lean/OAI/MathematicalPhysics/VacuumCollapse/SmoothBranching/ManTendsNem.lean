module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import Mathlib.Topology.ContinuousMap.Compact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Nemytskii on continuous maps

Local composition `nem g` on test paths over a compact space K.
`TendsCAt.nem` gives convergence in the path function space (including derivatives of
the operator), assuming local convergence near every point of the test path.

We verify differentiability using the norming family of point evaluations. The candidate
derivative is continuous again by the order-zero Nemytskii result. Higher convergence
follows by iterating.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Topology ContDiff

noncomputable section
open Extensions

universe u v

variable {E : Type u} {F : Type*} {K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] [CompactSpace K]
  {ι : Type*} {l : Filter ι} {n : ℕ∞ω}
  {f : ι → E → F} {g : E → F} {γ : C(K, E)}

/-- Nemytskii: postcompose with `g` if the result is continuous, zero otherwise. -/
def nem (g : E → F) (γ : C(K, E)) : C(K, F) :=
  ContinuousMap.mkD (fun t => g (γ t)) 0

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompactSpace K] in
lemma nem_apply (h : Continuous (fun t => g (γ t))) (t : K) :
    nem g γ t = g (γ t) := by
  rw [nem, ContinuousMap.mkD_of_continuous h]
  rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompactSpace K] in
lemma nem_apply_of_continuousAt (h : ∀ t, ContinuousAt g (γ t)) (t : K) :
    nem g γ t = g (γ t) :=
  nem_apply (continuous_iff_continuousAt.mpr fun u => (h u).comp γ.continuous.continuousAt) t

omit [NormedSpace ℝ E] in
lemma eventually_all_path {p : ι × E → Prop}
    (h : ∀ t, ∀ᶠ z in l ×ˢ 𝓝 (γ t), p z) :
    ∀ᶠ z in l ×ˢ 𝓝 γ, ∀ t, p (z.1, z.2 t) := by
  suffices ∀ᶠ z in l ×ˢ 𝓝 γ, ∀ t ∈ Set.univ, p (z.1, z.2 t) by simpa using this
  refine isCompact_univ.eventually_all fun t _ => ?_
  exact ((tendsto_fst.comp tendsto_fst).prodMk
    ((tendsto_snd.comp tendsto_fst).eval tendsto_snd)).eventually (h t)

omit [NormedSpace ℝ E] in
lemma eventually_all_path₀ {p : E → Prop}
    (h : ∀ t, ∀ᶠ y in 𝓝 (γ t), p y) :
    ∀ᶠ η in 𝓝 γ, ∀ t, p (η t) := by
  suffices ∀ᶠ η in 𝓝 γ, ∀ t ∈ Set.univ, p (η t) by simpa using this
  exact isCompact_univ.eventually_all fun t _ => (tendsto_fst.eval tendsto_snd).eventually (h t)

lemma eventually_nem_apply (h : ∀ t, TendsCAt n l f g (γ t)) :
    ∀ᶠ z in l ×ˢ 𝓝 γ, ∀ t, nem (f z.1) z.2 t = f z.1 (z.2 t) := by
  filter_upwards [eventually_all_path (fun t => (h t).eventually_continuousAt)] with z hz
  exact nem_apply_of_continuousAt hz

lemma eventually_nem_apply₀ (h : ∀ t, ContDiffAt ℝ n g (γ t)) :
    ∀ᶠ η in 𝓝 γ, ∀ t, nem g η t = g (η t) := by
  have h' (t : K) : ∀ᶠ y in 𝓝 (γ t), ContinuousAt g y :=
    ((h t).tendsCAt (l := pure ())).eventually_continuousAt₀
  exact (eventually_all_path₀ h').mono fun _ h => nem_apply_of_continuousAt h

lemma Extensions.ContinuousMap.tendsto_iff_eval {X Y : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [UniformSpace Y] {u : ι → C(X, Y)} {v : C(X, Y)} :
    Tendsto u l (𝓝 v) ↔
      ∀ t, Tendsto (fun z => u z.1 z.2) (l ×ˢ 𝓝 t) (𝓝 (v t)) := by
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly, tendstoLocallyUniformly_iff_filter]
  exact forall_congr' fun _ => tendstoUniformlyOnFilter_iff v.continuous.continuousAt

lemma tendsto_nem (h : ∀ t, TendsCAt n l f g (γ t)) :
    Tendsto (fun z => nem (f z.1) z.2) (l ×ˢ 𝓝 γ) (𝓝 (nem g γ)) := by
  apply ContinuousMap.tendsto_iff_eval.mpr
  intro t
  rw [nem_apply_of_continuousAt (fun t => (h t).contDiffAt.continuousAt)]
  have ht : Tendsto (fun z => (z.1.1, z.1.2 z.2)) ((l ×ˢ 𝓝 γ) ×ˢ 𝓝 t)
      (l ×ˢ 𝓝 (γ t)) :=
    (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).eval tendsto_snd)
  exact ((h t).tendsto.comp ht).congr'
    ((tendsto_fst.eventually (eventually_nem_apply h)).mono fun z hz => (hz z.2).symm)

lemma continuousAt_nem (h : ∀ t, ContDiffAt ℝ n g (γ t)) :
    ContinuousAt (nem g) γ :=
  (tendsto_nem (l := pure ()) (fun t => (h t).tendsCAt)).comp
    (tendsto_const_pure.prodMk tendsto_id)

/-- Pointwise evaluation of continuous families of linear maps. -/
def nemCLM : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) := by
  let ev (p : C(K, E →L[ℝ] F) × C(K, E)) : C(K, F) :=
    ⟨_, p.1.continuous.clm_apply p.2.continuous⟩
  refine IsBoundedBilinearMap.toContinuousLinearMap (𝕜 := ℝ) (f := ev) ?_
  constructor
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · exact fun d γ η => ContinuousMap.ext (fun t => map_add (d t) (γ t) (η t))
  · exact fun c d γ => ContinuousMap.ext (fun t => map_smul (d t) c (γ t))
  · refine ⟨1, one_pos, fun d γ => ?_⟩
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg d) (norm_nonneg γ))).mpr ?_
    exact fun t => (d t).le_of_opNorm_le_of_le (d.norm_coe_le_norm t) (γ.norm_coe_le_norm t)

lemma nemCLM_apply (d : C(K, E →L[ℝ] F)) (γ : C(K, E)) (t : K) :
    nemCLM d γ t = d t (γ t) := rfl

lemma norm_evalCLM_le (t : K) :
    ‖(ContinuousMap.evalCLM ℝ t : C(K, E) →L[ℝ] E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun γ => by rw [one_mul]; exact γ.norm_coe_le_norm t)

lemma hasFDerivAt_nem (h : ∀ t, ContDiffAt ℝ 1 g (γ t)) :
    HasFDerivAt (nem g) (nemCLM (nem (fderiv ℝ g) γ)) γ := by
  let D := nem (K := K) (fderiv ℝ g)
  have hd (t : K) : ContDiffAt ℝ 0 (fderiv ℝ g) (γ t) :=
    (h t).fderiv_right (by simp)
  have hc : ContinuousAt (fun η => nemCLM (D η)) γ :=
    nemCLM.continuous.continuousAt.comp (continuousAt_nem hd)
  refine hasFDerivAt_of_norming (E := C(K, E)) (F := C(K, F)) (G := F)
    (D := fun η => nemCLM (D η)) (ContinuousMap.evalCLM ℝ) (norm_evalCLM_le (K := K) (E := F))
    (fun v c hc => (v.norm_le hc).mpr) hc ?_
  have he : ∀ᶠ η in 𝓝 γ, ∀ t, ContDiffAt ℝ 1 g (η t) :=
    eventually_all_path₀ (fun t => (h t).eventually (by simp))
  filter_upwards [he, eventually_eventually_nhds.mpr (eventually_nem_apply₀ h),
    eventually_nem_apply₀ hd] with η he hη hd
  intro t
  have heq :
      (ContinuousMap.evalCLM ℝ t).comp (nemCLM (D η)) =
      (fderiv ℝ g (η t)).comp (ContinuousMap.evalCLM ℝ t) := by
    rw [← hd t]
    exact ContinuousLinearMap.ext fun _ => rfl
  rw [heq]
  let L : C(K, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ t
  have hL : HasFDerivAt L L η := L.hasFDerivAt
  exact ((he t).differentiableAt_one.hasFDerivAt.comp (f := ⇑L) η hL).congr_of_eventuallyEq
    (hη.mono fun _ h => h t)

private lemma tends_nem_zero (h : ∀ t, TendsCAt 0 l f g (γ t)) :
    TendsCAt 0 l (fun i => nem (f i)) (nem g) γ := by
  refine .zero (tendsto_nem h) ?_ ?_
  · have he := eventually_all_path (fun t => (h t).eventually_contDiffAt le_rfl (by simp))
    exact he.mono fun _ hz => continuousAt_nem hz
  · have he := eventually_all_path₀ (fun t => (h t).contDiffAt.eventually (by simp))
    exact he.mono fun _ hη => continuousAt_nem hη

private lemma tends_nem_succ {k : ℕ} (h : ∀ t, TendsCAt (k + 1) l f g (γ t))
    (ih : TendsCAt k l (fun i => nem (fderiv ℝ (f i))) (nem (fderiv ℝ g)) γ) :
    TendsCAt (k + 1) l (fun i => nem (f i)) (nem g) γ := by
  refine .succ_of_hasFDerivAt (tendsto_nem h) ?_ ?_ (ih.clm (nemCLM (K := K) (E := E) (F := F)))
  · have he := eventually_all_path
      (fun t => (h t).eventually_contDiffAt (k := 1) le_add_self (by simp))
    exact he.mono fun _ hz => hasFDerivAt_nem hz
  · have he := eventually_all_path₀
      (fun t => ((h t).contDiffAt.of_le (m := 1) le_add_self).eventually (by simp))
    exact he.mono fun _ hη => hasFDerivAt_nem hη

-- Here enlarge the codomain universe so it's stable under F ↦ (E →L F).

private lemma tends_nem_nat {G : Type (max u v)}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ι → E → G} {g : E → G} {k : ℕ} (h : ∀ t, TendsCAt k l f g (γ t)) :
    TendsCAt k l (fun i => nem (f i)) (nem g) γ := by
  induction k generalizing G with
  | zero =>
    rw [Nat.cast_zero] at h ⊢
    exact tends_nem_zero h
  | succ k ih =>
    rw [Nat.cast_succ] at h ⊢
    exact tends_nem_succ h (ih (fun t => (h t).fderiv_right le_rfl))

lemma TendsCAt.nem (h : ∀ t, TendsCAt n l f g (γ t)) (hn : n ≠ ω) :
    TendsCAt n l (fun i => nem (f i)) (nem g) γ := by
  have hn' : n ≤ ∞ := by
    cases n with
    | top => exact (hn rfl).elim
    | coe n => exact WithTop.coe_le_coe.mpr le_top
  apply of_forall_nat hn'
  intro k hk
  cases k with
  | zero =>
    rw [Nat.cast_zero] at hk ⊢
    exact tends_nem_zero fun t => (h t).of_le hk
  | succ k =>
    rw [Nat.cast_succ] at hk ⊢
    exact tends_nem_succ (fun t => (h t).of_le hk)
      (tends_nem_nat (fun t => (h t).fderiv_right hk))

lemma contDiffAt_nem (h : ∀ t, ContDiffAt ℝ n g (γ t)) (hn : n ≠ ω) :
    ContDiffAt ℝ n (nem g) γ :=
  (TendsCAt.nem (l := pure ()) (fun t => (h t).tendsCAt) hn).contDiffAt

/-- Constant paths. -/
def pathConstL (K : Type*) [TopologicalSpace K] : E →L[ℝ] C(K, E) where
  toFun := ContinuousMap.const K
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_const'

/-- Pair paths pointwise. -/
def pathProdL : C(K, E) × C(K, F) →L[ℝ] C(K, E × F) where
  toFun p := p.1.prodMk p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _
    ((continuous_fst.fst.eval continuous_snd).prodMk
      (continuous_fst.snd.eval continuous_snd))

omit [CompactSpace K] in
lemma pathConstL_apply (x : E) (t : K) : pathConstL K x t = x := rfl

lemma pathProdL_apply (p : C(K, E) × C(K, F)) (t : K) :
    pathProdL p t = (p.1 t, p.2 t) := rfl

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {r : ι → G × E → F} {r₀ : G × E → F} {x : G}

lemma TendsCAt.mkD (h : ∀ t, TendsCAt n l r r₀ (x, γ t)) (hn : n ≠ ω) :
    TendsCAt n l
      (fun i y => ContinuousMap.mkD (fun t => r i (y, γ t)) 0)
      (fun y => ContinuousMap.mkD (fun t => r₀ (y, γ t)) 0) x := by
  have hx := (tendsCAt_id (n := n) (l := l) (x := x)).clm (pathConstL K)
  have hγ := (hx.prodMk (tendsCAt_fixed (c := γ))).clm pathProdL
  exact hγ.andThen (.nem (fun t => h t) hn)

lemma contDiffAt_mkD (h : ∀ t, ContDiffAt ℝ n r₀ (x, γ t)) (hn : n ≠ ω) :
    ContDiffAt ℝ n (fun y => ContinuousMap.mkD (fun t => r₀ (y, γ t)) 0) x :=
  (TendsCAt.mkD (l := pure ()) (fun t => (h t).tendsCAt) hn).contDiffAt

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
