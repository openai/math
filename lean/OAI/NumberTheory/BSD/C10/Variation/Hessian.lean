module

public import OAI.NumberTheory.BSD.C10.Variation.GoodRank
public import OAI.NumberTheory.BSD.C11.B.Biform
public import OAI.NumberTheory.BSD.C10.Variation.SamplerExists
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp

public section
noncomputable section

open Filter Set Topology

namespace OAI.NumberTheory.BSD.C10

/-! ## Hessian sampler identities -/

namespace Sampler

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {μ : Sampler X}

theorem Derivable.abs_D_le {v : X} (hv : μ.Derivable v) {C : NNReal}
    {f : X → ℝ} {s : Set X}
    (hs : s ∈ 𝓝ˢ μ.supp) (hf : LipschitzOnWith C f s) :
    |μ.D v f| ≤ C * ‖v‖ := by
  have hc : ∀ᶠ z in 𝓝ˢ μ.supp, ContinuousAt f z := by
    refine mem_nhdsSet_iff_forall.2 fun z hz => ?_
    exact (eventually_eventually_nhds.2 (mem_nhdsSet_iff_forall.1 hs z hz)).mono
      fun _ hw => hf.continuousOn.continuousAt hw
  apply le_of_tendsto (hv.hasD.tendsto_near hc).abs
  filter_upwards [self_mem_nhdsWithin, (shift_mem v μ.compact (P := (· ∈ s)) hs).filter_mono
    nhdsWithin_le_nhds] with t ht ht'
  apply μ.abs_mean_le
  intro z hz
  have hp : 0 < t := ht
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, ← Real.dist_eq]
  simpa [dist_eq_norm, norm_smul, abs_of_pos hp, mul_comm t, mul_assoc] using
    hf.dist_le_mul _ (ht' z hz) z (mem_of_mem_nhds (mem_nhdsSet_iff_forall.1 hs z hz))

private theorem conv_hess {f : X → ℝ} {x y : X}
    (hx : μ.Derivable x) (hy : μ.Derivable y)
    (h : ∀ᶠ z in 𝓝ˢ (μ.conv μ).supp, ContDiffAt ℝ 1 f z) :
    (μ.conv μ).D y (fun z => fderiv ℝ f z x) =
      μ.D y (fun u => μ.D x fun v => f (u+v)) := by
  let g (z : X) := fderiv ℝ f z x
  have hg (z : X) (hz : ContDiffAt ℝ 1 f z) : ContinuousAt g z :=
    (hz.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hc : ContinuousOn g (μ.conv μ).supp :=
    fun _ hz => (hg _ (h.self_of_nhdsSet _ hz)).continuousWithinAt
  refine ((hy.hasD.conv_left μ).eq_on hc).trans ?_
  simp only [SFunc.push_apply, SFunc.prod_apply]
  refine (μ.bound_D y).congr fun u hu => ?_
  have he : ∀ᶠ v in 𝓝ˢ μ.supp, ContDiffAt ℝ 1 f (u+v) :=
    mem_nhdsSet_iff_forall.2 fun v hv =>
      (continuous_const.add continuous_id').tendsto v
        (mem_nhdsSet_iff_forall.1 h (u+v) ⟨(u,v), ⟨hu,hv⟩, rfl⟩)
  refine (hx.D_eq_mean ?_ ?_ ?_).symm
  · exact he.mono fun _ hv => hv.continuousAt.comp
      (f := fun v => u + v) (by fun_prop)
  · exact fun v hv => (hg _ (he.self_of_nhdsSet v hv)).comp
      (f := fun v => u + v) (by fun_prop)
  · filter_upwards [he] with v hv
    simpa only [g, HasLineDerivAt, add_assoc] using
      (hv.differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt x

/-- Symmetry of covariance sampler second derivatives. -/
theorem conv_hess_symm {f : X → ℝ} {x y : X}
    (hx : μ.Derivable x) (hy : μ.Derivable y)
    (h : ∀ᶠ z in 𝓝ˢ (μ.conv μ).supp, ContDiffAt ℝ 1 f z) :
    (μ.conv μ).D y (fun z => fderiv ℝ f z x) =
      (μ.conv μ).D x (fun z => fderiv ℝ f z y) := by
  have hc : ContinuousOn (fun p : X × X => f (p.1 + p.2)) (μ.supp ×ˢ μ.supp) :=
    fun p hp => ((h.self_of_nhdsSet _ ⟨p,hp,rfl⟩).continuousAt.comp
      (f := fun p : X × X => p.1 + p.2) (by fun_prop)).continuousWithinAt
  rw [conv_hess hx hy h, conv_hess hy hx h,
    (μ.bound_D y).swap (μ.bound_D x) μ.compact μ.compact (fun u v => f (u+v)) hc]
  exact (μ.D x).congr fun u => (μ.D y).congr fun v => congrArg f (add_comm ..)

end Sampler

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace SmoothCov

open QHerm Classical

/-! ## Samplers covariant for permutations -/

private theorem good_push {μ : Sampler (QHerm ι)} (h : ∀ Y, μ.Derivable Y)
    (e : κ ≃ ι) (Y : QHerm κ) :
    (μ.push _ (continuous_submatrix e)).Derivable Y :=
  (h (Y.submatrix e.symm)).push (continuous_submatrix e) fun X t => by
    rw [submatrix_add, submatrix_smul, submatrix_submatrix,
      show ⇑e.symm ∘ ⇑e = id from funext fun _ => e.symm_apply_apply _,
      submatrix_id]

private theorem exists_seed (n : ℕ) :
    ∃ μ : Sampler (QHerm (Fin n)), μ.supp ⊆ {Z | Z.PD} ∧ ∀ Y, μ.Derivable Y :=
  Sampler.exists_derivable (x := 1) pd_one.eventually

private def fromSeed (ι : Type*) [Fintype ι]
    (n : ℕ) (hn : Fintype.card ι = n) : Sampler (QHerm ι) :=
  letI : Nonempty (ι ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hn⟩
  Sampler.average fun e : ι ≃ Fin n =>
    (exists_seed n).choose.push _ (continuous_submatrix e)

private theorem push_fromSeed (n : ℕ) (hi : Fintype.card ι = n)
    (hk : Fintype.card κ = n) (e : κ ≃ ι) :
    (fromSeed ι n hi).push _ (continuous_submatrix e) = fromSeed κ n hk := by
  have : Nonempty (ι ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hi⟩
  have : Nonempty (κ ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hk⟩
  unfold fromSeed
  rw [Sampler.push_average]
  apply Sampler.average_equiv (Equiv.equivCongr e.symm (.refl _))
  intro f
  exact Sampler.push_comp _ _ _ _ fun _ => rfl

private def single (ι : Type*) [Fintype ι] : Sampler (QHerm ι) :=
  fromSeed ι (Fintype.card ι) rfl

private theorem single_pd : (single ι).supp ⊆ {Z | Z.PD} := by
  have : Nonempty (ι ≃ Fin (Fintype.card ι)) := ⟨Fintype.equivFin ι⟩
  unfold single fromSeed
  rw [Sampler.average_supp]
  refine iUnion_subset fun e => ?_
  rw [Sampler.push_supp]
  exact image_subset_iff.2 fun _ hX =>
    PD.submatrix ((exists_seed _).choose_spec.1 hX) e.injective

private theorem single_der (Y : QHerm ι) : (single ι).Derivable Y := by
  have : Nonempty (ι ≃ Fin (Fintype.card ι)) := ⟨Fintype.equivFin ι⟩
  exact Sampler.derivable_average fun e => good_push (exists_seed _).choose_spec.2 e Y

private theorem push_single (e : κ ≃ ι) :
    (single ι).push _ (continuous_submatrix e) = single κ := by
  have he (n : ℕ) (h : Fintype.card κ = n) : single κ = fromSeed κ n h := by
    subst n; rfl
  rw [he _ (Fintype.card_congr e)]
  exact push_fromSeed _ rfl _ e

/-- Sampler supported on the PD cone. Rescale by dilation. -/
def base (ι : Type*) [Fintype ι] : Sampler (QHerm ι) :=
  (single ι).conv (single ι)

theorem pd : (base ι).supp ⊆ {Z | Z.PD} := by
  rintro _ ⟨⟨X,Y⟩, ⟨hX,hY⟩, rfl⟩
  exact PD.add (single_pd hX) (single_pd hY)

theorem der (Y : QHerm ι) : (base ι).Derivable Y :=
  (single_der Y).conv_left _

private theorem push_base (e : κ ≃ ι) :
    (base ι).push _ (continuous_submatrix e) = base κ := by
  unfold base
  rw [Sampler.push_conv _ _ _ (fun _ _ => rfl), push_single]

local notation "ζ" => Sampler.dilate (base _)

private theorem push_dilate (e : κ ≃ ι) (t : ℝ) :
    (ζ t).push _ (continuous_submatrix e) = ζ t := by
  rw [← push_base e]
  refine Sampler.ext ?_ (fun _ => rfl)
  simp only [Sampler.push_supp, Sampler.dilate_supp, image_image, submatrix_smul]

/-- Common averaging-scale limit. -/
def limit : Filter ℝ := Ultrafilter.of (𝓝[>] (0:ℝ))

instance : NeBot limit :=
  inferInstanceAs (NeBot (Ultrafilter.of (𝓝[>] (0:ℝ)) : Filter ℝ))

theorem limit_le : limit ≤ 𝓝[>] 0 :=
  Ultrafilter.of_le _

theorem limit_le' : limit ≤ 𝓝 0 :=
  limit_le.trans nhdsWithin_le_nhds

theorem pos : ∀ᶠ t in limit, 0 < t :=
  limit_le self_mem_nhdsWithin

theorem eventually_near_pd {P : QHerm ι → Prop}
    (h : ∀ᶠ Z in 𝓝[{Z : QHerm ι | Z.PD}] 0, P Z) :
    ∀ᶠ t in limit, ∀ᶠ Z in 𝓝ˢ (ζ t).supp, P Z := by
  obtain ⟨s, hs, h0, h⟩ := mem_nhdsWithin.mp h
  filter_upwards [pos, limit_le' ((base ι).eventually_dilate_supp (hs.mem_nhds h0))]
    with t ht ht'
  refine mem_nhdsSet_iff_exists.2 ⟨_, hs.inter isOpen_pd, subset_inter ht' ?_, h⟩
  rintro _ ⟨X,hX,rfl⟩
  exact PD.smul (pd hX) ht

theorem eventually_near {P : QHerm ι → Prop} (h : ∀ᶠ Z in 𝓝 0, P Z) :
    ∀ᶠ t in limit, ∀ᶠ Z in 𝓝ˢ (ζ t).supp, P Z :=
  eventually_near_pd (h.filter_mono nhdsWithin_le_nhds)

/-! ## Averaged Hessian limits -/

private def hess (m : QHerm ι → ℝ) (X Y : QHerm ι) : ℝ :=
  limUnder limit fun t => (ζ t).D Y fun Z => fderiv ℝ m Z X

theorem tendsto_of_bounded {f : ℝ → ℝ} (b : ℝ)
    (h : ∀ᶠ t in limit, |f t| ≤ b) :
    Tendsto f limit (𝓝 (limUnder limit f)) := by
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := -b) (b := b)).ultrafilter_le_nhds'
    (Ultrafilter.map f (Ultrafilter.of (𝓝[>] (0:ℝ)))) (h.mono fun _ ht => abs_le.mp ht)
  change Tendsto f limit (𝓝 x) at hx
  rw [hx.limUnder_eq]
  exact hx

variable {m : QHerm ι → ℝ}

private theorem tendsto_hess (h : GoodRank m) (X Y : QHerm ι) :
    Tendsto (fun t => (ζ t).D Y fun Z => fderiv ℝ m Z X) limit (𝓝 (hess m X Y)) := by
  obtain ⟨C,s,hs,hC⟩ := h.lip X
  apply tendsto_of_bounded (C * ‖Y‖)
  filter_upwards [pos, eventually_near hs] with t ht hs'
  exact ((der Y).dilate ht.ne').abs_D_le hs' hC

private theorem hess_symm (h : GoodRank m) (X Y : QHerm ι) :
    hess m X Y = hess m Y X := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_hess h X Y) (tendsto_hess h Y X)
  filter_upwards [pos, eventually_near h.eventually_cd] with t ht hc
  have he : ζ t = ((single ι).dilate t).conv ((single ι).dilate t) :=
    Sampler.push_conv _ _ _ (smul_add t)
  rw [he] at hc ⊢
  exact Sampler.conv_hess_symm ((single_der X).dilate ht.ne') ((single_der Y).dilate ht.ne') hc

private theorem hess_add (h : GoodRank m) (X Z Y : QHerm ι) :
    hess m (X+Z) Y = hess m X Y + hess m Z Y := by
  apply tendsto_nhds_unique (tendsto_hess h (X+Z) Y)
  simpa only [map_add, SFunc.add] using (tendsto_hess h X Y).add (tendsto_hess h Z Y)

private theorem hess_smul (h : GoodRank m) (c : ℝ) (X Y : QHerm ι) :
    hess m (c • X) Y = c • hess m X Y := by
  apply tendsto_nhds_unique (tendsto_hess h (c • X) Y)
  simpa only [map_smul, smul_eq_mul, SFunc.const_mul] using (tendsto_hess h X Y).const_mul c

private def ofGood (h : GoodRank m) : Biform ι :=
  LinearMap.mk₂ ℝ (hess m)
    (hess_add h) (hess_smul h)
    (fun X Y Z => by rw [hess_symm h, hess_add h, hess_symm h X Y, hess_symm h X Z])
    (fun c X Y => by rw [hess_symm h, hess_smul h, hess_symm h X Y])

end SmoothCov

open SmoothCov

open Classical in
/-- One generalized Hessian at zero, coordinated across dimensions.
Zero fallback if not a `GoodRank` function. -/
def generalized (m : QHerm ι → ℝ) : Biform ι :=
  if h : GoodRank m then ofGood h else 0

variable {m n : QHerm ι → ℝ}

local notation "ζ" => Sampler.dilate (base _)

theorem SmoothCov.tendsto_generalized (h : GoodRank m) (X Y : QHerm ι) :
    Tendsto (fun t => (ζ t).D Y fun Z => fderiv ℝ m Z X) limit (𝓝 (generalized m X Y)) := by
  rw [generalized, dite_eq_left h]
  exact tendsto_hess h X Y

theorem generalized_symm (m : QHerm ι → ℝ) (X Y : QHerm ι) :
    generalized m X Y = generalized m Y X := by
  by_cases h : GoodRank m
  · rw [generalized, dite_eq_left h]
    exact hess_symm h X Y
  · simp only [generalized, dite_eq_right h, LinearMap.zero_apply]

theorem generalized_mixed (h : GoodRank m) {X Y : QHerm ι} {c : ℝ}
    (hm : Mixed m X Y c) : generalized m X Y = c := by
  obtain ⟨g,hg,rfl⟩ := hm
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_generalized h X Y)
    (((base ι).tendsto_dilate_mean hg.self_of_nhds.2).mono_left limit_le')
  filter_upwards [pos, eventually_near (h.eventually_cont_apply X), eventually_near hg]
    with t ht hc hd
  exact ((der Y).dilate ht.ne').D_eq_mean hc
    (fun _ hz => (hd.self_of_nhdsSet _ hz).2) (hd.mono fun _ hz => hz.1)

theorem generalized_const (c : ℝ) :
    generalized (fun _ : QHerm ι => c) = 0 :=
  LinearMap.ext fun _ => LinearMap.ext fun _ =>
    generalized_mixed (GoodRank.const c) (Mixed.const ..)

theorem generalized_add (h : GoodRank m) (k : GoodRank n) :
    generalized (fun Z => m Z + n Z) = generalized m + generalized n := by
  refine LinearMap.ext fun X => LinearMap.ext fun Y => ?_
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_generalized (h.add k) X Y)
    ((tendsto_generalized h X Y).add (tendsto_generalized k X Y))
  filter_upwards [eventually_near (h.fderiv_apply_add k X)] with t ht
  rw [← SFunc.add]
  exact ((ζ t).bound_D Y).congr ht.self_of_nhdsSet

theorem generalized_const_mul (h : GoodRank m) (c : ℝ) :
    generalized (fun Z => c * m Z) = c • generalized m := by
  refine LinearMap.ext fun X => LinearMap.ext fun Y => ?_
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_generalized (h.const_mul c) X Y)
    ((tendsto_generalized h X Y).const_mul c)
  filter_upwards [eventually_near (h.fderiv_apply_const_mul c X)] with t ht
  rw [← SFunc.const_mul]
  exact ((ζ t).bound_D Y).congr ht.self_of_nhdsSet

theorem generalized_sum {α : Type*} {s : Finset α} {m : α → QHerm ι → ℝ}
    (h : ∀ i ∈ s, GoodRank (m i)) :
    generalized (fun Z => ∑ i ∈ s, m i Z) = ∑ i ∈ s, generalized (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [generalized_const]
  | @insert i s hi ih =>
    have h' : ∀ j ∈ s, GoodRank (m j) := fun j hj => h j (by simp [hj])
    simp only [Finset.sum_insert hi, generalized_add (h i (by simp)) (GoodRank.sum h'), ih h']

theorem generalized_congr_pd (h : GoodRank m) (k : GoodRank n)
    (he : m =ᶠ[𝓝[{Z : QHerm ι | Z.PD}] 0] n) :
    generalized m = generalized n := by
  refine LinearMap.ext fun X => LinearMap.ext fun Y => ?_
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_generalized h X Y) (tendsto_generalized k X Y)
  filter_upwards [eventually_near_pd he] with t ht
  exact ((ζ t).bound_D Y).congr fun _ hz =>
    DFunLike.congr_fun (EventuallyEq.fderiv_eq (𝕜 := ℝ) (mem_nhdsSet_iff_forall.1 ht _ hz)) X

theorem generalized_congr (he : m =ᶠ[𝓝 0] n) :
    generalized m = generalized n := by
  by_cases h : GoodRank m
  · exact generalized_congr_pd h (h.congr he) (he.filter_mono nhdsWithin_le_nhds)
  · have k : ¬GoodRank n := fun k => h (k.congr he.symm)
    simp only [generalized, dite_eq_right h, dite_eq_right k]

private def restrictCLM (f : ι → κ) : QHerm κ →L[ℝ] QHerm ι where
  toFun Z := Z.submatrix f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := QHerm.continuous_submatrix f

theorem GoodRank.submatrix (h : GoodRank m) (f : ι → κ) :
    GoodRank (fun Z : QHerm κ => m (Z.submatrix f)) :=
  h.compCLM (restrictCLM f)

theorem Mixed.submatrix (f : ι → κ) {X Y : QHerm κ} {c : ℝ}
    (h : Mixed m (X.submatrix f) (Y.submatrix f) c) (hm : GoodRank m) :
    Mixed (fun Z : QHerm κ => m (Z.submatrix f)) X Y c :=
  Mixed.compCLM (restrictCLM f) h hm

/-- Equivariance under axis permutation. -/
theorem generalized_reindex (h : GoodRank m) (e : ι ≃ κ) :
    generalized (fun Z : QHerm κ => m (Z.submatrix e)) =
      Biform.liftSub e (generalized m) := by
  refine LinearMap.ext fun X => LinearMap.ext fun Y => ?_
  apply tendsto_nhds_unique_of_eventuallyEq
    (tendsto_generalized (h.submatrix e) X Y)
    (tendsto_generalized h (X.submatrix e) (Y.submatrix e))
  filter_upwards [pos,
      eventually_near (h.fderiv_apply_compCLM (restrictCLM e) X),
      eventually_near (h.eventually_cont_apply (X.submatrix e))]
    with t ht he hc
  have hd := ((der Y).dilate ht.ne').hasD.push
    (w := Y.submatrix e) (QHerm.continuous_submatrix e) (fun _ _ => rfl)
  rw [push_dilate] at hd
  refine Eq.trans ?_ (hd.eq_on (fun _ hz => (hc.self_of_nhdsSet _ hz).continuousWithinAt)).symm
  exact ((ζ t).bound_D Y).congr he.self_of_nhdsSet

end OAI.NumberTheory.BSD.C10
