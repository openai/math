module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Frost
public import OAI.AlgebraicGeometry.Langlands.Stability.StabilityAPI
import OAI.AlgebraicGeometry.Langlands.Stability.Laurent
import OAI.AlgebraicGeometry.Langlands.Polybox.LaurentApprox
import OAI.AlgebraicGeometry.Langlands.WeierstrassDomain

/-!
# Circles of independent radii
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]


open Stability

variable {ι : Type} [Fintype ι]

section
variable {F : Type} [NormedField F] [NormedAlgebra K F] [IsUltrametricDist F] {x y : ι → F}

lemma chart_congr (h : ValueChart K x) (he : ∀ i, ‖y i‖ = ‖x i‖) : ValueChart K y := by
  have hi : Independent K y :=
    ⟨fun i => norm_ne_zero_iff.mp (he i ▸ norm_ne_zero_iff.mpr (h.1.1 i)),
      fun c n hc => h.1.2 c n (by simpa [he] using hc)⟩
  refine h.up ?_ h.sameRes hi (fun z => ?_)
  · exact ⟨LinearMap.id, rfl, fun _ => le_rfl⟩
  · obtain ⟨n,hn⟩ := h.weight z
    exact ⟨n,hn.trans (wt_congr K (by simp [norm_zmon,he]))⟩

lemma chart_ice [DecidableEq ι] (h : ValueChart K x) (p : ℕ) : Ice p x := by
  intro a ha
  let E := ι → Fin p
  let d (n : E) : ι → ℤ := fun i => (n i).val
  let t (n : E) := a n ^ p * cube x n
  have eq (n : E) : zmon x (d n) = cube x n := by simp [cube,d,zmon]
  choose g hg using fun n => h.weight (a n)
  have aux n (hn : 0 < ‖t n‖) : wt K (t n) = wt K (zmon x (d n + p • g n)) := by
    obtain ⟨hne,hne'⟩ := mul_ne_zero_iff.mp (norm_pos_iff.mp hn)
    have hh : zmon x (p • g n) = zmon x (g n) ^ p := by
      simp only [zmon,Pi.smul_apply,nsmul_eq_mul,←Finset.prod_pow]
      exact Finset.prod_congr rfl fun _ _ => by rw [mul_comm,zpow_mul,zpow_natCast]
    unfold t
    rw [wt_mul K hne hne', wt_pow, hg, zmon_add _ h.1.1, eq,
      wt_mul K hne' (zmon_ne _ h.1.1 _), hh,wt_pow,add_comm]
  funext n
  by_contra hn
  have hp : 0 < ‖t n‖ := norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ hn)
    (by rw [← eq]; exact zmon_ne _ h.1.1 _))
  have tie i (_ : i ∈ Finset.univ) j (_ : j ∈ Finset.univ)
      (e : ‖t i‖ = ‖t j‖) (hi : 0 < ‖t i‖) : i = j := by
    have hh := h.1.inj (((aux i hi).symm.trans (wt_congr _ e)).trans (aux j (e ▸ hi)))
    funext k
    have he : ((i k).val : ℤ) + p * g i k = (j k).val + p * g j k := by
      simpa [d] using congrFun hh k
    apply Fin.ext
    replace he := congrArg (· % (p : ℤ)) he
    rwa [Int.add_mul_emod_self_left,Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega), Int.ofNat_inj] at he
  obtain ⟨k,-,-,hk⟩ := exists_lead tie (Finset.mem_univ n) hp
  rw [ha,sub_zero] at hk
  exact lt_irrefl _ hk

end

variable {P : Polybox K ι} {x y : Berk P.A}

open MvPolynomial

section
variable {F L : Type} [NormedField F] [NormedAlgebra K F] [IsUltrametricDist F]
  [NormedField L] [NormedAlgebra K L] [IsUltrametricDist L]

private def expZ (m : ι →₀ ℕ) : ι → ℤ := fun i => m i

private lemma expand (x : ι → F) (p : MvPolynomial ι K) :
    aeval x p = ∑ m ∈ p.support, p.coeff m • zmon x (expZ m) := by
  simp [eval₂_eq,Algebra.smul_def,aeval_eq_eval₂Hom,zmon,expZ]
  refine Finset.sum_congr rfl fun d _ => congrArg (_ * ·)
    (Finset.prod_subset (Finset.subset_univ _) ?_)
  simp +contextual

private lemma cmp {x : ι → F} (hi : Independent K x) {y : ι → L}
    (he : ∀ i, ‖x i‖ = ‖y i‖) (p : MvPolynomial ι K) :
    ‖aeval y p‖ ≤ ‖aeval x p‖ := by
  rw [expand,expand]
  refine nsum_le (norm_nonneg _) fun m hm => ?_
  rw [show ‖p.coeff m • zmon y (expZ m)‖ = ‖p.coeff m • zmon x (expZ m)‖ by
    simp [norm_smul,norm_zmon,he]]
  refine wt_sum_bound (x := fun m => zmon x (expZ m)) (fun _ _ h => ?_) _ hm
  ext i
  exact Int.ofNat_inj.mp (congrFun (hi.inj h) i)

end

variable (K) in
def WildRadii (r : ι → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ ∀ (c : K) (m : ι → ℤ), ∏ i, r i ^ m i = ‖c‖ → m = 0

variable {r : ι → ℝ}

lemma wild_iff : WildRadii K (x ∘ P.X) ↔ Independent K (x.val K ∘ P.X) := by
  simp [WildRadii,Independent, ←norm_pos_iff]

lemma WildRadii.unique (hr : WildRadii K r) (hx : x ∘ P.X = r) (hy : y ∘ P.X = r) : x = y := by
  have he (p : MvPolynomial ι K) : ‖x.val K (aeval P.X p)‖ = ‖y.val K (aeval P.X p)‖ := by
    have eq (i) : ‖(x.val K ∘ P.X) i‖ = ‖(y.val K ∘ P.X) i‖ := by
      simpa using congrFun (hx.trans hy.symm) i
    rw [← AlgHom.comp_apply,comp_aeval,← AlgHom.comp_apply,comp_aeval]
    exact le_antisymm
      (cmp (wild_iff.mp (hy.symm ▸ hr)) (fun i => (eq i).symm) p)
      (cmp (wild_iff.mp (hx.symm ▸ hr)) eq p)

  ext a
  rw [← Berk.norm_val K,← Berk.norm_val K y]
  refine closure_minimal ?_
    (isClosed_eq (x.continuous_val K).norm (y.continuous_val K).norm) (P.dense_laurent a)
  rintro b ⟨d,p,h,hp⟩
  change ‖x.val K b‖ = ‖y.val K b‖
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr (h.map (x.val K)).ne_zero)
  rw [← norm_mul,← map_mul,hp,he,← hp,map_mul,norm_mul]
  rw [show ‖x.val K (P.mon d)‖ = _ from he _]
  rfl

open IntermediateField

lemma wild_chart (hr : WildRadii K (x ∘ P.X)) : ValueChart K (x.val K ∘ P.X) := by
  refine ValueChart.of_dense (wild_iff.mp hr) ?_
  let F := adjoin K (Set.range (x.val K ∘ P.X))
  let L := F.toSubfield.topologicalClosure
  have hl := F.toSubfield.isClosed_topologicalClosure
  have h (p : MvPolynomial ι K) : x.val K (aeval P.X p) ∈ L := by
    rw [← AlgHom.comp_apply,comp_aeval]
    have le : (aeval (x.val K ∘ P.X)).range ≤ F.toSubalgebra := by
      rw [aeval_range]
      exact Algebra.adjoin_le (subset_adjoin ..)
    exact F.toSubfield.le_topologicalClosure (le ⟨p,rfl⟩)
  have h' (a : P.A) : x.val K a ∈ L := by
    refine closure_minimal ?_ (hl.preimage (x.continuous_val K)) (P.dense_laurent a)
    rintro b ⟨d,p,hu,hp⟩
    change x.val K b ∈ L
    rw [show x.val K b = x.val K (aeval P.X p) / x.val K (P.mon d) by
      rw [← hp,map_mul,mul_div_cancel_left₀ _ (hu.map (x.val K)).ne_zero]]
    exact L.div_mem (h p) (h _)
  intro z
  change z ∈ L
  refine closure_minimal ?_ hl (x.dense_frac K z)
  rintro _ ⟨a,b,-,rfl⟩
  exact L.div_mem (h' a) (h' b)

open Set Filter

def Inside (P : Polybox K ι) (r : ι → ℝ) : Prop :=
  (∀ i, P.lower i ≠ 0) ∧ {s | P.Allows s} ∈ nhds r

variable (K) in
lemma inside (hr : ∀ i, 0 < r i) {S} (hs : S ∈ nhds r) :
    ∃ P : Polybox K ι, Inside P r ∧ {s | P.Allows s} ⊆ S := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp hs
  choose l hl hl' using fun i => exists_between_norm K (le_max_left 0 (r i - ε))
    (max_lt (hr i) (sub_lt_self _ hε))
  choose u hu hu' using fun i => exists_between_norm K (hr i).le
    (lt_add_of_pos_right _ hε)
  refine ⟨⟨l,u,fun i => norm_pos_iff.mp ((hr i).trans (hu i)),
    fun i => (hl' i).le.trans (hu i).le⟩,
    ⟨fun i => norm_pos_iff.mp (max_lt_iff.mp (hl i)).1, ?_⟩, ?_⟩
  · change ∀ᶠ s in nhds r, ∀ i, ‖l i‖ ≤ s i ∧ s i ≤ ‖u i‖
    exact eventually_all.mpr fun i => (continuous_apply i).continuousAt
      (Icc_mem_nhds (hl' i) (hu i))
  · intro s hs
    apply h
    rw [Metric.mem_ball,dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq,abs_sub_lt_iff]
    have : ‖l i‖ ≤ s i ∧ s i ≤ ‖u i‖ := hs i
    constructor <;> linarith [(max_lt_iff.mp (hl i)).2,hu' i]

lemma surround {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} (hf : Continuous f) {y : Y} {S : Set X}
    (h : ∀ x, f x = y → S ∈ nhds x) :
    ∃ U ∈ nhds y, f ⁻¹' U ⊆ S := by
  refine ⟨_,(hf.isClosedMap _ (isOpen_interior (s := S)).isClosed_compl).isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro ⟨x,hx,he⟩
    exact hx (mem_interior_iff_mem_nhds.mpr (h x he))
  · intro x hx
    apply interior_subset
    by_contra hn
    exact hx ⟨x,hn,rfl⟩

lemma shrink_wild (hr : WildRadii K (x ∘ P.X)) (hP : {s | P.Allows s} ∈ nhds (x ∘ P.X))
    {S} (hs : S ∈ nhds x) :
    ∃ (Q : Polybox K ι) (f : P.A →ₐ[K] Q.A) (U : Set (Berk P.A)),
      Inside Q (x ∘ P.X) ∧ (∀ i, f (P.X i) = Q.X i) ∧ U ∈ nhds x ∧ U ⊆ S ∧ IsDom U f := by
  have hc : Continuous (fun z : Berk P.A => z ∘ P.X) :=
    continuous_pi fun _ => Berk.continuous_eval _
  obtain ⟨V,hv,h⟩ := surround (y := x ∘ P.X) (S := S) hc (fun z hz => by
    rwa [hr.unique hz (show x ∘ P.X = _ from rfl)])
  obtain ⟨Q,hQ,hq⟩ := inside K hr.1 (inter_mem hv hP)
  obtain ⟨f,hf⟩ := P.exists_hom (x := Q.X) (fun z => (hq (Q.allows z)).2)
  exact ⟨Q,f,_,hQ,hf,hc.continuousAt hQ.2,fun z hz => h (hq hz).1,P.isDom Q f hf⟩

end OAI.AlgebraicGeometry.Langlands.Affinoid
