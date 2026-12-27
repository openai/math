module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.FiniteBlocks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductCost


@[expose] public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det

open _root_.CategoryTheory CategoryTheory Filter BSD.P3.Vol BSD.Bound Ban
open scoped ENNReal Topology

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]
variable {A B C D' : Ban 𝕜 P}

/-! ## Joint bound for positive parts -/

private lemma toENNReal_sum {I : Type*} (u : I → EReal) (hu : ∀ i, 0 ≤ u i) (s : Finset I) :
    (∑ i ∈ s, u i).toENNReal = ∑ i ∈ s, (u i).toENNReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      EReal.toENNReal_add (hu i) (Finset.sum_nonneg (fun j _ => hu j)), ih]

private lemma sum_small {I : Type*} (s : Finset I) (u : I → ℝ≥0∞) :
    ∑ j, u ((Fintype.equivFin s).symm j) = ∑ i ∈ s, u i := by
  rw [Equiv.sum_comp (Fintype.equivFin s).symm (fun i : s => u i)]
  exact s.sum_attach u

theorem tsum_D_pos_le {I : Type*} {X : I → Ban 𝕜 P} {f : ∀ i, X i ⟶ X i}
    (hf : ∀ i, Pivot (f i)) {M : ℝ≥0∞}
    (h : ∀ s : ℝ, 0 ≤ s →
      ∑' i, ocost (f i - 𝟙 _) (-s) ≤ ENNReal.ofReal (Real.exp (s/4)) * M) :
    ∑' i, (D (f i)).toENNReal ≤ 1000 * M := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le (fun t => ?_)
  let s := t.filter fun i => 0 ≤ D (f i)
  let e := (Fintype.equivFin s).symm
  let g := fun j => f (e j)
  have ht : ∑ i ∈ s, (D (f i)).toENNReal = ∑ i ∈ t, (D (f i)).toENNReal := by
    refine Finset.sum_filter_of_ne (fun i _ hi => ?_)
    by_contra! hn
    exact hi (EReal.toENNReal_of_nonpos hn.le)
  have hpos (j) : 0 ≤ D (g j) := (Finset.mem_filter.mp (e j).property).2
  have hg (j) : Pivot (g j) := hf _
  rw [← ht, ← sum_small s]
  change ∑ j, (D (g j)).toENNReal ≤ _
  rw [← toENNReal_sum _ hpos, ← D_mapPi hg]
  refine (D_pos_le (pivot_mapPi hg)).trans (mul_le_mul_right ?_ _)
  refine massCost_le_iff.mpr (fun x hx => ?_)
  have eq : mapPi g - 𝟙 _ = mapPi (fun j => g j - 𝟙 _) := rfl
  rw [eq, ocost_mapPi, zero_add, sum_small s (fun i => ocost (f i - 𝟙 _) (-x))]
  exact (ENNReal.sum_le_tsum _).trans (h _ hx)

/-! ## Countable bounded products -/

section
variable {I : Type} [Countable I] {X : I → Ban 𝕜 P} {f : ∀ i, X i ⟶ X i}
    {F : bpi X ⟶ bpi X}

private lemma ocost_diag_sub_id (hdiag : ∀ i, F ≫ bπ X i = bπ X i ≫ f i) (t : ℝ) :
    ocost (F - 𝟙 _) t = ∑' i, ocost (f i - 𝟙 _) t :=
  ocost_diagonal _ _ (fun i => by simp [hdiag]) t

lemma pivot_bpi_iff (hdiag : ∀ i, F ≫ bπ X i = bπ X i ≫ f i) :
    Pivot F ↔ ∃ q : Growth, ∀ s : ℝ, 0 ≤ s →
      ∑' i, ocost (f i - 𝟙 _) (-s) ≤ ENNReal.ofReal (q s) := by
  simp only [Pivot, Nuclear, ocost_diag_sub_id hdiag]

lemma exists_pivot_bpi {q : Growth}
    (hq : ∀ s : ℝ, 0 ≤ s → ∑' i, ocost (f i - 𝟙 _) (-s) ≤ ENNReal.ofReal (q s)) :
    ∃ F : bpi X ⟶ bpi X, (∀ i, F ≫ bπ X i = bπ X i ≫ f i) ∧ Pivot F := by
  have h := (canMapPi_iff (fun i => f i - 𝟙 _)).mpr
    ⟨_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hq _ le_rfl)⟩
  let F := 𝟙 _ + bmapPi _ h
  have hd (i) : F ≫ bπ X i = bπ X i ≫ f i := by simp [F]
  exact ⟨F,hd,(pivot_bpi_iff hd).mpr ⟨_,hq⟩⟩

private def ax (f : ∀ i, X i ⟶ X i) (s : Finset I) : bpi X ⟶ bpi X :=
  ∑ i ∈ s, bπ X i ≫ (f i - 𝟙 _) ≫ bι X i

omit [P.Saturated] [Countable I] in
private lemma ax_π [DecidableEq I] (s : Finset I) (i : I) :
    ax f s ≫ bπ X i = if i ∈ s then bπ X i ≫ f i - bπ X i else 0 := by
  rw [ax, Preadditive.sum_comp]
  split
  · rw [Finset.sum_eq_single_of_mem i ‹_› (fun j _ h => by simp [h])]
    simp
  · exact Finset.sum_eq_zero fun j hj => by
      have h : j ≠ i := by rintro rfl; contradiction
      simp [h]

variable (hdiag : ∀ i, F ≫ bπ X i = bπ X i ≫ f i) (hF : Pivot F)
include hdiag hF

lemma Pivot.bpi_block (i : I) : Pivot (f i) := by
  obtain ⟨q,hq⟩ := (pivot_bpi_iff hdiag).mp hF
  exact ⟨q,fun s hs => (ENNReal.le_tsum i).trans (hq s hs)⟩

private lemma ax_nuc (s : Finset I) : Nuclear (ax f s) :=
  .sum fun i _ => ((hF.bpi_block hdiag i).nuclear.comp _).precomp _

private lemma D_ax (s : Finset I) :
    D (𝟙 _ + ax f s) = ∑ i ∈ s, D (f i) := by
  rw [ax,D_id_add_sum _ _ (fun i => ((hF.bpi_block hdiag i).nuclear.comp _).precomp _)
    (fun i j h => by simp [h])]
  exact Finset.sum_congr rfl fun i _ => D_extend (bι_bπ_self X i) (by simp) (by simp) _

private lemma ax_split (s : Finset I) :
    D F = D (𝟙 _ + ax f s) + D (𝟙 _ + (F - (𝟙 _ + ax f s))) := by
  classical
  rw [← D_id_add_two (ax_nuc hdiag hF s) (hF.sub ((pivot_id_add _).mpr (ax_nuc hdiag hF s)))]
  · congr 1; abel
  · apply bpi_ext
    intro i
    by_cases h : i ∈ s <;> simp [ax_π,h,hdiag]
    rw [← Category.assoc,ax_π,_root_.ite_eq_right h,Limits.zero_comp]
  · apply bpi_ext
    intro i
    by_cases h : i ∈ s <;> simp [ax_π,h,hdiag]
    rw [← Category.assoc F,hdiag, ← Category.assoc (ax f s),ax_π,_root_.ite_eq_left h]
    simp

omit hF in
private lemma ax_tail_cost [DecidableEq I] (s : Finset I) (t : ℝ) :
    ocost (F - (𝟙 _ + ax f s)) t = ∑' i, if i ∈ s then 0 else ocost (f i - 𝟙 _) t := by
  rw [ocost_diagonal (fun i => if i ∈ s then 0 else f i - 𝟙 _)]
  · exact tsum_congr fun i => by split <;> simp
  · intro i
    by_cases h : i ∈ s <;> simp [ax_π,hdiag,h]

private lemma ax_tendsto :
    Tendsto (fun s => massCost (F - (𝟙 _ + ax f s)) 0) atTop (𝓝 0) := by
  classical
  refine tendsto_massCost_zero ?_ ?_
  · obtain ⟨q,hq⟩ := (pivot_bpi_iff hdiag).mp hF
    refine ⟨q,Eventually.of_forall (fun s t ht => ?_)⟩
    rw [ax_tail_cost hdiag]
    refine le_trans (ENNReal.tsum_le_tsum ?_) (hq t ht)
    intro i; split <;> simp
  · intro t
    simp_rw [ax_tail_cost hdiag]
    have ht := hF.nuclear.ocost_ne_top t
    rw [ocost_diag_sub_id hdiag] at ht
    refine tendsto_tsum_zero ?_ ht ?_
    · intro i
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_finset_mem_atTop i] with s h using (_root_.ite_eq_left h).symm
    · exact Eventually.of_forall fun s i => by split <;> simp

/-- Bounded product formula, in the sense of an unordered sum of extended reals
(including the case of divergence to minus infinity). -/
theorem hasSum_D_bpi : HasSum (fun i => D (f i)) (D F) := by
  have hp (s) : Pivot (𝟙 _ + ax f s) := (pivot_id_add _).mpr (ax_nuc hdiag hF s)
  have ht := ax_tendsto hdiag hF
  change Tendsto _ atTop (𝓝 (D F))
  simp_rw [← D_ax hdiag hF]
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b,hab,hb⟩ := EReal.exists_between_coe_real ha
    let c (s) := (massCost (F - (𝟙 _ + ax f s)) 0).toReal
    have hc : Tendsto c atTop (𝓝 0) := by
      simpa [Function.comp_def,c] using (ENNReal.tendsto_toReal (by simp)).comp ht
    have hu : Tendsto (fun s => ((b + 1000*c s : ℝ) : EReal)) atTop (𝓝 ↑b) := by
      rw [EReal.tendsto_coe]
      simpa using (hc.const_mul 1000).const_add b
    filter_upwards [hu.eventually (gt_mem_nhds hb)] with s hs
    refine hab.trans (lt_of_not_ge fun H => hs.not_ge ?_)
    rw [EReal.coe_add, ax_split hdiag hF s]
    refine add_le_add H ?_
    simpa only [add_sub_cancel_left] using D_le ((pivot_id_add _).mpr (hF.sub (hp s)))
  · intro a ha
    refine D_usc hF (Eventually.of_forall hp) ?_ ha
    refine ht.congr' (Eventually.of_forall fun s => ?_)
    beta_reduce
    rw [← neg_sub F, massCost_neg]

theorem D_bpi (hn : ∀ i, D (f i) ≠ ⊥) (hs : Summable (fun i => (D (f i)).toReal)) :
    D F = ((∑' i, (D (f i)).toReal : ℝ) : EReal) := by
  refine tendsto_nhds_unique (hasSum_D_bpi hdiag hF) ?_
  have hi (i) := (D_ne_bot_iff _).mp (hn i)
  exact (EReal.tendsto_coe.mpr hs.hasSum).congr' (Eventually.of_forall fun s =>
    (D_sum_real _ (fun i _ => hi i)).symm)

end

/-! ## Filling cost and interval cost on finite products -/

omit [P.Saturated]
open Probe Probe.RAb

variable {I : Type} [Fintype I] {X Y Z : I → Ban 𝕜 P}

omit [Fintype I] in
private lemma pi_inf_pi {X : I → P.RAb} (A B : ∀ i, (X i).Part) :
    Part.pi A ⊓ Part.pi B = Part.pi (fun i => A i ⊓ B i) := by
  ext; simp [forall_and]

theorem alpha_mapPi (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) (a b : ℝ) :
    alpha (mapPi f) (mapPi g) a b = ∑ i, alpha (f i) (g i) a b := by
  simp only [alpha, pi_ball_eq, mapPi_hom, Part.preimage_piMap, Part.image_piMap]
  erw [pi_inf_pi, Part.pi_add_pi, h_pi_finite]

theorem fill_mapPi (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) (a : ℝ) :
    fill (mapPi f) (mapPi g) a = ∑ i, fill (f i) (g i) a := by
  have hb : (⊥ : (Ban.pi Z).obj.Part) = Part.pi (fun i => (⊥ : (Z i).obj.Part)) :=
    Part.pi_bot.symm
  simp only [fill, pi_ball_eq, mapPi_hom, hb, Part.preimage_piMap, Part.image_piMap]
  erw [pi_inf_pi, h_pi_finite]

theorem liftCost_mapPi (f : ∀ i, X i ⟶ Y i) (a : ℝ) :
    liftCost (mapPi f) a = ∑ i, liftCost (f i) a :=
  fill_mapPi f (fun i => (0 : Y i ⟶ Y i)) a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det
