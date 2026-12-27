module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Proof.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GInv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Metric


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits Filter Topology Count
open scoped ENNReal

namespace CountCat.Proof

open BSD.SharedCat

variable {σ : Scale} {X Y : CountCat σ}

private theorem weight_iso (e : X ≅ Y) : X.weight = Y.weight :=
  le_antisymm (weight_mono_retract _ _ e.hom_inv_id)
    (weight_mono_retract _ _ e.inv_hom_id)

private theorem split_mono (u : X ⟶ Y) [Mono u] : IsSplitMono u :=
  HasGInv.isSplitMono (split u)

private def rawLen (σ : Scale) : Len (CountCat σ) ℝ where
  toFun X := X.weight.toReal
  zero' h := by rw [zero_weight.mp h, ENNReal.toReal_zero]
  nonneg' _ := ENNReal.toReal_nonneg
  iso' e := by rw [weight_iso e]
  exact' {S} h := by
    have := h.mono_f
    have := split_mono S.f
    let s := ShortComplex.Splitting.ofExactOfRetraction S h.exact
      (retraction S.f) (by simp) h.epi_g
    let e : S.X₂ ≅ S.X₁.prod S.X₃ :=
      s.isoBinaryBiproduct ≪≫ (biprod.uniqueUpToIso _ _ (prodBiconeIsBilimit ..)).symm
    rw [weight_iso e,weight_prod]
    exact ENNReal.toReal_add S.X₁.bounded S.X₃.bounded

@[instance_reducible]
private def length (σ : Scale) : Length (CountCat σ) :=
  .ofLen (rawLen σ) (by
    intro X h
    exact zero_weight.mpr ((ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right X.bounded))

attribute [local instance] length

private theorem len_weight (X : CountCat σ) : len X = X.weight.toReal := rfl

private theorem rk_mass (u : X ⟶ Y) : rk u = (mass u).toReal := by
  obtain ⟨Z,a,b,rfl,_,_⟩ := factor u
  rw [rk_epi_comp,(rk_eq_len_source_iff _).mpr inferInstance,len_weight]
  congr 1
  apply le_antisymm
  · calc
      Z.weight = mass (section_ a ≫ (a ≫ b) ≫ retraction b) := by simp [mass_id]
      _ ≤ _ := (mass_pre_le ..).trans (mass_post_le ..)
  · exact (mass_post_le ..).trans (mass_le_target _)

open scoped RankMetric

section Diagonal

private def eps (n : ℕ) : ℝ := (1 / 2) ^ n
private theorem eps_pos n : 0 < eps n := by unfold eps; positivity
private theorem eps_lim : Tendsto eps atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem diagonal (σ : Scale) (P : ℕ → ℕ → Prop)
    (h : ∀ i, ∀ᶠ n in σ.f, P i n) :
    ∃ d : ℕ → ℕ, Tendsto d σ.f atTop ∧ ∀ᶠ n in σ.f, P (d n) n := by
  classical
  let d n := Nat.findGreatest (fun i => P i n) (σ.k n)
  refine ⟨d,tendsto_atTop.2 (fun i => ?_),?_⟩
  · filter_upwards [σ.k_top.eventually (eventually_ge_atTop i),h i] with n hle hn
    exact Nat.le_findGreatest hle hn
  · filter_upwards [h 0] with n hn
    exact Nat.findGreatest_spec (P:=fun i => P i n) (Nat.zero_le _) hn

private def radius (σ : Scale) (n : ℕ) {A B : Type} (f : A → B) : ℝ :=
  Real.log (Set.range f).ncard / σ.s n

private theorem edge {u v : X ⟶ Y} {f g} (hf : Rep u f) (hg : Rep v g) :
    Tendsto (fun n => radius σ n (f n - g n)) σ.f (𝓝 (dist u v)) := by
  have he := mass_rep (hf.sub hg)
  rw [dist_eq_rk,rk_mass,he]
  exact tendsto_rate_real (he.symm.trans_ne (charge_ne_top _))

/-- Diagonalize a fast Cauchy sequence of arrows. -/
private theorem hom_complete (X Y : CountCat σ) : CompleteSpace (X ⟶ Y) := by
  apply Metric.complete_of_convergent_controlled_sequences eps eps_pos
  intro u hu
  choose f hf using fun i => exists_rep (u i)
  let P i n :=
    ‖radius σ n (defect (f i n))‖ < eps i ∧
      ∀ j ∈ Set.Iic i, radius σ n (f j n - f i n) < eps j
  have h (i) : ∀ᶠ n in σ.f, P i n := by
    apply Eventually.and
    · have he : cost σ (fun n => defect (f i n)) = 0 := (hf i).almostAdd
      have ht : Tendsto (fun n => radius σ n (defect (f i n))) σ.f (𝓝 0) := by
        rw [← ENNReal.toReal_zero, ← he]
        exact tendsto_rate_real (he.trans_ne ENNReal.zero_ne_top)
      exact ht.norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact eps_pos i))
    · apply (eventually_all_finite (Set.finite_Iic i)).mpr
      exact fun j hj => (edge (hf j) (hf i)).eventually (gt_mem_nhds (hu _ _ _ le_rfl hj))
  obtain ⟨d,hd,hP⟩ := diagonal σ P h
  let g n := f (d n) n
  have ha : AlmostAdd σ g := by
    have ht : Tendsto (fun n => radius σ n (defect (g n))) σ.f (𝓝 0) :=
      squeeze_zero_norm' (hP.mono fun _ hn => hn.1.le) (eps_lim.comp hd)
    exact (rate_of_tendsto ht).trans ENNReal.ofReal_zero
  obtain ⟨v,hv⟩ := almostAdd_iff.mp ha
  refine ⟨v,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) ?_ eps_lim)⟩
  intro i
  apply le_of_tendsto (edge (hf i) hv)
  filter_upwards [hP,hd.eventually (eventually_ge_atTop i)] with n hn hi
  exact (hn.2 i hi).le

end Diagonal

section Projectors

private theorem projector (S : Subobject X) :
    ∃ p : X ⟶ X, p ≫ p = p ∧ imageSubobject p = S := by
  have := split_mono S.arrow
  refine ⟨retraction S.arrow ≫ S.arrow, by simp, ?_⟩
  rw [Subobject.image_comp, Subobject.image_eq_top_iff.mpr inferInstance,
    Subobject.push_top,Subobject.image_arrow]

private abbrev im (f : X ⟶ X) := imageSubobject f

private theorem complete (X : CountCat σ) : CompleteSpace (Subobject X) := by
  apply Metric.complete_of_convergent_controlled_sequences eps eps_pos
  intro u hu
  choose q hq hqu using fun n => projector (u n)
  let p : ℕ → (X ⟶ X) := Nat.rec (q 0) (fun n p => adjustProj p (q (n+1)))
  have hp (n) : p n ≫ p n = p n := by
    cases n
    · exact hq _
    · exact adjustProj_idem _ (hq _)
  have hpu (n : ℕ) : im (p n) = u n := by
    cases n
    · exact hqu _
    · exact (image_adjustProj _ (hq _)).trans (hqu _)
  unfold im at hpu
  have hc : CauchySeq p := by
    apply cauchySeq_of_le_geometric_two (C:=2)
    intro n
    rw [dist_eq_rk]
    apply (rk_sub_adjustProj (hp n) (hq (n+1))).trans
    rw [hpu,hqu]
    simpa [eps,div_pow] using (hu n n _ le_rfl (Nat.le_succ _)).le
  have := hom_complete X X
  obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨_, ((RankMetric.continuous_imageSubobject.tendsto r).comp hr).congr hpu⟩

end Projectors

theorem length_laws (σ : Scale) :
    ∃ _l : Length (CountCat σ), Length.Complete (CountCat σ) ∧
    ∀ X : CountCat σ, len X = X.weight.toReal :=
  ⟨length σ, .of_completeSpace complete, len_weight⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Proof
