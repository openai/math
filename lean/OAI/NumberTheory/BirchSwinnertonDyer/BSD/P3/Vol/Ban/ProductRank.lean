module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductCost


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


namespace Ban

variable [P.Saturated]

/-! ## Binary products -/

section

variable {A B C D : Ban 𝕜 P}

theorem rk_prodMap (f : A ⟶ C) (g : B ⟶ D) :
    rk (prodMap f g) = rk f + rk g := by
  refine tendsto_nhds_unique (ocost_limit _) ?_
  simpa only [ocost_prodMap, ENNReal.add_div] using (ocost_limit f).add (ocost_limit g)

theorem rank_prod (A B : Ban 𝕜 P) : (A.prod B).rank = A.rank + B.rank := by
  simpa using rk_prodMap (𝟙 A) (𝟙 B)

@[simp] theorem finite_prod_iff : (A.prod B).Finite ↔ A.Finite ∧ B.Finite := by
  simp [finite_iff, rank_prod]

theorem Finite.prod (hA : A.Finite) (hB : B.Finite) : (A.prod B).Finite :=
  finite_prod_iff.mpr ⟨hA, hB⟩

theorem dim_prod (hA : A.Finite) (hB : B.Finite) :
    (A.prod B).dim = A.dim + B.dim := by
  rw [← toReal_rank, rank_prod, ENNReal.toReal_add hA.rank_ne_top hB.rank_ne_top,
      toReal_rank, toReal_rank]

omit [P.Saturated] in
theorem range_add_le (f g : A ⟶ B) : range (f+g) ≤ range f ⊔ range g := by
  rw [range_le_iff, Space.part_sup]
  intro U x
  apply B.gauge.le_cl
  exact Part.mem_add (mem_range _ _) (mem_range _ _)

theorem ker_lift (f : A ⟶ B) (g : A ⟶ C) :
    ker (lift f g) = ker f ⊓ ker g := by
  apply Space.ext
  apply Subobject.part_injective
  change (ker _).part = (ker f ⊓ ker g).part
  rw [Space.part_inf]
  ext U x
  simp
  exact Prod.ext_iff

theorem range_comp_le (f : A ⟶ B) (g : B ⟶ C) : range (f ≫ g) ≤ range g := by
  rw [range_comp]
  exact Space.push_le_range ..

theorem range_desc (f : A ⟶ C) (g : B ⟶ C) :
    range (desc f g) = range f ⊔ range g := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · exact (range_add_le _ _).trans (sup_le_sup (range_comp_le ..) (range_comp_le ..))
  · simpa using range_comp_le (inl A B) (desc f g)
  · simpa using range_comp_le (inr A B) (desc f g)

theorem Space.rank_sup_le (S T : A.Space) : (S ⊔ T).rank ≤ S.rank + T.rank := by
  simpa [rk, range_desc, rank_prod] using rk_le_source (desc S.ι T.ι)

@[simp] theorem Space.finite_sup (S T : A.Space) :
    (S ⊔ T).Finite ↔ S.Finite ∧ T.Finite := by
  refine ⟨fun h => ⟨finite_mono le_sup_left h, finite_mono le_sup_right h⟩, ?_⟩
  simp only [finite_iff]
  exact fun h => ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr h) (S.rank_sup_le T)

theorem rk_desc_le (f : A ⟶ C) (g : B ⟶ C) : rk (desc f g) ≤ rk f + rk g := by
  simpa [rk, range_desc] using (range f).rank_sup_le (range g)

theorem rk_lift_le (f : A ⟶ B) (g : A ⟶ C) : rk (lift f g) ≤ rk f + rk g :=
  le_of_tendsto_of_tendsto' (ocost_limit _) ((ocost_limit f).add (ocost_limit g)) fun t => by
    rw [← ENNReal.add_div]; exact ENNReal.div_le_div_right (ocost_lift_le ..) _

theorem range_comp_eq_of_dense (f : A ⟶ B) (g : B ⟶ C) (h : range f = ⊤) :
    range (f ≫ g) = range g := by rw [range_comp, h, Space.push_top]

end

variable {I : Type} {X Y : I → Ban 𝕜 P} {A B : Ban 𝕜 P}

/-! ## Arbitrary joins -/

namespace Space
variable {J : Type*}

theorem rank_finset_sup_le (S : J → A.Space) (s : Finset J) :
    (s.sup S).rank ≤ ∑ i ∈ s, (S i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (rank_sup_le ..).trans (add_le_add le_rfl ih)

theorem rank_iSup_le (S : J → A.Space) : (⨆ i, S i).rank ≤ ∑' i, (S i).rank := by
  have e : (⨆ s : Finset J, s.sup S) = ⨆ i, S i := by
    refine le_antisymm (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup _ i)
      (iSup_le fun i => ?_)
    simpa using le_iSup (fun s : Finset J => s.sup S) {i}
  rw [← e, rank_iSup, ENNReal.tsum_eq_iSup_sum]
  · exact iSup_mono fun s => rank_finset_sup_le S s
  · exact (show Monotone (fun s : Finset J => s.sup S) from
      fun _ _ h => Finset.sup_mono h).directed_le

end Space

/-! ## Joint families and diagonal maps -/

theorem rank_joint_le [Countable I] (f : ∀ i, A ⟶ X i)
    (hb : ∀ r, A.ball r = ⨅ i, ((X i).ball r).preimage (f i).hom) :
    A.rank ≤ ∑' i, rk (f i) := by
  have hf (i : I) : ocost (f i) 0 = 0 := by
    rw [ocost_eq_zero_iff, Part.image_le_iff_le_preimage, Real.exp_zero, hb]
    exact iInf_le _ i
  refine slope_le (a := 1) ENNReal.zero_ne_top (.of_forall fun t => ?_)
  have g := h_ball_lower A zero_lt_one (Real.exp_pos (-t))
  simp only [one_div, Real.log_inv, Real.log_exp, neg_neg] at g
  conv_rhs at g => rw [hb (Real.exp (-t))]
  refine g.trans ((h_iInf_le ..).trans ?_)
  rw [zero_add, ← ENNReal.tsum_mul_right, add_comm t]
  exact ENNReal.tsum_le_tsum fun i => by
    rw [← ocost_preimage]
    simpa [hf] using ocost_shrink (f i) (-t) t

theorem rk_joint_le [Countable I] (f : A ⟶ B) (g : ∀ i, B ⟶ X i)
    (hb : ∀ r, B.ball r = ⨅ i, ((X i).ball r).preimage (g i).hom) :
    rk f ≤ ∑' i, rk (f ≫ g i) := by
  refine (rank_joint_le (fun i => (range f).ι ≫ g i) ?_).trans ?_
  · intro r
    rw [Space.obj_ball, hb, Part.preimage_iInf]; rfl
  · refine ENNReal.tsum_le_tsum fun i => ?_
    simp only [rk, range_comp, Space.range_ι]
    exact le_rfl

private theorem tsum_rk_le (f : ∀ i, X i ⟶ Y i) (F : A ⟶ B)
    (diag : ∀ t, ocost F t = ∑' i, ocost (f i) t) :
    (∑' i, rk (f i)) ≤ rk F := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => le_of_tendsto_of_tendsto'
    (tendsto_finsetSum s fun i _ => ocost_limit (f i)) (ocost_limit F) (fun t => ?_)
  simp only [diag, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_le_mul_left (ENNReal.sum_le_tsum _) _

/-! ## Countable bounded products -/

section
variable [Countable I]

theorem rk_bpi_le (f : A ⟶ bpi X) : rk f ≤ ∑' i, rk (f ≫ bπ X i) :=
  rk_joint_le _ _ (bpi_ball_eq _)

theorem rk_bliftPi_le (f : ∀ i, A ⟶ X i) (h : CanLiftPi f) :
    rk (bliftPi f h) ≤ ∑' i, rk (f i) := rk_bpi_le _

theorem rk_diagonal (f : ∀ i, X i ⟶ Y i) (F : bpi X ⟶ bpi Y)
    (hf : ∀ i, F ≫ bπ Y i = bπ X i ≫ f i) :
    rk F = ∑' i, rk (f i) := by
  refine le_antisymm ((rk_bpi_le _).trans (ENNReal.tsum_le_tsum fun i => ?_))
    (tsum_rk_le _ _ (ocost_diagonal f _ hf))
  rw [hf]
  exact rk_comp_le_right ..

theorem rk_bmapPi (f : ∀ i, X i ⟶ Y i) (h : CanMapPi f) :
    rk (bmapPi f h) = ∑' i, rk (f i) := rk_diagonal _ _ (bmapPi_bπ _ _)

theorem rank_bpi (X : I → Ban 𝕜 P) : (bpi X).rank = ∑' i, (X i).rank := by
  simpa using rk_bmapPi _ (.id X)

theorem finite_bpi_iff :
    (bpi X).Finite ↔ (∀ i, (X i).Finite) ∧ Summable (fun i => (X i).dim) := by
  rw [finite_iff, rank_bpi]
  constructor
  · intro h
    refine ⟨fun i => finite_iff.mpr
      (ne_top_of_le_ne_top h (ENNReal.le_tsum (f := fun j => (X j).rank) i)), ?_⟩
    simpa only [toReal_rank] using ENNReal.summable_toReal h
  · rintro ⟨hf, hs⟩
    have e := ENNReal.ofReal_tsum_of_nonneg (fun _ => dim_nonneg _) hs
    simp only [show ∀ i, ENNReal.ofReal (X i).dim = _ from fun i => (hf i).ofReal_dim] at e
    rw [← e]; exact ENNReal.ofReal_ne_top

theorem dim_bpi (h : ∀ i, (X i).Finite) : (bpi X).dim = ∑' i, (X i).dim := by
  rw [← toReal_rank, rank_bpi, ENNReal.tsum_toReal_eq (fun i => (h i).rank_ne_top)]
  simp only [toReal_rank]

end

/-! ## Finite products -/

section
variable [Fintype I]

theorem rk_pi_le (f : A ⟶ pi X) : rk f ≤ ∑ i, rk (f ≫ π X i) := by
  simpa only [tsum_fintype] using rk_joint_le f (π X) (pi_ball_eq _)

theorem rk_liftPi_le (f : ∀ i, A ⟶ X i) : rk (liftPi f) ≤ ∑ i, rk (f i) :=
  rk_pi_le _

theorem rk_mapPi (f : ∀ i, X i ⟶ Y i) : rk (mapPi f) = ∑ i, rk (f i) := by
  refine tendsto_nhds_unique (ocost_limit _) ?_
  simpa only [ocost_mapPi, div_eq_mul_inv, Finset.sum_mul] using
    tendsto_finsetSum Finset.univ (fun i _ => ocost_limit (f i))

theorem rank_pi (X : I → Ban 𝕜 P) : (pi X).rank = ∑ i, (X i).rank := by
  simpa using rk_mapPi (fun i => 𝟙 (X i))

theorem dim_pi (h : ∀ i, (X i).Finite) : (pi X).dim = ∑ i, (X i).dim := by
  rw [← toReal_rank, rank_pi, ENNReal.toReal_sum (fun i _ => (h i).rank_ne_top)]
  simp only [toReal_rank]

theorem rk_descPi_le (f : ∀ i, X i ⟶ A) : rk (descPi f) ≤ ∑ i, rk (f i) := by
  rw [descPi_eq_sum]
  exact (rk_sum_le ..).trans (Finset.sum_le_sum fun _ _ => rk_comp_le_right ..)

end

@[simp] theorem finite_pi_iff [Finite I] : (pi X).Finite ↔ ∀ i, (X i).Finite := by
  let := Fintype.ofFinite I
  simp [finite_iff, rank_pi]

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
