module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Support

/-!
# Localization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X U Z : Land} {A A' : Box X}

section

variable {Y : Land} (f : Y ⟶ X) {B B' : Box Y}

def pushToR (B : Box Y) : push f B ⟶ R f B :=
  adj f (dcl (revPush f B))

@[simp] theorem deg_pushToR (B : Box Y) : Deg 0 (pushToR f B) :=
  (closed_revPush ..).deg_dcl.adj

@[reassoc] theorem pushToR_nat {u : B.raw B'} (c : (B.raw B').Cycle u) :
    dcl (pushMap f u) ≫ pushToR f B' =
      pushToR f B ≫ rm f (dcl u) := by
  refine adj_square.mpr ?_
  rw [pb_dcl _ ((pushMap f).cycle c),
    ← dcl_comp (closed_revPush ..).cyc ((rp f).cycle ((pushMap f).cycle c)),
    rev_pushMap,dcl_comp c (closed_revPush ..).cyc]

@[reassoc (attr := simp)] theorem pushUnit_pushToR (A : Box X) :
    dcl (pushUnit f A) ≫ pushToR f _ = runit f A := by
  rw [pushToR,← adj_naturality_left,pb_dcl _ (closed_pushUnit ..).cyc,
    ← dcl_comp (closed_revPush ..).cyc ((rp f).cycle (closed_pushUnit ..).cyc),
    rev_pushUnit,dcl_rid,adj_id]

theorem isIso_pushToR_thin {f : Y ⟶ X} (hf : Thin f) (B : Box Y) :
    IsIso (pushToR f B) :=
  (cart_revPush hf B).isIso_adj

end

variable {j : U ⟶ X} {i : Z ⟶ X} (hj : Op j) (hi : Cl i)
  (c : Set.range i = (Set.range j)ᶜ)

include hi in
theorem epic_pushUnit (A : Box X) : (pushUnit i A).Epic := by
  intro x
  by_cases p : x ∈ Set.range i
  · obtain ⟨z,rfl⟩ := p
    exact (bij_pushUnit_at hi.thin.uc hi.injective A z).2
  · exact fun t ↦ ⟨0,(map_zero _).trans (push_empty hi.thin.uc p t).symm⟩

include hj hi c

theorem locSES (A : Box X) : (fromLeft hj.et A).SES (pushUnit i A) where
  left := closed_fromLeft ..
  right := closed_pushUnit ..
  monic := monic_fromLeft _ hj.injective _
  exact x t := by
    by_cases p : x ∈ Set.range j
    · have q : x ∉ Set.range i := by rwa [c,Set.notMem_compl_iff]
      obtain ⟨u,rfl⟩ := p
      exact iff_of_true (push_empty hi.thin.uc q _)
        ((bij_fromLeft_at hj.et hj.injective A u).2 t)
    · obtain ⟨z,rfl⟩ := show x ∈ Set.range i from c.symm ▸ p
      rw [map_eq_zero_iff _ (bij_pushUnit_at hi.thin.uc hi.injective A z).1]
      constructor
      · rintro rfl; exact ⟨0,map_zero _⟩
      · rintro ⟨s,rfl⟩; rw [left_empty _ p s,map_zero]
  epic := epic_pushUnit hi _

def locδ (A : Box X) : R i (pull i A) ⟶ left hj.et (pull j A) :=
  have := isIso_pushToR_thin hi.thin (pull i A)
  inv (pushToR i _) ≫ (locSES hj hi c A).δ

@[reassoc] theorem pushToR_locδ (A : Box X) :
    pushToR i _ ≫ locδ hj hi c A = (locSES hj hi c A).δ :=
  have := isIso_pushToR_thin hi.thin (pull i A)
  IsIso.hom_inv_id_assoc ..

theorem loc_triangle (A : Box X) :
    Triangle (lev hj.et A) (runit i A) (locδ hj hi c A) := by
  have := isIso_pushToR_thin hi.thin (pull i A)
  exact (locSES hj hi c A).triangle.equiv (𝟙 _) (𝟙 _) (pushToR i _)
    (by simp) (by simp) (by rw [pushToR_locδ,Category.comp_id])
    (deg_id _) (deg_id _) (deg_pushToR ..)

theorem loc_exact (A : Box X) : Exact (lev hj.et A) (runit i A) :=
  (loc_triangle hj hi c A).middle

theorem loc_desc {u : A ⟶ A'} (h : pb j u = 0) :
    ∃ v, runit i A ≫ v = u :=
  (loc_exact hj hi c A).desc u (by rw [← lev_nat,h,map_zero]; simp)

theorem loc_lift {u : A' ⟶ A} (h : pb i u = 0) :
    ∃ v, v ≫ lev hj.et A = u :=
  (loc_exact hj hi c A).lift u (by rw [runit_nat,h,map_zero]; simp)

private theorem locδ_nat_raw {u : A.raw A'} (d : (A.raw A').Cycle u) :
    locδ hj hi c A ≫ odd (lm hj.et (pb j (dcl u))) =
      rm i (pb i (dcl u)) ≫ locδ hj hi c A' := by
  have := isIso_pushToR_thin hi.thin (pull i A)
  rw [pb_dcl j d,pb_dcl i d,lm_dcl _ ((rp j).cycle d),
    ← cancel_epi (pushToR i (pull i A)),pushToR_locδ_assoc,
    ← pushToR_nat_assoc i ((rp i).cycle d),pushToR_locδ]
  exact (locSES hj hi c _).δ_nat (locSES hj hi c _)
    ((leftMap hj.et).cycle ((rp j).cycle d)) d ((pushMap i).cycle ((rp i).cycle d))
    (fromLeft_natural _ _).symm (pushUnit_natural _ _).symm

@[reassoc] theorem locδ_nat (u : A ⟶ A') :
    locδ hj hi c A ≫ odd (lm hj.et (pb j u)) =
      rm i (pb i u) ≫ locδ hj hi c A' := by
  obtain ⟨v,d,e⟩ := A'.inj_resolve.exists_dcl (u ≫ dcl A'.embed)
  rw [← cancel_mono (odd (lm hj.et (pb j (dcl A'.embed)))),
    Category.assoc,← odd_comp,← lm_comp,← pb_comp,← e,locδ_nat_raw _ _ _ d,
    Category.assoc,locδ_nat_raw _ _ _ A'.closed_embed.cyc,e,pb_comp,rm_comp,Category.assoc]

@[reassoc] theorem locδ_nat_tw {k} {u : A ⟶ A'} (d : Deg k u) :
    locδ hj hi c A ≫ lm hj.et (pb j u) =
      tw k (rm i (pb i u) ≫ locδ hj hi c A') := by
  rw [← locδ_nat,((d.pb j).lm hj.et).odd,comp_tw,tw_tw]

@[reassoc] theorem locδ_nat₀ {u : A ⟶ A'} (d : Deg 0 u) :
    locδ hj hi c A ≫ lm hj.et (pb j u) =
      rm i (pb i u) ≫ locδ hj hi c A' :=
  locδ_nat_tw hj hi c d

theorem loc_desc_deg {u : A ⟶ A'} {k} (d : Deg k u) (h : pb j u = 0) :
    ∃ v, Deg k v ∧ runit i A ≫ v = u := by
  simpa only [sub_zero] using (loc_exact hj hi c A).desc_deg
    (deg_runit ..) d (by rw [← lev_nat,h,map_zero]; simp)

theorem loc_lift_deg {u : A' ⟶ A} {k} (d : Deg k u) (h : pb i u = 0) :
    ∃ v, Deg k v ∧ v ≫ lev hj.et A = u := by
  simpa only [sub_zero] using (loc_exact hj hi c A).lift_deg
    (deg_lev ..) d (by rw [runit_nat,h,map_zero]; simp)

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
