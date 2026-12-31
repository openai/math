module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.CAssembly
public import OAI.NumberTheory.Langlands.AG.LineDetect
public import OAI.NumberTheory.Langlands.AG.Op.Leads
public import OAI.NumberTheory.Langlands.AG.Separated
public import OAI.NumberTheory.Langlands.AG.TotalAffine

/-!
# Euler line calibration as the leading part of Koszul charge
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space QC.Sec
variable {k : Type} [Field k]
variable {X Y Z : Space k}

variable (L : QC.Line X)

abbrev z : X ⟶ L.sheaf.total := toTotal (0 : L.sheaf.Sec)

lemma z_closed : ClosedImm (z L) :=
  ClosedImm.of_comp (by rw [z,toTotal_proj]; exact ClosedImm.of_isIso _)
    L.isLine.isBundle.affine.separated

lemma z_range : Set.range (ptMap (z L)) = L.sheaf.taut.zeroSet := by
  let W := L.sheaf.taut.zeros
  let g : W.space ⟶ X := W.ι ≫ L.sheaf.totalProj
  have e : g ≫ z L = W.ι :=
    Space.hom_ext fun _ x =>
      congrArg (Sigma.mk x.val.1) (show x.val.2 = 0 from x.property).symm
  let h : X ⟶ W.space :=
    { app := fun x => ⟨(z L).app x,rfl⟩
      naturality := fun φ x => Subtype.ext ((z L).naturality φ x) }
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩; exact ⟨ptMap h x,by rw [← ptMap_comp]; rfl⟩
  · rintro _ ⟨x,rfl⟩; exact ⟨ptMap g x,by rw [← ptMap_comp,e]⟩

variable [ChowBM k] [Biv (Space k)] [ChowCharge k]

def tautOp : Op (z L) :=
  charge _ _ (WK.kosz (L.pull L.sheaf.totalProj) L.sheaf.taut .rfl)

variable [CarrierAPI k]

omit [Biv (Space k)] [ChowCharge k] in
lemma z_carries : Carries (z L) L.sheaf.taut.zeroSet :=
  z_range L ▸ (z_closed L).carries

variable [ChargeAPI k]

omit [CarrierAPI k] in
lemma charge_bc {W : Space k} {j : X ⟶ W} {s : Set W.Pt} {f : Y ⟶ W} {g : Z ⟶ X}
    {i : Z ⟶ Y} (hj : Carries j s) (sq : IsPullback g i j f) {t}
    (e : ptMap f ⁻¹' s = t) (x : WK s) :
    (charge j s x).base sq = charge i t (WK.pull f e.subset x) := by
  subst t
  exact charge_base hj sq x

lemma base_kosz {i : Z ⟶ Y} {f : Y ⟶ L.sheaf.total} {g : Z ⟶ X}
    (sq : IsPullback g i (z L) f)
    (M : QC.Line Y) (s : M.sheaf.Sec)
    (e : M.sheaf ≅ (L.pull (f ≫ L.sheaf.totalProj)).sheaf)
    (hs : s.map e.hom = L.sheaf.taut.pull f) :
    (tautOp L).base sq = charge i _ (WK.kosz M s .rfl) := by
  have he : ptMap f ⁻¹' L.sheaf.taut.zeroSet = s.zeroSet := by
    have es : (s.map e.hom).zeroSet = s.zeroSet := by rw [zeroSet,s.zeros_iso]; rfl
    erw [hs,zeroSet_pull] at es
    exact es
  erw [tautOp,charge_bc (z_carries L) sq he,WK.pull_kosz]
  have := WK.koszAPI k
  exact congrArg _ (KoszAPI.kosz_iso M ((L.pull L.sheaf.totalProj).pull f) s (L.sheaf.taut.pull f) e hs .rfl _).symm

variable [Orientation k]

/-- Normalization computation: one end-operation. -/
def bal : A X :=
  (flatOp L.sheaf.totalProj).thenAs ((tautOp L).part 1) (toTotal_proj 0)

variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
variable [FlatCyclesAPI k] [TotalChowAPI k]

lemma bal_pull (M : QC.Line Y) (f : Y ⟶ X) (e : M.sheaf ≅ (L.pull f).sheaf) :
    A.pull f (bal L) = bal M := by
  let g : M.sheaf.total ⟶ L.sheaf.total :=
    QC.totalMap e.hom ≫ QC.totalPull f L.sheaf
  have sq : IsPullback g M.sheaf.totalProj L.sheaf.totalProj f := by
    refine isPullback_of_app rfl ?_ ?_
    · rintro A ⟨x,a⟩ ⟨y,b⟩ h hy
      change x = y at hy
      subst y
      exact congrArg (Sigma.mk x) ((e.hom.app_bijective x).injective (Sigma.mk.inj h).2.eq)
    · rintro A ⟨x,a⟩ y h
      change x = f.app y at h
      subst x
      obtain ⟨b,h⟩ := (e.hom.app_bijective y).surjective a
      exact ⟨⟨y,b⟩,congrArg (Sigma.mk (f.app y)) h,rfl⟩
  have sq' : IsPullback f (z M) (z L) g :=
    .of_bot (.id_vert f)
      (Space.hom_ext fun _ y =>
        congrArg (Sigma.mk (f.app y)) (e.hom.app_zero y).symm) sq
  have hs := L.isLine.bsmooth
  have htaut : (tautOp L).base sq' = tautOp M :=
    base_kosz L sq' (M.pull M.sheaf.totalProj) M.sheaf.taut ((QC.pull M.sheaf.totalProj).mapIso e) rfl
  rw [A.pull_apply,bal,Op.thenAs_base _ _ hs.flat.rep (z_carries L).rep sq sq' (toTotal_proj 0),
    flatOp_base hs.flat, Op.part_base _ (z_carries L).rep,htaut]
  rfl

lemma bal_one (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [ChowModelAPI k] (unit : bal (QC.Line.one (pt k)) = 1) :
    bal L = 1 := by
  have deg : (bal L).HasDegree 0 :=
    L.isLine.bsmooth.flat.degree.thenAs ((tautOp L).part_degree (z_carries L).rep 1) _
  apply sub_eq_zero.mp
  apply A.zero_line_test p L
  · exact Submodule.sub_mem (Op.graded _ _) deg (Op.HasDegree.one _)
  intro T f e
  rw [map_sub, map_one, bal_pull L (L.pull f) _ (.refl _),
    ← bal_pull (QC.Line.one (pt k)) _ (toPt T) e, unit, map_one,sub_self]

variable [FlatAPI k] [OpDetectAPI k]

omit [ChargeAPI k] in
lemma taut_leads (h : bal L = 1) : (tautOp L).Leads 1 (zeroEuler L.sheaf) := by
  have hs := L.isLine.bsmooth
  constructor
  · intro j hj
    apply hs.strong.cancel (z_carries L).rep (toTotal_proj 0)
    have dz := hs.flat.degree.thenAs ((tautOp L).part_degree (z_carries L).rep j) (toTotal_proj 0)
    rw [OpDetectAPI.neg dz (by omega)]
    exact (map_zero (Op.thenAsₗ _ _)).symm
  · apply hs.strong.cancel (z_carries L).rep (toTotal_proj 0)
    rw [then_zeroEuler L.isLine]
    exact h

omit [GradeLaw (Space k)] [HomogeneousSeeds (Space k)] [ChargeAPI k] [ChowCharge k]
    [OpDetectAPI k] [FlatAPI k] [TotalChowAPI k] [FlatCyclesAPI k] [Biv (Space k)]
    [Orientation k] in
lemma zeros_carries [BMLaws (Space k)] (s : L.sheaf.Sec) :
    Carries s.zeros.ι s.zeroSet := by
  have h := (z_carries L).base s.zeros_pb
  erw [← zeroSet_pull] at h
  exact h

variable (k) in
class KLeadAPI : Prop where
  leads {X : Space k} (L : QC.Line X) (s : L.sheaf.Sec) :
    (charge s.zeros.ι _ (WK.kosz L s .rfl)).Leads 1 (euler s)

lemma kLead (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [ChowModelAPI k] (unit : bal (QC.Line.one (pt k)) = 1) : KLeadAPI k where
  leads L s := by
    rw [← base_kosz L s.zeros_pb L s (.refl _) rfl]
    have h := taut_leads L (bal_one L p unit)
    constructor
    · intro j hj
      rw [← Op.part_base _ (z_carries L).rep,h.lower _ hj]
      exact map_zero (Op.baseₗ _)
    · rw [← Op.part_base _ (z_carries L).rep,h.part]; rfl

omit [FlatAPI k] [OpDetectAPI k] [TotalChowAPI k]

variable [KLeadAPI k]

lemma vb_euler_leads (s : L.sheaf.Sec) :
    (vb L.bund - 1).Leads 1 ((euler s).post s.zeros.ι (Category.comp_id _)) := by
  have hc := zeros_carries L s
  have h := (KLeadAPI.leads L s).post hc.proper (.id _) (Category.comp_id _)
  rw [charge_post hc (Carries.id _) _ _ (Set.subset_univ _), WK.enlarge_kosz, WK.kosz_univ,
    map_sub, charge_one] at h
  exact h

lemma vb_const : (vb L.bund).part 0 = 1 := by
  have e := (vb_euler_leads L 0).lower 0 (by decide)
  change Op.partₗ (.id _) 0 _ = 0 at e
  rw [map_sub] at e
  exact (sub_eq_zero.mp e).trans ((Op.HasDegree.one _).part_self (.id _))

lemma euler_norm (s : L.sheaf.Sec) :
    (euler s).post s.zeros.ι (Category.comp_id _) = (vb L.bund).part 1 := by
  rw [← (vb_euler_leads L s).part]
  change Op.partₗ (.id _) 1 _ = _
  rw [map_sub]
  exact sub_eq_self.mpr ((Op.HasDegree.one _).part_zero (.id _) (by decide))

end ChowBuild
end OAI.NumberTheory.Langlands.AG
