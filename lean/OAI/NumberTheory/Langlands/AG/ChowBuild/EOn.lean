module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.KLead
public import OAI.NumberTheory.Langlands.AG.EulerOn
public import OAI.NumberTheory.Langlands.AG.EulerBase
public import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
public import OAI.NumberTheory.Langlands.AG.ZerosTensor

/-!
# Euler with support axioms
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z : Space k}

open QC

variable [ChowBM k] [Biv (Space k)] [Orientation k]
variable {S : Set X.Pt} {E F : QC X}

lemma eulerOn_at (s : E.Sec) (R : Subsp X) (e : s.zeros = R)
    (sq : IsPullback R.ι R.ι (ZeroEuler.z E) s.toTotal)
    (h : Set.range (ptMap R.ι) ⊆ S) :
    eulerOn s S = ((zeroEuler E).base sq).post
      (locus.lift R.ι (fun x => h ⟨x,rfl⟩)) rfl := by
  subst R
  exact eulerOn_of s h

variable [FlatAPI k] [TotalChowAPI k]

lemma eulerOn_transport {r} (e : E ≅ F) (he : E.HasRank r) (s : E.Sec) :
    eulerOn (s.map e.hom) S = eulerOn s S := by
  by_cases h : s.zeroSet ⊆ S
  swap
  · rw [eulerOn,dite_eq_right (by rwa [s.zeroSet_iso]),eulerOn,dite_eq_right h]
  have hf : F.HasRank r := fun _ x => (he x).equiv (appEquiv e x)
  have q : IsPullback (totalMap e.hom) E.totalProj F.totalProj (𝟙 X) := by
    refine isPullback_of_app rfl ?_ ?_
    · rintro A ⟨x,a⟩ ⟨y,b⟩ h hy
      change x = y at hy
      subst y
      exact congrArg (Sigma.mk x) ((e.hom.app_bijective x).injective (Sigma.mk.inj h).2.eq)
    · rintro A ⟨x,a⟩ y h
      change x = y at h
      subst x
      obtain ⟨b,h⟩ := (e.hom.app_bijective y).surjective a
      exact ⟨⟨y,b⟩,congrArg (Sigma.mk y) h,rfl⟩
  have t : IsPullback (𝟙 X) (ZeroEuler.z E) (ZeroEuler.z F) (totalMap e.hom) :=
    .of_bot (.id_vert _) (Space.hom_ext fun _ x =>
      congrArg (Sigma.mk x) (e.hom.app_zero x).symm) q
  rw [eulerOn_of s h,euler,← ZeroEuler.base hf q t,Op.base_base]
  exact eulerOn_at _ _ (s.zeros_iso e) (s.zeros_pb.paste_horiz t) h

open WK
variable [ChowCharge k] [ChargeAPI k] [KLeadAPI k]
variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
variable [CarrierAPI k] [FlatCyclesAPI k]

lemma kosz_leads (L : Line X) (s : L.sheaf.Sec) (hS : IsClosed S)
    (hs : s.zeroSet ⊆ S) :
    (charge (locus.incl S) S (kosz L s hs)).Leads 1 (eulerOn s S) := by
  have hc := Carries.of_closed hS
  have h := (KLeadAPI.leads L s).post (s.zerosIn_proper L.isLine hs) hc.rep (s.zerosIn_incl hs)
  erw [charge_post (zeros_carries L s) hc _ _ hs, enlarge_kosz] at h
  rw [eulerOn_of s hs]
  exact h

omit [Orientation k] [FlatAPI k] [TotalChowAPI k] [KLeadAPI k] [GradeLaw (Space k)]
    [HomogeneousSeeds (Space k)] [CarrierAPI k] [FlatCyclesAPI k] in
lemma charge_scalar [BMLaws (Space k)] {i : Y ⟶ X} (hi : Carries i S)
    (x : WK (Set.univ : Set X.Pt)) (y : WK S) :
    charge i S (mul Set.inter_subset_right x y) =
      (charge (𝟙 X) _ x).thenAs (charge i S y) (Category.comp_id _) := by
  have e : ptMap (𝟙 X) ⁻¹' S = S := by ext; simp
  have b {R : Set X.Pt} (e : R = S) (h : _ ⊆ R) :
      charge i R (WK.pull (𝟙 X) h y) = charge i S y := by
    subst R; rw [WK.pull_id]
  rw [charge_meet (.id _) hi.closed (by rw [e]; exact hi)
    (Category.comp_id _) (Set.univ_inter _),b e]

variable [OpDetectAPI k]

lemma eulerOn_mul (L M : Line X) (s : L.sheaf.Sec) (t : M.sheaf.Sec)
    (hS : IsClosed S) (hs : s.zeroSet ⊆ S) (ht : t.zeroSet ⊆ S) :
    eulerOn (s.tensor t) S = eulerOn s S + eulerOn t S := by
  have hc := Carries.of_closed hS
  have hu : (s.tensor t).zeroSet ⊆ S := by
    rw [s.zeroSet_tensor]; exact Set.union_subset hs ht
  have := WK.koszAPI k
  erw [← (kosz_leads (L.mul M) _ hS hu).part, KoszAPI.kosz_tensor L M _ _ hs ht,
    map_add, Op.part_add hc.rep, (kosz_leads L s hS hs).part, charge_scalar hc]
  have h : (vb L.bund).Leads 0 1 :=
    ⟨fun _ => OpDetectAPI.neg (Op.part_degree _ (.id _) _), vb_const L⟩
  have v := (h.thenOp (kosz_leads M t hS ht) (.id _) hc.rep).part
  congr 1
  exact v.trans (Op.unit_thenAs _ hc.rep)

theorem eulerOnAPI : EulerOnAPI k where
  eulerOn_iso e he s _ _ := eulerOn_transport e he s
  eulerOn_tensor he hf s t _ := eulerOn_mul ⟨_,he⟩ ⟨_,hf⟩ s t

end ChowBuild
end OAI.NumberTheory.Langlands.AG
