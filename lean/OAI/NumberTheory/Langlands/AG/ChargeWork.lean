module

public import OAI.NumberTheory.Langlands.AG.EOCharge
public import OAI.NumberTheory.Langlands.AG.EO.Bind

/-!
# Support and product rules for charge
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space locus
variable {k : Type} [Field k]
variable {X Y Z : Space k}

namespace WK

variable {s t u : Set X.Pt}

lemma pullF_widen {G : Arrows X} {H : Arrows Y} {f : Y ⟶ X} (m : Arrows.Map f H G)
    (h : s ⊆ t) {s' t'} (e : ptMap f ⁻¹' s ⊆ s') (e' : ptMap f ⁻¹' t ⊆ t')
    (h' : s' ⊆ t') (x) :
    pullF m e' (enlarge h x) = enlarge h' (pullF m e x) := by
  induction x using WK.inductionOn <;> simp [*]

lemma pullG_widen {G : GD X} {H : GD Y} {f : Y ⟶ X} (m : GD.Map H G f)
    (h : s ⊆ t) {s' t'} (e : ptMap f ⁻¹' s ⊆ s') (e' : ptMap f ⁻¹' t ⊆ t')
    (h' : s' ⊆ t') (x) :
    pullG m e' (enlarge h x) = enlarge h' (pullG m e x) :=
  pullF_widen m.steps h e e' h' x

lemma widen_product (h : s ∩ t ⊆ u) {G : Arrows X} (x : WK s G) (y) :
    enlarge h (mul Set.Subset.rfl x y) = mul h x y := by
  induction x using WK.inductionOn with
  | of =>
    induction y using WK.inductionOn with
    | of => rw [mul_of,enlarge_of,mul_of]
    | _ => simp [*]
  | _ => simp [*]

end WK

namespace EO
namespace Profile

variable {G : GD X} {S : Space k}
variable {s t u : Set X.Pt}

variable (P : Profile G S) {v w z : Set S.Pt}

abbrev ewk (e : P.Cut s v) :
    WK s G.steps →ₗ[ℚ] WK v (GD.discrete S).steps :=
  (test e).kDiscrete

def wk (e : P.Cut s v) : WK s G.steps →ₗ[ℚ] WK v := WK.forget.comp (P.ewk e)

lemma Cut.inter {P : Profile G S} (e : P.Cut s v) (d : P.Cut t w) :
    P.Cut (s ∩ t) (v ∩ w) := by
  unfold Cut
  rw [Set.preimage_inter,Set.preimage_inter,e,d]

lemma univ : P.Cut Set.univ Set.univ := rfl

variable [WK.StackAPI k]

lemma ewk_of_pull (e : P.Cut s v) (x) (y)
    (h : WK.pullG (GD.pairToDiscrete P.cover) Set.Subset.rfl y =
      WK.pullG P.map (show ptMap P.f ⁻¹' s ⊆ ptMap P.cover ⁻¹' v from e.symm.subset) x) :
    P.ewk e x = y :=
  (test e).bij.injective (((test e).pull_kDiscrete x).trans h.symm)

lemma pull_ewk (e : P.Cut s v) (x) :
    WK.pullG (GD.pairToDiscrete P.cover) Set.Subset.rfl (P.ewk e x) =
      WK.pullG P.map (show ptMap P.f ⁻¹' s ⊆ ptMap P.cover ⁻¹' v from e.symm.subset) x :=
  (test e).pull_kDiscrete x

lemma ewk_enlarge (h : s ⊆ t) (e : P.Cut s v) (d : P.Cut t w) (x) :
    P.ewk d (WK.enlarge h x) = WK.enlarge (e.mono d h) (P.ewk e x) := by
  apply ewk_of_pull
  have i := Set.preimage_mono (f := ptMap P.cover) (e.mono d h)
  rw [WK.pullG_widen _ _ Set.Subset.rfl _ i,pull_ewk,WK.pullG_widen _ _ e.symm.subset _ i]

lemma ewk_one : P.ewk P.univ 1 = 1 := by
  refine P.ewk_of_pull _ _ _ ((WK.pullG_one _).trans (WK.pullG_one _).symm)

lemma ewk_mul (h : s ∩ t ⊆ u) (e : P.Cut s v) (d : P.Cut t w) (c : P.Cut u z) (x) (y) :
    P.ewk c (WK.mul h x y) =
      WK.mul ((e.inter d).mono c h) (P.ewk e x) (P.ewk d y) := by
  apply ewk_of_pull
  have i : ptMap P.cover ⁻¹' v ∩ ptMap P.cover ⁻¹' w ⊆ ptMap P.cover ⁻¹' z :=
    Set.preimage_mono ((e.inter d).mono c h)
  rw [WK.pullG_mul _ Set.Subset.rfl Set.Subset.rfl _ i, pull_ewk, pull_ewk,
    WK.pullG_mul _ e.symm.subset d.symm.subset _ i]

lemma wk_enlarge (h : s ⊆ t) (e : P.Cut s v) (d : P.Cut t w) (x) :
    P.wk d (WK.enlarge h x) = WK.enlarge (e.mono d h) (P.wk e x) := by
  rw [wk,LinearMap.comp_apply,ewk_enlarge _ _ e]
  exact WK.pullF_widen _ _ WK.over_id WK.over_id _ _

lemma wk_one : P.wk P.univ 1 = 1 := by
  rw [wk,LinearMap.comp_apply,ewk_one]
  exact WK.pullF_one _

lemma wk_mul (h : s ∩ t ⊆ u) (e : P.Cut s v) (d : P.Cut t w) (c : P.Cut u z) (x) (y) :
    P.wk c (WK.mul h x y) =
      WK.mul ((e.inter d).mono c h) (P.wk e x) (P.wk d y) := by
  rw [wk,LinearMap.comp_apply,ewk_mul _ _ e d]
  exact WK.pullF_mul _ WK.over_id WK.over_id WK.over_id _ _ _ _

end Profile
end EO

variable [ChowBM k] [Biv (Space k)] [ChowCharge k] [ChargeAPI k]
variable {s t u : Set X.Pt}

lemma charge_mul_sup (hs : IsClosed s) (ht : IsClosed t) (hu : IsClosed u)
    (h : s ∩ t ⊆ u) (x : WK s) (y : WK t) :
    charge (incl u) u (WK.mul h x y) =
      SupOp.bind (EO.inter_pre h) (charge (incl s) s x)
        (SupOp.pull (incl s) rfl (charge (incl t) t y)) := by
  have cs := Carries.of_closed hs
  have cw := Carries.of_closed (ht.preimage (continuous_ptMap (incl s)))
  have ci := cs.comp ht cw
  rw [SupOp.bind_apply,SupOp.pull,Op.baseₗ_apply,charge_base (.of_closed ht),
    ← WK.widen_product, ← charge_post ci (.of_closed hu) _ (map_incl (t := u) (incl s)
      (EO.inter_pre h)), charge_mul cs ht cw rfl]

namespace EO

variable {G : GD X} {S : Space k} [WK.StackAPI k]

lemma act_charge (hs : IsClosed s) (P : Profile G S) {v} (e : P.Cut s v) (x) :
    P.act e (charge x) = AG.charge (incl v) v (P.wk e x) :=
  eval_charge hs (Profile.test e) x

variable [BMLaws (Space k)] [CycleAPI k]

lemma charge_enlarge (hs : Support G s) (ht : Support G t) (h : s ⊆ t)
    (x : WK s G.steps) :
    charge (WK.enlarge h x) = enlarge h (charge x) := by
  refine ext' fun P _ d => ?_
  have e := P.cut hs.stable
  rw [act_enlarge hs ht h _ e, act_charge ht.closed, act_charge hs.closed, P.wk_enlarge _ e]
  exact (AG.charge_post (.of_closed (e.closed hs.closed)) (.of_closed (d.closed ht.closed)) _
    (sub_incl (e.mono d h)) _ _).symm

lemma charge_mul (hs : Support G s) (ht : Support G t) (hu : Support G u)
    (h : s ∩ t ⊆ u) (x : WK s G.steps) (y : WK t G.steps) :
    charge (WK.mul h x y) = mul h (charge x) (charge y) := by
  refine ext' fun P _ c => ?_
  have e := P.cut hs.stable
  have d := P.cut ht.stable
  rw [act_mul hu hs ht h _ c e d, act_charge hu.closed, act_charge hs.closed,
    act_charge ht.closed, P.wk_mul _ e d, charge_mul_sup (e.closed hs.closed)
      (d.closed ht.closed) (c.closed hu.closed)]


end EO

lemma charge_one_post (X : Space k) :
    (charge (incl (X := X) Set.univ) Set.univ 1).post (incl Set.univ)
      (Category.comp_id _) = Op.unit X := by
  have e : WK.enlarge (Set.Subset.refl (Set.univ : Set X.Pt)) 1 = (1 : WK _) :=
    WK.enlarge_of ..
  rw [charge_post (.of_closed isClosed_univ) (.id X) _ _ Set.Subset.rfl,e,charge_one]

lemma charge_one_degree (X : Space k) :
    (charge (incl (X := X) Set.univ) Set.univ 1).HasDegree 0 := by
  have e : WK.enlarge (Set.Subset.refl (Set.univ : Set X.Pt)) 1 = (1 : WK _) :=
    WK.enlarge_of ..
  rw [← e, ← charge_post (.id X) (.of_closed isClosed_univ) _ (IsIso.inv_hom_id _),charge_one]
  exact (Op.unit_degree X).post _

variable [BMLaws (Space k)] [CycleAPI k]

lemma SupOp.bind_one (hs : IsClosed s) (x : SupOp s) :
    SupOp.bind (w := Set.univ) (show Set.univ ⊆ ptMap (incl s) ⁻¹' s from fun p _ => mem p) x
      (charge (incl Set.univ) Set.univ 1) = x := by
  have r := (Carries.of_closed hs).rep
  have h := Op.thenAs_post x (charge (incl Set.univ) Set.univ 1) r
    (Carries.of_closed isClosed_univ).proper (BRep.id _) (Category.comp_id _) (Category.id_comp _)
    rfl rfl
  rw [charge_one_post,Op.thenAs_unit _ r] at h
  exact h.symm

namespace EO

variable {G : GD X} {S : Space k} [WK.StackAPI k]

omit [BMLaws (Space k)] [CycleAPI k] in
lemma charge_one_degree (G : GD X) :
    HasDegree (charge (s := Set.univ) (G := G) 1) 0 := by
  intro T
  rw [← T.act]
  suffices ∀ {v} (e : T.profile.Cut Set.univ v),
      (T.profile.act e (charge 1)).HasDegree 0 from this _
  intro v e
  obtain rfl := e.unique T.profile.univ
  rw [act_charge isClosed_univ,T.profile.wk_one]
  exact AG.charge_one_degree _

lemma mul_charge_one (hs : Support G s) (x : EO G s) :
    mul Set.inter_subset_left x (charge (s := Set.univ) 1) = x := by
  rw [mul_apply, pull_charge isClosed_univ]
  have h : Set.univ ⊆ ptMap (incl s) ⁻¹' s := fun p _ => mem p
  change bind h x (charge (WK.pullG (G.restrictMap (incl s)) (Set.Subset.refl Set.univ) 1)) = x
  rw [WK.pullG_one]
  refine ext' fun P _ e => ?_
  rw [act_bind hs hs (.univ _) _ _ _ e (P.focus e).univ, act_charge isClosed_univ, Profile.wk_one]
  exact SupOp.bind_one (e.closed hs.closed) _

end EO
end OAI.NumberTheory.Langlands.AG
