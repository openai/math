module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.SystemMore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RowSES.RowRetract

/-!
Principal venue from pointwise short exactness and the left and middle venues.
We also record direct compatibility with transport: a short exact row of venues
induces a short exact row of systems on each star.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw


open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {I : Type*} {C : Type*} [Category* C] [Abelian C]
  {live : Set ℝ} {n : Node}

namespace Venue

/-- The last term of a short exact sequence with biproduct middle term.
The other two terms and their arrow are already equipped with label actions.
Here we have restriction and exactness but not yet labels on the last term. -/
structure Coda {P : Venue live C n} {Q : I → Venue live C n}
    (f : ∀ i, P.Flow (Q i)) where
  V (a : n.Site live) : FAb ⥤ C
  add (a) : (V a).Additive
  quot (i a M) : ((Q i).V a).obj M ⟶ (V a).obj M
  natural (i a) {M N} (u : M ⟶ N) :
    quot i a M ≫ (V a).map u = ((Q i).V a).map u ≫ quot i a N
  ses (a M) : RowSES (fun i => (f i).push a M) (fun i => quot i a M)
  res {a b} (h : a ≤ b) (M) : (V a).obj M ⟶ (V b).obj M
  quot_res (i) {a b} (h : a ≤ b) (M) :
    quot i a M ≫ res h M = (Q i).res h M ≫ quot i b M

namespace Coda

variable {P : Venue live C n} {Q : I → Venue live C n}
  {f : ∀ i, P.Flow (Q i)} (R : Coda f)

attribute [reassoc] quot_res natural

variable [Finite I]

lemma hom_ext {a M} {Z : C} {u v : (R.V a).obj M ⟶ Z}
    (h : ∀ i, R.quot i a M ≫ u = R.quot i a M ≫ v) : u = v :=
  (R.ses a M).hom_ext h

lemma exists_act (a) {M N : FAb} (c : Paint → (M ⟶ N)) :
    ∃ u : (R.V a).obj M ⟶ (R.V a).obj N, n.Label a.val.face c →
      ∀ i, R.quot i a M ≫ u = (Q i).act a c ≫ R.quot i a N := by
  by_cases hc : n.Label a.val.face c
  · obtain ⟨t,e⟩ := (R.ses a M).exists_map (R.ses a N) (P.act a c)
      (fun i => (Q i).act a c) (fun i => ((f i).act_push a hc).symm)
    exact ⟨t, fun _ => e⟩
  exact ⟨0,fun h => (hc h).elim⟩

def act (a) {M N : FAb} (c : Paint → (M ⟶ N)) :=
  (R.exists_act a c).choose

@[reassoc]
lemma quot_act (i a) {M N : FAb} {c : Paint → (M ⟶ N)} (hc : n.Label a.val.face c) :
    R.quot i a M ≫ R.act a c = (Q i).act a c ≫ R.quot i a N :=
  (R.exists_act a c).choose_spec hc i

abbrev venue : Venue live C n where
  V := R.V
  add := R.add
  res := R.res
  res_id _ _ := R.hom_ext fun i => by rw [quot_res, res_id, Category.id_comp, Category.comp_id]
  res_comp _ _ _ := R.hom_ext fun i => by rw [quot_res_assoc, quot_res, res_comp_assoc, quot_res]
  act := R.act
  act_const a _ _ u := R.hom_ext fun i => by
    rw [R.quot_act _ _ (.const u), act_const, R.natural]
  act_add a _ _ _ _ hc hd := R.hom_ext fun i => by
    rw [Preadditive.comp_add, R.quot_act _ _ (hc.zip hd (· + ·)), R.quot_act _ _ hc,
      R.quot_act _ _ hd, (Q i).act_add a hc hd, Preadditive.add_comp]
  act_comp a _ _ _ _ _ hc hd := R.hom_ext fun i => by
    rw [R.quot_act_assoc _ _ hc, R.quot_act _ _ hd, R.quot_act _ _ (hc.zip hd (· ≫ ·)),
      (Q i).act_comp_assoc a hc hd]
  act_res h _ _ _ hc := R.hom_ext fun i => by
    rw [R.quot_act_assoc _ _ hc, R.quot_res, R.quot_res_assoc,
      R.quot_act _ _ (hc.mono le_rfl h.1), (Q i).act_res_assoc h hc]
  act_ext a _ _ _ _ hc hd e := R.hom_ext fun i => by
    rw [R.quot_act _ _ hc, R.quot_act _ _ hd, (Q i).act_ext a hc hd e]

abbrev endFlow (i) : (Q i).Flow R.venue where
  le := le_rfl
  push := R.quot i
  res_push h M := (R.quot_res i h M).symm
  act_push a _ _ _ hc := (R.quot_act i a hc).symm

variable {P' : Venue live C n} {Q' : I → Venue live C n}
  {f' : ∀ i, P'.Flow (Q' i)} (R' : Coda f')

/-- A compatible push on the last term automatically gives a flow. -/
abbrev toFlow (q : ∀ i, (Q i).Flow (Q' i))
    (u : ∀ a M, (R.V a).obj M ⟶ (R'.V a).obj M)
    (e : ∀ i a M, R.quot i a M ≫ u a M = (q i).push a M ≫ R'.quot i a M) :
    R.venue.Flow R'.venue where
  le := le_rfl
  push := u
  res_push h M := by
    change R.res h M ≫ _ = _ ≫ R'.res h M
    refine R.hom_ext fun i => ?_
    rw [R.quot_res_assoc, e, ← Category.assoc _ (u _ _), e, Category.assoc,
      R'.quot_res, (q i).res_push_assoc]
  act_push a _ _ c hc := by
    change R.act a c ≫ _ = _ ≫ R'.act a c
    refine R.hom_ext fun i => ?_
    rw [R.quot_act_assoc _ _ hc, e, ← Category.assoc _ (u _ _), e, Category.assoc,
      R'.quot_act _ _ hc, (q i).act_push_assoc a hc]

end Coda
end Venue

lemma Transport.flow_ses [Finite I] (X : Transport n)
    {P R : Venue live C n} {Q : I → Venue live C n}
    (f : ∀ i, P.Flow (Q i)) (g : ∀ i, (Q i).Flow R)
    (h : ∀ a, RowSES (Y := (R.V a).obj X.A)
       (fun i => (f i).push a X.A) (fun i => (g i).push a X.A)) :
    RowSES (fun i => X.flow (f i)) (fun i => X.flow (g i)) :=
  .of_app fun a =>
    (h a).of_retract (X.split P a).retract (fun i => (X.split (Q i) a).retract)
      (X.split R a).retract (fun _ => X.flow_comm _ _) (fun _ => X.flow_comm _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
