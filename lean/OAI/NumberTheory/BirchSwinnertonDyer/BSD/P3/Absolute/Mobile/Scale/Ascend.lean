module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Sink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Spools
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Pointwise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Subobjects
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed

/-!
# Ascending to formal interiors

Given a total filtration with the finite-band calculation (`Seed`),
pass to the next category (think pro), then to the outer (ind-pro).
The meet and join define a flag there; its formal subquotient
has the rich cohomology indicated by the bands.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

namespace BSD.P3.Absolute.Mobile

open SharedCat

variable {C : Type*} [Category* C] [Abelian C]
variable {J : Finset ℝ} {X Y Z : Diagram J C} {A : C} {τ : Prop} {p : Fee C}

attribute [local instance] Abelian.hasFiniteBiproducts

open Opposite Formal

variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]

attribute [local instance] IsFiltered.isConnected

namespace Scale

variable (S : Scale X) (G : C ⥤ D)

abbrev sha : Cocone (S.loft ⋙ post G) :=
  (post G).mapCocone
    ⟨X,⟨fun i => S.fromLayer i.unop,
      fun _ _ e => (S.down_fromLayer e.unop.le).trans (Category.comp_id _).symm⟩⟩

lemma sha_mono [PreservesFiniteLimits G] (i) : Mono ((S.sha G).ι.app i) :=
  (NatTrans.mono_iff_mono_app _).mpr (fun s => G.map_mono (S.val i.unop s).arrow)

variable [HasCofilteredLimitsOfSize.{0,0} D] [AB5StarOfSize.{0,0} D]

variable (P : D ⥤ E)
variable [PreservesFiniteLimits P] [PreservesFiniteColimits P] [PreservesLimitsOfShape ℝᵒᵖ P]

private lemma hexit [PreservesFiniteLimits G]
    {c : Cone (S.loft ⋙ post G)} (hc : IsLimit c) :
    ∃ v : c.pt ⟶ X ⋙ G, (∀ i, c.π.app i ≫ (S.sha G).ι.app i = v) ∧ Mono v ∧
      ∀ s, Meet (imageSubobject (P.map (v.app s)))
        (fun i => (S.val i s).fmap (G ⋙ P)) := by
  obtain ⟨v,e⟩ := exits c (S.sha G).ι
  refine ⟨v,e,⟨?_⟩,fun s => ?_⟩
  · intro Z f g k
    exact hc.hom_ext fun i => by
      have := S.sha_mono G i
      erw [← cancel_mono ((S.sha G).ι.app i), Category.assoc, Category.assoc, e]
      exact k
  · let F := (evaluation _ D).obj s
    have h : Meet (imageSubobject (P.map (v.app s)))
        (fun i : ℝᵒᵖ => (S.val i.unop s).fmap (G ⋙ P)) :=
      meet_image P (isLimitOfPreserves F hc) (F.mapCocone (S.sha G)).ι (v.app s)
        (fun i => NatTrans.congr_app (e i) s)
    exact ⟨fun i => h.le (op i),fun k => h.into (fun i => k i.unop)⟩

variable [HasFilteredColimitsOfSize.{0,0} E] [AB5OfSize.{0,0} E]

private lemma lexit (Q : C ⥤ E) [PreservesFiniteLimits Q]
    {c : Cocone (S.loft ⋙ post Q)} (hc : IsColimit c) :
    ∃ v : c.pt ⟶ X ⋙ Q, (∀ i, c.ι.app i ≫ v = (S.sha Q).ι.app i) ∧ Mono v ∧
      ∀ s, Join (imageSubobject (v.app s)) (fun i => (S.val i s).fmap Q) := by
  let v : c.pt ⟶ X ⋙ Q := hc.desc (S.sha Q)
  let F (s) := (evaluation _ E).obj (s : Faces J)
  have e s i : ((F s).mapCocone c).ι.app i ≫ v.app s = Q.map (S.val i.unop s).arrow :=
    NatTrans.congr_app (hc.fac (S.sha Q) i) s
  refine ⟨v,hc.fac _, (NatTrans.mono_iff_mono_app _).mpr (fun s =>
    (isColimitOfPreserves (F s) hc).mono_of_mono_comp _ (fun i => ?_)),fun s => ?_⟩
  · change Mono (((F s).mapCocone c).ι.app i ≫ v.app s)
    erw [e]
    exact Q.map_mono (S.val i.unop s).arrow
  · have h := join_image (isColimitOfPreserves (F s) hc) (v.app s)
    simp only [e] at h
    exact ⟨fun i => h.le (op i),fun k => h.out (fun i => k i.unop)⟩

variable [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] [P.Additive]

theorem ascend {a : Legs X A} (size : 4 ≤ J.card) (s : Seed τ p S.loft A)
    (along : ∀ i, s.a.app i ≫ (S.val s.l i).arrow = a.app i) :
    ∃ t : Tags (G ⋙ P) X,
      (∀ i, Meet (t.app i).ks (fun r => (S.val r i).fmap (G ⋙ P))) ∧
      (∀ i, Join (t.app i).bs (fun r => (S.val r i).fmap (G ⋙ P))) ∧
      ∃ b : Legs t.b ((G ⋙ P).obj A),
        (∀ i, b.app i ≫ t.ba.app i = (G ⋙ P).map (a.app i)) ∧
        Rich τ (b.on t.bf) ((p.post G).post P) := by
  let c := limit.cone (S.loft ⋙ post G)
  let d := colimit.cocone (S.loft ⋙ post (G ⋙ P))
  have hc : IsLimit c := limit.isLimit _
  have hd : IsColimit d := colimit.isColimit _
  obtain ⟨x,hx,mx,km⟩ := S.hexit G P hc
  obtain ⟨v,hv,mv,bj⟩ := S.lexit (G ⋙ P) hd
  let r := op s.l
  have m : Mono (d.ι.app r) := by
    have : Mono (d.ι.app r ≫ v) := by
      erw [hv]; exact S.sha_mono (G ⋙ P) r
    exact mono_of_mono _ v
  let k := (post P).map (c.π.app r) ≫ d.ι.app r
  have u : k ≫ v = (post P).map x := by
    unfold k
    erw [Category.assoc,hv,← hx r,(post P).map_comp]
    rfl
  have mk : Mono k := by
    have : Mono (k ≫ v) := by
      erw [u]; exact (post P).map_mono x
    exact mono_of_mono _ v
  let t : Tags (G ⋙ P) X := @FTag.pair _ _ _ _ _ _ k v mk mv
  let b := ((s.a.post G).post P).on (d.ι.app r)
  refine ⟨t, fun i => ?_,fun i => ?_,b,fun i => ?_,?_⟩
  · unfold FTag.ks
    rw [← imageSubobject_mono]
    have e : (t.app i).ka = P.map (x.app i) := NatTrans.congr_app u i
    erw [show imageSubobject (t.app i).ka = imageSubobject (P.map (x.app i)) by congr 1]
    exact km i
  · unfold FTag.bs
    rw [← imageSubobject_mono]
    exact bj i
  · change ((G ⋙ P).map _ ≫ (d.ι.app r).app i) ≫ v.app i = _
    erw [Category.assoc,← NatTrans.comp_app,hv,← along i,(G ⋙ P).map_comp]
    rfl
  · exact (s.post G size).pays P size hc hd m

end Scale
end BSD.P3.Absolute.Mobile

end OAI.NumberTheory.BirchSwinnertonDyer
