module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Booth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Dress.High

/-!
# Pulling and paying

Basic paths and their action on prices. In particular `premium` is the
canonical model when we are coming from an integral object at the sharp
budget; any arrow there is automatically paid.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open _root_.CategoryTheory CategoryTheory Limits Log P2 P4

variable {α β I : Type} {R : Realization} [R.World]
  {b : Budget α} {B : α → AxBlock ℝ I}

section
variable (P : Type 1) [Category.{0} P] [Preadditive P] [HasFiniteBiproducts P]
  [IsIdempotentComplete P]

@[expose, instance_reducible] def tautDress {T : Type} [Preorder T]
    (X : Sh I T (Obj P)) : Dress (lobby P) X :=
  ⟨X, .refl _⟩

variable {P} {a a' : Obj P}

lemma match_taut (f : a ⟶ a') : (taut P a).Match (taut P a') f f := by
  rw [Ward.match_iff]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

lemma Ward.paid_lobby (x : Ward (lobby P) a) (y : Ward (lobby P) a') (f : a ⟶ a') : x.Paid y f :=
  ⟨x.iso.hom ≫ f ≫ y.iso.inv, (Ward.match_iff' _ _).mpr rfl⟩

lemma Ward.same_lobby (x y : Ward (lobby P) a) : x.Same y :=
  ⟨x.paid_lobby _ _, y.paid_lobby _ _⟩

variable {Q : Type 1} [Category.{0} Q] [Preadditive Q] [HasFiniteBiproducts Q]
  [IsIdempotentComplete Q]

lemma taut_routed (F : P ⥤ Q) [F.Additive] (a : Obj P) :
    (taut P a).Routed (taut Q ((Obj.change F).obj a)) F F :=
  ⟨rfl, congrArg (fun e => SpanKey.mk e) ((Obj.change F).mapIso_refl a).symm⟩

end

namespace Ward

lemma routed_refl {W : Store} {a : Obj W.O} (x : Ward W a) : x.Routed x (𝟭 _) (𝟭 _) :=
  ⟨rfl, rfl⟩

lemma Routed.compare {W V : Store} {a : Obj W.O} {b' : Obj V.O} {x : Ward W a} {y y' : Ward V b'}
    {S U : W.S ⥤ V.S} {T D : W.T ⥤ V.T}
    {hs : S.Additive} {hu : U.Additive} {ht : T.Additive} {hd : D.Additive}
    (h : @Routed W V a b' x y S T hs ht) (k : @Routed W V a b' x y' U D hu hd)
    (s : S = U) (t : T = D) : y = y' := by
  let := hs; let := hu; let := ht; let := hd
  exact (h.via s t).unique k

variable {a a' : Obj (House R b.loose B)} {f : a ⟶ a'} {i : a ≅ a'}

lemma opt_true (x : Ward (booth R b B) a) : x.opt true = x :=
  (x.opt_routed true).unique (x.routed_refl.via rfl rfl)

lemma pull_pull {cash} (x : Ward (booth R b B cash) a) (q : β → α) {γ : Type} (p : γ → β) :
    (x.pull q).pull p = x.pull (q ∘ p) :=
  ((x.pull_routed q).trans ((x.pull q).pull_routed p)).compare (x.pull_routed (q ∘ p)) rfl rfl

section
variable {x x' : Ward (booth R b B) a} {y : Ward (booth R b B) a'}
variable (cash : Bool)

lemma Shows.opt (h : x.Shows) : (x.opt cash).Shows :=
  h.hike (rebate R b B cash)

lemma Match.opt {g} (h : x.Match y f g) :
    (x.opt cash).Match (y.opt cash) f
      ((Obj.change (easeShed R b B cash)).map g) :=
  h.hike (rebate R b B cash)

lemma Paid.opt (h : x.Paid y f) :
    (x.opt cash).Paid (y.opt cash) f :=
  h.hike (rebate R b B cash)

lemma PIso.opt (h : x.PIso y i) :
    (x.opt cash).PIso (y.opt cash) i :=
  h.hike (rebate R b B cash)

lemma PSM.opt (h : x.PSM y f) :
    (x.opt cash).PSM (y.opt cash) f :=
  h.hike (rebate R b B cash)

lemma PSE.opt (h : x.PSE y f) :
    (x.opt cash).PSE (y.opt cash) f :=
  h.hike (rebate R b B cash)

lemma Same.opt (h : x.Same x') :
    (x.opt cash).Same (x'.opt cash) :=
  h.hike (rebate R b B cash)

end

section
variable {cash : Bool}
variable {x x' : Ward (booth R b B cash) a} {y : Ward (booth R b B cash) a'}
variable (q : β → α)

lemma Shows.pull (h : x.Shows) : (x.pull q).Shows :=
  h.hike (haul R b B q cash)

lemma Match.pull {g} (h : x.Match y f g) :
    (x.pull q).Match (y.pull q) ((Obj.change (VP.reindex q)).map f)
      ((Obj.change (VP.reindex q)).map g) :=
  h.hike (haul R b B q cash)

lemma Paid.pull (h : x.Paid y f) :
    (x.pull q).Paid (y.pull q) ((Obj.change (VP.reindex q)).map f) :=
  h.hike (haul R b B q cash)

lemma PIso.pull (h : x.PIso y i) :
    (x.pull q).PIso (y.pull q) ((Obj.change (VP.reindex q)).mapIso i) :=
  h.hike (haul R b B q cash)

lemma PSM.pull (h : x.PSM y f) :
    (x.pull q).PSM (y.pull q) ((Obj.change (VP.reindex q)).map f) :=
  h.hike (haul R b B q cash)

lemma PSE.pull (h : x.PSE y f) :
    (x.pull q).PSE (y.pull q) ((Obj.change (VP.reindex q)).map f) :=
  h.hike (haul R b B q cash)

lemma Same.pull (h : x.Same x') :
    (x.pull q).Same (x'.pull q) :=
  h.hike (haul R b B q cash)

end

end Ward

namespace Ward
variable {W V : Store} {a : Obj W.O} {x y : Ward W a}

lemma Clear.key (h : x.Clear) :
    x.key = SpanKey.mk (Iso.refl ((Obj.change W.rinse).obj a)) := by
  obtain ⟨k, hk⟩ := h
  exact hk.trans (congrArg (fun k => SpanKey.mk (Iso.refl k)) (congrArg SpanKey.b hk).symm)

lemma Clear.unique (h : x.Clear) (k : y.Clear) (e : x.rep = y.rep) : x = y :=
  eq_of_key e (h.key.trans k.key.symm)

end Ward

section

variable {a a' : Obj (House R b B)} (R b B) (cash : Bool)

lemma premium_match (f : a ⟶ a') :
    (premium R b B a cash).Match (premium R b B a' cash)
      ((Obj.change (ease R b B)).map f)
      ((Obj.change (step R b B cash)).map f) :=
  (match_taut f).hike (entrance R b B cash)

lemma premium_paid (f : a ⟶ a') :
    (premium R b B a cash).Paid (premium R b B a' cash)
      ((Obj.change (ease R b B)).map f) :=
  (premium_match R b B cash f).paid

lemma premium_psm (f : a ⟶ a') (h : IsSplitMono f) :
    (premium R b B a cash).PSM (premium R b B a' cash)
      ((Obj.change (ease R b B)).map f) :=
  ((match_taut f).psm h).hike (entrance R b B cash)

lemma premium_pse (f : a ⟶ a') (h : IsSplitEpi f) :
    (premium R b B a cash).PSE (premium R b B a' cash)
      ((Obj.change (ease R b B)).map f) :=
  ((match_taut f).pse h).hike (entrance R b B cash)

lemma premium_pIso (i : a ≅ a') :
    (premium R b B a cash).PIso (premium R b B a' cash) ((Obj.change (ease R b B)).mapIso i) :=
  ⟨premium_paid _ _ _ _ _, premium_paid _ _ _ _ _⟩

lemma premium_routed (a : Obj (House R b B)) :
    (taut _ a).Routed (premium R b B a cash) (step R b B cash)
      (ease R b B ⋙ step R b.loose B cash) :=
  Ward.routed_strict _

lemma premium_opt (a : Obj (House R b B)) :
    (premium R b B a).opt cash = premium R b B a cash :=
  ((premium_routed ..).trans (Ward.opt_routed _ cash)).compare (premium_routed ..) rfl rfl

lemma premium_pull (a : Obj (House R b B)) (q : β → α) :
    (premium R b B a cash).pull q =
      premium R (b.comp q) (B ∘ q) ((Obj.change (VP.reindex q)).obj a) cash :=
  ((premium_routed ..).trans (Ward.pull_routed _ q)).compare
    ((taut_routed (VP.reindex q) a).trans (premium_routed ..)) rfl rfl

variable {X Y : House R b B}
local notation "badge" X:arg => premium R b B (Functor.obj (reps _) X) cash

private lemma premium_iso_vp (X : House R b B) :
    (badge X).iso = Iso.refl _ :=
  eq_of_heq (SpanKey.mk.inj (premium_clear R b B _ cash).key).2.2

lemma premium_match_vp (f : (ease R b B).obj X ⟶ (ease R b B).obj Y)
    (g : (step R b B cash).obj X ⟶ (step R b B cash).obj Y) :
    (badge X).Match (badge Y) ((reps _).map f) ((reps _).map g) ↔
      (VP.relax b.linLe_loose.le).map g = (step R b.loose B cash).map f := by
  rw [Ward.match_iff, premium_iso_vp, premium_iso_vp]
  erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  exact (reps _).map_injective.eq_iff

lemma premium_paid_vp (f : (ease R b B).obj X ⟶ (ease R b B).obj Y) :
    (badge X).Paid (badge Y) ((reps _).map f) ↔
      ∃ g : (step R b B cash).obj X ⟶ (step R b B cash).obj Y,
        (VP.relax b.linLe_loose.le).map g = (step R b.loose B cash).map f := by
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨g, rfl⟩ := (reps _).map_surjective
      (show (reps _).obj ((step R b B cash).obj X) ⟶
        (reps _).obj ((step R b B cash).obj Y) from k)
    exact ⟨g, (premium_match_vp ..).mp h⟩
  · rintro ⟨g, h⟩
    exact ((premium_match_vp ..).mpr h).paid

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
