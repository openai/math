module
public import OAI.NumberTheory.BSD.AG.Stage.Basic
public import OAI.NumberTheory.BSD.AG.Nary.Product
public import OAI.NumberTheory.BSD.FParts

/-!
# Stage of a disjoint union

Partition a scope into disjoint scopes. The stage is the product of
the factor stages over Spec A; the projections are `stage.resize`.
-/

public section

namespace OAI.NumberTheory.BSD
open AG RankCircuits.EC

theorem FParts.isPi {ι : Type} {s : ι → Scope} {J : Scope} (h : FParts s J)
    (E : Geo) (A : Type) [CommRing A] (t : Bool) :
    IsPi A (fun i => stage.resize E A t J (s i)) where
  «over» _ := stage.resize_isOver
  lifts {T} _ u hu := by
    choose k hk using fun j : J => (h.mem _).mp j.property
    let get (j : J) (i : ι) :=
      (power.get E t (s i) j.val).comp ((stage.snd E A t _).comp (u i))
    let w : Hom T (stage E A t J) :=
      (AG.base A T).pair (Hom.pi fun j => get j (k j))
    have hw (i) : (stage.resize E A t J (s i)).comp w = u i := by
      refine Hom.ext _ _ fun x => Prod.ext ?_ (funext fun a => ?_)
      · exact congrArg (fun m => m x) ((isOver_iff ..).mp (hu i)).symm
      · change power.get E t J a.val (w x).2 = _
        let j : J := ⟨a.val, h.sub i a.property⟩
        rw [power.get_apply _ (h.sub i a.property)]
        change get j (k j) x = _
        rw [h.unique (hk j) a.property]
        exact power.get_apply _ a.property
    refine ⟨w, ⟨(isOver_iff ..).mpr rfl, hw⟩, ?_⟩
    rintro v ⟨hv, hv'⟩
    refine stage.hom_ext ((isOver_iff ..).mp hv) ?_
    intro a ha q
    obtain ⟨i, hi⟩ := (h.mem _).mp ha
    rw [← stage.coordQ_comp_resize hi, Hom.comp_assoc, Hom.comp_assoc, hw, hv']

theorem FParts₂.isProd {s r J : Scope} (h : FParts₂ s r J)
    (E : Geo) (A : Type) [CommRing A] (t : Bool) :
    IsProd A (stage.resize E A t J s) (stage.resize E A t J r) :=
  have g : FParts (Bool.rec s r) J := bool_iff.mpr h
  (isPi_bool_iff ..).mp (g.isPi E A t)

end OAI.NumberTheory.BSD
