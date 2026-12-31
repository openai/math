module

public import OAI.NumberTheory.Langlands.PlayLaws

/-!
# Extension from the heart: action data

Formal step used for the coefficient category. A hypothesis `Records`
expresses full faithfulness for transformations out of a category,
by restriction to a core, for functors landing at the core in a given
range.

If we have this for endofunctors landing in the image of the core, any
coherent action on the core extends to a coherent play, provided each
actor extends individually.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.DG
open _root_.CategoryTheory
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {C : Ac.{0}} {D E : DGCat.{0}} [Stable D] [Stable E]
  (i : AF C D.triCat.ac) (P : Enh D E → Prop)

/-- The core records all enhanced transformations between functors
in a given class. -/
structure Records : Prop where
  inj {F G} : P F → P G → ∀ {u v : F ⟶ G}, (∀ x, atV u (i x) = atV v (i x)) → u = v
  surj {F G} : P F → P G →
    ∀ t : AT (i.seq (acFunctor F.h)) (i.seq (acFunctor G.h)),
      ∃ u : F ⟶ G, ∀ x, atV u (i x) = t.app x

namespace Records

variable {i P} (r : Records i P)

section
variable {f g : AF D.triCat.ac E.triCat.ac} {F : OverAF f} {G : OverAF g}
  (hf : P F.enh) (hg : P G.enh)

include r hf hg

lemma lift (t : AT (i.seq f) (i.seq g)) :
    ∃ u : F.enh ⟶ G.enh, ∀ x, atV u (i x) = t.app x :=
  r.surj hf hg ⟨t.app, fun a => by
    have h := t.natural a
    rw [AF.seq_map, AF.seq_map, ← F.map_eq, ← G.map_eq] at h
    exact h⟩

lemma ai (t : AI (i.seq f) (i.seq g)) :
    ∃ u : F.enh ≅ G.enh, ∀ x, atV u.hom (i x) = t.hom.app x := by
  obtain ⟨u,hu⟩ := r.lift hf hg t.hom
  obtain ⟨v,hv⟩ := r.lift hg hf t.inv
  refine ⟨⟨u,v,r.inj hf hf (fun x => ?_),r.inj hg hg (fun x => ?_)⟩,hu⟩
  · erw [atV_comp,hu,hv,atV_id]
    exact (t.app x).hom_inv
  · erw [atV_comp,hv,hu,atV_id]
    exact (t.app x).inv_hom

lemma iso (t : AI (i.seq f) (i.seq g)) : Nonempty (F.enh ≅ G.enh) :=
  (r.ai hf hg t).nonempty

end
end Records

def Returns (F : Enh D D) : Prop :=
  ∀ x, ∃ y, Nonempty (F.ob (i x) ≅ (i y : D.Obj))

lemma returns_one : Returns i D.eta :=
  fun x => ⟨x,⟨Iso.refl _⟩⟩

variable {i}

lemma Returns.seq {F G : Enh D D} (hf : Returns i F) (hg : Returns i G) :
    Returns i (G.comp F) := by
  intro x
  obtain ⟨y,⟨e⟩⟩ := hf x
  obtain ⟨z,⟨d⟩⟩ := hg y
  exact ⟨z,⟨G.h.mapIso e ≪≫ d⟩⟩

namespace Records
variable (r : Records i (Returns i))

section
variable {f g : AF D.triCat.ac D.triCat.ac} (F : OverAF f) (G : OverAF g)
  {k l : AF C C} (p : i.Link i k f) (q : i.Link i l g)

include p in
lemma returns : Returns i F.enh :=
  fun x => ⟨k x, ⟨(p.cmp.app x).untri⟩⟩

/-- The required arrow values at the core. -/
def ask (a : AT k l) : AT (i.seq f) (i.seq g) :=
  p.cmp.hom.seq ((a.post i).seq q.cmp.inv)

lemma satisfies {a : AT k l} {t : AT f g}
    (h : ∀ x, t.app (i x) = (ask p q a).app x) : p.Rel q a t := by
  intro x
  simp [h, ask]

include r

lemma between (a : AT k l) :
    ∃ u : F.enh ⟶ G.enh, ∀ x, atV u (i x) = (ask p q a).app x :=
  r.lift (returns F p) (returns G q) _

lemma betweenIso (a : AI k l) :
    ∃ u : F.enh ≅ G.enh, ∀ x, atV u.hom (i x) = (ask p q a.hom).app x :=
  r.ai (returns F p) (returns G q)
    (p.cmp.trans ((a.post i).trans q.cmp.symm))

end

variable {A : Ac.{0}} [Tensor A]
  (s : ActionA C A) (F : A → Enh D D)
  (link : ∀ a, i.Link i (s.orch.obj a) (acFunctor (F a).h))
include r link
open OverAF

lemma map {a b} (f : Mor a b) :
    ∃ u : F a ⟶ F b, ∀ x, atV u (i x) =
      (ask (link a) (link b) (s.orch.map f)).app x :=
  r.between (basic (F a)) (basic (F b)) _ _ _

lemma assoc (a b) :
    ∃ u : (F b).comp (F a) ≅ F (a ⊗ₒ b), ∀ x, atV u.hom (i x) =
      (ask ((link a).seq (link b)) (link _) (s.orch.assoc a b).hom).app x :=
  r.betweenIso ((basic (F a)).seq (basic (F b))) (basic (F _)) _ _ _

lemma unit :
    ∃ u : F (tUnit A) ≅ D.eta, ∀ x, atV u.hom (i x) =
      (ask (link _) (.id _) s.orch.unit.hom).app x :=
  r.betweenIso (basic (F _)) (.id D) _ _ _

def parts : Play.Parts F :=
  ⟨fun f => (r.map s F link f).choose,
    fun a b => (r.assoc s F link a b).choose,
    (r.unit s F link).choose⟩

def bridge : s.orch.Bridge (r.parts s F link).orch i where
  square := link
  map f := satisfies _ _ (r.map s F link f).choose_spec
  assoc a b := satisfies _ _ (r.assoc s F link a b).choose_spec
  unit := satisfies _ _ (r.unit s F link).choose_spec

omit link in
lemma extend (hs : s.Coherent)
    (h : ∀ a, ∃ G : Enh D D, Nonempty (i.Link i (s.right a) (acFunctor G.h))) :
    ∃ t : Play D A, t.Coherent ∧ Nonempty (s.ModData t.action i) := by
  choose F hp using h
  let p := fun a => (hp a).some
  refine (r.parts s F p).lift s hs i (r.bridge s F p) (Returns i) (returns_one _) ?_
    (fun a b => a.seq b) r.inj
  intro a
  exact returns (basic (F a)) (p a)

end Records
end OAI.NumberTheory.Langlands.DG
