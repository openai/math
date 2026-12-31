module

public import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.Naturals
public import OAI.NumberTheory.Langlands.ATBasic

/-!
# Linking diagrams

For transporting structures along fully faithful restriction.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C D C' D' C'' D'' C''' D''' : Ac}

/-- Functors forming a commuting square, up to natural isomorphism. -/
structure Link (i : AF C D) (j : AF C' D') (f : AF C C') (g : AF D D') where
  cmp : AI (i.seq g) (f.seq j)

namespace Link

variable {i : AF C D} {j : AF C' D'} {k : AF C'' D''} {l : AF C''' D'''}
  {f f' f'' : AF C C'} {g g' g'' : AF D D'}
  {u u' : AF C' C''} {v v' : AF D' D''}

def id (i : AF C D) : Link i i (AF.id C) (AF.id D) := ⟨AI.refl i⟩

def seq (p : Link i j f g) (q : Link j k u v) : Link i k (f.seq u) (g.seq v) :=
  ⟨(p.cmp.post v).trans (q.cmp.pre f)⟩

theorem ext {p q : Link i j f g} (h : ∀ X, (p.cmp.app X).hom = (q.cmp.app X).hom) : p = q := by
  cases p; cases q
  congr 1
  exact AI.ext h

theorem seq_hom (p : Link i j f g) (q : Link j k u v) (X) :
    ((p.seq q).cmp.app X).hom = v.map (p.cmp.app X).hom ≫ₐ (q.cmp.app (f X)).hom := rfl

theorem id_seq (p : Link i j f g) : (id i).seq p = p := by
  refine ext fun X => ?_
  change g.map (aid _) ≫ₐ _ = _
  rw [map_aid, Mor.aid_seq]
  rfl

theorem seq_id (p : Link i j f g) : p.seq (id j) = p :=
  ext fun _ => Mor.seq_aid _

theorem seq_assoc {x : AF C'' C'''} {y : AF D'' D'''}
    (p : Link i j f g) (q : Link j k u v) (r : Link k l x y) :
    (p.seq q).seq r = p.seq (q.seq r) := by
  refine ext fun X => ?_
  rw [seq_hom, seq_hom, map_seq, Mor.seq_assoc]
  rfl

/-- Linked natural transformations. -/
def Rel (p : Link i j f g) (q : Link i j f' g') (α : AT f f') (β : AT g g') : Prop :=
  ∀ X, β.app (i X) ≫ₐ (q.cmp.app X).hom = (p.cmp.app X).hom ≫ₐ j.map (α.app X)

namespace Rel

variable {p : Link i j f g} {q : Link i j f' g'} {α : AT f f'} {β : AT g g'}

theorem seq {r : Link i j f'' g''} {γ : AT f' f''} {δ : AT g' g''}
    (h : Rel p q α β) (h' : Rel q r γ δ) : Rel p r (α.seq γ) (β.seq δ) := by
  intro X
  rw [AT.seq_app, Mor.seq_assoc, h', ← Mor.seq_assoc, h, Mor.seq_assoc, AT.seq_app, map_seq]

theorem post (h : Rel p q α β) (r : Link j k u v) :
    Rel (p.seq r) (q.seq r) (α.post u) (β.post v) := by
  intro X
  rw [AT.post_app, seq_hom, ← Mor.seq_assoc, ← map_seq, h, map_seq, Mor.seq_assoc]
  have e := r.cmp.natural (α.app X)
  dsimp only [seq_map] at e
  rw [e, seq_hom, Mor.seq_assoc, AT.post_app]

theorem pre {r : Link j k u v} {s : Link j k u' v'}
    {γ : AT u u'} {δ : AT v v'} (h : Rel r s γ δ) (p : Link i j f g) :
    Rel (p.seq r) (p.seq s) (γ.pre f) (δ.pre g) := by
  intro X
  rw [AT.pre_app, seq_hom, ← δ.natural_seq, seq_hom, Mor.seq_assoc, AT.pre_app]
  congr 1
  exact h (f X)

theorem on_image {α' : AT f f'} {β' : AT g g'}
    (h : Rel p q α β) (h' : Rel p q α' β') {X} (he : α.app X = α'.app X) :
    β.app (i X) = β'.app (i X) := by
  apply (q.cmp.app X).hom_isIso.cancel_right.mp
  rw [h, h', he]

theorem transfer {P : AF D D' → Prop} {α' : AT f f'} {β' : AT g g'}
    (h : Rel p q α β) (h' : Rel p q α' β') (hi : i.ExtendsNaturals P)
    (hg : P g) (hg' : P g') (he : ∀ X, α.app X = α'.app X) :
    ∀ Y, β.app Y = β'.app Y := by
  exact hi.eq hg hg' β β' (fun X => h.on_image h' (he X))

end Rel

theorem lift_iso {P : AF D D' → Prop} (p : Link i j f g) (q : Link i j f' g')
    (hi : i.ExtendsNaturals P) (hg : P g) (hg' : P g') (α : AI f f') :
    ∃ β : AI g g', Rel p q α.hom β.hom := by
  obtain ⟨β, e⟩ := hi.lift_iso hg hg' (p.cmp.trans ((α.post j).trans q.cmp.symm))
  refine ⟨β, fun X => ?_⟩
  rw [AI.hom_app, e, AI.trans_app, AI.trans_app, AI.symm_app,
    IsoA.trans_hom, IsoA.trans_hom, Mor.seq_assoc, Mor.seq_assoc, IsoA.symm_hom,
    IsoA.inv_hom, Mor.seq_aid]
  rfl

end Link
end OAI.NumberTheory.Langlands.AF
