module

public import OAI.NumberTheory.BSD.C12.Diag.Ops
public import OAI.NumberTheory.BSD.C09.Chart.Subquot

/-!
# Restricting diagrams to a subquotient

If the endpoints are witnessed we can create a diagram for this
interval, with compatible witnesses, inheriting validity.
Also good maps that induce subquotient maps descend.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.Deck.Screen.Rep
open AC Function

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
variable {X Y X' Y' Z : s.B.G.Obj}

/-- Restriction along a subquotient: decorate its span, with strict arrows. -/
def Restricts (r : s.Rep f X) (t : s.Rep f Y) (q : X.Subquot Y) : Prop :=
  ∃ u : s.Rep f q.span, u.Embeds r q.incl ∧ u.Projects t q.proj

variable {r : s.Rep f X} {t : s.Rep f Y} {v : s.Rep f Z}
variable {q : X.Subquot Y}

theorem Restricts.rotate (h : r.Restricts t q) (z) :
    (r.rotate z).Restricts (t.rotate z) q := by
  obtain ⟨_, i, p⟩ := h
  exact ⟨_, i.rotate z, p.rotate z⟩

variable [s.Rules f]

namespace Witness

theorem exists_embeds {g : Y ⟶ₒ X} (hw : r.Witness g.range) (hg : Injective g) :
    ∃ t : s.Rep f Y, t.Embeds r g ∧ ∀ {b}, r.Valid b → t.Valid b := by
  obtain ⟨m, i, hm⟩ := hw.exists_sub
  let e := g.subIso hg rfl
  have he : (m.rebase e.symm).Embeds m e.hom := by
    simpa only [Iso.symm_symm] using (m.goodIso_rebase e.symm).symm.embeds
  refine ⟨m.rebase e.symm, ?_, fun hr => (hm hr).rebase _⟩
  have eq : g.range.incl.comp e.hom = g := Hom.ext (g.incl_subIso hg rfl)
  have := i.comp he
  rwa [eq] at this

theorem exists_projects {g : X ⟶ₒ Y} (hw : r.Witness g.ker) (hg : Surjective g) :
    ∃ t : s.Rep f Y, r.Projects t g ∧ ∀ {b}, r.Valid b → t.Valid b := by
  obtain ⟨m, p, hm⟩ := hw.exists_quot
  let e := g.quotIso hg rfl
  refine ⟨m.rebase e, ?_, fun hr => (hm hr).rebase _⟩
  have eq : e.hom.comp g.ker.proj = g := Hom.ext (g.quotIso_proj hg rfl)
  have := (m.goodIso_rebase e).projects.comp p
  rwa [eq] at this

end Witness

/-- If endpoints are witnessed we can restrict, preserving validity. -/
theorem exists_restricts (r : s.Rep f X) (q : X.Subquot Y)
    (hl : r.Witness (q.pull ⊥)) (hu : r.Witness (q.pull ⊤)) :
    ∃ t : s.Rep f Y, r.Restricts t q ∧ ∀ {b}, r.Valid b → t.Valid b := by
  rw [Subquot.pull, Hom.comap_top, Hom.map_top] at hu
  obtain ⟨m, i, hm⟩ := hu.exists_embeds q.incl_injective
  rw [Subquot.pull, i.witness_map_iff, Hom.comap_bot] at hl
  obtain ⟨t, p, ht⟩ := hl.exists_projects q.proj_surjective
  exact ⟨t, ⟨m, i, p⟩, fun h => ht (hm h)⟩

namespace Restricts

theorem witness_iff (h : r.Restricts t q) (V : Y.Cut) :
    r.Witness (q.pull V) ↔ t.Witness V := by
  obtain ⟨_, i, p⟩ := h
  rw [Subquot.pull, i.witness_map_iff, p.witness_comap_iff]

theorem witness_bot (h : r.Restricts t q) : r.Witness (q.pull ⊥) :=
  (h.witness_iff _).mpr (Witness.bot t)

theorem witness_top (h : r.Restricts t q) : r.Witness (q.pull ⊤) :=
  (h.witness_iff _).mpr (Witness.top t)

/-- Can use any span representing `q`. -/
theorem mk' {i : Z ⟶ₒ X} {p : Z ⟶ₒ Y}
    (hi : v.Embeds r i) (hp : v.Projects t p)
    (h : ∀ x y, q.r x y ↔ ∃ z, i z = x ∧ p z = y) :
    r.Restricts t q := by
  let g := i.prod p
  have hginj : Injective g := fun _ _ h => hi.injective (congrArg Prod.fst h)
  have hg : g.range = q.r.cut := by
    ext a
    rw [Hom.mem_range]
    apply Iff.trans _ (h a.1 a.2).symm
    exact exists_congr fun _ => Prod.ext_iff
  let e : Z ≅ₒ q.span := g.subIso hginj hg
  have hg' (a) : g (e.symm a) = q.r.cut.incl a :=
    (g.incl_subIso ..).symm.trans (congrArg _ (e.apply_symm_apply a))
  have ei : i.comp e.symm.hom = q.incl := Hom.ext fun a => congrArg Prod.fst (hg' a)
  have ep : p.comp e.symm.hom = q.proj := Hom.ext fun a => congrArg Prod.snd (hg' a)
  have he := (v.goodIso_rebase e).symm
  exact ⟨v.rebase e, ei ▸ hi.comp he.embeds, ep ▸ hp.comp he.projects⟩

theorem ofSpan {i : Z ⟶ₒ X} {p : Z ⟶ₒ Y}
    (hi : v.Embeds r i) (hp : v.Projects t p) :
    r.Restricts t (.ofSpan i p hi.injective hp.surjective) :=
  mk' hi hp (fun _ _ => Subquot.ofSpan_r ..)

theorem refl (r : s.Rep f X) : r.Restricts r (.refl X) :=
  mk' (.id r) (.id r) (fun _ _ =>
    ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, a, b⟩ => a.symm.trans b⟩)

end Restricts

theorem Embeds.restricts {i : Y ⟶ₒ X} (h : t.Embeds r i) :
    r.Restricts t (.mono i h.injective) :=
  .mk' h (.id t) (fun _ y =>
    ⟨fun h => ⟨y, h, rfl⟩, by rintro ⟨_, rfl, rfl⟩; rfl⟩)

theorem Projects.restricts {p : X ⟶ₒ Y} (h : r.Projects t p) :
    r.Restricts t (.epi p h.surjective) :=
  .mk' (.id r) h (fun x _ =>
    ⟨fun h => ⟨x, rfl, h⟩, by rintro ⟨_, rfl, rfl⟩; rfl⟩)

theorem GoodIso.restricts {e : X ≅ₒ Y} (h : r.GoodIso t e) :
    r.Restricts t (.iso e) := h.projects.restricts

namespace Restricts

variable {r' : s.Rep f X'} {t' : s.Rep f Y'} {q' : X'.Subquot Y'}

theorem congr {e : X ≅ₒ X'} {d : Y ≅ₒ Y'} (h : r.Restricts t q)
    (he : r.GoodIso r' e) (hd : t.GoodIso t' d)
    (sq : q.SqIso q' e d) : r'.Restricts t' q' := by
  obtain ⟨_, i, p⟩ := h
  apply mk' (he.embeds.comp i) (hd.projects.comp p)
  intro x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := d.surjective y
  rw [← sq, q.r_iff]
  exact exists_congr fun _ => and_congr e.injective.eq_iff.symm d.injective.eq_iff.symm

/-- Descend good arrows along arbitrary subquotients. -/
theorem good {g : X ⟶ₒ X'} {k : Y ⟶ₒ Y'}
    (h : r.Restricts t q) (h' : r'.Restricts t' q')
    (hg : r.Good r' g) (sq : q.Sq q' g k) : t.Good t' k := by
  obtain ⟨u, i, p⟩ := h
  obtain ⟨u', i', p'⟩ := h'
  let l : q.span ⟶ₒ q'.span :=
    ((g.comp q.incl).prod (k.comp q.proj)).restrict q'.r.cut (by
      intro _ h
      obtain ⟨a, rfl⟩ := Hom.mem_range.mp h
      exact sq (q.incl_proj a))
  have hl : u.Good u' l := i'.cancel_good (hg.comp i.good)
  exact p.cancel_good (p'.good.comp hl)

theorem goodIso {e : X ≅ₒ X'} {d : Y ≅ₒ Y'}
    (h : r.Restricts t q) (h' : r'.Restricts t' q')
    (he : r.GoodIso r' e) (sq : q.SqIso q' e d) : t.GoodIso t' d :=
  ⟨h.good h' he.hom sq.hom, h'.good h he.inv sq.symm.hom⟩

theorem unique {t' : s.Rep f Y} (h : r.Restricts t q) (h' : r.Restricts t' q) :
    t.GoodIso t' (.refl Y) :=
  h.goodIso h' (.refl r) (fun _ _ => Iff.rfl)

end Restricts

end OAI.NumberTheory.BSD.Deck.Screen.Rep
