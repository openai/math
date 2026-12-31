module

public import OAI.NumberTheory.Langlands.DG.Stem.Bay

/-!
# Bounded quotient embeds fully faithfully
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Stem.Bay

open CategoryTheory DGCat Filter


open Limits

section

variable {A B C : TriCat} {q : A ⥤ B} {neg : A → Prop}

-- As Fractions.equivalence, without requiring essential surjectivity.
private lemma rich (h : Fractions neg q) {F : B ⥤ C} [F.Additive] (ex : TriCat.Exact F)
    {p : A ⥤ C} (e : q ⋙ F ≅ p) (k : HasRoofs p)
    (detect : ∀ X, IsZero (p.obj X) → neg X) :
    F.Full ∧ F.Faithful := by
  have r X (w : IsZero (F.obj X)) : IsZero X := by
    obtain ⟨X,⟨i⟩⟩ := h.essSurj.mem_essImage X
    apply IsZero.of_iso _ i.symm
    exact h.isZero_iff.mpr (detect X (w.of_iso ((e.app X).symm ≪≫ F.mapIso i)))
  have k' : HasRoofs (q ⋙ F) := by
    intro X Y f
    obtain ⟨Z,s,g,z,a⟩ := k ((e.app X).inv ≫ f ≫ (e.app Y).hom)
    refine ⟨Z,s,g,?_,?_⟩
    · rw [← Category.comp_id ((q ⋙ F).map s), ← (e.app X).hom_inv_id, ← Category.assoc,
        show (e.app X).hom = e.hom.app X from rfl, e.hom.naturality]
      infer_instance
    · rw [← cancel_epi (e.inv.app Z), ← e.inv.naturality, ← Category.assoc,
        ← e.inv.naturality, Category.assoc, ← a]
      simp
  have : F.Full := by
    constructor
    intro X Y f
    obtain ⟨X,⟨i⟩⟩ := h.essSurj.mem_essImage X
    obtain ⟨Y,⟨j⟩⟩ := h.essSurj.mem_essImage Y
    obtain ⟨Z,s,g,is,hg⟩ := k' (F.map i.hom ≫ f ≫ F.map j.inv)
    change F.map (q.map s) ≫ F.map i.hom ≫ f ≫ F.map j.inv = F.map (q.map g) at hg
    have := ex.reflect_isIso_of_isZero r (q.map s) is
    refine ⟨i.inv ≫ inv (q.map s) ≫ q.map g ≫ j.hom, ?_⟩
    simp [← hg, Category.assoc]

  exact ⟨this,ex.faithful_of_reflects r⟩

end

variable {I : Type} {U : UFrame I} (b : Bay U)

abbrev cast : Strict b.standard.pre b.germ :=
  (project U.f b.C).comp b.standard.inc

lemma cast_full : b.cast.h.Full := by
  have : (project U.f b.C).h.Full := ⟨fun {X Y} => out_surj ((project _ _).obj X) ((project _ _).obj Y)⟩
  have : b.standard.inc.h.Full := ⟨fun {X Y} f => by
    obtain ⟨f,rfl⟩ := (pi b.C).π_surjective f
    exact ⟨b.standard.pre.π f,b.standard.inc.h_map_π _⟩⟩
  unfold cast
  rw [Strict.comp_h]
  infer_instance

variable [RoofLaw]

lemma bulk_left {X Y : b.germ.Obj} (f : X ⟶ Y) (h : IsIso (b.sail.h.map f)) (y : b.Bulk Y) :
    b.Bulk X := by
  obtain ⟨_,_,t⟩ := b.germ.triCat.cone f
  exact b.bulk_stable.left t.ext y (b.verdier.isZero_iff.mp ((b.sail.exact t).iso₁_iff.mp h)).1

lemma cast_roofs : HasRoofs (b.cast.h ⋙ b.sail.h) := by
  intro X Y f
  obtain ⟨Z,s,g,z,a⟩ := b.verdier.roof (X := b.cast.h.obj X) (Y := b.cast.h.obj Y) f
  let T : b.standard.pre.Obj := ⟨Z,b.bulk_left s z X.2⟩
  have := b.cast_full
  obtain ⟨s',hs⟩ := b.cast.h.map_surjective (X := T) s
  obtain ⟨g',hg⟩ := b.cast.h.map_surjective (X := T) g
  refine ⟨T,s',g',?_,?_⟩
  · change IsIso (b.sail.h.map (b.cast.h.map _))
    exact (congrArg (fun k => IsIso (b.sail.h.map k)) hs).symm.mp z
  · exact (congrArg (fun k => b.sail.h.map k ≫ f) hs).trans
      (a.trans (congrArg (fun k => b.sail.h.map k) hg.symm))

structure Rainbow (d : Enh b.sea b.sky) : Prop where
  bridge : Nonempty (d.comp b.standard.q ≅ b.sail.comp b.cast.enh)
  full : d.h.Full
  faithful : d.h.Faithful

variable [BUP.Law] [U.CI]

lemma exists_rainbow : ∃ d, b.Rainbow d := by
  have := b.matchNow.valid.pre_stable
  have k (X : b.standard.pre.Obj) :
      IsZero ((b.sail.comp b.cast.enh).ob X) ↔ b.standard.kernel X :=
    (@b.verdier.isZero_iff _).trans ⟨fun t => t.2,fun h => ⟨X.2,h⟩⟩
  have h := b.matchNow.valid.verdier
  obtain ⟨d,⟨e⟩⟩ := h.desc (b.sail.comp b.cast.enh) (fun X => (k X).mpr)
  have g := underlyingIso e
  rw [Obj.comp_h,Obj.comp_h,Strict.enh_h] at g
  obtain ⟨p,q⟩ := rich (A := b.standard.pre.triCat) (B := b.sea.triCat) (C := b.sky.triCat)
    h.toFractions d.exact g b.cast_roofs (fun X => (k X).mp)
  exact ⟨d,⟨e⟩,p,q⟩

/-- Canonical fully faithful embedding into the ambient quotient. -/
def arch := b.exists_rainbow.choose

theorem rainbow : b.Rainbow b.arch := b.exists_rainbow.choose_spec

instance : b.arch.h.Full := b.rainbow.full
instance : b.arch.h.Faithful := b.rainbow.faithful

def arc : b.standard.q.h ⋙ b.arch.h ≅ b.cast.h ⋙ b.sail.h := by
  have g := underlyingIso b.rainbow.bridge.some
  rw [Obj.comp_h,Obj.comp_h,Strict.enh_h] at g
  exact g

end OAI.NumberTheory.Langlands.DG.Stem.Bay
