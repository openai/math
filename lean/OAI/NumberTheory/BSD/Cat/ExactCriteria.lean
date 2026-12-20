module
public import OAI.NumberTheory.BSD.Cat.LinkCoherence

/-!
# Criteria for exactness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom
variable {C : Stage} {W X Y Z : C.Obj} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}

namespace LExact
variable (h : f.LExact g)

def iso : X ≅ₒ g.ker.sub := f.subIso h.injective h.exact.range

@[simp] theorem incl_iso (a) : g.ker.incl (h.iso a) = f a := rfl

def lift (k : W ⟶ₒ Y) (z : g ∘ₒ k = 0) : W ⟶ₒ X :=
  h.iso.symm.hom ∘ₒ k.restrict _ (range_le_ker.mpr z)

@[simp] theorem comp_lift (k : W ⟶ₒ Y) (z : g ∘ₒ k = 0) :
    f ∘ₒ h.lift k z = k := by
  ext a
  rw [comp_apply, ← h.incl_iso]
  simp [lift]

def compareIso {f' : W ⟶ₒ Y} (h' : f'.LExact g) : X ≅ₒ W :=
  h.iso.trans h'.iso.symm

@[simp] theorem comp_compareIso {f' : W ⟶ₒ Y} (h' : f'.LExact g) :
    f' ∘ₒ (h.compareIso h').hom = f := by
  ext a
  rw [comp_apply, ← h'.incl_iso]
  simp [compareIso]

end LExact

namespace RExact
variable (h : f.RExact g)

def iso : f.range.quot ≅ₒ Z := g.quotIso h.surjective h.exact.range.symm

@[simp] theorem iso_proj (a) : h.iso (f.range.proj a) = g a := rfl

@[simp] theorem iso_symm_apply (a) : h.iso.symm (g a) = f.range.proj a := by
  rw [← h.iso_proj,Iso.symm_apply_apply]

def desc (k : Y ⟶ₒ W) (z : k ∘ₒ f = 0) : Z ⟶ₒ W :=
  k.descend _ (range_le_ker.mpr z) ∘ₒ h.iso.symm.hom

@[simp] theorem desc_comp (k : Y ⟶ₒ W) (z : k ∘ₒ f = 0) :
    h.desc k z ∘ₒ g = k := by ext; simp [desc]

def compareIso {g' : Y ⟶ₒ W} (h' : f.RExact g') : Z ≅ₒ W :=
  h.iso.symm.trans h'.iso

@[simp] theorem compareIso_comp {g' : Y ⟶ₒ W} (h' : f.RExact g') :
    (h.compareIso h').hom ∘ₒ g = g' := by ext; simp [compareIso]

end RExact

theorem exact_comp_left {i : Z ⟶ₒ W} (hi : Function.Injective i) :
    f.Exact (i ∘ₒ g) ↔ f.Exact g := by
  unfold Exact
  rw [ker_comp, ker_eq_bot.mpr hi, comap_bot]

theorem exact_comp_right {p : W ⟶ₒ X} (hp : Function.Surjective p) :
    (f ∘ₒ p).Exact g ↔ f.Exact g := by
  unfold Exact
  rw [range_comp, range_eq_top.mpr hp, map_top]

theorem LExact.precomp {p : W ⟶ₒ X} (h : f.LExact g) (hp : Function.Bijective p) :
    (f ∘ₒ p).LExact g :=
  ⟨h.injective.comp hp.1, (exact_comp_right hp.2).mpr h.exact⟩

theorem LExact.postcomp {i : Z ⟶ₒ W} (h : f.LExact g) (hi : Function.Injective i) :
    f.LExact (i ∘ₒ g) :=
  ⟨h.injective,(exact_comp_left hi).mpr h.exact⟩

theorem RExact.precomp {p : W ⟶ₒ X} (h : f.RExact g) (hp : Function.Surjective p) :
    (f ∘ₒ p).RExact g :=
  ⟨(exact_comp_right hp).mpr h.exact,h.surjective⟩

theorem RExact.postcomp {i : Z ⟶ₒ W} (h : f.RExact g) (hi : Function.Bijective i) :
    f.RExact (i ∘ₒ g) :=
  ⟨(exact_comp_left hi.1).mpr h.exact,hi.2.comp h.surjective⟩

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun
open Obj

variable {C D E : Stage} {F : AddFun C D}

theorem LExact.of_exists
    (h : ∀ {Y Z : C.Obj} (g : Y ⟶ₒ Z), ∃ X, ∃ f : X ⟶ₒ Y,
      f.LExact g ∧ (F.map f).LExact (F.map g)) :
    F.LExact where
  map_lexact {X Y Z f g} hf := by
    obtain ⟨W,p,hp,t⟩ := h g
    have u := t.precomp (F.map_bijective (hf.compareIso hp).bijective)
    rwa [← F.map_comp,Hom.LExact.comp_compareIso] at u

theorem RExact.of_exists
    (h : ∀ {X Y : C.Obj} (f : X ⟶ₒ Y), ∃ Z, ∃ g : Y ⟶ₒ Z,
      f.RExact g ∧ (F.map f).RExact (F.map g)) :
    F.RExact where
  map_rexact {X Y Z f g} hg := by
    obtain ⟨W,p,hp,t⟩ := h f
    have u := t.postcomp (F.map_bijective (hp.compareIso hg).bijective)
    rwa [← F.map_comp,Hom.RExact.compareIso_comp] at u

theorem LExact.of_cut
    (h : ∀ {X : C.Obj} (U : X.Cut), (F.map U.incl).LExact (F.map U.proj)) :
    F.LExact := by
  apply LExact.of_exists
  intro Y Z g
  refine ⟨_,_,g.lexact_ker,?_⟩
  have t := ((h g.ker).postcomp (F.map_bijective g.isoRange.bijective).1).postcomp
    (h g.range).injective
  rw [← F.map_comp, ← F.map_comp] at t
  exact t

theorem RExact.of_cut
    (h : ∀ {X : C.Obj} (U : X.Cut), (F.map U.incl).RExact (F.map U.proj)) :
    F.RExact := by
  apply RExact.of_exists
  intro X Y f
  refine ⟨_,_,f.rexact_range,?_⟩
  have t := ((h f.range).precomp (F.map_bijective f.isoRange.bijective).2).precomp
    (h f.ker).surjective
  rw [← F.map_comp, ← F.map_comp] at t
  exact t

theorem Exact.of_cut
    (h : ∀ {X : C.Obj} (U : X.Cut), (F.map U.incl).Short (F.map U.proj)) :
    F.Exact where
  toLExact := LExact.of_cut (fun U => (h U).lexact)
  toRExact := RExact.of_cut (fun U => (h U).rexact)

theorem Exact.of_short
    (h : ∀ {X Y Z : C.Obj} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z},
      f.Short g → (F.map f).Short (F.map g)) :
    F.Exact :=
  Exact.of_cut (fun U => h U.short)

namespace Link
variable {X Y Z : C.Obj} {x y z : D.Obj}
variable {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} {f' : x ⟶ₒ y} {g' : y ⟶ₒ z}
variable (l : F.Link X x) (m : F.Link Y y) (n : F.Link Z z)

theorem map_lexact [F.LExact] (h : f.LExact g) : (l.map m f).LExact (m.map n g) :=
  (l.rel_map m _).lexact (m.rel_map n _) h

theorem map_rexact [F.RExact] (h : f.RExact g) : (l.map m f).RExact (m.map n g) :=
  (l.rel_map m _).rexact (m.rel_map n _) h

/-- Forget F and regard the link just as an identification in D. -/
def forget : (AddFun.id D).Link (F.obj X) x := ⟨l.iso⟩

variable {l m n}

namespace relHom

theorem forget (h : l.relHom m f f') :
    l.forget.relHom m.forget (F.map f) f' := h

theorem map_injective_iff (h : l.relHom m f f') :
    Function.Injective (F.map f) ↔ Function.Injective f' :=
  ⟨h.forget.injective,h.forget.reflect_injective⟩

theorem map_surjective_iff (h : l.relHom m f f') :
    Function.Surjective (F.map f) ↔ Function.Surjective f' :=
  ⟨h.forget.surjective,h.forget.reflect_surjective⟩

theorem map_exact_iff (h : l.relHom m f f') (k : m.relHom n g g') :
    (F.map f).Exact (F.map g) ↔ f'.Exact g' :=
  ⟨h.forget.exact k.forget,h.forget.reflect_exact k.forget⟩

theorem map_lexact_iff (h : l.relHom m f f') (k : m.relHom n g g') :
    (F.map f).LExact (F.map g) ↔ f'.LExact g' :=
  and_congr h.map_injective_iff (h.map_exact_iff k)

theorem map_rexact_iff (h : l.relHom m f f') (k : m.relHom n g g') :
    (F.map f).RExact (F.map g) ↔ f'.RExact g' :=
  and_congr (h.map_exact_iff k) k.map_surjective_iff

theorem map_short_iff (h : l.relHom m f f') (k : m.relHom n g g') :
    (F.map f).Short (F.map g) ↔ f'.Short g' :=
  and_congr h.map_injective_iff (h.map_rexact_iff k)

end relHom

theorem relCut.forget {U : X.Cut} {u : x.Cut} (h : l.relCut U u) :
    l.forget.relCut (F.cut U) u := by
  have e : (AddFun.id D).cut (F.cut U) = F.cut U := Cut.range_incl _
  unfold relCut cut
  rw [e]
  exact h

end Link

namespace NatIso
variable {G : AddFun C D}

def link (e : F.NatIso G) (X : C.Obj) : F.Link X (G.obj X) := ⟨e.app X⟩

theorem rel_map (e : F.NatIso G) {X Y} (f : X ⟶ₒ Y) :
    (link e X).relHom (link e Y) f (G.map f) :=
  (Link.relHom_iff _ _).mpr (e.naturality f)

theorem rel_cut (e : F.NatIso G) {X} (U : X.Cut) :
    (e.link X).relCut U (G.cut U) :=
  (G.root_rel_cut U).pull e

theorem lexact (e : F.NatIso G) [F.LExact] : G.LExact where
  map_lexact h := (e.rel_map _).lexact (e.rel_map _) h

theorem rexact (e : F.NatIso G) [F.RExact] : G.RExact where
  map_rexact h := (e.rel_map _).rexact (e.rel_map _) h

theorem exact (e : F.NatIso G) [F.LExact] [F.RExact] : G.Exact where
  toLExact := e.lexact
  toRExact := e.rexact

theorem faithful (e : F.NatIso G) [F.Faithful] : G.Faithful where
  injective_map := fun h => ((e.rel_map _).eq_iff (e.rel_map _)).mp h

theorem vol (e : F.NatIso G) [F.Vol] : G.Vol where
  vol_obj X := (e.link X).vol

end NatIso

variable (K : AddFun D E)

theorem LExact.of_comp [K.Faithful] (h : (K.comp F).LExact) : F.LExact where
  map_lexact h' :=
    have e := (K.comp F).map_lexact h'
    ⟨K.reflect_injective e.injective,K.reflect_exact e.exact⟩

theorem RExact.of_comp [K.Faithful] (h : (K.comp F).RExact) : F.RExact where
  map_rexact h' :=
    have e := (K.comp F).map_rexact h'
    ⟨K.reflect_exact e.exact,K.reflect_surjective e.surjective⟩

theorem Exact.of_comp [K.Faithful] (h : (K.comp F).Exact) : F.Exact where
  toLExact := LExact.of_comp K h.toLExact
  toRExact := RExact.of_comp K h.toRExact

theorem Faithful.of_comp (h : (K.comp F).Faithful) : F.Faithful where
  injective_map := fun e => (K.comp F).injective_map (congrArg K.map e)

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
