module

public import OAI.NumberTheory.BSD.C06.Decor.Form
public import OAI.NumberTheory.BSD.C06.Decor.Propagation
import OAI.NumberTheory.BSD.AG.VB.Subquot

/-!
# Integral transformations on a cogenerating family

For (possibly non-exact) forms, integrality can be detected on a
cogenerating family. Likewise for allowed arrows on decorated lifts.
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD
open AG

variable {S : LexChart} {A : AC} {F G : LexMod S A.G}
variable {I : Type*} {b : I → S.Obj}

namespace BLex

namespace Form

theorem embeds_map (m : Form A F) (U V : S.Obj) {f : U.vb ⟶ᵥ V.vb} (hf : f.Inj) :
    (m.obj U).Embeds (m.obj V) (F.map U V f) := by
  obtain ⟨W,g,s⟩ := hf.coker
  exact m.map_embeds U V s

variable {m : Form A F} {n : Form A G}

theorem Exact.projects_map (h : m.Exact) (U V : S.Obj) {f : U.vb ⟶ᵥ V.vb} (hf : f.Surj) :
    (m.obj U).Projects (m.obj V) (F.map U V f) := by
  obtain ⟨W,g,s⟩ := hf.ker
  exact h.map_projects U V s

theorem integral_cogenLaw (m : Form A F) (n : Form A G) :
    LexMod.CogenLaw F G (fun U V => (m.obj U).Integral (n.obj V)) where
  zero _ _ := .zero _ _
  add := AC.Form.Integral.add
  pre U V _ f _ h := h.comp (m.map_integral U V f)
  post _ V W f _ h := (n.map_integral V W f).comp h
  cancel_post _ V W _ _ hf := (n.embeds_map V W hf).cancel_integral

theorem integral_propLaw (h : m.Exact) (n : Form A G) :
    LexMod.PropLaw F G (fun U V => (m.obj U).Integral (n.obj V)) where
  toCogenLaw := m.integral_cogenLaw n
  cancel_pre U V _ _ _ hf := (h.projects_map U V hf).cancel_integral

theorem integral_iff_cogen {t : F.Hom G} (hb : LexMod.Cogen b) :
    m.Integral n t ↔ ∀ i, (m.obj (b i)).Integral (n.obj (b i)) (t.app (b i)) :=
  ⟨fun h _ => h _, (m.integral_cogenLaw n).of_cogen t hb⟩

variable {m' : Form A F}

theorem le_iff_cogen (hb : LexMod.Cogen b) :
    m ≤ m' ↔ ∀ i, m.obj (b i) ≤ m'.obj (b i) :=
  integral_iff_cogen (t := F.id) hb

theorem ext_cogen (hb : LexMod.Cogen b) (h : ∀ i, m.obj (b i) = m'.obj (b i)) : m = m' :=
  le_antisymm ((le_iff_cogen hb).mpr fun i => (h i).le)
    ((le_iff_cogen hb).mpr fun i => (h i).ge)

end Form

theorem integral_iff_cogen {B C : BLex S A} {t : B.gen.Hom C.gen} (hb : LexMod.Cogen b) :
    B.Integral C t ↔ ∀ i, (B.obj (b i)).Integral (C.obj (b i)) (t.app (b i)) := by
  rw [← form_integral, Form.integral_iff_cogen hb]
  exact forall_congr' fun i => (B.obj (b i)).form_integral ..

end BLex

namespace AC.Decor.Lift

variable {D : A.Decor}

theorem embeds_map (d : D.Lift F) (U V : S.Obj) {f : U.vb ⟶ᵥ V.vb} (hf : f.Inj) :
    (d.obj U).form.Embeds (d.obj V).form (F.map U V f) :=
  d.form.embeds_map U V hf

theorem projects_map (d : D.Lift F) (U V : S.Obj) {f : U.vb ⟶ᵥ V.vb} (hf : f.Surj) :
    (d.obj U).form.Projects (d.obj V).form (F.map U V f) :=
  d.exact_form.projects_map U V hf

variable [D.Lawful]

theorem allows_propLaw (d : D.Lift F) (e : D.Lift G) :
    LexMod.PropLaw F G (fun U V => (d.obj U).Allows (e.obj V)) where
  zero _ _ := .zero _ _
  add := Mark.Allows.add
  pre U V _ f _ h := h.comp (d.map_allows U V f)
  post _ V W f _ h := (e.map_allows V W f).comp h
  cancel_post _ V W f _ hf := (e.map_allows V W f).cancel_mono (e.embeds_map V W hf)
  cancel_pre U V _ f _ hf := (d.map_allows U V f).cancel_epi (d.projects_map U V hf)

variable {d d' : D.Lift F} {e : D.Lift G}

theorem allows_iff_cogen {t : F.Hom G} (hb : LexMod.Cogen b) :
    d.Allows e t ↔ ∀ i, (d.obj (b i)).Allows (e.obj (b i)) (t.app (b i)) :=
  ⟨fun h _ => h _, (d.allows_propLaw e).of_cogen t hb⟩

theorem le_iff_cogen (hb : LexMod.Cogen b) :
    d ≤ d' ↔ ∀ i, d.obj (b i) ≤ d'.obj (b i) :=
  allows_iff_cogen (t := F.id) hb

theorem ext_cogen (hb : LexMod.Cogen b) (h : ∀ i, d.obj (b i) = d'.obj (b i)) : d = d' :=
  le_antisymm ((le_iff_cogen hb).mpr fun i => (h i).le)
    ((le_iff_cogen hb).mpr fun i => (h i).ge)

end AC.Decor.Lift
end OAI.NumberTheory.BSD
