module

public import OAI.NumberTheory.BSD.C06.Decor.Form
public import OAI.NumberTheory.BSD.C06.Lex.Pre

/-!
# Transports of module forms and decorations

* Transport to a different generic LexMod.
* Precomposition by an exact functor.
* Compatibility with bundle isomorphisms.

Also for decorations (`Lift`).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD
open AG

variable {S T : LexChart} {A : AC} {F G H : LexMod S A.G}

namespace BLex

namespace Form

variable (m : Form A F)

def transport (e : F.Iso G) : Form A G where
  obj U := (m.obj U).transport (e.app U)
  map_integral U V f := by
    rw [AC.Form.transport_integral_iff, ← e.naturality]
    exact ((m.obj V).integral_transport _).comp (m.map_integral U V f)
  map_embeds U V _ f _ s := by
    have h := ((m.obj V).embeds_transport (e.app V)).comp
      ((m.map_embeds U V s).comp ((m.obj U).embeds_transport_symm (e.app U)))
    rw [← Obj.Hom.assoc, e.naturality, Obj.Hom.assoc] at h
    simpa using h

@[simp] theorem transport_obj (e : F.Iso G) (U) :
    (m.transport e).obj U = (m.obj U).transport (e.app U) := rfl

@[simp] theorem transport_refl : m.transport (.refl _) = m := by
  apply ext
  simp

theorem transport_trans (e : F.Iso G) (e' : G.Iso H) :
    m.transport (e.trans e') = (m.transport e).transport e' :=
  ext fun _ => AC.Form.transport_trans ..

@[simp] theorem transport_transport_symm (e : F.Iso G) :
    (m.transport e).transport e.symm = m :=
  ext fun _ => AC.Form.transport_transport_symm ..

@[simp] theorem transport_symm_transport (e : G.Iso F) :
    (m.transport e.symm).transport e = m :=
  ext fun _ => AC.Form.transport_symm_transport ..

theorem integral_transport (e : F.Iso G) : m.Integral (m.transport e) e.hom :=
  fun _ => AC.Form.integral_transport ..

theorem integral_transport_symm (e : F.Iso G) :
    (m.transport e).Integral m e.symm.hom :=
  fun _ => AC.Form.integral_transport_symm ..

section

variable {m} {n : Form A G} {o : Form A H} {e : F.Iso G}

theorem transport_integral_iff {t : G.Hom H} :
    (m.transport e).Integral o t ↔ m.Integral o (t.comp e.hom) :=
  forall_congr' fun _ => AC.Form.transport_integral_iff

theorem integral_transport_iff {t : H.Hom G} :
    o.Integral (m.transport e) t ↔ o.Integral m (e.symm.hom.comp t) :=
  forall_congr' fun _ => AC.Form.integral_transport_iff

theorem transport_le_iff :
    m.transport e ≤ n ↔ m.Integral n e.hom :=
  transport_integral_iff (t := G.id)

theorem le_transport_iff :
    n ≤ m.transport e ↔ n.Integral m e.symm.hom :=
  integral_transport_iff (t := G.id)

theorem transport_eq_iff :
    m.transport e = n ↔ m.Integral n e.hom ∧ n.Integral m e.symm.hom := by
  rw [le_antisymm_iff, transport_le_iff, le_transport_iff]

@[simp] theorem transport_le_transport {m' : Form A F} :
    m.transport e ≤ m'.transport e ↔ m ≤ m' :=
  forall_congr' fun _ => AC.Form.transport_le_transport _

end

def transportIso (e : F.Iso G) :
    m.toBLex.Iso (m.transport e).toBLex :=
  .ofIntegral e (m.integral_transport e) (m.integral_transport_symm e)

@[simp] theorem transportIso_gen (e : F.Iso G) :
    (m.transportIso e).gen = e := rfl

@[simp] theorem transport_acyclic (e : F.Iso G) (V : VB S.X) :
    (m.transport e).Acyclic V ↔ m.Acyclic V :=
  (m.transportIso e).over.acyclic_iff.symm

@[simp] theorem transport_exact (e : F.Iso G) :
    (m.transport e).Exact ↔ m.Exact :=
  (m.transportIso e).over.exact_iff.symm

@[implicit_reducible] def pre (p : T.Pre S) : Form A (F.pre p) where
  obj U := m.obj (p.obj U)
  map_integral _ _ _ := m.map_integral _ _ _
  map_embeds U V W _ _ s := m.map_embeds _ _ (p.map_ses U V (.ofVB W) s)

@[simp] theorem pre_obj (p : T.Pre S) (U) :
    (m.pre p).obj U = m.obj (p.obj U) := rfl

theorem Acyclic.pre {m : Form A F} (p : T.Pre S) (U : T.Obj) (h : m.Acyclic (p.obj U).vb) :
    (m.pre p).Acyclic U.vb :=
  LexMod.Acyclic.pre U h

theorem Exact.pre {m : Form A F} (h : m.Exact) (p : T.Pre S) : (m.pre p).Exact :=
  fun U => Acyclic.pre p (.ofVB U) (h _)

theorem Integral.pre {m : Form A F} {n : Form A G} {t : F.Hom G}
    (h : m.Integral n t) (p : T.Pre S) :
    (m.pre p).Integral (n.pre p) (t.pre p) :=
  fun U => h (p.obj U)

theorem integral_preMap {p q : T.Pre S} (e : p.Hom q) :
    (m.pre p).Integral (m.pre q) (F.preMap e) :=
  fun U => m.map_integral _ _ (e.app U)

@[simp] theorem transport_mapIso (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    (m.obj U).transport (F.mapIso U V e) = m.obj V := by
  rw [AC.Form.transport_eq_iff, F.mapIso_symm_hom]
  exact ⟨m.map_integral _ _ e.hom, m.map_integral _ _ e.inv⟩

@[simp] theorem transport_toVB (U : S.Obj) :
    (m.obj U).transport (F.toVB U) = m.on U.vb :=
  m.transport_mapIso _ _ _

@[simp] theorem transport_preIso {p q : T.Pre S} (e : p.Iso q) :
    (m.pre p).transport (F.preIso e) = m.pre q :=
  ext fun U => m.transport_mapIso _ _ (e.app U)

theorem pre_transport (p : T.Pre S) (e : F.Iso G) :
    (m.transport e).pre p = (m.pre p).transport (e.pre p) := rfl

end Form

@[simp] theorem Iso.transport_form {B C : BLex S A} (e : B.Iso C) :
    B.form.transport e.gen = C.form :=
  Form.ext fun U => (e.app U).form_transport

end BLex

namespace AC.Decor.Lift

variable {D E : A.Decor} (m : D.Lift F)

@[implicit_reducible] def pre (p : T.Pre S) : D.Lift (F.pre p) where
  obj U := m.obj (p.obj U)
  map_allows _ _ _ := m.map_allows _ _ _
  map_integral _ _ _ := m.map_integral _ _ _
  map_embeds U V W _ _ s := m.map_embeds _ _ (p.map_ses U V (.ofVB W) s)
  map_projects V W U _ _ s := m.map_projects _ _ (p.map_ses (.ofVB U) V W s)

@[simp] theorem pre_obj (p : T.Pre S) (U) :
    (m.pre p).obj U = m.obj (p.obj U) := rfl

@[simp] theorem form_pre (p : T.Pre S) : (m.pre p).form = m.form.pre p := rfl

theorem push_pre (p : T.Pre S) (q : D.Push E) [E.Lawful] [q.Lawful] :
    (m.pre p).push q = (m.push q).pre p := rfl

theorem Allows.pre {m : D.Lift F} {n : D.Lift G} {t : F.Hom G}
    (h : m.Allows n t) (p : T.Pre S) :
    (m.pre p).Allows (n.pre p) (t.pre p) :=
  fun U => h (p.obj U)

theorem allows_preMap {p q : T.Pre S} (e : p.Hom q) :
    (m.pre p).Allows (m.pre q) (F.preMap e) :=
  fun U => m.map_allows _ _ (e.app U)

variable [D.Lawful]

def transport (e : F.Iso G) : D.Lift G where
  obj U := (m.obj U).transport (e.app U)
  map_allows U V f := by
    rw [Mark.transport_allows_iff, ← e.naturality]
    exact ((m.obj V).allows_transport _).comp (m.map_allows U V f)
  map_integral U V f := by
    rw [Mark.form_transport, Mark.form_transport]
    exact (m.form.transport e).map_integral U V f
  map_embeds U V _ _ _ s := by
    rw [Mark.form_transport, Mark.form_transport]
    exact (m.form.transport e).map_embeds U V s
  map_projects V W _ _ _ s := by
    rw [Mark.form_transport, Mark.form_transport]
    exact ((m.form.transport_exact e).mpr m.exact_form).map_projects V W s

@[simp] theorem transport_obj (e : F.Iso G) (U) :
    (m.transport e).obj U = (m.obj U).transport (e.app U) := rfl

@[simp] theorem form_transport (e : F.Iso G) :
    (m.transport e).form = m.form.transport e :=
  BLex.Form.ext fun _ => Mark.form_transport ..

theorem push_transport (e : F.Iso G) (p : D.Push E) [E.Lawful] [p.Lawful] :
    (m.transport e).push p = (m.push p).transport e :=
  ext fun _ => p.map_transport ..

@[simp] theorem transport_refl : m.transport (.refl _) = m := by
  apply ext
  simp

theorem transport_trans (e : F.Iso G) (e' : G.Iso H) :
    m.transport (e.trans e') = (m.transport e).transport e' :=
  ext fun _ => Mark.transport_trans ..

@[simp] theorem transport_transport_symm (e : F.Iso G) :
    (m.transport e).transport e.symm = m :=
  ext fun _ => Mark.transport_symm ..

@[simp] theorem transport_symm_transport (e : G.Iso F) :
    (m.transport e.symm).transport e = m :=
  by simpa using m.transport_transport_symm e.symm

theorem allows_transport (e : F.Iso G) : m.Allows (m.transport e) e.hom :=
  fun _ => Mark.allows_transport ..

theorem transport_allows (e : F.Iso G) :
    (m.transport e).Allows m e.symm.hom :=
  fun _ => Mark.transport_allows ..

section

variable {m} {n : D.Lift G} {o : D.Lift H} {e : F.Iso G}

theorem transport_allows_iff {t : G.Hom H} :
    (m.transport e).Allows o t ↔ m.Allows o (t.comp e.hom) :=
  forall_congr' fun _ => Mark.transport_allows_iff ..

theorem allows_transport_iff {t : H.Hom G} :
    o.Allows (m.transport e) t ↔ o.Allows m (e.symm.hom.comp t) :=
  forall_congr' fun _ => Mark.allows_transport_iff ..

theorem transport_le_iff :
    m.transport e ≤ n ↔ m.Allows n e.hom :=
  transport_allows_iff (t := G.id)

theorem le_transport_iff :
    n ≤ m.transport e ↔ n.Allows m e.symm.hom :=
  allows_transport_iff (t := G.id)

theorem transport_eq_iff :
    m.transport e = n ↔ m.Allows n e.hom ∧ n.Allows m e.symm.hom := by
  rw [le_antisymm_iff, transport_le_iff, le_transport_iff]

@[simp] theorem transport_le_transport {m' : D.Lift F} :
    m.transport e ≤ m'.transport e ↔ m ≤ m' :=
  by rw [transport_le_iff, allows_transport_iff, e.symm_hom_comp_hom, allows_id_iff]

end

@[simp] theorem transport_mapIso (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    (m.obj U).transport (F.mapIso U V e) = m.obj V := by
  rw [Mark.transport_eq_iff, F.mapIso_symm_hom]
  exact ⟨m.map_allows _ _ e.hom, m.map_allows _ _ e.inv⟩

@[simp] theorem transport_toVB (U : S.Obj) :
    (m.obj U).transport (F.toVB U) = m.on U.vb :=
  m.transport_mapIso _ _ _

@[simp] theorem transport_preIso {p q : T.Pre S} (e : p.Iso q) :
    (m.pre p).transport (F.preIso e) = m.pre q :=
  ext fun U => m.transport_mapIso _ _ (e.app U)

theorem pre_transport (p : T.Pre S) (e : F.Iso G) :
    (m.transport e).pre p = (m.pre p).transport (e.pre p) := rfl

end AC.Decor.Lift

end OAI.NumberTheory.BSD
