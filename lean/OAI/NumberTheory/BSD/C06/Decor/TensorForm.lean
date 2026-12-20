module

import OAI.NumberTheory.BSD.C03.Form.TensorMaps
public import OAI.NumberTheory.BSD.C06.Decor.Functorial
public import OAI.NumberTheory.BSD.C06.Decor.Tensor
public import OAI.NumberTheory.BSD.C12.BLex.Tensor

/-!
# Tensoring a section module form with an object

Also for decorations.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {S T : LexChart} {F G : LexMod S A.G} {X Y : A.G.Obj}

namespace BLex

namespace Form

variable (m : Form A F) (L : A.Form X)

def tensLeft : Form A (F.tensLeft X) :=
  (m.toBLex.tensLeft L.bundle).form

@[simp] theorem tensLeft_obj (U : S.Obj) :
    (m.tensLeft L).obj U = L.tens (m.obj U) := rfl

theorem Acyclic.tensLeft {m : Form A F} {U} (h : m.Acyclic U) :
    (m.tensLeft L).Acyclic U :=
  (form_acyclic ..).mpr (BLex.Acyclic.tensLeft _ h)

theorem Exact.tensLeft {m : Form A F} (h : m.Exact) : (m.tensLeft L).Exact :=
  (form_exact _).mpr (BLex.Exact.tensLeft _ h)

theorem pre_tensLeft (p : T.Pre S) :
    (m.tensLeft L).pre p = (m.pre p).tensLeft L := rfl

theorem transport_tensLeft (e : F.Iso G) (f : X ≅ₒ Y) :
    (m.tensLeft L).transport (e.tensLeft f) = (m.transport e).tensLeft (L.transport f) :=
  ext fun _ => AC.Form.transport_tens ..

theorem transport_unitLeft :
    (m.tensLeft A.unit.form).transport F.unitLeft = m :=
  ext fun _ => AC.Form.transport_unitLeft _

variable {m L}

theorem Integral.tensLeft {n : Form A G} {t : F.Hom G} {L' : A.Form Y} {f}
    (h : m.Integral n t) (hf : L.Integral L' f) :
    (m.tensLeft L).Integral (n.tensLeft L') (t.tensLeft f) :=
  fun U => hf.tens (h U)

theorem tensLeft_mono {m' : Form A F} {L' : A.Form X}
    (h : m ≤ m') (k : L ≤ L') : m.tensLeft L ≤ m'.tensLeft L' :=
  fun U => AC.Form.tens_mono k (h U)

end Form

@[simp] theorem tensLeft_form (B : BLex S A) (Z : A.Bundle) :
    (B.tensLeft Z).form = B.form.tensLeft Z.form :=
  Form.ext fun U => AC.Bundle.tens_form Z (B.obj U)

end BLex

namespace BLex

namespace Form

variable (m : Form A F) (L : A.Form X)

def tensRight : Form A (F.tensRight X) :=
  (m.toBLex.tensRight L.bundle).form

@[simp] theorem tensRight_obj (U : S.Obj) :
    (m.tensRight L).obj U = (m.obj U).tens L := rfl

theorem Acyclic.tensRight {m : Form A F} {U} (h : m.Acyclic U) :
    (m.tensRight L).Acyclic U :=
  (form_acyclic ..).mpr (BLex.Acyclic.tensRight _ h)

theorem Exact.tensRight {m : Form A F} (h : m.Exact) : (m.tensRight L).Exact :=
  (form_exact _).mpr (BLex.Exact.tensRight _ h)

theorem pre_tensRight (p : T.Pre S) :
    (m.tensRight L).pre p = (m.pre p).tensRight L := rfl

theorem transport_tensRight (e : F.Iso G) (f : X ≅ₒ Y) :
    (m.tensRight L).transport (e.tensRight f) = (m.transport e).tensRight (L.transport f) :=
  ext fun _ => AC.Form.transport_tens ..

theorem transport_unitRight :
    (m.tensRight A.unit.form).transport F.unitRight = m :=
  ext fun _ => AC.Form.transport_unitRight _

variable {m L}

theorem Integral.tensRight {n : Form A G} {t : F.Hom G} {L' : A.Form Y} {f}
    (h : m.Integral n t) (hf : L.Integral L' f) :
    (m.tensRight L).Integral (n.tensRight L') (t.tensRight f) :=
  fun U => (h U).tens hf

theorem tensRight_mono {m' : Form A F} {L' : A.Form X}
    (h : m ≤ m') (k : L ≤ L') : m.tensRight L ≤ m'.tensRight L' :=
  fun U => AC.Form.tens_mono (h U) k

end Form

@[simp] theorem tensRight_form (B : BLex S A) (Z : A.Bundle) :
    (B.tensRight Z).form = B.form.tensRight Z.form :=
  Form.ext fun U => AC.Bundle.tens_form (B.obj U) Z

end BLex

namespace BLex.Form

variable (m : Form A F) (L : A.Form X) (M : A.Form Y)

theorem transport_tensBraid :
    (m.tensLeft L).transport (F.tensBraid X) = m.tensRight L :=
  ext fun _ => AC.Form.transport_braid ..

theorem transport_assocLeft :
    (m.tensLeft (L.tens M)).transport (F.assocLeft X Y) = (m.tensLeft M).tensLeft L :=
  ext fun _ => AC.Form.transport_assoc ..

theorem transport_assocRight :
    ((m.tensRight L).tensRight M).transport (F.assocRight X Y) = m.tensRight (L.tens M) :=
  ext fun _ => AC.Form.transport_assoc ..

theorem transport_assocMid :
    ((m.tensLeft L).tensRight M).transport (F.assocMid X Y) = (m.tensRight M).tensLeft L :=
  ext fun _ => AC.Form.transport_assoc ..

end BLex.Form

namespace AC.Decor.Lift

variable {D E H : A.Decor} [E.Lawful]
variable (d : D.Lift F) (t : E.Tensor D H) [t.Lawful] (y : E.Mark X)

def tensLeft : H.Lift (F.tensLeft X) where
  obj U := t.map y (d.obj U)
  map_allows U V f := t.allows (.id _) (d.map_allows U V f)
  map_integral U V f := by
    rw [t.form_map, t.form_map]
    exact (d.form.tensLeft y.form).map_integral U V f
  map_embeds U V _ _ _ s := by
    rw [t.form_map, t.form_map]
    exact (d.form.tensLeft y.form).map_embeds U V s
  map_projects V W _ _ _ s := by
    rw [t.form_map, t.form_map]
    exact (d.exact_form.tensLeft y.form).map_projects V W s

@[simp] theorem tensLeft_obj (U : S.Obj) :
    (d.tensLeft t y).obj U = t.map y (d.obj U) := rfl

@[simp] theorem form_tensLeft :
    (d.tensLeft t y).form = d.form.tensLeft y.form :=
  BLex.Form.ext fun _ => t.form_map ..

theorem pre_tensLeft (p : T.Pre S) :
    (d.tensLeft t y).pre p = (d.pre p).tensLeft t y := rfl

theorem transport_tensLeft [D.Lawful] [H.Lawful] (e : F.Iso G) (f : X ≅ₒ Y) :
    (d.tensLeft t y).transport (e.tensLeft f) = (d.transport e).tensLeft t (y.transport f) :=
  ext fun _ => (t.map_transport ..).symm

variable {d y}

theorem Allows.tensLeft {d' : D.Lift G} {s : F.Hom G} {y' : E.Mark Y} {f}
    (h : d.Allows d' s) (hf : y.Allows y' f) :
    (d.tensLeft t y).Allows (d'.tensLeft t y') (s.tensLeft f) :=
  fun U => t.allows hf (h U)

theorem tensLeft_mono [D.Lawful] [H.Lawful] {d' : D.Lift F} {y' : E.Mark X}
    (h : d ≤ d') (k : y ≤ y') : d.tensLeft t y ≤ d'.tensLeft t y' :=
  fun U => t.mono k (h U)

end AC.Decor.Lift

namespace AC.Decor.Lift

variable {D E H : A.Decor} [E.Lawful]
variable (d : D.Lift F) (t : D.Tensor E H) [t.Lawful] (y : E.Mark X)

def tensRight : H.Lift (F.tensRight X) where
  obj U := t.map (d.obj U) y
  map_allows U V f := t.allows (d.map_allows U V f) (.id _)
  map_integral U V f := by
    rw [t.form_map, t.form_map]
    exact (d.form.tensRight y.form).map_integral U V f
  map_embeds U V _ _ _ s := by
    rw [t.form_map, t.form_map]
    exact (d.form.tensRight y.form).map_embeds U V s
  map_projects V W _ _ _ s := by
    rw [t.form_map, t.form_map]
    exact (d.exact_form.tensRight y.form).map_projects V W s

@[simp] theorem tensRight_obj (U : S.Obj) :
    (d.tensRight t y).obj U = t.map (d.obj U) y := rfl

@[simp] theorem form_tensRight :
    (d.tensRight t y).form = d.form.tensRight y.form :=
  BLex.Form.ext fun _ => t.form_map ..

theorem pre_tensRight (p : T.Pre S) :
    (d.tensRight t y).pre p = (d.pre p).tensRight t y := rfl

theorem transport_tensRight [D.Lawful] [H.Lawful] (e : F.Iso G) (f : X ≅ₒ Y) :
    (d.tensRight t y).transport (e.tensRight f) = (d.transport e).tensRight t (y.transport f) :=
  ext fun _ => (t.map_transport ..).symm

variable {d y}

theorem Allows.tensRight {d' : D.Lift G} {s : F.Hom G} {y' : E.Mark Y} {f}
    (h : d.Allows d' s) (hf : y.Allows y' f) :
    (d.tensRight t y).Allows (d'.tensRight t y') (s.tensRight f) :=
  fun U => t.allows (h U) hf

theorem tensRight_mono [D.Lawful] [H.Lawful] {d' : D.Lift F} {y' : E.Mark X}
    (h : d ≤ d') (k : y ≤ y') : d.tensRight t y ≤ d'.tensRight t y' :=
  fun U => t.mono (h U) k

end AC.Decor.Lift

end OAI.NumberTheory.BSD
