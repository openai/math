module

import OAI.NumberTheory.BSD.C03.Form.TensorMaps
public import OAI.NumberTheory.BSD.C06.Decor.TensorForm
public import OAI.NumberTheory.BSD.C06.XP.Curry
public import OAI.NumberTheory.BSD.C06.Decor.IntegralBase

/-!
# External products of forms and decorations

`x.Forms m n o` and `x.Lifts t d e k` say that `x.iso` carries the
output form (or decoration) to the tensor of the input forms (or decorations).

Here: core, functoriality and base criterion.
-/

@[expose] public section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.LexMod.XP₂
open AG

variable {A : AC} [A.Tensor] {S T R : LexChart}
variable {p : AG.Hom R.X S.X} {q : AG.Hom R.X T.X}
variable {F F' : LexMod S A.G} {G G' : LexMod T A.G} {H H' : LexMod R A.G}

def Forms (x : XP₂ p q F G H) (m : BLex.Form A F) (n : BLex.Form A G)
    (o : BLex.Form A H) : Prop :=
  ∀ (U : S.Obj) (V : T.Obj),
    (o.on _).transport (x.iso U V) = (m.obj U).tens (n.obj V)

variable {D E K : A.Decor} [K.Lawful]

def Lifts (x : XP₂ p q F G H) (t : D.Tensor E K) (d : D.Lift F) (e : E.Lift G)
    (k : K.Lift H) : Prop :=
  ∀ (U : S.Obj) (V : T.Obj),
    (k.on _).transport (x.iso U V) = t.map (d.obj U) (e.obj V)

variable {x : XP₂ p q F G H} {y : XP₂ p q F' G' H'} {t : D.Tensor E K}

theorem Lifts.forms [t.Lawful] {d : D.Lift F} {e : E.Lift G} {k : K.Lift H}
    (h : x.Lifts t d e k) : x.Forms d.form e.form k.form := by
  intro U V
  have hm := congrArg AC.Decor.Mark.form (h U V)
  rw [AC.Decor.Mark.form_transport, t.form_map] at hm
  exact hm

namespace Forms

variable {m : BLex.Form A F} {n : BLex.Form A G} {o : BLex.Form A H}

theorem via (h : x.Forms m n o) (U V W e) :
    (o.obj W).transport (x.via U V W e) = AC.Form.tens (m.obj U) (n.obj V) := by
  rw [XP₂.via, AC.Form.transport_trans, o.transport_mapIso]
  exact h U V

theorem base (h : x.Forms m n o) :
    o.base.transport x.base = AC.Form.tens m.base n.base := h.via ..

theorem pullLeft (h : x.Forms m n o) :
    (o.pre (.pull S R p)).transport x.pullLeft = m.tensRight n.base :=
  BLex.Form.ext fun _ => h.via ..

theorem pullRight (h : x.Forms m n o) :
    (o.pre (.pull T R q)).transport x.pullRight = n.tensLeft m.base :=
  BLex.Form.ext fun _ => h.via ..

theorem transport (h : x.Forms m n o) (a : F.Iso F') (b : G.Iso G') (c : H.Iso H')
    (hxy : x.IsMap y a.hom b.hom c.hom) :
    y.Forms (m.transport a) (n.transport b) (o.transport c) := by
  intro U V
  have hc : (c.on _).trans (y.iso U V) =
      (x.iso U V).trans ((a.app U).tens (b.app V)) :=
    Obj.Iso.ext (fun v => congrArg (· v) (hxy U V))
  change ((o.on _).transport (c.on _)).transport _ = _
  rw [← AC.Form.transport_trans, hc, AC.Form.transport_trans, h U V]
  exact AC.Form.transport_tens ..

variable {m' : BLex.Form A F'} {n' : BLex.Form A G'} {o' : BLex.Form A H'}

theorem integral_split (h : x.Forms m n o) (h' : y.Forms m' n' o')
    {a : F.Hom F'} {b : G.Hom G'} {c : H.Hom H'} (hxy : x.IsMap y a b c)
    (U : S.Obj) (V : T.Obj)
    (ha : (m.obj U).Integral (m'.obj U) (a.app U))
    (hb : (n.obj V).Integral (n'.obj V) (b.app V)) :
    (o.on _).Integral (o'.on _) (c.on ((U.vb.pull p).tensor (V.vb.pull q))) := by
  have hs : (AC.Form.tens (m.obj U) (n.obj V)).Integral (AC.Form.tens (m'.obj U) (n'.obj V))
      (a.app U ⊗ₕ b.app V) := ha.tens hb
  rw [← h U V, ← h' U V, AC.Form.transport_integral_iff, ← hxy U V,
    AC.Form.integral_transport_iff, ← Obj.Hom.assoc] at hs
  simpa only [Obj.Iso.symm_hom_comp, Obj.Hom.id_comp] using hs

end Forms

namespace Lifts

variable {m : D.Lift F} {n : E.Lift G} {o : K.Lift H}

theorem via (h : x.Lifts t m n o) (U V W e) :
    (o.obj W).transport (x.via U V W e) = t.map (m.obj U) (n.obj V) := by
  rw [XP₂.via, AC.Decor.Mark.transport_trans, o.transport_mapIso]
  exact h U V

theorem base (h : x.Lifts t m n o) :
    o.base.transport x.base = t.map m.base n.base := h.via ..

variable [t.Lawful] [D.Lawful] [E.Lawful]

omit [D.Lawful] in
theorem pullLeft (h : x.Lifts t m n o) :
    (o.pre (.pull S R p)).transport x.pullLeft = m.tensRight t n.base :=
  AC.Decor.Lift.ext fun _ => h.via ..

omit [E.Lawful] in
theorem pullRight (h : x.Lifts t m n o) :
    (o.pre (.pull T R q)).transport x.pullRight = n.tensLeft t m.base :=
  AC.Decor.Lift.ext fun _ => h.via ..

theorem transport (h : x.Lifts t m n o) (a : F.Iso F') (b : G.Iso G') (c : H.Iso H')
    (hxy : x.IsMap y a.hom b.hom c.hom) :
    y.Lifts t (m.transport a) (n.transport b) (o.transport c) := by
  intro U V
  have hc : (c.on _).trans (y.iso U V) =
      (x.iso U V).trans ((a.app U).tens (b.app V)) :=
    Obj.Iso.ext (fun v => congrArg (· v) (hxy U V))
  change ((o.on _).transport (c.on _)).transport _ = _
  rw [← AC.Decor.Mark.transport_trans, hc, AC.Decor.Mark.transport_trans, h U V]
  exact (t.map_transport ..).symm

variable {m' : D.Lift F'} {n' : E.Lift G'} {o' : K.Lift H'}

omit [D.Lawful] [E.Lawful] in
theorem allows_split (h : x.Lifts t m n o) (h' : y.Lifts t m' n' o')
    {a : F.Hom F'} {b : G.Hom G'} {c : H.Hom H'} (hxy : x.IsMap y a b c)
    (U : S.Obj) (V : T.Obj)
    (ha : (m.obj U).Allows (m'.obj U) (a.app U))
    (hb : (n.obj V).Allows (n'.obj V) (b.app V)) :
    (o.on _).Allows (o'.on _) (c.on ((U.vb.pull p).tensor (V.vb.pull q))) := by
  have hs : (t.map (m.obj U) (n.obj V)).Allows (t.map (m'.obj U) (n'.obj V))
      (a.app U ⊗ₕ b.app V) := t.allows ha hb
  rw [← h U V, ← h' U V, AC.Decor.Mark.transport_allows_iff, ← hxy U V,
    AC.Decor.Mark.allows_transport_iff, ← Obj.Hom.assoc] at hs
  simpa only [Obj.Iso.symm_hom_comp, Obj.Hom.id_comp] using hs

end Lifts

namespace Lifts

variable {d : D.Lift F} {e : E.Lift G} {k : K.Lift H}
variable {D' E' K' : A.Decor} [D'.Lawful] [E'.Lawful] [K'.Lawful]
variable (a : D.Push D') (b : E.Push E') (c : K.Push K')
variable [a.Lawful] [b.Lawful] [c.Lawful]

theorem push (h : x.Lifts t d e k) (t' : D'.Tensor E' K')
    (hc : ∀ {X Y} (x : D.Mark X) (y : E.Mark Y),
      c.map (t.map x y) = t'.map (a.map x) (b.map y)) :
    x.Lifts t' (d.push a) (e.push b) (k.push c) := by
  intro U V
  have hm := congrArg c.map (h U V)
  rw [c.map_transport, hc] at hm
  exact hm

theorem push_forms (h : x.Lifts t d e k)
    (hc : ∀ {X Y} (x : D.Mark X) (y : E.Mark Y),
      (c.map (t.map x y)).form = (a.map x).form.tens (b.map y).form) :
    x.Forms (d.push a).form (e.push b).form (k.push c).form := by
  intro U V
  have hm := congrArg AC.Decor.Mark.form (congrArg c.map (h U V))
  rw [c.map_transport, AC.Decor.Mark.form_transport, hc] at hm
  exact hm

end Lifts

/-! ## Propagation -/

section
variable {m : BLex.Form A F} {n : BLex.Form A G} {o : BLex.Form A H}

theorem Forms.fixLeft (h : x.Forms m n o) (U : S.Obj) :
    (o.pre (.fixLeft S T R p q U)).transport (x.fixLeft U) = n.tensLeft (m.obj U) :=
  BLex.Form.ext (h U)

theorem Forms.fixRight (h : x.Forms m n o) (V : T.Obj) :
    (o.pre (.fixRight S T R p q V)).transport (x.fixRight V) = m.tensRight (n.obj V) :=
  BLex.Form.ext (fun U => h U V)

variable (x)

theorem forms_iff_cogen {I : Type*} {J : Type*} {u : I → S.Obj} {v : J → T.Obj}
    (hu : Cogen u) (hv : Cogen v) :
    x.Forms m n o ↔ ∀ i j,
      (o.on _).transport (x.iso (u i) (v j)) = AC.Form.tens (m.obj (u i)) (n.obj (v j)) := by
  refine ⟨fun h _ _ => h _ _, fun h U V => ?_⟩
  have he (i) :
      (o.pre (.fixLeft S T R p q (u i))).transport (x.fixLeft (u i)) =
        n.tensLeft (m.obj (u i)) :=
    BLex.Form.ext_cogen hv (h i)
  have hz : (o.pre (.fixRight S T R p q V)).transport (x.fixRight V) =
      m.tensRight (n.obj V) :=
    BLex.Form.ext_cogen hu (fun i => congrArg (·.obj V) (he i))
  exact congrArg (·.obj U) hz

theorem forms_iff_base (hS : S.X.HasLines) (hT : T.X.HasLines)
    (hm : m.Exact) (hn : n.Exact) (ho : o.Exact) :
    x.Forms m n o ↔ o.base.transport x.base = AC.Form.tens m.base n.base := by
  refine ⟨fun h => h.base, fun h U V => ?_⟩
  have he :
      (o.pre (.fixLeft S T R p q S.baseObj)).transport (x.fixLeft S.baseObj) =
        n.tensLeft m.base := by
    apply BLex.Form.ext_base hT
    · rw [BLex.Form.transport_exact]; exact ho.pre _
    · exact hn.tensLeft _
    rw [XP₂.base, XP₂.via, AC.Form.transport_trans, o.transport_mapIso] at h
    exact h
  have hz : (o.pre (.fixRight S T R p q V)).transport (x.fixRight V) =
      m.tensRight (n.obj V) := by
    apply BLex.Form.ext_base hS
    · rw [BLex.Form.transport_exact]; exact ho.pre _
    · exact hm.tensRight _
    exact congrArg (·.obj V) he
  exact congrArg (·.obj U) hz

end

section
variable {m : D.Lift F} {n : E.Lift G} {o : K.Lift H}
variable [D.Lawful] [E.Lawful] [t.Lawful]

omit [E.Lawful] in
theorem Lifts.fixLeft (h : x.Lifts t m n o) (U : S.Obj) :
    (o.pre (.fixLeft S T R p q U)).transport (x.fixLeft U) = n.tensLeft t (m.obj U) :=
  AC.Decor.Lift.ext (h U)

omit [D.Lawful] in
theorem Lifts.fixRight (h : x.Lifts t m n o) (V : T.Obj) :
    (o.pre (.fixRight S T R p q V)).transport (x.fixRight V) = m.tensRight t (n.obj V) :=
  AC.Decor.Lift.ext (fun U => h U V)

variable (x)

theorem lifts_iff_cogen {I : Type*} {J : Type*} {u : I → S.Obj} {v : J → T.Obj}
    (hu : Cogen u) (hv : Cogen v) :
    x.Lifts t m n o ↔ ∀ i j,
      (o.on _).transport (x.iso (u i) (v j)) = t.map (m.obj (u i)) (n.obj (v j)) := by
  refine ⟨fun h _ _ => h _ _, fun h U V => ?_⟩
  have he (i) :
      (o.pre (.fixLeft S T R p q (u i))).transport (x.fixLeft (u i)) =
        n.tensLeft t (m.obj (u i)) :=
    AC.Decor.Lift.ext_cogen hv (h i)
  have hz : (o.pre (.fixRight S T R p q V)).transport (x.fixRight V) =
      m.tensRight t (n.obj V) :=
    AC.Decor.Lift.ext_cogen hu (fun i => congrArg (·.obj V) (he i))
  exact congrArg (·.obj U) hz

theorem lifts_iff_base (hS : S.X.HasLines) (hT : T.X.HasLines) :
    x.Lifts t m n o ↔ o.base.transport x.base = t.map m.base n.base := by
  refine ⟨fun h => h.base, fun h U V => ?_⟩
  have he :
      (o.pre (.fixLeft S T R p q S.baseObj)).transport (x.fixLeft S.baseObj) =
        n.tensLeft t m.base := by
    apply AC.Decor.Lift.ext_base hT
    rw [XP₂.base, XP₂.via, AC.Decor.Mark.transport_trans, o.transport_mapIso] at h
    exact h
  have hz : (o.pre (.fixRight S T R p q V)).transport (x.fixRight V) =
      m.tensRight t (n.obj V) := by
    apply AC.Decor.Lift.ext_base hS
    exact congrArg (·.obj V) he
  exact congrArg (·.obj U) hz

end

end OAI.NumberTheory.BSD.LexMod.XP₂
