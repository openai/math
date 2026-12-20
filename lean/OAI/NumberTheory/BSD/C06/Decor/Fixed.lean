module

public import OAI.NumberTheory.BSD.C06.Decor.Extends
public import OAI.NumberTheory.BSD.C06.LexCut.Defs
public import OAI.NumberTheory.BSD.C06.Decor.Form

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.LexMod.Hom

variable {S : LexChart} {C : Stage} {F G : LexMod S C}

variable (e : F.Hom F)

/-- Cut of fixed points; image for an idempotent. -/
@[implicit_reducible] def fixed : F.Cut :=
  (F.id - e).ker

/-- Fixed subfunctor. -/
abbrev slice : LexMod S C := e.fixed.sub

abbrev sliceIncl : e.slice.Hom F := e.fixed.incl

theorem fixed_obj (U : S.Obj) :
    e.fixed.obj U = ((F.obj U).id - e.app U).ker := rfl

@[simp] theorem mem_fixed_obj {U : S.Obj} {x : F.obj U} :
    x ∈ e.fixed.obj U ↔ e.app U x = x := sub_eq_zero.trans eq_comm

@[simp] theorem comp_sliceIncl : e.comp e.sliceIncl = e.sliceIncl :=
  ext fun _ => Obj.Hom.ext fun x => e.mem_fixed_obj.mp x.2

namespace Idem

variable {e} (h : e.Idem)
include h

theorem app_mem_fixed_obj {U : S.Obj} (x : F.obj U) :
    e.app U x ∈ e.fixed.obj U := e.mem_fixed_obj.mpr (h.apply x)

theorem fixed_obj (U : S.Obj) :
    e.fixed.obj U = (e.app U).range := by
  ext x
  rw [Obj.Hom.mem_range]
  refine ⟨fun hx => ⟨x,e.mem_fixed_obj.mp hx⟩, ?_⟩
  rintro ⟨x,rfl⟩; exact h.app_mem_fixed_obj x

def sliceProj (h : e.Idem) : F.Hom e.slice where
  app U := (e.app U).restrict _ (h.fixed_obj U).ge
  naturality U V f := Obj.Hom.ext fun x => Subtype.ext (e.naturality_apply U V f x)

@[simp] theorem sliceIncl_sliceProj : e.sliceIncl.comp h.sliceProj = e := rfl

@[simp] theorem sliceProj_sliceIncl : h.sliceProj.comp e.sliceIncl = e.slice.id :=
  ext fun _ => Obj.Hom.ext fun x => Subtype.ext (e.mem_fixed_obj.mp x.2)

@[simp] theorem sliceProj_comp : h.sliceProj.comp e = h.sliceProj :=
  ext fun _ => Obj.Hom.ext fun x => Subtype.ext (h.apply x)

@[simp] theorem sliceIncl_sliceProj_app (U : S.Obj) :
    (e.sliceIncl.app U).comp (h.sliceProj.app U) = e.app U := rfl

@[simp] theorem sliceProj_sliceIncl_app (U : S.Obj) :
    (h.sliceProj.app U).comp (e.sliceIncl.app U) = (e.slice.obj U).id :=
  congrArg (·.app U) h.sliceProj_sliceIncl

@[simp] theorem sliceIncl_sliceProj_apply {U : S.Obj} (x : F.obj U) :
    e.sliceIncl.app U (h.sliceProj.app U x) = e.app U x := rfl

@[simp] theorem sliceProj_sliceIncl_apply {U : S.Obj} (x : e.slice.obj U) :
    h.sliceProj.app U (e.sliceIncl.app U x) = x :=
  DFunLike.congr_fun (h.sliceProj_sliceIncl_app U) x

theorem sliceProj_surjective (U : S.Obj) :
    Function.Surjective (h.sliceProj.app U) :=
  fun x => ⟨_,h.sliceProj_sliceIncl_apply x⟩

end Idem

theorem Idem.slice_acyclic {e : F.Hom F} (h : e.Idem) {V : AG.VB S.X}
    (a : F.Acyclic V) : e.slice.Acyclic V :=
  a.retract_functor _ _ h.sliceProj_sliceIncl

theorem Idem.slice_exact {e : F.Hom F} (h : e.Idem) (a : F.Exact) : e.slice.Exact :=
  fun V => h.slice_acyclic (a V)

end OAI.NumberTheory.BSD.LexMod.Hom
end
end

public section
noncomputable section

namespace OAI.NumberTheory.BSD
open AG

variable {S : LexChart} {A : AC} {F G : LexMod S A.G}

namespace BLex.Form

theorem exists_retract (m : Form A F) (i : G.Hom F) (p : F.Hom G)
    (e : p.comp i = G.id) (h : m.Integral m (i.comp p)) :
    ∃ n : Form A G, n.Integral m i ∧ m.Integral n p := by
  have eq (U : S.Obj) : (p.app U).comp (i.app U) = (G.obj U).id := congrArg (·.app U) e
  have aux (U : S.Obj) : ∃ L : A.Form (G.obj U),
      L.Integral (m.obj U) (i.app U) ∧ (m.obj U).Integral L (p.app U) := by
    have ok : (m.obj U).mark.Allows (m.obj U).mark ((i.app U).comp (p.app U)) := by
      rw [AC.plain_allows, AC.Form.form_mark]; exact h U
    obtain ⟨y,hi,hp⟩ := ok.exists_retract (eq U)
    rw [AC.plain_allows, AC.Form.form_mark] at hi hp
    exact ⟨_,hi,hp⟩
  choose L hi hp using aux
  have mono (U) := (hi U).embeds (hp U) (eq U)
  refine ⟨⟨L, ?_, ?_⟩,hi,hp⟩
  · intro U V f
    apply (mono V).cancel_integral
    rw [i.naturality]
    exact (m.map_integral U V f).comp (hi U)
  · intro U V W f g ses
    apply (mono V).comp_iff.mp
    rw [i.naturality]
    exact (m.map_embeds U V ses).comp (mono U)

section retract

variable (m : Form A F) (i : G.Hom F) (p : F.Hom G)
  (e : p.comp i = G.id) (h : m.Integral m (i.comp p))

/-- Induce on a retract. -/
def retract (e : p.comp i = G.id) (h : m.Integral m (i.comp p)) : Form A G :=
  (m.exists_retract i p e h).choose

theorem integral_retract_incl :
    (m.retract i p e h).Integral m i :=
  (m.exists_retract i p e h).choose_spec.1

theorem integral_retract_proj :
    m.Integral (m.retract i p e h) p :=
  (m.exists_retract i p e h).choose_spec.2

theorem retract_eq_iff (n : Form A G) :
    m.retract i p e h = n ↔ n.Integral m i ∧ m.Integral n p := by
  have a := m.integral_retract_incl i p e h
  have b := m.integral_retract_proj i p e h
  constructor
  · rintro rfl; exact ⟨a,b⟩
  · rintro ⟨hi,hp⟩
    rw [le_antisymm_iff, ← integral_id_iff, ← integral_id_iff, ← e]
    exact ⟨hp.comp a, b.comp hi⟩

end retract

section slice

variable (m : Form A F) {t : F.Hom F} (e : t.Idem) (h : m.Integral m t)

def slice (e : t.Idem) (h : m.Integral m t) : Form A t.slice :=
  m.retract t.sliceIncl e.sliceProj e.sliceProj_sliceIncl h

theorem integral_sliceIncl : (m.slice e h).Integral m t.sliceIncl :=
  m.integral_retract_incl _ _ e.sliceProj_sliceIncl h

theorem integral_sliceProj : m.Integral (m.slice e h) e.sliceProj :=
  m.integral_retract_proj _ _ e.sliceProj_sliceIncl h

theorem slice_eq_iff (n : Form A t.slice) :
    m.slice e h = n ↔ n.Integral m t.sliceIncl ∧ m.Integral n e.sliceProj :=
  m.retract_eq_iff ..

end slice
end BLex.Form

namespace AC.Decor.Lift

variable {D : A.Decor} [D.Lawful]

theorem exists_retract (m : D.Lift F) (i : G.Hom F) (p : F.Hom G)
    (e : p.comp i = G.id) (h : m.Allows m (i.comp p)) :
    ∃ n : D.Lift G, n.Allows m i ∧ m.Allows n p := by
  have eq (U : S.Obj) : (p.app U).comp (i.app U) = (G.obj U).id := congrArg (·.app U) e
  choose L hi hp using fun (U : S.Obj) => (h U).exists_retract (eq U)
  have mono (U) := (hi U).integral.embeds (hp U).integral (eq U)
  have epi (U) := (hp U).integral.projects (hi U).integral (eq U)
  have a (U V) (f) : (L U).Allows (L V) (G.map U V f) := by
    apply (hi V).cancel_mono (mono V)
    rw [i.naturality]
    exact (m.map_allows U V f).comp (hi U)
  refine ⟨⟨L, a, fun U V f => (a U V f).integral, ?_, ?_⟩,hi,hp⟩
  · intro U V W f g ses
    apply (mono V).comp_iff.mp
    rw [i.naturality]
    exact (m.map_embeds U V ses).comp (mono U)
  · intro V W U f g ses
    apply (epi V).comp_iff.mp
    rw [← p.naturality]
    exact (epi W).comp (m.map_projects V W ses)

section retract

variable (m : D.Lift F) (i : G.Hom F) (p : F.Hom G)
  (e : p.comp i = G.id) (h : m.Allows m (i.comp p))

/-- Induce on a retract. -/
def retract (e : p.comp i = G.id) (h : m.Allows m (i.comp p)) : D.Lift G :=
  (m.exists_retract i p e h).choose

theorem allows_retract_incl :
    (m.retract i p e h).Allows m i :=
  (m.exists_retract i p e h).choose_spec.1

theorem allows_retract_proj :
    m.Allows (m.retract i p e h) p :=
  (m.exists_retract i p e h).choose_spec.2

theorem retract_eq_iff (n : D.Lift G) :
    m.retract i p e h = n ↔ n.Allows m i ∧ m.Allows n p := by
  have a := m.allows_retract_incl i p e h
  have b := m.allows_retract_proj i p e h
  constructor
  · rintro rfl; exact ⟨a,b⟩
  · rintro ⟨hi,hp⟩
    rw [le_antisymm_iff, ← allows_id_iff, ← allows_id_iff, ← e]
    exact ⟨hp.comp a, b.comp hi⟩

end retract

section slice

variable (m : D.Lift F) {t : F.Hom F} (e : t.Idem) (h : m.Allows m t)

def slice (e : t.Idem) (h : m.Allows m t) : D.Lift t.slice :=
  m.retract t.sliceIncl e.sliceProj e.sliceProj_sliceIncl h

theorem allows_sliceIncl : (m.slice e h).Allows m t.sliceIncl :=
  m.allows_retract_incl _ _ e.sliceProj_sliceIncl h

theorem allows_sliceProj : m.Allows (m.slice e h) e.sliceProj :=
  m.allows_retract_proj _ _ e.sliceProj_sliceIncl h

theorem slice_eq_iff (n : D.Lift t.slice) :
    m.slice e h = n ↔ n.Allows m t.sliceIncl ∧ m.Allows n e.sliceProj :=
  m.retract_eq_iff ..

end slice

theorem form_slice (m : D.Lift F) {t : F.Hom F} (e : t.Idem) (h : m.Allows m t) :
    (m.slice e h).form = m.form.slice e h.integral := by
  symm
  rw [m.form.slice_eq_iff]
  exact ⟨(m.allows_sliceIncl e h).integral, (m.allows_sliceProj e h).integral⟩

theorem push_slice (m : D.Lift F) {t : F.Hom F} (e : t.Idem) (h : m.Allows m t)
    {E : A.Decor} [E.Lawful] (p : D.Push E) [p.Lawful] :
    (m.slice e h).push p = (m.push p).slice e (h.push p) := by
  symm
  rw [slice_eq_iff]
  exact ⟨(m.allows_sliceIncl e h).push p, (m.allows_sliceProj e h).push p⟩

end AC.Decor.Lift

/-! ## Evaluating the slice -/

namespace BLex.Form

theorem Acyclic.retract_functor {m : Form A F} {n : Form A G}
    {i : G.Hom F} {p : F.Hom G}
    (hi : n.Integral m i) (hp : m.Integral n p) (e : p.comp i = G.id)
    {V : VB S.X} (ha : m.Acyclic V) : n.Acyclic V :=
  let e' : hp.lift.comp hi.lift = n.toBLex.id := Hom.ext_gen e
  LexMod.Acyclic.retract_functor hi.lift.over hp.lift.over (congrArg Hom.over e') ha

variable (m : Form A F) {t : F.Hom F} (e : t.Idem) (h : m.Integral m t)

theorem embeds_sliceIncl (U : S.Obj) :
    ((m.slice e h).obj U).Embeds (m.obj U) (t.sliceIncl.app U) :=
  (m.integral_sliceIncl e h U).embeds (m.integral_sliceProj e h U) (e.sliceProj_sliceIncl_app U)

theorem projects_sliceProj (U : S.Obj) :
    (m.obj U).Projects ((m.slice e h).obj U) (e.sliceProj.app U) :=
  (m.integral_sliceProj e h U).projects (m.integral_sliceIncl e h U) (e.sliceProj_sliceIncl_app U)

theorem slice_mass (U : S.Obj) :
    ↑((m.slice e h).obj U).mass = (m.obj U).deg (t.fixed.obj U) := by
  have r : (t.sliceIncl.app U).range = t.fixed.obj U := (t.fixed.obj U).range_incl
  rw [(m.embeds_sliceIncl e h U).mass_eq, r]

theorem slice_acyclic {V : VB S.X} (ha : m.Acyclic V) : (m.slice e h).Acyclic V :=
  ha.retract_functor (m.integral_sliceIncl e h) (m.integral_sliceProj e h) e.sliceProj_sliceIncl

theorem slice_exact (ha : m.Exact) : (m.slice e h).Exact :=
  fun V => m.slice_acyclic e h (ha V)

end BLex.Form
end OAI.NumberTheory.BSD
