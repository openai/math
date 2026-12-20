module

public import OAI.NumberTheory.BSD.C06.Lex.Defs

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.LexMod

variable {S : LexChart} {C : Stage}

def Extends (F G : LexMod S C) (f : F.base ⟶ₒ G.base) : Prop :=
  ∃ t : F.Hom G, t.base = f

open Classical in
/-- Chosen extension (zero if nonexistent). -/
def extend (F G : LexMod S C) (f : F.base ⟶ₒ G.base) : F.Hom G :=
  if h : F.Extends G f then h.choose else 0

variable {F G H : LexMod S C} {f : F.base ⟶ₒ G.base}

theorem Hom.base_extends (t : F.Hom G) : F.Extends G t.base :=
  ⟨t,rfl⟩

theorem Iso.base_extends (e : F.Iso G) : F.Extends G e.base.hom :=
  e.hom.base_extends

namespace Extends

theorem extend_base (h : F.Extends G f) : (F.extend G f).base = f := by
  rw [extend, dite_eq_left h]; exact h.choose_spec

theorem zero (F G : LexMod S C) : F.Extends G 0 :=
  ⟨0,rfl⟩

theorem id (F : LexMod S C) : F.Extends F F.base.id :=
  F.id.base_extends

theorem comp {g : G.base ⟶ₒ H.base} (hg : G.Extends H g) (hf : F.Extends G f) :
    F.Extends H (g.comp f) := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  exact (b.comp a).base_extends

end Extends

namespace Hom

def Idem (e : F.Hom F) : Prop :=
  e.comp e = e

theorem idem_iff (e : F.Hom F) :
    e.Idem ↔ ∀ U, (e.app U).comp (e.app U) = e.app U :=
  ⟨fun h U => congrArg (·.app U) h, fun h => ext h⟩

namespace Idem

variable {e : F.Hom F}

theorem app (h : e.Idem) (U : S.Obj) : (e.app U).comp (e.app U) = e.app U :=
  (idem_iff _).mp h U

theorem apply (h : e.Idem) {U : S.Obj} (x : F.obj U) :
    e.app U (e.app U x) = e.app U x :=
  DFunLike.congr_fun (h.app U) x

theorem base (h : e.Idem) : e.base.comp e.base = e.base := h.app _

theorem zero (F : LexMod S C) : (0 : F.Hom F).Idem := by
  rw [idem_iff]; intro; simp

theorem id (F : LexMod S C) : F.id.Idem := rfl

end Idem
end Hom
end OAI.NumberTheory.BSD.LexMod
