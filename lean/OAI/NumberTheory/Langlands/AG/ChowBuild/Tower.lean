module

public import OAI.NumberTheory.Langlands.AG.InvSystem.AffineLimitDefs
public import OAI.NumberTheory.Langlands.AG.FTSep
public import OAI.NumberTheory.Langlands.AG.BuildModel

/-!
# Approximation bases for extending bivariant operations
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}


local notation "P" => PerfectEquiv (ringChar k)

/-- An approximation tower. -/
structure Tower (X : Space k) where
  Idx : Type
  [order : Preorder Idx]
  [ne : Nonempty Idx]
  [dir : IsDirectedOrder Idx]
  sys : InvSystem k Idx
  proj : ∀ i, X ⟶ sys.obj i
  limit : sys.IsAffineLimit proj
  qp : ∀ i, QP (sys.obj i)
  pe : ∀ i, P (proj i)

attribute [instance] Tower.order Tower.ne Tower.dir
attribute [scoped instance] Tower.qp

abbrev Approximable (X : Space k) := Nonempty (Tower X)

namespace Tower

variable (t : Tower X)

/-- Stage of a space over X. -/
structure Stage (f : Y ⟶ X) where
  i : t.Idx
  obj : Space k
  [qp : QP obj]
  g : obj ⟶ t.sys.obj i
  q : Y ⟶ obj
  sq : IsPullback q f g (t.proj i)

attribute [instance] Stage.qp

namespace Stage

variable {t} {f : Y ⟶ X} (s r : t.Stage f)

lemma pe : P s.q := (t.pe _).base s.sq.flip

/-- Refinement comes with compatibility on the nose. -/
structure Refine where
  le : r.i ≤ s.i
  hom : s.obj ⟶ r.obj
  sq : IsPullback hom s.g r.g (t.sys.map le)
  comp : s.q ≫ hom = r.q

variable {s r}

def Refine.trans {r' : t.Stage f} (h : s.Refine r) (k : r.Refine r') :
    s.Refine r' where
  le := k.le.trans h.le
  hom := h.hom ≫ k.hom
  sq := by rw [← t.sys.map_trans k.le h.le]; exact h.sq.paste_horiz k.sq
  comp := by rw [← Category.assoc,h.comp,k.comp]

end Stage

end Tower

variable (k) [ChowField k] in
class TowerAPI : Prop where
  qp (X : Space k) [QP X] : Approximable X
  perf (X : Space k) [QP X] : Approximable (X.perfection (ringChar k))
  factor {X Y : Space k} [QP Y] (t : Tower X) (f : X ⟶ Y) :
    ∃ i, ∃ a, t.proj i ≫ a = f
  stage {X Y : Space k} {t : Tower X} {f : Y ⟶ X} (s : t.Stage f) : Approximable Y
  lift {X Y T : Space k} [QP T] {t : Tower X} {f : Y ⟶ X}
    (s : t.Stage f) (a : Y ⟶ T) :
    ∃ (u : t.Stage f) (_ : u.Refine s), ∃ b, u.q ≫ b = a
  compare {X Y : Space k} {t : Tower X} {f : Y ⟶ X} (s r : t.Stage f) :
    ∃ (u : t.Stage f) (_ : u.Refine s), Nonempty (u.Refine r)

end ChowBuild
end OAI.NumberTheory.Langlands.AG
