module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Cancel

/-!
# Paths and relations in diagrams

With identity, composition and zero. Evaluation on raw tables
is defined even before imposing validity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

namespace Net

inductive Path (N : Net) : N.V → N.V → Type
  | edge (e : N.E) : Path N (N.src e) (N.tgt e)
  | id (i : N.V) : Path N i i
  | zero (i j : N.V) : Path N i j
  | comp {i j k} (p : Path N j k) (q : Path N i j) : Path N i k

structure Rel (N : Net) where
  {src : N.V}
  {tgt : N.V}
  lhs : N.Path src tgt
  rhs : N.Path src tgt

end Net

variable {C : Sheet} {N M : Net} {i j : N.V}

namespace Table

@[simp]
def path (X : C.Table N) : {i j : N.V} → N.Path i j → C.Arr
  | _,_, .edge e => X.arr e
  | _,_, .id v => (X.obj v).id
  | _,_, .zero u v => (X.obj u).zero (X.obj v)
  | _,_, .comp p q => path X p ⊚ path X q

def Models (X : C.Table N) (r : N.Rel) : Prop :=
  X.path r.lhs = X.path r.rhs

theorem models_mk (X : C.Table N) (p q : N.Path i j) :
    X.Models (.mk p q) ↔ X.path p = X.path q := Iff.rfl

variable {X Y : C.Table N}

theorem Valid.on_path (hx : X.Valid) (p : N.Path i j) :
    X.path p :ₒ X.obj i ⟶ X.obj j := by
  induction p with
  | edge e => simpa using hx e
  | id i => rw [path]; exact ⟨rfl,rfl⟩
  | zero i j => rw [path]; exact ⟨rfl,rfl⟩
  | comp p q hp hq => rw [path]; exact hp.comp hq

namespace IsHom

variable {m : N.V → C.Arr} (hm : X.IsHom Y m)
include hm

theorem comm_path (p : N.Path i j) :
    m j ⊚ X.path p = Y.path p ⊚ m i := by
  induction p with
  | edge e => simpa using hm.comm e
  | id i =>
    rw [path, path, Arr.comp_id (hm.on i).src, Arr.id_comp (hm.on i).tgt]
  | zero i j =>
    rw [path, path, Arr.comp_zero, Arr.zero_comp, (hm.on i).src, (hm.on j).tgt]
  | comp p q hp hq =>
    rw [path, path, ← Arr.comp_assoc, hp, Arr.comp_assoc, hq, Arr.comp_assoc]

theorem models_of_mono (hx : X.Valid) {r : N.Rel} (h : Y.Models r)
    (mono : (m r.tgt).Mono) :
    X.Models r := by
  unfold Models at *
  refine mono.cancel ((hx.on_path _).tgt.trans (hm.on _).src.symm)
    ((hx.on_path _).tgt.trans (hm.on _).src.symm) ?_
  rw [hm.comm_path, hm.comm_path, h]

theorem models_of_epi (hy : Y.Valid) {r : N.Rel} (h : X.Models r)
    (epi : (m r.src).Epi) :
    Y.Models r := by
  unfold Models at *
  refine epi.cancel ((hm.on _).tgt.trans (hy.on_path _).src.symm)
    ((hm.on _).tgt.trans (hy.on_path _).src.symm) ?_
  rw [← hm.comm_path, ← hm.comm_path, h]

end IsHom
end Table

namespace Net

/-- Substitution of paths in a larger diagram. -/
structure Subst (N M : Net) where
  vertex : N.V → M.V
  edge (e : N.E) : M.Path (vertex (N.src e)) (vertex (N.tgt e))

namespace Subst

variable (s : N.Subst M)

@[simp]
def path : {i j : N.V} → N.Path i j → M.Path (s.vertex i) (s.vertex j)
  | _,_, .edge e => s.edge e
  | _,_, .id _ => .id _
  | _,_, .zero _ _ => .zero _ _
  | _,_, .comp p q => .comp (path p) (path q)

def rel (r : N.Rel) : M.Rel := .mk (s.path r.lhs) (s.path r.rhs)

end Subst
end Net

namespace Table

def subst (X : C.Table M) (s : N.Subst M) : C.Table N where
  obj i := X.obj (s.vertex i)
  arr e := X.path (s.edge e)

theorem Valid.subst {X : C.Table M} (hx : X.Valid) (s : N.Subst M) :
    (X.subst s).Valid :=
  fun e ↦ hx.on_path (s.edge e)

theorem IsHom.subst {X Y : C.Table M} {m : M.V → C.Arr} (hm : X.IsHom Y m)
    (s : N.Subst M) :
    (X.subst s).IsHom (Y.subst s) (m ∘ s.vertex) :=
  ⟨fun _ ↦ hm.on _, fun _ ↦ hm.comm_path _⟩

theorem path_subst (X : C.Table M) (s : N.Subst M) (p : N.Path i j) :
    X.path (s.path p) = (X.subst s).path p := by
  induction p with
  | edge e => rw [Net.Subst.path, path]; rfl
  | id i => rw [Net.Subst.path, path, path]; rfl
  | zero i j => rw [Net.Subst.path, path, path]; rfl
  | comp p q hp hq => rw [Net.Subst.path, path, path, hp, hq]

theorem models_subst (X : C.Table M) (s : N.Subst M) (r : N.Rel) :
    X.Models (s.rel r) ↔ (X.subst s).Models r := by
  change X.path (s.path _) = X.path (s.path _) ↔ _
  rw [path_subst, path_subst, Models]

end Table
end OAI.NumberTheory.BSD.RADCOM.Sheet
