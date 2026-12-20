module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenDefs

/-!
# Pencil modules on renamed axes

See also `Pen.pull` for more general substitutions, required to be finitely
supported.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

variable {T : Tower} {C : Sheet} (F : Pen T C) (S : Finset ℕ) (f : ℕ → ℕ) (b : HMat ℕ)

/-- Rename the axes of the input along `f` before applying `F`. -/
def ren : Pen T C where
  supp := S
  dom := {u | u.Width S ∧ u.ren f ∈ F.dom}
  obj u := F.obj (u.ren f)
  map u v s := F.map (u.ren f) (v.ren f) (T.ren f s)
  map_on _ _ _ := F.map_on ..

@[simp] lemma ren_supp : (F.ren S f).supp = S := rfl

lemma ren_dom :
    (F.ren S f).dom = {u | u.Width S ∧ u.ren f ∈ F.dom} := rfl

@[simp] lemma mem_ren_dom (u) :
    u ∈ (F.ren S f).dom ↔ u.Width S ∧ u.ren f ∈ F.dom := Iff.rfl

@[simp] lemma ren_obj (u) : (F.ren S f).obj u = F.obj (u.ren f) := rfl

@[simp] lemma ren_map (u v s) :
    (F.ren S f).map u v s = F.map (u.ren f) (v.ren f) (T.ren f s) := rfl

/-- Rename the axes of the input along `f` and add a constant perturbation
before applying `F`. -/
def renAdd : Pen T C where
  supp := S
  dom := {u | u.Width S ∧ u.ren f + b ∈ F.dom}
  obj u := F.obj (u.ren f + b)
  map u v s := F.map (u.ren f + b) (v.ren f + b) (T.ren f s)
  map_on _ _ _ := F.map_on ..

@[simp] lemma renAdd_supp : (F.renAdd S f b).supp = S := rfl

lemma renAdd_dom :
    (F.renAdd S f b).dom = {u | u.Width S ∧ u.ren f + b ∈ F.dom} := rfl

@[simp] lemma mem_renAdd_dom (u) :
    u ∈ (F.renAdd S f b).dom ↔ u.Width S ∧ u.ren f + b ∈ F.dom := Iff.rfl

@[simp] lemma renAdd_obj (u) : (F.renAdd S f b).obj u = F.obj (u.ren f + b) := rfl

@[simp] lemma renAdd_map (u v s) :
    (F.renAdd S f b).map u v s = F.map (u.ren f + b) (v.ren f + b) (T.ren f s) := rfl

@[simp] lemma renAdd_zero : F.renAdd S f 0 = F.ren S f := by
  simp [renAdd, ren]

end OAI.NumberTheory.BSD.RADCOM.Pen
