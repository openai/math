module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Trans
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reassociate

/-! # Bundled monoidal transformations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {B C D E : Sheet} [B.Tensor] [C.Tensor] [D.Tensor] [E.Tensor]

/-- Monoidal natural iso. -/
structure MonIso (F G : C.Map D) [F.Sym] [G.Sym] extends F.Trans G where
  isIso : toTrans.IsIso
  monoidal : toTrans.Monoidal

namespace MonIso

variable {F G H : C.Map D} [F.Sym] [G.Sym] [H.Sym]

def trans (p : F.MonIso G) (q : G.MonIso H) : F.MonIso H :=
  ⟨_, q.isIso.comp p.isIso, q.monoidal.comp p.monoidal⟩

def symm [F.Total] (p : F.MonIso G) : G.MonIso F :=
  ⟨p.toTrans.inv p.isIso (by intros; wt), Trans.isIso_inv _ _, p.monoidal.inv ..⟩

def pre (p : F.MonIso G) (K : B.Map C) [K.Sym] : (F.comp K).MonIso (G.comp K) :=
  ⟨_, p.isIso.pre K, p.monoidal.pre K⟩

def post (p : F.MonIso G) (K : D.Map E) [K.Sym] : (K.comp F).MonIso (K.comp G) :=
  ⟨p.toTrans.post K (p.isIso.postDom K), p.isIso.post K _, p.monoidal.post ..⟩

def ofEqStrict [F.StrictMul] [G.StrictMul] [G.Total]
    (ob : ∀ X, F.ob X = G.ob X) (arr : ∀ f, F.arr f = G.arr f) :
    F.MonIso G := by
  have t := Trans.isId_ofEq (by intros; wt) (fun X _ ↦ ob X) (fun f _ _ ↦ arr f)
  exact ⟨_, t.isIso, t.monoidal_strict⟩

def assoc (F : D.Map E) (G : C.Map D) (H : B.Map C) [F.Sym] [G.Sym] [H.Sym] :
    ((F.comp G).comp H).MonIso (F.comp (G.comp H)) := by
  have t := Trans.isId_ofEq (fun X ↦ (assoc_dom F G H X).mp)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  exact ⟨_, t.isIso, t.monoidal (assoc_unit ..) (fun _ _ ↦ assoc_split F G H)⟩

end MonIso
end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
