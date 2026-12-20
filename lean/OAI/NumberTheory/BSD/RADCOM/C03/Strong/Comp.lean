module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Comp

/-! Composition of strong maps. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Strong
open Sheet

variable {U W V Z : Coh} [U.Strict] [W.Strict] [V.Strict] [Z.Strict]

theorem toMap_injective : Function.Injective (toMap : W.Strong V → W.Map V) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ h; cases h; rfl

theorem ext {F G : W.Strong V}
    (hc : ∀ f, F.c.arr f = G.c.arr f)
    (hg : ∀ f, F.g.arr f = G.g.arr f) :
    F = G :=
  toMap_injective (Coh.Map.ext hc hg)

def id (W : Coh) [W.Strict] : W.Strong W where
  toMap := Coh.Map.id W
  P_fin _ _ _ _ _ _ := rfl

def comp (G : W.Strong V) (F : U.Strong W) : U.Strong V where
  toMap := G.toMap.comp F.toMap
  P_fin {A} h _ p t nn le := by
    refine (G.P_fin (F.bundle h) (p.map F.g.cut) t nn ?_).trans (F.P_fin h p t nn le)
    intro i
    rw [F.eta_ob, ← F.g.cut_full (F.g.dom_all _)]
    exact F.g.cut_mono (le i)

theorem id_toMap : (id W).toMap = Coh.Map.id W := rfl

theorem comp_toMap (G : W.Strong V) (F : U.Strong W) :
    (G.comp F).toMap = G.toMap.comp F.toMap := rfl

variable (W)

@[simp] theorem id_c_ob (x) : (id W).c.ob x = x := rfl
@[simp] theorem id_c_arr (x) : (id W).c.arr x = x := rfl
@[simp] theorem id_c_cut (x) : (id W).c.cut x = x := rfl
@[simp] theorem id_g_ob (x) : (id W).g.ob x = x := rfl
@[simp] theorem id_g_arr (x) : (id W).g.arr x = x := rfl
@[simp] theorem id_g_cut (x) : (id W).g.cut x = x := rfl

variable {W} (H : V.Strong Z) (G : W.Strong V) (F : U.Strong W)

@[simp] theorem comp_c_ob (x) : (G.comp F).c.ob x = G.c.ob (F.c.ob x) := rfl
@[simp] theorem comp_c_arr (x) : (G.comp F).c.arr x = G.c.arr (F.c.arr x) := rfl
@[simp] theorem comp_c_cut (x) : (G.comp F).c.cut x = G.c.cut (F.c.cut x) := rfl
@[simp] theorem comp_g_ob (x) : (G.comp F).g.ob x = G.g.ob (F.g.ob x) := rfl
@[simp] theorem comp_g_arr (x) : (G.comp F).g.arr x = G.g.arr (F.g.arr x) := rfl
@[simp] theorem comp_g_cut (x) : (G.comp F).g.cut x = G.g.cut (F.g.cut x) := rfl

@[simp] theorem comp_id : F.comp (id U) = F := by apply ext <;> intro <;> rfl

@[simp] theorem id_comp : (id W).comp F = F := by apply ext <;> intro <;> rfl

theorem comp_assoc : (H.comp G).comp F = H.comp (G.comp F) := by apply ext <;> intro <;> rfl

end OAI.NumberTheory.BSD.RADCOM.Coh.Strong
