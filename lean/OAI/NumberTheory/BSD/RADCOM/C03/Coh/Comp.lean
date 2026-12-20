module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Ext

/-! Composition and extensionality for maps of coherent categories. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Map
open Sheet

variable {U W V Z : Coh} [U.Strict] [W.Strict] [V.Strict] [Z.Strict]

theorem ext' {F G : W.Map V} (hc : F.c = G.c) (hg : F.g = G.g) : F = G := by
  rcases F with @⟨c, g, ct, cp, cs, cs', gt, gp, gs, gs', _⟩
  rcases G with @⟨d, h, dt, dp, ds, ds', ht, hp, hs, hs', _⟩
  cases hc; cases hg
  have ec := Sheet.Map.Sym.unique_strict cs ds cs'.toStrictMul ds'.toStrictMul
  have eg := Sheet.Map.Sym.unique_strict gs hs gs'.toStrictMul hs'.toStrictMul
  have pc := Sheet.Map.PP.unique cp dp
  have pg := Sheet.Map.PP.unique gp hp
  cases ec; cases eg; cases pc; cases pg
  rfl

theorem ext {F G : W.Map V}
    (hc : ∀ f, F.c.arr f = G.c.arr f)
    (hg : ∀ f, F.g.arr f = G.g.arr f) :
    F = G :=
  ext' (Sheet.Map.ext_total hc) (Sheet.Map.ext_total hg)

theorem Over.g_eq {F : W.Map V} {g : W.G.Map V.G}
    [g.Total] [g.PP] (h : F.Over g) : F.g = g :=
  Sheet.Map.ext_total h.arr

theorem over_of_eq {F : W.Map V} {g : W.G.Map V.G}
    [g.Total] [g.PP] (h : F.g = g) : F.Over g where
  ob x := congrArg (fun f => f.ob x) h
  arr x := congrArg (fun f => f.arr x) h
  cut := Sheet.Map.cut_eq_of_arr (fun x => congrArg (fun f => f.arr x) h)

/-- Identity. -/
def id (W : Coh) [W.Strict] : W.Map W where
  c := W.C.idMap
  g := W.G.idMap
  eta_ob _ := rfl
  eta_arr _ := rfl
  rk _ := rfl
  d _ := rfl
  bundle h := h
  roof _ := rfl

/-- Composition. -/
def comp (G : W.Map V) (F : U.Map W) : U.Map V where
  c := G.c.comp F.c
  g := G.g.comp F.g
  eta_ob _ := (G.eta_ob _).trans (congrArg G.g.ob (F.eta_ob _))
  eta_arr _ := (G.eta_arr _).trans (congrArg G.g.arr (F.eta_arr _))
  rk _ := (G.rk _).trans (F.rk _)
  d _ := (G.d _).trans (F.d _)
  bundle h := G.bundle (F.bundle h)
  roof _ := (congrArg G.c.arr (F.roof _)).trans (G.roof _)

variable (W)

@[simp] theorem id_c_ob (x) : (id W).c.ob x = x := rfl
@[simp] theorem id_c_arr (x) : (id W).c.arr x = x := rfl
@[simp] theorem id_c_cut (x) : (id W).c.cut x = x := rfl
@[simp] theorem id_g_ob (x) : (id W).g.ob x = x := rfl
@[simp] theorem id_g_arr (x) : (id W).g.arr x = x := rfl
@[simp] theorem id_g_cut (x) : (id W).g.cut x = x := rfl

variable {W} (H : V.Map Z) (G : W.Map V) (F : U.Map W)

@[simp] theorem comp_c_ob (x) : (G.comp F).c.ob x = G.c.ob (F.c.ob x) := rfl
@[simp] theorem comp_c_arr (x) : (G.comp F).c.arr x = G.c.arr (F.c.arr x) := rfl
@[simp] theorem comp_c_cut (x) : (G.comp F).c.cut x = G.c.cut (F.c.cut x) := rfl
@[simp] theorem comp_g_ob (x) : (G.comp F).g.ob x = G.g.ob (F.g.ob x) := rfl
@[simp] theorem comp_g_arr (x) : (G.comp F).g.arr x = G.g.arr (F.g.arr x) := rfl
@[simp] theorem comp_g_cut (x) : (G.comp F).g.cut x = G.g.cut (F.g.cut x) := rfl

@[simp] theorem comp_id : F.comp (id U) = F := by apply ext <;> intro <;> rfl

@[simp] theorem id_comp : (id W).comp F = F := by apply ext <;> intro <;> rfl

theorem comp_assoc : (H.comp G).comp F = H.comp (G.comp F) := by apply ext <;> intro <;> rfl

end OAI.NumberTheory.BSD.RADCOM.Coh.Map
