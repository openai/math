module

public import OAI.AlgebraicGeometry.Langlands.CFF.FunctionField.PerfectPlaces
public import OAI.AlgebraicGeometry.Langlands.CFF.Place.Specialize
public import OAI.NumberTheory.Langlands.AG.SpaceBase

/-! # Point of a space parametrized by a perfected curve -/

@[expose] public section

noncomputable section
open CategoryTheory Set OAI.NumberTheory.Langlands.AG Space

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k] [IsAlgClosed k] {D : FunctionField k} {X Y : Space k}

namespace FunctionField

variable (D)

abbrev Gen := CommAlgCat.of k D.Generic
abbrev Loc (w) := CommAlgCat.of k (D.localRing w)
abbrev Reg (S) := CommAlgCat.of k (D.reg S)

def locGen (w) : D.Loc w ⟶ D.Gen := CommAlgCat.ofHom (D.localRing w).val
def locRes (w) : D.Loc w ⟶ baseAlg k := CommAlgCat.ofHom (D.residue w)
def regGen (S) : D.Reg S ⟶ D.Gen := CommAlgCat.ofHom (D.reg S).val

variable {S T U : Set D.Places} {w : D.Places}

def regLoc (h : w ∉ S) : D.Reg S ⟶ D.Loc w :=
  CommAlgCat.ofHom (Subalgebra.inclusion (fun _ hx => D.mem_reg.mp hx _ h))

def regReg (h : S ⊆ T) : D.Reg S ⟶ D.Reg T :=
  CommAlgCat.ofHom (Subalgebra.inclusion (D.reg_mono h))

@[simp] theorem regLoc_locGen (h : w ∉ S) :
    D.regLoc h ≫ D.locGen w = D.regGen S := rfl

@[simp] theorem regReg_regGen (h : S ⊆ T) :
    D.regReg h ≫ D.regGen T = D.regGen S := rfl

@[simp] theorem regReg_regLoc (h : S ⊆ T) (h' : w ∉ T) :
    D.regReg h ≫ D.regLoc h' = D.regLoc (mt (@h w) h') := rfl

@[simp] theorem regReg_regReg (h : S ⊆ T) (h' : T ⊆ U) :
    D.regReg h ≫ D.regReg h' = D.regReg (h.trans h') := rfl

@[simp] theorem regReg_refl (h : S ⊆ S) : D.regReg h = 𝟙 _ := rfl

end FunctionField

/-- Point parametrized by a perfected curve, given via the generic point and
the local rings. Require that around each place we can spread over a cofinite set. -/
@[ext]
structure Net (D : FunctionField k) (X : Space k) where
  gen : X D.Gen
  loc (w : D.Places) : X (D.Loc w)
  eq_loc (w) : X.map (D.locGen w) (loc w) = gen
  spread (w : D.Places) : ∃ S : Set D.Places, S.Finite ∧ w ∉ S ∧
    ∃ y : X (D.Reg S), ∀ v (h : v ∉ S), X.map (D.regLoc h) y = loc v

namespace Net

variable (x : Net D X)

/-- A spread of the net. -/
structure Spread {S} (y : X (D.Reg S)) : Prop where
  gen : X.map (D.regGen S) y = x.gen
  loc (w) (h : w ∉ S) : X.map (D.regLoc h) y = x.loc w

/-- The specialization to the place. -/
def center (w : D.Places) : X (baseAlg k) := X.map (D.locRes w) (x.loc w)

/-- The generic point is defined over `k`. -/
def Const := x.gen ∈ Set.range (X.map (fromBase D.Gen))



def map (f : X ⟶ Y) : Net D Y where
  gen := f.app x.gen
  loc w := f.app (x.loc w)
  eq_loc w := by rw [← f.naturality, x.eq_loc]
  spread w := by
    obtain ⟨S,hs,hw,y,hy⟩ := x.spread w
    exact ⟨S,hs,hw,f.app y,fun v hv => by rw [← f.naturality,hy]⟩

@[simp] theorem gen_map (f : X ⟶ Y) : (x.map f).gen = f.app x.gen := rfl
@[simp] theorem loc_map (f : X ⟶ Y) (w) : (x.map f).loc w = f.app (x.loc w) := rfl
@[simp] theorem center_map (f : X ⟶ Y) (w) : (x.map f).center w = f.app (x.center w) :=
  (f.naturality _ _).symm

variable {x} {S T : Set D.Places} {y : X (D.Reg S)}

theorem Const.map (h : x.Const) (f : X ⟶ Y) : (x.map f).Const := by
  obtain ⟨a,ha⟩ := h
  exact ⟨f.app a, by rw [← f.naturality, ha, gen_map]⟩

theorem Spread.map (h : x.Spread y) (f : X ⟶ Y) : (x.map f).Spread (f.app y) where
  gen := by rw [← f.naturality, h.gen, gen_map]
  loc w hw := by rw [← f.naturality, h.loc, loc_map]

theorem Spread.mono (h : x.Spread y) (h' : S ⊆ T) : x.Spread (X.map (D.regReg h') y) where
  gen := by rw [← X.map_comp, D.regReg_regGen, h.gen]
  loc w hw := by rw [← X.map_comp, D.regReg_regLoc, h.loc]

theorem exists_spread (x : Net D X) (w) :
    ∃ S : Set D.Places, S.Finite ∧ w ∉ S ∧ ∃ y : X (D.Reg S), x.Spread y := by
  obtain ⟨S,hs,hw,y,hy⟩ := x.spread w
  refine ⟨S,hs,hw,y,?_,hy⟩
  rw [← D.regLoc_locGen hw, X.map_comp, hy, x.eq_loc]

end Net

end OAI.AlgebraicGeometry.Langlands.CFF
