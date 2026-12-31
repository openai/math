module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Control

/-! Permutations of arrays. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K] [QLinear K]
  (J : Ribbon K) (i : I) (X Y : PureWire c)

local notation "b" X:max => shelf J X i
local notation "m" => shelfMul J X Y i

private abbrev permHom (p : Equiv.Perm (X.idx i)) :=
  shelfMap J X X i (moveMatrix p)

private theorem incl_permHom (p : Equiv.Perm (X.idx i)) (j) :
    (b X).incl j ≫ₐ permHom J i X p = (b X).incl (p j) := by
  rw [permHom, shelfMap_move, J.change_self, Mor.aid_seq]

theorem shelfMap_perm_inv (p : Equiv.Perm (X.idx i)) :
    shelfMap J X X i (moveMatrix p) ≫ₐ shelfMap J X X i (moveMatrix p.symm) = aid _ := by
  change permHom J i X p ≫ₐ permHom J i X p.symm = aid _
  refine (b X).ext_out fun j => ?_
  rw [← Mor.seq_assoc, incl_permHom, incl_permHom, p.symm_apply_apply, Mor.seq_aid]

def shelfPerm (p : Equiv.Perm (X.idx i)) : IsoA (b X).obj (b X).obj where
  hom := shelfMap J X X i (moveMatrix p)
  inv := shelfMap J X X i (moveMatrix p.symm)
  hom_inv := shelfMap_perm_inv J i X p
  inv_hom := shelfMap_perm_inv J i X p.symm

theorem incl_shelfPerm (p) (j) :
    (b X).incl j ≫ₐ (shelfPerm J i X p).hom = (b X).incl (p j) :=
  incl_permHom ..

theorem shelfPerm_proj (p) (j) :
    (shelfPerm J i X p).hom ≫ₐ (b X).proj j = (b X).proj (p.symm j) := by
  refine (b X).ext_out fun k => ?_
  rw [← Mor.seq_assoc, incl_shelfPerm]
  rcases eq_or_ne j (p k) with rfl|h
  · rw [p.symm_apply_apply, BiproData.diag, BiproData.diag]
  · rw [BiproData.off _ h.symm, BiproData.off]
    exact fun e => h (e ▸ (p.apply_symm_apply j).symm)

set_option backward.isDefEq.respectTransparency.types false in
theorem shelfMul_prod (p : Equiv.Perm (X.idx i)) (q : Equiv.Perm (Y.idx i)) :
    (m).hom ≫ₐ (shelfPerm J i (X.tensor Y) (p.prodCongr q)).hom =
      ((shelfPerm J i X p).hom ⊗ₐ (shelfPerm J i Y q).hom) ≫ₐ (m).hom := by
  refine ((b X).tensor (b Y)).ext_out ?_
  rintro ⟨j,k⟩
  let t := (b X).incl j ⊗ₐ (b Y).incl k
  change t ≫ₐ _ = t ≫ₐ _
  unfold t
  erw [raₐ% tMap_seq_tMap, incl_shelfPerm, incl_shelfPerm,
    raₐ% shelfMul_incl, incl_shelfPerm, shelfMul_incl]
  rfl

local notation "L" => J.obj (X.energy i)
variable (g : Control X Y) (j : X.idx i)
local notation "wing" => IsoA.hom (shelfPerm J i Y (g.run i j))
local notation "gate" => IsoA.hom (shelfPerm J i (X.tensor Y) (g.perm i))

set_option backward.isDefEq.respectTransparency.types false in
theorem shelfMul_enter :
    (b X).incl j ▷ₐ (b Y).obj ≫ₐ (m).hom ≫ₐ gate =
      (L ◁ₐ wing) ≫ₐ (b X).incl j ▷ₐ (b Y).obj ≫ₐ (m).hom := by
  refine ((tLeft L).mapBipro (b Y)).ext_out fun k => ?_
  change (L ◁ₐ (b Y).incl k) ≫ₐ _ = (L ◁ₐ (b Y).incl k) ≫ₐ _
  erw [← raₐ% wl_seq, incl_shelfPerm, raₐ% wl_seq_wr, raₐ% wl_seq_wr,
    raₐ% shelfMul_incl, incl_shelfPerm, shelfMul_incl]
  rfl

omit [QLinear K] in
private theorem inv_proj (k) :
    (m).inv ≫ₐ (b X).proj j ⊗ₐ (b Y).proj k =
      (b (X.tensor Y)).proj (j,k) ≫ₐ (J.mul _ _).inv := by
  apply (m).hom_isIso.cancel_left.mp
  erw [(m).hom_inv_seq, ← Mor.seq_assoc, shelfMul_proj,
    Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]

theorem shelfMul_leave :
    gate ≫ₐ (m).inv ≫ₐ (b X).proj j ▷ₐ (b Y).obj =
      (m).inv ≫ₐ (b X).proj j ▷ₐ (b Y).obj ≫ₐ (L ◁ₐ wing) := by
  refine ((tLeft L).mapBipro (b Y)).ext_in fun k => ?_
  change _ ≫ₐ (L ◁ₐ (b Y).proj k) = _ ≫ₐ (L ◁ₐ (b Y).proj k)
  simp only [Mor.seq_assoc]
  erw [← wl_seq, shelfPerm_proj, wr_seq_wl, wr_seq_wl, inv_proj, inv_proj,
    raₐ% shelfPerm_proj]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
