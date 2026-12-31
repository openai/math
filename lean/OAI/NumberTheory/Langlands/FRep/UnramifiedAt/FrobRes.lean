module

public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.FRep.GlobalRes
public import OAI.NumberTheory.Langlands.FinPlace.RelativeOf
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Frobenius compatibility of restriction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open AbsGal

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
  {k : Type} [Field k] {X : FRep k (AbsGal F)}
  (f : ClosureHom F L)
  {v : FinPlace F} {w : FinPlace L}

lemma UnramifiedAt.charpoly_galRes (h : X.UnramifiedAt v)
    (hw : w.restrict f.base = v)
    {σ : AbsGal w.Comp} {τ : AbsGal v.Comp}
    (hd : degree w.Comp σ = degree v.Comp τ) :
    (X.galRes f).charpoly (w.loc.galMap σ) =
      X.charpoly (v.loc.galMap τ ^ w.inertiaDegOf f.base) := by
  have he : resDegree v.Comp w.Comp = w.inertiaDegOf f.base := by
    rw [resDegree, v.resCard_comp, w.resCard_comp, ← FinPlace.q_pow_inertiaDegOf hw, Nat.log_pow v.one_lt_q]
  rw [← map_pow, ← he]
  change ((X.galRes f).loc w).charpoly σ = _
  rw [(X.loc_galRes f hw).charpoly]
  exact Unramified.charpoly_galRes_eq h _ (FinPlace.mapBar_isometry _ hw) hd

lemma UnramifiedAt.charpoly_galRes_aFrob (h : X.UnramifiedAt v)
    (hw : w.restrict f.base = v) :
    (X.galRes f).charpoly w.aFrob = X.charpoly (v.aFrob ^ w.inertiaDegOf f.base) :=
  h.charpoly_galRes f hw (by simp)

lemma UnramifiedAt.aFrobRoots_galRes [IsAlgClosed k] (h : X.UnramifiedAt v)
    (hw : w.restrict f.base = v) :
    (X.galRes f).aFrobRoots w = (X.aFrobRoots v).map (· ^ w.inertiaDegOf f.base) := by
  unfold aFrobRoots
  rw [← roots_pow, roots, h.charpoly_galRes_aFrob f hw]
  rfl

lemma UnramifiedAt.charpoly_galRes_gFrob (h : X.UnramifiedAt v)
    (hw : w.restrict f.base = v) :
    (X.galRes f).charpoly w.gFrob = X.charpoly (v.gFrob ^ w.inertiaDegOf f.base) :=
  h.charpoly_galRes f hw (by simp)

lemma UnramifiedAt.gFrobRoots_galRes [IsAlgClosed k] (h : X.UnramifiedAt v)
    (hw : w.restrict f.base = v) :
    (X.galRes f).gFrobRoots w = (X.gFrobRoots v).map (· ^ w.inertiaDegOf f.base) := by
  unfold gFrobRoots
  rw [← roots_pow, roots, h.charpoly_galRes_gFrob f hw]
  rfl

end OAI.NumberTheory.Langlands.FRep
