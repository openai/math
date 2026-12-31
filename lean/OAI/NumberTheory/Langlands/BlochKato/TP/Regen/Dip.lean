module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.ReadOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Lit.Light
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Shift

/-!
# Fetch respects window representatives

as soon as it is defined appropriately (readway) on raw, fog and X.
No additional expense hypothesis.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open Scale Studio Fabric

variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T]
variable {F G : Fabric R T} {s t p u : T}

open Classical in
/-- Fetch after increase through `t`. -/
def dip (F : Fabric R T) (s t p u : T) : F.W u →ₗ[R] F.W s :=
  if h : u ≤ t then F.fetch s t p ∘ₗ F.Wup h else 0

lemma dip_apply (h : u ≤ t) (v : F.W u) :
    dip F s t p u v = F.fetch s t p (F.Wup h v) := by
  rw [dip,dite_eq_left h,LinearMap.comp_apply]

lemma dip_same (v : F.W t) :
    dip F s t p t v = F.fetch s t p v := by rw [dip_apply le_rfl]; rfl

lemma dip_iff (f : F.Readway s t p) (h : u ≤ t) (v : F.W u) (w : F.W s) :
    dip F s t p u v = w ↔ v.val - w.val ∈ (F.w (t-p)).space := by
  rw [dip_apply h]
  exact f.fetch_iff ..

variable [IsOrderedAddMonoid T]

lemma map_dip (m : Op F G ∅ 0)
    (f : F.Readway s t p) (g : G.Readway s t p) (v : F.W u) :
    m.Wmap (add_zero s).le (dip F s t p u v) =
      dip G s t p u (m.Wmap (add_zero u).le v) := by
  by_cases h : u ≤ t
  · rw [dip_apply h,dip_apply h,m.Wmap_fetch f g _ (add_zero t).le,
      Op.Wmap_pre, Op.Wmap_post]
  simp [dip,h]

variable {a : Dust F} {d : HZ}

private lemma shift (l : a.Lit s) (hd : Den d) {v x} :
    l.lightWin.Rep d v x ↔
      (l.toOK.fade d.intReal ∅).Wmap (add_zero s).le v =
      ((l.toOK.shift_goes hd).carries.op ∅).Wmap (add_zero s).le x := by
  let Y := a.fog d.intReal
  have fv : (Y.Wcycles s ((l.toOK.fade d.intReal ∅).Wmap (add_zero s).le v)).val =
      (l.toOK.wFade d.intReal s).f (F.Wcycles s v).val := by
    apply (Y.rf_empty_bij s).1
    exact (Op.castZ_Wmap_val ..).trans (l.toOK.fade_rf _ _ _ _)
  rw [l.light_rep hd,l.toOK.shift_w hd,Carries.op_Wmap,← fv]
  symm
  exact (Subtype.val_injective.comp (Y.Wcycles s).injective).eq_iff.symm

lemma dip_rep (ls : a.Lit s) (lu : a.Lit u) (hd : Den d)
    (f : F.Readway s t p) (g : a.X.Readway s t p)
    (k : (a.fog d.intReal).Readway s t p) {v x}
    (hv : lu.lightWin.Rep d v x) :
    ls.lightWin.Rep d (dip F s t p u v) (dip a.X s t p u x) := by
  rw [shift _ hd,map_dip _ f k,map_dip _ g k,(shift _ hd).mp hv]

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
