module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Door
public import OAI.NumberTheory.Langlands.IsCharge
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk

/-!
# Invariance at an apex

For gates and leading payments under change of choice of
contact operation (vertical estimates). The comparison
can be after a fixed display functor on a larger layout.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Cache Sweep _root_.CategoryTheory DG

variable {M : Type}

lemma quote_apex {X Y : Dial} {f : X.C ⟶ Y.C} {a b : Nick M X.C X.C}
    {home : ℚ → Set X.C.Obj} {B : Bulletin} {w : M} {t c ξ r : ℝ}
    (showing : X.Shows Y f 1)
    (peak : ∃ z, a.Square z f f ∧ b.Square z f f)
    (quoted : B.Quote home (press b w) t c ξ r) :
    B.Quote home (press a w) t c ξ r := by
  obtain ⟨z,h,k⟩ := peak
  intro _ _ _ _ _ _ ask ht hc hξ
  obtain ⟨g,fits,cov,tiny⟩ := quoted _ _ _ _ _ _ ask ht hc hξ
  refine ⟨g,fits,fun u lu hu v p => ?_,tiny⟩
  change r * miss _ _ _ ≤ _
  rw [Gift.miss_across h (showing u) (Iso.refl _),
    ← Gift.miss_across k (showing u) (Iso.refl _)]
  exact cov u lu hu v p

variable {X Y : DGCat.{0}} [Stable Y]

lemma wage_apex {a b : Nick M X X} {f : X ⟶ Y} {x : X.Obj → ℂ} {y : Y.triCat → ℂ}
    (peak : ∃ z, a.Square z f f ∧ b.Square z f f)
    (grow : ∀ v, x v = y (f.obj v))
    (charge : IsCharge y) (v : X.Obj) :
    x (a.tgt.ob v) = x (b.tgt.ob v) := by
  obtain ⟨_,h,k⟩ := peak
  rw [grow, grow]
  exact charge.iso (Row.tgtIso ((h.eval v).some ≪≫ (k.eval v).some.symm))

lemma wage_iso {a b : Nick M X Y} {y : Y.triCat → ℂ}
    (charge : IsCharge y) (e : Nonempty (a ≅ b)) (v : X.Obj) :
    y (a.tgt.ob v) = y (b.tgt.ob v) :=
  charge.iso (Row.tgtIso (Nick.evalIso e.some v))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
