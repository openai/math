module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FanWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FanDetect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Through.Broadcast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.ExtendRectangle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh

/-!
# Unary shift existence and detection (finite coefficients)
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open _root_.CategoryTheory CategoryTheory Limits SharedCat P3 Log

variable (R : Realization) [R.World] {I : Type} [Finite I] [LinearOrder I]
  (m : ℕ) [NeZero m] (B : AxBlock ℝ I)

open AxBlock
attribute [local instance 2000] Preorder.smallCategory

theorem framem_box :
    P2.Rect.BoxLaw 0 (rects ⋙ P2.Γ ((R.framem m).mat B)) := by
  intro i x
  exact ((R.framem m).stack (spot i) (rest i) (single_sub rfl) (B.without_sub i)
    (single_disjoint rfl)).binary_rect x (R.singleTxnMod (B.k i) m).binary_line

theorem framem_singleTest_post {D : Type*} [Category* D] [Abelian D]
    (F G : Obj (RawOver (R.paletteMod m B.s)) ⥤ D)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    SingleTest (P2.Γ ((R.framem m).mat B) ⋙ F) (P2.Γ ((R.framem m).mat B) ⋙ G) := by
  have := F.additive_of_preserves_binary_products
  have := G.additive_of_preserves_binary_products
  intro d q
  exact singleTest_of_rect (F := P2.Γ ((R.framem m).mat B) ⋙ F)
    (G := P2.Γ ((R.framem m).mat B) ⋙ G)
    (fun i s => (R.framem_box m B i s).post F)
    (fun i s => (R.framem_box m B i s).post G)
    (RectFaithful.sat (by intro J u v; exact R.rect_faithful_mod m B F G))

theorem framem_sat_injective (d) :
    Function.Injective (fun g : Sat ((R.framem m).mat B) ((R.framem m).mat B) d => g.Γ) := by
  let h := (R.framem m).isSheaf B
  intro f g (eq : f.Γ = g.Γ)
  exact Sat.ext_Γ_high h h (by simp [eq])

theorem fan_exists {x : ℝ} {d : Pole}
    (f : R.OSat x d) (i : I) (hi : B.k i = x) :
    ∃ g : Sat ((R.framem m).mat B) ((R.framem m).mat B) (.unary i d),
      (R.wireTxn m B i hi).Rel f g := by
  let W := R.framem m
  refine Through.exists_extend
    (W.stack (spot i) (rest i) (single_sub hi) (B.without_sub i) (single_disjoint hi))
    (R.singleTxnMod x m) _ f (fun _ => Vec.span_univ _)
    (W.unitPt (B.without i)).val ?_ (R.rect_bijective_mod m B _).2
    ((W.isSheaf B).sat_lift (W.isSheaf B))
  intro p v
  rw [wireTxn_pt]
  exact W.stack_unit _ _ _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
