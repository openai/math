module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Thickness
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber.WardMist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.NatDuration

/-!
# Chamber action of t

Action of t has duration one copy of the leg: an invertible
homogeneous operation of fee −leg, relaxed. This is the statement of `duration`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Common Hodge
open scoped ObjLinear

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.NatDuration.t_layer
    {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    {I : Type} [Finite I] [LinearOrder I] {D : Type*} [Category* D] [Abelian D]
    {F : Sh I T D} {p r : Cut T} {f : QSlot F [r] ⟶ QSlot F [r]}
    (hf : P3.Patch.NatDuration f p) (h : p ≤ r) (k : r ≤ p + p) (d : T) :
    ∃ e : (Γ (QSlot F [p])).obj d ≅ (Γ (QSlot F [p])).obj (d - p.val),
      (Γmap f).app d =
        (Γmap (QSlot.shrink F h)).app d ≫
        e.hom ≫ (Γmap (QSlot.tailTo F p p r k).asNat').app d := by
  obtain ⟨a, ha, rfl⟩ := hf
  change a.IsInvertible at ha
  have hr : QSlot.Restr F [r] [p] := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact (QSlot.killed _ List.mem_cons_self).mono h
  have ui : (a.descend hr hr).IsInvertible :=
    ha.transfer _ (QSlot.res_isQuotient hr) (QSlot.res_isQuotient hr) (a.res_descend hr hr)
  have i := ui.app_eq (show d + -p.val = d - p.val from (sub_eq_add_neg ..).symm)
  refine ⟨(sections I D).mapIso (asIso ((a.descend hr hr).app d _ _)), ?_⟩
  have hd : d + -p.val ≤ d - p.val := by rw [sub_eq_add_neg]
  change (sections I D).map (a.app d d _) =
    (sections I D).map ((QSlot.res _ _ _ hr).app d) ≫
    (sections I D).map ((a.descend hr hr).app d (d - p.val) hd) ≫
    (sections I D).map ((QSlot.tailTo F p p r k).app (d - p.val) d _)
  rw [← Functor.map_comp, ← Functor.map_comp, a.res_descend_assoc]
  erw [QSlot.shrink_tailTo F h k, Sat.post]

namespace Chamber

variable {C : Context} {W : WX C}
variable {ps : List (Cut W.T)} {x : W.I} {a b : ℝ} {τ : ℕ}

lemma duration (h : W.Chamber ps x a b τ) (p : Nat.Primes) :
    P3.Patch.NatDuration (h.mist p (GJet.t p τ)).coeHom (W.bandCut h.bounded.light x h.le) := by
  exact h.duration_t p

end Chamber
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
