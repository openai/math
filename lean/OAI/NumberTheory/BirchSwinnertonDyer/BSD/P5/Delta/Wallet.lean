module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lambda
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns

/-!
# Integral objects and rational arrows

The pinned arithmetic category: objects integral, arrows with a
fixed denominator. Keeping the actual integral object avoids a choice
of splitting idempotents in the test.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory Log P3.Vol

variable {P : Probe} [P.Saturated] (W : Lat P)

/-- Raw integral objects, rational arrows. -/
abbrev Wallet :=
  InducedCategory (Raw W.AQ) (Raw.baseChange W.aAQ).obj

namespace Wallet

/-- Rational data. -/
abbrev bill : Wallet W ⥤ Raw W.AQ :=
  inducedFunctor _

/-- Integral input. -/
abbrev add : Raw W.A ⥤ Wallet W where
  obj X := X
  map f := ⟨(Raw.baseChange W.aAQ).map f⟩
  map_id X := InducedCategory.hom_ext ((Raw.baseChange W.aAQ).map_id X)
  map_comp f g := InducedCategory.hom_ext ((Raw.baseChange W.aAQ).map_comp f g)

instance : (add W).Additive where
  map_add := InducedCategory.hom_ext ((Raw.baseChange W.aAQ).map_add ..)

instance : (add W).Faithful where
  map_injective h := (Raw.faithful_baseChange _ W.aAQ_injective).map_injective
    (congrArg (bill W).map h)

/-- Underlying integral object. -/
abbrev back {W : Lat P} (X : Wallet W) : Raw W.A := X

/-- Realize on lattices. -/
def see : Wallet W ⥤ Lat P :=
  bill W ⋙ Raw.baseChange W.aqΛ ⋙ W.eval

instance : (see W).Additive := by unfold see; infer_instance
instance : (see W).Faithful := by
  have := Raw.faithful_baseChange _ W.aqΛ_injective
  unfold see; infer_instance

lemma see_add : add W ⋙ see W = W.evalA := rfl

lemma tame {X Y : Wallet W} (f : X ⟶ Y) :
    ((see W).map f).IsTame :=
  W.isTame_eval _

variable {W}

lemma clears {X Y : Wallet W} (f : X ⟶ Y) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : back X ⟶ back Y, (add W).map a = n • f := by
  let F := bill W ⋙ Raw.baseChange W.aqΛ
  let g : W.extend.obj (back X) ⟶ W.extend.obj (back Y) := F.map f
  obtain ⟨n,h,d⟩ := RatSpan.cleared_family
    (S:=W.integral) (f:=fun (i,j) => g.matrix i j)
    (fun (i,j) => W.aqΛ_mem (((bill W).map f).matrix i j))
  have u : Depth.IntMap (n • g) := by
    intro i j
    have e (n : ℕ) : (n • g).matrix i j = n • g.matrix i j := by
      induction n with
      | zero => simp
      | succ n ih => simp [succ_nsmul, ih, add_mul]
    rw [e]; exact d (i,j)
  refine ⟨n,h,W.lowerMap (n • g) u,?_⟩
  have := Raw.faithful_baseChange _ W.aqΛ_injective
  apply F.map_injective
  rw [F.map_nsmul]
  exact W.extend_lowerMap (n • g) u

end Wallet

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
