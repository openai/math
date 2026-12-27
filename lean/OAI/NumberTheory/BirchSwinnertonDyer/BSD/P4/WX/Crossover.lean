module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conjugation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TateStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Distance

/-!
# Back to ordinary steps

Using unpinning to give step inversion on a mixed pin, rationally.
This is used in turn to build ordinary transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

lemma sheet_back
    {I : Type*} {T U : Type*}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {C D : Type*} [Category* C] [Category* D]
    {X X' : Sh I T C} {Y Y' : Sh I U C}
    {τ : TMap T U} {s : PullSheet τ X Y} {t : PullSheet τ X' Y'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} (h : s.NatRel t f g)
    (F : C ⥤ D) (h' : IsIso ((Sh.push F).map g)) :
    IsIso ((Sh.push F).map f) := by
  have : IsIso ((Sh.push F).map f ≫ (Sh.push F).map t.iso.hom) := by
    rw [← Functor.map_comp, h, Functor.map_comp]
    have : IsIso ((Sh.push F).map (Functor.whiskerLeft τ.functor g)) :=
      inferInstanceAs (IsIso (Functor.whiskerLeft τ.functor ((Sh.push F).map g)))
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((Sh.push F).map t.iso.hom)

lemma crossover {C : Context} (W : WX C) (a : Letter) (j : W.I)
    {c d : W.α → ℝ} (hh : ∀ i, a.Before (c i) (d i))
    (hc : W.Valid (fun i => .ins a j (c i)))
    (hd : W.Valid (fun i => .ins a j (d i)))
    {w} (hw : W.Valid w)
    (p : Cut W.P) (pin : ∀ i, (p.val i).IsPin)
    (dur : ∃ k, Poly W.b.u k ∧ ∀ i g, p.val i g ≤ k i * Real.exp (min (c i) (d i))) :
    IsIso ((Sh.push ((Glass.rat C.R).change W)).map
      (QSlot.map [unaryCut j p]
        (W.old.evalX0 (fun i => (WOp.cutoff a j (c i) (d i)).right (w i))))) := by
  refine sheet_back ((page_left (Station.Ports.cutoff (S := W.old) _ _ _ _ hh hc hd)
    (.id _ w) hw hw).qslot [unaryCut j p]) _ ?_
  let t : StepPrice W := ⟨hc.light_ins, _, _, _, hc.lin_ins, hd.lin_ins, hh⟩
  exact t.open_of_price (W.unpinned_rat _ _ pin) dur j hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
