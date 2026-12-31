module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Action
public import OAI.NumberTheory.Langlands.LatticeModifications.Lobe.Creation

/-!
# Acting at the unit word by a creation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open CategoryTheory AG Space LatticeModifications MarkCH

universe u
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {θ : Equiv.Perm E} {w : List (Step n E)}
  [Finite E] [BM (Space k)] [Biv (Space k)] [Good (pt k)]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  [PairProper p k n E] [MarkActionLaws p k n E] [ProperCancel (Space k)]
  {V : Type u} [AddCommGroup V] [Module ℂ V]
  (ρ : J p k n θ →* Module.End ℂ V) {T U : Space k} [Good T]

theorem act_create_of (l : Lobe p k w) (hp : l.Proper) (α : Op l.base)
    (h : BProper T.toPt) (f : T ⟶ marked p k θ ([] : List (Step n E)))
    {b : U ⟶ l.space} {s : U ⟶ T}
    (t : IsPullback b s l.base (f ≫ marked.forget .. ≫ chain.src ..))
    (g : U ⟶ marked p k θ w) (eq : g ≫ marked.forget .. = b ≫ l.path)
    (x : CH T) (m : V) :
    act ρ (l.create α) (MarkCH.of ρ h f x m) =
      MarkCH.of ρ (proper_toPt (hp.base.base t) h) g (α.act t x) m := by

  let a := l.base ≫ chain.nil ..
  have ha : BProper a := hp.into.comp (MarkActionLaws.proper _ _)
  let σ := chain.src p k ([] : List (Step n E))
  have strong := chain.orient_strong p k ([] : List (Step n E))
  have e : a ≫ σ = l.base := rfl
  obtain ⟨β,hβ,_⟩ := strong.exists_divide ha.rep e α
  have cr : l.create α = β.post l.pairIn l.pairIn_fst := by
    apply Corr.rel_injective
    rw [l.rel_create]
    exact ((Op.thenAs_post _ β strong.rep hp.into (MarkActionLaws.proper _ _).rep
      l.pairIn_fst rfl e l.pairIn_src).trans
        (congrArg (·.post l.pairIn l.pairIn_src) hβ)).symm
  have u : IsPullback (f ≫ marked.forget ..) (𝟙 T) σ
      (f ≫ marked.forget .. ≫ σ) :=
    .of_vert_isIso ⟨by simp⟩
  have r : IsPullback b s a (f ≫ marked.forget ..) := by
    apply IsPullback.of_bot _ _ u
    · rw [Category.comp_id,e]; exact t
    · rw [← cancel_mono σ,Category.assoc,e,t.w]; simp [σ]
  have ev : (chain.orient p k ([] : List (Step n E))).act u x = x := by
    rw [chain.orient_nil]
    exact (push_id _).symm.trans ((BEquiv.iso _).push_op u x)
  have bx : α.act t x = β.act r x := by
    rw [← hβ,Op.thenAs_act _ _ strong.rep ha.rep u r (Category.comp_id _),ev]
  rw [cr,bx]
  exact act_post ρ ha β _ _ h f r eq x m

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
