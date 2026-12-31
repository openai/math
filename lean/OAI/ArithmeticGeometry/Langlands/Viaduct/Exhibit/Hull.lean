module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.ExperimentTheorem

/-!
# Category argument: intervals on the hull of all mixed terms (P5)
-/

public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

namespace Exhibit

open NumberTheory.Langlands

open FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {c : Camera} (E : Exhibit T c)

structure Hull (ω : E.Ω) where
  S : WireSys B.R.N
  ind : S.Independent
  l : B.R.wires.Emb S
  r : E.N.L.Emb S
  rank {X} (t : MixedTerm E.N X) : rk (t.eval l r) = E.stat t ω
  all {X} (x : S.pred X) : ∃ t : MixedTerm E.N X, t.eval l r = x
  align {X} (x : T.D.sub.sys.pred X) :
    r (E.low x) = l (T.D.sub.incl (T.D.action.act (1, E.g ω) x))
  agree {X} (x : B.D.sub.sys.pred X) :
    r (E.clow x) = l (B.D.sub.incl x)

private def cuts (ω : E.Ω) : (E.J.world ω).Sub where
  mem {X} x := ∃ t : MixedTerm E.N X, t.eval (E.J.left ω) (E.J.right ω) = x
  top := ⟨.top, rfl⟩
  bot := ⟨.bot, rfl⟩
  sup := by rintro _ _ _ ⟨t, rfl⟩ ⟨u, rfl⟩; exact ⟨.join t u, rfl⟩
  inf := by rintro _ _ _ ⟨t, rfl⟩ ⟨u, rfl⟩; exact ⟨.meet t u, rfl⟩
  map := by rintro _ _ f _ ⟨t, rfl⟩; exact ⟨.map f t, rfl⟩
  pre := by rintro _ _ f _ ⟨t, rfl⟩; exact ⟨.pre f t, rfl⟩
  cyl := by rintro Y _ _ ⟨t, rfl⟩; exact ⟨.cyl Y t, rfl⟩

theorem hull [MixedKit] [B.Valid] [T.Valid] (ω : E.Ω) : Nonempty (E.Hull ω) := by
  let U := E.cuts ω
  let l := U.lift (E.J.left ω) fun x => ⟨.atom (.high x), rfl⟩
  let r := U.lift (E.J.right ω) fun y => by
    obtain ⟨_, -, h⟩ := E.N.exists_cheap y
    exact ⟨.atom (.low _ _ h), rfl⟩
  have eq {X} (t : MixedTerm E.N X) :
      U.incl (t.eval l r) = t.eval (E.J.left ω) (E.J.right ω) := by
    unfold MixedTerm.eval
    induction t with
    | atom a => cases a <;> rfl
    | top | bot => rfl
    | meet _ _ h k => simp only [MixedTerm.run, RawPP.Hom.app_inf, h, k]
    | join _ _ h k => simp only [MixedTerm.run, RawPP.Hom.app_sup, h, k]
    | map _ _ h => simp only [MixedTerm.run, RawPP.Hom.app_map, h]
    | pre _ _ h => simp only [MixedTerm.run, RawPP.Hom.app_pre, h]
    | cyl _ _ h => simp only [MixedTerm.run, WireSys.Emb.app_cyl, h]
  exact ⟨{
    S := U.sys
    ind := inferInstance
    l := l
    r := r
    rank := fun t => congrArg rk (eq t)
    all := fun x => by
      obtain ⟨t, ht⟩ := U.incl_mem x
      exact ⟨t, U.incl.injective ((eq t).trans ht)⟩
    align := fun x => U.incl.injective (E.align ω x)
    agree := fun x => U.incl.injective (E.agree ω x).symm
  }⟩

end Exhibit

end OAI.ArithmeticGeometry.Langlands.Viaduct
