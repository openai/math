module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.SecEval
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Weak

/-! Compatibility of generic and integral sections. -/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace WeilRes

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {f' : Y' ⟶ X'}
  {a : X' ⟶ X} {b : Y' ⟶ Y} {R : AGp X} {R' : AGp X'} {G : AGp Y} {G' : AGp Y'}
  {c : AGp.Cart a R' R} {d : AGp.Cart b G' G} {r : WeilRes f R G} {r' : WeilRes f' R' G'}

public lemma Compatible.global_base (e : Compatible r' r c d) (x : Sec R (𝟙 _)) :
    r'.global (Sec.base c x) = Sec.base d (r.global x) := by
  apply (Sec.cart d (Category.id_comp _)).injective
  rw [global_apply, global_apply, e.proj (Category.id_comp _), Sec.cart_base, Sec.cart_base]
  exact r.natural _ _ _ _ e.pb.w _

end WeilRes

namespace Res.Restricted

variable {B C : Base} {A : AGp (Sp B.K)} {f : BaseCover B C} {t : Window C}
  {N : NeronModel B.η.hom A} (W : Restricted f t N)

public lemma rat_secEval (x : Sec W.model.G (𝟙 _)) :
    W.rat (secEval W.model.cart x) = secEval N.cart (W.res.global x) := by
  rw [rat, AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.symm_apply_eq,
    ofRat_secEval, ofRat_secEval]
  exact (W.res.compatible_baseChange f.cart.flip W.model.cart N.cart).global_base _

end Res.Restricted
end OAI.AlgebraicGeometry.FunctionFieldBSD
