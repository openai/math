module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Neron
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Weak
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Mapping
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.BaseChange
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift

/-! Transfer of weak Mordell–Weil. -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace WeilRes

variable {X Y : Scheme.{0}} {f : Y ⟶ X}
  {R : AGp X} {G : AGp Y} (r : WeilRes f R G)

def global : Sec R (𝟙 _) ≃+ Sec G (𝟙 _) :=
  r.equiv (g := f) (IsPullback.of_vert_isIso ⟨by simp⟩)

lemma global_apply (x : Sec R (𝟙 _)) : r.global x = r.proj f (by simp) x := rfl

end WeilRes

namespace Res

variable {B C : Base} {A : AGp (Sp B.K)} {f : BaseCover B C} {t : Window C}
  {N : NeronModel B.η.hom A} (W : Restricted f t N)

def Restricted.generic : WeilRes (Sp.map f.map) W.A A :=
  W.res.baseChange f.cart.flip W.model.cart N.cart

def Restricted.rat : W.A.ratPt ≃+ A.ratPt :=
  Sec.ofRat.trans (W.generic.global.trans Sec.ofRat.symm)

lemma model_window {s : Window B} {G : AGp s.U} (c : AGp.Cart s.j G N.G) :
    Nonempty (Sec G (𝟙 _) ≃+ A.ratPt) := by
  obtain ⟨a,-⟩ := N.cart.exists_factor c s.triangle
  exact ⟨(AddEquiv.ofBijective _ ((N.mapping.restrict c s.triangle).bijective_base a)).trans
    Sec.ofRat.symm⟩

private lemma finite_transfer {M M' : Type} [AddCommGroup M] [AddCommGroup M']
    (e : M ≃+ M') (n : ℕ) (h : Finite (M ⧸ (nsmulAddMonoidHom (α := M) n).range)) :
    Finite (M' ⧸ (nsmulAddMonoidHom (α := M') n).range) := by
  refine Finite.of_equiv _ (QuotientAddGroup.congr (nsmulAddMonoidHom n).range _ e ?_).toEquiv
  ext y; constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_, (map_nsmul e n x).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective x
    exact ⟨_,⟨x,rfl⟩,map_nsmul e n x⟩

theorem weak [WeakMW] [Neron] [BaseTools] [WeilTheory]
    (B : Base) (A : AGp (Sp B.K)) (a : A.AbVar) :
    ∃ n : ℕ, 2 ≤ n ∧ Finite (A.ratPt ⧸ (nsmulAddMonoidHom (α := A.ratPt) n).range) := by
  obtain ⟨N⟩ := Neron.exists_model B A a
  obtain ⟨U, hu, av⟩ := Neron.ab_var B a N
  obtain ⟨f,s,u,_,h⟩ := BaseTools.belyi B U ⟨_,hu⟩
  let c := N.G.cart s.j
  have hl : Set.range s.j ⊆ Set.range U.ι := by rwa [Scheme.Opens.range_ι]
  obtain ⟨d,-⟩ := c.exists_factor (N.G.cart U.ι) (IsOpenImmersion.lift_fac _ _ hl)
  obtain ⟨W⟩ := exists_restricted u a N c (av.of_cart d)
  obtain ⟨e⟩ := model_window (N := W.model) W.cart
  obtain ⟨n,hn,hfin⟩ := WeakMW.finite B.p W.good W.ab
  exact ⟨n,hn,finite_transfer (Sec.ofRat.trans (e.trans W.rat)) n hfin⟩

end Res
end OAI.AlgebraicGeometry.FunctionFieldBSD
