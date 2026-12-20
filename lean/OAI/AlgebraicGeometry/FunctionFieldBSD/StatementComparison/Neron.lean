module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Base
import OAI.NumberTheory.Transcendence.Geo.Spread.UnifAGp
import OAI.NumberTheory.Transcendence.MixedTate.AV.Twist


@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
open OAI.ArithmeticGeometry.FunctionField

open MonObj

lemma cart_iff {S T : Scheme.{0}} {i : S ⟶ T} {G : AGp S} {H : AGp T}
    (a : SFT.Cart i G.alg H.alg) :
    G.CartAdditive H a ↔
      pullback.map G.over.hom G.over.hom H.over.hom H.over.hom
        a.hom a.hom i a.pb.w.symm a.pb.w.symm ≫ μ[H.over].left =
      μ[G.over].left ≫ a.hom := by
  have e : pullback.map G.over.hom G.over.hom H.over.hom H.over.hom
        a.hom a.hom i a.pb.w.symm a.pb.w.symm = (a.prod a).hom := by
    apply pullback.hom_ext
    · erw [pullback.lift_fst]
      exact (a.prod_fst a).symm
    · erw [pullback.lift_snd]
      exact (a.prod_snd a).symm
  have e' := congrArg (fun f : pullback G.over.hom G.over.hom ⟶
    pullback H.over.hom H.over.hom => f ≫ μ[H.over].left) e
  exact ⟨fun h => e'.trans (AGp.Cart.comm_addHom ⟨_, h⟩).symm,
    fun h => AGp.cartAdditive_of_add (h.symm.trans e')⟩

variable {B : Base} {G : AGp (Sp B.K)} (hG : G.AbVar)

def neron (m : NeronModel B.η.hom G) :
    OAI.ArithmeticGeometry.FunctionField.Neron (B := curve B) (av hG) where
  obj := m.G.over
  group := m.G.overGrp
  comm := m.G.overIsComm
  smooth := m.smooth
  separated := inferInstanceAs (IsSeparated m.G.over.hom)
  qc := inferInstanceAs (QuasiCompact m.G.over.hom)
  incl := m.cart.alg.hom
  generic := m.cart.alg.pb
  addition := (cart_iff _).mp m.cart.additive
  mapping T := @m.mapping T

private lemma represents {S : Scheme} (X : Over S) [grp : GrpObj X] [IsCommMonObj X]
    (s : Smooth X.hom) (p : IsSeparated X.hom) (q : QuasiCompact X.hom) :
    ∃ (H : AGp S) (e : H.over = X), (e ▸ H.overGrp : GrpObj X) = grp :=
  have : IsSFT X.hom := ⟨⟩
  ⟨.fromCommOver X, rfl, AGp.overGrp_fromCommOver X⟩

lemma neron_surjective : Function.Surjective (neron hG) := by
  rintro @⟨X,grp,c,s,p,q,t,e,a,m⟩
  obtain ⟨H,rfl,rfl⟩ := represents X s p q
  let h : SFT.Cart B.η.hom G.alg H.alg := ⟨t,e⟩
  exact ⟨⟨H,⟨h,(cart_iff h).mpr a⟩,s, m⟩, rfl⟩

lemma component_eq (m : NeronModel B.η.hom G) (v : (curve B).Place) :
    (neron hG m).c v = componentNumber m.G (places B v).x :=
  rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
