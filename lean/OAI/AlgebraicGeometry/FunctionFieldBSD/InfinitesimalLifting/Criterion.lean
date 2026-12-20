module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Hilbert
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.BundleH
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.TBundle
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.GraphTest
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Ob2
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Artin
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Chain
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-! # An AV lifting criterion via embedded deformation theory. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open SFT

variable {R S : Type} [CommRing R] [CommRing S] {p : R →+* S}
    {G : AGp (Sp S)} {Y : SchFT R} [Smooth Y.π]

/-- The tangent map surjects on H¹ fiber by fiber. -/
def Full (p : R →+* S) (G : AGp (Sp S)) {Y : SchFT R} [Smooth Y.π]
    (i : G.alg.X ⟶ Y.X) : Prop :=
  ∀ {k : Type} [Field k] (a : S →+* k)
    {Z : AGp (Sp k)} [Smooth Z.alg.π] [IsLocallyNoetherian Z.alg.X] (_av : Z.AbVar)
    (f : AGp.Cart (Sp.map a) Z G)
    (e : (f.alg.hom ≫ i) ≫ Y.π = Z.alg.π ≫ Sp.map (a.comp p)),
    Function.Surjective ((diff _ _ e).H 1)

variable [AGp.RigidTheory]

lemma Full.unob [AVLower] (av : G.AbVar) [IsProper Y.π] {i : G.alg.X ⟶ Y.X}
    (w : i ≫ Y.π = G.alg.π ≫ Sp.map p) (h : Full p G i) :
    Unobstructed p i := by
  intro B A k _ _ _ _ _ _ _ s b a _ V g U _ j _ e Z z f t
  let H := G.pullAlong f
  have avH : H.AbVar := av.of_cart (G.cartAlong f)
  have : Smooth H.alg.π := avH.smooth
  have : Smooth Z.π := avH.smooth
  have : Smooth V.π := MorphismProperty.of_isPullback (P := @Smooth) g.pb inferInstance
  have : IsProper V.π := MorphismProperty.of_isPullback (P := @IsProper) g.pb inferInstance
  have : IsProper (U.π ≫ Sp.map s.q) := by rw [← e]; infer_instance
  have := IsProper.of_comp U.π (Sp.map s.q)
  have := (Jac.of_local s.residue).smooth z.pb
  let d := Prob.one e H z
  obtain ⟨m,pl⟩ := exists_plus avH s.residue z
  refine d.liftable₂ (Prob.ob2_zero (G := H) e z m avH pl) ?_
  have e' : d.j ≫ g.hom = f.hom ≫ i := (Category.assoc ..).trans t
  have c : (f.hom ≫ i) ≫ Y.π = d.Z.π ≫ Sp.map (a.comp p) := by
    rw [Category.assoc,w,f.over_assoc,Sp.map_comp]; rfl
  intro x
  obtain ⟨y,hy⟩ := h a avH (G.cartAlong f) c ((post _ _ g.over e').H 1 x)
  refine ⟨y, (Bundle.Hom.IsIso.bij_H (postIso g.pb e') 1).1 ?_⟩
  rw [Emb.deriv, ← Bundle.Hom.comp_H, chain _ _ _ c]
  exact hy

variable [Hilbert] [IsNoetherianRing R] [IsDomain S] [IsPrincipalIdealRing S]

omit [AGp.RigidTheory] [Hilbert] [IsNoetherianRing R] in
private lemma proj {X Y : SchFT R} [IsProjective X.π] [IsProjective Y.π] :
    IsProjective (X.prod Y).π :=
  inferInstanceAs (IsProjective (Limits.pullback.fst X.π Y.π ≫ X.π))

def Lifts (p : R →+* S) (G : AGp (Sp S)) :=
  ∃ H : AGp (Sp R), H.AbVar ∧ Nonempty (AGp.Cart (Sp.map p) G H)

lemma prodLift (av : G.AbVar) (hp : Hensel p)
    [IsProjective Y.π] (c : Cart (Sp.map p) G.alg Y) :
    Lifts p G := by
  have := hp.toJac.closed
  have : IsClosedImmersion c.hom :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) c.pb.flip inferInstance
  have := av.smooth
  have := IsProjective.isProper Y.π
  have : IsProjective (sq Y).π := proj
  have : IsProjective (cube Y).π := proj
  obtain ⟨m,hm⟩ := Cb.lift_m hp.toJac c G.addHom
    (Hilbert.liftable hp (Cb.graph_over _ _) (Cb.graphUnob av c))
  exact Law.lift (A := G) (a := c) (m := m) ⟨hp.toJac,av,hm⟩

lemma criterion [AVLower] (av : G.AbVar) (hp : Hensel p) [IsProjective Y.π]
    {i : G.alg.X ⟶ Y.X} [IsClosedImmersion i]
    (w : i ≫ Y.π = G.alg.π ≫ Sp.map p) (h : Full p G i) :
    Lifts p G := by
  have := av.smooth
  have := IsProjective.isProper Y.π
  obtain ⟨X,j,c,_,cl,fl⟩ := Hilbert.liftable hp w (h.unob av w)
  have : IsProjective X.π := by rw [← j.over]; apply IsProjective.comp_isClosedImmersion
  have := (smoothProper hp.toJac j c).1
  exact prodLift av hp c

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
