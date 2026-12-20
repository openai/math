module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.GraphLift
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Extract
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.FiberTest
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.MixedTate.AV.Twist

/-! # Unobstructedness for graph lifting. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open SFT
namespace Cb

section
variable {S T : Scheme.{0}} {X : SFT S} {Y : SFT T} {u : S ⟶ T}

private abbrev cb (a : Cart u X Y) : Cart u (cube X) (cube Y) := (a.prod a).prod a

private lemma factorMap (a : Cart u X Y) {U : SFT S}
    (j : U.X ⟶ Y.X) (w : j ≫ Y.π = U.π ≫ u) :
    ∃ f : U ⟶ X, f.hom ≫ a.hom = j :=
  ⟨⟨a.pb.lift _ _ w,a.pb.lift_snd ..⟩,a.pb.lift_fst ..⟩

end

variable [AGp.RigidTheory]

section

variable {B A k : Type} [CommRing B] [CommRing A] [Field k] [IsLocalRing B]
    {s : Step B A k} {G : AGp (Sp k)} {X : SchFT A} {Y : SchFT B}

variable [IsArtinianRing B] [IsArtinianRing A] [IsLocalRing A]
    [Smooth Y.π] [IsProper Y.π]

lemma graphTest (av : G.AbVar) (c : Cart (Sp.map s.ρ) G.alg Y) :
    TestFiber s (graph c.over G.addHom) := by
  intro U _ j cl w z e
  let X := Y.baseChange (Sp.map s.q)
  let b : Cart _ X Y := Y.cart _
  have : Smooth X.π := MorphismProperty.of_isPullback (P := @Smooth) b.pb inferInstance
  have : IsProper X.π := MorphismProperty.of_isPullback (P := @IsProper) b.pb inferInstance
  obtain ⟨a,h⟩ := factorCart (Sp.map_comp s.r s.q).symm c b
  obtain ⟨f,rfl⟩ := factorMap (cb b) j w
  have : IsClosedImmersion (cb b).hom :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (cb b).pb.flip inferInstance
  have : IsClosedImmersion f.hom := IsClosedImmersion.of_comp _ (cb b).hom
  obtain ⟨m,r,pl,ef⟩ := extract (Jac.of_local s.residue) a G.addHom f z (by
    rw [← cancel_mono (cb b).hom, Category.assoc,e, graph_cart, graph_cart, Category.assoc]
    erw [← compProd (compProd h h) h])
  rw [ef, comp_hom, Category.assoc, ← graph_cart]
  exact (Prob.graphLift b a m av pl).pre r

end

lemma graphUnob {R S : Type} [CommRing R] [CommRing S] {p : R →+* S}
    {G : AGp (Sp S)} (av : G.AbVar)
    {V : SchFT R} [IsProper V.π] [Smooth V.π] (d : Cart (Sp.map p) G.alg V) :
    Unobstructed p (graph d.over G.addHom) := by
  apply unob
  intro B A k _ _ _ _ _ _ _ s b a eq
  let Y := V.baseChange (Sp.map b)
  let Z := G.baseChange (Sp.map a)
  let g : Cart _ Y V := V.cart _
  let F : AGp.Cart _ Z G := G.cart _
  let f := F.alg
  have : Smooth Y.π := MorphismProperty.of_isPullback (P := @Smooth) g.pb inferInstance
  have : IsProper Y.π := MorphismProperty.of_isPullback (P := @IsProper) g.pb inferInstance
  obtain ⟨c,h⟩ := factorCart eq (f.comp d) g
  have e : f.hom ≫ d.hom = (f.comp d).hom := rfl
  refine ⟨cube Y,cb g, sq Z.alg, f.prod f,
    graph c.over Z.addHom, graph_over .., ?_, graphTest (av.of_cart F) c⟩
  rw [graph_cart, graph_cart, Category.assoc, compProd (compProd h h) h,
    ← compProd (compProd e e) e,
    ← Category.assoc, ((f.prod f).comm_id.pair F.comm_addHom).eq, Category.assoc]

end Cb
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
