module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Prob
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.AVHop
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Detect
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Chain
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Trivial

/-! # The two axes detect the obstruction to lifting addition. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open Cb SFT Bundle

variable {B A k : Type} [CommRing B] [CommRing A] [Field k] [IsLocalRing B]
    {s : Step B A k} {G : AGp (Sp k)} {X : SchFT A} {Y : SchFT B}


private lemma retract (d : Emb s) {W : SchFT B} (f : d.Y ⟶ W)
    (p : IsPullback (d.j ≫ f.hom) d.Z.π W.π (Sp.map s.ρ)) :
    ∃ r : d.P.Hom d.T, r.comp d.deriv = d.T.id := by
  let h : f.hom ≫ W.π = d.Y.π ≫ 𝟙 _ := by simp
  let u : d.P.Hom ((Tan W.π).pull _) := post _ _ h rfl
  have e : (u.comp d.deriv).IsIso := by
    unfold u Emb.deriv
    rw [chain _ _ _ p.w]
    exact diffIso p
  exact ⟨e.inv.comp u, Bundle.Hom.ext (fun x t => e.inv_app x t)⟩

private lemma freeAmb (d : Emb s) (H : AGp (Sp k))
    (c : Cart (Sp.map s.ρ) H.alg d.Y) :
    ∃ u : d.P.Hom (free _ (Fin H.dim)), u.IsIso := by
  let b := c.pb.lift d.j d.Z.π d.jsq
  have e : Bundle.Hom.IsIso _ := postIso c.pb (show b ≫ c.hom = d.j from c.pb.lift_fst ..)
  refine ⟨((AVtan.triv H).pull b).comp e.inv,
    fun x => (AVtan.trivIso H (b.pt x)).comp ?_⟩
  exact ⟨LeftInverse.injective (e.app_inv x), RightInverse.surjective (e.inv_app x)⟩

namespace Prob

scoped instance closedCart {S T : Scheme.{0}} {f : S ⟶ T} [IsClosedImmersion f]
    {X : SFT S} {Y : SFT T} (a : Cart f X Y) : IsClosedImmersion a.hom :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) a.pb.flip inferInstance

lemma axial [IsArtinianRing B] [Smooth X.π] [Smooth Y.π]
    [AGp.RigidTheory] (av : G.AbVar)
    (c : Cart (Sp.map s.q) X Y) (a : Cart (Sp.map s.r) G.alg X) (m : sq X ⟶ X) :
    Axial (left G).hom (right G).hom (three c.over G a m).N := by
  let d := three c.over G a m
  obtain ⟨r,hr⟩ := retract d (fst (sq Y) Y) (by
    change IsPullback (((a.prod a).hom ≫ graph c.over m) ≫ (fst (sq Y) Y).hom) _ _ _
    rw [Category.assoc, graph_fst, square_cart, Step.ρ, Sp.map_comp]
    exact (a.prod a).pb.paste_horiz (c.prod c).pb)
  let t := (a.comp c).cast (show _ = Sp.map s.ρ by rw [Step.ρ, Sp.map_comp])
  obtain ⟨u,hu⟩ := freeAmb d ((G.prod G).prod G) ((t.prod t).prod t)
  exact d.sesT.axial r hr (Bundle.axial (axes av) hu)

end Prob
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
