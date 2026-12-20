module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Cube
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.GraphAxial
import OAI.NumberTheory.Transcendence.Geo.Smooth.Lift

/-! # Lifting the addition graph through an Artin step. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open Cb SFT
namespace Prob

variable {B A k : Type} [CommRing B] [CommRing A] [Field k] [IsLocalRing B]
    {s : Step B A k} {G : AGp (Sp k)} {X : SchFT A} {Y : SchFT B}

variable [IsArtinianRing B]
variable [Smooth X.π] [Smooth Y.π] (c : Cart (Sp.map s.q) X Y)
    (a : Cart (Sp.map s.r) G.alg X) (m : sq X ⟶ X)

private lemma pull {v : G.alg ⟶ sq G.alg} {x : X ⟶ sq X} {y : Y ⟶ sq Y}
    (av : a.Comm (a.prod a) v x) (cx : c.Comm (c.prod c) x y)
    (axis : x ≫ m = 𝟙 _) :
    let d := three c.over G a m
    d.N.pullH v.hom 1 d.ob = 0 := by
  let f : (one c.over G a).Map (three c.over G a m) :=
    { Y := pair y (𝟙 _)
      X := x
      Z := v
      red := av
      sq := by
        change c.hom ≫ (pair y (𝟙 _)).hom = x.hom ≫ graph c.over m
        apply (prod_pb _ _).hom_ext
        · rw [Category.assoc, Category.assoc, graph_fst, square_cart, cx.eq, pair_fst_hom]
        · rw [Category.assoc, Category.assoc, graph_snd, ← Category.assoc x.hom, ← comp_hom x,
            axis, pair_snd_hom]
          simp }
  exact f.ob_pull.trans (by rw [Emb.ob_eq_zero _ c.pb, map_zero])

variable [IsLocalRing A]

omit [Smooth X.π] [IsArtinianRing B] in
private lemma lift_sec (x : base _ ⟶ X) :
    ∃ y : base _ ⟶ Y, (Cart.base _).Comm c x y := by
  have nil : IsNilpotent (RingHom.ker s.q) := ⟨2,by
    rw [s.ker, Ideal.span_singleton_pow, pow_two, s.socle _ s.mem]
    exact Ideal.span_singleton_eq_bot.mpr rfl⟩
  obtain ⟨y,e,o⟩ := (Y.π.smoothAt _).lift (a := ⟨x.hom ≫ c.hom⟩)
    (r := ⟨𝟙 _⟩) s.surj nil rfl (Scheme.pt.ext (by
      change Sp.map s.q ≫ 𝟙 _ = (x.hom ≫ c.hom) ≫ Y.π
      simp))
  exact ⟨⟨y.hom,congrArg Scheme.pt.hom o⟩,congrArg Scheme.pt.hom e.symm⟩

lemma graphLift [IsArtinianRing A] [IsProper X.π] [AGp.RigidTheory]
    (av : G.AbVar) (pl : IsPlus G a m) : Liftable s.q (graph c.over m) := by
  have law : Law G a m := ⟨Jac.of_local s.residue, av, pl⟩
  obtain ⟨x,l,r,e⟩ := law.axes
  obtain ⟨y,h⟩ := lift_sec c x
  have au := a.comm_toBase.comp e
  have cu := c.comm_toBase.comp h
  exact (three c.over G a m).liftable (axial av c a m _
    (pull c a m (a.comm_id.pair au) (c.comm_id.pair cu) l)
    (pull c a m (au.pair a.comm_id) (cu.pair c.comm_id) r))

end Prob
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
