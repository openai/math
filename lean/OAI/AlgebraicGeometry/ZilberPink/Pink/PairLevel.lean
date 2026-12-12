module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.GroupProduct
public import OAI.AlgebraicGeometry.ZilberPink.Pink.InducedLevel

/-!
# Level of product
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H : QGrp}

/-- Pointwise product relation transports. Adapting
`Groups.Group.Model` proof of `evalModel_mul`. -/
lemma onPts_mul (f g h : G.Hom H) (e : ∀ x, f x * g x = h x)
    {R : Type} [CommRing R] [Algebra ℚ R] (x : G.ptsOn R) :
    f.onPts R x * g.onPts R x = h.onPts R x := by
  obtain ⟨P,_,_,p,_,a,b,rfl,-,hp,-,he⟩ := G.rational.exists_group_pair_cover x x
  change f.onPts R (G.post a p) * g.onPts R (G.post a p) = h.onPts R (G.post a p)
  rw [f.onPts_post,g.onPts_post,h.onPts_post,← map_mul]
  refine congrArg _ (Subtype.ext (GL_ext_of_map he fun z => ?_))
  refine congrArg Subtype.val (show H.post (b z) (f.onPts P p * g.onPts P p) =
    H.post (b z) (h.onPts P p) from ?_)
  have t : G.post (b z) p = _ := hp z
  rw [map_mul,← f.onPts_post,← g.onPts_post,← h.onPts_post,t,f.onPts_complex,
    g.onPts_complex,h.onPts_complex,← map_mul,e]

lemma split_af (x : (G.pair H).af) :
    (inl H).af (fst.af x) * (inr G).af (snd.af x) = x := by
  rw [← Hom.comp_af,← Hom.comp_af]
  have aux (f g h : (G.pair H).Hom (G.pair H)) (e : ∀ y, f y * g y = h y) :
      f.af x * g.af x = h.af x := onPts_mul f g h e x
  refine (aux _ _ (G.pair H).id ?_).trans (id_af _ _)
  intro y
  change both (fst y) 1 * both 1 (snd y) = y
  rw [← both_mul,mul_one,one_mul,both_unpair]

open scoped Pointwise

def Level.pair (K : G.Level) (L : H.Level) : (G.pair H).Level := by
  let T := K.val.comap fst.afHom ⊓ L.val.comap snd.afHom
  have o : IsOpen (SetLike.coe T) :=
    (K.co.2.preimage fst.continuous_af).inter (L.co.2.preimage snd.continuous_af)
  exact ⟨T, ((K.co.1.image (inl H).continuous_af).mul
    (L.co.1.image (inr G).continuous_af)).of_isClosed_subset (T.isClosed_of_isOpen o)
      (fun x hx => ⟨_,⟨_,hx.1,rfl⟩,_,⟨_,hx.2,rfl⟩,split_af x⟩),o⟩
