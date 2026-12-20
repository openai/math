module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.RatComp
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.GenericConnected
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure


open _root_.AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.AGp

variable {S T : Scheme.{0}}

public lemma geom_conn_of_div {G : AGp S}
    (h : ∀ n : ℕ, n ≠ 0 → Surjective (n • 𝟙 G).alg.hom) :
    GeometricallyConnected G.alg.π := by
  constructor
  intro k _ s X a p sq
  let j := Sp.map (algebraMap k (AlgebraicClosure k))
  let H := G.baseChange (j ≫ s)
  let c : Cart (j ≫ s) H G := G.cart _
  have : ConnectedSpace H.alg.X := by
    apply connected_of_rat_divisible
    intro n hn x
    have := h n hn
    obtain ⟨y,e⟩ := (n • 𝟙 G).ac_surjective _ (c.pt rfl x)
    refine ⟨((c.pt rfl).symm y), (c.pt rfl).injective ?_⟩
    simpa using e
  let b := sq.lift _ _ (c.alg.pb.w.trans (Category.assoc ..).symm)
  have pb : IsPullback b H.alg.π p j :=
    .of_right (by unfold b; rw [sq.lift_fst]; exact c.alg.pb)
      (sq.lift_snd ..) sq
  have : Surjective j := ⟨Function.surjective_to_subsingleton _⟩
  have : Surjective b := MorphismProperty.of_isPullback pb.flip inferInstance
  exact b.surjective.connectedSpace b.continuous

/-- If multiplications are surjective over a dominant base, and G
proper with open structure map, G has geometrically connected fibers. -/
public lemma geom_conn_of_dom {A : AGp T} {G : AGp S}
    [IsProper G.alg.π] (ho : IsOpenMap G.alg.π)
    {u : T ⟶ S} [IsDominant u]
    (c : Cart u A G)
    (h : ∀ n : ℕ, n ≠ 0 → Surjective (n • 𝟙 A).alg.hom) :
    GeometricallyConnected G.alg.π := by
  apply geom_conn_of_div
  intro n hn
  let g := (n • 𝟙 G).alg
  have : IsProper (g.hom ≫ G.alg.π) := by rw [g.over]; infer_instance
  have := IsProper.of_comp g.hom G.alg.π
  have comm : c.Comm c (n • 𝟙 A) (n • 𝟙 G) := Cart.comm_of_pt (by intros; simp)
  have := h n hn
  have : IsDominant c.alg.hom :=
    Scheme.Hom.isDominant_baseChange_of_isOpenMap c.alg.pb.flip ho
  have : IsDominant (c.alg.hom ≫ g.hom) := by rw [← comm.alg.eq]; infer_instance
  have := IsDominant.of_comp c.alg.hom g.hom
  infer_instance

end OAI.NumberTheory.Transcendence.AGp
