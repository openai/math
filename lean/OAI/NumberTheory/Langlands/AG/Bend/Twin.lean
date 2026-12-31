module

public import OAI.NumberTheory.Langlands.AG.Bend.Action
public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps

/-!
# Transfer a pole form between equivariant maps
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Bend

open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {G : GD X} {H : GD Y} (s : EStamp G)

lemma map_eq (φ : A ⟶ B) (u : V s A) (v : V s B)
    (ex : X.map φ (x _ u) = x _ v) (et : φ (t _ u) = t _ v)
    (ew : (dual s.stamp).map φ ex (w _ u) = w _ v) :
    (V s).map φ u = v := by
  rcases v with ⟨⟨⟨x, t⟩, w⟩, _⟩
  change _ = x at ex
  change _ = t at et
  subst x t
  exact Subtype.ext (congrArg (Sigma.mk _) ew)

lemma tail_one (u : V s A) (y : X A) (ex : x _ u = y) (et : t _ u = 1) :
    u = (one s.stamp).app y := by
  subst y
  have l := law _ u
  rw [et, one_smul] at l
  exact ext _ rfl et fun _ => DFunLike.congr_fun l _

lemma edge_t {a : (GDV s).arr A} {u v} (h : (GDV s).Edge a u v) :
    t _ u = t _ v := by
  rw [← h.src, ← h.tgt]; rfl

variable {S : Space k} {I : GD S} (z : EStamp I)

/-- Move a deformation across an isomorphism of pullback stamps. -/
lemma twin {f : Y ⟶ X} {g : Y ⟶ V z} (m : H.Map G f) (n : H.Map (GDV z) g)
    (h : (s.pull m).Same (z.pull (n.trans (action z).map))) :
    ∃ (v : Y ⟶ V s) (o : H.Map (GDV s) v),
      v ≫ root _ = f ∧ (o.trans (action s).map).arr = m.arr ∧
      (∀ {A} (y : Y A), t _ (v.app y) = t _ (g.app y)) ∧
      ptMap v ⁻¹' (pole s).supp = ptMap g ⁻¹' (pole z).supp := by
  obtain ⟨e, he⟩ := h
  let c : EStamp H := ⟨(s.pull m).L, e.hom ≫ ((pole z).pull n).e⟩
  let v : Y ⟶ V s := {
    app y := mk _ (f.app y) (t _ (g.app y)) (atForm c.stamp y)
      (LinearMap.ext fun w => (DFunLike.congr_fun (law _ (g.app y))
        (e.hom.hom.app y w)).trans (congrArg (fun p => p.hom.app y w) he))
    naturality φ y := by
      symm
      exact map_eq s φ _ _ (f.naturality φ y).symm
        (congrArg (t _) (g.naturality φ y).symm)
        (c.stamp.sec.naturality φ rfl)
  }
  let o := frame s m v rfl fun a _ =>
    let ha : H.Edge a (H.src.app a) (H.tgt.app a) := ⟨rfl,rfl⟩
    act_eq s (ha.push m) (edge_t z (ha.push n)) (act_atForm c ha)
  refine ⟨v, o, rfl, rfl, fun _ => rfl, ?_⟩
  rw [← EStamp.pull_supp o, ← EStamp.pull_supp n]
  exact EStamp.Same.supp ⟨e, rfl⟩

end Bend
end OAI.NumberTheory.Langlands.AG
