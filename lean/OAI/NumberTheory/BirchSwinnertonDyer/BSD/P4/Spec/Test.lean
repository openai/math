module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Axis

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec.Ports CategoryTheory

open P3.Stars

/-- Order isomorphism identifying the public test index with the
index used for the open star system. -/
def rock : Test ≃o Subtype (Rope.base.Short (1/2)) where
  toFun a :=
    ⟨⟨a.face, a.root, a.root_mem, fun i _ =>
      ⟨a.wind i, a.nonneg i, a.smooth i, a.compact i⟩⟩,
      ⟨Set.subset_univ _, fun _ => ⟨_,rfl⟩⟩, fun i h => by
        obtain ⟨l,k,h,g⟩ := a.short i h.1 h.2
        exact ⟨l,k,h,fun _ => g⟩⟩
  invFun a :=
    ⟨a.val.face, a.val.root, a.val.root_mem, fun i => a.val.wind i (),
      fun i => (a.val.wind i ()).nonneg,
      fun i => (a.val.wind i ()).smooth,
      fun i => (a.val.wind i ()).compact,
      fun i h g => by
        obtain ⟨l,k,h',g'⟩ := a.prop.2 i ⟨h,g⟩
        exact ⟨l,k,h',g' ()⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' :=
    ⟨fun h => ⟨h.1, fun t d => @h.2 ⟨t,d,fun _ => ()⟩⟩,
     fun h => ⟨h.1, fun {b} => h.2 b.t b.a⟩⟩

def route (B : Basin) : Test ⥤ Subtype (B.stars.Short (1/2)) :=
  rock.monotone.functor ⋙ (B.route le_rfl).stars

variable (B : Basin) (a : Test)

lemma route_test :
    ((route B).obj a).val = (rock a).val.rename B.axis := rfl

lemma route_face :
    ((route B).obj a).val.face = a.face.map B.axis := rfl

lemma route_root :
    ((route B).obj a).val.root = B.axis a.root := rfl

lemma route_leaf (i : ℕ) :
    ((route B).obj a).val.Leaf (B.axis i) ↔ a.Leaf i :=
  (rock a).val.rename_leaf B.axis i

lemma route_wind (i : ℕ) (g : Unit) (t : ℝ) :
    ((route B).obj a).val.wind (B.axis i) g t = a.wind i t := by
  rw [route_test, Aster.rename_wind]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
