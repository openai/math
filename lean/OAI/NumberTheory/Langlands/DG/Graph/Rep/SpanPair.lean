module

public import OAI.NumberTheory.Langlands.DG.Graph.Rep.SpanBox
import OAI.NumberTheory.Langlands.DG.Graph.Rep.SpanExtend

/-!
# Joint resolution

Joint resolution by a small graph allows comparing two representations.
If, after additive functors out of *each* target, we establish agreement
on the small graph, we get agreement on the large graph. This lets us replay
a resolution to compare two paths out.

Application: sample map in P4 XP, white-arrow comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Graph.Rep

open CategoryTheory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {G H I J : Graph}

def pairRep (X : G.Rep C) (Y : G.Rep D) : G.Rep (C × D) where
  obj i := (X.obj i, Y.obj i)
  map e := (X.map e, Y.map e)

variable [Preadditive C] [Preadditive D] [Preadditive E]

namespace JointInstances

scoped instance : Preadditive (C × D) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  comp_add _ _ _ _ _ _ :=
    Prod.hom_ext (by apply Preadditive.comp_add) (by apply Preadditive.comp_add)
  add_comp _ _ _ _ _ _ :=
    Prod.hom_ext (by apply Preadditive.add_comp) (by apply Preadditive.add_comp)

scoped instance : (CategoryTheory.Prod.fst C D).Additive where
  map_add := rfl

scoped instance : (CategoryTheory.Prod.snd C D).Additive where
  map_add := rfl

end JointInstances

open scoped JointInstances

/-- Resolution of the pair: there is coverage with the same representatives,
same expressions and span-fullness for the pair. -/
abbrev ResolvesPair (X : G.Rep C) (Y : G.Rep D) (u : H.Map G) :=
  (pairRep X Y).Resolves u

namespace ResolvesPair

variable {X : G.Rep C} {Y : G.Rep D} {u : H.Map G}

theorem snd (r : ResolvesPair X Y u) : Y.Resolves u :=
  r.post (CategoryTheory.Prod.snd C D)

theorem extend_iso (r : ResolvesPair X Y u)
    {F : C ⥤ E} {K : D ⥤ E} [F.Additive] [K.Additive]
    (a : (X.pre u).post F ≅ (Y.pre u).post K) :
    ∃ b : X.post F ≅ Y.post K, ∀ j, b.hom.app (u.obj j) = a.hom.app j :=
  r.post_extend_iso (F := CategoryTheory.Prod.fst C D ⋙ F)
    (K := CategoryTheory.Prod.snd C D ⋙ K) a

/-- Given joint resolution with auxiliary axes curried, uncurry it too.
Even if the axes differ: use any map between the auxiliary axes. -/
theorem box {X : (G.box I).Rep C} {Y : (G.box J).Rep D}
    (p : X.Quiet) (q : Y.Quiet)
    (r : ResolvesPair (X.curry p) (Y.curry q) u) (v : I.Map J) :
    ResolvesPair X (Y.pre ((Map.id G).box v)) (u.box (.id I)) := by
  let wire : I.Rep C × J.Rep D ⥤ I.Rep (C × D) := {
    obj xy := xy.1.pairRep (xy.2.pre v)
    map f := {
      app i := (f.1.app i, f.2.app (v.obj i))
      naturality e := Prod.hom_ext (f.1.naturality e) (f.2.naturality (v.map e))
    }
    map_id _ := rfl
    map_comp _ _ := rfl
  }
  have : wire.Additive := { map_add := rfl }
  exact resolves_box (fun e f => Prod.hom_ext (p e f) (q e (v.map f)))
    (r.post wire)

end ResolvesPair

end OAI.NumberTheory.Langlands.DG.Graph.Rep
