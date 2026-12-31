module

public import OAI.NumberTheory.Langlands.AG.Orbit.Fork
public import OAI.NumberTheory.Langlands.AG.EG
public import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Dévissage gives Čech exactness
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Space

variable {k : Type} [Field k] {B : Space k} {G : GD B}

variable {S T X Y Z : Nest G}
variable {s : Set S.space.Pt} {t : Set T.space.Pt}
variable {u : Set X.space.Pt} {v : Set Y.space.Pt}

namespace Probe

open Langlands

variable (P : Probe G) {i : S ⟶ X}

lemma proj_flat (h : Flat P.base) (X : Nest G) : Flat (P.proj X).obj :=
  h.base (P.square X)

lemma second_flat (h : Flat P.base) (X : Nest G) : Flat (P.second X).obj :=
  (P.proj_flat h X).base (P.square_faces X)

lemma ambient (hi : WK.Ambient i.map u) (r : RegAtlas (P.on X).space) :
    WK.Ambient (P.map i).map (P.shade X u) where
  reg := r
  flat := hi.flat.base (P.cart X).sq
  closed := hi.closed.base (P.pb_proj i).flip
  lfp := hi.lfp.base (P.pb_proj i).flip
  cart := P.map_cart hi.cart
  range := by rw [(P.pb_proj i).range_ptMap, hi.range]

variable (D : WK.DGroup k)

abbrev ExactD (h : Flat P.base) (S : Nest G) :=
  Equalizes
    (D.pull (P.proj S).map (P.proj_flat h S))
    (D.pull (P.first S).map (P.proj_flat h _))
    (D.pull (P.second S).map (P.second_flat h _))

lemma exact_iff (h : Flat P.base) (hi : WK.Ambient i.map u)
    (r : RegAtlas (P.on X).space) (r' : RegAtlas (P.on (P.on X)).space) :
    P.ExactD D h S ↔ P.ExactK X u := by
  have a := P.ambient hi r
  have b := P.ambient a r'
  refine Equalizes.iso (D.lift hi) (D.lift a) (D.lift b) ?_ ?_ ?_
  · exact D.lift_pull hi a _ _ _ (P.proj_flat h _) (P.pb_proj i).flip
      rfl _
  · exact D.lift_pull a b _ _ _ (P.proj_flat h _) (P.pb_proj _).flip
      rfl _
  · exact D.lift_pull a b _ _ _ (P.second_flat h _)
      (P.map_pb (P.map_proj i) (P.pb_proj i)).flip
      (congrArg (fun f => f.map.arr) (P.map_second i).symm) _

/-- A flat separated probe with a section over an fp thickening of
support gives Čech exactness for K supported groups (regularity
assumptions on all ambient levels through the cube). -/
lemma exactK_of_local [WK.EGAPI k]
    (h : Flat P.base) (sep : Separated P.base) (l : LocallyFiniteType P.base)
    (hi : WK.Ambient i.map u)
    (r : RegAtlas (P.on X).space)
    (r' : RegAtlas (P.on (P.on X)).space)
    (r'' : RegAtlas (P.on (P.on (P.on X))).space)
    (a : S ⟶ P.self) : P.ExactK X u := by
  obtain ⟨D⟩ := WK.EGAPI.nonempty (k := k)
  let j := P.pair a i
  have b : WK.Ambient j.map (Set.range (ptMap j.obj)) := {
    reg := r
    flat := (P.ambient hi r).flat
    closed := ClosedImm.of_comp hi.closed (sep.base (P.square X))
    lfp := LocallyFinitePresentation.of_comp hi.lfp (l.base (P.square X))
    cart := GD.Map.Cart.of_trans (D := (P.proj X).map) hi.cart (P.cart X)
    range := rfl
  }
  rw [← P.exact_iff D h hi r r', P.exact_iff D h b r' r'']
  exact P.exactK_of_probe (P.see X) _

end Probe
end Orbit
end OAI.NumberTheory.Langlands.AG
