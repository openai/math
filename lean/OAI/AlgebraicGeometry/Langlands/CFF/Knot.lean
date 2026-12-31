module

public import OAI.AlgebraicGeometry.Langlands.CFF.Net
public import OAI.NumberTheory.Langlands.AG.GD.Composition

/-! # Nets in groupoids -/

@[expose] public section

noncomputable section
open CategoryTheory Set OAI.NumberTheory.Langlands.AG Space

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k] [IsAlgClosed k] {D : FunctionField k} {X Y : Space k}
  {G : GD X} {H : GD Y} {f : X ⟶ Y}

/-- Like a Net, allowing the generic restrictions of local realizations to
be identified to the generic point via groupoid arrows. -/
@[ext] structure Knot (D : FunctionField k) (G : GD X) where
  gen : X D.Gen
  loc (w : D.Places) : X (D.Loc w)
  arr (w : D.Places) : G.arr D.Gen
  edge (w) : G.Edge (arr w) gen (X.map (D.locGen w) (loc w))

namespace Knot

def center (x : Knot D G) (w : D.Places) : X (baseAlg k) :=
  X.map (D.locRes w) (x.loc w)

@[ext] structure Move (x y : Knot D G) where
  gen : G.arr D.Gen
  loc (w : D.Places) : G.arr (D.Loc w)
  genEdge : G.Edge gen x.gen y.gen
  locEdge (w) : G.Edge (loc w) (x.loc w) (y.loc w)
  comm (w) : G.comp gen (y.arr w) (genEdge.link (y.edge w)) =
    G.comp (x.arr w) (G.arr.map (D.locGen w) (loc w)) ((x.edge w).link ((locEdge w).map _))

/-- Spreading the knot over a single ring, omitting S. -/
@[ext] structure Spread (x : Knot D G) {S} (a : X (D.Reg S)) where
  gen : G.arr D.Gen
  loc (w : D.Places) (h : w ∉ S) : G.arr (D.Loc w)
  genEdge : G.Edge gen (X.map (D.regGen S) a) x.gen
  locEdge (w) (h : w ∉ S) : G.Edge (loc w h) (X.map (D.regLoc h) a) (x.loc w)
  comm (w) (h : w ∉ S) : G.comp gen (x.arr w) (genEdge.link (x.edge w)) =
    G.arr.map (D.locGen w) (loc w h)

def Good (x : Knot D G) : Prop :=
  ∃ S : Set D.Places, S.Finite ∧ ∃ a : X (D.Reg S), Nonempty (x.Spread a)

@[simps] def map (x : Knot D G) (u : G.Map H f) : Knot D H where
  gen := f.app x.gen
  loc w := f.app (x.loc w)
  arr w := u.arr.app (x.arr w)
  edge w := by rw [← f.naturality]; exact (x.edge w).push u

variable {x y z : Knot D G} {S T : Set D.Places} {a : X (D.Reg S)}

@[simps] def Move.map (m : x.Move y) (u : G.Map H f) : (x.map u).Move (y.map u) where
  gen := u.arr.app m.gen
  loc w := u.arr.app (m.loc w)
  genEdge := m.genEdge.push u
  locEdge w := (m.locEdge w).push u
  comm w := by
    simpa only [u.comp, map_arr, ← u.arr.naturality] using congrArg u.arr.app (m.comm w)

@[simps] def Spread.map (s : x.Spread a) (u : G.Map H f) :
    (x.map u).Spread (f.app a) where
  gen := u.arr.app s.gen
  loc w h := u.arr.app (s.loc w h)
  genEdge := by rw [← f.naturality]; exact s.genEdge.push u
  locEdge w h := by rw [← f.naturality]; exact (s.locEdge w h).push u
  comm w h := by
    simpa only [u.comp, map_arr, ← u.arr.naturality] using congrArg u.arr.app (s.comm w h)

theorem Good.map (hx : x.Good) (u : G.Map H f) : (x.map u).Good := by
  obtain ⟨S,hS,a,⟨s⟩⟩ := hx
  exact ⟨S,hS,f.app a,⟨s.map u⟩⟩

@[simps] def Spread.mono (s : x.Spread a) (h : S ⊆ T) :
    x.Spread (X.map (D.regReg h) a) where
  gen := s.gen
  loc w hw := s.loc w (mt (@h w) hw)
  genEdge := by rw [← X.map_comp]; exact s.genEdge
  locEdge w hw := by rw [← X.map_comp]; exact s.locEdge w _
  comm w hw := s.comm w (mt (@h w) hw)

@[simps] def Move.refl (x : Knot D G) : x.Move x where
  gen := G.id.app x.gen
  loc w := G.id.app (x.loc w)
  genEdge := G.edge_id _
  locEdge w := G.edge_id _
  comm w := by simp only [← G.id.naturality, G.id_comp, G.comp_id]

@[simps] def Spread.move (s : x.Spread a) (m : x.Move y) : y.Spread a where
  gen := G.comp s.gen m.gen (s.genEdge.link m.genEdge)
  loc w hw := G.comp (s.loc w hw) (m.loc w) ((s.locEdge w hw).link (m.locEdge w))
  genEdge := s.genEdge.comp m.genEdge
  locEdge w hw := (s.locEdge w hw).comp (m.locEdge w)
  comm w hw := by
    have ha := G.assoc s.gen (x.arr w) (G.arr.map (D.locGen w) (m.loc w))
      (s.genEdge.link (x.edge w))
      ((s.genEdge.comp (x.edge w)).link ((m.locEdge w).map _))
    rw [G.assoc]
    simpa only [m.comm, s.comm w hw, G.map_comp] using ha.symm

theorem Good.move (hx : x.Good) (m : x.Move y) : y.Good := by
  obtain ⟨S,hS,a,⟨s⟩⟩ := hx
  exact ⟨S,hS,a,⟨s.move m⟩⟩

@[simps] def Move.trans (m : x.Move y) (n : y.Move z) : x.Move z where
  gen := G.comp m.gen n.gen (m.genEdge.link n.genEdge)
  loc w := G.comp (m.loc w) (n.loc w) ((m.locEdge w).link (n.locEdge w))
  genEdge := m.genEdge.comp n.genEdge
  locEdge w := (m.locEdge w).comp (n.locEdge w)
  comm w := by
    have ha := G.assoc m.gen (y.arr w) (G.arr.map (D.locGen w) (n.loc w))
      (m.genEdge.link (y.edge w))
      ((m.genEdge.comp (y.edge w)).link ((n.locEdge w).map _))
    simpa only [G.assoc, m.comm, n.comm, G.map_comp] using ha.symm

@[simps] def Move.symm (m : x.Move y) : y.Move x where
  gen := G.inv.app m.gen
  loc w := G.inv.app (m.loc w)
  genEdge := m.genEdge.inv
  locEdge w := (m.locEdge w).inv
  comm w := by
    apply G.cancel_right (c := G.arr.map (D.locGen w) (m.loc w))
      (h := (m.genEdge.inv.comp (x.edge w)).link ((m.locEdge w).map _))
      (i := ((y.edge w).comp ((m.locEdge w).inv.map _)).link ((m.locEdge w).map _))
    rw [G.assoc, G.assoc]
    have ha := G.assoc (G.inv.app m.gen) m.gen (y.arr w)
      (m.genEdge.inv.link m.genEdge)
      ((m.genEdge.inv.comp m.genEdge).link (y.edge w))
    simpa only [← G.inv.naturality, G.inv_comp, G.comp_id, G.id_comp, m.comm] using ha.symm

end Knot

variable (G)

@[simps] def Net.knot (x : Net D X) : Knot D G where
  gen := x.gen
  loc := x.loc
  arr _ := G.id.app x.gen
  edge w := by rw [x.eq_loc]; exact G.edge_id _

variable {x : Net D X} {S : Set D.Places} {a : X (D.Reg S)}

@[simps] def Net.Spread.knot (s : x.Spread a) : (x.knot G).Spread a where
  gen := G.id.app x.gen
  loc w _ := G.id.app (x.loc w)
  genEdge := by rw [s.gen]; exact G.edge_id _
  locEdge w h := by rw [s.loc]; exact G.edge_id _
  comm w _ := by rw [G.id_comp, ← G.id.naturality, x.eq_loc]; rfl

theorem Net.good_knot (x : Net D X) : (x.knot G).Good := by
  obtain ⟨w⟩ := (inferInstance : Nonempty D.Places)
  obtain ⟨S,hS,_,a,s⟩ := x.exists_spread w
  exact ⟨S,hS,a,⟨s.knot G⟩⟩

theorem Net.knot_map (x : Net D X) (u : G.Map H f) :
    (x.knot G).map u = (x.map f).knot H := by
  refine Knot.ext rfl rfl ?_
  funext _
  exact u.map_id _

end OAI.AlgebraicGeometry.Langlands.CFF
