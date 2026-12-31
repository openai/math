module

public import OAI.NumberTheory.Langlands.AG.EOShell
public import OAI.NumberTheory.Langlands.AG.BranchGeometry
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.UnivOpen.Broad
public import OAI.NumberTheory.Langlands.AG.EtaleModelAPI.EtaleModel
public import OAI.NumberTheory.Langlands.AG.GD.Cart
import OAI.NumberTheory.Langlands.AG.ChowBuild
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Geometry of shells
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y E : Space k} {G : GD X} {H : GD Y}
  {g : E ⟶ X} {P : G.Action g} {s : Set E.Pt}

lemma GD.Map.Cart.cover {Z : Space k} {I : GD Z} {i : Z ⟶ X}
    {a : GD.Map I G i} {f : Y ⟶ X}
    (ha : a.Cart) (hi : ClosedImm i) (hr : Reduced Y)
    (b : GD.Map H G f) (h : Set.range (ptMap f) ⊆ Set.range (ptMap i)) :
    ∃ (p : Y ⟶ Z) (c : GD.Map H I p), p ≫ i = f ∧ c.arr ≫ a.arr = b.arr := by
  have := hi.mono
  obtain ⟨p,e⟩ := hi.exists_lift hr _ h
  obtain ⟨c,d⟩ := ha.factor b p e
  exact ⟨_,c,e,d⟩

lemma GD.Action.Equivariant.cart_over {h : Y ⟶ X} {Q : G.Action h}
    {v : Y ⟶ E} (m : Q.Equivariant P G.refl v) :
    m.map.Cart := by
  apply GD.Map.Cart.of_trans _ P.cart
  exact ((m.map.trans P.map).cart_congr Q.map (by ext; exact m.over _) rfl).mpr Q.cart

lemma IsShell.finite_red [ChartedAPI k] (h : IsShell P s) (he : Charted E) (hs : IsClosed s) :
    FiniteMap ((E.red s).ι ≫ g) := by
  obtain ⟨Z,f,i,-,c,-,r⟩ := h
  obtain ⟨j,e⟩ := c.closedImm.exists_lift (reduced_red ..) (E.red s).ι (by rw [r,range_red])
  have hj : ClosedImm j :=
    ClosedImm.of_comp (by rw [e]; exact he.red_closed hs) c.closedImm.affine.separated
  rw [← e,Category.assoc,c.w]
  exact FiniteMap.comp hj.finiteMap c.branch.finiteMap

variable [BranchGeometryAPI k]

lemma IsShell.geometry (h : IsShell P s) (hx : PerfectQP X) :
    Charted E ∧ UnivOpen g := by
  obtain ⟨_,_,_,_,c,-,-⟩ := h
  obtain ⟨e,_,u,_,_,p,j⟩ := c.charted hx
  exact ⟨e,(UnivOpen.etale j).of_comp p⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [ChartedAPI k] [EtaleModelAPI k] [FlatBasic k] [QPFlatAPI k] [SmoothModelAPI k]
  {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]

lemma IsShell.smooth (h : IsShell P s) (hx : PerfectQP X) {d : ℕ}
    (hs : SmoothModel p X d) : SmoothAtlas p E := by
  obtain ⟨_,_,_,_,c,-,-⟩ := h
  obtain ⟨e,_,u,a,b,r,j⟩ := c.charted hx
  have := a.charted.isPerfect p
  exact ⟨e,_,u,inferInstance,_,b,r,(a.bsmooth hx j).smoothModel hs⟩

end OAI.NumberTheory.Langlands.AG
