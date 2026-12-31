module

public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.ReportAPI
public import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# Measuring on patches of an immersed wing

Forecast reports (`Paint`, `Print`) on a wing (a region in
a closed subspace) give script predictions on the corresponding
patch of a measuring space. The horizontal line-bundle values
need to match. We allow these to come by pullback from the common
space in which the wing lives (`Folds`); likewise for the maps to
the forecasting node (`OverWing`).
Uses cartesianness of the wing groupoid to pass from the match to
an actual factorization over the patch.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD

open LatticeModifications

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W E X Y : Space k}
    {D : GD W} {B : GD E} {G : GD X} {H : GD Y}
    {ι : W ⟶ E} {g : X ⟶ E} {i : D.Map B ι} {f : G.Map B g} {U : Set W.Pt}

/-- A cartesian closed immersion with a region. -/
structure Wing (i : D.Map B ι) (U : Set W.Pt) : Prop where
  cart : i.Cart
  immersion : ClosedImm ι
  closed : IsClosed U
  stable : D.Stable U

namespace Wing

def patch (h : Wing i U) (f : G.Map B g) : G.Pixel where
  set := ptMap g ⁻¹' (ptMap ι '' U)
  closed := (h.immersion.pt.isClosedMap _ h.closed).preimage (continuous_ptMap _)
  stable := (h.cart.image h.stable).preimage f

lemma factor (h : Wing i U) (f : G.Map B g) :
    ∃ u, ∃ r : (h.patch f).gd.Map D u,
      u ≫ ι = (h.patch f).inc ≫ g ∧
      r.arr ≫ i.arr = (h.patch f).map.arr ≫ f.arr ∧
      ∀ y, ptMap u y ∈ U := by
  let z := h.patch f
  have range (x) : ptMap (z.inc ≫ g) x ∈ ptMap ι '' U := by
    rw [ptMap_comp]; exact z.mem x
  obtain ⟨u,e⟩ := h.immersion.exists_lift z.reduced (z.inc ≫ g)
    (by rintro _ ⟨x,rfl⟩; exact Set.image_subset_range _ _ (range x))
  have := h.immersion.mono
  obtain ⟨r,e'⟩ := h.cart.factor (z.map.trans f) u e
  refine ⟨u,r,e,e',fun x => ?_⟩
  obtain ⟨y,hy,ey⟩ := range x
  rw [← e,ptMap_comp] at ey
  rwa [← h.immersion.pt.injective ey]

end Wing

/-- Classes match via a common source. -/
def Folds (f : G.Map B g) (i : D.Map B ι) (x : EPicR D) (y : EPicR G) :=
  ∃ c, EPicR.pull i c = x ∧ EPicR.pull f c = y

/-- Maps agree via a common source. -/
def OverWing (f : G.Map B g) (i : D.Map B ι)
    {u : X ⟶ Y} {v : W ⟶ Y} (a : D.Map H v) (b : G.Map H u) :=
  ∃ p, ∃ r : B.Map H p, ι ≫ p = v ∧ i.arr ≫ r.arr = a.arr ∧
    g ≫ p = u ∧ f.arr ≫ r.arr = b.arr

lemma Wing.raise {u : X ⟶ Y} {v : W ⟶ Y} {a : D.Map H v} {b : G.Map H u}
    (h : Wing i U) (over : OverWing f i a b) :
    ∃ q, ∃ r : (h.patch f).gd.Map D q,
      Nonempty (Transform (r.trans a) ((h.patch f).map.trans b)) ∧
      (∀ y, ptMap q y ∈ U) ∧
      ∀ x y, Folds f i x y → EPicR.pull r x = EPicR.pull (h.patch f).map y := by
  obtain ⟨q,r,eq,er,inside⟩ := h.factor f
  obtain ⟨p,s,e₁,e₂,e₃,e₄⟩ := over
  refine ⟨q,r,⟨.ofEq ?_ ?_⟩,inside,?_⟩
  · rw [← e₁,← Category.assoc,eq,Category.assoc,e₃]
  · change r.arr ≫ a.arr = _ ≫ b.arr
    rw [← e₂,← Category.assoc,er,Category.assoc,e₄]
  · rintro x y ⟨c,rfl,rfl⟩
    rw [← EPicR.pull_comp,← EPicR.pull_comp]
    exact DFunLike.congr_fun (Wall.pull_eq_of_arr eq er) _

lemma OverWing.folds {u : X ⟶ Y} {v : W ⟶ Y} {a : D.Map H v} {b : G.Map H u}
    (h : OverWing f i a b) (c : EPicR H) :
    Folds f i (EPicR.pull a c) (EPicR.pull b c) := by
  obtain ⟨p,s,e₁,e₂,e₃,e₄⟩ := h
  refine ⟨EPicR.pull s c, ?_, ?_⟩
  · rw [← EPicR.pull_comp]
    exact DFunLike.congr_fun (Wall.pull_eq_of_arr e₁ e₂) _
  · rw [← EPicR.pull_comp]
    exact DFunLike.congr_fun (Wall.pull_eq_of_arr e₃ e₄) _

lemma Folds.neg {x y} (h : Folds f i x y) :
    Folds f i (-x) (-y) := by
  obtain ⟨c,rfl,rfl⟩ := h
  exact ⟨-c,map_neg _ _,map_neg _ _⟩

end OAI.NumberTheory.Langlands.AG.GD

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Forecast

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ] {A : Type} [Preorder A]
    {D T : Node.Tower R.k A}
    {C : City S σ T} [C.Flourishes]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [Orientation R.k]
    {a : A} {i : C.cells a} {s : C.Script i} {j : ℕ} {α : (T.obj a).E}
    {E : Space R.k} {B : GD E} {ι : (D.obj a).space ⟶ E} {g : (C.q i).X ⟶ E}
    {u : (D.obj a).gd.Map B ι} {p : (C.q i).gd.Map B g}

lemma white (h : C.Forecast i s j α)
    (f : (D.obj a).Map (T.obj a)) {U}
    (w : GD.Wing u U)
    (over : GD.OverWing p u f.map (C.win i).map)
    (blank : Disjoint U (D.obj a).cap) :
    C.Predict i s (w.patch p).set 0 := by
  obtain ⟨z,_,e₁,_,e₂,_⟩ := over
  refine h.blank (Set.disjoint_left.mpr ?_)
  rintro x ⟨y,hy,e⟩ hx
  refine Set.disjoint_left.mp blank hy (f.sub ?_)
  rwa [Set.mem_preimage,← e₁,ptMap_comp,e,← ptMap_comp,e₂]

lemma wing_paint (h : C.Forecast i s j α)
    (t : D.Warm) {f} (b : D.Bundle T f) {U}
    (w : GD.Wing u U)
    (over : GD.OverWing p u (f a).map (C.win i).map)
    {β} {L : β → _} {P}
    (e : (D.obj a).Paint U j ((f a).pull α) L P)
    {x : β → _} (m : ∀ l, GD.Folds p u (EPicR.cls (L l)) ((C.q i).H (x l))) :
    C.Predict i s (w.patch p).set
      (MvPolynomial.aeval (fun l => (C.q i).desk.deriv (x l)) P) := by
  obtain ⟨_,r,link,inside,match_pic⟩ := w.raise over
  refine h.paint t b e r link inside (fun l => ?_)
  rw [← EPicR.pull_cls]
  exact match_pic _ _ (m l)

lemma wing_print (h : C.Forecast i s j α)
    (t : D.Warm) {f} (b : D.Bundle T f) {U}
    (w : GD.Wing u U)
    (over : GD.OverWing p u (f a).map (C.win i).map)
    {β} {L : β → _} {d} {P}
    (e : (D.obj a).Print U j ((f a).pull α) d L P)
    {x : β → _} (m : ∀ l, GD.Folds p u (EPicR.cls (L l)) ((C.q i).H (x l)))
    {y} (n : GD.Folds p u (-EPicR.cls d.L) ((C.q i).H y)) :
    C.Predict i s (w.patch p).set
      (MvPolynomial.aeval (fun l => (C.q i).desk.deriv (x l)) P * (C.q i).desk.deriv y) := by
  obtain ⟨_,r,link,inside,match_pic⟩ := w.raise over
  refine h.run t b e r link inside (fun l => ?_) ?_
  · rw [← EPicR.pull_cls]
    exact match_pic _ _ (m l)
  · rw [← EPicR.pull_cls, ← map_neg]
    exact match_pic _ _ n

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Forecast

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe.Equivariant

open AG _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {W E X Y : Space R.k}
    {qW : W ⟶ S.inputs} {qE : E ⟶ S.inputs}
    {qX : X ⟶ S.inputs} {qY : Y ⟶ S.inputs}
    {lW lE lX lY : ℕ∞}
    {D : Reframe lW qW} {B : Reframe lE qE}
    {G : Reframe lX qX} {H : Reframe lY qY}
    {ι : W ⟶ E} {g : X ⟶ E} {u : X ⟶ Y} {v : W ⟶ Y}

lemma overWing (f : G.Equivariant B g) (i : D.Equivariant B ι)
    (a : D.Equivariant H v) (b : G.Equivariant H u)
    {p : E ⟶ Y} (s : B.Equivariant H p)
    (comm₁ : ι ≫ p = v) (comm₂ : g ≫ p = u) :
    GD.OverWing f.map i.map a.map b.map :=
  ⟨p,s.map,comm₁,(congrArg GD.Map.arr (i.gd_trans s)).symm.trans
    ((i.trans s).gd_congr a comm₁),
    comm₂,(congrArg GD.Map.arr (f.gd_trans s)).symm.trans
    ((f.trans s).gd_congr b comm₂)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe.Equivariant
