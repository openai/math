module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cotangent
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Arrow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Price
import OAI.NumberTheory.Langlands.ZeroCycle

/-!
# CT plane character

Elementary direction class and charge sign at a pane.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD.Char

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {A : CommAlgCat.{0} k} (c d : G.Char)

lemma fringe_id (x : X A) : c.fn (G.id.app x) = 1 := by
  apply (c.unit (G.id.app x)).mul_left_cancel
  rw [← c.comp _ _ ((G.tgt_id x).trans (G.src_id x).symm), G.id_comp, mul_one]

lemma fringe_inv (g : G.arr A) : c.fn (G.inv.app g) * c.fn g = 1 := by
  rw [← c.comp _ _ (G.src_inv g).symm, G.comp_inv, fringe_id]

def fringeProd : G.Char where
  fn g := c.fn g * d.fn g
  map _ _ := by rw [map_mul,c.map,d.map]
  comp _ _ _ := by rw [c.comp,d.comp,mul_mul_mul_comm]
  unit g := (c.unit g).mul (d.unit g)

def fringeNeg : G.Char where
  fn g := c.fn (G.inv.app g)
  map _ _ := by rw [c.map, Space.Hom.naturality]
  comp g h e := by
    apply (c.unit (G.comp g h e)).mul_right_cancel
    rw [fringe_inv,c.comp,mul_mul_mul_comm,fringe_inv,fringe_inv,mul_one]
  unit _ := c.unit _

lemma clsR_fringeProd :
    EPicR.cls (c.fringeProd d).line = EPicR.cls c.line + EPicR.cls d.line :=
  (congrArg RealCoeff.of (c.cls_add d (c.fringeProd d) (fun _ => rfl))).trans (map_add ..)

lemma clsR_fringeNeg :
    EPicR.cls c.fringeNeg.line = -EPicR.cls c.line := by
  rw [eq_neg_iff_add_eq_zero, ← clsR_fringeProd]
  exact (congrArg RealCoeff.of ((c.fringeNeg.fringeProd c).cls_zero (fringe_inv c))).trans (map_zero _)

end OAI.NumberTheory.Langlands.AG.GD.Char

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG _root_.CategoryTheory Step

variable {R : Roster} (S : Shape R) (j : S.Panel) {A : R.Alg}

abbrev fringeStep := ((S.profile j.1).step j.2)

/-- Residual pane edge. -/
def fringeEdge (g : (S.gd 1).arr A) : (S.fringeStep j).Edge (0 : A) :=
  let h : R.res₁ A (S.tags 1 0 j) = 0 := by
    change R.res₁ A (R.tag 1 0) = _
    simp [Ground.tag]
    exact ZeroCast.eq_zero ..
  Edge.map _ h ((Changes.Fit.actor g.fits j.1).edge j.2)

lemma fringeEdge_inv (g : (S.gd 1).arr A) :
    S.fringeEdge j ((S.gd 1).inv.app g) = (S.fringeEdge j g)⁻¹ := by
  unfold fringeEdge
  erw [← map_inv]
  rfl

/-- Charge minus panel; scalar on the distinguished line. -/
def fringeStem : (S.gd 1).Char :=
  if (S.fringeStep j).down then (S.activePane j).high.det.fringeNeg else (S.activePane j).low.det

lemma clsR_fringeStem :
    EPicR.cls (S.fringeStem j).line = -EPicR.cls (S.panelLine j) := by
  unfold fringeStem
  split
  · exact GD.Char.clsR_fringeNeg _
  · exact pane_low_clsR ..

lemma fringeStem_fn (rank : (S.fringeStep j).rank = 1) (g : (S.gd 1).arr A) :
    (S.fringeStem j).fn g = Edge.stem rank (S.fringeEdge j g) := by
  let s := S.fringeStep j
  change (if s.down then _ else _ : (S.gd 1).Char).fn g =
    s.aimMat (Edge.src (S.fringeEdge j g)) s.headFin s.headFin
  rw [aimMat_apply]
  split
  next d =>
    let : Unique {i // s.High s.factor i} := ⟨⟨⟨s.headFin, by simp [s.high_iff_headFin rank,d]⟩⟩,
      fun i => Subtype.ext (((s.high_iff_headFin rank _).mp i.prop).mpr d)⟩
    rw [← map_inv, ← fringeEdge_inv]
    exact Matrix.det_unique ((S.activePane j).high.mat ((S.gd 1).inv.app g))
  next d =>
    let : Unique {i // ¬ s.High s.factor i} := ⟨⟨⟨s.headFin, by simp [s.high_iff_headFin rank,d]⟩⟩,
      fun i => Subtype.ext (by simpa [s.high_iff_headFin rank,d] using i.prop)⟩
    exact Matrix.det_unique ((S.activePane j).low.mat g)

lemma fringeStep_rank (rank : S.RankOne) : (S.fringeStep j).rank = 1 := by
  rcases j with ⟨i, t | t⟩
  · exact rank i _ (List.get_mem ..)
  · rfl

open scoped Matrix

lemma fringe_cotangent (g : (S.gd 1).arr A) :
    (S.cotangent j).mat g =
      ((S.fringeStep j).rim (Edge.src (S.fringeEdge j g))⁻¹)ᵀ := by
  ext i k
  rw [cotangent_mat, Matrix.transpose_apply, rim, Matrix.of_apply, inv_inv,
    ← map_inv, ← fringeEdge_inv]
  rfl

lemma fringe_wing (rank : S.RankOne) (g : (S.gd 1).arr A)
    (v w : (S.fringeStep j).UpperIdx → A) (t : A)
    (h : v = ((S.cotangent j).mat g)ᵀ *ᵥ (t • w)) :
    (S.fringeStep j).aimMat (Edge.dst (S.fringeEdge j g)) *ᵥ ((S.fringeStep j).wing *ᵥ v) =
      ((S.fringeStem j).fn g * t) • ((S.fringeStep j).wing *ᵥ w) := by
  have r := S.fringeStep_rank j rank
  rw [Matrix.mulVec_mulVec, Edge.fly r, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
    h, fringe_cotangent, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    ← Edge.rim_mul, mul_inv_cancel, rim_one, Matrix.one_mulVec,
    smul_smul, Matrix.mulVec_smul, fringeStem_fn S j r]

variable {Y : Space R.k}

/-- Fringed direction: vector, dual partner, charge character of the resulting wing. -/
structure Halo (G : GD Y) where
  v {A : R.Alg} : Y A → (S.fringeStep j).UpperIdx → A
  w {A : R.Alg} : Y A → (S.fringeStep j).UpperIdx → A
  charge : G.Char
  map_v {A B : R.Alg} (φ : A ⟶ B) (y : Y A) (i) :
    v (Y.map φ y) i = φ (v y i)
  map_w {A B : R.Alg} (φ : A ⟶ B) (y : Y A) (i) :
    w (Y.map φ y) i = φ (w y i)
  biorthogonal {A : R.Alg} (y : Y A) : v y ⬝ᵥ w y = 1

variable {S j} {G : GD Y}

def Halo.Flies (H : S.Halo j G) (arr : G.arr ⟶ (S.gd 1).arr) : Prop :=
  ∀ {A : R.Alg} (g : G.arr A),
    (S.fringeStep j).aimMat (Edge.dst (S.fringeEdge j (arr.app g))) *ᵥ
      ((S.fringeStep j).wing *ᵥ H.v (G.src.app g)) =
        H.charge.fn g • ((S.fringeStep j).wing *ᵥ H.v (G.tgt.app g))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
