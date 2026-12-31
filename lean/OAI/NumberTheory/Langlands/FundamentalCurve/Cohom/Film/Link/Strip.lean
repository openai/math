module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Link.FilmLink
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Page

/-!
# Transformation isos on width tapes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Link

open Page ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {K : Ac.{0}} [Abel K] [Measured K] [Tensor K] [TensorMeasured K]
    {S : Arith} {j : TFun K S.C} {t' : CohomTape K} {l : Film j t'}
    (a : k.Link l)

variable {u v : ℝ} {X Y : H}

def shift : (x : Guard u) → IsoA (a.F (k.obj x)) (l.obj x)
  | .yes h => a.τ h
  | .no _ => (a.F.map_isZero (IsZeroA.zero _)).isoZero

def strip (x : Guard u) (X : H) :
    IsoA (a.F (k.obj x ⊗ₒ X)) (l.obj x ⊗ₒ a.F X) :=
  (a.F.mul _ _).symm.trans ((a.shift x).tensor (.refl _))

theorem shift_step (p) (x : Guard u) (y : Guard v) (h : u ≤ v) :
    a.F.map (k.step p x y) ≫ₐ (a.shift y).hom =
      (a.shift x).hom ≫ₐ l.step p x y := by
  cases x with
  | yes hu =>
    rw [Subsingleton.elim y (.yes (hu.trans_le h))]
    exact a.comm p hu (hu.trans_le h) h
  | no hn =>
    have he : IsZeroA (a.F (k.obj (.no hn))) := a.F.map_isZero (IsZeroA.zero _)
    exact (he.eq_from _).trans (he.eq_from _).symm


theorem strip_cancel (x : Guard u) (X : H) :
    (a.F.mul (k.obj x) X).hom ≫ₐ (a.strip x X).hom =
      (a.shift x).hom ▷ₐ a.F X := by
  simp only [strip, IsoA.trans_hom, IsoA.symm_hom]
  rw [← Mor.seq_assoc,IsoA.hom_inv,Mor.aid_seq]
  rfl

theorem strip_step (p) (x : Guard u) (y : Guard v) (h : u ≤ v) (X : H) :
    a.F.map (k.step p x y ▷ₐ X) ≫ₐ (a.strip y X).hom =
      (a.strip x X).hom ≫ₐ l.step p x y ▷ₐ a.F X := by
  apply (a.F.mul _ _).hom_epic.cancel.mp
  rw [← Mor.seq_assoc,← a.F.mul_nat_right,Mor.seq_assoc,strip_cancel,
    ← Mor.seq_assoc,strip_cancel,← wr_seq,← wr_seq,a.shift_step p x y h]

theorem strip_nat (x : Guard u) (f : Mor X Y) :
    a.F.map (k.obj x ◁ₐ f) ≫ₐ (a.strip x Y).hom =
      (a.strip x X).hom ≫ₐ l.obj x ◁ₐ a.F.map f := by
  apply (a.F.mul _ _).hom_epic.cancel.mp
  rw [← Mor.seq_assoc,← a.F.mul_nat_left,Mor.seq_assoc,strip_cancel,
    ← Mor.seq_assoc,strip_cancel,wl_seq_wr,wr_seq_wl]

theorem strip_roll (d : Anchor) (r : Page) (w n) (X : H) :
    (a.strip (r.slot w n) X).hom ≫ₐ l.roll d w n r ▷ₐ a.F X =
      a.F.map (k.roll d w n r ▷ₐ X) ≫ₐ (a.strip (r.slot w (n+1)) X).hom := by
  symm
  cases r
  · exact a.strip_step d.p _ _ (by simp [Page.span]) _
  · exact a.strip_step d.q _ _ (by simp [Page.span]) _
  · rw [roll,roll,wr_seq,wr_seq,AF.map_seq,Mor.seq_assoc,
      a.strip_step _ _ _ (by simp [Page.span]; linarith),
      ← Mor.seq_assoc,a.strip_step _ _ _ (by simp [Page.span]),Mor.seq_assoc]

theorem strip_assoc (x : Guard u) (X Y : H) :
    (a.F.mul (k.obj x ⊗ₒ X) Y).hom ≫ₐ a.F.map (tAssoc _ _ _).hom ≫ₐ
        (a.strip x (X ⊗ₒ Y)).hom =
      (a.strip x X).hom ▷ₐ a.F Y ≫ₐ (tAssoc ..).hom ≫ₐ
        l.obj x ◁ₐ (a.F.mul X Y).hom := by
  have he : ((a.F.mul (k.obj x) X).hom ▷ₐ a.F Y).Epic :=
    ((a.F.mul _ _).tensor (.refl _)).hom_epic
  apply he.cancel.mp
  rw [raₐ% a.F.assoc,a.strip_cancel]
  rw [wl_seq_wr,
    ← Mor.seq_assoc (_ ▷ₐ _) (_ ▷ₐ _),← wr_seq,a.strip_cancel,
    raₐ% tAssoc_nat,tMap_aid,wr_seq_wl]

end Link
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
