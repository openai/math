module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ShiftReading.Read
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleL

/-!
# Rescaling shifted windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ShiftReading

open scoped Ac

variable {R : Arith} {c u : {x : ℝ // 0 < x}}
    {v : R.Place} {w : (R.scale c).Place} (e : v.Scales w u)
    {A B : R.Bundle} {s t s' t' d d' : ℝ}
    (hs : u * s = s') (ht : u * t = t') (hd : u * d = d')

/-- Comparison for windows upon rescaling. -/
def across (hs : u * s = s') (hd : u * d = d') (A : R.Bundle) :
    IsoA (C := (R.scale c).C) (port (R := R) v s d A) (port w s' d' (A.scale c)) :=
  (e.tailId hd _).trans ((w.tail d').iso (e.shiftIso hs A.obj))

set_option backward.isDefEq.respectTransparency.types false in
theorem across_drop :
    drop v s d A ≫ₐ (across e hs hd A).hom =
      (e.shiftIso hs A.obj).hom ≫ₐ drop w s' d' (A.scale c) := by
  unfold drop across
  rw [IsoA.trans_hom, ← Mor.seq_assoc]
  erw [e.cut_tailId hd (v.shift s A.obj)]
  exact (w.cutTail_nat d' _).symm

variable [v.Central] [w.Central]

private def topL (hs : u * s = s') (A : R.Bundle) :
    IsoA (e.onL (v.atL (A.shift v s).inB))
      (w.atL ((A.scale c).shift w s').inB) :=
  w.atL.iso
    (let i := e.shiftIso hs A.obj
     ⟨i.hom, i.inv, i.hom_inv, i.inv_hom⟩)

private theorem up_amb {A B : R.Bundle} {X Y : (R.scale c).Bundle}
    (i : IsoA (A.scale c).inB X.inB) (j : IsoA (B.scale c).inB Y.inB)
    (p : Mor A.obj B.obj) (q : Mor X.obj Y.obj)
    (h : (show Mor (A.scale c).inB (B.scale c).inB from p) ≫ₐ j.hom =
      i.hom ≫ₐ (show Mor X.inB Y.inB from q)) :
    e.onL.Carries (X := v.atL A.inB) (Y := v.atL B.inB)
      (w.atL.iso i) (w.atL.iso j) (v.ambToL p) (w.ambToL q) := by
  change e.lMap (A := A) (B := B) (v.ambToL p) ≫ₐ _ = _
  erw [e.lMap_ambToL, AF.iso_hom, AF.iso_hom]
  unfold Place.ambToL
  erw [← AF.map_seq, ← AF.map_seq, h]

private theorem up_shift :
    e.onL.Carries (.refl _) (topL e hs A) (v.atLShift A s).hom
      (w.atLShift (A.scale c) s').hom := by
  have z : w.atL.iso (.refl (A.scale c).inB) = .refl _ :=
    IsoA.ext (w.atL.map_aid _)
  let i : IsoA ((A.shift v s).scale c).inB ((A.scale c).shift w s').inB :=
    let a := e.shiftIso hs A.obj
    ⟨a.hom,a.inv,a.hom_inv,a.inv_hom⟩
  rcases le_total 0 s with h|h
  · rw [hom_nonneg A h, hom_nonneg _ (hs ▸ mul_nonneg u.property.le h)]
    have c := up_amb (A := A) (B := A.shift v s) (X := A.scale c)
      (Y := (A.scale c).shift w s') e (.refl _) i (v.raise s A.obj)
      (w.raise s' (A.scale c).obj)
      (((e.reshape.carries_shiftUnit (X := A.obj) (.refl _)).inv).seq
        (e.reshape.carries_trans e.reshape.zero hs (.refl _)))
    rw [z] at c
    exact c
  · suffices e.onL.Carries (topL e hs A) (.refl _) (v.atLShift A s).inv
        (w.atLShift (A.scale c) s').inv from
      AF.Carries.inv (e := (v.atLShift A s).symm)
        (e' := (w.atLShift (A.scale c) s').symm) this
    rw [inv_nonpos A h, inv_nonpos _ (hs ▸ mul_nonpos_of_nonneg_of_nonpos u.property.le h)]
    have c := up_amb e i (.refl _) (v.lower s A.obj) (w.lower s' (A.scale c).obj)
      ((e.reshape.carries_trans hs e.reshape.zero (.refl _)).seq
        (e.reshape.carries_shiftUnit (X := A.obj) (.refl _)))
    rw [z] at c
    exact c

private abbrev topFormal (hs : u * s = s') (A : R.Bundle) :
    Mor (w.formal ((A.shift v s).scale c)) (w.formal ((A.scale c).shift w s')) :=
  w.formalMap (e.shiftIso hs A.obj).hom

private theorem up_integral {f : v.Lhom A B}
    (hf : v.HasBound f (t - s)) (hg : w.HasBound (e.lMap f) (t' - s')) :
    e.formalScale (integral hf) ≫ₐ topFormal e ht B =
      topFormal e hs A ≫ₐ integral hg := by
  have hh : e.onL.Carries (topL e hs A) (topL e ht B) (v.formalToL (integral hf))
      (w.formalToL (integral hg)) := by
    rw [conjugate hf, conjugate hg]
    exact (up_shift e hs).inv.seq ((e.onL.carries_map f).seq (up_shift e ht))
  change e.lMap (v.formalToL (integral hf)) ≫ₐ _ = _ at hh
  rw [e.lMap_formalToL] at hh
  apply bd_faithful
  rw [AF.map_seq, AF.map_seq]
  exact hh

private theorem rectangle {C : Ac} {A B X Y Z W : C}
    (i : IsoA A X) (j : IsoA B Y) (k : IsoA X Z) (l : IsoA Y W)
    {f : Mor A B} {g : Mor Z W}
    (h : (i.inv ≫ₐ f ≫ₐ j.hom) ≫ₐ l.hom = k.hom ≫ₐ g) :
    f ≫ₐ (j.trans l).hom = (i.trans k).hom ≫ₐ g := by
  simpa [Mor.seq_assoc] using congrArg (i.hom ≫ₐ ·) h

theorem across_read {f : v.Lhom A B}
    (hf : v.HasBound f (t - s)) (hg : w.HasBound (e.lMap f) (t' - s')) :
    read hf d ≫ₐ (across e ht hd B).hom =
      (across e hs hd A).hom ≫ₐ read hg d' := by
  apply rectangle
  have h := congrArg (w.readTail d') (up_integral e hs ht hf hg)
  rw [w.readTail_seq, w.readTail_seq, ← e.read_formalScale hd] at h
  exact h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ShiftReading
