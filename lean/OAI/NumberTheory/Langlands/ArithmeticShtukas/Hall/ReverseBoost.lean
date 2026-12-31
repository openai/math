module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Leg
public import OAI.NumberTheory.Langlands.DG.DGDMap

/-!
For operating the small→big booster in reverse: the matching words
can be based over the inverse enhanced arrows, with comparisons along
the small side.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall

open CategoryTheory DG DG.Brand

open DGCat.Obj

variable {A B C : DGCat.{0}} {f : Enh A B} {i : Enh B A} {g h : Enh B C}

private theorem pre_cancel {s : Brand (Enh B B)} (p : s.Fits (f.comp i) B.eta)
    {a b : Brand (Enh B C)} (x : a.Fits g h) (y : b.Fits g h)
    (w : pre f a = pre f b) : a = b := by
  apply mul_left_cancel (a := post g s)
  simpa only [pre_eta] using
    (interchange x p).trans (Eq.trans (by rw [pre_comp, pre_comp, w]) (interchange y p).symm)

private theorem pre_lift {s : Brand (Enh B B)} {t : Brand (Enh A A)}
    (p : s.Fits (f.comp i) B.eta) (q : t.Fits (i.comp f) A.eta)
    {b : Brand (Enh A C)} (y : b.Fits (g.comp f) (h.comp f)) :
    ∃ a : Brand (Enh B C), a.Fits g h ∧ pre f a = b := by
  let a := (post g s)⁻¹ * (pre i b * post h s)
  have x : a.Fits g h := by
    have v := y.pre i
    rw [comp_assoc, comp_assoc] at v
    simpa only [a, comp_eta] using
      (p.post g).symm.trans (v.trans (p.post h))
  refine ⟨a, x, pre_cancel q (x.pre f) y ?_⟩
  apply mul_right_cancel (b := post h s)
  rw [← pre_comp, ← interchange x p, pre_eta]
  exact mul_inv_cancel_left ..

namespace Leg
variable {X Y : Pier}

structure Turnkey (f : Leg X Y) where
  k : Leg Y X
  l : Brand (Enh X.A X.A)
  r : Brand (Enh X.O X.O)

structure Turnkey.Good {f : Leg X Y} (i : Turnkey f) : Prop where
  fits : i.k.Fits
  latch : (i.k.comp f).Compares (refl X) i.l i.r

theorem Fits.turn {f : Leg X Y} (hf : f.Fits)
    (ha : IsIso (DMap.mk f.a)) (ho : IsIso (DMap.mk f.o)) :
    ∃ i : Turnkey f, i.Good := by
  let a := (inv (DMap.mk f.a)).rep
  let o := (inv (DMap.mk f.o)).rep
  obtain ⟨l,hl⟩ : ∃ l : Brand (Enh X.A X.A), l.Fits (a.comp f.a) X.A.eta := by
    let t : a.comp f.a ≅ X.A.eta := DMap.isoOfEq (by
      rw [DMap.mk_comp, DMap.mk_rep, DMap.mk_eta, IsIso.hom_inv_id])
    exact ⟨_, t, rfl⟩
  obtain ⟨s,hs⟩ : ∃ s : Brand (Enh Y.A Y.A), s.Fits (f.a.comp a) Y.A.eta := by
    let t : f.a.comp a ≅ Y.A.eta := DMap.isoOfEq (by
      rw [DMap.mk_comp, DMap.mk_rep, DMap.mk_eta, IsIso.inv_hom_id])
    exact ⟨_, t, rfl⟩
  obtain ⟨r,hr⟩ : ∃ r : Brand (Enh X.O X.O), r.Fits (o.comp f.o) X.O.eta := by
    let t : o.comp f.o ≅ X.O.eta := DMap.isoOfEq (by
      rw [DMap.mk_comp, DMap.mk_rep, DMap.mk_eta, IsIso.hom_inv_id])
    exact ⟨_, t, rfl⟩
  have ha' := hl.post X.η
  rw [comp_eta] at ha'
  have ho' := hr.pre X.η
  rw [DGCat.Obj.comp_assoc, eta_comp] at ho'
  have q : (post X.η l * (post o f.tag * pre X.η r)⁻¹).Fits
      ((X.η.comp a).comp f.a) ((o.comp Y.η).comp f.a) := by
    rw [DGCat.Obj.comp_assoc, DGCat.Obj.comp_assoc]
    exact ha'.trans ((Brand.Fits.post hf o).trans ho').symm
  obtain ⟨w, hw, eq⟩ := pre_lift hs hl q
  refine ⟨⟨⟨a,o,w⟩,l,r⟩, hw, hl,hr, ?_⟩
  change pre f.a w * post o f.tag * pre X.η r = post X.η l * 1
  rw [mul_assoc, eq, inv_mul_cancel_right, mul_one]

end Leg
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
