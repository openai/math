module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnBox
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Restriction
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Graph

/-!
# Replacing the column unit

`A.repart` reinterprets columns on Y as columns on X, given an
isomorphism X → Y. We have strict compatibilities with composition,
plus and tensor.

`c.repart` uses this to transport column charts from X to Y.
It preserves Law and Columns.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {G : Sheet} {X Y Z : G.Ob} {f g : G.Arr}

namespace Sheet.Ob.Col

theorem eq_of_inc {A B : X.Col} (e : A.I = B.I) (ht : A.total = B.total)
    (h : ∀ i, A.inc i = B.inc (cast e i)) : A = B := by
  obtain @⟨I,_,s,p⟩ := A
  obtain @⟨J,_,t,q⟩ := B
  change I = J at e
  subst J
  have : s = t :=
    s.ext_inc _ (funext (fun i => (p i).trans (q i).symm)) ht (funext h)
  subst t; rfl

theorem eq_of_pr {A B : X.Col} (e : A.I = B.I) (ht : A.total = B.total)
    (h : ∀ i, A.pr i = B.pr (cast e i)) : A = B := by
  obtain @⟨I,_,s,p⟩ := A
  obtain @⟨J,_,t,q⟩ := B
  change I = J at e
  subst J
  have : s = t :=
    s.ext_pr _ (funext (fun i => (p i).trans (q i).symm)) ht (funext h)
  subst t; rfl


theorem repart_congr (A : Y.Col) (h : f = g) {hf : f :ₒ X ⟶ Y}
    {hg : g :ₒ X ⟶ Y} {fi : f.Iso} {gi : g.Iso} :
    A.repart hf fi = A.repart hg gi := by
  cases h; rfl

theorem repart_id (A : X.Col) :
    A.repart (show X.id :ₒ X ⟶ X from ⟨rfl,rfl⟩) X.iso_id = A :=
  eq_of_inc rfl rfl fun i => Arr.comp_id (A.inc_on i).src

theorem repart_repart (A : Z.Col) (hg : g :ₒ Y ⟶ Z) (gi : g.Iso)
    (hf : f :ₒ X ⟶ Y) (fi : f.Iso) :
    (A.repart hg gi).repart hf fi = A.repart (hg.comp hf) (gi.comp fi (by wt)) :=
  eq_of_inc rfl rfl fun i => Arr.comp_assoc (A.inc i) g f

theorem repart_inv_repart (A : Y.Col) (hf : f :ₒ X ⟶ Y) (fi : f.Iso) :
    (A.repart hf fi).repart (by wt) fi.inv = A := by
  rw [repart_repart]
  exact (repart_congr _ (fi.comp_inv.trans (congrArg Ob.id hf.tgt))).trans (repart_id _)

theorem repart_repart_inv (A : X.Col) (hf : f :ₒ X ⟶ Y) (fi : f.Iso) :
    (A.repart (by wt) fi.inv).repart hf fi = A := by
  rw [repart_repart]
  exact (repart_congr _ (fi.inv_comp.trans (congrArg Ob.id hf.src))).trans (repart_id _)

theorem repart_plus (A B : Y.Col) (hf : f :ₒ X ⟶ Y) (fi : f.Iso) :
    (A.plus B).repart hf fi = (A.repart hf fi).plus (B.repart hf fi) := by
  refine eq_of_inc rfl rfl ?_
  rintro (i|j)
  · exact Arr.comp_assoc (A.total.inl B.total) (A.inc i) f
  · exact Arr.comp_assoc (A.total.inr B.total) (B.inc j) f

theorem tensor_repart [G.Tensor] {X' Y' : G.Ob} (A : Y.Col) (B : Y'.Col)
    (hf : f :ₒ X ⟶ Y) (fi : f.Iso)
    (hg : g :ₒ X' ⟶ Y') (gi : g.Iso) :
    (A.repart hf fi).tensor (B.repart hg gi) = (A.tensor B).repart (hf.mul hg) (fi.mul gi) :=
  eq_of_inc rfl rfl fun i =>
    Arr.comp_mul_comp (hf.tgt.trans (A.inc_on i.1).src.symm) (hg.tgt.trans (B.inc_on i.2).src.symm)

/-- Compatibility with column boxes. The isomorphisms p,q define
the column boxes, and f,g,k transport their factors and target. -/
theorem repart_columnBox [G.Tensor] {k p q : G.Arr} {X' Y' Z' : G.Ob}
    (A : X'.Col) (B : Y'.Col)
    (hf : f :ₒ X ⟶ X') (fi : f.Iso)
    (hg : g :ₒ Y ⟶ Y') (gi : g.Iso)
    (hk : k :ₒ Z ⟶ Z') (ki : k.Iso)
    (hp : p :ₒ Z ⟶ X * Y) (pi : p.Iso)
    (hq : q :ₒ Z' ⟶ X' * Y') (qi : q.Iso)
    (h : q ⊚ k = f * g ⊚ p) :
    Ob.Col.repart ((columnBox hq qi).box A B) hk ki =
      (columnBox hp pi).box (A.repart hf fi) (B.repart hg gi) := by
  rw [columnBox_box, columnBox_box, tensor_repart, repart_repart, repart_repart]
  exact repart_congr _ h

end Sheet.Ob.Col

namespace Chart

section

variable {V : Type*} (c : Chart X.columnShell V)

def repart (hf : f :ₒ X ⟶ Y) (fi : f.Iso) : Chart Y.columnShell V :=
  ⟨fun A => c.D (Ob.Col.repart A hf fi)⟩

theorem repart_id :
    c.repart (show X.id :ₒ X ⟶ X from ⟨rfl,rfl⟩) X.iso_id = c := by
  change Chart.mk _ = Chart.mk c.D
  congr 1
  funext A; exact congrArg c.D (Ob.Col.repart_id A)

theorem repart_repart (hf : f :ₒ X ⟶ Y) (fi : f.Iso) (hg : g :ₒ Y ⟶ Z) (gi : g.Iso) :
    (c.repart hf fi).repart hg gi = c.repart (hg.comp hf) (gi.comp fi (by wt)) := by
  unfold repart
  congr 1
  funext A; exact congrArg c.D (Ob.Col.repart_repart A ..)

theorem map_repart {V' : Type*} (u : V → V') (hf : f :ₒ X ⟶ Y) (fi : f.Iso) :
    (c.repart hf fi).map u = (c.map u).repart hf fi := rfl

theorem Same.repart {c c' : Chart X.columnShell V} (h : c.Same c')
    (hf : f :ₒ X ⟶ Y) (fi : f.Iso) :
    (c.repart hf fi).Same (c'.repart hf fi) :=
  fun A => h (Ob.Col.repart A hf fi)

end

theorem restriction_repart (c : Chart X.columnShell ℝ) (hf : f :ₒ X ⟶ Y) (fi : f.Iso) :
    (c.repart hf fi).Restriction c (fun A => Ob.Col.repart A hf fi) where
  ok := Iff.rfl
  eta _ := rfl
  plus A B := Ob.Col.repart_plus A B hf fi
  D _ := rfl

variable {c : Chart X.columnShell ℝ}

theorem Law.repart (h : c.Law) (hf : f :ₒ X ⟶ Y) (fi : f.Iso) : (c.repart hf fi).Law :=
  (c.restriction_repart hf fi).law h

theorem Columns.repart (h : c.Columns) (hl : c.Law)
    (hf : f :ₒ X ⟶ Y) (fi : f.Iso) : (c.repart hf fi).Columns where
  inc A i := (c.restriction_repart hf fi).integral.mp (by
    have k := (h.inc (A.repart hf fi) i).comp hl (h.pr (Y.oneCol.repart hf fi) ())
    have t : f.inv.src = Y := by wt
    rwa [Ob.Col.inc_repart, Ob.Col.pr_repart, Ob.oneCol_pr, Arr.comp_id t,
      Arr.comp_assoc, fi.comp_inv, hf.tgt, Arr.comp_id (A.inc_on i).src] at k)
  pr A i := (c.restriction_repart hf fi).integral.mp (by
    have k := (h.inc (Y.oneCol.repart hf fi) ()).comp hl (h.pr (A.repart hf fi) i)
    rwa [Ob.Col.inc_repart, Ob.Col.pr_repart, Ob.oneCol_inc, Arr.id_comp hf.tgt,
      ← Arr.comp_assoc, fi.comp_inv, hf.tgt, Arr.id_comp (A.pr_on i).tgt] at k)

theorem Columns.isom_repart (h : c.Columns) (hl : c.Law)
    (hf : f :ₒ X ⟶ Y) (fi : f.Iso) :
    c.Isom X.oneCol (Y.oneCol.repart hf fi) f := by
  have i := h.inc (Y.oneCol.repart hf fi) ()
  rw [Ob.Col.inc_repart, Ob.oneCol_inc, Arr.id_comp hf.tgt] at i
  have p := h.pr (Y.oneCol.repart hf fi) ()
  rw [Ob.Col.pr_repart, Ob.oneCol_pr, Arr.comp_id (by wt : f.inv.src = Y)] at p
  exact i.isom hl fi (p.d_le hl fi.inv)

theorem Columns.corr_repart (h : c.Columns) (hl : c.Law)
    (hf : f :ₒ X ⟶ Y) (fi : f.Iso) :
    c.Corr (c.repart hf fi) X.oneCol Y.oneCol f := by
  have m := (h.isom_repart hl hf fi).toMatch hl
  exact ⟨trivial,trivial,m.on,m.iso,m.iff,m.eq⟩

end Chart
end OAI.NumberTheory.BSD.RADCOM
