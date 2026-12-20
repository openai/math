module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeDefs
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnBox
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic

/-!
# Embedding into the free chart

Using the `FreeTheory` service.

Also `Columns.isom_columnBox`, `Columns.free_isom_columnBox`:
the global arrow defining the column box is an isometry between
the base frame and the box base.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet

variable {G : Sheet}

namespace Law

variable [G.Ab] [FreeTheory] {S : Shell G}
  {c : Chart S ℝ} (hc : c.Law)
  {A B : S.F} {X : G.Cut} {f : G.Arr}
include hc

theorem embed_reg : c.free.Reg (S.embed A) X ↔ c.Reg A X :=
  (FreeTheory.embed_same hc A).iff X

theorem embed_deg (h : c.Reg A X) :
    c.free.deg (S.embed A) X = c.deg A X :=
  (FreeTheory.embed_same hc A).eq (hc.embed_reg.mpr h)

theorem embed_d (a : S.Ok A) : c.free.d (S.embed A) = c.d A :=
  hc.embed_deg (hc.full a)

theorem embed_rational :
    c.free.Rational (S.embed A) (S.embed B) f ↔ c.Rational A B f := by
  have q : c.free.Reg ((S.free c.Reg).plus (S.embed A) (S.embed B)) f.graph ↔
      c.Reg (S.plus A B) f.graph := by
    rw [Shell.free_plus, ← Shell.embed_plus]
    exact hc.embed_reg
  constructor
  · intro h
    exact ⟨(FreeTheory.embed_ok hc).mpr h.ok_src,
      (FreeTheory.embed_ok hc).mpr h.ok_tgt, h.on, q.mp h.reg⟩
  · intro h
    exact ⟨(FreeTheory.embed_ok hc).mp h.ok_src,
      (FreeTheory.embed_ok hc).mp h.ok_tgt, h.on, q.mpr h.reg⟩

theorem embed_pole (h : c.Rational A B f) :
    c.free.pole (S.embed A) (S.embed B) f = c.pole A B f := by
  rw [Chart.pole, Chart.pole, Shell.free_plus, ← Shell.embed_plus,
      hc.embed_d h.ok_src, hc.embed_deg h.reg]

theorem embed_integral :
    c.free.Integral (S.embed A) (S.embed B) f ↔ c.Integral A B f := by
  constructor
  · intro h
    have g := hc.embed_rational.mp h.toRational
    exact ⟨g, (hc.embed_pole g).symm.trans h.pole_eq⟩
  · intro h
    exact ⟨hc.embed_rational.mpr h.toRational,
      (hc.embed_pole h.toRational).trans h.pole_eq⟩

theorem embed_tight :
    c.free.Tight (S.embed A) (S.embed B) f ↔ c.Tight A B f := by
  constructor
  · intro h
    have g := hc.embed_integral.mp h.toIntegral
    refine ⟨g, ?_⟩
    rw [← hc.embed_deg (g.ker hc), ← hc.embed_deg (g.im hc), ← hc.embed_d g.ok_src]
    exact h.deg_ker_im
  · intro h
    refine ⟨hc.embed_integral.mpr h.toIntegral, ?_⟩
    rw [hc.embed_deg (h.ker hc), hc.embed_deg (h.im hc), hc.embed_d h.ok_src]
    exact h.deg_ker_im

theorem embed_isom :
    c.free.Isom (S.embed A) (S.embed B) f ↔ c.Isom A B f :=
  ⟨fun h => ⟨hc.embed_tight.mp h.toTight, h.iso⟩,
   fun h => ⟨hc.embed_tight.mpr h.toTight, h.iso⟩⟩

theorem embed_stable {ι : Type*} [Finite ι] {t : G.Stack ι} {a : ι → S.F} :
    c.free.Stable t (fun i => S.embed (a i)) (S.embed A) ↔ c.Stable t a A := by
  constructor
  · intro h
    exact ⟨(FreeTheory.embed_ok hc).mpr h.ok, h.total,
      fun i => hc.embed_integral.mp (h.inc i),
      fun i => hc.embed_integral.mp (h.pr i)⟩
  · intro h
    exact ⟨(FreeTheory.embed_ok hc).mp h.ok, h.total,
      fun i => hc.embed_integral.mpr (h.inc i),
      fun i => hc.embed_integral.mpr (h.pr i)⟩

theorem embed_sliced {s : G.Slice} (h : c.Sliced A s B) :
    c.free.Sliced (S.embed A) s (S.embed B) :=
  let ⟨_, hi, hp⟩ := h.tight
  ⟨h.valid, _, hc.embed_tight.mpr hi, hc.embed_tight.mpr hp⟩

end Law

namespace Columns

variable [G.Tensor] {X Y Z : G.Ob} {f : G.Arr}
  {c : Chart Z.columnShell ℝ} (h : c.Columns) (hc : c.Law)
  (hf : f :ₒ Z ⟶ X * Y) (hi : f.Iso)
include h hc

theorem isom_columnBox :
    c.Isom Z.oneCol ((columnBox hf hi).box X.oneCol Y.oneCol) f := by
  have i := h.inc ((X.oneCol.tensor Y.oneCol).repart hf hi) ((), ())
  have p := h.pr ((X.oneCol.tensor Y.oneCol).repart hf hi) ((), ())
  rw [Ob.Col.inc_repart, Ob.Col.inc_tensor, Ob.oneCol_inc, Ob.oneCol_inc, ← Ob.id_mul,
    Arr.id_comp hf.tgt] at i
  rwₒ [Ob.Col.pr_repart, Ob.Col.pr_tensor, Ob.oneCol_pr, Ob.oneCol_pr, ← Ob.id_mul,
    Arr.comp_id] at p
  exact i.isom hc hi (p.d_le hc hi.inv)

theorem free_isom_columnBox [G.Ab] [FreeTheory] :
    c.free.Isom (Z.columnShell.embed Z.oneCol)
      ((columnBox hf hi).freeBox
        (X.columnShell.embed X.oneCol) (Y.columnShell.embed Y.oneCol)) f := by
  rw [← Shell.Box.embed_box, hc.embed_isom]
  exact h.isom_columnBox hc hf hi

end Columns
end OAI.NumberTheory.BSD.RADCOM.Chart
