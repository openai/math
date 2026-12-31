module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball.Pebble
public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball.Skim

/-! # Traversing an invoice on a row -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball

open DG _root_.CategoryTheory Filter

set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications PIT Supply Lab Emporium

variable {I S K : Type} {U : UFrame I} {M : Machine (Σ _ : I, S)}
  {N : Machine (Σ _ : (Σ _ : I, S), K)}
  {D : Clippings U M (fun i => Sigma.mk i)}
  {A : Clippings U N (stack (S := S) (K := K))}

namespace Pathway


variable {F T : Type} [AddCommGroup F] [AddCommGroup T]
  {φ : F → Prop} {ψ : T → Prop} {m : (relief φ).Map (relief ψ)}
  {Ω : Checklist D A} (R : Pathway D A Ω) (p : Pins D)

variable (i : I)


abbrev fits (z : Pebble D) := (D.clip i).ok z.clip

abbrev redo (z : Pebble D) (h : fits i z) : Sparse (D.row i) :=
  ⟨select z.v.val i (z.w i),h⟩

variable {C : Type} [SmallCategory C]

variable (Ω m) in
structure Plank
    (s : ((D.row i).grove.seeds φ).Rep C)
    (t : ((A.row i).grove.seeds ψ).Rep C) where
  honor : Honors Sigma.fst (D.row i) (A.row i)
  bridge : Bridge (M.retake (Sigma.mk i)) (N.retake (stack i))
  account : Account bridge honor m (s.pre (putSparse _ _)) t
  valid {x y} {e : (sparse (D.row i)).graph.edge x y} {c : Invoice Sigma.fst (A.row i) e} :
    Ω i c → c.Good bridge ∧ ∀ d, c.Paid honor (t.row (m.obj d))

variable {i}
  {s : ((D.row i).grove.seeds φ).Rep C} {t : ((A.row i).grove.seeds ψ).Rep C}
  (P : Plank m Ω i s t)

include P in
lemma reached (z : Pebble D) (h : fits i z) : (A.clip i).ok (R.dest z) :=
  P.honor (redo i z h)

abbrev stone (z : Pebble D) (h : fits i z) (d : (relief φ).Obj) :
    (domain (A.lift ψ i)).Obj :=
  ⟨(R.dest z, m.obj d), R.reached P z h⟩

variable {p} {x y : p.grove.graph.Obj} {e : p.grove.graph.edge x y}

abbrev Admits (R : Pathway D A Ω) (i : I) (e : p.grove.graph.edge x y) :=
  Admitted D A (R.sale e) i ((p.pebble x).w i) ((p.pebble y).w i)

abbrev run (a : R.Admits i e) (d : (relief φ).Obj) :
    Trail (domain (A.lift ψ i))
      (R.stone P (p.pebble x) a.gx d)
      (R.stone P (p.pebble y) a.gy d) :=
  .zag
    (x' := R.stone P (R.left e) a.gx' d)
    (z := R.stone P (R.mid e) a.gz d)
    (y' := R.stone P (R.right e) a.gy' d)
    ⟨.horizontal (R.sale e).i (m.obj d), by exact a.li⟩
    ⟨.horizontal (R.sale e).a (m.obj d), by exact a.la⟩
    ⟨.horizontal (R.sale e).b (m.obj d), by exact a.lb⟩
    ⟨.horizontal (R.sale e).j (m.obj d), by exact a.lj⟩

variable {X : (D.grove.seeds φ).Rep C} {Y : (A.grove.seeds ψ).Rep C}
  (l : (D.lift φ i).Gloss X s) (r : (A.lift ψ i).Gloss Y t)

def fasten {z : Pebble D} (h : fits i z) (d : (relief φ).Obj) :
    X.obj (z.clip, d) ≅ Y.obj (R.dest z, m.obj d) :=
  l.iso (z.clip,d) h ≪≫ P.account.iso (redo i z h, d) ≪≫
    (r.iso (R.dest z,m.obj d) (R.reached P z h)).symm

lemma skate (a : R.Admits i e) (ok : Ω i a.invoice) (d : (relief φ).Obj) :
    (((R.walk p).box m).path (.horizontal e d)).Costs Y
      ((R.fasten P l r (z := p.pebble x) a.gx d).inv ≫
        X.map (.horizontal (p.clip.map e) d) ≫
        (R.fasten P l r (z := p.pebble y) a.gy d).hom) := by
  refine skim l r (e := .horizontal (p.clip.map e) d)
    (x := ((p.pebble x).clip,d)) (y := ((p.pebble y).clip,d))
    (u := (R.dest (p.pebble x),m.obj d)) (v := (R.dest (p.pebble y),m.obj d))
    (hu := R.reached P (p.pebble x) a.gx) (hv := R.reached P (p.pebble y) a.gy)
    (hx := a.gx) (hy := a.gy)
    (l := P.account.iso (redo i (p.pebble x) a.gx,d))
    (r := P.account.iso (redo i (p.pebble y) a.gy,d))
    a.lf (R.run P a d) ?_
  obtain ⟨good,paid⟩ := P.valid ok
  have h := P.account.horizontal a.invoice d good (paid d)
  exact Trail.costs_map (u := (A.row i).grove.graph.row _ (m.obj d))
    (t := a.invoice.trail P.honor) (X := t) |>.mpr h

lemma upright {z : Pebble D} (h : fits i z) {d d'} (j : (relief φ).edge d d') :
    (Trail.edge (G := A.grove.seeds ψ) (.vertical (G := A.grove.graph) (R.dest z) (m.map j))).Costs Y
      ((R.fasten P l r h d).inv ≫ X.map (.vertical (G := D.grove.graph) z.clip j) ≫
        (R.fasten P l r h d').hom) := by
  let t : Trail (domain (A.lift ψ i)) (R.stone P z h d) (R.stone P z h d') :=
    .edge ⟨.vertical (G := A.grove.graph) (R.dest z) (m.map j),trivial⟩
  exact skim l r (e := .vertical (G := D.grove.graph) z.clip j)
    (x := (z.clip,d)) (y := (z.clip,d'))
    (u := (R.dest z,m.obj d)) (v := (R.dest z,m.obj d'))
    (hu := R.reached P z h) (hv := R.reached P z h) (hx := h) (hy := h)
    (l := P.account.iso (redo i z h,d))
    (r := P.account.iso (redo i z h,d'))
    trivial t (P.account.vertical (redo i z h) j)

end Pathway
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball
