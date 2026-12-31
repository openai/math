module

public import OAI.NumberTheory.Langlands.Fock.Palette.Print
public import OAI.NumberTheory.Langlands.DG.ProjectionCell

/-!
# Lifting associativity at generators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock.Palette

open _root_.CategoryTheory DG

variable {V : Type} {wire : V → V → Type}
    {A B D : DGCat.{0}} {b : Palette wire B}
    {E : Ac.{0}} {X : Type} {tick : X → X → Type}
    {w : Wallpaper E wire tick} {j : E ⥤ A.Obj}
    {π : Enh B D}

/-- The action descends, in the sense that the comparison isomorphisms
at generators lift through projection. -/
def Tint.Lifts {m} {f : w.Move m} {M : Bia A D D} {F : Bia A B B}
    (q : (b.push π).Tint j f M) (p : Projection π π F M) : Prop :=
  ∀ x i, ∃ u : Cord B, u.Links (F.obj (j.obj x) (b.obj i)) (b.obj (f.dest x i)) ∧
    π.route u = p.atPair (j.obj x) (b.obj i) ≫ₛ q.atWire x i

theorem Tinted.connect [π.h.ReflectsIsomorphisms]
    {m₁ m₂ m₃ m₄} {P : Weft j m₁}
    {f : w.Move m₂} {g : w.Move m₃} {h : w.Move m₄}
    {Q R S : Bia A D D} {F G H : Bia A B B}
    {e : Projection π π F Q} {d : Projection π π G R} {c : Projection π π H S}
    {q : (b.push π).Tint j f Q} {r : (b.push π).Tint j g R} {s : (b.push π).Tint j h S}
    {a} (t : (b.push π).Tinted P q r s a)
    (qe : q.Lifts e) (rd : r.Lifts d) (sc : s.Lifts c)
    (ha : ∀ x y z, (a x y z).Links (Q.obj (P.prod.obj x y) z) (S.obj x (R.obj y z)))
    (x y i) :
    (e.problemAt d c (j.obj x) (j.obj y) (b.obj i) (P.prod.obj (j.obj x) (j.obj y))
      (a (j.obj x) (j.obj y) (π.ob (b.obj i)))).Connects π := by
  obtain ⟨u,lu,eu⟩ := qe (m₁ x y) i
  obtain ⟨v,lv,ev⟩ := rd y i
  obtain ⟨w,lw,ew⟩ := sc x (g.dest y i)
  obtain ⟨z,eq⟩ := t x y i
  have ix := Cord.links_id (j.obj x)
  have ii := Cord.links_id (b.obj i)
  have cmp := (P.chart x y).links
  refine LiftPair.whisker
    ((e.link ..).seq (ha ..))
    ((c.link ..).seq (ix.twin (d.link ..) S))
    (cmp.twin ii F)
    ((ix.twin (r.link y i) S).seq (s.link x (g.dest y i)))
    ((ix.twin lv H).seq lw) ?_
    (u ≫ₛ b.line z) lu.src rfl ?_
  · have t := S.twin_seq _ _ _ _ (ix.align ix) ((d.link ..).align (r.link y i))
    rw [ix.seq_id] at t
    dsimp only [Projection.problemAt]
    rw [π.route_seq _ _ ((ix.twin lv H).align lw), ew, ← Cord.seq_assoc,
      c.square ix lv, ev, t, Cord.seq_assoc, Cord.seq_assoc, Cord.seq_assoc]
  · dsimp only [Projection.problemAt]
    symm
    have fz : π.route (b.line z) = (b.push π).line z := rfl
    rw [Cord.seq_assoc, ← Cord.seq_assoc, e.square cmp ii,
      π.route_id, Cord.seq_assoc,
      π.route_seq _ (b.line z) lu.tgt, fz, eu, Cord.seq_assoc, eq]
    rfl

end OAI.NumberTheory.Langlands.Fock.Palette
