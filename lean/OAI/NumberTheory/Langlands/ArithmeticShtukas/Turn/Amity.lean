module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Friendly
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Sheet
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Turn.Cellar

/-!
# Leases for an activated packet

Transport Voucher along the comparison witnessing realization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Turn

open _root_.CategoryTheory DG LatticeModifications PIT Shuttle Supply Emission Cache

private lemma packet_compare {M : Type} {A D T : DGCat.{0}} {G : Graph}
    {a : Nick M A T} {b : Nick M D T}
    {x : G.Rep A.Obj} {y : G.Rep D.Obj}
    {j : Enh A D} (e : x.post j.h ≅ y) (r : b.pre j ≅ a) :
    ∃ i : ∀ v, b.eval (y.obj v) ≅ a.eval (x.obj v),
      ∀ v w (g : G.edge v w),
        b.src.h.map (y.map g) ≫ (i w).hom.src =
          (i v).hom.src ≫ a.src.h.map (x.map g) := by
  let p : Discrete Unit ⥤ T.Obj ⥤ T.Obj := (Functor.const _).obj (𝟭 _)
  have h : (b.sheet y p).Equal (a.sheet x p) := by
    refine (b.sheet_rep p e.symm).trans ?_
    rw [← Nick.sheet_pre]
    exact Nick.sheet_iso _ _ r
  obtain ⟨i⟩ := h
  exact ⟨fun v => i.iso v ⟨()⟩, fun _ _ g => i.wire g _⟩

private lemma chain_post {A B C : Type} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    {G : Graph} (x : G.Rep A) (f : A ⥤ B) (g : B ⥤ C) :
    (x.post f).post g = x.post (f ⋙ g) := rfl

set_option backward.isDefEq.lazyProjDelta false in
private lemma packet_raw {M I : Type} {N : Machine I} {H : Hedge N} {v : Viewer N}
    {D T : DGCat.{0}}
    {a : Nick M (cpx (Raw H v)) T} {b : Nick M D T}
    {y : H.grove.graph.Rep D.Obj} {j : Enh (cpx (Raw H v)) D}
    (e : ReadsRaw y j) (r : Nonempty (b.pre j ≅ a)) :
    ∃ i : ∀ x : Raw H v, b.eval (y.obj (index x)) ≅ a.eval ((cpx.ι _).obj x),
      ∀ x z g, b.src.h.map (@y.map (index x) (index z) g) ≫ (i z).hom.src =
        (i x).hom.src ≫ a.src.h.map ((cpx.ι _).map (catchEdge x z g)) := by
  obtain ⟨i,k⟩ := packet_compare (x := (caught H v).post (cpx.ι _)) (y := y)
    (by rw [chain_post]; exact e.some) r.some
  exact ⟨fun x => i (index x), fun x z => k (index x) (index z)⟩

section
set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
variable {t : Trolley h M} {p : h.tX.Packet}

omit [Serre.Available] in
private lemma chain {A D : Type} [Category.{0} A] [Category.{0} D]
    {f : A ⥤ D} {x y z : A} (u : x ⟶ y) {w : y ⟶ z} {p : D}
    {r : f.obj y ⟶ p} {v : f.obj z ⟶ p}
    (e : r = f.map w ≫ v) :
    f.map u ≫ r = f.map (u ≫ w) ≫ v := by
  rw [e, Functor.map_comp, Category.assoc]

private def transferY {r r' : Row M h.Y.Obj} (i : r' ≅ r) {v : h.seed}
    (l : t.LeaseY v p r) :
    t.LeaseY v p r' where
  here := l.here
  iso := Row.srcIso i ≪≫ l.iso
  earns q hq := by
    obtain ⟨g,k⟩ := l.earns q hq
    refine ⟨g,fun D d e => ?_⟩
    obtain ⟨j,g'⟩ := k D d e
    have eq := chain (f := Stand.see h.ey U G m D q) (w := l.iso.hom) i.hom.src g'
    exact ⟨Row.mapIso i _ ≪≫ j, eq⟩

variable {a : h.Hull M} {b : Rack M h.X h.Y h.tX h.tY}

omit [GeneralizedBooleanAlgebra M] in
private lemma peg (u : h.Fit t a b) :
    Nonempty ((b.SAt p).pre h.j ≅ a.SAt p) := by
  unfold Rack.SAt
  rw [Nick.pre_post]
  exact ⟨Nick.postIso u.S.some _⟩

omit [GeneralizedBooleanAlgebra M] in
private lemma cross_id {v w : h.seed} (e : h.Edge v w) :
    a.cross e (𝟙 p) = (a.SAt p).src.h.map (h.runEdge e) := by
  unfold Perch.Hull.cross
  rw [h.tX.gen.map_id, (a.S.src.ob _).h.map_id]
  exact Category.comp_id _

private lemma amity' {n : Nick M h.X h.Y} (v : t.Voucher a)
    (i : ∀ c : h.seed, n.eval (h.Xgen c) ≅ (a.SAt p).eval (h.run.obj c))
    (k : ∀ c d (e : h.Edge c d),
      n.src.h.map (h.Xmove e) ≫ (i d).hom.src =
        (i c).hom.src ≫ (a.SAt p).src.h.map (h.runEdge e)) :
    Nonempty (t.Friendly n p) := by
  refine ⟨⟨fun a ha => transferY (i a) (v.Y a p ha),?_⟩⟩
  intro c d hc hd e
  obtain ⟨r,l,g⟩ := v.moveY hc hd e (.id _)
  rw [Program.arrow_id, cross_id] at g
  have eq := Cellar.splice (k c d e) g
  exact ⟨r,l,eq⟩

lemma amity (u : h.Fit t a b) (v : t.Voucher a)
    (read : ReadsRaw (Stand.posGen h.ex U F m) h.j)
    (p : h.tX.Packet) :
    Nonempty (t.Friendly (b.SAt p) p) := by
  obtain ⟨i,k⟩ := packet_raw read (peg (p := p) u)
  exact amity' v i k

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Turn
