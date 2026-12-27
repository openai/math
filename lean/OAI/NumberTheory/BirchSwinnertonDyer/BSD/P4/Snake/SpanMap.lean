module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Span

/-!
# Comparing span diagrams

An `Eval.Link` may change the roof and the underlying grid, and
may simultaneously cut down the inner list. Dual for coevaluation.
This gives naturality under adding pole allowances and taking prefixes
(used for strict factors in P6).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {I I' J J' : Finset ι} {i j k : ι} {F : List (Edge ι)}

omit [LinearOrder ι] in
lemma Outside.extend (d : Disjoint I J) (a : Outside I F) (b : Outside J F)
    (hi : i ∈ J) (j : ι) : Outside I ((i,j) :: F) where
  forest := forest_cons.mpr ⟨fun e he eq => b.avoids e he (eq.symm ▸ hi), a.forest⟩
  avoids := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Finset.disjoint_right.mp d hi
    · exact a.avoids e he

namespace Eval

variable {G : PGrid S C I J} {G' : PGrid S C I' J} {W W' : NegSys S C J}

/-- Mixed comparison. -/
structure Link (F : List (Edge ι)) (E : Eval G W) (E' : Eval G' W') where
  sub : I' ⊆ I
  outIn : Outside I' F
  out : Outside J F
  base : NegSys.Hom F G.base G'.base
  roof : NegSys.Hom F W W'
  arm {i x : ι} (hi : i ∈ J) (hx : x ∈ I')
    (R) (r : S.Covers R F) (e : S.Covers R [(x,i)]) :
    (base.v hi).ar R r ≫ ((E'.cap hi).req.arm hx).ar R e =
    ((E.cap hi).req.arm (sub hx)).ar R e ≫ (roof.v hi).ar R r

namespace Link

attribute [reassoc] arm

variable {E : Eval G W} {E' : Eval G' W'} (l : Link F E E') {R : List (Edge ι)}

def v (hi : i ∈ J) : On F (E.pair.v hi) (E'.pair.v hi) :=
  (E'.atRow hi).lift l.outIn
    ((l.base.v hi).pre (E.atRow hi).short)
    ((l.roof.v hi).pre (E.atRow hi).top) (by
      intro x hx R r e
      rw [On.pre_ar, On.pre_ar]
      rw [Category.assoc, l.arm, PPair.leg_assoc])

@[reassoc]
lemma v_short (hi : i ∈ J) (r : S.Covers R F) :
    (l.v hi).ar R r ≫ (E'.atRow hi).short.ar R .nil =
    (E.atRow hi).short.ar R .nil ≫ (l.base.v hi).ar R r :=
  (E'.atRow hi).lift_short _ _ _ _ r

@[reassoc]
lemma v_top (hi : i ∈ J) (r : S.Covers R F) :
    (l.v hi).ar R r ≫ (E'.atRow hi).top.ar R .nil =
    (E.atRow hi).top.ar R .nil ≫ (l.roof.v hi).ar R r :=
  (E'.atRow hi).lift_top _ _ _ _ r

/-- Comparison of pair systems. -/
abbrev pair : NegSys.Hom F E.pair E'.pair where
  v := l.v
  sq hi hj lt _ r e := by
    apply On.square (e.cons r) .tail .head .head .tail
    apply (E'.atRow hi).ext (Outside.extend G'.disj l.outIn l.out hi _)
    · rw [Category.assoc, Category.assoc, E'.transport_short, l.v_short_assoc, l.v_short,
        E.transport_short_assoc, l.base.sq]

    · rw [Category.assoc, Category.assoc, E'.transport_top, l.v_top_assoc, l.v_top,
        E.transport_top_assoc, l.roof.sq]

/-- Square on the backward leg. -/
@[reassoc]
lemma back (r : S.Covers R F) :
    (l.pair.map l.out).ar R r ≫ E'.back.ar R .nil =
      E.back.ar R .nil ≫ (l.base.map l.out).ar R r := by
  apply On.square r .refl .nil .nil .refl
  apply E.pair.ext l.out
  intro i hi
  unfold Eval.back
  simp only [NegSys.Hom.map_leg, NegSys.Hom.map_leg_assoc]
  rw [l.v_short_assoc]

/-- Square on the forward leg, for compatible maps out of (or into) roof systems. -/
@[reassoc]
lemma emit {Y Y' : Bundle S C}
    {a : ∀ ⦃i⦄ (hi : i ∈ J), On [] (W.v hi) Y}
    {b : ∀ ⦃i⦄ (hi : i ∈ J), On [] (W'.v hi) Y'}
    {h : W.Fits a} {k : W'.Fits b}
    (u : On F Y Y')
    (sq : ∀ ⦃i⦄ (hi : i ∈ J),
      (l.roof.v hi).ar F .refl ≫ (b hi).ar F .nil = (a hi).ar F .nil ≫ u.ar F .refl)
    (r : S.Covers R F) :
    (l.pair.map l.out).ar R r ≫ (E'.emit b k).ar R .nil =
      (E.emit a h).ar R .nil ≫ u.ar R r := by
  apply On.square r .refl .nil .nil .refl
  apply E.pair.ext l.out
  intro i hi
  rw [l.pair.map_leg_assoc, E'.emit_leg, E.emit_leg_assoc, l.v_top_assoc, sq]

end Link

/-- Stage comparison from a comparison of roofs, changing inner prefix. -/
abbrev stage {s : I' ⊆ I} (E : Eval G W) (E' : Eval (G.sub s) W')
    (f : NegSys.Hom [] W W')
    (sq : ∀ ⦃i x⦄ (hi : i ∈ J) (hx : x ∈ I') F (e : S.Covers F [(x,i)]),
      ((E.cap hi).t (s hx)).ar F e ≫ (f.v hi).ar F .nil = ((E'.cap hi).t hx).ar F e) :
    Link [] E E' where
  sub := s
  outIn := .nil
  out := .nil
  base := G.res s
  roof := f
  arm hi hx F _ e := by
    rw [PosSys.Cap.arm, PosSys.Cap.arm, On.pre_ar, On.pre_ar]
    rw [Category.assoc, sq, (G.row hi).res_leg_assoc s hx]

end Eval

namespace Coeval

variable {G : NGrid S C I J} {G' : NGrid S C I' J} {W W' : PosSys S C J}

/-- Mixed comparison. -/
structure Link (F : List (Edge ι)) (E' : Coeval G' W') (E : Coeval G W) where
  sub : I' ⊆ I
  outIn : Outside I' F
  out : Outside J F
  base : PosSys.Hom F G'.base G.base
  roof : PosSys.Hom F W' W
  arm {i x : ι} (hi : i ∈ J) (hx : x ∈ I')
    (R) (r : S.Covers R F) (e : S.Covers R [(x,i)]) :
    ((E'.cap hi).req.arm hx).ar R e ≫ (base.v hi).ar R r =
    (roof.v hi).ar R r ≫ ((E.cap hi).req.arm (sub hx)).ar R e

namespace Link

attribute [reassoc] arm

variable {E : Coeval G W} {E' : Coeval G' W'} (l : Link F E' E) {R : List (Edge ι)}

def v (hi : i ∈ J) : On F (E'.pair.v hi) (E.pair.v hi) :=
  (E'.atRow hi).desc l.outIn
    ((l.base.v hi).post (E.atRow hi).short)
    ((l.roof.v hi).post (E.atRow hi).top) (by
      intro x hx R r e
      rw [On.post_ar, On.post_ar]
      rw [l.arm_assoc, NPair.leg])

@[reassoc]
lemma v_short (hi : i ∈ J) (r : S.Covers R F) :
    (E'.atRow hi).short.ar R .nil ≫ (l.v hi).ar R r =
    (l.base.v hi).ar R r ≫ (E.atRow hi).short.ar R .nil :=
  (E'.atRow hi).desc_short _ _ _ _ r

@[reassoc]
lemma v_top (hi : i ∈ J) (r : S.Covers R F) :
    (E'.atRow hi).top.ar R .nil ≫ (l.v hi).ar R r =
    (l.roof.v hi).ar R r ≫ (E.atRow hi).top.ar R .nil :=
  (E'.atRow hi).desc_top _ _ _ _ r

/-- Comparison of pair systems. -/
abbrev pair : PosSys.Hom F E'.pair E.pair where
  v := l.v
  sq hi hj lt _ r e := by
    symm
    apply On.square (e.cons r) .head .tail .tail .head
    apply (E'.atRow hi).ext (Outside.extend G'.disj l.outIn l.out hi _)
    · rw [E'.transport_short_assoc, l.v_short, l.v_short_assoc,
        E.transport_short, l.base.sq_assoc]

    · rw [E'.transport_top_assoc, l.v_top, l.v_top_assoc,
        E.transport_top, l.roof.sq_assoc]

/-- Square on the backward leg. -/
@[reassoc]
lemma back (r : S.Covers R F) :
    E'.back.ar R .nil ≫ (l.pair.map l.out).ar R r =
      (l.base.map l.out).ar R r ≫ E.back.ar R .nil := by
  apply On.square r .nil .refl .refl .nil
  apply E.pair.ext l.out
  intro i hi
  unfold Coeval.back
  simp only [PosSys.Hom.map_leg, PosSys.Hom.map_leg_assoc, Category.assoc]
  rw [l.v_short]

/-- Square on the forward leg, for compatible maps out of (or into) roof systems. -/
@[reassoc]
lemma emit {Y Y' : Bundle S C}
    {a : ∀ ⦃i⦄ (hi : i ∈ J), On [] Y (W.v hi)}
    {b : ∀ ⦃i⦄ (hi : i ∈ J), On [] Y' (W'.v hi)}
    {h : W.Fits a} {k : W'.Fits b}
    (u : On F Y' Y)
    (sq : ∀ ⦃i⦄ (hi : i ∈ J),
      (b hi).ar F .nil ≫ (l.roof.v hi).ar F .refl = u.ar F .refl ≫ (a hi).ar F .nil)
    (r : S.Covers R F) :
    (E'.emit b k).ar R .nil ≫ (l.pair.map l.out).ar R r =
      u.ar R r ≫ (E.emit a h).ar R .nil := by
  apply On.square r .nil .refl .refl .nil
  apply E.pair.ext l.out
  intro i hi
  rw [Category.assoc, l.pair.map_leg, E'.emit_leg_assoc, Category.assoc, E.emit_leg, l.v_top,
    ← Category.assoc, sq, Category.assoc]

end Link

/-- Stage comparison from a comparison of roofs, changing inner prefix. -/
abbrev stage {s : I' ⊆ I} (E' : Coeval (G.sub s) W') (E : Coeval G W)
    (f : PosSys.Hom [] W' W)
    (sq : ∀ ⦃i x⦄ (hi : i ∈ J) (hx : x ∈ I') F (e : S.Covers F [(x,i)]),
      (f.v hi).ar F .nil ≫ ((E.cap hi).t (s hx)).ar F e = ((E'.cap hi).t hx).ar F e) :
    Link [] E' E where
  sub := s
  outIn := .nil
  out := .nil
  base := G.res s
  roof := f
  arm hi hx F _ e := by
    rw [NegSys.Cap.arm, NegSys.Cap.arm, On.post_ar, On.post_ar]
    rw [Category.assoc, (G.row hi).res_leg s hx]
    rw [← Category.assoc, sq]

end Coeval

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
