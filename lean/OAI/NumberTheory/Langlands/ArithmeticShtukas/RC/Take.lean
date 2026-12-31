module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.PairThread
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Cue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Socket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Fit
import OAI.CategoryTheory.Langlands.BoxAc.LawBox
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Complete Looms

Between complete targets we can always take a complete Loom. Then a
Card has mates just from edges on pure tensors in that Loom.
-/

open OAI.CategoryTheory.Langlands

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

namespace Loom
open Law

variable {C A D E : Ac.{0}} [Abel D] [Measured D] [Abel E] [Measured E]

structure Lace (L : Loom D E) (F : BiAF C A D) (G : BiAF C A E) where
  t (x : C) (y : A) : L.Tag (F x y) (G x y)
  map {x x' : C} {y y' : A} (f : Mor x x') (g : Mor y y') :
    Edge (t x y) (t x' y') (F.map f g) (G.map f g)

variable {F : BiAF C A D} {G : BiAF C A E}

theorem lace [RankGenerationAPI] [LengthComplete E] [LengthComplete D]
    (h : observeBi F = observeBi G) :
    ∃ L : Loom D E, LengthComplete L.mid ∧ Nonempty (L.Lace F G) := by
  let f := BoxAc.lift F
  let g := BoxAc.lift G
  have h : RankMatch f g := (BoxAc.observe_eq_iff ..).mp h
  obtain ⟨M,_,_,cm,j,p,r,sc,⟨i⟩⟩ := RankGenerationAPI.factor f
  have k : ∀ ⦃X Y⦄ (a : Mor X Y), (len E).rk (g.map a) = (len M).rk (j.map a) := by
    intro X Y a
    rw [← h, ← (len D).rk_epic_seq (i.app X).hom_epic, ← i.natural,
        Length.rk_seq_monic _ _ (i.app Y).hom_monic]
    exact sc.rk_eq _

  obtain ⟨q,sq,⟨e⟩⟩ := r.lift_one g k
  let L : Loom D E := {mid := M, fst := p, snd := q, fst_scales := sc, snd_scales := sq}
  let b := BoxAc.box C A
  refine ⟨L,cm,⟨⟨fun x y => ⟨j (b x y),i.app _,e.app _⟩, fun a d => ?_⟩⟩⟩
  exact ⟨j.map (b.map a d),i.natural (b.map a d),e.natural (b.map a d)⟩

variable {L : Loom D E}

namespace Lace
variable (l : L.Lace F G) {x x' : C} {y y' : A}

private def arrow (f : Mor x x') (g : Mor y y') := (l.map f g).choose

private theorem fst (f : Mor x x') (g : Mor y y') :
    L.fst.map (l.arrow f g) ≫ₐ (l.t x' y').fst.hom =
      (l.t x y).fst.hom ≫ₐ F.map f g :=
  (l.map f g).choose_spec.1

private theorem ext {a b : Mor (l.t x y).obj (l.t x' y').obj}
    (h : L.fst.map a ≫ₐ (l.t x' y').fst.hom = L.fst.map b ≫ₐ (l.t x' y').fst.hom) : a = b :=
  L.fst_scales.faithful_one ((l.t x' y').fst.hom_isIso.cancel_right.mp h)


private def lift : BiAF C A L.mid where
  obj x y := (l.t x y).obj
  map := l.arrow
  map_aid _ _ := l.ext (by simp [l.fst])
  map_seq f f' g g' := l.ext (by
    rw [l.fst,BiAF.map_seq,← Mor.seq_assoc,← l.fst, Mor.seq_assoc,
      AF.map_seq, Mor.seq_assoc, l.fst])
  add_map f f' g := l.ext (by simp [Mor.add_seq, Mor.seq_add, l.fst, BiAF.add_map])
  map_add f g g' := l.ext (by simp [Mor.add_seq, Mor.seq_add, l.fst, BiAF.map_add])

private def left : AI ((BoxAc.lift l.lift).seq L.fst) (BoxAc.lift F) :=
  BoxAc.extendIso ⟨fun x y => (l.t x y).fst,l.fst⟩

private def right : AI ((BoxAc.lift l.lift).seq L.snd) (BoxAc.lift G) :=
  BoxAc.extendIso ⟨fun x y => (l.t x y).snd,fun f g => (l.map f g).choose_spec.2⟩

end Lace

variable [LengthComplete L.mid] {N M : Ac.{0}} {p : Pocket N M}
    {B : BiAF p.wires.ac p.J D} {B' : BiAF p.wires.ac p.J E}
    (l : L.Lace B B') {U V : N} {r : p.Card U V}

theorem Lace.mate {f} (h : r.Decodes B f) :
    ∃ g, r.Decodes B' g ∧ Edge (l.t r.src p.h) (l.t r.tgt p.h) f g := by
  obtain ⟨a,ha⟩ := (Recipe.Takes.approx h).lift_mor L.fst_scales l.left

  let g := (l.t r.src p.h).snd.inv ≫ₐ L.snd.map a ≫ₐ (l.t r.tgt p.h).snd.hom
  have hg : L.snd.map a ≫ₐ (l.t r.tgt p.h).snd.hom = (l.t r.src p.h).snd.hom ≫ₐ g :=
    (IsoA.hom_inv_seq _ _).symm
  exact ⟨g, (Recipe.Takes.reflect h L.fst_scales l.left ha).forward L.snd_scales l.right hg,
    a,ha,hg⟩

theorem Lace.edge {f g} (h : r.Decodes B f) (h' : r.Decodes B' g) :
    Edge (l.t r.src p.h) (l.t r.tgt p.h) f g := by
  obtain ⟨_,d,e⟩ := l.mate h
  rwa [Recipe.Takes.unique h' d]

end Loom
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

end
end

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith Law
variable {R : Arith} [R.NeutralTensor]
  {N M I : Ac.{0}} [Tensor N] [Tensor M] [Tensor I]
  {m : TFun N M} {c : Corner R m} {i : TFun N I} {U V : N} {q : Cue c i U V}

variable [Abel M] [Measured M]
  {k : Kit c q.g} {ψ : AF k.p.J R.N}
  {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
  {w : TFun N D} {a : Arm i w} {b : Arm m w}
  {S : Scanner R} {n : ℕ}

@[expose] def Cue.targets (q : Cue c i U V) (a : Arm i w) (b : Arm m w) : Program i U V w where
  act := a.cast
  gate := b.cast q.g

open Loom

abbrev tapeLeft (ψ : AF k.p.J R.N) := ψ.seq R.nObj
abbrev tapeRight (k : Kit c q.g) (b : Arm m w) := k.p.book.incl.seq b.leg.toAF

structure Take (ψ : AF k.p.J R.N) (a : Arm i w) (b : Arm m w)
    (S : Scanner R) (n : ℕ) where
  F : AF R.C D
  scales : b.leg.Scales 1
  L : Loom S.D D
  [complete : LengthComplete L.mid]
  t (X : R.C) (j : k.p.J) :
    L.Tag (S.q n (X ⊗ₒ tapeLeft ψ j)) (F X ⊗ₒ tapeRight k b j)
  bare {X Y : R.C} {j j'} (f : Mor X Y) (g : Mor j j') :
    Edge (t X j) (t Y j')
      ((S.q n).map (f ⊗ₐ (tapeLeft ψ).map g)) (F.map f ⊗ₐ (tapeRight k b).map g)
  u (X : R.C) (j : k.p.J) (v : N) :
    L.Tag (S.q n ((X ⊗ₒ tapeLeft ψ j) ⊗ₒ c.coh v)) ((F X ⊗ₒ tapeRight k b j) ⊗ₒ w v)
  full {X Y : R.C} {j j'} {v v'} (f : Mor X Y) (g : Mor j j') (h : Mor (i v) (i v')) :
    Edge (u X j v) (u Y j' v')
      ((S.q n).map ((f ⊗ₐ (tapeLeft ψ).map g) ⊗ₐ q.coh h))
      ((F.map f ⊗ₐ (tapeRight k b).map g) ⊗ₐ a.cast h)

namespace Take

variable (T : Take ψ a b S n)
    {X Y : R.C} {j j' : k.p.J}

theorem act (X : R.C) (j : k.p.J) {v v'} (h : Mor (i v) (i v')) :
    Edge (T.u X j v) (T.u X j v')
      ((S.q n).map ((X ⊗ₒ tapeLeft ψ j) ◁ₐ q.coh h))
      ((T.F X ⊗ₒ tapeRight k b j) ◁ₐ a.cast h) := by
  simpa using T.full (aid X) (aid j) h

theorem pure (f : Mor X Y) (g : Mor j j') (v : N) :
    Edge (T.u X j v) (T.u Y j' v)
      ((S.q n).map ((f ⊗ₐ (tapeLeft ψ).map g) ▷ₐ c.coh v))
      ((T.F.map f ⊗ₐ (tapeRight k b).map g) ▷ₐ w v) := by
  have h := T.full f g (aid (i v))
  simp only [Cue.coh,Arm.cast_aid, AF.map_aid] at h
  exact h


theorem wire (X : R.C) (g : Mor j j') {v v' : N} (h : Mor v v') :
    Edge (T.u X j v) (T.u X j' v')
      ((S.q n).map ((X ◁ₐ (tapeLeft ψ).map g) ⊗ₐ c.coh.map h))
      ((T.F X ◁ₐ (tapeRight k b).map g) ⊗ₐ w.map h) := by
  have z := T.full (aid X) g (i.map h)
  rw [Cue.coh,Arm.cast_map,AF.map_aid,Arm.cast_map] at z
  exact z

private def gateLace (X : R.C) :
    T.L.Lace
      (((tensorBi R.C).flip.pre (k.p.wires.incl.seq c.coh.toAF)
        ((tapeLeft ψ).seq (tLeft X))).post (S.q n))
      ((tensorBi D).flip.pre (k.p.wires.incl.seq w.toAF)
        ((tapeRight k b).seq (tLeft (T.F X)))) where
  t v j := T.u X j v.1
  map f g := T.wire X g (k.p.wires.incl.map f)

variable [TensorMeasured D] [ModelAPI]

theorem gate (f : Flame k ψ) (X : R.C) :
    Edge (T.u X k.p.h U) (T.u X k.p.h V)
      ((S.q n).map (mount X f.comb.gamma))
      ((T.F X ⊗ₒ tapeRight k b k.p.h) ◁ₐ b.cast q.g) := by
  have g := f.gT.turn
  erw [turn_turn] at g
  have left := fit_flip g X (S.scales n X)

  have right := b.decode (ActionA.regular D) (T.F X)
      (ActionA.regular_isMeasured D) T.scales k.readsG
  have := T.complete
  exact (T.gateLace X).edge left right


end Take

namespace Take

variable (T : Take ψ a b S n)

abbrev frame := T.F.seq (tRight (tapeRight k b k.p.h))

structure Roll (f : Flame k ψ) where
  e (X : R.C) : Mor (T.frame (X ⊗ₒ f.comb.z)) (T.frame (X ⊗ₒ f.comb.n))
  bare (X : R.C) : Edge (T.t _ _) (T.t _ _) ((S.q n).map (fit X f.comb.eps)) (e X)
  full (X : R.C) (v : N) :
    Edge (T.u _ _ v) (T.u _ _ v) ((S.q n).map (fit X f.comb.eps ▷ₐ c.coh v)) (e X ▷ₐ w v)

private def topDir (X : R.C) (k : Kit c q.g) :=
  (k.p.wires.incl.seq c.coh.toAF).seq (tLeft X)

private def rightDir (X : R.C) :=
  (tensorBi D).pre ((topDir X k).seq T.F) (tapeRight k b)

private def epsLace (X : R.C) :
    T.L.Lace
      (((tensorBi R.C).pre (topDir X k) (tapeLeft ψ)).post (S.q n))
      (T.rightDir X) where
  t _ j := T.t _ j
  map f g := T.bare ((topDir X k).map f) g


private def bothLace (X : R.C) (v : N) :
    T.L.Lace
      (((tensorBi R.C).pre (topDir X k) (tapeLeft ψ)).post ((tRight (c.coh v)).seq (S.q n)))
      ((T.rightDir X).post (tRight (w v))) where
  t _ j := T.u _ j v
  map f g := T.pure ((topDir X k).map f) g v

theorem roll [TensorMeasured D] [ModelAPI] (f : Flame k ψ) : Nonempty (T.Roll f) := by
  have := T.complete
  choose e d bare using fun X =>
    (T.epsLace X).mate (fit_decodes f.e.decode X (S.scales n X))
  refine ⟨⟨e,bare,fun X v => ?_⟩⟩
  exact (T.bothLace X v).edge (fit_decodes f.e.decode X (S.scales_both n X (c.coh v)))
    ((d X).post (tRight_scales (w v)))

end Take
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
