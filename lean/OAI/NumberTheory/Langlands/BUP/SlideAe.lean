module

public import OAI.NumberTheory.Langlands.BUPSlide
public import OAI.NumberTheory.Langlands.Calibration.Defs
public import OAI.NumberTheory.Langlands.BUP.Eventually

/-!
# Eventual isomorphy suffices at a thin BUP
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BUP
open _root_.CategoryTheory DG Filter Calibration
open scoped Ac
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} [Stable K.pre]
  (v : K.Valid) (t : K.Thin)
include v t

lemma Valid.isIso_qAF {x y : K.pre.triCat.ac} (u : Mor x y)
    (h : ∀ᶠ i in U.f, ((K.evalAF i).map u).IsIso) :
    (K.qAF.map u).IsIso :=
  (v.iso_of_eventual t u (h.mono fun _ a => ⟨a⟩)).1

lemma Valid.iso_qAF {x y : K.pre.triCat.ac}
    (h : ∀ᶠ i in U.f, Nonempty (IsoA (K.evalAF i x) (K.evalAF i y))) :
    Nonempty (IsoA (K.qAF x) (K.qAF y)) := by
  classical
  obtain ⟨f,e⟩ := K.eval_surj (X := x) (Y := y)
    fun _ => if k : Nonempty (IsoA _ _) then k.some.hom else 0
  have i : (K.qAF.map f).IsIso :=
    v.isIso_qAF t f (h.mono fun j k => by rw [e,dite_eq_left k]; exact IsoA.hom_isIso _)
  exact ⟨i.iso⟩

lemma Valid.likeAe {A D : Ac.{0}} {r s : BiAF D A K.pre.triCat.ac}
    (h : ∀ᶠ i in U.f, (r.post (K.evalAF i)).Like (s.post (K.evalAF i))) :
    (r.post K.qAF).Like (s.post K.qAF) := by
  classical
  choose m e using fun x a => K.eval_surj (X := r x a) (Y := s x a)
    fun i => if k : (r.post (K.evalAF i)).Like (s.post (K.evalAF i))
      then (k.some.app x a).hom else 0
  have iso x a : (K.qAF.map (m x a)).IsIso :=
    v.isIso_qAF t _ (h.mono fun _ k => by rw [e,dite_eq_left k]; exact IsoA.hom_isIso _)
  refine ⟨⟨fun x a => (iso x a).iso, ?_⟩⟩
  intro x y a b f g
  have w : r.map f g ≫ₐ m y b = m x a ≫ₐ s.map f g := by
    apply K.eval_ext
    intro i
    rw [AF.map_seq,AF.map_seq,e,e]
    split_ifs with k
    · exact k.some.natural f g
    · rw [Mor.zero_seq,Mor.seq_zero]
  exact (K.qAF.map_seq _ _).symm.trans ((congrArg K.qAF.map w).trans (K.qAF.map_seq _ _))

variable {A : Ac.{0}} [Tensor A] {s : ∀ i, ActionA (C i).triCat.ac A}
    {r : ActionA K.cat.triCat.ac A} (p : K.SeriesMove s r)
include p

lemma SeriesMove.uniform [Abel A] [Measured A] (h : ∀ᶠ i in U.f, Uniform (s i)) :
    Uniform r := by
  intro X a b e
  obtain ⟨x,⟨u⟩⟩ := (K.q_rafter v).ess X
  have w : Nonempty (IsoA (K.qAF (p.pre x a)) (K.qAF (p.pre x b))) := v.iso_qAF t
    (h.mono fun i k =>
      (k ((K.evalAF i) x) a b e).map fun z => ((p.eval i).some.app x a).symm.trans
        (z.trans ((p.eval i).some.app x b)))
  let c (a) := ((r.right a).iso u.symm).trans (p.quot.some.app x a)
  exact w.map fun z => (c a).trans (z.trans (c b).symm)

lemma SeriesMove.execAe {X : DGCat.{0}} [Stable X] {a : ActionA X.triCat.ac A}
    {f : ∀ i, X ⟶ C i} {g : X ⟶ K.cat}
    (e : K.Exec f g) (h : ∀ᶠ i in U.f, a.DSlide (s i) (f i)) : a.DSlide r g := by
  obtain ⟨g,d,rfl⟩ := e
  apply (ActionA.DSlide.over_seq (.basic g.rep) (.basic K.q) (DMap.mk_rep g) rfl).mpr
  let k := acFunctor g.rep.h
  refine (p.quot.like.pre k (AF.id A)).trans
    (v.likeAe (r := p.pre.pre k (AF.id A)) (s := a.post k) t ?_)
  filter_upwards [h] with i w
  rw [← d] at w
  exact ((ActionA.DSlide.over_seq (.basic g.rep) (K.pit i)
    (DMap.mk_rep g) rfl).mp w).post_test (p.eval i)

lemma SeriesMove.viaAe {J : Type} {V : UFrame J} {D : J → DGCat.{0}}
    [∀ j, Stable (D j)] {L : BUP V D} [Stable L.pre]
    {u : ∀ j, ActionA (D j).triCat.ac A} {b : ActionA L.cat.triCat.ac A}
    (w : L.Valid) (q : L.SeriesMove u b)
    {m : I → J} {f : ∀ i, D (m i) ⟶ C i} {g : L.cat ⟶ K.cat}
    (e : L.Via K m f g) (h : ∀ᶠ i in U.f, (u (m i)).DSlide (s i) (f i)) : b.DSlide r g :=
  q.descend w (p.execAe v t e (h.mono fun _ => (q.small _).trans))
end OAI.NumberTheory.Langlands.BUP
