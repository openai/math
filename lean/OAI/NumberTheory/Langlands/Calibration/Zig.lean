module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cell.Relation
public import OAI.NumberTheory.Langlands.Calibration.Defs
public import OAI.NumberTheory.Langlands.Format
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# The zigzag differential

Pairs describing a cone boundary cell are a zigzag across the natural
transformation and the two connecting maps. Ordinary triangle axioms
for the source suffice. All chases here use the faithful exact
coordinates of `Abel`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open scoped Ac
open LatticeModifications.Lifting

structure Zig (C : TriCat.{0}) (D : Ac.{0}) [Abel D] where
  F : AF C.ac D
  G : AF C.ac D
  hf : F.Cohom
  hg : G.Cohom
  t : AT F G
  K : AF C.ac D
  Q : AF C.ac D
  i : AT K F
  p : AT G Q
  mono (X) : (i.app X).Monic
  epi (X) : (p.app X).Epic
  left (X) : ExactA (i.app X) (t.app X)
  right (X) : ExactA (t.app X) (p.app X)

namespace Zig

variable {C : TriCat.{0}} {D : Ac.{0}} [Abel D]
variable (z : Zig C D) {X Y Z W : C.ac}

def Rel (g : Mor X Y) (h : Mor Y Z) (x : El (z.K Z)) (y : El (z.Q X)) : Prop :=
  ∃ (a : El (z.F Y)) (b : El (z.G X)),
    z.t.app Y a = z.G.map g b ∧ z.F.map h a = z.i.app Z x ∧ z.p.app X b = y

variable {g : Mor X Y} {h : Mor Y Z}

private lemma ef (t : C.tri g.untri h.untri) : ExactA (z.F.map g) (z.F.map h) := z.hf t
private lemma eg (t : C.tri g.untri h.untri) : ExactA (z.G.map g) (z.G.map h) := z.hg t

private lemma nat {F G : AF C.ac D} (t : AT F G) (g : Mor X Y) (x : El (F X)) :
    t.app Y (F.map g x) = G.map g (t.app X x) := by
  rw [← Mor.seq_apply, t.natural, Mor.seq_apply]

lemma lands (t : C.tri g.untri h.untri) {a b} (r : z.t.app Y a = z.G.map g b) :
    z.F.map h a ∈ (z.i.app Z).range := by
  apply (z.left _ _).mp
  rw [nat, r, (z.eg t).apply_eq_zero]

lemma range_iff (t : C.tri g.untri h.untri) (y) :
    (∃ x, z.Rel g h x y) ↔ z.Q.map g y = 0 := by
  constructor
  · rintro ⟨_, _, _, r, _, rfl⟩
    rw [← nat, ← r, (z.right _).apply_eq_zero]
  · intro e
    obtain ⟨b, rfl⟩ := z.epi _ y
    rw [← nat] at e
    obtain ⟨a, r⟩ := (z.right _ _).mp e
    obtain ⟨x, hx⟩ := z.lands t r
    exact ⟨x, a, b, r, hx.symm, rfl⟩

lemma ker_iff (t : C.tri g.untri h.untri) (x) :
    z.Rel g h x 0 ↔ x ∈ (z.K.map h).range := by
  constructor

  · rintro ⟨a, b, r, i, p⟩
    obtain ⟨c, rfl⟩ := (z.right _ _).mp p
    have step : z.t.app Y (a - z.F.map g c) = 0 := by rw [Mor.map_sub, nat, r, sub_self]
    obtain ⟨d, hd⟩ := (z.left _ _).mp step
    refine ⟨d, z.mono _ ?_⟩
    rw [nat, hd, Mor.map_sub, (z.ef t).apply_eq_zero, sub_zero, i]
  · rintro ⟨c, rfl⟩
    exact ⟨z.i.app _ c, 0, by rw [(z.left _).apply_eq_zero, Mor.map_zero],
      (nat ..).symm, Mor.map_zero _⟩

lemma dom_iff (t : C.tri g.untri h.untri) {k : Mor Z W}
    (u : C.tri h.untri k.untri) (x) :
    (∃ y, z.Rel g h x y) ↔ z.K.map k x = 0 := by
  constructor
  · rintro ⟨_, _, _, _, i, _⟩
    apply z.mono W
    rw [nat, ← i, (z.ef u).apply_eq_zero, Mor.map_zero]
  · intro e
    have s : z.F.map k (z.i.app Z x) = 0 := by rw [← nat, e, Mor.map_zero]
    obtain ⟨a, i⟩ := (z.ef u _).mp s
    have r : z.G.map h (z.t.app _ a) = 0 := by rw [← nat, i, (z.left _).apply_eq_zero]
    obtain ⟨b, hb⟩ := (z.eg t _).mp r
    exact ⟨_, a, b, hb.symm, i, rfl⟩

lemma indet_iff (t : C.tri g.untri h.untri) {f : Mor W X}
    (u : C.tri f.untri g.untri) (y) :
    z.Rel g h 0 y ↔ y ∈ (z.Q.map f).range := by
  constructor
  · rintro ⟨a, b, r, i, rfl⟩
    rw [Mor.map_zero] at i
    obtain ⟨c, rfl⟩ := (z.ef t _).mp i
    have step : z.G.map g (b - z.t.app _ c) = 0 := by rw [Mor.map_sub, ← nat, r, sub_self]
    obtain ⟨d, hd⟩ := (z.eg u _).mp step
    exact ⟨z.p.app _ d, by rw [← nat, hd, Mor.map_sub, (z.right _).apply_eq_zero, sub_zero]⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨d, rfl⟩ := z.epi _ c
    exact ⟨0, z.G.map f d, by rw [(z.eg u).apply_eq_zero, Mor.map_zero], by simp, nat ..⟩

lemma rel_map {X' Y' Z' : C.ac} {g' : Mor X' Y'} {h' : Mor Y' Z'}
    {x y} (r : z.Rel g h x y)
    (u : Mor X X') (v : Mor Y Y') (w : Mor Z Z')
    (left : g ≫ₐ v = u ≫ₐ g') (right : h ≫ₐ w = v ≫ₐ h') :
    z.Rel g' h' (z.K.map w x) (z.Q.map u y) := by
  obtain ⟨a,b,r,i,rfl⟩ := r
  refine ⟨z.F.map v a, z.G.map u b, ?_, ?_, nat ..⟩

  · rw [nat, r, ← Mor.seq_apply, ← z.G.map_seq, left, z.G.map_seq, Mor.seq_apply]
  · rw [← Mor.seq_apply, ← z.F.map_seq, ← right, z.F.map_seq, Mor.seq_apply, i, nat]

lemma span (t : C.tri g.untri h.untri) :
    ∃ (P : D) (a : Mor P (z.F Y)) (b : Mor P (z.G X))
      (l : Mor P (z.K Z)) (r : Mor P (z.Q X)),
      a ≫ₐ z.t.app Y = b ≫ₐ z.G.map g ∧
      a ≫ₐ z.F.map h = l ≫ₐ z.i.app Z ∧ b ≫ₐ z.p.app X = r ∧
      ∀ x y, z.Rel g h x y ↔ ∃ u, l u = x ∧ r u = y := by
  let f := bip.desc (z.t.app Y) (-z.G.map g)
  let a := f.ker.incl ≫ₐ bip.fst
  let b := f.ker.incl ≫ₐ bip.snd
  have eq (u) : z.t.app Y (a u) = z.G.map g (b u) := by
    simpa [a, b, f, ← sub_eq_add_neg, sub_eq_zero] using f.exact_ker.apply_eq_zero u
  have le : (a ≫ₐ z.F.map h).range ≤ (z.i.app Z).range := by
    rintro _ ⟨u, rfl⟩
    rw [Mor.seq_apply]
    exact z.lands t (eq u)
  obtain ⟨l, s⟩ := (z.mono _).exists_lift _ le
  refine ⟨_, a, b, l, _, Mor.ext fun u => by simp only [Mor.seq_apply, eq], s.symm, rfl, ?_⟩

  intro x y
  constructor
  · rintro ⟨v,w,r,i,rfl⟩
    have mem : bip.pair v w ∈ f.ker := by simp [f, r]
    obtain ⟨u, e⟩ := Sb.mem_iff.mp mem
    refine ⟨u, z.mono _ ?_, by simp [b, e]⟩
    rw [← Mor.seq_apply, s]
    simp [a, e, i]
  · rintro ⟨u, rfl, rfl⟩
    refine ⟨_, _, eq u, ?_, (Mor.seq_apply ..).symm⟩
    rw [← Mor.seq_apply, ← s, Mor.seq_apply]

section
variable (s : TriShift C) {f : Mor W X}

lemma exists_full (f : Mor W X) : ∃ (Y : C.ac) (g : Mor X Y) (h : Mor Y _), s.full f g h := by
  obtain ⟨_, g, t⟩ := C.cone f.untri
  obtain ⟨_, e⟩ := s.extend f (C.packMor g) t
  exact ⟨_, _, _, e⟩

private lemma rel_full {h : Mor Y (s.shift W)} (t : s.full f g h)
    {W' X' Y'} {f' : Mor W' X'} {g'} {h' : Mor Y' (s.shift W')}
    (t' : s.full f' g' h') (w : Mor W W') (u : Mor X X')
    (e : f ≫ₐ u = w ≫ₐ f') {x y} (r : z.Rel g h x y) :
    z.Rel g' h' (z.K.map (s.shift.map w) x) (z.Q.map u y) := by
  obtain ⟨v, p, q⟩ := s.complete w u t t' e
  exact z.rel_map r u v _ p q

private lemma rel_indep {h : Mor Y (s.shift W)} (t : s.full f g h)
    {Y' g'} {h' : Mor Y' (s.shift W)} (t' : s.full f g' h')
    {x y} (r : z.Rel g h x y) :
    z.Rel g' h' x y := by
  simpa using z.rel_full s t t' (aid _) (aid _) (by simp) r

theorem differential_exists :
    ∃ d : Differential (s.shift.seq z.K) z.Q,
      ∀ {W X Y} {f : Mor W X} {g : Mor X Y} {h}, s.full f g h →
        ∀ x y, (d.app f).Rel x y ↔ z.Rel g h x y := by

  have cell {W X : C.ac} (f : Mor W X) :
      ∃ c : Cell ((s.shift.seq z.K).map f) (z.Q.map f),
        ∀ {Y} {g : Mor X Y} {h}, s.full f g h → ∀ x y, c.Rel x y ↔ z.Rel g h x y := by
    obtain ⟨_,g,h,t⟩ := exists_full s f
    have r := s.tri (s.rot t)
    obtain ⟨_,_,_,l,k,_,_,_,span⟩ := z.span r
    have dom (x) : (∃ y, z.Rel g h x y) ↔ (s.shift.seq z.K).map f x = 0 := by
      rw [z.dom_iff r (s.tri (s.rot (s.rot t))), z.K.map_neg, Mor.neg_apply, neg_eq_zero]
      rfl
    obtain ⟨c, e⟩ := Cell.of_relation (z.Rel g h) l k span dom (z.indet_iff r (s.tri t))
    refine ⟨c, fun t' x y => (e x y).trans ?_⟩
    exact ⟨z.rel_indep s t t', z.rel_indep s t' t⟩
  choose c e using @cell
  refine ⟨⟨c, ?_⟩, fun {W X Y f} => e f⟩
  intro _ _ _ _ f f' u v sq P x y r
  obtain ⟨_,_,_,t⟩ := exists_full s f
  obtain ⟨_,_,_,t'⟩ := exists_full s f'
  rw [Cell.spec_iff] at r ⊢
  intro b
  rw [Mor.seq_apply, Mor.seq_apply, e _ t']
  exact z.rel_full s t t' u v sq ((e _ t _ _).mp (r b))

def diff : Differential (s.shift.seq z.K) z.Q :=
  (z.differential_exists s).choose

theorem diff_rel {h : Mor Y (s.shift W)} (t : s.full f g h) (x y) :
    ((z.diff s).app f).Rel x y ↔ z.Rel g h x y :=
  (z.differential_exists s).choose_spec t x y

variable [Measured D]

theorem rank_add (t : C.tri f.untri g.untri) :
    (z.diff s).rank f + (z.diff s).rank g =
      len D ((s.shift.seq z.K) X) + len D (z.Q X) := by
  obtain ⟨h,t⟩ := s.extend f g t
  have r := ((z.diff s).app f).right_rank (z.Q.map g) (by
    intro y
    simp only [z.diff_rel s t]
    exact z.range_iff (s.tri (s.rot t)) y)
  have l := ((z.diff s).app g).left_rank ((s.shift.seq z.K).map f) (by
    intro x
    rw [z.diff_rel s (s.rot t), z.ker_iff (s.tri (s.rot (s.rot t))),
      z.K.map_neg, Mor.range_neg]
    rfl)
  unfold Differential.rank
  linarith

end

end Zig
end OAI.NumberTheory.Langlands.Calibration
