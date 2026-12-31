module

public import OAI.CategoryTheory.Langlands.EpiGenerates.CoverNatural

/-! # Projective extensions

For an epi generating family of projectives, any additive functor
on the generators extends to a right exact functor. Thus if exact
pairs are preserved, it extends to an exact functor.
-/

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open Mor
open scoped Ac

variable {A B : Ac} {ι : Sort*} {P : ι → A}

/-- Additive assignment on generators and all arrows among them. -/
public structure GeneratorMap (P : ι → A) (B : Ac) where
  obj : ι → B
  map {i j} : Mor (P i) (P j) → Mor (obj i) (obj j)
  map_aid (i) : map (aid (P i)) = aid _
  map_seq {i j k} (f : Mor (P i) (P j)) (g : Mor (P j) (P k)) :
    map (f ≫ₐ g) = map f ≫ₐ map g
  map_add {i j} (f g : Mor (P i) (P j)) : map (f+g) = map f + map g

namespace GeneratorMap

variable (T : GeneratorMap P B)

public structure Agrees (F : AF A B) where
  iso (i) : IsoA (T.obj i) (F (P i))
  natural ⦃i j⦄ (f : Mor (P i) (P j)) :
    T.map f ≫ₐ (iso j).hom = (iso i).hom ≫ₐ F.map f

public lemma map_zero {i j} : T.map (0 : Mor (P i) (P j)) = 0 :=
  by
    have e := T.map_add (0 : Mor (P i) (P j)) 0
    rw [zero_add] at e
    exact add_right_cancel (e.symm.trans (zero_add _).symm)

variable [Abel A] [Abel B] {X Y Z : A}

@[expose] public def ProjectiveFamily (P : ι → A) : Prop :=
  ∀ ⦃i⦄ ⦃Y Z : A⦄ (f : Mor (P i) Z) ⦃p : Mor Y Z⦄, p.Epic → ∃ g, g ≫ₐ p = f

public lemma ProjectiveFamily.exact
    (h : ProjectiveFamily P) {i} (f : Mor (P i) Y) {a : Mor X Y} {b : Mor Y Z}
    (t : ExactA a b) (z : f ≫ₐ b = 0) : ∃ g, g ≫ₐ a = f := by
  have sub : f.range ≤ a.range.incl.range := by
    rw [Sb.range_incl, t.range]
    exact range_le_ker_iff.mpr z
  obtain ⟨g,hg⟩ := a.range.incl_monic.exists_lift f sub
  obtain ⟨l,hl⟩ := h g a.factor_epic
  refine ⟨l, ?_⟩
  rw [← hl, seq_assoc, factor_incl] at hg
  exact hg

private structure Cell (X : A) where
  obj : B
  eval {i} (p : Mor (P i) X) : Mor (T.obj i) obj
  add ⦃i⦄ (p q : Mor (P i) X) : eval (p + q) = eval p + eval q
  zero (i) : eval (0 : Mor (P i) X) = 0
  nat ⦃i j⦄ (p : Mor (P i) (P j)) (q : Mor (P j) X) :
    T.map p ≫ₐ eval q = eval (p ≫ₐ q)
  presentation : ∃ i j, ∃ (p : Mor (P i) X) (a : Mor (P j) (P i)),
    ExactA a p ∧ p.Epic ∧ ExactA (T.map a) (eval p) ∧ (eval p).Epic

variable (h : EpiGenerates P) (r : ProjectiveFamily P)

include h r in
private lemma cell_exists (X : A) : Nonempty (T.Cell X) := by
  obtain ⟨i,p,hp⟩ := h X
  obtain ⟨j,a,ha⟩ := h.rel p
  let t := (T.map a).range.proj
  have tex : ExactA (T.map a) t := (T.map a).exact_range
  choose g hg using fun k (f : Mor (P k) X) => r f hp
  let e (k) (f : Mor (P k) X) := T.map (g k f) ≫ₐ t
  have compat k {f : Mor (P k) X} (u) (hu : u ≫ₐ p = f) : e k f = T.map u ≫ₐ t := by
    obtain ⟨v,hv⟩ := r.exact (g k f - u) ha (by rw [sub_seq, hg, hu, sub_self])
    unfold e
    rw [← sub_add_cancel (g k f) u, ← hv, T.map_add, T.map_seq, add_seq,
      seq_assoc, tex.seq_eq_zero, seq_zero, zero_add]
  have ep : e i p = t := by simpa [T.map_aid] using compat i _ (aid_seq p)
  refine ⟨⟨_, fun {k} => e k, ?_, ?_, ?_, i,j,p,a,ha,hp,ep ▸ tex,ep ▸ (T.map a).range.proj_epic⟩⟩
  · intro k f l
    rw [compat _ (g k f + g k l) (by rw [add_seq,hg,hg]), T.map_add, add_seq]
  · intro k
    rw [compat _ 0 (by rw [zero_seq]), T.map_zero, zero_seq]
  · intro k l u f
    rw [compat k (u ≫ₐ g l f) (by rw [seq_assoc, hg]), T.map_seq, seq_assoc]

variable {T}

namespace Cell

private lemma ext (S : T.Cell X) {Z : B} {u v : Mor S.obj Z}
    (he : ∀ i (p : Mor (P i) X), S.eval p ≫ₐ u = S.eval p ≫ₐ v) : u = v := by
  obtain ⟨_,_,_,_,_,_,_,ep⟩ := S.presentation
  exact ep.cancel.mp (he _ _)

include r

private lemma desc (S : T.Cell X) {Z : B}
    (e : ∀ i, Mor (P i) X → Mor (T.obj i) Z)
    (natur : ∀ i j (u : Mor (P i) (P j)) (q), T.map u ≫ₐ e j q = e i (u ≫ₐ q))
    (zero : ∀ i, e i 0 = 0) :
    ∃ v, ∀ i (p : Mor (P i) X), S.eval p ≫ₐ v = e i p := by
  obtain ⟨i,_,p,_,a,b,c,d⟩ := S.presentation
  refine ⟨c.desc d (e i p) (by rw [natur, a.seq_eq_zero, zero]), fun j f => ?_⟩
  obtain ⟨u,rfl⟩ := r f b
  rw [← S.nat, seq_assoc, c.seq_desc, natur]

private lemma iso_eval {i} (S : T.Cell (P i)) : (S.eval (aid _)).IsIso := by
  obtain ⟨v,hv⟩ := S.desc r (fun _ => T.map)
    (fun _ _ _ _ => (T.map_seq ..).symm) (fun _ => T.map_zero)
  refine ⟨v, by rw [hv, T.map_aid], S.ext fun k f => ?_⟩
  rw [← seq_assoc, hv, S.nat, seq_aid, seq_aid]

end Cell

namespace Cell
private def Edge (S : T.Cell X) (S' : T.Cell Y)
    (f : Mor X Y) (f' : Mor S.obj S'.obj) : Prop :=
  ∀ ⦃i⦄ (p : Mor (P i) X), S.eval p ≫ₐ f' = S'.eval (p ≫ₐ f)

variable {U : T.Cell X} {V : T.Cell Y} {W : T.Cell Z}
  {f : Mor X Y} {g : Mor Y Z} {u : Mor U.obj V.obj} {v : Mor V.obj W.obj}

include r

private lemma edge (S : T.Cell X) (S' : T.Cell Y) (f : Mor X Y) : ∃ f', S.Edge S' f f' :=
  S.desc r (fun _ p => S'.eval (p ≫ₐ f)) (by intros; rw [S'.nat, seq_assoc])
    fun _ => by rw [zero_seq, S'.zero]

private lemma Edge.right_exact
    (hu : U.Edge V f u) (hv : V.Edge W g v) (t : ExactA f g) (hg : g.Epic) :
    ExactA u v ∧ v.Epic := by
  obtain ⟨i,j,p,a,hap,hp,e,d⟩ := W.presentation
  obtain ⟨q,hq⟩ := r p hg
  have e1 : V.eval q ≫ₐ v = W.eval p := by rw [hv, hq]
  refine ⟨?_, .of_seq (e1.symm ▸ d)⟩
  -- factor through v every arrow killing u
  rw [ExactA.iff_sandwich]
  refine ⟨U.ext fun k b => ?_, ?_⟩
  · rw [← seq_assoc, hu, hv, seq_assoc, t.seq_eq_zero, seq_zero, W.zero, seq_zero]
  intro _ _ l n hl hn
  have kill {k} (b : Mor (P k) Y) (hb : b ≫ₐ g = 0) :
      V.eval b ≫ₐ n = 0 := by
    obtain ⟨s,rfl⟩ := r.exact _ t hb
    rw [← hu, seq_assoc, hn, seq_zero]
  have e2 : T.map a ≫ₐ V.eval q ≫ₐ n = 0 := by
    rw [← seq_assoc, V.nat]
    exact kill _ (by rw [seq_assoc, hq, hap.seq_eq_zero])
  have vn : v ≫ₐ e.desc d _ e2 = n := by
    refine V.ext fun k b => ?_
    obtain ⟨s,hs⟩ := r (b ≫ₐ g) hp
    rw [← seq_assoc, hv, ← hs, ← W.nat, seq_assoc, e.seq_desc, ← seq_assoc, V.nat]
    conv => lhs; rw [← sub_add_cancel (s ≫ₐ q) b]
    rw [V.add, add_seq, kill _ (by rw [sub_seq, seq_assoc, hq, hs, sub_self]), zero_add]
  rw [← vn, ← seq_assoc, hl, zero_seq]

end Cell

variable (T)
include h r

public theorem extend_right : ∃ F : AF A B, F.RightExact ∧ Nonempty (T.Agrees F) := by
  let S (X) := (T.cell_exists h r X).some
  choose d e using fun X Y => (S X).edge r (S Y)
  let F : AF A B := {
    obj X := (S X).obj
    map := d _ _
    map_aid X := (S X).ext fun i p => by rw [e, seq_aid, seq_aid]
    map_seq f g := (S _).ext fun i p => by rw [e, ← seq_assoc _ (d ..), e, e, seq_assoc]
    map_add f g := (S _).ext fun i p => by rw [e, seq_add, seq_add, e, e, Cell.add]
  }
  refine ⟨F, ?_, ⟨⟨fun i => ((S _).iso_eval r).iso, ?_⟩⟩⟩
  · intro X Y Z f g
    exact Cell.Edge.right_exact r (e _ _ f) (e _ _ g)
  · intro i j f
    change _ ≫ₐ (S _).eval (aid _) = (S _).eval (aid _) ≫ₐ d _ _ f
    rw [Cell.nat, seq_aid, e, aid_seq]

public theorem extend_exact
    (test : ∀ ⦃i j k⦄ (f : Mor (P i) (P j)) (g : Mor (P j) (P k)),
      ExactA f g → ExactA (T.map f) (T.map g)) :
    ∃ F : AF A B, F.Exact ∧ Nonempty (T.Agrees F) := by
  obtain ⟨F,hF,⟨e⟩⟩ := T.extend_right h r
  exact ⟨F, h.exact_of_tests hF fun _ _ _ f g a =>
    (test f g a).of_iso _ _ _ (e.natural _) (e.natural _), ⟨e⟩⟩

end GeneratorMap
end OAI.CategoryTheory.Langlands
