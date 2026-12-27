module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Board

/-!
# From a direct zigzag and spoke instructions to Runs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.PF

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2

variable {I : Type} [Fintype I] [LinearOrder I]
variable {C : Type*} [Category* C] [Abelian C] [LengthInf C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {X : Sh I (Tw I) C} {c : ℝ} {D : C}

variable (h : Desk X c) (v : Pair I) (K : Cut Pole)

include h in
lemma Desk.pull_from {G : Cut Pole}
    {d e : Tw I} (p : Cut (Tw I)) (fresh : apart K.val G.val)
    (m : d ≤ e) (eq : e = d + Twist.unary v.i G.val)
    {x : D ⟶ Alcove (Post X v.i K) d}
    (k : From (e - p.val) (x ≫ up (Post X v.i K) m)) :
    From (d - p.val) x := by
  obtain ⟨j,y,t⟩ := k
  have s := h.post_iso v.i fresh _ _ m (by simp [eq])
  have n := sub_le_sub m (le_refl p.val)
  have w := h.post_iso v.i fresh _ _ n (by simp [eq]; abel)
  refine ⟨sub_le_self d p.property, y ≫ inv (up _ n), ?_⟩
  rw [← cancel_mono (up _ m),Category.assoc,up_up,← t,
    ← up_up _ n j,Category.assoc,IsIso.inv_hom_id_assoc]

include h in
lemma Desk.pull_runs {G : Cut Pole} {s : Plan}
    {d e : Tw I} (fresh : apart K.val G.val)
    (m : d ≤ e) (eq : e = d + Twist.unary v.i G.val)
    {x z : D ⟶ Alcove (Post X v.i K) d}
    (k : Runs v s (x ≫ up _ m) (z ≫ up _ m)) :
    Runs v s x z := by
  have n := v.top_mono s m
  have te : v.top s e = _ := eq ▸ add_right_comm d (Twist.unary v.i G.val) (v.cut s.pad).val
  have t := h.post_iso v.i fresh _ _ n (by rw [te]; simp)
  obtain ⟨y,a,b,r⟩ := k
  refine ⟨y ≫ inv (up _ n), ?_,?_,?_⟩ <;>
    apply h.pull_from v K _ fresh n te
  · simpa only [Preadditive.sub_comp, Category.assoc, IsIso.inv_hom_id,Category.comp_id,
      up_up] using a
  · simpa using b
  · simpa only [Preadditive.sub_comp, Category.assoc, IsIso.inv_hom_id,Category.comp_id,
      up_up] using r

namespace Pair

abbrev node (d : Tw I) : Folio (Tw I) :=
  ⟨[unaryCut v.i K],d⟩

abbrev patch (p : Cut Mix) (d : Tw I) : Folio (Tw I) :=
  ⟨[v.cut p,unaryCut v.i K],d⟩

variable {d e : Tw I}

omit [Fintype I] [LinearOrder I] in
lemma rise (j : d ≤ e) : v.node K d ≤ v.node K e :=
  Folio.le_of_subset j (fun _ => id)

omit [Fintype I] [LinearOrder I] in
lemma view (p) (j : d ≤ e) : v.node K d ≤ v.patch K p e :=
  Folio.le_of_subset j (List.subset_cons_self ..)

omit [Fintype I] [LinearOrder I] in
lemma fit {p q} (a : q ≤ p) (j : d ≤ e) : v.patch K p d ≤ v.patch K q e :=
  Folio.le_of_part j fun _ hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_,List.mem_cons_self,v.act.monotone' a⟩
    · exact ⟨_,List.mem_cons_of_mem _ hx,le_rfl⟩

omit [LinearOrder I] [LengthInf C] [HasColimitsOfShape (Cut ℝ) C]
  [HasExactColimitsOfShape (Cut ℝ) C] in
lemma climb (j : d ≤ e) :
    Folio.restrict X (v.rise K j) = up (Post X v.i K) j :=
  Folio.Sends.res_of_deg _

include h in
lemma from_test (p)
    (x : D ⟶ Alcove (Post X v.i K) d)
    (k : x ≫ Folio.restrict X (v.view K p (le_refl d)) = 0) :
    From (d - (v.cut p).val) x := by
  refine ⟨v.chop_le .., lift_section (h.postReg v K p) x ?_⟩
  rw [Folio.restrict,Folio.Sends.res_of_nat _ (QSlot.π _ [_]) ?_] at k
  · exact k
  rw [show QSlot.π (QSlot X [unaryCut v.i K]) [v.cut p] = QSlot.singleπ _ _ from
    Category.id_comp _]
  rfl
end Pair

/-- Decrease H of leaf width, spoke F with tests A and B,
pin Z, pad P, fee G; canonical twist high d, low e. -/
structure Jet (I : Type) where
  v : Pair I
  K : Cut Pole
  G : Cut Pole
  d : Tw I
  e : Tw I
  F : Cut Mix
  A : Cut Mix
  B : Cut Mix
  P : Cut Mix
  Z : Cut Mix
  H : Cut Mix
  diff : d = e + (v.cut H).val
  a : A ≤ F
  b : B ≤ F
  apart : apart K.val G.val

namespace Jet

variable (t : Jet I)

def s : Plan := ⟨t.P,t.A,t.H+t.B,t.H+t.Z⟩

abbrev hi := t.v.node t.K t.d
abbrev lo := t.v.node t.K t.e
abbrev entrance := t.v.patch t.K t.F t.e
abbrev port := t.v.patch t.K t.A t.d
abbrev side := t.v.patch t.K t.B t.e

abbrev upper := t.v.top t.s t.d
abbrev center := t.v.top t.s t.e
abbrev paid := t.center + Twist.unary t.v.i t.G.val
abbrev mid := t.v.node t.K t.center
abbrev gate := t.v.patch t.K t.F t.center
abbrev lock := t.v.patch t.K t.Z t.paid

-- keep uniform finite axes hypotheses

omit [Fintype I] [LinearOrder I] in
lemma le [Fintype I] [LinearOrder I] (t : Jet I) : t.e ≤ t.d :=
  t.diff ▸ le_add_of_nonneg_right (t.v.cut _).property
lemma up_e : t.e ≤ t.center := t.v.le_top ..
lemma up_d : t.d ≤ t.upper := t.v.le_top ..
lemma both : t.center ≤ t.upper := t.v.top_mono _ t.le
omit [Fintype I] [LinearOrder I] in
lemma pay [Fintype I] [LinearOrder I] (t : Jet I) : t.center ≤ t.paid :=
  le_add_of_nonneg_right (unaryCut ..).property

lemma out : t.lo ≤ t.hi := t.v.rise _ t.le
omit [Fintype I] [LinearOrder I] in
lemma see [Fintype I] [LinearOrder I] (t : Jet I) : t.hi ≤ t.port := t.v.view _ _ le_rfl
lemma good : t.entrance ≤ t.port := t.v.fit _ t.a t.le
omit [Fintype I] [LinearOrder I] in
lemma kill [Fintype I] [LinearOrder I] (t : Jet I) : t.entrance ≤ t.side := t.v.fit _ t.b le_rfl
lemma enter : t.entrance ≤ t.gate := t.v.fit _ le_rfl t.up_e
omit [Fintype I] [LinearOrder I] in
lemma focus [Fintype I] [LinearOrder I] (t : Jet I) : t.mid ≤ t.gate := t.v.view _ _ le_rfl
lemma solve : t.mid ≤ t.lock := t.v.view _ _ t.pay
lemma check : t.lo ≤ t.lock := t.v.view _ _ (t.up_e.trans t.pay)

lemma raised {p} {y : D ⟶ Alcove (Post X t.v.i t.K) t.center}
    (k : From (t.center - (t.v.cut p).val) y) :
    From (t.upper - (t.v.cut (t.H+p)).val) (y ≫ up _ t.both) := by
  rw [t.v.chop_add, show t.upper - (t.v.cut t.H).val = t.center from by
    rw [upper,center, t.diff]; unfold Pair.top; abel]
  exact k.raise _

end Jet

omit [LinearOrder I] [LengthInf C] [HasColimitsOfShape (Cut ℝ) C]
  [HasExactColimitsOfShape (Cut ℝ) C] in
@[reassoc]
lemma ff {x y z : Folio (Tw I)} (p : x ≤ y) (q : y ≤ z) :
    Folio.restrict X p ≫ Folio.restrict X q = Folio.restrict X (p.trans q) :=
  Folio.Sends.res_comp ..

attribute [local irreducible] QSlot
attribute [local instance_reducible] Alcove Jet.s

include h in
theorem Desk.press (t : Jet I)
    (x : D ⟶ t.hi.val X) (f : D ⟶ t.entrance.val X)
    (z : D ⟶ t.lo.val X) (y : D ⟶ t.mid.val X)
    (good : f ≫ Folio.restrict X t.good = x ≫ Folio.restrict X t.see)
    (kill : f ≫ Folio.restrict X t.kill = 0)
    (gate : y ≫ Folio.restrict X t.focus = f ≫ Folio.restrict X t.enter)
    (lock : y ≫ Folio.restrict X t.solve = z ≫ Folio.restrict X t.check) :
    Runs (X:=Post X t.v.i t.K) t.v t.s x (z ≫ Folio.restrict X t.out) := by
  refine ⟨y ≫ up _ t.both, t.v.from_test h t.K t.A _ ?_, t.raised (p:=t.B)
    (t.v.from_test h t.K t.B y ?_),?_⟩
  · have p := t.v.fit t.K t.a t.both
    have q := t.v.fit t.K (le_refl t.A) t.up_d
    rw [Preadditive.sub_comp,sub_eq_zero, ← t.v.climb, ← t.v.climb,
      Category.assoc, Category.assoc, ff,ff,← ff t.see q,
      ← Category.assoc,← good, Category.assoc,ff,← ff t.enter p,
      ← Category.assoc,← gate, Category.assoc,ff]
  · rw [← ff t.focus (t.v.fit _ t.b le_rfl),← Category.assoc,gate,
      Category.assoc,ff, ← ff t.kill (t.v.fit _ le_rfl t.up_e),
      ← Category.assoc,kill,zero_comp]
  · have w : (z ≫ Folio.restrict X t.out) ≫ up _ t.up_d =
        (z ≫ up _ t.up_e) ≫ up _ t.both := by
      rw [t.v.climb t.K t.le,Category.assoc,up_up,Category.assoc,up_up]
    rw [w, ← Preadditive.sub_comp]
    apply t.raised (p:=t.Z)
    apply h.pull_from t.v t.K _ t.apart t.pay rfl
    apply t.v.from_test h
    rw [Category.assoc, Preadditive.sub_comp, ← t.v.climb,
      ← t.v.climb,Category.assoc, ff,ff,lock,sub_self]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.PF
