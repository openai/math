module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ProtoLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Eaves.Eaves

/-!

# Functoriality in coefficients

Filtered arrows also act; thus recover split exactness for designated sequences.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} {P : Pool C} {V Y W : Primary} {s : Set ℝ}

namespace Stem

structure Respects (f : P.D V ⟶ P.D Y) : Prop where
  over : f.over (C.inBlock P.active)
  follows : P.Follows f

lemma Respects.coeff (P : Pool C) (g : V ⟶ Y) : Respects (P.mapD g) :=
  ⟨(Pool.shows_mapD C g).over P,P.follows_mapD g⟩

variable (S : Stem C) (P : Pool C)

lemma tread_zero : S.tread P (0 : P.D V ⟶ P.D Y) = 0 := by
  simp [tread,pour, Proj.Hom.rational]

lemma tread_add (f g : P.D V ⟶ P.D Y) :
    S.tread P (f + g) = S.tread P f + S.tread P g := by
  simp [tread,pour, Proj.Hom.rational,Finset.sum_add_distrib]

lemma hand_zero : S.hand P (0 : V ⟶ Y) = 0 := by
  rw [hand,← Pool.funD_map,Functor.map_zero,tread_zero]

lemma hand_add (f g : V ⟶ Y) :
    S.hand P (f + g) = S.hand P f + S.hand P g := by
  rw [hand,← Pool.funD_map,Functor.map_add,tread_add]
  rfl

end Stem

namespace FreshZone
open Stem

variable {S T : Stem C} (z : FreshZone P s) (a : S.Alive s)
include z a

lemma tread_id (Y : Primary) : S.tread P (𝟙 (P.D Y)) = 𝟙 _ := by
  have h : Respects (𝟙 (P.D Y)) := by rw [← P.mapD_id]; exact .coeff ..
  let p : Nat.Primes := default
  apply z.row_extQ a p
  intro k l _ u hu
  have c : Proj.Hom.finite (𝟙 (P.D Y)) p = 𝟙 _ := (Pool.dip C p).map_id _
  rw [row, Eaves.tread_listen z a h.over h.follows l (Eaves.muted_row P hu),
    c,Category.id_comp,Proj.Hom.toFinite,CategoryTheory.Functor.map_id,Category.id_comp]

lemma hand_id (Y : Primary) : S.hand P (𝟙 Y) = 𝟙 _ := by
  rw [hand,P.mapD_id,z.tread_id a]

lemma tread_comp {f : P.D V ⟶ P.D Y} {g : P.D Y ⟶ P.D W}
    (hf : Respects f) (hg : Respects g) :
    S.tread P f ≫ S.tread P g = S.tread P (f ≫ g) := by
  let p : Nat.Primes := default
  apply z.row_extQ a p
  intro k l _ u hu
  have m := Eaves.muted_row P hu
  have c : (f ≫ g).finite p = f.finite p ≫ g.finite p :=
    (Pool.dip C p).map_comp f g
  rw [Proj.Hom.toFinite,Functor.map_comp,Category.assoc,row,
    Eaves.tread_listen z a hg.over hg.follows l m,
    Eaves.tread_listen z a hf.over hf.follows l (m.pre hg.over hg.follows),
    Eaves.tread_listen z a (hf.over.comp hg.over) (hf.follows.comp hg.follows) l m,
    c,Category.assoc]

lemma hand_comp (f : V ⟶ Y) (g : Y ⟶ W) :
    S.hand P f ≫ S.hand P g = S.hand P (f ≫ g) := by
  rw [hand,hand,hand,z.tread_comp a (.coeff ..) (.coeff ..),Pool.mapD_comp]

lemma hand_link (b : T.Alive s) (g : V ⟶ Y) (f : S.Links T)
    (hf : ∀ j, 0 < j → (f j).over (C.inBlockQ s))
    (ef : ∀ {k}, 0 < k → ∀ {j} (l : k ≤ j), f j ≫ T.res l = S.res l ≫ f k) :
    S.hand P g ≫ S.link T P Y f =
      S.link T P V f ≫ T.hand P g := by
  apply z.row_extQ b default
  intro k l _ u hu
  unfold Proj.Hom.toFinite
  rw [Functor.map_comp,Category.assoc,z.link_row a b f (fun j h _ => hf j h)
      (fun _ m _ => ef l m), ← Category.assoc,z.hand_row a g l hu,
    Functor.map_comp,Category.assoc,z.hand_row b g l hu,
    z.link_row a b f (fun j h _ => hf j h) (fun _ m _ => ef l m)]

lemma prototype_weight_zero (hw : Y.obj.DRWeights 0 0) :
    Limits.IsZero (S.prototype P Y) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  apply z.row_extQ a default
  intro k _ _ u hu
  have e : u = 0 := LinearMap.ext (fun v => hu v
    ((Y.flag_top _ hw (by omega)).symm ▸ trivial))
  rw [e,row_zero, Limits.comp_zero, Limits.comp_zero]

lemma hand_splits (i : V ⟶ Y) (q : Y ⟶ W) (d : Coeff.Designated i.hom q.hom) :
    ∃ t : Wide.Splitting (S.hand P i) (S.hand P q),
      t.r.over (C.inBlockQ (s ∪ P.active)) ∧ t.s.over (C.inBlockQ (s ∪ P.active)) := by
  let b := (P.desplit i q d).toSplitting
  let B := Pool.desplitFamily C i q d
  have r : Respects b.r := ⟨B.shows_r.over P, (P.follows_desplit i q d).1⟩
  have t : Respects b.s := ⟨B.shows_s.over P, (P.follows_desplit i q d).2⟩
  have m := Respects.coeff P i
  have n := Respects.coeff P q
  unfold hand
  exact ⟨{
    r := S.tread P b.r, s := S.tread P b.s
    zero := by rw [z.tread_comp a m n,b.zero,tread_zero]
    i_r := by rw [z.tread_comp a m r,b.i_r,z.tread_id a]
    s_p := by rw [z.tread_comp a t n,b.s_p,z.tread_id a]
    total := by
      rw [z.tread_comp a r m,z.tread_comp a n t, ← tread_add,b.total,z.tread_id a]
  }, a.tread_over r.over,a.tread_over t.over⟩

end FreshZone
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
