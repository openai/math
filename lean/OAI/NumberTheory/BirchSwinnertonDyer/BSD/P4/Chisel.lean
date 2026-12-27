module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Clay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Sep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Units
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.CRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.StripeSES

/-!
# Binary split of packet grounds

Split a single leg band at an arbitrary threshold. All packets
may already be dead elsewhere. In a point window this is exact
addition of disjoint legs, hence by leg separation an ordinary
CRT on slots, witnessed within sharp support. Also,
projecting to either summand descends through a same-face packet
restriction: any endomorphism does at the slot level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Limits Rect

variable {τ υ ξ : ℕ}
variable {C : Context} {W : WX C}

namespace Rect

def CutThrough {R : Type} [Ring R] {A B D E : Log.Raw R}
    (l : A ⟶ B) (r : A ⟶ D) (f : A ⟶ E) (S : Subring R) : Prop :=
  ∃ (p : A ⟶ A) (q : E ⟶ E),
    p.over S ∧ q.over S ∧ f ≫ q = p ≫ f ∧ p ≫ l = l ∧ p ≫ r = 0

open Backdrop in
/-- Bisection with descent of the first projector. -/
def BisectThrough (D : Backdrop C) {p q r : Packet}
    (t : Spanway τ p τ q) (u : Spanway τ p τ r) (S : Subring C.R.W.AQ) : Prop :=
  BisectOver (plumb (le_refl D) t) (plumb (le_refl D) u) S ∧
    ∀ {w : Packet} (v : Spanway τ p τ w), p.face = w.face →
      CutThrough (plumb (le_refl D) t) (plumb (le_refl D) u) (plumb (le_refl D) v) S

end Rect

namespace WX.Box.SeesG
variable {g : Glass C.R} {x y z : W.Box} {i : W.α} {X Y Z : Dress C}

private lemma parts {A : Type*} [Category* A] [Preadditive A] {a b c : A} [HasBinaryBiproduct b c]
    {u : a ⟶ b} {v : a ⟶ c} (s : IsIso (biprod.lift u v)) :
    ∃ l r, l ≫ u = 𝟙 _ ∧ l ≫ v = 0 ∧ r ≫ u = 0 ∧ r ≫ v = 𝟙 _ ∧
      u ≫ l + v ≫ r = 𝟙 _ := by
  have h : inv (biprod.lift u v) ≫ u = biprod.fst := by
    rw [← cancel_epi (biprod.lift u v),IsIso.hom_inv_id_assoc,biprod.lift_fst]
  have k : inv (biprod.lift u v) ≫ v = biprod.snd := by
    rw [← cancel_epi (biprod.lift u v),IsIso.hom_inv_id_assoc,biprod.lift_snd]
  refine ⟨biprod.inl ≫ inv (biprod.lift u v),biprod.inr ≫ inv (biprod.lift u v),
    by simp [h], by simp [k], by simp [h], by simp [k], ?_⟩
  rw [← cancel_epi (inv (biprod.lift u v)),Preadditive.comp_add,Category.comp_id]
  simp only [← Category.assoc,h,k]
  rw [← Preadditive.add_comp,biprod.total,Category.id_comp]

private lemma cast_add (hx : x.SeesG g i X) (u v : x.secG g ⟶ x.secG g) :
    hx.send hx (u + v) = hx.send hx u + hx.send hx v := by
  simp only [send,Functor.map_add,RepBy.send_add]

private lemma cast_bisect (hx : x.SeesG g i X) (hy : y.SeesG g i Y) (hz : z.SeesG g i Z)
    {u : x.secG g ⟶ y.secG g} {v : x.secG g ⟶ z.secG g}
    (s : IsIso (biprod.lift u v)) :
    BisectOver (hx.send hy u) (hx.send hz v) (g.live (W.support i)) := by
  obtain ⟨l,r,ll,lr,rl,rr,t⟩ := parts s
  refine ⟨hy.send hx l,hz.send hx r,hy.send_over _ _,hz.send_over _ _,
    ?_,?_,?_,?_,?_⟩
  · rw [← send_comp,ll,send_id]
  · rw [← send_comp,lr,send_zero]
  · rw [← send_comp,rl,send_zero]
  · rw [← send_comp,rr,send_id]
  · rw [← send_comp,← send_comp,← cast_add,t,send_id]

private def Through {A : Type*} [Category* A] [HasZeroMorphisms A] {x y z w : A}
    (l : x ⟶ y) (r : x ⟶ z) (f : x ⟶ w) : Prop :=
  ∃ (p : x ⟶ x) (q : w ⟶ w),
    f ≫ q = p ≫ f ∧ p ≫ l = l ∧ p ≫ r = 0

private lemma through_map {A : Type*} [Category* A] [HasZeroMorphisms A] {x y z w : A}
    {B : Type*} [Category* B] [HasZeroMorphisms B] (F : A ⥤ B) [F.PreservesZeroMorphisms]
    {l : x ⟶ y} {r : x ⟶ z} {f : x ⟶ w} (h : Through l r f) :
    Through (F.map l) (F.map r) (F.map f) := by
  obtain ⟨p,q,e,b,d⟩ := h
  exact ⟨F.map p,F.map q,by rw [← F.map_comp,← F.map_comp,e],by rw [← F.map_comp,b],
    by rw [← F.map_comp,d,F.map_zero]⟩

private lemma cast_through {w : W.Box} {E : Dress C}
    (hx : x.SeesG g i X) (hy : y.SeesG g i Y) (hz : z.SeesG g i Z) (hw : w.SeesG g i E)
    {u : x.secG g ⟶ y.secG g} {v : x.secG g ⟶ z.secG g} {f : x.secG g ⟶ w.secG g}
    (t : Through u v f) :
    CutThrough (hx.send hy u) (hx.send hz v) (hx.send hw f) (g.live (W.support i)) := by
  obtain ⟨p,q,e,b,d⟩ := t
  exact ⟨hx.send hx p,hw.send hw q,hx.send_over _ _, hw.send_over _ _,
    by rw [← send_comp,← send_comp,e],by rw [← send_comp,b],by rw [← send_comp,d,send_zero]⟩

open QSlot in
private lemma slot_through {T A : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* A] [Preadditive A] [HasCokernels A]
    {F Y Z : T ⥤ A} [HasBinaryBiproduct Y Z]
    {ps qs} {u : QSlot F ps ⟶ Y} {v : QSlot F ps ⟶ Z}
    (k) (s : IsIso (biprod.lift u v)) : Through u v (res F ps qs k) := by
  obtain ⟨l,-,ll,lr,-⟩ := parts s
  refine ⟨u ≫ l,
    down qs (π F ps ≫ (u ≫ l) ≫ res F ps qs k) (fun _ h => killed _ h), ?_, ?_, ?_⟩
  · rw [← cancel_epi (π F ps),π_res_assoc,π_down]
  · rw [Category.assoc,ll,Category.comp_id]
  · rw [Category.assoc,lr,comp_zero]

end WX.Box.SeesG

namespace WX.Anchor

open scoped Cut
open QSlot Backdrop

variable {D : Backdrop C} {p q r : Packet} {i : W.α}
variable {a b : Cut W.T} {ps : List (Cut W.T)} {x y z : W.I}

private lemma cast_shrink (h : W.Anchor i D τ p (a :: ps) x)
    (k : W.Anchor i D τ q (b :: ps) y) (t : Spanway τ p τ q) (le : b ≤ a) :
    plumb (le_refl D) t = (h.baseFloor (.rat _) h.base_stamp).send
      (k.baseFloor (.rat _) h.base_stamp)
      ((sections W.I _).map ((shrink (W.stage (.rat _) ps 1) le).app h.base)) := by
  refine (h.send_baseFloor k (.rat _) t le_rfl le_rfl h.base_stamp h.base_stamp).symm.trans ?_
  exact congrArg _ (congrArg (sections W.I _).map
    ((h.sends k (.rat _) t (le_refl h.base) 1).step.hom_eq_shrink le))

private lemma cast_crt (h : W.Anchor i D τ p ((a+b) :: ps) x)
    (k : W.Anchor i D τ q (a :: ps) y) (l : W.Anchor i D τ r (b :: ps) z)
    (t : Spanway τ p τ q) (u : Spanway τ p τ r)
    (s : UnitCut (W.stage (.rat _) [a] 1) b) :
    BisectThrough D t u
      ((Glass.rat C.R).live (W.support i)) := by
  have e : UnitCut (W.stage (.rat _) (a :: ps) 1) b :=
    s.res (killed_of_subset _ (by simp))
  have crt := isIso_shrink (W.stage (.rat _) ps 1) e
  constructor
  · rw [h.cast_shrink k t le_self_add,h.cast_shrink l u le_add_self]
    exact Box.SeesG.cast_bisect _ _ _
      (Box.map_isIso_lift (sections W.I _) (Box.map_isIso_lift ((evaluation ..).obj h.base) crt))
  · intro w v vw
    obtain ⟨_,_,j⟩ := Covers.anchor (i := i) (p := w) (D := D) (vw ▸ h.covers) τ
    rw [h.cast_shrink k t le_self_add,h.cast_shrink l u le_add_self,h.cast_res j v h.base_stamp]
    exact Box.SeesG.cast_through _ _ _ _
      (Box.SeesG.through_map (sections W.I _)
        (Box.SeesG.through_map ((evaluation ..).obj h.base)
          (Box.SeesG.slot_through (h.restr j (.rat _) v 1) crt)))

end WX.Anchor

namespace Rect.Slab

private lemma value (I : Slab) (t : ℝ) :
    I.leg t = if I.lo ≤ t ∧ t < I.hi then 1 else 0 := by
  rw [leg,Leg.band_apply_of_le I.bottom_hi,bottom]
  grind

private lemma leg_sum (I : Slab) (c : ℝ) :
    (I.left c).leg + (I.right c).leg = I.leg := by
  ext t
  simp only [Leg.add_apply,value,left_lo,left_hi,right_lo,right_hi,lt_min_iff,max_le_iff]
  grind

private lemma cut_sum (I : Slab) (c j : ℝ) :
    (I.left c).cut j + (I.right c).cut j = I.cut j :=
  Subtype.ext (by
    change LegTwist.oneLeg j _ + LegTwist.oneLeg j _ = LegTwist.oneLeg j _
    rw [← map_add,I.leg_sum])

private lemma apart (I : Slab) (c t : ℝ) :
    (I.left c).leg t = 0 ∨ (I.right c).leg t = 0 := by
  simp only [value,left_hi,right_lo,lt_min_iff,max_le_iff]
  grind

end Rect.Slab

namespace WX

variable {D : Backdrop C} {p : Packet} {i : W.α}

private lemma head_anchor (g : W.Covers (D.foot p.face) i)
    {a : Cut W.T} {b : Cut (TT ℝ)} {rest}
    (e : p.cuts τ = b ::ₘ rest) (ha : (W.stamp i).cut a = b) :
    ∃ x, W.Anchor i D τ p (a :: rest.toList.map (W.unstamp i g.one).cut) x := by
  apply g.anchor_of_cuts
  rw [List.map_cons,ha,e,← Multiset.cons_coe,List.map_map,
    ← Multiset.map_coe, Multiset.coe_toList]
  refine congrArg _ (Eq.trans ?_ (Multiset.map_id rest))
  refine Multiset.map_congr rfl fun c m => W.stamp_unstamp_cut i g.one c ?_
  have mc : c ∈ p.cuts τ := e.symm ▸ Multiset.mem_cons.mpr (.inr m)
  exact (Packet.live_cut mc).trans ((D.face_foot _).trans g.subset)

end WX

namespace Rect.Gravel

open WX Backdrop

variable (D : Backdrop C) {p q r : Packet}

private lemma fork (t : Spanway τ p τ q) (u : Spanway τ p τ r) (hp : Here C p.face)
    (fq : q.face = p.face) (fr : r.face = p.face)
    {j} (m : j ∈ p.face) (I : Slab) (c : ℝ) {rest}
    (e : p.cuts τ = (τ • I.cut j) ::ₘ rest)
    (l : q.cuts τ = (τ • (I.left c).cut j) ::ₘ rest)
    (h : r.cuts τ = (τ • (I.right c).cut j) ::ₘ rest) :
    BisectThrough D t u (C.inBlockQ (D.foot p.face)) := by
  obtain ⟨W,i,g,s⟩ := (D.foot_block p hp).exists_exact
  obtain ⟨x,rfl⟩ := g.subset (D.face_foot _ m)
  have := g.one
  have b := Log.Budget.light_finite W.b
  have vl := stamp_legBand i τ b x (I.left c)
  have vr := stamp_legBand i τ b x (I.right c)
  obtain ⟨_,al⟩ := head_anchor (D := D) (fq.symm ▸ g) l vl
  obtain ⟨_,ar⟩ := head_anchor (D := D) (fr.symm ▸ g) h vr
  obtain ⟨_,ap⟩ := head_anchor g e
    (((W.stamp i).cut.map_add' _ _).trans
      ((congrArg₂ (· + ·) vl vr).trans (by rw [← nsmul_add, I.cut_sum])))
  rw [Context.inBlockQ, ← s]
  refine ap.cast_crt al ar t u ?_
  exact W.sep_rat b (W.valid_singleton g.one 1) x
    (legPiece τ b _) (legPiece τ b _) (fun _ t => by
      change (τ • (I.left c).leg) t = 0 ∨ (τ • (I.right c).leg) t = 0
      rcases I.apart c t with e|e <;> simp [e])

private lemma replace (τ : ℕ) (A : Plate) {i} (hi : i ∈ A.face) (J) :
    (A.replace i J).cuts τ = (τ • J.cut i) ::ₘ
      (A.face.erase i).val.map (fun j => τ • (A.slab j).cut j) := by
  have e : (A.replace i J).face.val = i ::ₘ (A.face.erase i).val :=
    (Multiset.cons_erase hi).symm
  rw [Plate.cuts,e,Multiset.map_cons,A.replace_slab_same]
  refine congrArg _ (Multiset.map_congr rfl fun j m => ?_)
  rw [A.replace_slab_ne (Finset.mem_erase.mp m).1]

theorem plate_through (τ : ℕ) (A : Plate) (ha : Here C A.face) (i) (hi : i ∈ A.face) (c) :
    BisectThrough D (.act τ (A.le_left i c)) (.act τ (A.le_right i c))
      (C.inBlockQ (D.foot A.face)) := by
  refine fork D _ _ ha rfl rfl hi (A.slab i) c ?_ (replace τ A hi _) (replace τ A hi _)
  simpa using replace τ A hi (A.slab i)

theorem plate_fork (τ : ℕ) (A : Plate) (ha : Here C A.face) (i) (hi : i ∈ A.face) (c) :
    BisectOver
      (plumb (le_refl D) (.act τ (A.le_left i c)))
      (plumb (le_refl D) (.act τ (A.le_right i c))) (C.inBlockQ (D.foot A.face)) :=
  (plate_through D τ A ha i hi c).1

theorem step_fork (τ : ℕ) (s : Scene) (hs : Here C s.face) (I : Slab) (c) :
    BisectOver
      (plumb (le_refl D) (.turn τ (.self s (I.le_left c))))
      (plumb (le_refl D) (.turn τ (.self s (I.le_right c)))) (C.inBlockQ (D.foot s.face)) :=
  (fork D (.turn τ (.self s (I.le_left c))) (.turn τ (.self s (I.le_right c)))
    hs rfl rfl s.root_mem I c rfl rfl rfl).1

end Rect.Gravel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
