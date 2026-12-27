module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Slack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Loose.Touch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep.Seams
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep.Tests

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal
namespace BSD.P4
open P2 Log SharedCat


/-!
# Interpolation after tensoring one narrow test

A `Query` is a request for interpolation at pole width w versus an m-fold band
of thickness c. Include also a narrow helper spec with seam for comparison.
After tensoring the narrow slot the query resolves, by comparison with that seam.
-/

namespace WX

open LegTwist
open Real (exp)

/-- Unary interpolation parameters together with geometric auxiliary data. -/
structure Query (C : Context) where
  a : ℝ
  b : ℝ
  le : a ≤ b
  m : ℕ
  P : Pole
  pos : 0 < C.R.b + P.width
  s : Bead.Spec
  p : Cut Seam
  hp : edge p.val
  lower : C.R.b + P.width < m * (exp b - exp a) →
    Leg.Thin p.val s.lo s.hi a b ∧ C.R.b + P.width < m * mass (rev p.val)
  upper : m * (exp b - exp a) < C.R.b + P.width →
    Leg.Thick p.val s.lo s.hi a b 1 1 ∧ m * mass (rev p.val) < C.R.b + P.width

namespace Query
open QSlot
open scoped Cut

variable {C : Context} (q : Query C) {W : WX C} (h : W.b.Light)

abbrev w := C.R.b + q.P.width
abbrev c := q.m * (exp q.b - exp q.a)

abbrev fibre : Cut W.L :=
  ⟨ClosedLeg.const h (Leg.band q.a q.b), map_nonneg _ (Leg.band_nonneg.mpr q.le)⟩

abbrev cut (i : W.I) : Cut W.T := legCut i (q.m • q.fibre h)

abbrev d (i : W.I) : W.T := W.nominal i q.P

abbrev Pass {D : Type*} [Category* D] {X Y : D} (f : X ⟶ Y) : Prop :=
  (q.w < q.c → Mono f) ∧ (q.c < q.w → Epi f)

abbrev Split {D : Type*} [Category* D] {X Y : D} (f : X ⟶ Y) : Prop :=
  (q.w < q.c → IsSplitMono f) ∧ (q.c < q.w → IsSplitEpi f)

abbrev ask (i : W.I) (X : Sh W.I W.T (Obj W.vp)) :=
  (Γmap (π X [q.cut h i])).app (q.d i)

abbrev z (j : W.I) := W.beadCut h j q.s
abbrev aux (j : W.I) := QSlot W.sheet [q.z h j]

private abbrev e (W : WX C) : Cut W.S := ⟨Ctrl.const _ q.p.val, fun _ => q.p.prop⟩

private abbrev arc (j i : W.I) (m : ℕ) : Cut W.T := edgeCut j i (m • q.e W)

lemma aux_blank (hl : W.Loose (.clear _)) (j : W.I) :
    (W.beadTray h j q.s 1).Blank := W.beadTray_blankG h j q.s 1 1 hl

private lemma short (W : WX C) : edge (q.e W).val := Seam.Short.const _ q.hp

variable (hl : W.Loose (.clear _)) {j i : W.I}
variable (hne : j ≠ i)
include hne

private lemma arc_forest (m) : W.Forest true [q.arc j i m, q.z h j] := by
  classical
  have he : (rev ((m • q.e W).val)).Capped := by
    change (rev (m • (q.e W).val)).Capped
    rw [map_nsmul]
    induction m with
    | zero => rw [zero_nsmul]; exact .zero
    | succ m ih => rw [succ_nsmul]; exact ih.add (.of_edge (q.short W).rev)
  unfold arc
  rw [← edgeCut_rev]
  exact ⟨[i,j], fun k => if k = j then 0 else 1,
    .cons (.edge j (by simp [hne.symm]) (.seam _ he)) (by simp [hne.symm])
    (.cons (.mark (.leg (W.beadFibre h q.s) rfl)) (by simp) .nil)⟩

include hl
private lemma arc_reg (m) : Reg (q.aux h j) (q.arc j i m) :=
  (hl.regular W.seed_valid (q.arc_forest h hne m)).head

lemma test_reg : Reg (q.aux h j) (q.cut h i) :=
  (hl.regular W.seed_valid (show W.Forest true [q.cut h i, q.z h j] from
    ⟨[i,j], 0, .cons (.mark (.leg _ rfl)) (by simp [hne.symm])
    (.cons (.mark (.leg (W.beadFibre h q.s) rfl)) (by simp) .nil)⟩)).head

private lemma upper_slide (hc : q.c < q.w) :
    Sat.Slides (q.aux h j) ((q.arc j i q.m).val - (q.cut h i).val) (q.cut h i) := by
  apply Sat.Slides.of_killed (q.test_reg h hl hne)
  change Killed (QSlot W.sheet [q.cut h i, q.z h j]) _
  refine Killed.res (hl.thick W.seed_valid hne (q.m • q.e W) (W.beadFibre h q.s)
    (q.m • q.fibre h) ?_) (killed_of_subset _ (List.Perm.swap _ _ []).subset)
  intro k
  refine ⟨_,_,_,_,1,q.m,q.s.lt.le,q.le,rfl,rfl,?_⟩
  intro s hs t ht
  have hu := (q.upper hc).1 s hs t ht
  norm_num at hu
  rw [Nat.cast_one, add_comm 1, add_sub_cancel_right]
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans (by rw [← nsmul_eq_mul]; exact le_rfl)

private lemma lower_slide (hc : q.w < q.c) :
    Sat.Slides (q.aux h j) ((q.cut h i).val - (q.arc j i q.m).val) (q.arc j i q.m) := by
  apply Sat.Slides.of_killed (q.arc_reg h hl hne q.m)
  let p : Cut W.T := edgeCut j i (q.e W)
  let r : Cut W.T := legCut i (q.fibre h)
  have rp : Reg (q.aux h j) p := by simpa [arc] using q.arc_reg h hl hne 1
  have ha : q.arc j i q.m = q.m • p := Subtype.ext (map_nsmul (pair j i) _ _)
  have hb : q.cut h i = q.m • r := Subtype.ext (map_nsmul (oneLeg i) _ _)
  rw [ha,hb]
  apply Sat.killed_power rp
  change Killed (QSlot W.sheet [p, q.z h j]) _
  refine Killed.res (hl.thin W.seed_valid hne (q.e W) (q.short W) (W.beadFibre h q.s)
    (q.fibre h) ?_) (killed_of_subset _ (List.Perm.swap _ _ []).subset)
  exact fun k => ⟨_,_,_,_,1,q.s.lt.le,q.le,rfl, (one_smul ..).symm,(q.lower hc).1⟩

omit hl in
private lemma width (k) :
    (q.d i - (q.arc j i q.m).val).twist.width i k =
      q.w - q.m * mass (rev q.p.val) := by
  simp only [twist_sub, Twist.width_sub, arc, coe_edgeCut,
    twist_pair, Twist.width_pair_right hne, Pi.sub_apply, Ctrl.sub_apply,
    d, nominal_width]
  change q.w - mass (rev (q.m • q.p.val)) = _
  rw [map_nsmul,map_nsmul,nsmul_eq_mul]

lemma pass (card : Nat.card W.I = 2) (full : ∀ r : W.I, r = j ∨ r = i) :
    q.Pass (q.ask h i (q.aux h j)) := by
  have hd : (q.d i - (q.arc j i q.m).val).leg i = 0 := by simp [arc,d]
  have ha : Away [q.z h j] i := Away.nil.legCut hne.symm (W.beadFibre h q.s)
  have f := W.beadCut_rooted h j q.s 1
  have reg := q.test_reg h hl hne
  constructor
  · intro hc
    exact Sep.mono_test reg (q.lower_slide h hl hne hc)
      (hl.lower_scalar f _ ha hd (q.width hne) (by simp [hne.symm])
        (sub_neg.mpr (q.lower hc).2))
  · intro hc
    apply (reg.ses_sections _).epi
    refine Sep.concentrated_test (q.arc_reg h hl hne q.m) (q.upper_slide h hl hne hc)
      (hl.upper_scalar f _ ha hd (q.width hne)
        (fun r hr => by simp [(full r).resolve_right hr]) (sub_pos.mpr (q.upper hc).2)) ?_
    exact (hl.flex W.seed_valid).concentrated_of_length
      (W.isPMatG _ W.seed_valid).toIsSheaf (q.arc_forest h hne q.m) card.symm _


omit hl hne

section Transfer

variable (i)

include hl in
lemma reg : Reg W.sheet (q.cut h i) := hl.reg_leg W.seed_valid i _

abbrev source (i : W.I) := (Γ W.sheet).obj (q.d i)
abbrev target (i : W.I) := (Γ (QSlot W.sheet [q.cut h i])).obj (q.d i)

/-- Gauges for the restriction query. -/
structure Desk (i : W.I) where
  u : W.vp
  v : W.vp
  r : RepBy (q.source i) u
  t : RepBy (q.target h i) v

include hl in
lemma desk [Subsingleton W.I] : Nonempty (q.Desk h i) := by
  have : Nonempty W.I := ⟨i⟩
  have a := W.isPMatG (.clear _) W.seed_valid
  obtain ⟨u,⟨r⟩⟩ := a.repr (hl.nominal_concentrated i q.P q.pos)
  let x : W.Box := ⟨⟨1,[q.cut h i]⟩,q.d i⟩
  have snd : x.Sound :=
    hl.soundG_of_length W.seed_valid
      ⟨[i],0, .cons (.mark (.leg _ rfl)) (by simp) .nil⟩
      (Nat.card_unique (α := W.I)).symm
  obtain ⟨v,⟨t⟩⟩ := snd.blank.pm.repr snd.conc
  exact ⟨⟨u,v,⟨r.symm⟩,⟨t.symm⟩⟩⟩


variable {V : WX C} (s : W.Step V) (k : V.b.Light)

lemma cut_step : s.tm.cut (q.cut h i) = q.cut k (s.e i) := by
  rw [cut, Step.tm_legCut]
  exact congrArg (legCut _) (Subtype.ext (ClosedLeg.ext (funext fun _ => rfl)))

lemma d_step : s.tm (q.d i) = q.d (s.e i) := by
  rw [d, nominal, TMap.add, Step.tm_unary, Step.tm_base]; rfl

private lemma by_rep {D : Type*} [Category* D] [Preadditive D]
    {X Y X' Y' : Obj D} {x y : D} {r : RepBy X x} {t : RepBy Y y}
    {f g a} (h : r.Rel t f a) (u : X ≅ X') (v : Y ≅ Y') (e : f ≫ v.hom = u.hom ≫ g) :
    (q.Pass g → q.Split a) ∧ (q.Split a → q.Split g) := by
  have k : (r.pre u.symm).Rel (t.pre v.symm) g a := by
    rw [RepBy.Rel, ← cancel_epi u.hom, ← Category.assoc, ← e]
    simpa using h.hom
  have Xr : (reps D).essImage X' := ⟨x,⟨r.iso.symm ≪≫ u⟩⟩
  have Yr : (reps D).essImage Y' := ⟨y,⟨t.iso.symm ≪≫ v⟩⟩
  constructor
  · exact fun hg => ⟨fun hc => k.mono.mp (hg.1 hc), fun hc => k.epi.mp (hg.2 hc)⟩
  · rintro ⟨ha,hb⟩; constructor <;> intro hc
    · have := k.mono.mpr (ha hc); exact Obj.splitMono Xr Yr _
    · have := k.epi.mpr (hb hc); exact Obj.splitEpi Yr _


variable {q h i}

def Desk.restrict (D : q.Desk h i) : D.u ⟶ D.v :=
  D.r.send D.t (q.ask h i W.sheet)

/-- If query passes at the target of a transaction, we obtain a VP splitting
after changing coefficients; conversely this splitting suffices. -/
lemma Desk.transfer (D : q.Desk h i) (hg : W.Loose (.clear _))
    {F : W.vp ⥤ V.vp} [F.Additive] {Y : Sh V.I V.T (Obj V.vp)}
    (hm : IsPMat V.rays Y) (hr : Reg Y (q.cut k (s.e i)))
    (t : Txn (Obj.change F) s.tm W.sheet Y) :
    (q.Pass (q.ask k (s.e i) Y) → q.Split (F.map D.restrict)) ∧
      (q.Split (F.map D.restrict) → q.Split (q.ask k (s.e i) Y)) := by
  have p := W.isPMatG (.clear _) W.seed_valid
  have d := t.descends s.rays p.toIsWeak hm.toIsWeak p.conc_high
    (regular_singleton.mpr (q.reg h hg i)) (regular_singleton.mpr hr)
    (by simp [q.cut_step h i s k])
  unfold ask
  rw [← q.d_step i s]
  exact q.by_rep ((D.r.rel_send D.t (q.ask h i W.sheet)).change F) _ _ (t.qslot_π d _)

end Transfer
end Query
end WX
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
