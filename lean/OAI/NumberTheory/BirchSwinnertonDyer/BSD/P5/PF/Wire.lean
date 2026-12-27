module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CutCalc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Allowance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.PF.Guard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlaceAtlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Isolated

/-!
# Slot sections for one seam
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P5.PF
open SharedCat P2

attribute [local instance] Abelian.hasFiniteBiproducts
-- keep uniform ambient instance hypotheses

abbrev Tw (I : Type) := Twist I Pole Seam
abbrev Mix := Seam × Pole

/-- One pair, ordered leaf towards root. -/
structure Pair (I : Type) where
  j : I
  i : I
  ne : j ≠ i

variable {I : Type} [Fintype I] [LinearOrder I]
variable {C : Type*} [Category* C] [Abelian C] [LengthInf C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {X : Sh I (Tw I) C} {c : ℝ}

structure Desk (X : Sh I (Tw I) C) (c : ℝ) : Prop
    extends Priced X (LocalLen.gauge C) c where
  nn : 0 ≤ c
  sheaf : ((atlas Pole).rays I Seam).IsSheaf X

def heft : Mix →+o ℝ where
  toFun p := mass p.1 + mass p.2
  monotone' := fun _ _ h => add_le_add (mass.monotone' h.1) (mass.monotone' h.2)
  map_zero' := by simp
  map_add' := by intros; simpa only [Prod.fst_add,Prod.snd_add,map_add] using add_add_add_comm ..

def poleMix (P : Cut Pole) : Cut Mix :=
  ⟨(0,P.val),le_rfl,P.property⟩

def seamMix (S : Cut Seam) : Cut Mix :=
  ⟨(S.val,0),S.property,le_rfl⟩

@[simp] lemma heft_pair (s p) : heft (s,p) = mass s + mass p := rfl

@[simp] lemma heft_poleMix (p) : heft (poleMix p).val = mass p.val := by
  simp [poleMix]

@[simp] lemma heft_seamMix (s) : heft (seamMix s).val = mass s.val := by
  simp [seamMix]

namespace Pair
variable (v : Pair I)

def act : Mix →+o Tw I where
  toFun p := Twist.pair v.j v.i p.1 + Twist.unary v.j p.2
  monotone' := fun _ _ h => add_le_add (Twist.pair_mono _ _ h.1) (Twist.unary_mono _ h.2)
  map_zero' := by simp
  map_add' := by intros; simp; abel

def cut (p : Cut Mix) : Cut (Tw I) := ⟨v.act p.val, map_nonneg _ p.property⟩

section
omit [Fintype I] [LinearOrder I]

lemma act_apply (p) :
    v.act p = Twist.pair v.j v.i p.1 + Twist.unary v.j p.2 := rfl



@[simp] lemma val_cut (p) : (v.cut p).val = v.act p.val := rfl

@[simp] lemma cut_poleMix (p) : v.cut (poleMix p) = unaryCut v.j p :=
  Subtype.ext (by simp [poleMix,act_apply])

@[simp] lemma cut_seamMix (s) : v.cut (seamMix s) = seamCut v.j v.i s :=
  Subtype.ext (by simp [seamMix,act_apply])

end

@[simp] lemma act_width {I : Type} [Fintype I] [LinearOrder I] (v : Pair I)
    (p) : (v.act p).width v.j = heft p := by
  cases p; simp [act_apply,v.ne]

lemma act_width_ne {I : Type} [Fintype I] [LinearOrder I] (v : Pair I)
    {k} (hi : k ≠ v.i) (hj : k ≠ v.j) (p) : (v.act p).width k = 0 := by
  simp [act_apply,hi,hj]

lemma act_nullOn (p) : (v.act p).seam.NullOn (Finset.univ.erase v.i) := by
  intro x hx y hy
  simp [act_apply,SeamTuple.pair_apply,(Finset.mem_erase.mp hx).1,(Finset.mem_erase.mp hy).1]

lemma act_null {I : Type} [Fintype I] [LinearOrder I] (v : Pair I)
    {p} (hn : p.1 ∈ nulls Seam) : (v.act p).Null := by
  intro x y
  simp [act_apply,SeamTuple.pair_apply]
  split_ifs <;> simp [hn]

def others (w : I → ℝ) : ℝ :=
  ∏ k ∈ (Finset.univ.erase v.i).erase v.j, max (w k) 0

lemma others_nn (w) : 0 ≤ v.others w := Finset.prod_nonneg (fun _ _ => le_max_right ..)

lemma act_others (w : Tw I) (p) : v.others (w + v.act p).width = v.others w.width :=
  Finset.prod_congr rfl fun _ hk => by
    rw [Twist.width_add, Pi.add_apply, v.act_width_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1, add_zero]

end Pair


abbrev Post (X : Sh I (Tw I) C) (i : I) (K : Cut Pole) :=
  QSlot X [unaryCut i K]

/-- Fee at i, allowing the second cut to be additive. -/
inductive Toll (i : I) (p : Cut (Tw I)) : Cut (Tw I) → Cut Pole → Prop
  | single {q g} (r : FrameRule p q (unaryCut i g)) : Toll i p q g
  | add {q g q' g'} (a : Toll i p q g) (b : Toll i p q' g') : Toll i p (q+q') (g+g')

namespace Desk

open QSlot
variable (h : Desk X c)
include h

lemma reg (p) : Reg X p := h.frame.reg h.sheaf p

lemma evalIso (d : Tw I) (p : Cut (Tw I)) (i : I) (hn : (d - p.val).Null)
    (w : (d - p.val).width i = 0) : IsIso (atCut X p d) := by
  have n := h.agrees.vanishes_null (SeamTuple.Null.nullOn hn _) (Finset.mem_univ i) w
  have e k := (LocalLen.gauge_faithful (D := C)).betti_nil_zero h.works (n k)
  exact (h.reg p).iso_sections ((e 0).of_iso (Γzero ..).symm) (e 1)

lemma save {m p q g} (hg : Toll m p q g) :
    Saves (QSlot X [p]) q (unaryCut m g) := by
  induction hg with
  | single r =>
    have j := (h.frame.regular_pair h.sheaf r).subperm (List.Perm.swap ..).subperm
    intro _ _ _ x
    exact Saves.single j.head
      (h.sheaf.killed_qslot j ((h.frame.guard r).perm (.swap ..))) x
  | @add a b s t _ _ j k =>
    rw [show unaryCut m (b+t) = unaryCut m b + unaryCut m t from
      Subtype.ext (by simp)]
    exact Saves.add j k

lemma lift_guard
    {B : C} {m p q g}
    (hg : Toll m p q g)
    {d e : Tw I}
    (x : B ⟶ Alcove X d) (j : d ≤ e) (j' : d + (unaryCut m g).val ≤ e)
    (hn : (e - p.val - q.val).Null)
    {i : I} (w : (e - p.val - q.val).width i = 0) :
    ∃ y z,
      y ≫ up X (sub_le_self e p.property) +
      z ≫ up X (sub_le_self e q.property) = x ≫ up X j :=
  by
    rw [sub_right_comm] at hn w
    obtain ⟨z,y,hy⟩ := PF.lift_guard (h.reg _) (h.save hg) x j j' (h.evalIso _ _ _ hn w)
    exact ⟨y,z,(add_comm ..).trans hy⟩


lemma post_iso (i : I) {K G : Cut Pole} (fresh : apart K.val G.val)
    (d e : Tw I) (j : d ≤ e) (eq : d = e - (unaryCut i G).val) :
    IsIso (up (Post X i K) j) := by
  subst d
  unfold Post
  exact iso_sub ((h.frame.regular_single h.sheaf _).iso_of_mem h.sheaf
    List.mem_cons_self (h.frame.cr i fresh) e)

lemma postReg_s (v : Pair I) (K s) : Reg (Post X v.i K) (seamCut v.j v.i s) := by
  rw [← seamCut_rev]
  exact (h.frame.regular_contact h.sheaf (.seam v.ne.symm _ _)).head

lemma postReg (v : Pair I) (K) (m : Cut Mix) :
    Reg (Post X v.i K) (v.cut m) := by
  let s : Cut Seam := ⟨m.val.1,m.property.1⟩
  let p : Cut Pole := ⟨m.val.2,m.property.2⟩
  rw [show v.cut m = seamCut v.j v.i s + unaryCut v.j p from rfl]
  unfold Post
  exact (h.postReg_s v K s).add (h.frame.regular_contact h.sheaf (.unary v.ne p K)).head

lemma reach (v : Pair I) (K : Cut Pole) {p g : Cut Mix}
    (hg : FrameRule (v.cut p) (unaryCut v.i K) (v.cut g)) :
    Killed (QSlot (Post X v.i K) [v.cut p]) (v.cut g) :=
  h.frame.killed_pair h.sheaf hg

omit h in
private lemma smaller {x y z : Cut Pole} (a : apart (x+y).val z.val) :
    apart x.val z.val :=
  fun v => (a v).imp_left fun e => le_antisymm
    ((le_add_of_nonneg_right (y.property v)).trans_eq e) (x.property v)

lemma toll_post (K : Cut Pole) {m p q g} (hg : Toll m p q g)
    (fresh : apart g.val K.val) :
    SlotAcyclic (RΓ (Post X m K)) [q,p] := by
  induction hg with
  | @single q g r =>
    refine SlotAcyclic.subperm (ps := [p,q]) ?_ (List.Perm.swap ..).subperm
    intro e
    exact (((h.frame.regular_single h.sheaf (unaryCut m K)).slot_rel_append
      [p,q]).app e).acyclic.mp (h.frame.paid r fresh e)
  | @add a b s t _ _ j k =>
    exact SlotAcyclic.add (j (smaller fresh)) (k (smaller (y := b) (by rwa [add_comm])))

lemma block (v : Pair I) (K : Cut Pole) {p q : Cut Mix} {g : Cut Pole}
    (hg : Toll v.i (v.cut p) (v.cut q) g)
    (fresh : apart g.val K.val) (d : Tw I) :
    IsIso (up (QSlot (Post X v.i K) [v.cut q]) (sub_le_self d (v.cut p).property)) := by
  have a := (h.toll_post K hg fresh).subperm (List.Perm.swap ..).subperm
  apply iso_sub (X := QSlot (Post X v.i K) [v.cut q]) (p := v.cut p)
  have s : ((atlas Pole).rays I Seam).IsSheaf (Post X v.i K) := h.sheaf.qslot [unaryCut v.i K]
  have rq : Regular (Post X v.i K) [v.cut q] :=
    regular_singleton.mpr (h.postReg v K q)
  have t := (s.iso_qslot_iff (q := v.cut p) rq).mpr a d
  exact t

lemma length (v : Pair I) (K : Cut Pole)
    (d : Tw I) (hn : d.seam.NullOn (Finset.univ.erase v.i)) :
    elen (Alcove (Post X v.i K) d) = ENNReal.ofReal
      (c * mass K.val * v.others d.width * max (d.width v.j) 0) := by
  have r := h.frame.regular_single h.sheaf (unaryCut v.i K)
  have e := (h.agrees.root (Finset.mem_univ v.i) K).betti_zero_null hn
  have t : elen (Alcove (Post X v.i K) d) ≠ ⊤ := h.toPriced.ok_slot r d
  rw [← ENNReal.ofReal_toReal t]
  congr 1
  refine (h.toPriced.len_slot r d).trans (e.trans ?_)
  rw [mul_assoc _ (v.others d.width)]
  congr 1
  exact (Finset.prod_erase_mul (Finset.univ.erase v.i)
    (fun k => max (d.width k) 0) (a := v.j) (by simp [v.ne])).symm

end Desk

variable (X) (v : Pair I) (K : Cut Pole)

namespace Pair


lemma chop_le {I : Type} [Fintype I] [LinearOrder I] (v : Pair I)
    (d : Tw I) (p) : d - (v.cut p).val ≤ d := sub_le_self _ (v.cut p).property

lemma chop_add {I : Type} [Fintype I] [LinearOrder I] (v : Pair I)
    (d : Tw I) (r p) : d - (v.cut (r+p)).val = d - (v.cut r).val - (v.cut p).val := by
  simp [sub_add_eq_sub_sub]

abbrev Clean (d : Tw I) := d.seam.NullOn (Finset.univ.erase v.i)

lemma clean_add {d} (n : v.Clean d) (p) : v.Clean (d + v.act p) := by
  intro x hx y hy
  simp only [Twist.seam_add,SeamTuple.add_apply]
  exact add_mem (n _ hx _ hy) (v.act_nullOn _ _ hx _ hy)

lemma clean_chop {d} (n : v.Clean d) (p) : v.Clean (d - (v.cut p).val) := by
  rw [val_cut,sub_eq_add_neg,← map_neg]
  exact v.clean_add n _

def factor (c : ℝ) (d : Tw I) : ℝ :=
  c * mass K.val * v.others d.width

lemma factor_nn (d : Tw I) (hc : 0 ≤ c) : 0 ≤ v.factor K c d :=
  mul_nonneg (mul_nonneg hc (map_nonneg mass K.property)) (v.others_nn _)

end Pair

def bank (d : Tw I) (p : Cut Mix) :=
  imageSubobject (up (Post X v.i K) (v.chop_le d p))

lemma bank_of_chop {C : Type*} [Category* C] [Abelian C] [LengthInf C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C] (X : Sh I (Tw I) C)
    (v : Pair I) (K : Cut Pole)
    (d) (p) {e} (j : e ≤ d) (eq : d - (v.cut p).val = e) :
    bank X v K d p = imageSubobject (up (Post X v.i K) j) := by
  subst e; rfl

lemma bank_add (d) (r p) :
    bank X v K d (r+p) =
    (bank X v K (d - (v.cut r).val) p).push (up (Post X v.i K) (v.chop_le d r)) := by
  rw [bank_of_chop X v K d _ ((v.chop_le _ _).trans (v.chop_le d r)) (v.chop_add ..)]
  simp only [bank, ← Subobject.push_top, ← Subobject.push_comp, up_up]

lemma bank_anti {C : Type*} [Category* C] [Abelian C] [LengthInf C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C] (X : Sh I (Tw I) C)
    (v : Pair I) (K : Cut Pole)
    (d) {p q} (j : p ≤ q) : bank X v K d q ≤ bank X v K d p := by
  have t : d - (v.cut q).val ≤ d - (v.cut p).val := sub_le_sub le_rfl (v.act.monotone' j)
  simpa only [bank, up_up] using imageSubobject_comp_le
    (up (Post X v.i K) t) (up _ (v.chop_le d p))

namespace Desk
variable {X} (h : Desk X c)
include h

lemma mono (d p) : Mono (up (Post X v.i K) (v.chop_le d p)) :=
  mono_sub (X := Post X v.i K) (p := v.cut p) (h.postReg v K p) d

lemma bank_size {d} (n : v.Clean d) (p) :
    esize (bank X v K d p) =
      ENNReal.ofReal (v.factor K c d * max (d.width v.j - heft p.val) 0) := by
  have := h.mono v K d p
  refine (erk_of_mono _).trans ((h.length v K _ (v.clean_chop n p)).trans ?_)
  rw [Pair.val_cut, sub_eq_add_neg, ← map_neg, v.act_others]
  simp [Pair.factor, sub_eq_add_neg]

lemma bank_guard {p g : Cut Mix}
    (hg : FrameRule (v.cut p) (unaryCut v.i K) (v.cut g)) (d) :
    bank X v K d g ≤ bank X v K d p := by
  obtain ⟨x,hx⟩ := lift_section (h.postReg v K p)
    (up (Post X v.i K) (v.chop_le d g)) (by
      rw [up_atCut, up_zero (h.reach v K hg) _ (sub_add_cancel ..).le, comp_zero])
  simpa only [bank,hx] using imageSubobject_comp_le x (up _ (v.chop_le d p))

omit h in
private theorem disjoint_aux {C : Type*} [Category* C] [Abelian C] [LengthInf C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {B D E : C} {f : B ⟶ E} {g : D ⟶ E}
    (m : Mono f) (n : Mono g)
    (h' : ∀ {A : C} (x : A ⟶ B) (y : A ⟶ D), x ≫ f = y ≫ g → x = 0) :
    Disjoint (imageSubobject f) (imageSubobject g) := by
  rw [imageSubobject_mono,imageSubobject_mono]
  intro s hs ht
  have z := h' (s.ofLEMk _ hs) (s.ofLEMk _ ht) (by simp)
  rw [← Subobject.mk_arrow s, le_bot_iff, Subobject.mk_eq_bot_iff_zero,
      ← Subobject.ofLEMk_comp hs, z, zero_comp]

lemma bank_disjoint {p q : Cut Mix} {g : Cut Pole}
    (hg : Toll v.i (v.cut p) (v.cut q) g)
    (fresh : apart g.val K.val) {d} (n : v.Clean d)
    (w : d.width v.j ≤ heft p.val + heft q.val) :
    Disjoint (bank X v K d p) (bank X v K d q) := by
  have z : IsZero (Alcove (Post X v.i K) (d - (v.cut p).val - (v.cut q).val)) := by
    apply elen_eq_zero.mp
    rw [h.length v K _ (v.clean_chop (v.clean_chop n p) q)]
    have : (d - (v.cut p).val - (v.cut q).val).width v.j ≤ 0 := by
      simpa [sub_sub] using sub_nonpos.mpr w
    rw [max_eq_right this, mul_zero, ENNReal.ofReal_zero]

  have aux : ∀ {A B : C} (f : A ⟶ B), IsIso f → Mono f := by
    intros; infer_instance
  exact disjoint_aux (h.mono v K d p) (h.mono v K d q) <|
    fun x y e => images_disjoint (h.postReg v K q) (q := v.cut p)
      (d := d) (aux _ (h.block v K hg fresh d)) z y x e.symm

lemma bank_disjoint_more {p q : Cut Mix} {g : Cut Pole}
    (hg : Toll v.i (v.cut p) (v.cut q) g)
    (fresh : apart g.val K.val) {d} (n : v.Clean d)
    (r : Cut Mix)
    (w : d.width v.j - heft r.val ≤ heft p.val + heft q.val) :
    Disjoint (bank X v K d (r+p)) (bank X v K d (r+q)) := by
  have t := h.bank_disjoint v K hg fresh (v.clean_chop n r) (by simpa using w)
  have := h.mono v K d r
  rw [bank_add,bank_add,disjoint_iff, ← Subobject.push_inf,
    disjoint_iff.mp t, Subobject.push_bot]


lemma defect_of_le {p q : Cut Mix} {d} (n : v.Clean d)
    (j : bank X v K d q ≤ bank X v K d p)
    {s} (nn : 0 ≤ s) (t : heft q.val ≤ heft p.val + s) :
    edefect (bank X v K d p) (bank X v K d q) ≤ ENNReal.ofReal (v.factor K c d * s) := by
  apply (ENNReal.add_le_add_iff_left
    (show esize (bank X v K d q) ≠ ∞ by rw [h.bank_size v K n]; exact ENNReal.ofReal_ne_top)).mp
  rw [esize_add_edefect, sup_eq_left.mpr j,
    h.bank_size v K n, h.bank_size v K n,
    ← ENNReal.ofReal_add (mul_nonneg (v.factor_nn K d h.nn) (le_max_right ..))
      (mul_nonneg (v.factor_nn K d h.nn) nn), ← mul_add]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (v.factor_nn K d h.nn)
  rw [← max_add_add_right]
  exact max_le_max (by linarith) (by linarith)

end Desk


/-- Negligible-cost change of a decrease at a root stroke. Each atomic
comparison is one-sided by order or coverage. -/
inductive Near (K : Cut Pole) : Cut Mix → Cut Mix → ℝ → Prop
  | inc {p q} (h : p ≤ q) {s : ℝ} (nn : 0 ≤ s) (gap : heft q.val ≤ heft p.val + s) :
      Near K p q s
  | covers {p q}
      (g : ∀ {I : Type} (v : Pair I),
        FrameRule (v.cut p) (unaryCut v.i K) (v.cut q))
      {s : ℝ} (nn : 0 ≤ s) (gap : heft q.val ≤ heft p.val + s) :
      Near K p q s
  | symm {p q s} (h : Near K p q s) : Near K q p s
  | trans {p q r s t} (h : Near K p q s) (j : Near K q r t) : Near K p r (s+t)
  | plus (r) {p q s} (h : Near K p q s) : Near K (r+p) (r+q) s

namespace Near
variable {K} {p q p' q' : Cut Mix} {s t : ℝ}

lemma refl (K p) : Near K p p 0 := .inc le_rfl le_rfl (by simp)

lemma nn (h : Near K p q s) : 0 ≤ s := by
  induction h <;> positivity

lemma mono (h : Near K p q s) (hst : s ≤ t) : Near K p q t := by
  rw [← add_sub_cancel s t]
  exact h.trans (.inc le_rfl (sub_nonneg.mpr hst) (by linarith))


lemma plus_right (h : Near K p q s) (r) : Near K (p+r) (q+r) s := by
  simpa only [add_comm r] using h.plus r

lemma add (h : Near K p q s) (j : Near K p' q' t) :
    Near K (p+p') (q+q') (s+t) :=
  (h.plus_right p').trans (j.plus q)

end Near

variable {X}

lemma Desk.defects (h : Desk X c) {d} (n : v.Clean d)
    {p q : Cut Mix} {s} (j : Near K p q s) :
    edefect (bank X v K d p) (bank X v K d q) ≤ ENNReal.ofReal (v.factor K c d * s) ∧
    edefect (bank X v K d q) (bank X v K d p) ≤ ENNReal.ofReal (v.factor K c d * s) := by
  induction j generalizing d with
  | inc l nn gap =>
    have e := bank_anti X v K d l
    exact ⟨h.defect_of_le v K n e nn gap,(edefect_of_le e).le.trans bot_le⟩
  | covers g nn gap =>
    have e := h.bank_guard v K (g v) d
    exact ⟨h.defect_of_le v K n e nn gap,(edefect_of_le e).le.trans bot_le⟩
  | symm _ ih => exact (ih n).symm
  | trans j k ij ik =>
    rw [mul_add, ENNReal.ofReal_add (mul_nonneg (v.factor_nn K d h.nn) j.nn)
      (mul_nonneg (v.factor_nn K d h.nn) k.nn)]
    constructor
    · exact (edefect_triangle ..).trans (add_le_add (ij n).1 (ik n).1)
    · rw [add_comm]
      exact (edefect_triangle ..).trans (add_le_add (ik n).2 (ij n).2)

  | plus r _ ih =>
    have := h.mono v K d r
    have eq : v.factor K c (d - (v.cut r).val) = v.factor K c d := by
      rw [Pair.val_cut, sub_eq_add_neg, ← map_neg,
        Pair.factor, v.act_others]; rfl
    rw [bank_add, bank_add, edefect_push_of_mono, edefect_push_of_mono, ← eq]
    exact ih (v.clean_chop n r)

end BSD.P5.PF

end OAI.NumberTheory.BirchSwinnertonDyer
