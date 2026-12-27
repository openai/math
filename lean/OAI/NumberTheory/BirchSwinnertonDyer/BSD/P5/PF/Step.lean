module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.PF.Wire
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# Lifting and comparing one step

A policy `s` is the prescription "include at the top increased by
pad; project along the A decrease onto the B decrease; project
along the R decrease onto the starting twist". The relation `Runs`
on input and output sections does not require constructing projectors
or proving uniqueness; it plays well with restricting to a slot and
with increasing the starting twist.

Under geometric hypotheses we lift globally, at the cost of a
center increase by two guards. On a root slot apart from both guards
the policy still characterizes the action. There we compare with a
second policy differing negligibly in all parameters (in the sense
of `Near`); the outputs are at rank distance bounded by that of
the inputs plus small errors relative to spectator lengths.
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

/-- Projection step. -/
structure Plan where
  pad : Cut Mix
  a : Cut Mix
  b : Cut Mix
  r : Cut Mix

/-- Two fees. -/
structure Bill where
  first : Cut Pole
  next : Cut Pole

variable {I : Type} [Fintype I] [LinearOrder I]
variable {C : Type*} [Category* C] [Abelian C] [LengthInf C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {X : Sh I (Tw I) C} {c : ℝ}
namespace Pair

variable (v : Pair I)

/-- The upper twist. -/
abbrev top (s : Plan) (d : Tw I) := d + (v.cut s.pad).val

lemma le_top {I : Type} [Fintype I] [LinearOrder I] (v : Pair I)
    (s : Plan) (d : Tw I) : d ≤ v.top s d :=
  le_add_of_nonneg_right (v.cut s.pad).property

lemma top_mono {I : Type} [Fintype I] [LinearOrder I] (v : Pair I)
    (s : Plan) {d e} (j : d ≤ e) : v.top s d ≤ v.top s e :=
  add_le_add j le_rfl

end Pair


variable {B : C}

/-- Factors through an alcove. -/
def From (e : Tw I) {d : Tw I} (x : B ⟶ Alcove X d) : Prop :=
  ∃ j : e ≤ d, ∃ y, y ≫ up X j = x

namespace From
variable {d e : Tw I} {x : B ⟶ Alcove X d}

lemma of_up {I : Type} [Fintype I] [LinearOrder I]
    {C : Type*} [Category* C] [Abelian C] [LengthInf C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Tw I) C} {B : C} {d e : Tw I}
    (j : e ≤ d) (y : B ⟶ Alcove X e) : From e (y ≫ up X j) :=
  ⟨j,y,rfl⟩

lemma comp {I : Type} [Fintype I] [LinearOrder I]
    {C : Type*} [Category* C] [Abelian C] [LengthInf C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Tw I) C} {B : C} {d e : Tw I} {x : B ⟶ Alcove X d}
    (h : From e x) {A} (f : A ⟶ B) : From e (f ≫ x) := by
  obtain ⟨j,y,rfl⟩ := h
  exact ⟨j,f ≫ y,Category.assoc ..⟩

lemma raise {I : Type} [Fintype I] [LinearOrder I]
    {C : Type*} [Category* C] [Abelian C] [LengthInf C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Tw I) C} {B : C} {d e : Tw I} {x : B ⟶ Alcove X d}
    (h : From e x) {d'} (j : d ≤ d') : From e (x ≫ up X j) := by
  obtain ⟨k,y,rfl⟩ := h
  exact ⟨k.trans j,y,by rw [Category.assoc,up_up]⟩

lemma mono {I : Type} [Fintype I] [LinearOrder I]
    {C : Type*} [Category* C] [Abelian C] [LengthInf C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Tw I) C} {B : C} {d e : Tw I} {x : B ⟶ Alcove X d}
    (h : From e x) {e'} (k : e ≤ e') (j : e' ≤ d) : From e' x := by
  obtain ⟨_,y,rfl⟩ := h
  exact ⟨j,y ≫ up X k,by rw [Category.assoc,up_up]⟩

lemma mark {I : Type} [Fintype I] [LinearOrder I]
    {C : Type*} [Category* C] [Abelian C] [LengthInf C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Tw I) C} {B : C} {d e : Tw I} {x : B ⟶ Alcove X d}
    (h : From e x) (p : Cut (Tw I)) : From e (x ≫ atCut X p d) := by
  obtain ⟨j,y,rfl⟩ := h
  exact ⟨j,y ≫ atCut X p _,by rw [Category.assoc, ← up_atCut, Category.assoc]⟩

lemma raise_sub {p : Cut (Tw I)} (h : From (d-p.val) x) {d'} (j : d ≤ d') :
    From (d'-p.val) (x ≫ up X j) :=
  (h.raise j).mono (sub_le_sub j le_rfl) (sub_le_self _ p.property)

lemma image_le_bank {I : Type} [Fintype I] [LinearOrder I]
    {C : Type*} [Category* C] [Abelian C] [LengthInf C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Tw I) C} {B : C} {d : Tw I}
    {v : Pair I} {K} {p : Cut Mix} {y : B ⟶ Alcove (Post X v.i K) d}
    (h : From (d - (v.cut p).val) y) :
    imageSubobject y ≤ bank X v K d p := by
  obtain ⟨_,_,rfl⟩ := h
  exact imageSubobject_comp_le ..

end From

def Runs (v : Pair I) (s : Plan) {d} (x z : B ⟶ Alcove X d) : Prop :=
  ∃ y : B ⟶ Alcove X (v.top s d),
    From (v.top s d - (v.cut s.a).val) (x ≫ up X (v.le_top s _) - y) ∧
    From (v.top s d - (v.cut s.b).val) y ∧
    From (v.top s d - (v.cut s.r).val) (y - z ≫ up X (v.le_top s _))

namespace Runs

variable {v : Pair I} {s : Plan} {d : Tw I} {x z : B ⟶ Alcove X d}

lemma comp (h : Runs v s x z) {A} (f : A ⟶ B) : Runs v s (f ≫ x) (f ≫ z) := by
  obtain ⟨y,a,b,r⟩ := h
  refine ⟨f ≫ y, ?_, b.comp f, ?_⟩
  · rw [Category.assoc, ← Preadditive.comp_sub]
    exact a.comp f
  · rw [Category.assoc, ← Preadditive.comp_sub]
    exact r.comp f

lemma raise (h : Runs v s x z) {e} (j : d ≤ e) : Runs v s (x ≫ up X j) (z ≫ up X j) := by
  obtain ⟨y,a,b,r⟩ := h
  have k := v.top_mono s j
  refine ⟨_, ?_, b.raise_sub k, ?_⟩
  · simpa only [Preadditive.sub_comp,Category.assoc,up_up] using a.raise_sub k
  · simpa only [Preadditive.sub_comp,Category.assoc,up_up] using r.raise_sub k

lemma mark (h : Runs v s x z) (p : Cut (Tw I)) :
    Runs v s (x ≫ atCut X p _) (z ≫ atCut X p _) := by
  obtain ⟨y,a,b,r⟩ := h
  refine ⟨_, ?_, b.mark p, ?_⟩
  · simpa only [Preadditive.sub_comp,Category.assoc,up_atCut] using a.mark p
  · simpa only [Preadditive.sub_comp,Category.assoc,up_atCut] using r.mark p

end Runs

/-- A plan's fees, splitting geometry and packet condition. -/
structure Funded (s : Plan) (g : Bill) (m : ℝ) : Prop where
  ab : heft s.a.val + heft s.b.val = m + heft s.pad.val
  r : heft s.r.val = m
  guard {I : Type} (v : Pair I) :
    Toll v.i (v.cut s.a) (v.cut s.b) g.first
  guard_pad {I : Type} (v : Pair I) :
    Toll v.i (v.cut s.pad) (v.cut s.r) g.next
  first_null : s.pad.val.1 - s.a.val.1 - s.b.val.1 ∈ nulls Seam
  next_null : s.r.val.1 ∈ nulls Seam

def Bill.fee (g : Bill) := g.first + g.next

structure Bill.Fresh (g : Bill) (K : Cut Pole) : Prop where
  first : apart g.first.val K.val
  next : apart g.next.val K.val

theorem Desk.lift (h : Desk X c) (v : Pair I)
    {s g} {d e : Tw I} (x : B ⟶ Alcove X d) (j : d ≤ e)
    (eq : e = d + Twist.unary v.i g.fee.val) (n : d.Null)
    (f : Funded s g (d.width v.j)) :
    ∃ z, Runs v s (x ≫ up X j) z := by
  let d' := d + (unaryCut v.i g.first).val
  have j₁ : d ≤ d' := le_add_of_nonneg_right (unaryCut v.i g.first).property
  have eq' : d' + (unaryCut v.i g.next).val = e := by simp [eq,d',Bill.fee,add_assoc]
  have j₂ : d' ≤ e := (le_add_of_nonneg_right (unaryCut v.i g.next).property).trans_eq eq'

  have n₁ : d'.Null := by simpa [Twist.Null,d']
  have n₂ : e.Null := by simpa [Twist.Null,eq]
  have eq₁ : v.top s d' - (v.cut s.a).val - (v.cut s.b).val =
      d' + v.act (s.pad.val - s.a.val - s.b.val) := by
    simp only [Pair.top,Pair.val_cut,map_sub]; abel
  obtain ⟨a,b,t⟩ := h.lift_guard (f.guard v)
      (x ≫ up X (v.le_top s _)) (v.top_mono s j₁)
      (by unfold Pair.top; dsimp only [d']; exact le_of_eq (by abel))
      (eq₁.symm ▸ n₁.add (v.act_null f.first_null)) (i := v.j)
      (by simp [d',v.ne]; linarith [f.ab])
  let y := b ≫ up X (v.chop_le _ s.b)
  have a_step : From (v.top s d' - (v.cut s.a).val)
      (x ≫ up X (v.le_top s _) ≫ up X (v.top_mono s j₁) - y) :=
    ⟨_,a,eq_sub_iff_add_eq.mpr (t.trans (Category.assoc ..))⟩
  have eq₂ : v.top s e - (v.cut s.pad).val = e := add_sub_cancel_right ..
  obtain ⟨z',r,t'⟩ := h.lift_guard (f.guard_pad v) y (v.top_mono s j₂)
      (by unfold Pair.top; rw [← eq']; exact le_of_eq (by abel))
      (by rw [eq₂]; exact n₂.sub (v.act_null f.next_null)) (i := v.j)
      (by simp [f.r,eq,v.ne])
  have k := v.top_mono s j₂
  refine ⟨z' ≫ up X eq₂.le, y ≫ up X k, ?_, ?_, ?_⟩
  · simpa only [Preadditive.sub_comp,Category.assoc,up_up] using a_step.raise_sub k
  · exact (From.of_up (v.chop_le ..) b).raise_sub k
  · refine ⟨v.chop_le ..,r,?_⟩
    rw [eq_sub_iff_add_eq, add_comm, Category.assoc, up_up]
    exact t'

/-- Two-summand decomposition, stable up to rank. -/
private lemma compare_aux {C : Type*} [Category* C] [Abelian C] [LengthInf C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C] {B : C}
    {D : C} {x z x' z' : B ⟶ D} {a b a' b' : Subobject D}
    (d : Disjoint a b)
    (i : imageSubobject (x-z) ≤ a) (j : imageSubobject z ≤ b)
    (i' : imageSubobject (x'-z') ≤ a') (j' : imageSubobject z' ≤ b') :
    erk (z-z') ≤ erk (x-x') + edefect a' a + edefect b' b := by
  let q := imageSubobject (z-z')
  have e (m : Subobject D) (f : B ⟶ D) :
      erk (f ≫ m.proj) = edefect (imageSubobject f) m := by
    rw [erk_comp_eq_edefect, Subobject.kernel_proj]
  have sub (m : Subobject D) (f g : B ⟶ D) :
      edefect (imageSubobject (f-g)) m ≤
      edefect (imageSubobject f) m + edefect (imageSubobject g) m := by
    rw [← e, ← e, ← e, Preadditive.sub_comp]
    exact erk_sub_le ..
  have ia : edefect q a ≤ erk (x-x') + edefect a' a := by
    rw [show q = imageSubobject ((x-x') - ((x-z) - (x'-z'))) from
      congrArg (fun f => imageSubobject f) (show z-z' = (x-x') - ((x-z) - (x'-z')) by abel)]
    apply (sub ..).trans
    refine add_le_add (edefect_le_esize ..) ((sub ..).trans ?_)
    rw [edefect_of_le i,zero_add]
    exact edefect_mono_left i' _
  have ib : edefect q b ≤ edefect b' b :=
    (sub ..).trans (by rw [edefect_of_le j,zero_add]; exact edefect_mono_left j' _)
  change esize q ≤ _
  simpa only [inf_idem,d.eq_bot,edefect_bot] using (edefect_inf_le q q a b).trans (add_le_add ia ib)

private lemma Runs.board {v : Pair I} {K : Cut Pole} {s : Plan}
    {d e} (r : Cut Mix)
    {x z : B ⟶ Alcove (Post X v.i K) d}
    (h : Runs v s x z) (j : d ≤ e)
    (t : v.top s d = e - (v.cut r).val) :
    ∃ y,
      imageSubobject (x ≫ up (Post X v.i K) j - y) ≤ bank X v K e (r+s.a) ∧
      imageSubobject y ≤ bank X v K e (r+s.b) ∧
      imageSubobject (y - z ≫ up (Post X v.i K) j) ≤ bank X v K e (r+s.r) ∧
      imageSubobject (z ≫ up (Post X v.i K) j) ≤ bank X v K e (r+s.pad) := by
  have k : v.top s d ≤ e := t ▸ v.chop_le ..
  obtain ⟨y,a,b,p⟩ := h
  refine ⟨y ≫ up (Post X v.i K) k, From.image_le_bank ?_,
    From.image_le_bank ?_, From.image_le_bank ?_, From.image_le_bank ?_⟩
  · rw [v.chop_add, ← t]; simpa only [Preadditive.sub_comp, Category.assoc, up_up] using a.raise k
  · rw [v.chop_add, ← t]; exact b.raise k
  · rw [v.chop_add, ← t]; simpa only [Preadditive.sub_comp, Category.assoc, up_up] using p.raise k
  · rw [v.chop_add, ← t, Pair.top, add_sub_cancel_right]
    exact .of_up ..


structure Plan.Near (K : Cut Pole) (s t : Plan) (u : ℝ) : Prop where
  pad : PF.Near K s.pad t.pad u
  a : PF.Near K s.a t.a u
  b : PF.Near K s.b t.b u
  r : PF.Near K s.r t.r u

theorem Desk.compare (h : Desk X c) (v : Pair I)
    {K : Cut Pole} {s t : Plan} {g} {u : ℝ}
    {d : Tw I} (n : d.Null) (f : Funded s g (d.width v.j)) (fresh : g.Fresh K)
    (w : Plan.Near K s t u)
    {x z x' z' : B ⟶ Alcove (Post X v.i K) d}
    (hs : Runs v s x z)
    (ht : Runs v t x' z') :
    erk (z - z') ≤ erk (x - x') + ENNReal.ofReal (v.factor K c d * (8*u)) := by
  let e := d + (v.cut (s.pad + t.pad)).val
  have j : d ≤ e := le_add_of_nonneg_right (v.cut _).property
  have eq : e.width v.j = d.width v.j + (heft s.pad.val + heft t.pad.val) := by
    simp [e]
  have eq' : v.factor K c e = v.factor K c d := by
    simp only [Pair.factor,e,Pair.val_cut,v.act_others]
  have clean : v.Clean e := v.clean_add (SeamTuple.Null.nullOn n _) _
  obtain ⟨y,a,b,r,p⟩ := hs.board t.pad j (by simp [e,Pair.top]; abel)
  obtain ⟨y',a',b',r',p'⟩ := ht.board s.pad j (by simp [e,Pair.top]; abel)

  have m : Mono (up (Post X v.i K) j) :=
    up_mono (h.postReg v K (s.pad+t.pad)) j le_rfl
  let cost := v.factor K c d * (u+u)
  have bd {p q} (w' : Near K p q u) :
      edefect (bank X v K e (s.pad+q)) (bank X v K e (t.pad+p)) ≤ ENNReal.ofReal cost := by
    unfold cost
    rw [← eq']
    exact (h.defects v K clean (w.pad.symm.add w')).2
  have j₁ := compare_aux (h.bank_disjoint_more v K (f.guard v) fresh.first clean t.pad
    (by rw [eq,f.ab]; linarith)) a b a' b'
  have j₂ := compare_aux (h.bank_disjoint_more v K (f.guard_pad v) fresh.next clean t.pad
    (by rw [eq,f.r]; linarith)).symm r p r' p'
  rw [← Preadditive.sub_comp, erk_comp_mono] at j₁ j₂
  have cost_nn : 0 ≤ cost := mul_nonneg (v.factor_nn K d h.nn) (add_nonneg w.a.nn w.a.nn)
  refine j₂.trans ((add_le_add (add_le_add
    (j₁.trans (add_le_add (add_le_add le_rfl (bd w.a)) (bd w.b))) (bd w.r)) (bd w.pad)).trans ?_)
  simp only [add_assoc]
  rw [show v.factor K c d * (8*u) = cost+(cost+(cost+cost)) by unfold cost; ring,
    ENNReal.ofReal_add cost_nn (by positivity),
    ENNReal.ofReal_add cost_nn (by positivity),
    ENNReal.ofReal_add cost_nn cost_nn]
end BSD.P5.PF

end OAI.NumberTheory.BirchSwinnertonDyer
