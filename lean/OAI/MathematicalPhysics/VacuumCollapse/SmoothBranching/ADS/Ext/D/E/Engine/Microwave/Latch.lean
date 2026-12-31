module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Stencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Flame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount

/-!
# The foil latch

Digit bookkeeping for optical control. Uses Stencil. This file treats
cash/echo as uninterpreted digits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Latch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open Place

open scoped Classical

variable [Request] [Design] [Forecast] {m : Menu} [Zoom]
variable {h : K} (S : Stencil h)
variable (d : Date m) (p : Pixel m) (i : Part)

abbrev node := Node.root (Job.star d p)

abbrev ray := (node d p).ray i

def sign (x : Chit m K) := x (d,.head)

def pair (x : Chit m K) := (x (d,.cash),x (d,.echo))

def foil (x : Chit m K) (t : Tag) := x (d,.foil t)

def pick (x : Chit m K) (t : Tag) := sign d x * foil d x t

def Seal (x : Chit m K) : Prop :=
  CartInt x ∧ (sign d x = 1 ∨ sign d x = -1) ∧
    (∀ j, j.1 ≠ d → x j = 0) ∧ x (d,.knot) = 0 ∧ x (d,.tick) = 0 ∧
    (ray d p i).Visible x

def Permit (x : Chit m K) : Prop :=
  Seal d p i x ∧ ∀ t, pick d x t ∈ S.set

def weight (x : Chit m K) := ∏ t, (if i = dims.badge t then S.wt (pick d x t) else 1)

def button (x : Chit m K) := if Permit S d p i x then weight S d i x else 0

section Lift

variable {A R : Type} [Reps A R] {U : Set A}

omit [Request] [Design] [Forecast] [Zoom] in
lemma all {I : Type} [Finite I] {f : A → I → Prop}
    (h : ∀ i, LiftsOn (fun a => f a i) U) :
    LiftsOn (fun a => ∀ i, f a i) U := by
  have g (s : Finset I) : LiftsOn (fun a => ∀ i ∈ s, f a i) U := by
    induction s using Finset.induction_on with
    | empty => simp; exact .const _
    | insert i _ _ ih => simpa using (h i).and ih
  let := Fintype.ofFinite I
  simpa using g Finset.univ

omit [Request] [Design] [Forecast] in
lemma le_test {f g : A → K} (hf : LiftsOn f U) (hg : LiftsOn g U)
    (i : ∀ z ∈ U, IntK (f z)) (j : ∀ z ∈ U, IntK (g z)) :
    LiftsOn (fun z => f z ≤ g z) U := by
  simp only [← min_eq_left_iff]
  refine (hf.min hg).eq_cartInt hf (fun z hz => cartInt_k.mpr ?_)
    (fun z hz => cartInt_k.mpr (i z hz))
  rcases min_choice (f z) (g z) with e|e <;> rw [e]
  · exact i z hz
  · exact j z hz

variable {x : A → Chit m K} (hl : LiftsOn x U)
variable (hi : ∀ z ∈ U, CartInt (x z))
include hl hi

lemma seal_lift : LiftsOn (fun z => Seal d p i (x z)) U := by
  have eq (j) {a} (ha : IntK a) :=
    (hl.apply j).eq_cartInt (.const a)
      (fun z hz => cartInt_pi.mp (hi z hz) j) (fun _ _ => cartInt_k.mpr ha)
  exact .and ((LiftsOn.const True).congr fun z hz => (eq_true (hi z hz)).symm)
    (.and ((eq _ .one).or (eq _ IntK.one.neg)) (.and
      (all fun j => (LiftsOn.const _).imp (eq j .zero))
      (.and (eq _ .zero) (.and (eq _ .zero)
        (all fun j => (LiftsOn.const _).imp (eq j .zero))))))

lemma button_lift : LiftsOn (fun z => button S d p i (x z)) U := by
  have pl t : LiftsOn (fun z => pick d (x z) t) U :=
    (hl.apply _).mul (hl.apply _)
  have pn t z hz : IntK (pick d (x z) t) :=
    .mul (cartInt_k.mp (cartInt_pi.mp (hi z hz) _))
      (cartInt_k.mp (cartInt_pi.mp (hi z hz) _))
  refine LiftsOn.if_then_else (P := fun z => Permit S d p i (x z))
    ((seal_lift d p i hl hi).and (all fun t =>
     ((LiftsOn.const True).congr fun z hz => (eq_true (pn t z hz)).symm).and
      ((le_test (.const _) (pl t) (fun _ _ => .zero) (pn t)).and
        (le_test (pl t) (.const _) (pn t) (fun _ _ => S.int)))))
    (f := fun z => weight S d i (x z)) ?_ (.const 0)
  unfold weight
  generalize Finset.univ (α := Tag) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert t s ht ih =>
    simp only [Finset.prod_insert ht]
    exact .mul ((LiftsOn.const _).if_then_else
      (S.lift.comp (pl t) fun z hz => cartInt_k.mpr (pn t z hz)) (.const _)) ih

end Lift

lemma button_price (x) : Price 0 (button S d p i x) := by
  unfold button
  split
  · rename_i h
    simpa only [weight, Finset.sum_const_zero] using
      Price.prod (s := Finset.univ) (f := fun t => if i = dims.badge t then
        S.wt (pick d x t) else 1) (P := fun _ => 0) (fun t _ => by
          split
          · exact S.wt_price (h.2 t).1
          · exact .one)
  · exact .zero

lemma weight_badge (t) (x) :
    weight S d (dims.badge t) x = S.wt (pick d x t) := by
  simp [weight]

lemma permit {x} (h : button S d p i x ≠ 0) : Permit S d p i x :=
  by_contra fun e => h (ite_eq_right e)

lemma permit_neg {x} (h : Permit S d p i x) : Permit S d p i (-x) := by
  obtain ⟨⟨hi,g,a,b,c,v⟩,u⟩ := h
  exact ⟨⟨hi.neg,g.elim (fun s => .inr (congrArg Neg.neg s))
    (fun s => .inl ((congrArg Neg.neg s).trans (neg_neg _))),fun j ne => neg_eq_zero.mpr (a j ne),
    neg_eq_zero.mpr b,neg_eq_zero.mpr c,fun j h => neg_eq_zero.mpr (v j h)⟩,
    fun t => by simpa only [pick,sign,foil,Pi.neg_apply,neg_mul_neg] using u t⟩

lemma button_neg (x) : button S d p i (-x) = button S d p i x := by
  have e : Permit S d p i (-x) ↔ Permit S d p i x :=
    ⟨fun h => neg_neg x ▸ permit_neg S d p i h, permit_neg S d p i⟩
  simp only [button,e,weight,pick,sign,foil,Pi.neg_apply,neg_mul_neg]

section Cap

abbrev lid (x : Chit m K) := (ray d p i).cap x

@[simp] lemma sign_lid (x) : sign d (lid d p i x) = sign d x :=
  ite_eq_left (show (ray d p i).Sees (d,.head) from ⟨le_rfl,trivial⟩)

@[simp] lemma pair_lid (x) : pair d (lid d p i x) = pair d x :=
  Prod.ext (ite_eq_left (show (ray d p i).Sees (d,.cash) from ⟨le_rfl,trivial⟩))
    (ite_eq_left (show (ray d p i).Sees (d,.echo) from ⟨le_rfl,trivial⟩))

lemma pick_lid (x t) :
    pick d (lid d p i x) t = if dims.sees i t then pick d x t else 0 := by
  have e : (ray d p i).Sees (d,.foil t) ↔ dims.sees i t :=
    (ray d p i).sees_foil t
  rw [pick,sign_lid,foil,lid,Ray.cap_at]
  simp only [e]
  split
  · rfl
  · rw [mul_zero]

lemma badge_pick (t x) :
    pick d (lid d p (dims.badge t) x) t = pick d x t := by
  rw [pick_lid, ite_eq_left (dims.sees_badge t)]

lemma lid_int {x} (hx : CartInt x) : CartInt (lid d p i x) := by
  refine cartInt_pi.mpr fun j => ?_
  rw [lid,Ray.cap_at]
  split
  · exact cartInt_pi.mp hx j
  · exact cartInt_k.mpr .zero

variable (t : Tag)

lemma compare {x x' : Chit m K} (e : ∀ j, j ≠ (d,.foil t) → x j = x' j) :
    ∀ j, j ≠ (d,.foil t) → lid d p i x j = lid d p i x' j := by
  intro j hj
  rw [lid,lid,Ray.cap_at,Ray.cap_at,e _ hj]

lemma pick_compare {x x' : Chit m K} (e : ∀ j, j ≠ (d,.foil t) → x j = x' j)
    {t'} (ne : t' ≠ t) : pick d x t' = pick d x' t' := by
  rw [pick,pick,foil,sign,e _ (by simp),e _ (by simp [ne])]
  rfl

lemma renew {x x' : Chit m K} (hx : Permit S d p i (lid d p i x))
    (e : ∀ j, j ≠ (d,.foil t) → x' j = x j)
    (hi : CartInt x') (h : pick d x' t ∈ S.set) :
    Permit S d p i (lid d p i x') := by
  have g := compare d p i t e
  obtain ⟨⟨-,s,a,b,c,-⟩,u⟩ := hx
  refine ⟨⟨lid_int d p i hi,?_,fun j ne =>
    (g _ (fun eq => ne (congrArg Prod.fst eq))).trans (a _ ne),
    (g _ (by simp)).trans b,(g _ (by simp)).trans c,(ray d p i).visible x'⟩,?_⟩
  · unfold sign
    rw [g _ (by simp)]
    exact s
  · intro t'
    by_cases ne : t' = t
    · rw [ne,pick_lid]
      split
      · exact h
      · exact S.zero_mem
    · rw [pick_compare d t g ne]
      exact u _

lemma renew_other {x x' : Chit m K} (e : ∀ j, j ≠ (d,.foil t) → x' j = x j)
    (ix : CartInt x) (ix' : CartInt x')
    (hx : pick d x t ∈ S.set) (hx' : pick d x' t ∈ S.set) (ne : i ≠ dims.badge t) :
    button S d p i (lid d p i x') = button S d p i (lid d p i x) := by
  have per : Permit S d p i (lid d p i x') ↔ Permit S d p i (lid d p i x) :=
    ⟨fun h => renew S d p i t h (fun j g => (e j g).symm) ix hx,
      fun h => renew S d p i t h e ix' hx'⟩
  have wt : weight S d i (lid d p i x') = weight S d i (lid d p i x) := by
    refine Finset.prod_congr rfl fun t' _ => ?_
    split
    · rename_i eq
      rw [pick_compare d t (compare d p i t e) (fun h => ne (h ▸ eq))]
    · rfl
  simp only [button,per,wt]

lemma renew_badge {x x' : Chit m K} (hx : Permit S d p (dims.badge t) (lid d p (dims.badge t) x))
    (e : ∀ j, j ≠ (d,.foil t) → x' j = x j) (ix' : CartInt x') :
    button S d p (dims.badge t) (lid d p (dims.badge t) x') = S.wt (pick d x' t) := by
  unfold button
  split
  · rw [weight_badge,badge_pick]
  rename_i off
  by_contra ne
  exact off (renew S d p _ t hx e ix' (S.support (.mul
    (cartInt_k.mp (cartInt_pi.mp ix' _)) (cartInt_k.mp (cartInt_pi.mp ix' _))) (Ne.symm ne)))

end Cap

section Pack

abbrev Setts := Tag → K
abbrev Tones := K × K

def face (t : Setts) (k : Tones) : Dot → K
  | .head => 1
  | .cash => k.1
  | .echo => k.2
  | .foil j => t j
  | .knot => 0
  | .tick => 0

/-- Complete public assignment at head +1. -/
def pack (t : Setts) (k : Tones) : Chit m K :=
  fun j => if j.1 = d then face t k j.2 else 0

variable (t : Setts) (k : Tones)

lemma pack_before {j} (h : j.1 ≠ d) : pack d t k j = 0 := ite_eq_right h

lemma pack_on (i) : pack d t k (d,i) = face t k i := ite_eq_left rfl

lemma pack_dated : (node d p).Dated (pack d t k) :=
  fun _ ne => pack_before d t k (fun e => ne e.le)

@[simp] lemma pack_sign : sign d (pack d t k) = 1 := pack_on d t k .head
@[simp] lemma pack_pair : pair d (pack d t k) = k :=
  Prod.ext (pack_on d t k .cash) (pack_on d t k .echo)

@[simp] lemma pack_foil : foil d (pack d t k) = t :=
  funext fun i => pack_on d t k (.foil i)

@[simp] lemma pack_pick (j) : pick d (pack d t k) j = t j := by simp [pick]

lemma pack_int (it : CartInt t) (ik : CartInt k) :
    CartInt (pack d t k) := by
  refine cartInt_pi.mpr fun j => ?_
  unfold pack
  split
  · cases j.2
    · exact cartInt_k.mpr .one
    · exact (cartInt_prod.mp ik).1
    · exact .zero
    · exact .zero
    · exact (cartInt_prod.mp ik).2
    · exact cartInt_pi.mp it _
  · exact .zero

lemma pack_lift : Lifts (Function.uncurry (pack d)) := by
  refine .pi fun j => ?_
  simp only [Function.uncurry,pack]
  by_cases e : j.1 = d
  · simp only [ite_eq_left e]
    cases j.2
    · exact .const _
    · exact .fst (.snd .id)
    · exact .const _
    · exact .const _
    · exact .snd (.snd .id)
    · exact LiftsOn.id.fst.apply _
  · simp only [ite_eq_right e]
    exact .const _

lemma pack_permit (ht : t ∈ (S.tray Tag).set) (ik : CartInt k) :
    Permit S d p i (lid d p i (pack d t k)) := by
  have it : CartInt t := (mem_gridBoxZ_set.mp ht).1
  have z {j} (v : pack d t k j = 0) : lid d p i (pack d t k) j = 0 := by
    rw [lid,Ray.cap_at,v,ite_self]
  refine ⟨⟨lid_int d p i (pack_int d t k it ik),.inl (by simp),
    fun j ne => z (pack_before d t k ne),
    z (pack_on d t k .knot), z (pack_on d t k .tick), (ray d p i).visible _⟩,fun j => ?_⟩
  rw [pick_lid,pack_pick]
  split
  · exact S.tray_set.mp ht j
  · exact S.zero_mem

lemma pack_button (ht : t ∈ (S.tray Tag).set) (ik : CartInt k) :
    (∏ i, button S d p i (lid d p i (pack d t k))) = S.tensor t := by
  simp only [button, ite_eq_left (pack_permit S d p _ t k ht ik), weight]
  rw [Finset.prod_comm]
  simp [badge_pick, Stencil.tensor]

lemma coherent {x : Chit m K} (dated : (node d p).Dated x) (hs : sign d x = 1)
    (hx : ∀ i, Permit S d p i (lid d p i x)) :
    pack d (foil d x) (pair d x) = x ∧ foil d x ∈ (S.tray Tag).set := by
  constructor
  · let i : Part := 0
    obtain ⟨-, -, a, b, c, -⟩ := (hx i).1
    funext j
    by_cases e : j.1 = d
    · rcases j with ⟨d',q⟩
      cases show d' = d from e
      rw [pack_on]
      cases q
      · exact hs.symm
      · rfl
      · exact b.symm.trans (ite_eq_left (show (ray d p i).Sees (d,.knot) from ⟨le_rfl,trivial⟩))
      · exact c.symm.trans (ite_eq_left (show (ray d p i).Sees (d,.tick) from ⟨le_rfl,trivial⟩))
      · rfl
      · rfl
    · rw [pack_before d _ _ e]
      rcases lt_or_gt_of_ne e with lt | lt
      · exact (a j e).symm.trans (ite_eq_left (Ray.sees_earlier (r := ray d p i) lt))
      · exact (dated j lt.not_ge).symm
  · refine S.tray_set.mpr fun j => ?_
    have h := (hx (dims.badge j)).2 j
    rwa [badge_pick, pick, hs, one_mul] at h

end Pack

section Unpack

variable [IntegrationTheory] [GenericTheory]

/-- Restrict an assignment sum to coherent tags (at head +1). -/
lemma unpack {f : Chit m K → KC} (hf : IntegrableZ f gridZ)
    (h : ∀ x, CartInt x → f x ≠ 0 →
      pack d (foil d x) (pair d x) = x ∧ foil d x ∈ (S.tray Tag).set) :
    integralZ gridZ f = (∫ᶻ t, (∫ᶻ k, f (pack d t k) ∂gridZ) ∂S.tray Tag) := by
  obtain ⟨lf,q,pf⟩ := integrableZ_gridZ.mp hf
  let g := Function.uncurry (pack d)
  have gi {z} (iz : CartInt z) : CartInt (g z) :=
    pack_int d _ _ (cartInt_prod.mp iz).1 (cartInt_prod.mp iz).2
  let u := fun x => (foil d x, pair d x)
  have cut {z} : u (g z) = z := Prod.ext (pack_foil ..) (pack_pair ..)
  have uq {x} (px : Price q x) : Price q (u x) := ⟨fun _ => px _, px _, px _⟩
  have fg : IntegrableZ (f ∘ g) gridZ := by
    refine (lf.comp ((pack_lift d).mono (Set.subset_univ _)) fun z => gi).integrable_gridZ
      ⟨q,fun z iz ne => ?_⟩
    exact cut (z := z) ▸ uq (pf _ (gi iz) ne)
  let F := fun x z => if x = g z then f x else 0
  have graph : IntegrableZ (Function.uncurry F) gridZ := by
    refine integrableZ_gridZ.mpr ⟨?_,q,?_⟩
    · exact (LiftsOn.id.fst.eq_cartInt (LiftsOn.id.snd.post (pack_lift d))
        (fun _ iz => (cartInt_prod.mp iz).1)
        (fun _ iz => gi (cartInt_prod.mp iz).2)).if_then_else
          (lf.comp LiftsOn.id.fst fun _ iz => (cartInt_prod.mp iz).1) (.const _)
    · rintro ⟨x,z⟩ iz ne
      change (if x = g z then f x else 0) ≠ 0 at ne
      split at ne
      · subst x
        have pq := pf _ (cartInt_prod.mp iz).1 ne
        exact ⟨pq,by simpa only [cut] using uq pq⟩
      · exact (ne rfl).elim
  calc
    _ = (∫ᶻ x, (∫ᶻ z, F x z ∂gridZ) ∂gridZ) := by
      refine integralZ_congr fun x ix => ?_
      have b := cartInt_pi.mp ix
      have iu : CartInt (u x) :=
        cartInt_prod.mpr ⟨cartInt_pi.mpr (fun _ => b _),cartInt_prod.mpr ⟨b _,b _⟩⟩
      rw [gridZ_eq_single iu]
      · by_cases e : f x = 0
        · simp [F,e]
        · exact (ite_eq_left (show x = g (u x) from (h x ix e).1.symm)).symm
      · exact fun z _ ne => ite_eq_right (fun e => ne (cut.symm.trans (congrArg u e.symm)))
    _ = (∫ᶻ z, (∫ᶻ x, F x z ∂gridZ) ∂gridZ) := by
      apply integralZ_swap
      · rw [← gridZ_set_prod]; exact graph.lifts
      · rw [← gridZ_set_prod]; exact graph.support
    _ = integralZ gridZ (f ∘ g) :=
      integralZ_congr fun z iz => (gridZ_eq_single (gi iz) (fun _ _ ne => ite_eq_right ne)).trans (ite_eq_left rfl)
    _ = _ := by
      rw [gridZ_prod fg]
      refine gridZ_eq_gridBoxZ ?_ ?_
      · refine (integrableZ_integralZ ?_ ?_).lifts
        · rw [← gridZ_set_prod]; exact fg.lifts
        · rw [← gridZ_set_prod]; exact fg.support
      · intro t it ne
        by_contra e
        apply ne
        refine (integralZ_congr (g := fun _ => 0) fun k ik => ?_).trans (integralZ_zero _)
        by_contra nn
        have m := (h _ (pack_int d t k it ik) nn).2
        rw [pack_foil] at m
        exact e m

end Unpack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Latch
