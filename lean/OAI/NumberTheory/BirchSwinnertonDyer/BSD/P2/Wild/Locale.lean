module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Pressure
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Local lattice and one-edge pasting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Wild

open _root_.CategoryTheory CategoryTheory H
open Filter Topology

universe u
variable {A : Arith.{u}} {X : A.C}

namespace Local

variable {S T U : Subobject X}

structure Incl (v : Shift A) (S T : Subobject X) : Prop where
  full : liftCut S ≤ liftCut T
  zero : v.localGap S T = 0

variable {v : Shift A}

lemma Incl.of_le (h : S ≤ T) : Incl v S T :=
  ⟨liftCut_mono h, v.localGap_zero h⟩

lemma Incl.trans (h : Incl v S T) (k : Incl v T U) : Incl v S U :=
  ⟨h.full.trans k.full, le_antisymm ((v.localGap_triangle h.full k.full).trans
    (by rw [h.zero,k.zero,zero_add])) (v.localGap_nonneg ..)⟩

lemma Incl.raise (h : Incl v S T) : Incl v (S ⊔ T) T :=
  ⟨by rw [liftCut_sup]; exact sup_le h.full le_rfl, by rw [v.localGap_sup,h.zero]⟩

lemma Incl.lower (h : Incl v S T) : Incl v S (S ⊓ T) :=
  ⟨by rw [liftCut_inf]; exact le_inf le_rfl h.full, by rw [v.localGap_inf,h.zero]⟩

lemma Incl.sup (h : Incl v S U) (k : Incl v T U) : Incl v (S ⊔ T) U :=
  (.trans (Incl.of_le (sup_le_sup le_rfl le_sup_left)) (.trans
    (h.trans (Incl.of_le (le_sup_right (a := T)))).raise k.raise))

lemma Incl.inf (h : Incl v S T) (k : Incl v S U) : Incl v S (T ⊓ U) :=
  h.lower.trans (((Incl.of_le inf_le_left).trans k).lower.trans
    (Incl.of_le (inf_le_inf inf_le_right le_rfl)))

structure Pre (v : Shift A) (X : A.C) where
  val : Subobject X

instance : Preorder (Pre v X) where
  le x y := Incl v x.val y.val
  le_refl _ := Incl.of_le le_rfl
  le_trans _ _ _ := Incl.trans

def Here (v : Shift A) (X : A.C) : Type u := Antisymmetrization (Pre v X) (· ≤ ·)

instance : PartialOrder (Here v X) := inferInstanceAs
  (PartialOrder (Antisymmetrization (Pre v X) (· ≤ ·)))

def loc (v : Shift A) (S : Subobject X) : Here v X :=
  toAntisymmetrization _ (⟨S⟩ : Pre v X)

lemma loc_le : loc v S ≤ loc v T ↔ Incl v S T := Iff.rfl

lemma loc_mono (v : Shift A) : Monotone (loc (X := X) v) := fun _ _ h => Incl.of_le h

lemma exists_loc (x : Here v X) : ∃ S, loc v S = x := by
  obtain ⟨⟨S⟩,rfl⟩ := Quotient.exists_rep x
  exact ⟨S,rfl⟩

lemma lub (v : Shift A) (S T : Subobject X) :
    IsLUB {loc v S, loc v T} (loc v (S ⊔ T)) := by
  constructor
  · rintro _ (rfl | hx)
    · exact loc_mono _ le_sup_left
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact loc_mono _ le_sup_right
  intro x h
  obtain ⟨U,rfl⟩ := exists_loc x
  exact Incl.sup (@h (loc v S) (by simp)) (@h (loc v T) (by simp))

lemma glb (v : Shift A) (S T : Subobject X) :
    IsGLB {loc v S, loc v T} (loc v (S ⊓ T)) := by
  constructor
  · rintro _ (rfl | hx)
    · exact loc_mono _ inf_le_left
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact loc_mono _ inf_le_right
  intro x h
  obtain ⟨U,rfl⟩ := exists_loc x
  exact Incl.inf (@h (loc v S) (by simp)) (@h (loc v T) (by simp))

instance : Lattice (Here v X) := Lattice.ofIsLUBofIsGLB
  (fun x y => loc v ((exists_loc x).choose ⊔ (exists_loc y).choose))
  (fun x y => loc v ((exists_loc x).choose ⊓ (exists_loc y).choose))
  (fun x y => by
    simpa only [(exists_loc x).choose_spec,(exists_loc y).choose_spec] using
      lub v (exists_loc x).choose (exists_loc y).choose)
  (fun x y => by
    simpa only [(exists_loc x).choose_spec,(exists_loc y).choose_spec] using
      glb v (exists_loc x).choose (exists_loc y).choose)

lemma loc_sup (v : Shift A) (S T : Subobject X) :
    loc v (S ⊔ T) = loc v S ⊔ loc v T := (lub ..).unique isLUB_pair

lemma loc_inf (v : Shift A) (S T : Subobject X) :
    loc v (S ⊓ T) = loc v S ⊓ loc v T := (glb ..).unique isGLB_pair

instance : IsModularLattice (Here v X) where
  sup_inf_le_assoc_of_le {x} y {z} h := by
    rw [← sup_eq_right.mpr h]
    obtain ⟨_,rfl⟩ := exists_loc x
    obtain ⟨_,rfl⟩ := exists_loc y
    obtain ⟨_,rfl⟩ := exists_loc z
    simp only [← loc_inf,← loc_sup]
    rw [sup_inf_assoc_of_le _ le_sup_left]

variable [Bundle X] {x y : Here v X} {s t : ℝ}

lemma localGap_drop (d : Depth A) (S T : Subobject X) :
    v.localGap (d.onSub S) (d.onSub T) = v.localGap S T := by
  unfold Shift.localGap Depth.redGap
  congr 1; ext i
  rw [← Depth.add_onSub, add_comm, Depth.add_onSub, ← Depth.onSub_sup, Depth.dgap_onSub]
  rw [liftCut_sup, Depth.liftCut_onSub]
  exact le_sup_right

lemma Incl.drop (h : Incl v S T) (d : Depth A) : Incl v (d.onSub S) (d.onSub T) :=
  ⟨by simpa using h.full, by rw [localGap_drop,h.zero]⟩

def fall (s : ℝ) (x : Here v X) :=
  loc v ((v s).onSub (exists_loc x).choose)

lemma fall_loc (v : Shift A) (s : ℝ) (S : Subobject X) :
    fall s (loc v S) = loc v ((v s).onSub S) := by
  have e := (exists_loc (loc v S)).choose_spec
  exact le_antisymm ((loc_le.mp e.le).drop _) ((loc_le.mp e.ge).drop _)

lemma fall_mono (s : ℝ) : Monotone (fall (v := v) (X := X) s) := by
  intro x y
  obtain ⟨_,rfl⟩ := exists_loc x
  obtain ⟨_,rfl⟩ := exists_loc y
  rw [fall_loc,fall_loc]
  exact fun h => (loc_le.mp h).drop _

omit [Bundle X] in
lemma fall_anti (x : Here v X) (le : s ≤ t) : fall t x ≤ fall s x :=
  loc_mono v (Depth.onSub_anti (v.monotone le) _)

lemma fall_le (s : ℝ) (x : Here v X) : fall s x ≤ x := by
  obtain ⟨_,rfl⟩ := exists_loc x
  rw [fall_loc]
  exact loc_mono v (Depth.onSub_le ..)

lemma fall_add (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Here v X) :
    fall (s+t) x = fall s (fall t x) := by
  obtain ⟨_,rfl⟩ := exists_loc x
  rw [fall_loc,fall_loc,fall_loc, v.map_add hs ht, add_comm, Depth.add_onSub]

lemma fall_sup (s : ℝ) (x y : Here v X) : fall s (x ⊔ y) = fall s x ⊔ fall s y := by
  obtain ⟨_,rfl⟩ := exists_loc x
  obtain ⟨_,rfl⟩ := exists_loc y
  rw [← loc_sup,fall_loc,fall_loc,fall_loc,Depth.onSub_sup,loc_sup]

lemma fall_inf (s : ℝ) (x y : Here v X) : fall s (x ⊓ y) = fall s x ⊓ fall s y := by
  obtain ⟨_,rfl⟩ := exists_loc x
  obtain ⟨_,rfl⟩ := exists_loc y
  rw [← loc_inf,fall_loc,fall_loc,fall_loc,Depth.onSub_inf,loc_inf]

lemma le_of_fall (h : ∀ r > 0, fall r x ≤ y) : x ≤ y := by
  obtain ⟨S,rfl⟩ := exists_loc x
  obtain ⟨T,rfl⟩ := exists_loc y
  simp only [fall_loc,loc_le] at h
  refine ⟨by simpa using (h 1 one_pos).full, le_antisymm ?_ (v.localGap_nonneg ..)⟩
  have g : Tendsto (fun r : ℝ => mass (S : A.C) * (v.weight * r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (small.const_mul v.weight).const_mul (mass (S : A.C))
  refine ge_of_tendsto g ?_
  filter_upwards [eventually_pos] with r hr
  refine le_trans (v.localGap_triangle (by simp) (h r hr).full) ?_
  rw [(h r hr).zero,add_zero, ← v.cost_apply hr.le, ← Depth.dgap_sub_self]
  exact v.localGap_le (by simp)

lemma fall_closed (hs : 0 ≤ s) (h : ∀ t > s, fall t x ≤ y) : fall s x ≤ y :=
  le_of_fall fun r hr => by rw [← fall_add hr.le hs]; exact h _ (by linarith)

/-- Allocate the cost of exiting across the right edge, in the form for
joining two rectangles. Start at x. Left edge b, ending at b(1).
Right edge a ∧ b(-). Cost f(t) from start to each right-edge point.
Continue with remaining budget into z, which already contains b(1).
-/
lemma paste {a z : Here v X} (b : ℝ → Here v X)
    (start : x ≤ b 0) (anti : AntitoneOn b (Set.Icc 0 1))
    (f : ℝ → ℝ) (mf : MonotoneOn f (Set.Icc 0 1)) (cf : ContinuousOn f (Set.Icc 0 1))
    (h0 : 0 ≤ f 0) (left : ∀ t, 0 ≤ t → t ≤ 1 → fall (f t) x ≤ a ⊔ b t)
    (hs : f 1 ≤ s) (top : b 1 ≤ z)
    (right : ∀ t, 0 ≤ t → t ≤ 1 → fall (s - f t) (a ⊓ b t) ≤ z) :
    fall s x ≤ z := by
  have range (t) (ht : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ f t ∧ f t ≤ s :=
    ⟨h0.trans (mf (Set.left_mem_Icc.mpr zero_le_one) ⟨ht,h1⟩ ht),
      (mf ⟨ht,h1⟩ (Set.right_mem_Icc.mpr zero_le_one) h1).trans hs⟩
  refine fall_closed (h0.trans (range 0 le_rfl zero_le_one).2) ?_
  intro u hu
  obtain ⟨d,hd,hc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cf) _ (sub_pos.mpr hu)
  apply weave (half_pos hd)
    (fun t => fall (u - f t) a) (fun t => fall (u - f t) (b t))
  · exact (fall_anti x (sub_le_self u h0)).trans ((fall_mono _ start).trans le_sup_right)
  · exact (fall_le ..).trans top
  · intro t ht h1
    obtain ⟨h,k⟩ := range t ht h1
    rw [← fall_sup]
    apply le_trans _ (fall_mono _ (left t ht h1))
    rw [← fall_add (sub_nonneg.mpr (k.trans hu.le)) h, sub_add_cancel]
  · intro r t hr le h1 m
    have hr' := And.intro hr (le.trans h1)
    have ht' := And.intro (hr.trans le) h1
    have k := sub_le_sub_left (mf hr' ht' le) u
    refine ⟨fall_anti a k, (inf_le_inf le_rfl (sup_le
      (fall_anti _ k) (fall_mono _ (anti hr' ht' le)))).trans ?_⟩
    rw [← fall_inf]
    refine (fall_anti _ ?_).trans (right r hr (le.trans h1))
    have near := hc t ht' r hr' (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr le)]; linarith)
    rw [Real.dist_eq,abs_lt] at near
    linarith

end Local

namespace Sash

open Local Tape Rx

variable [Shifts A] (T : Tape A) {F : Level} {w : ℝ}
variable {D P Q R : Rx} {v : Place F} {s t r : ℝ}

def Sub (v : Place F) (w : ℝ) (D : Rx) := loc (A.shiftAt F v) (T.lat w D)

/-- The local inclusion. -/
def Paid (v : Place F) (w : ℝ) (D P Q : Rx) (s : ℝ) : Prop :=
  fall s (Sub T v w D) ≤ Sub T v w (D+P) ⊔ Sub T v w (D+Q)

variable {T}

lemma Paid.symm (p : Paid T v w D P Q s) : Paid T v w D Q P s := by
  rwa [Paid,sup_comm]

lemma Paid.more (p : Paid T v w D P Q s) (le : s ≤ t) : Paid T v w D P Q t :=
  (fall_anti _ le).trans p

variable (T) [T.Good]

lemma Paid.zero (v : Place F) (w : ℝ) (D Q : Rx) (s : ℝ) : Paid T v w D 0 Q s := by
  rw [Paid,add_zero]; exact (fall_le ..).trans le_sup_left

lemma Paid.closed (hs : 0 ≤ s) (h : ∀ t > s, Paid T v w D P Q t) :
    Paid T v w D P Q s :=
  fall_closed hs h

/-- Side charges on a scalable piece rectangle, for profile priors. -/
def Pays (v : Place F) (P : Rx) (s : ℝ) (Q : Rx) (t : ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → ∀ ⦃w D⦄,
    Square F w D (a • P) (b • Q) → D.x = 0 →
    Paid T v w D (a • P) (b • Q) (a*s+b*t)

/-- A profile and nonnegative cost. -/
structure Side (F : Level) (P : Rx) (s : ℝ) : Prop where
  reg : P.Reg F
  no : P.x = 0
  nn : 0 ≤ s

lemma Side.zero : Side F 0 0 := ⟨.zero,rfl,le_rfl⟩

lemma Side.add (h : Side F P s) (k : Side F R r) : Side F (P+R) (s+r) :=
  ⟨h.reg.add k.reg, by simp [h.no,k.no], add_nonneg h.nn k.nn⟩

lemma Side.sum {ι} {S : Finset ι} {p : ι → Rx} {a : ι → ℝ}
    (h : ∀ i ∈ S, Side F (p i) (a i)) : Side F (∑ i ∈ S, p i) (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using Side.zero
  | insert i S n ih => simpa [n] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

variable [H.Good A]

lemma sub_anti (hp : P.Reg F) (hq : Q.Reg F) (le : P ≤ Q) :
    Sub T v w Q ≤ Sub T v w P :=
  loc_mono _ (T.lat_antitone w hp.mixed hq.mixed le)

lemma sub_drop (hp : P.Reg F) (hq : Q.Reg F) :
    Sub T v w (P+Q) ≤ Sub T v w P :=
  sub_anti T hp (hp.add hq) (le_add_of_nonneg_right hq.nonneg)

lemma sub_meet (sq : Square F w D P Q) :
    Sub T v w (D+P) ⊓ Sub T v w (D+Q) = Sub T v w (D+P+Q) := by
  rw [Sub,Sub,← loc_inf,sq.meet T]; rfl

variable {T}

section
omit [H.Good A] [T.Good]

lemma Pays.paid (p : Pays T v P s Q t) (sq : Square F w D P Q) (no : D.x = 0) :
    Paid T v w D P Q (s+t) := by
  simpa using p zero_le_one zero_le_one (w := w) (by simpa using sq) no

lemma Pays.symm (p : Pays T v P s Q t) : Pays T v Q t P s := by
  intro a b ha hb w D sq no
  rw [add_comm]
  exact (p hb ha sq.symm no).symm

lemma Pays.scale (p : Pays T v P s Q t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Pays T v (a • P) (a*s) (b • Q) (b*t) := by
  intro c d hc hd w D
  rw [smul_smul,smul_smul,← mul_assoc,← mul_assoc]
  exact p (mul_nonneg hc ha) (mul_nonneg hd hb) (w := w) (D := D)

lemma Pays.second (p : Pays T v P s Q t) (hr : 0 ≤ r) :
    Pays T v P s (r • Q) (r*t) := by simpa using p.scale zero_le_one hr

end

lemma Side.scale (p : Side F P s) (hr : 0 ≤ r) : Side F (r • P) (r*s) :=
  ⟨p.reg.smul hr, by simp [p.no], mul_nonneg hr p.nn⟩

lemma join (hp : Side F P s) (hr : Side F R r) (hq : Side F Q t)
    (left : Pays T v P s Q t) (right : Pays T v R r Q t)
    (sq : Square F w D (P+R) Q) (no : D.x = 0) :
    Paid T v w D (P+R) Q (s+r+t) := by
  have h := sq.first hp.reg hr.reg
  have small (u : ℝ) (hu : 0 ≤ u) (h1 : u ≤ 1) : Square F w D P (u • Q) :=
    h.smaller hp.reg (hq.reg.smul hu) le_rfl (by
      simpa using smul_le_smul_of_nonneg_right h1 hq.reg.nonneg)
  refine paste (a := Sub T v w (D+P)) (fun u => Sub T v w (D+u • Q))
    (by simp) ?_ (fun u => s+u*t)
    (fun _ _ _ _ le => add_le_add le_rfl (mul_le_mul_of_nonneg_right le hq.nn))
    (by fun_prop) (by simpa using hp.nn)
    (fun u a b => (left.second a).paid (small u a b) no) (by linarith [hr.nn])
    (by simp) ?_
  · intro u a z b le
    exact sub_anti T (sq.prior.add (hq.reg.smul a.1)) (sq.prior.add (hq.reg.smul b.1))
      (add_le_add le_rfl (smul_le_smul_of_nonneg_right le hq.reg.nonneg))
  · intro u a b
    have pos := sub_nonneg.mpr b
    have reg := hq.reg.smul a
    have fuse : u • Q + (1-u) • Q = Q := by rw [← add_smul,add_sub_cancel,one_smul]
    have k : Square F w (D+P) (u • Q + (1-u) • Q) R :=
      fuse.symm ▸ (sq.second hp.reg hr.reg).symm
    have pd := (right.second pos).paid (k.second reg (hq.reg.smul pos)).symm
      (by simp [no,hp.no,hq.no])
    rw [sub_meet T (small u a b), show s+r+t-(s+u*t) = r+(1-u)*t by ring]
    refine le_trans pd ?_
    rw [add_right_comm _ _ R, add_assoc (D+P) (u • Q), fuse, add_right_comm D P Q,
      add_assoc D P]
    exact sup_le_sup (sub_drop T (sq.prior.add sq.left) reg) (sub_drop T (sq.prior.add sq.right) hp.reg)

lemma join_pays (hp : Side F P s) (hr : Side F R r) (hq : Side F Q t)
    (left : Pays T v P s Q t) (right : Pays T v R r Q t) :
    Pays T v (P+R) (s+r) Q t := by
  intro a b ha hb w D
  rw [smul_add,mul_add]
  exact join (hp.scale ha) (hr.scale ha) (hq.scale hb) (left.scale ha hb) (right.scale ha hb)

omit [H.Good A] in
lemma pays_zero : Pays T v 0 s Q t := by
  intro a b ha hb w D sq no
  rw [smul_zero]; exact Paid.zero ..

lemma sum_pays {ι} {S : Finset ι} {p : ι → Rx} {a : ι → ℝ}
    (hp : ∀ i ∈ S, Side F (p i) (a i)) (hq : Side F Q t)
    (h : ∀ i ∈ S, Pays T v (p i) (a i) Q t) :
    Pays T v (∑ i ∈ S, p i) (∑ i ∈ S, a i) Q t := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact pays_zero
  | insert i S n ih =>
    have hp' := fun j (hj : j ∈ S) => hp j (by simp [hj])
    simpa [n] using join_pays (hp i (by simp)) (Side.sum hp') hq (h i (by simp))
      (ih hp' fun j hj => h j (by simp [hj]))

lemma grid {ι κ} {S : Finset ι} {Y : Finset κ} {p : ι → Rx} {q : κ → Rx} {a : ι → ℝ} {b : κ → ℝ}
    (hp : ∀ i ∈ S, Side F (p i) (a i))
    (hq : ∀ j ∈ Y, Side F (q j) (b j))
    (h : ∀ i ∈ S, ∀ j ∈ Y, Pays T v (p i) (a i) (q j) (b j)) :
    Pays T v (∑ i ∈ S, p i) (∑ i ∈ S, a i) (∑ j ∈ Y, q j) (∑ j ∈ Y, b j) :=
  sum_pays hp (Side.sum hq) fun i hi =>
    (sum_pays hq (hp i hi) fun j hj => (h i hi j hj).symm).symm

variable [T.Detection]

lemma paid_iff (sq : Square F w D P Q) :
    Paid T v w D P Q s ↔
      (A.shiftAt F v).localGap ((A.shiftAt F v s).onSub (T.lat w D))
        (T.sumKernel w D P Q) = 0 := by
  rw [Paid,Sub,Sub,Sub,fall_loc,← loc_sup,loc_le]
  exact ⟨fun h => h.zero, fun h => ⟨by rw [Depth.liftCut_onSub]; exact sq.full T,h⟩⟩

lemma paid_red (sq : Square F w D P Q) :
    Paid T v w D P Q s ↔
      (A.shiftAt F v).localGap (T.lat w D) (T.sumKernel w D P Q) =
        (A.shiftAt F v s).redGap (T.lat w D) (T.sumKernel w D P Q) :=
  (paid_iff sq).trans (Shift.localGap_annihilated _ (sq.full T) _)

open _root_.MeasureTheory MeasureTheory
open scoped Pointwise

def ratio (v : Place F) (I J : Strip F) :=
  Real.exp I.b * (gamma F v).real (I.set⁻¹ * J.set)

lemma ratio_nn (v : Place F) (I J : Strip F) : 0 ≤ ratio v I J := by
  unfold ratio; positivity

variable {I J : Strip F} {p q : Profile} {h k : ℝ} (T)

lemma box_paid (hp : Cap F p h) (hq : Cap F q k) (i : On p I.set) (j : On q J.set)
    (ij : Disjoint I.set J.set) (sq : Square F w D (ofSeam p) (ofSeam q)) (no : D.x = 0) :
    Paid T v w D (ofSeam p) (ofSeam q) ((h+k) * ratio v I J) := by
  let f : Place F → ℝ := fun u => (h+k) * ratio u I J
  have fs : ∀ᶠ u in cofinite, f u = 0 := by
    filter_upwards [eventually_gamma_eq_zero (I.compact.inv.mul J.compact)] with u hu
    simp [f,ratio,Measure.real,hu]
  let V := Pole.ofPlaces F (Finsupp.ofSupportFinite f fs)
  have d u : V.down F u = (h+k) * ratio u I J := Pole.down_ofPlaces ..
  have nn : 0 ≤ V := by
    rintro (x | y)
    · change 0 ≤ V _
      rw [Pole.ofPlaces_inl]
      exact mul_nonneg (add_nonneg hp.nn hq.nn) (ratio_nn ..)
    · exact (Pole.ofPlaces_inr ..).ge
  rw [paid_red sq,← d]
  apply Arith.localGap_eq_of_paid nn (Pole.isPin_ofPlaces _ _) (Pole.atLevel_ofPlaces _ _)
  have e : D = ofSeam D.seam := by apply Rx.ext <;> simp [no,sq.prior.y]
  rw [sumKernel,e,← ofSeam_add,← ofSeam_add,lat_ofSeam,lat_ofSeam,lat_ofSeam]
  refine tile T (trueLight T) sq.prior.reg hp.reg hq.reg i j hp.bound hq.bound ij nn
    (Pole.isPin_ofPlaces _ _) (Pole.atLevel_ofPlaces _ _)
    (fun u => by rw [d,mul_assoc]; exact le_rfl) ?_
  rw [← mu_ofSeam,ofSeam_add,ofSeam_add,← e]
  exact sq.wide

lemma box_pays (hp : Cap F p h) (hq : Cap F q k) (i : On p I.set) (j : On q J.set)
    (ij : Disjoint I.set J.set) (hs : h * ratio v I J ≤ s) (ht : k * ratio v I J ≤ t) :
    Pays T v (ofSeam p) s (ofSeam q) t := by
  intro a b ha hb w D
  rw [← ofSeam_smul,← ofSeam_smul]
  intro sq no
  refine (box_paid T (hp.smul ha) (hq.smul hb) (i.smul _) (j.smul _) ij sq no).more ?_
  rw [add_mul,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hs ha) (mul_le_mul_of_nonneg_left ht hb)

end Sash

end Wild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
