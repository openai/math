module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Finish

/-!
# Active-axis shifts

An offset adds a signed pair (duration, away-padding) on each axis.
Increasing by an offset on active axes is monic on completed boxes.
For the effect on boxes in the localized object we will only have to
compare the duration on the event: an increase which is invisible
there acts by isomorphisms and takes radial kernels onto radial kernels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}


abbrev Offset (I : Type) (p : Nat.Primes) := I → Duration p × ℝ

def fee : Offset I p →+o T I p where
  toFun x := ⟨fun i => RefinedPole.ofDuration (x i).1 + westPole (x i).2, 0⟩
  map_zero' := Twist.ext (by simp; rfl) rfl
  map_add' x y := Twist.ext (by funext; simp; exact add_add_add_comm ..) (by simp)
  monotone' x y h := ⟨fun i => add_le_add (RefinedPole.ofDuration.monotone' (h i).1)
    (westPole.monotone' (h i).2),le_rfl⟩

variable {x y : Offset I p} {S : Set I} {P Q R : Runs I p} {D E : T I p} {i : I}

lemma fee_le (h : x ≤ y) : fee x ≤ fee y := fee.monotone' h

@[simp] lemma fee_pole : (fee x).pole i =
    RefinedPole.ofDuration (x i).1 + westPole (x i).2 := rfl

@[simp] lemma fee_seam : (fee x).seam = 0 := rfl

@[simp] lemma wid_fee : wid (fee x) i = mass (x i).1 + (x i).2 := by simp [wid]

lemma Good.offset (hd : Good S D) (hx : ∀ i, i ∉ S → x i = 0) : Good S (D + fee x) :=
  ⟨fun h => by simpa [hx _ h] using hd.nn h, fun h _ => by simp [hd.seam h]⟩

/-- Positive and supported on active axes. -/
structure Plus (P : Runs I p) (x : Offset I p) : Prop where
  nn : 0 ≤ x
  supp (i : I) : i ∉ P.active → x i = 0

lemma Plus.of_sub (h : x ≤ y) (he : ∀ i, i ∉ P.active → y i = x i) :
    Plus P (y - x) :=
  ⟨fun i => ⟨sub_nonneg.mpr (h i).1,sub_nonneg.mpr (h i).2⟩,
    fun i hi => by simp [he i hi]⟩

lemma Plus.le (h : Plus P x) (D : T I p) : D ≤ D + fee x :=
  le_add_of_nonneg_right (map_nonneg _ h.nn)

/-- Comparisons needed for effective monotonicity (on events). -/
structure Below (P : Runs I p) (x y : Offset I p) : Prop where
  active {i : I} : i ∈ P.active →
    Duration.cut (P.d i).1 (x i).1 ≤ Duration.cut (P.d i).1 (y i).1
  spec {i : I} : i ∉ P.active → x i ≤ y i

lemma Below.simple (h : ∀ i, (x i).1 ≤ (y i).1)
    (k : ∀ i, i ∉ P.active → (x i).2 ≤ (y i).2) : Below P x y :=
  ⟨fun _ => (Duration.cut _).monotone' (h _), fun n => ⟨h _, k _ n⟩⟩

lemma Below.of_le (h : x ≤ y) : Below P x y :=
  .simple (fun i => (h i).1) (fun i _ => (h i).2)

/-- No change on active events. -/
def Free (P : Runs I p) (x : Offset I p) : Prop :=
  ∀ i ∈ P.active, (x i).1.Supported (P.d i).1ᶜ

lemma Below.plus (h : Below P x y) : Plus P (x ⊔ y - y) :=
  Plus.of_sub le_sup_right fun _ n => sup_of_le_right (h.spec n)

open MeasureTheory in
lemma Below.free (h : Below P x y) : Free P (x ⊔ y - y) := by
  intro i hi
  let f := (x i).1
  let g := (y i).1
  change (f ⊔ g - g).Supported _
  have m := (P.d i).2
  filter_upwards [Lp.coeFn_sub (f ⊔ g) g, Lp.coeFn_sup f g, Duration.cut_ae m f,
    Duration.cut_ae m g, Duration.le_iff.mp (h.active hi)] with q a b c d e
  intro hq
  rw [notMem_compl_iff] at hq
  have : f q ≤ g q := by rw [c,d,indicator_of_mem hq,indicator_of_mem hq] at e; exact e
  rw [a,Pi.sub_apply,b,Pi.sup_apply,sup_of_le_right this,sub_self]

lemma fee_single (i : I) (a : Duration p × ℝ) :
    fee (Pi.single i a) = markAt i a.1 + pad i a.2 := by
  change _ = Twist.unary i (RefinedPole.ofDuration a.1) + Twist.unary i (westPole a.2)
  refine Twist.ext (funext fun j => ?_) (by simp)
  by_cases h : j=i <;> simp [h]

lemma fee_single_pin (i : I) (f : Stop p) :
    fee (Pi.single i (f.1,0)) = (pin i f).1 := by
  rw [fee_single]; simp; rfl

open scoped FastTower
variable {C : Type u} [Category.{v} C]

variable [HasCountableLimits C] [Abelian C] [SubobjectComplete C]
variable [Fintype I] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]

-- allowing uniform ambient assumptions

namespace Ledger

structure Solid (B : Ledger I p (Stop p) C) (P : Runs I p) (d : D ≤ E) (k : Prop) : Prop where
  mono : Mono (B.finish.up P d)
  iso : k → IsIso (B.finish.up P d)
  rim {W : Coloring} {X Y : Tile p W} {r : ℝ} {i j : I} :
    k → i ∈ P.active → j ∈ P.active →
      (B.rim P D i j X Y r).push (B.finish.up P d) = B.rim P E i j X Y r

variable {B : Ledger I p (Stop p) C} {k : Prop}

omit [Fintype I] [LengthInf C]
    [LengthInf.Continuous C] [Replete C] [CountableAB4Star C] in
lemma Solid.trans [Fintype I] [LengthInf C]
    [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
    {B : Ledger I p (Stop p) C} {k : Prop}
    {F} {d : D ≤ E} {e : E ≤ F} (h : B.Solid P d k) (g : B.Solid P e k) :
    B.Solid P (d.trans e) k := by
  have f : B.finish.up P (d.trans e) = B.finish.up P d ≫ B.finish.up P e := by rw [tr_comp]
  constructor
  · rw [f]; have := h.mono; have := g.mono; infer_instance
  · intro hk; rw [f]; have := h.iso hk; have := g.iso hk; infer_instance
  · intro _ _ _ _ _ _ hk hi hj
    rw [f,Subobject.push_comp,h.rim hk hi hj,g.rim hk hi hj]

private def Deposit (B : Ledger I p (Stop p) C) (P : Runs I p) (k : Prop) (a : T I p) :=
  ∀ D E, Good P.active D → E = D+a →
    ∃ d : D ≤ E, Good P.active E ∧ B.Solid P d k

omit [Fintype I] [LengthInf C]
    [LengthInf.Continuous C] [Replete C] [CountableAB4Star C] in
private lemma zero_dep [Fintype I] [LengthInf C]
    [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
    {B : Ledger I p (Stop p) C} {k : Prop}
    : Deposit B P k 0 := by
  rintro D E hd he
  rw [add_zero] at he
  subst E
  refine ⟨le_rfl,hd,?_,?_,?_⟩
  · rw [up,tr_id]; infer_instance
  · intro _; rw [up,tr_id]; infer_instance
  · intros; rw [up,tr_id,Subobject.push_id]

private lemma add_dep {a b} (h : Deposit B P k a) (g : Deposit B P k b) :
    Deposit B P k (a + b) := by
  intro D E hd he
  obtain ⟨d,hd',x⟩ := h _ _ hd rfl
  obtain ⟨e,hd'',y⟩ := g _ E hd' (he.trans (add_assoc ..).symm)
  exact ⟨d.trans e, hd'', x.trans y⟩

end Ledger

namespace Sound
open Ledger

variable {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c) {k : Prop}
include s

private lemma pad_dep (hi : i ∈ P.active) {r} (hr : 0 ≤ r) :
    Deposit B P k (pad i r) := by
  rintro D _ hd rfl
  let d := le_add_of_nonneg_right (a := D) (pad_nonneg (i := i) hr)
  have h := s.finish_pad hd hi d hr rfl
  exact ⟨d, hd.pad (by simp [hi]), inferInstance, fun _ => h,
    fun _ hj hl => s.rim_pad d hd hj hl hi hr rfl⟩

private lemma pin_dep (hi : i ∈ P.active) (f : Stop p) (hf : k → On f (P.d i).1ᶜ) :
    Deposit B P k (pin i f).1 := by
  intro D E hd he
  have g : Good P.active E := by
    rw [he, ← fee_single_pin]
    exact hd.offset fun _ hn => Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hn).symm _
  have e : D = E - (pin i f).1 := by rw [he,add_sub_cancel_right]
  clear he
  subst D
  exact ⟨sub_le_self _ (pin i f).2, g, s.finish_pin_mono g hi _,
    fun hk => s.finish_pin_off g hi (hf hk),fun hk hj hl => s.rim_off g hj hl hi (hf hk)⟩

private lemma plus_dep (hx : Plus P x) :
    Deposit B P (Free P x) (fee x) := by
  have e : fee x = ∑ i, fee (Pi.single i (x i)) := by rw [← map_sum,Finset.univ_sum_single]
  rw [e]
  apply Finset.sum_induction _ _ (fun _ _ => add_dep) zero_dep
  intro i _
  rw [fee_single]
  by_cases hi : i ∈ P.active
  · exact add_dep (s.pin_dep hi ⟨(x i).1,(hx.nn i).1⟩ (fun h => h i hi))
      (s.pad_dep hi (hx.nn i).2)
  · simp [hx.supp i hi]; exact zero_dep

lemma solid (hx : Plus P x) (d : D ≤ E) (hd : Good P.active D)
    (he : E = D + fee x) : B.Solid P d (Free P x) :=
  let ⟨_,_,h⟩ := s.plus_dep hx D E hd he
  h

lemma solid_offset (h : Plus P (y-x)) (d : D + fee x ≤ D + fee y)
    (hd : Good P.active (D + fee x)) :
    B.Solid P d (Free P (y - x)) :=
  s.solid h d hd (by rw [map_sub,add_assoc,add_sub_cancel])

end Sound

/-- Activate more axes; no further restriction at old axes. -/
structure Expand (P Q : Runs I p) : Prop where
  axes : P.active ⊆ Q.active
  old {i : I} : i ∈ P.active → Q.d i = P.d i

section
omit [Fintype I]

lemma Expand.le [Fintype I] (h : Expand P Q) : P ≤ Q :=
  ⟨h.axes,fun hi => (h.old hi).le⟩

lemma Expand.refl [Fintype I] (P : Runs I p) : Expand P P := ⟨Subset.rfl,fun _ => rfl⟩

lemma Expand.trans [Fintype I] (h : Expand P Q) (k : Expand Q R) : Expand P R :=
  ⟨h.axes.trans k.axes,fun hi => (k.old (h.axes hi)).trans (h.old hi)⟩

lemma Wake.expand [Fintype I] (h : Wake i P Q) : Expand P Q := ⟨h.le.1,h.old⟩

end

namespace Sound
variable {B : Ledger I p (Stop p) C} {c} (s : Sound B c) {W : Coloring}
include s

lemma finish_wake_mono (h : Wake i P Q) (hd : Good P.active D) (X : Tile p W)
    (hx : Q.d i = X.event) : Mono (B.finish.res h.le D) := by
  let a := div_nonneg (hd.nn h.fresh) X.cost_pos.le
  exact (s.finish_pin h hd (f := X.stop a) (by rw [hx]; exact X.stop_on _)
    (by rw [Tile.mass_stop,div_mul_cancel₀ _ X.cost_pos.ne'])).mono

lemma finish_expand_mono {Q} (h : Expand P Q) (hd : Good P.active D)
    (X : I → Tile p W) (hx : ∀ i ∈ Q.active, Q.d i = (X i).event) :
    Mono (B.finish.res h.le D) := by
  have wf : WellFounded (fun Q' Q : Runs I p => Q'.active < Q.active) :=
    InvImage.wf Row.active wellFounded_lt
  induction Q using wf.induction
  rename_i Q ih
  by_cases he : Q.active ⊆ P.active
  · have := B.finish.tr_iso h.le (le_refl D)
      ⟨he,fun hi => (h.old (he hi)).ge⟩ le_rfl
    exact inferInstanceAs (Mono (B.finish.tr h.le _))
  obtain ⟨i,hi,n⟩ := exists_of_ssubset ⟨h.axes,he⟩
  let R : Runs I p := ⟨Q.active \ {i},Q.d⟩
  have g : Expand P R :=
    ⟨fun {_} hm => ⟨h.axes hm,fun e => (ne_of_mem_of_not_mem hm n) e⟩,h.old⟩
  have k : Wake i R Q :=
    ⟨fun m => m.2 rfl,by simp [R,hi],fun _ => rfl⟩
  have lt : R.active < Q.active := sdiff_singleton_ssubset.mpr hi
  rw [B.finish.res_trans g.le k.le]
  have := ih R lt g (fun i m => hx i m.1)
  have := s.finish_wake_mono k (hd.move g.le) (X i) (hx i hi)
  infer_instance

end Sound

/-!
## Schedule for Laurent stages

Conditionally on `t` (Laurent rather than disc), we will shift to
the following twists before taking a filtered colimit. Same-active
stages use the same shift.
-/

variable {t t' : Prop} {S' : Set I} {n m : ℕ}

def dawn (p : Nat.Primes) (n : ℕ) : Duration p × ℝ := (Duration.const p n,n)

lemma dawn_nn (p : Nat.Primes) (n : ℕ) : 0 ≤ dawn p n :=
  ⟨map_nonneg _ n.cast_nonneg,n.cast_nonneg⟩

lemma dawn_mono : Monotone (dawn p) :=
  fun _ _ h => ⟨(Duration.const p).monotone' (Nat.cast_le.mpr h),Nat.cast_le.mpr h⟩

lemma dawn_large (x : Duration p × ℝ) : ∃ n, x ≤ dawn p n := by
  obtain ⟨n,h⟩ := exists_nat_gt (max ‖x.1‖ x.2)
  exact ⟨n,(le_abs_self _).trans (Duration.norm_le_iff.mp ((le_max_left ..).trans h.le)),
    (le_max_right ..).trans h.le⟩

def delay (p : Nat.Primes) (t : Prop) (S : Set I) (n : ℕ) : Offset I p :=
  fun i => if t ∧ i ∈ S then dawn p n else 0

section
omit [Fintype I]

lemma delay_on [Fintype I] {t : Prop} {n : ℕ}
    (ht : t) (hi : i ∈ S) : delay p t S n i = dawn p n := _root_.ite_eq_left ⟨ht,hi⟩

lemma delay_off [Fintype I] {t : Prop} {n : ℕ}
    (hi : i ∉ S) : delay p t S n i = 0 := _root_.ite_eq_right (fun h => hi h.2)

lemma delay_nn [Fintype I] {t : Prop} {n : ℕ} : 0 ≤ delay p t S n :=
  fun i => by simp only [Pi.zero_apply,delay]; split; exact dawn_nn ..; exact le_rfl

@[simp] lemma delay_zero [Fintype I] {t : Prop} : delay p t S 0 = 0 := by
  funext i; simp [delay,dawn]

lemma delay_constant [Fintype I] {t : Prop} {n : ℕ} (h : ¬ t ∨ S = ∅) : delay p t S n = 0 := by
  funext i; rcases h with h|rfl
  · simp [delay,h]
  · simp [delay]

end

lemma delay_le (ht : t → t') (hs : S ⊆ S') (h : n ≤ m) : delay p t S n ≤ delay p t' S' m := by
  intro i
  by_cases g : t ∧ i ∈ S
  · rw [delay_on g.1 g.2,delay_on (ht g.1) (hs g.2)]
    exact dawn_mono h
  · rw [show delay p t S n i = 0 from _root_.ite_eq_right g]
    exact delay_nn i

lemma delay_bound (ht : t) (hx : ∀ i, i ∉ S → x i ≤ 0) : ∃ n, x ≤ delay p t S n := by
  choose k hk using fun i => dawn_large (x i)
  refine ⟨Finset.univ.sup k, fun i => ?_⟩
  by_cases hi : i ∈ S
  · rw [delay_on ht hi]; exact (hk i).trans (dawn_mono (Finset.le_sup (Finset.mem_univ i)))
  · rw [delay_off hi]; exact hx i hi

abbrev nextDay (t : Prop) (S : Set I) (D : T I p) (n : ℕ) : T I p :=
  D + fee (delay p t S n)

lemma next_le (ht : t → t') (hs : S ⊆ S') (d : D ≤ E) (h : n ≤ m) :
    nextDay t S D n ≤ nextDay t' S' E m :=
  add_le_add d (fee_le (delay_le ht hs h))

lemma next_tr (t) (h : P ≤ Q) (d : D ≤ E) (n) :
    nextDay t P.active D n ≤ nextDay t Q.active E n :=
  next_le id h.1 d le_rfl

lemma next_mono (h : n ≤ m) : nextDay t S D n ≤ nextDay t S D m :=
  next_le id Subset.rfl le_rfl h

@[simp] lemma next_zero : nextDay t S D 0 = D := by simp [nextDay]

lemma next_constant (h : ¬ t ∨ S = ∅) : nextDay t S D n = D := by
  simp [nextDay,delay_constant h]

lemma le_next (t S) (D : T I p) (n) : D ≤ nextDay t S D n :=
  next_zero.ge.trans (next_mono n.zero_le)

lemma Good.day (hd : Good S D) (t) (n) : Good S (nextDay t S D n) :=
  hd.offset (fun _ => delay_off)

end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
