module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTable

/-!
# Ordinary finite combinations on discrete types

We equip `Multiset` and `Finset`, on a discrete type,
with readings. The raw types use the
same container. All lengths are **standard**, e.g. even if `A` is tabular,
`Finset A` represents only subsets of bounded size.

An easy way to describe readings is pointwise:

* `Reads` on multisets: counts at all represented points eventually match,
  counts off them are eventually zero (`reads_ms_iff`).
* On finite sets, same with membership as indicator.

These types are again discrete. For bounded lengths they preserve tabularity;
for the subtypes use `open scoped Tablet`.

Note on `LiftsOn` for e.g. mapping over a varying multiset: as usual the
input function has to lift jointly; the uniformity is expressed by uncurrying.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

noncomputable section

open Ultra

variable {A R : Type} [Reps A R] {a : A} {x : Hy R}

/-! ## Pointwise readings of standard values, defaulting to a base value
on unrepresented points -/

structure Records {V : Type} (o : V) (f : A → V) (g : Hy (R → V)) : Prop where
  read {a : A} {x : Hy R} : Reads a x → Ev (g x = f a)
  off {x : Hy R} : (¬∃ a : A, Reads a x) → Ev (g x = o)

namespace Records

variable {V W : Type} {o : V} {p : W} {f : A → V} {u : A → W}
variable {g : Hy (R → V)} {v : Hy (R → W)}

theorem base (o : V) : Records o (fun _ : A => o) (fun _ => o) :=
  ⟨fun _ => .of_forall rfl, fun _ => .of_forall rfl⟩

theorem atPoint [DiscreteZ A] [DecidableEq A] [DecidableEq R]
    (o b : V) (h : Reads a x) :
    Records o (fun i => if i = a then b else o) (fun y => if y = x then b else o) where
  read {i y} g := by
    have : Ev (y = x ↔ i = a) := by rw [ev_iff, ev_const, g.eq_iff h]
    exact this.mono fun z => if_congr z rfl rfl
  off j := (ev_not.mpr (fun e => j ⟨_,h.congr (e.mono Eq.symm)⟩)).mono fun z => ite_eq_right z

theorem map₂ {Z : Type} (h : Records o f g) (j : Records p u v) (P : V → W → Z) :
    Records (P o p) (fun a => P (f a) (u a)) (fun x => P (g x) (v x)) where
  read z := ((h.read z).and (j.read z)).mono fun e => congrArg₂ P e.1 e.2
  off z := ((h.off z).and (j.off z)).mono fun e => congrArg₂ P e.1 e.2

theorem map (h : Records o f g) (P : V → W) :
    Records (P o) (fun a => P (f a)) (fun x => P (g x)) :=
  h.map₂ h (fun s _ => P s)

theorem forall_iff (h : Records o f g) (P : V → Prop) (hp : P o) :
    (∀ a, P (f a)) ↔ Ev (∀ x, P (g x)) := by
  rw [ev_forall]
  constructor
  · intro hy x
    by_cases hex : ∃ a : A, Reads a x
    · exact (h.read hex.choose_spec).mono fun e => e.symm ▸ hy _
    · exact (h.off hex).mono fun e => e.symm ▸ hp
  · intro hy a
    exact ev_const.mp (((h.read (.rep a)).and (hy _)).mono fun e => e.1 ▸ e.2)

theorem forall₂_iff (h : Records o f g) (j : Records p u v) (P : V → W → Prop) (hp : P o p) :
    (∀ a, P (f a) (u a)) ↔ Ev (∀ x, P (g x) (v x)) :=
  (h.map₂ j P).forall_iff id hp

theorem congr (h : Records o f g) {g' : Hy (R → V)} (e : Ev (g = g')) : Records o f g' where
  read z := ((h.read z).and e).mono fun t => by rw [← t.2, t.1]
  off z := ((h.off z).and e).mono fun t => by rw [← t.2, t.1]

variable {U S : Type} {e : U → A → V} {r : S → R → V}

theorem eq_iff {a b : U} {x y : Hy S}
    (he : Function.Injective e) (hr : Function.Injective r)
    (h : Records o (e a) (r x)) (j : Records o (e b) (r y)) :
    a = b ↔ Ev (x = y) := by
  simpa only [← funext_iff, he.eq_iff, hr.eq_iff] using h.forall₂_iff j Eq rfl

structure Encodes (o : V) (e : U → A → V) (r : S → R → V) : Prop where
  sep : Function.Injective e
  raw : Function.Injective r
  ex (a : U) : ∃ x : Hy S, Records o (e a) (r x)

@[expose, instance_reducible] def Encodes.reps (h : Encodes o e r) : Reps U S where
  Reads a x := Records o (e a) (r x)
  exists_reads := h.ex
  unique hx hy := (eq_iff h.sep h.raw hx hy).mpr (.of_forall rfl)
  congr hx hxy := hx.congr (hxy.mono (congrArg r))

theorem Encodes.discrete (h : Encodes o e r) : @DiscreteZ U S h.reps :=
  letI := h.reps
  ⟨fun hx hy => (eq_iff h.sep h.raw hx hy).mp rfl⟩

end Records

variable {B S C T : Type} [Reps B S] [Reps C T]
variable {U : Set C}

/-! ## Multisets -/

section Multiset

variable [DiscreteZ A] {m n : Multiset A} {mx nx : Hy (Multiset R)}

section
variable [DecidableEq A] [DecidableEq R]

theorem Records.ms_cons (h : Reads a x) (j : Records 0 (m.count ·) (mx.count ·)) :
    Records 0 ((a ::ₘ m).count ·) ((x ::ₘ mx).count ·) := by
  simp only [Multiset.count_cons]
  exact j.map₂ (.atPoint 0 1 h) (· + ·)

theorem Records.ms :
    Encodes 0 (fun m : Multiset A => (m.count ·)) (fun mx : Multiset R => (mx.count ·)) where
  sep _ _ e := Multiset.ext.mpr (congrFun e)
  raw _ _ e := Multiset.ext.mpr (congrFun e)
  ex m := by
    induction m using Multiset.induction with
    | empty =>
      refine ⟨0,?_⟩
      simp only [Multiset.count_zero]
      exact .base _
    | cons a _ ih =>
      obtain ⟨_,g⟩ := ih
      exact ⟨_,Records.ms_cons (.rep a) g⟩

end

open scoped Classical in
instance : Reps (Multiset A) (Multiset R) := Records.ms.reps

open scoped Classical in
instance : DiscreteZ (Multiset A) := Records.ms.discrete

section
variable [da : DecidableEq A] [dr : DecidableEq R]

theorem reads_ms_iff :
    Reads m mx ↔ Records 0 (m.count ·) (mx.count ·) := by
  cases Subsingleton.elim da (Classical.typeDecidableEq A)
  cases Subsingleton.elim dr (Classical.typeDecidableEq R)
  exact Iff.rfl

theorem Reads.ms (h : Reads m mx) :
    Records 0 (m.count ·) (mx.count ·) := reads_ms_iff.mp h

theorem Reads.count (h : Reads m mx) (j : Reads a x) : Reads (m.count a) (mx.count x) :=
  StandardZ.reads_iff.mpr (h.ms.read j)

theorem Reads.ms_sub (h : Reads m mx) (j : Reads n nx) : Reads (m - n) (mx - nx) := by
  simp only [reads_ms_iff, Multiset.count_sub]
  exact h.ms.map₂ j.ms (· - ·)

end

theorem Reads.ms_empty : Reads (0 : Multiset A) 0 := by
  classical
  simp only [reads_ms_iff, Multiset.count_zero]
  exact .base _

theorem Reads.ms_cons (h : Reads a x) (j : Reads m mx) : Reads (a ::ₘ m) (x ::ₘ mx) := by
  classical
  exact reads_ms_iff.mpr (Records.ms_cons h j.ms)

theorem Reads.ms_singleton (h : Reads a x) : Reads ({a} : Multiset A) {x} :=
  h.ms_cons .ms_empty

theorem Reads.ms_add (h : Reads m mx) (j : Reads n nx) : Reads (m + n) (mx + nx) := by
  classical
  simp only [reads_ms_iff, Multiset.count_add]
  exact h.ms.map₂ j.ms (· + ·)

theorem Reads.ms_mem (h : Reads m mx) (j : Reads a x) : Reads (a ∈ m) (x ∈ mx) := by
  classical
  rw [StandardZ.reads_iff]
  simp only [← Multiset.count_pos]
  exact (h.ms.read j).mono (congrArg (0 < ·))

theorem Reads.ms_le (h : Reads m mx) (j : Reads n nx) : Reads (m ≤ n) (mx ≤ nx) := by
  classical
  simp only [reads_prop_iff, Multiset.le_iff_count]
  exact h.ms.forall₂_iff j.ms (· ≤ ·) le_rfl

theorem Reads.ms_nodup (h : Reads m mx) : Reads m.Nodup mx.Nodup := by
  classical
  simp only [reads_prop_iff, Multiset.nodup_iff_count_le_one]
  exact h.ms.forall_iff (· ≤ 1) (Nat.zero_le _)

theorem Reads.of_mem_ms (h : Reads m mx) (hx : Ev (x ∈ mx)) :
    ∃ a ∈ m, Reads a x := by
  classical
  obtain ⟨a,j⟩ : ∃ a : A, Reads a x :=
    by_contra fun g => ev_const.mp
      (((h.ms.off g).and hx).mono fun e => (Multiset.count_pos.mpr e.2).ne' e.1)
  exact ⟨a,(h.ms_mem j).of_ev hx,j⟩

theorem Reads.ms_card (h : Reads m mx) : Reads m.card mx.card := by
  induction m using Multiset.induction generalizing mx with
  | empty =>
    exact (.standard 0 : Reads (0 : ℕ) _).congr
      ((Reads.ms_empty.ev_eq h).mono fun e => by rw [← e]; rfl)
  | cons a m ih =>
    have hm := ih (.rep m)
    rw [Multiset.card_cons, StandardZ.reads_iff]
    exact ((h.ev_eq ((Reads.rep a).ms_cons (.rep m))).and hm.ev_standard).mono fun e => by
      rw [e.1, Multiset.card_cons, e.2]

/-- Lift a fold or related operation on a finite multiset, by compatibility
with empty and cons. -/
theorem Reads.ms_rec (h : Reads m mx) (f : Multiset A → B) (g : Hy (Multiset R → S))
    (empty : Reads (f 0) (g 0))
    (cons : ∀ {a : A} {x : Hy R} {n : Multiset A} {nx : Hy (Multiset R)},
      a ∈ m → Reads a x → Reads n nx → Reads (f n) (g nx) →
      Reads (f (a ::ₘ n)) (g (x ::ₘ nx))) :
    Reads (f m) (g mx) := by
  induction m using Multiset.induction generalizing mx with
  | empty => exact empty.congr ((Reads.ms_empty.ev_eq h).mono fun e => by rw [e])
  | cons a m ih =>
    have z := ih (.rep m) (fun _h => cons (Multiset.mem_cons_of_mem _h))
    have h' := (Reads.rep a).ms_cons (.rep m)
    refine (cons (Multiset.mem_cons_self ..) (.rep a) (.rep m) z).congr ?_
    exact (h'.ev_eq h).mono fun e => by rw [e]

theorem Reads.ms_map [DiscreteZ B] (h : Reads m mx) {f : A → B} {g : Hy (R → S)}
    (j : ModelsOn f g {a | a ∈ m}) : Reads (m.map f) (mx.map g) :=
  h.ms_rec (Multiset.map f) (Multiset.map g)
    (by simp only [Multiset.map_zero]; exact .ms_empty)
    (fun ha hx _ ih => by simp only [Multiset.map_cons]; exact (j ha hx).ms_cons ih)

theorem Reads.ms_bind [DiscreteZ B] (h : Reads m mx) {f : A → Multiset B} {g : Hy (R → Multiset S)}
    (j : ModelsOn f g {a | a ∈ m}) : Reads (m.bind f) (mx.bind g) :=
  h.ms_rec (fun n => n.bind f) (fun n => n.bind g)
    (by simp only [Multiset.zero_bind]; exact .ms_empty)
    (fun ha hx _ ih => by simp only [Multiset.cons_bind]; exact (j ha hx).ms_add ih)

theorem Reads.branch {b c : B} {y z : Hy S} {p : Prop} {q : Hy Prop}
    [Decidable p] [∀ [UIdx], Decidable q]
    (hq : Reads p q) (hy : Reads b y) (hz : Reads c z) :
    Reads (if p then b else c) (if q then y else z) := by
  by_cases hp : p
  · rw [ite_eq_left hp]
    exact hy.congr ((hq.ev hp).mono fun e => (ite_eq_left e).symm)
  · rw [ite_eq_right hp]
    exact hz.congr ((ev_not.mpr ((reads_prop_iff.mp hq).not.mp hp)).mono fun e => (ite_eq_right e).symm)

theorem Reads.ms_filter (h : Reads m mx) {f : A → Prop} {g : Hy (R → Prop)}
    [DecidablePred f] [∀ [UIdx], DecidablePred g] (j : ModelsOn f g {a | a ∈ m}) :
    Reads (m.filter f) (mx.filter g) := by
  refine h.ms_rec (Multiset.filter f) (Multiset.filter g) ?_ ?_
  · simp only [Multiset.filter_zero]
    exact .ms_empty
  · intro _ _ _ _ ha hx _ ih
    simp only [Multiset.filter_cons]
    exact ((j ha hx).branch hx.ms_singleton .ms_empty).ms_add ih

theorem Reads.ms_dedup [DecidableEq A] [DecidableEq R] (h : Reads m mx) :
    Reads m.dedup mx.dedup := by
  simp only [reads_ms_iff, Multiset.count_dedup, ← Multiset.count_pos]
  exact h.ms.map fun i => if 0 < i then 1 else 0

theorem Reads.ms_replicate {k : ℕ} {l : Hy ℕ} (h : Reads k l) (j : Reads a x) :
    Reads (Multiset.replicate k a) (Multiset.replicate l x) := by
  suffices ∀ i : ℕ, Reads (Multiset.replicate i a) (Multiset.replicate i x) from
    (this k).congr (h.ev_standard.mono fun e => by rw [e])
  intro i
  induction i with
  | zero => exact .ms_empty
  | succ _ ih =>
    simp only [Multiset.replicate_succ]
    exact j.ms_cons ih

theorem Reads.ms_powerset (h : Reads m mx) : Reads m.powerset mx.powerset := by
  refine h.ms_rec Multiset.powerset Multiset.powerset ?_ ?_
  · simp only [Multiset.powerset_zero]
    exact .ms_singleton .ms_empty
  · intro _ _ _ _ _ hx _ ih
    simp only [Multiset.powerset_cons]
    exact ih.ms_add (ih.ms_map fun _ _ _ g => hx.ms_cons g)

theorem Reads.of_ms_le (h : Reads m mx) (j : Ev (nx ≤ mx)) :
    ∃ n ≤ m, Reads n nx := by
  simpa only [Multiset.mem_powerset] using h.ms_powerset.of_mem_ms (j.mono Multiset.mem_powerset.mpr)

theorem Reads.ms_sum [AddCommGroup B] [AddCommGroup S] [RepsGroup B S]
    (h : Reads m mx) {f : A → B} {g : Hy (R → S)} (j : ModelsOn f g {a | a ∈ m}) :
    Reads (m.map f).sum (mx.map g).sum := by
  refine h.ms_rec (fun n => (n.map f).sum) (fun n => (n.map g).sum) ?_ ?_
  · simp only [Multiset.map_zero, Multiset.sum_zero]
    exact .zero
  · intro _ _ _ _ ha hx _ ih
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (j ha hx).add ih

theorem Reads.ms_prod [CommMonoid B] [CommMonoid S] [RepsMul B S] [RepsOne B S]
    (h : Reads m mx) {f : A → B} {g : Hy (R → S)} (j : ModelsOn f g {a | a ∈ m}) :
    Reads (m.map f).prod (mx.map g).prod := by
  refine h.ms_rec (fun n => (n.map f).prod) (fun n => (n.map g).prod) ?_ ?_
  · simp only [Multiset.map_zero, Multiset.prod_zero]
    exact .one
  · intro _ _ _ _ ha hx _ ih
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (j ha hx).mul ih

namespace LiftsOn
open scoped Classical

variable {M N : C → Multiset A} {b : C → A} {k : C → ℕ}

theorem count [DecidableEq A] (h : LiftsOn M U) (j : LiftsOn b U) :
    LiftsOn (fun c => (M c).count (b c)) U :=
  ⟨fun x => (h.model x).count (j.model x),
    fun _ hs _ hx => .count (h.models hs hx) (j.models hs hx)⟩

theorem ms_cons (h : LiftsOn b U) (j : LiftsOn M U) :
    LiftsOn (fun c => b c ::ₘ M c) U :=
  ⟨fun x => h.model x ::ₘ j.model x, fun _ hs _ hx => .ms_cons (h.models hs hx) (j.models hs hx)⟩

theorem ms_singleton (h : LiftsOn b U) :
    LiftsOn (fun c => ({b c} : Multiset A)) U :=
  ⟨fun x => {h.model x}, fun _ hs _ hx => .ms_singleton (h.models hs hx)⟩

theorem ms_add (h : LiftsOn M U) (j : LiftsOn N U) :
    LiftsOn (fun c => M c + N c) U :=
  ⟨fun x => h.model x + j.model x, fun _ hs _ hx => .ms_add (h.models hs hx) (j.models hs hx)⟩

theorem ms_sub [DecidableEq A] (h : LiftsOn M U) (j : LiftsOn N U) :
    LiftsOn (fun c => M c - N c) U :=
  ⟨fun x => h.model x - j.model x, fun _ hs _ hx => .ms_sub (h.models hs hx) (j.models hs hx)⟩

theorem ms_mem (h : LiftsOn M U) (j : LiftsOn b U) :
    LiftsOn (fun c => b c ∈ M c) U :=
  ⟨fun x => j.model x ∈ h.model x, fun _ hs _ hx => .ms_mem (h.models hs hx) (j.models hs hx)⟩

theorem ms_le (h : LiftsOn M U) (j : LiftsOn N U) :
    LiftsOn (fun c => M c ≤ N c) U :=
  ⟨fun x => h.model x ≤ j.model x, fun _ hs _ hx => .ms_le (h.models hs hx) (j.models hs hx)⟩

theorem ms_nodup (h : LiftsOn M U) :
    LiftsOn (fun c => (M c).Nodup) U :=
  ⟨fun x => (h.model x).Nodup, fun _ hs _ hx => .ms_nodup (h.models hs hx)⟩

theorem ms_card (h : LiftsOn M U) :
    LiftsOn (fun c => (M c).card) U :=
  ⟨fun x => (h.model x).card, fun _ hs _ hx => .ms_card (h.models hs hx)⟩

theorem ms_dedup [DecidableEq A] (h : LiftsOn M U) :
    LiftsOn (fun c => (M c).dedup) U :=
  ⟨fun x => (h.model x).dedup, fun _ hs _ hx => .ms_dedup (h.models hs hx)⟩

theorem ms_powerset (h : LiftsOn M U) :
    LiftsOn (fun c => (M c).powerset) U :=
  ⟨fun x => (h.model x).powerset, fun _ hs _ hx => .ms_powerset (h.models hs hx)⟩

theorem ms_replicate (h : LiftsOn k U) (j : LiftsOn b U) :
    LiftsOn (fun c => Multiset.replicate (k c) (b c)) U :=
  ⟨fun x => Multiset.replicate (h.model x) (j.model x),
    fun _ hs _ hx => .ms_replicate (h.models hs hx) (j.models hs hx)⟩

theorem ms_map [DiscreteZ B] {f : C → A → B} (h : LiftsOn M U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ p.2 ∈ M p.1}) :
    LiftsOn (fun c => (M c).map (f c)) U :=
  ⟨fun x => (h.model x).map (fun y => j.model (x,y)), fun c hs _ hx =>
    (h.models hs hx).ms_map (fun a ha _ hy => j.models (a := (c,a)) ⟨hs,ha⟩ (hx.pair hy))⟩

theorem ms_bind [DiscreteZ B] {f : C → A → Multiset B} (h : LiftsOn M U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ p.2 ∈ M p.1}) :
    LiftsOn (fun c => (M c).bind (f c)) U :=
  ⟨fun x => (h.model x).bind (fun y => j.model (x,y)), fun c hs _ hx =>
    (h.models hs hx).ms_bind (fun a ha _ hy => j.models (a := (c,a)) ⟨hs,ha⟩ (hx.pair hy))⟩

theorem ms_filter {f : C → A → Prop} [∀ c, DecidablePred (f c)] (h : LiftsOn M U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ p.2 ∈ M p.1}) :
    LiftsOn (fun c => (M c).filter (f c)) U :=
  ⟨fun x => (h.model x).filter (fun y => j.model (x,y)), fun c hs _ hx =>
    (h.models hs hx).ms_filter (fun a ha _ hy => j.models (a := (c,a)) ⟨hs,ha⟩ (hx.pair hy))⟩

theorem ms_sum [AddCommGroup B] [AddCommGroup S] [RepsGroup B S] {f : C → A → B} (h : LiftsOn M U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ p.2 ∈ M p.1}) :
    LiftsOn (fun c => ((M c).map (f c)).sum) U :=
  ⟨fun x => ((h.model x).map (fun y => j.model (x,y))).sum, fun c hs _ hx =>
    (h.models hs hx).ms_sum (fun a ha _ hy => j.models (a := (c,a)) ⟨hs,ha⟩ (hx.pair hy))⟩

theorem ms_prod [CommMonoid B] [CommMonoid S] [RepsMul B S] [RepsOne B S]
    {f : C → A → B} (h : LiftsOn M U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ p.2 ∈ M p.1}) :
    LiftsOn (fun c => ((M c).map (f c)).prod) U :=
  ⟨fun x => ((h.model x).map (fun y => j.model (x,y))).prod, fun c hs _ hx =>
    (h.models hs hx).ms_prod (fun a ha _ hy => j.models (a := (c,a)) ⟨hs,ha⟩ (hx.pair hy))⟩

theorem ms_all {f : C → A → Prop} (h : LiftsOn M U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ p.2 ∈ M p.1}) :
    LiftsOn (fun c => ∀ a ∈ M c, f c a) U :=
  ((h.ms_filter j).eq h).congr fun _ _ => propext Multiset.filter_eq_self

theorem ms_ex {f : C → A → Prop} (h : LiftsOn M U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ p.2 ∈ M p.1}) :
    LiftsOn (fun c => ∃ a ∈ M c, f c a) U :=
  (h.ms_all (f := fun c a => ¬ f c a) j.not).not.congr fun _ _ => by
    simp only [not_forall, not_not, exists_prop]

end LiftsOn
end Multiset

/-! ## Finsets -/

section Finset

variable [DiscreteZ A] {s t : Finset A} {u v : Hy (Finset R)}

theorem Records.fs : Encodes False (fun s : Finset A => (· ∈ s))
    (fun u : Finset R => (· ∈ u)) where
  sep _ _ e := Finset.ext (fun a => (congrFun e a).to_iff)
  raw _ _ e := Finset.ext (fun a => (congrFun e a).to_iff)
  ex s := by
    classical
    obtain ⟨m,h⟩ := exists_reads s.val
    refine ⟨m.toFinset,?_⟩
    simp only [Multiset.mem_toFinset]
    simpa only [Multiset.count_pos, Finset.mem_val, lt_self_iff_false] using h.ms.map (0 < ·)

instance : Reps (Finset A) (Finset R) := Records.fs.reps

instance : DiscreteZ (Finset A) := Records.fs.discrete

theorem reads_fs_iff : Reads s u ↔ Records False (· ∈ s) (· ∈ u) := .rfl

namespace Reads

theorem fs (h : Reads s u) : Records False (· ∈ s) (· ∈ u) := h

theorem fs_val (h : Reads s u) : Reads s.val u.val := by
  classical
  simp only [reads_ms_iff, Multiset.count_eq_of_nodup (Finset.nodup _), Finset.mem_val]
  constructor
  · intro _ _ g
    exact (h.fs.read g).mono fun e => if_congr e.to_iff rfl rfl
  · intro _ g
    exact (h.fs.off g).mono fun e => ite_eq_right e.to_iff.mp

theorem of_fs_val (h : Reads s.val u.val) : Reads s u := by
  classical
  rw [reads_fs_iff]
  simpa only [Multiset.count_pos, Finset.mem_val, lt_self_iff_false] using h.ms.map (0 < ·)

theorem fs_mem (h : Reads s u) (j : Reads a x) : Reads (a ∈ s) (x ∈ u) :=
  h.fs_val.ms_mem j

theorem of_mem_fs (h : Reads s u) (hx : Ev (x ∈ u)) :
    ∃ a ∈ s, Reads a x :=
  h.fs_val.of_mem_ms hx

theorem fs_card (h : Reads s u) : Reads s.card u.card := h.fs_val.ms_card
theorem fs_empty : Reads (∅ : Finset A) ∅ := of_fs_val .ms_empty
theorem fs_singleton (h : Reads a x) : Reads ({a} : Finset A) {x} := of_fs_val h.ms_singleton

theorem ms_toFinset [DecidableEq A] [DecidableEq R]
    {m : Multiset A} {mx : Hy (Multiset R)} (h : Reads m mx) :
    Reads m.toFinset mx.toFinset := of_fs_val h.ms_dedup

theorem fs_filter {f : A → Prop} {g : Hy (R → Prop)}
    [DecidablePred f] [∀ [UIdx], DecidablePred g]
    (h : Reads s u) (j : ModelsOn f g s) :
    Reads (s.filter f) (u.filter g) :=
  of_fs_val (h.fs_val.ms_filter j)

theorem fs_image [DiscreteZ B] [DecidableEq B] [DecidableEq S]
    {f : A → B} {g : Hy (R → S)} (h : Reads s u) (j : ModelsOn f g s) :
    Reads (s.image f) (u.image g) :=
  (h.fs_val.ms_map j).ms_toFinset

theorem fs_biUnion [DiscreteZ B] [DecidableEq B] [DecidableEq S]
    {f : A → Finset B} {g : Hy (R → Finset S)} (h : Reads s u) (j : ModelsOn f g s) :
    Reads (s.biUnion f) (u.biUnion g) :=
  (h.fs_val.ms_bind (f := fun a => (f a).val) (g := fun x => (g x).val)
    fun _ ha _ hx => (j ha hx).fs_val).ms_toFinset

theorem fs_subset (h : Reads s u) (j : Reads t v) : Reads (s ⊆ t) (u ⊆ v) :=
  reads_prop_iff.mpr (h.fs.forall₂_iff j.fs (fun p q => p → q) id)

theorem fs_sum [AddCommGroup B] [AddCommGroup S] [RepsGroup B S]
    {f : A → B} {g : Hy (R → S)} (h : Reads s u) (j : ModelsOn f g s) :
    Reads (s.sum f) (u.sum g) :=
  h.fs_val.ms_sum j

theorem fs_prod [CommMonoid B] [CommMonoid S] [RepsMul B S] [RepsOne B S]
    {f : A → B} {g : Hy (R → S)} (h : Reads s u) (j : ModelsOn f g s) :
    Reads (s.prod f) (u.prod g) :=
  h.fs_val.ms_prod j

variable [DecidableEq A] [DecidableEq R]

theorem fs_union (h : Reads s u) (j : Reads t v) : Reads (s ∪ t) (u ∪ v) := by
  simpa only [reads_fs_iff, Finset.mem_union, or_false] using h.fs.map₂ j.fs Or

theorem fs_inter (h : Reads s u) (j : Reads t v) : Reads (s ∩ t) (u ∩ v) := by
  simpa only [reads_fs_iff, Finset.mem_inter, and_false] using h.fs.map₂ j.fs And

theorem fs_sdiff (h : Reads s u) (j : Reads t v) : Reads (s \ t) (u \ v) := by
  simpa only [reads_fs_iff, Finset.mem_sdiff, false_and] using h.fs.map₂ j.fs (fun p q => p ∧ ¬ q)

theorem fs_insert (h : Reads a x) (j : Reads s u) : Reads (insert a s) (insert x u) := by
  simpa using h.fs_singleton.fs_union j

end Reads

namespace LiftsOn
open scoped Classical

variable {M N : C → Finset A} {b : C → A} {I : C → Multiset A}

theorem fs_val (h : LiftsOn M U) :
    LiftsOn (fun c => (M c).val) U :=
  ⟨fun x => (h.model x).val, fun _ hs _ hx => .fs_val (h.models hs hx)⟩

theorem fs_card (h : LiftsOn M U) :
    LiftsOn (fun c => (M c).card) U :=
  ⟨fun x => (h.model x).card, fun _ hs _ hx => .fs_card (h.models hs hx)⟩

theorem fs_singleton (h : LiftsOn b U) :
    LiftsOn (fun c => ({b c} : Finset A)) U :=
  ⟨fun x => {h.model x}, fun _ hs _ hx => .fs_singleton (h.models hs hx)⟩

theorem ms_toFinset [DecidableEq A] (h : LiftsOn I U) :
    LiftsOn (fun c => (I c).toFinset) U :=
  ⟨fun x => (h.model x).toFinset, fun _ hs _ hx => .ms_toFinset (h.models hs hx)⟩

theorem fs_mem (h : LiftsOn M U) (j : LiftsOn b U) :
    LiftsOn (fun c => b c ∈ M c) U :=
  ⟨fun x => j.model x ∈ h.model x, fun _ hs _ hx => .fs_mem (h.models hs hx) (j.models hs hx)⟩

theorem fs_subset (h : LiftsOn M U) (j : LiftsOn N U) :
    LiftsOn (fun c => M c ⊆ N c) U :=
  ⟨fun x => h.model x ⊆ j.model x, fun _ hs _ hx => .fs_subset (h.models hs hx) (j.models hs hx)⟩

theorem fs_union [DecidableEq A] (h : LiftsOn M U) (j : LiftsOn N U) :
    LiftsOn (fun c => M c ∪ N c) U :=
  ⟨fun x => h.model x ∪ j.model x, fun _ hs _ hx => .fs_union (h.models hs hx) (j.models hs hx)⟩

theorem fs_inter [DecidableEq A] (h : LiftsOn M U) (j : LiftsOn N U) :
    LiftsOn (fun c => M c ∩ N c) U :=
  ⟨fun x => h.model x ∩ j.model x, fun _ hs _ hx => .fs_inter (h.models hs hx) (j.models hs hx)⟩

theorem fs_sdiff [DecidableEq A] (h : LiftsOn M U) (j : LiftsOn N U) :
    LiftsOn (fun c => M c \ N c) U :=
  ⟨fun x => h.model x \ j.model x, fun _ hs _ hx => .fs_sdiff (h.models hs hx) (j.models hs hx)⟩

theorem fs_insert [DecidableEq A] (h : LiftsOn b U) (j : LiftsOn M U) :
    LiftsOn (fun c => insert (b c) (M c)) U :=
  ⟨fun x => insert (h.model x) (j.model x),
    fun _ hs _ hx => .fs_insert (h.models hs hx) (j.models hs hx)⟩

theorem fs_image [DiscreteZ B] [DecidableEq B] {f : C → A → B} (h : LiftsOn M U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ p.2 ∈ M p.1}) :
    LiftsOn (fun c => (M c).image (f c)) U :=
  ⟨fun x => (h.model x).image (fun y => j.model (x,y)), fun c hs _ hx =>
    (h.models hs hx).fs_image (fun a ha _ hy => j.models (a := (c,a)) ⟨hs,ha⟩ (hx.pair hy))⟩

theorem fs_biUnion [DiscreteZ B] [DecidableEq B] {f : C → A → Finset B} (h : LiftsOn M U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ p.2 ∈ M p.1}) :
    LiftsOn (fun c => (M c).biUnion (f c)) U :=
  ⟨fun x => (h.model x).biUnion (fun y => j.model (x,y)), fun c hs _ hx =>
    (h.models hs hx).fs_biUnion (fun a ha _ hy => j.models (a := (c,a)) ⟨hs,ha⟩ (hx.pair hy))⟩

theorem fs_filter {f : C → A → Prop} [∀ c, DecidablePred (f c)] (h : LiftsOn M U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ p.2 ∈ M p.1}) :
    LiftsOn (fun c => (M c).filter (f c)) U :=
  ⟨fun x => (h.model x).filter (fun y => j.model (x,y)), fun c hs _ hx =>
    (h.models hs hx).fs_filter (fun a ha _ hy => j.models (a := (c,a)) ⟨hs,ha⟩ (hx.pair hy))⟩

theorem fs_sum [AddCommGroup B] [AddCommGroup S] [RepsGroup B S] {f : C → A → B} (h : LiftsOn M U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ p.2 ∈ M p.1}) :
    LiftsOn (fun c => (M c).sum (f c)) U :=
  ⟨fun x => (h.model x).sum (fun y => j.model (x,y)), fun c hs _ hx =>
    (h.models hs hx).fs_sum (fun a ha _ hy => j.models (a := (c,a)) ⟨hs,ha⟩ (hx.pair hy))⟩

theorem fs_prod [CommMonoid B] [CommMonoid S] [RepsMul B S] [RepsOne B S]
    {f : C → A → B} (h : LiftsOn M U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ p.2 ∈ M p.1}) :
    LiftsOn (fun c => (M c).prod (f c)) U :=
  ⟨fun x => (h.model x).prod (fun y => j.model (x,y)), fun c hs _ hx =>
    (h.models hs hx).fs_prod (fun a ha _ hy => j.models (a := (c,a)) ⟨hs,ha⟩ (hx.pair hy))⟩

theorem fs_all {f : C → A → Prop} (h : LiftsOn M U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ p.2 ∈ M p.1}) :
    LiftsOn (fun c => ∀ a ∈ M c, f c a) U := h.fs_val.ms_all j

end LiftsOn
end Finset

/-! ## Bounded lengths -/

open scoped Tablet

variable [Zoom]

/-- Tabular, with a bound on the table size. -/
def TabBound (A : Type) {R : Type} [Reps A R] (bound : K) : Prop :=
  ∃ _ : Tabular A, tabCard A ≤ bound

namespace TabBound
variable {r s : K}

theorem tabular (h : TabBound A r) : Tabular A := h.choose

theorem bound [Tabular A] (h : TabBound A r) : tabCard A ≤ r := h.choose_spec

theorem exact (A : Type) {R : Type} [Reps A R] [Tabular A] :
    TabBound A (tabCard A) := ⟨‹_›,le_rfl⟩

theorem mono (h : TabBound A r) (le : r ≤ s) : TabBound A s :=
  letI := h.tabular
  ⟨‹_›,h.bound.trans le⟩

theorem nonneg (h : TabBound A r) : 0 ≤ r :=
  letI := h.tabular
  tabCard_nonneg.trans h.bound

theorem unit : TabBound Unit 1 :=
  .mono (.exact _) (by rw [tabCard_fintype]; simp)

theorem of_surj [DiscreteZ B] {f : A → B} (h : TabBound A r)
    (hf : Lifts f) (hs : Function.Surjective f) :
    TabBound B r :=
  letI := h.tabular
  letI := Tabular.of_surjective hf hs
  ⟨‹_›,(tabCard_le_of_surj hf hs).trans h.bound⟩

theorem sum (h : TabBound A r) (j : TabBound B s) :
    TabBound (A ⊕ B) (r + s) :=
  letI := h.tabular
  letI := j.tabular
  .mono (.exact _) (tabCard_sum.le.trans (add_le_add h.bound j.bound))

theorem prod (h : TabBound A r) (j : TabBound B s) :
    TabBound (A × B) (r * s) :=
  letI := h.tabular
  letI := j.tabular
  .mono (.exact _) (tabCard_prod.le.trans
    (mul_le_mul h.bound j.bound tabCard_nonneg h.nonneg))

theorem ms [DiscreteZ A] (h : TabBound A r) (n : ℕ) :
    TabBound {m : Multiset A // m.card ≤ n} ((r + 1)^n) := by
  let e (n : ℕ) : Unit → {m : Multiset A // m.card ≤ n} := fun _ => ⟨0,by simp⟩
  have he (n : ℕ) : Lifts (e n) := .const _
  induction n with
  | zero =>
    rw [pow_zero]
    exact unit.of_surj (he 0) (fun ⟨m,hm⟩ => ⟨(),Subtype.ext (by simpa using hm) |>.symm⟩)
  | succ n ih =>
    let f : A × {m : Multiset A // m.card ≤ n} → {m : Multiset A // m.card ≤ n+1} :=
      fun p => ⟨p.1 ::ₘ p.2.val,by simpa using p.2.property⟩
    have hf : Lifts f := .subtype_mk (.ms_cons (.fst .id) (.val (.snd .id))) _
    refine .mono ((unit.sum (h.prod ih)).of_surj (lifts_sum_elim (he _) hf) ?_) ?_
    · rintro ⟨m,hm⟩
      cases m using Multiset.induction with
      | empty => exact ⟨.inl (),rfl⟩
      | cons a m => exact ⟨.inr (a,⟨m,by simpa using hm⟩),rfl⟩
    · rw [pow_succ', add_mul, one_mul, add_comm 1]
      exact add_le_add le_rfl (one_le_pow₀ (le_add_of_nonneg_left h.nonneg))

theorem fs [DiscreteZ A] (h : TabBound A r) (n : ℕ) :
    TabBound {s : Finset A // s.card ≤ n} ((r + 1)^n) := by
  classical
  let f : {m : Multiset A // m.card ≤ n} → {s : Finset A // s.card ≤ n} :=
    fun p => ⟨p.val.toFinset,p.val.toFinset_card_le.trans p.property⟩
  have hf : Lifts f := .subtype_mk (.ms_toFinset (.val .id)) _
  exact (h.ms n).of_surj hf (fun ⟨s,hs⟩ =>
    ⟨⟨s.val,hs⟩,Subtype.ext (by simp only [f, Finset.val_toFinset])⟩)

end TabBound

instance [Tabular A] (n : ℕ) : Tabular {m : Multiset A // m.card ≤ n} :=
  ((TabBound.exact A).ms n).tabular

instance [Tabular A] (n : ℕ) : Tabular {s : Finset A // s.card ≤ n} :=
  ((TabBound.exact A).fs n).tabular

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
