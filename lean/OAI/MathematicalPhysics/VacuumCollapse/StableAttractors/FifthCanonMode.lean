module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonRig
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilReckon

/-!
# Charge modes, twisting and coefficient prices

Basic API for the rig and weather calculus:

* Carrier modes. In particular `Only.mode_cut`, factoring single-mode
  interactions through opposite-beam data.
* Flat twisting of derivatives. Transfer of prices (`Worth`, `RateLink`).
* Budgets. In particular `funded_nil`: controlling the inverses from
  the empty degree, via finite geometric series.
* Initial rules for lineups and rephased data.
* `reckon` rules.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Reckon

open ER Finset

namespace Fifth.Canon

variable (j : Slot) (a b : Bool)

@[simp] theorem mem_both : j ∈ both a ↔ j.1 = a := by
  rcases j with ⟨_, _ | _⟩ <;> simp [both]

@[simp] theorem mem_triple (k : Slot) :
    k ∈ triple j ↔ k = j ∨ k.1 = (!j.1) := by simp [triple]

@[simp] theorem card_both : (both a).card = 2 := by simp [both]
@[simp] theorem card_triple : (triple j).card = 3 := by simp [triple]
@[simp] theorem card_mixed : (mixed a b).card = 2 := by simp [mixed]

theorem slot_univ :
    (univ : Chord) = {(false, true), (false, false), (true, true), (true, false)} := by
  ext ⟨_ | _, _ | _⟩ <;> simp

@[simp] theorem card_slot_univ : (univ : Chord).card = 4 := by simp [slot_univ]

/-- The sixteen possible slot sets. -/
@[elab_as_elim] theorem Chord.cases {motive : Chord → Prop} (s : Chord)
    (empty : motive ∅) (single : ∀ i, motive {i}) (pair : ∀ x, motive (both x))
    (pair' : ∀ x y, motive (mixed x y)) (last : ∀ i, motive (triple i))
    (full : motive univ) : motive s := by
  have h : ∀ s : Chord, s = ∅ ∨ (∃ i, s = {i}) ∨ (∃ a, s = both a) ∨
      (∃ a b, s = mixed a b) ∨ (∃ i, s = triple i) ∨ s = univ := by decide +kernel
  rcases h s with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl
  exacts [empty, single _, pair _, pair' .., last _, full]

variable {s t : Chord}

@[simp] theorem charge_empty : charge a ∅ = 0 := by simp [charge]
@[simp] theorem charge_both : charge a (both b) = 0 := by
  simp [charge, both, slotSign]; split <;> rfl
@[simp] theorem charge_single : charge a {j} = if j.1 = a then slotSign j else 0 := by
  simp [charge]
@[simp] theorem charge_triple :
    charge a (triple j) = if j.1 = a then slotSign j else 0 := by
  unfold charge triple
  rw [sum_insert (by simp), ← charge, charge_both, add_zero]
@[simp] theorem charge_univ : charge a univ = 0 := by
  cases a <;> simp [slot_univ, charge, slotSign]

theorem charge_sdiff (h : t ⊆ s) :
    charge a (s \ t) + charge a t = charge a s := sum_sdiff h

theorem grade_sdiff (h : t ⊆ s) :
    grade (s \ t) + grade t = grade s := by
  unfold grade
  rw [← Int.cast_add, add_add_add_comm, ← mul_add, charge_sdiff _ h, charge_sdiff _ h]

@[simp] theorem grade_empty : grade ∅ = 0 := by simp [grade]
@[simp] theorem grade_both : grade (both a) = 0 := by simp [grade]
@[simp] theorem grade_univ : grade univ = 0 := by simp [grade]
@[simp] theorem grade_single : grade {j} = mode j := rfl
@[simp] theorem grade_triple : grade (triple j) = mode j := by simp [mode, grade]

theorem grade_zero (s : Chord) :
    grade s = 0 ↔ s = ∅ ∨ (∃ x, s = both x) ∨ s = univ := by
  rw [grade, Int.cast_eq_zero]
  revert s; decide +kernel

theorem grade_mode (s : Chord) :
    grade s = mode j ↔ s = {j} ∨ s = triple j := by
  rw [mode, grade, grade, Int.cast_inj]
  revert j s; decide +kernel

theorem charge_zero (h : grade s = 0) : charge a s = 0 := by
  rcases (grade_zero s).mp h with rfl | ⟨_, rfl⟩ | rfl <;> simp

theorem charge_mode (h : grade s = mode j) :
    charge a s = if j.1 = a then slotSign j else 0 := by
  rcases (grade_mode _ _).mp h with rfl | rfl <;> simp

@[simp] theorem mode_ne : mode j ≠ 0 := by
  rw [mode, Ne, grade, Int.cast_eq_zero]
  revert j; decide +kernel

@[simp] theorem mode_inj (k : Slot) : mode j = mode k ↔ j = k := by
  rw [mode, grade_mode]
  revert j k; decide +kernel

theorem neg_mode : -mode (a, b) = mode (a, !b) := by
  unfold mode grade; rw [← Int.cast_neg, Int.cast_inj]
  revert a b; decide +kernel

/-! ## Pure modes -/

variable {R σ ι : Type} [CommRing R] {f g : ℝ}

section
variable (x y : Band R) (s : Chord) (f g : ℝ)

theorem coeff_select : (select g x).coeff s = if grade s = g then x.coeff s else 0 := rfl

theorem coeffV_select (v : ι → Band R) (s : Chord) (g : ℝ) :
    coeffV (vecMap (select g) v) s = if grade s = g then coeffV v s else 0 := by
  funext
  simp only [coeffV, vecMap, coeff_select]
  split <;> rfl

@[simp] theorem select_zero : select g (0 : Band R) = 0 := by
  ext; simp [coeff_select]

theorem select_add : select g (x+y) = select g x + select g y := by
  ext; simp only [coeff_select, Nil.coeff_add]; split <;> simp

theorem select_sub : select g (x-y) = select g x - select g y := by
  ext; simp only [coeff_select, Nil.coeff_sub]; split <;> simp

theorem select_only : Only g (select g x) := fun _ h => ite_eq_right h

theorem coeff_spin : (spin a x).coeff s = (charge a s : R) * x.coeff s := rfl

@[simp] theorem spin_zero : spin a (0 : Band R) = 0 := by ext; simp [coeff_spin]
theorem spin_add : spin a (x+y) = spin a x + spin a y := by
  ext; simp [coeff_spin, mul_add]
theorem spin_sub : spin a (x-y) = spin a x - spin a y := by
  ext; simp [coeff_spin, mul_sub]

theorem spin_mul :
    spin a (x*y) = spin a x * y + x * spin a y := by
  ext t
  simp only [Nil.coeff_mul, Nil.coeff_add, coeff_spin, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  rw [← charge_sdiff a (mem_powerset.mp hs), Int.cast_add]
  ring

theorem spin_select : spin a (select g x) = select g (spin a x) := by
  ext; simp [coeff_spin, coeff_select]

end

namespace Only

variable {x y : Band R} {j : Slot}

theorem zero : Only g (0 : Band R) := fun _ _ => rfl

theorem add (h : Only g x) (k : Only g y) : Only g (x+y) := by
  intro s hs
  rw [Nil.coeff_add, h s hs, k s hs, add_zero]

theorem neg (h : Only g x) : Only g (-x) := by
  intro s hs; rw [Nil.coeff_neg, h s hs, neg_zero]

theorem mul (h : Only f x) (k : Only g y) : Only (f+g) (x*y) := by
  intro s hs
  rw [Nil.coeff_mul]
  refine sum_eq_zero fun t ht => ?_
  by_cases h' : grade t = f
  · rw [k, mul_zero]
    rintro rfl
    exact hs (by rw [← grade_sdiff (mem_powerset.mp ht), h', add_comm])
  · rw [h t h', zero_mul]

theorem C {z : R} : Only 0 (Nil.C z) := by
  intro s hs; rw [Nil.coeff_C, ite_eq_right]
  rintro rfl; exact hs grade_empty

theorem cut (h : Only f x) (s : Chord) : Only f (Nil.cut s x) := by
  intro t ht; rw [Nil.coeff_cut, h t ht, ite_self]

theorem self (h : Only g x) : select g x = x := by
  ext; rw [coeff_select]; split
  · rfl
  · exact (h _ ‹_›).symm

theorem other (h : Only f x) (k : f ≠ g) : select g x = 0 := by
  ext s; rw [coeff_select]; split
  · exact h _ (by rw [‹grade s = g›]; exact Ne.symm k)
  · rfl

theorem select_mul (h : Only 0 x) (g : ℝ) (y : Band R) :
    select g (x*y) = x * select g y := by
  ext s
  rw [coeff_select, Nil.coeff_mul, Nil.coeff_mul, ← sum_const_zero (s := s.powerset), ← sum_ite_irrel]
  simp only [coeff_select]
  refine sum_congr rfl fun t ht => ?_
  by_cases h' : grade t = 0
  · rw [← grade_sdiff (mem_powerset.mp ht), h', add_zero]
    split <;> simp
  · rw [h t h']; simp

theorem spin_zero (h : Only 0 x) : spin a x = 0 := by
  ext s; rw [coeff_spin]
  by_cases hs : grade s = 0
  · rw [charge_zero _ hs]; simp
  · rw [h s hs, mul_zero, Nil.coeff_zero]

theorem spin_mode (h : Only (mode j) x) :
    spin a x = if j.1 = a then (slotSign j : Band R) * x else 0 := by
  rw [show (slotSign j : Band R) = Nil.C (slotSign j : R) from (map_intCast ..).symm]
  ext s; rw [coeff_spin]
  by_cases hs : grade s = mode j
  · rw [charge_mode j _ hs]; split <;> simp [-map_intCast]
  · rw [h s hs]; split <;> simp [-map_intCast, h s hs]

theorem mode_support (h : Only (mode j) x) (hs : j ∉ s) : x.coeff s = 0 := by
  apply h
  intro e
  rcases (grade_mode _ _).mp e with rfl | rfl <;> simp at hs

private theorem other_beam (hj : j ∉ s) (e : grade s = 0) : s ⊆ both (!j.1) := by
  rcases (grade_zero _).mp e with rfl | ⟨a, rfl⟩ | rfl
  · exact empty_subset _
  · rw [mem_both] at hj
    rw [Bool.not_eq_iff.mpr hj]
  · exact (hj (mem_univ _)).elim

private theorem cut_mul (k : Only 0 y) (a : Bool)
    (supp : ∀ s, (∀ j : Slot, j.1 = a → j ∉ s) → x.coeff s = 0) :
    x * Nil.cut (both (!a)) y = x * y := by
  ext s
  rw [Nil.coeff_mul, Nil.coeff_mul]
  refine sum_congr rfl fun t _ => ?_
  by_cases absent : ∀ j : Slot, j.1 = a → j ∉ t
  · rw [supp _ absent, zero_mul, zero_mul]
  · push Not at absent
    obtain ⟨j, rfl, hj⟩ := absent
    rw [Nil.coeff_cut]
    have hm : j ∉ s \ t := fun h => (mem_sdiff.mp h).2 hj
    by_cases e : grade (s \ t) = 0
    · rw [ite_eq_left (other_beam hm e)]
    · rw [k _ e, ite_self]

/-- Against a pure single-mode factor, a neutral factor can be
cut to the other beam. -/
theorem mode_cut (h : Only (mode j) x) (k : Only 0 y) :
    x * Nil.cut (both (!j.1)) y = x * y :=
  cut_mul k _ (fun _ absent => h.mode_support (absent j rfl))

theorem spin_cut (k : Only 0 y) (x : Band R) (a : Bool) :
    spin a x * Nil.cut (both (!a)) y = spin a x * y := by
  refine cut_mul k a (fun s absent => ?_)
  have q : charge a s = 0 := sum_eq_zero fun j hj => ite_eq_right (fun eq => absent j eq hj)
  simp [coeff_spin, q]

end Only

@[simp] theorem select_spin_zero (x : Band R) : select 0 (spin a x) = 0 :=
  (spin_select ..).symm.trans ((select_only x 0).spin_zero a)

variable [Algebra ℚ R]

/-- The mode-purity relation for applying transfer lemmas. Right
argument ignored (may use the same argument). -/
@[expose] def ModeStable.link {F : Diff σ (Band R)} (h : ModeStable F) :
    RateLink 0 F F where
  rel g x _ := Only g x
  zero' := Only.zero
  add' := Only.add
  mul' := Only.mul
  rat' _ := Only.C
  diff' {g _ _} i hx := show Only (g+0) _ from by rw [add_zero]; exact h hx i

lemma OnlyV.links {x : ι → Band R} {F : Diff (Fin 4) (Band R)} (p : OnlyV g x)
    (h : ModeStable F) : h.link.vec g x x := p

end Fifth.Canon

/-! ## Flat twisting and price transfer -/

variable {R S ι σ : Type} [CommRing R] [CommRing S]
variable {D : Diff ι R} {E : Diff ι S}

@[simp] theorem Nil.coeff_chop [Fintype σ] [DecidableEq σ]
    (x : Nil σ R) (s : Finset σ) :
    x.chop.coeff s = if s = univ then 0 else x.coeff s := by
  simp [chop]

namespace Diff.Twist

variable (t : D.Twist σ) (i : ι)

@[simp] theorem freqAt_empty : t.freqAt ∅ = 0 := by
  funext; simp [freqAt]
@[simp] theorem freqAt_singleton (j : σ) : t.freqAt {j} = t.freq j := by
  funext; simp [freqAt]

theorem base_diff (x : Nil σ R) :
    Nil.base (t.diff i x) = D i (Nil.base x) := by
  simp [Nil.base_apply, coeff_diff]

theorem diff_C (x : R) :
    t.diff i (Nil.C x) = Nil.C (D i x) := by
  classical
  ext s; by_cases h : s = ∅ <;> simp [coeff_diff, h]

theorem diff_cut (x : Nil σ R) (s : Finset σ) :
    t.diff i (Nil.cut s x) = Nil.cut s (t.diff i x) := by
  classical
  ext
  simp only [Nil.coeff_cut, coeff_diff]
  split <;> simp

theorem diff_single (x : R) (s : Finset σ) :
    t.diff i (Nil.single s x) =
      Nil.single s (D i x + t.freqAt s i * x) := by
  classical
  ext
  simp only [coeff_diff, Nil.coeff_single]
  split <;> simp [*]

open Fifth.Canon

section
variable (q : D.Twist Slot)

theorem stable : ModeStable q.diff := by
  intro g x hx j s hs
  rw [coeff_diff, hx s hs, zero, mul_zero, add_zero]

theorem diff_select (g) (x) :
    q.diff i (select g x) = select g (q.diff i x) := by
  ext
  simp only [coeff_diff, coeff_select]
  split <;> simp

end
end Diff.Twist

variable [Algebra ℚ R] [Algebra ℚ S]
variable {d : ℝ} {W : Worth R}
variable {P : RateLink d D E} {t : D.Twist σ} {u : E.Twist σ}

namespace RateLink

/-- Frequencies related. -/
@[expose] def Twists (P : RateLink d D E) (t : D.Twist σ) (u : E.Twist σ) : Prop :=
  ∀ j i, P.rel d (t.freq j i) (u.freq j i)

theorem Twists.freqAt (h : P.Twists t u) (s : Finset σ) (i) :
    P.rel d (t.freqAt s i) (u.freqAt s i) :=
  rel.sum s (fun j _ => h j i)

section
variable {D' : Diff ι R} {E' : Diff ι S}

/-- Replace the derivatives on a link (without changing slope). -/
@[expose] def redirect (P : RateLink d D E) (D' : Diff ι R) (E' : Diff ι S)
    (h : ∀ ⦃a x y⦄, P.rel a x y → ∀ i, P.rel (a+d) (D' i x) (E' i y)) :
    RateLink d D' E' :=
  ⟨P.rel, P.zero', P.add', P.mul', P.rat', fun i hy => h hy i⟩

theorem Unique.redirect (u : P.Unique) {h} : (P.redirect D' E' h).Unique := u

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Worth.Cut.redirect {q} (c : W.Cut q P) {h} :
    W.Cut q (P.redirect D' E' h) := ⟨c.unique, c.domain, c.kernel⟩

end

/-- Nil price link with twisted derivatives. -/
@[expose] def Twists.link (h : P.Twists t u) (p : σ → ℝ) :
    RateLink d t.diff u.diff :=
  (P.nil p).redirect t.diff u.diff fun _ _ _ hx i s => by
    rw [t.coeff_diff, u.coeff_diff, add_right_comm]
    apply rel.add ((hx s).diff i)
    rw [add_comm]
    exact (h.freqAt s i).mul (hx s)

theorem Unique.twists (k : P.Unique) (h : P.Twists t u) (p : σ → ℝ) :
    (h.link p).Unique := k.nil p

end RateLink

namespace Worth

theorem Cut.twists {q} (c : W.Cut q P) (h : P.Twists t u) (p : σ → ℝ) :
    (W.nil p).Cut q (h.link p) :=
  (c.nil p).redirect

theorem Cut.twist {q} (c : W.Cut q P) (h : ∀ j, W.vec d (t.freq j)) :
    ∃ u, P.Twists t u := by
  choose f hf using fun j i => c.domain.mp (h j i)
  have cl : ∀ j, E.CurlFree (f j) := by
    intro j k l
    refine c.unique ((hf j l).diff k) ?_
    rw [t.closed j k l]
    exact (hf j k).diff l
  exact ⟨⟨f, cl⟩, hf⟩

theorem Slope.twist (s : W.Slope d D) (h : ∀ j, W.vec d (t.freq j))
    (p : σ → ℝ) :
    (W.nil p).Slope d t.diff := by
  have h : s.link.Twists t t := h
  exact fun _ x hx i => (h.link p).diff' (y := x) i hx

end Worth

/-! ## Price operations -/

namespace Worth

theorem pay.embed {x : R} {a} (h : W.pay a x) (p : σ → ℝ) :
    (W.nil p).pay a (Nil.C x) :=
  Reckon.constantPay h

namespace Deluxe

theorem vector [Finite σ] (h : W.Deluxe d D) (x : σ → R) : ∃ a, W.vec a x := by
  choose a ha using fun i => h.priced (x i)
  obtain ⟨b, hb⟩ := Finite.exists_le a
  exact ⟨b, fun i => (ha i).mono (hb i)⟩

theorem mono (h : W.Deluxe d D) {e} (he : d ≤ e) : W.Deluxe e D :=
  ⟨h.slope.mono he, h.priced, h.coins⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem dual (h : W.Deluxe d D) (p : ℝ) : (W.dual p).Deluxe d D.onDual := by
  refine ⟨h.slope.dual p, fun x => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := h.priced x.fst
    obtain ⟨b, hb⟩ := h.priced x.snd
    exact ⟨max a (b-p), ha.mono (le_max_left ..),
      hb.mono (sub_le_iff_le_add.mp (le_max_right ..))⟩
  · obtain ⟨c⟩ := h.coins
    refine ⟨⟨fun a => still (c.t a), ?_, ?_, fun _ => ⟨c.cost _, W.zero'⟩, ?_⟩⟩
    · rw [c.one]; rfl
    · intros; ext <;> simp [still, c.mul]
    · intros; ext <;> simp [still, c.diff]

variable [Finite σ]

theorem nil_of_C (h : W.Deluxe d D) {p : σ → ℝ} {e} {F : Diff ι (Nil σ R)}
    (hf : ∀ i x, F i (Nil.C x) = Nil.C (D i x))
    (s : (W.nil p).Slope e F) : (W.nil p).Deluxe e F := by
  refine ⟨s, fun x => ?_, ?_⟩
  · let := Fintype.ofFinite σ
    choose a ha using fun u => h.priced (x.coeff u)
    obtain ⟨b, hb⟩ := Finite.exists_le (fun u => a u - ∑ i ∈ u, p i)
    exact ⟨b, fun u => (ha u).mono (sub_le_iff_le_add.mp (hb u))⟩
  · obtain ⟨c⟩ := h.coins
    exact ⟨⟨fun a => Nil.C (c.t a),
      by rw [c.one, map_one], fun _ _ => by rw [c.mul, map_mul],
      fun _ => (c.cost _).embed _, fun _ _ => by rw [hf, c.diff, map_zero]⟩⟩

theorem nil (h : W.Deluxe d D) (p : σ → ℝ) :
    (W.nil p).Deluxe d D.nil := by
  classical
  refine h.nil_of_C (fun _ _ => ?_) (h.slope.nil _)
  ext; simp; split <;> simp

theorem twist (h : W.Deluxe d D) (hf : ∀ j, W.vec d (t.freq j)) (p : σ → ℝ) :
    (W.nil p).Deluxe d t.diff :=
  h.nil_of_C t.diff_C (h.slope.twist hf p)

end Deluxe
end Worth

/-! ## Funding on nil extensions -/

open Ring (inverse)

namespace RateLink

omit [Algebra ℚ R] in
private theorem nil_series [Fintype σ] {x y : Nil σ R}
    (hy : Nil.base x * Nil.base y = 1) :
    inverse x = y * ∑ i ∈ range (Fintype.card σ + 1), (1-x*y)^i := by
  let z := 1-x*y
  have hz : Nil.base z = 0 := by simp [z, hy]
  let w := ∑ i ∈ range (Fintype.card σ + 1), z ^ i
  have eq : x * (y * w) = 1 := by
    rw [← mul_assoc, show x*y = 1-z from (sub_sub_cancel ..).symm, mul_comm,
      geom_sum_mul_neg, Nil.pow_eq_zero _ hz, sub_zero]
  have u := isUnit_iff_exists_inv.mpr ⟨_, eq⟩
  exact u.mul_left_cancel ((Ring.mul_inverse_cancel _ u).trans eq.symm)

variable {D : Diff (Fin 4) R} {E : Diff (Fin 4) S} {P : RateLink d D E}

variable [Finite σ] {F : Diff (Fin 4) (Nil σ R)} {G : Diff (Fin 4) (Nil σ S)}
variable {T : RateLink d F G}

theorem rel.nil_inverse {x y u v} (h : T.rel 0 x u) (g : T.rel 0 y v)
    (hy : Nil.base x * Nil.base y = 1) (hv : Nil.base u * Nil.base v = 1) :
    T.rel 0 (inverse x) (inverse u) := by
  let := Fintype.ofFinite σ
  rw [nil_series hy, nil_series hv]
  exact g.mul₀ (rel.sum _ fun i _ => (rel.one.sub (h.mul₀ g)).pow₀ i)

variable {x : Sheet (Nil σ R)} {y : Sheet (Nil σ S)}

private theorem approxInv (g : x.Good) :
    let b : Sheet R := coeffV x ∅
    Nil.base (Raw.det x.g) * Nil.base (Raw.det (vecMap Nil.C b.u : Ten (Nil σ R))) = 1 ∧
    Nil.base (unpack x.u 0 0) * Nil.base (Nil.C b.r : Nil σ R) = 1 := by
  intro b
  let v : Ten (Nil σ R) := vecMap Nil.C b.u
  let P := RateLink.atBase (σ := σ) (Diff.silent (Fin 4) R)
  have k : P.Fields x b := g.base_link _
  have good : b.Good := Sheet.good_nil.mp g
  have kv : P.vec 0 v b.u := fun _ => Nil.base_C _
  have dx : Nil.base (Raw.det x.g) = Raw.det b.g := Raw.det.fee P k.metric
  have dv : Nil.base (Raw.det v) = Raw.det b.u := Raw.det.fee P kv
  have t : Nil.base (unpack x.u 0 0) = unpack b.u 0 0 := k.u _
  exact ⟨by rw [dx, dv, good.det_mul], by rw [t, Nil.base_C, good.mul]⟩

private theorem Increment.via_base (h : T.Increment 0 x y) (gx : x.Good) (gy : y.Good)
    (hu : T.vec 0 (vecMap Nil.C (Sheet.u (coeffV x ∅))) (vecMap Nil.C (Sheet.u (coeffV y ∅))))
    (hr : T.rel 0 (Nil.C (Sheet.r (coeffV x ∅))) (Nil.C (Sheet.r (coeffV y ∅)))) :
    T.Fields x y := by
  apply h.fields
  · exact fun k => k.nil_inverse (Raw.det.fee T hu) (approxInv gx).1 (approxInv gy).1
  · exact fun k => k.nil_inverse hr (approxInv gx).2 (approxInv gy).2

/-- Lifting field comparisons to finite nil extensions: for the
denominators we only need to know the comparison on the base. -/
theorem Increment.nil_fields {p : σ → ℝ}
    (h : (P.nil p).Increment 0 x y)
    (gx : x.Good) (gy : y.Good)
    (hb : P.Fields (coeffV x ∅) (coeffV y ∅)) :
    (P.nil p).Fields x y :=
  h.via_base gx gy (fun i => Reckon.constant (hb.u i)) (Reckon.constant hb.r)

end RateLink

/-- Algebraic inverse budget from an approximate inverse modulo
slots. -/
theorem Worth.pay.nil_inverse [Finite σ] {V : Worth (Nil σ R)}
    {x y} (h : V.pay 0 x) (g : V.pay 0 y)
    (hy : Nil.base x * Nil.base y = 1) :
    V.pay 0 (inverse x) := by
  have p := V.silent 0
  exact RateLink.rel.nil_inverse (T := p.link) h g hy hy

namespace ER.Sheet

variable [Finite σ] {x : Sheet (Nil σ R)}

theorem funded_nil {p : σ → ℝ} (b : Budget (W.nil p) d 0 x)
    (g : Funded W d (coeffV x ∅)) : Funded (W.nil p) d x := by
  have s := W.silent d
  have m := good_nil.mpr g.toGood
  have v := RateLink.Increment.nil_fields (P := s.link)
    (b.links (s.nil p)) m m (g.links s)
  exact ⟨m, v.metric, v.aux, v.lam, v.f, v.u, v.r⟩

end ER.Sheet

namespace Fifth.Canon

variable {F : Diff (Fin 4) (Band R)} {x : Sheet (Band R)} {y : Sheet R}

theorem Lineup.good (h : Lineup y x) (g : y.Good) : x.Good := by
  rwa [Sheet.good_nil, h.base]

theorem Lineup.funded (h : Lineup y x) {p : Slot → ℝ}
    (g : y.Funded W d) (hm : (W.nil p).vec 0 x.g) :
    x.Funded (W.nil p) d := by
  refine Sheet.funded_nil ⟨hm, ?_, ?_, ?_⟩ (by rwa [h.base])
  · rw [zero_add, h.aux]; exact fun i => (g.aux i).embed _
  · rw [zero_add, h.lam]; exact g.lam.embed _
  · rw [zero_add, h.f]; exact fun i => (g.f i).embed _

theorem ModeStable.fields (h : ModeStable F) (b : OnlyV 0 x) (g : x.Good) :
    h.link.Fields x x := by
  have v : h.link.vec 0 x x := b
  exact v.increment.via_base g g (fun _ => Only.C) Only.C

omit [Algebra ℚ R] in
theorem Lineup.scaled (h : Lineup y x) {D : Diff (Fin 4) R}
    {m n} (s : y.Scaled D m n) (hf : ∀ i z, F i (Nil.C z) = Nil.C (D i z)) :
    x.Scaled F (Nil.C m) (Nil.C n) := by
  refine ⟨by rw [← map_mul, s.mul, map_one], fun i => ?_⟩
  have e : x.z i = Nil.C (y.z i) := by rw [Sheet.z, h.aux]; rfl
  rw [hf, s.grad, map_mul, map_mul, map_ofNat, e]

omit [Algebra ℚ R] in
theorem coeffV_of_center {ι : Type} {f : Band R → Band R}
    (e : ∀ z, select 0 (f z) = select 0 z)
    {s} (hs : grade s = 0) (v : ι → Band R) :
    coeffV (vecMap f v) s = coeffV v s := by
  funext i
  simpa [coeffV, vecMap, coeff_select, hs] using congrArg (fun z => z.coeff s) (e (v i))

omit [Algebra ℚ R] in
theorem Lineup.map_center {f : Band R → Band R} (h : Lineup y x)
    (e : ∀ z, select 0 (f z) = select 0 z) (c : ∀ z, f (Nil.C z) = Nil.C z) :
    Lineup y (vecMap f x) where
  base := (coeffV_of_center e grade_empty _).trans h.base
  top := (coeffV_of_center e grade_univ x.g).trans h.top
  lam := (congrArg f h.lam).trans (c _)
  aux := funext fun i => (congrArg f (congrFun h.aux i)).trans (c _)
  f := funext fun i => (congrArg f (congrFun h.f i)).trans (c _)

omit [Algebra ℚ R] in
theorem Lineup.center_only (h : Lineup y x) : Lineup y (vecMap (select 0) x) :=
  h.map_center (fun _ => (select_only _ _).self) (fun _ => Only.C.self)

variable {δ : Diff (Fin 4) R} {r : Rig δ}

namespace Rephased

variable (w : Rephased r)

theorem mean_coeff (s) : coeffV w.mean s =
    if grade s = 0 then coeffV w.full s else 0 :=
  coeffV_select w.full _ _

theorem wave_coeff (j s) : coeffV (w.wave j) s =
    if grade s = mode j then Ring.inverse r.h • coeffV w.full.g s else 0 := by
  funext
  simp only [coeffV, wave, Pi.smul_apply, smul_eq_mul, Nil.coeff_C_mul, vecMap, coeff_select]
  split
  · rfl
  · rw [mul_zero]; rfl

theorem amp_eq (j) : w.amp j = Ring.inverse r.h • coeffV w.full.g {j} := by
  rw [amp, wave_coeff, grade_single, ite_eq_left rfl]

theorem mean_only : OnlyV 0 w.mean :=
  fun _ => select_only _ _

theorem wave_only (j) : OnlyV (mode j) (w.wave j) :=
  fun i s hs => congrFun ((w.wave_coeff j s).trans (ite_eq_right hs)) i

namespace Ok

variable {w} (h : w.Ok)
include h

theorem mean_lineup : Lineup r.base w.mean := h.lineup.center_only

theorem good : w.full.Good := h.lineup.good r.good
theorem mean_good : w.mean.Good := h.mean_lineup.good r.good

theorem diff_C (k x) : w.diff k (Nil.C x) = Nil.C (δ k x) := by
  rw [h.twist, r.low.diff_C]
  have hx : Only 0 (Nil.C x) := Only.C
  simp [hx.spin_zero]

theorem center_diff (k x) :
    select 0 (w.diff k x) = r.low.diff k (select 0 x) := by
  have hz (j) (z : R) :
      select 0 (Nil.C z * w.axis j k * spin j x) = 0 := by
    rw [mul_assoc, Only.C.select_mul, (h.only j k).select_mul,
      select_spin_zero, mul_zero, mul_zero]
  rw [h.twist, select_add, r.low.diff_select, Fintype.sum_bool, select_add, hz, hz,
    zero_add, add_zero]

end Ok
end Rephased
end Fifth.Canon

/-! ## Reckoning rules -/

attribute [reckon_link] RateLink.redirect RateLink.Twists.link
attribute [reckon_unfold] vecMap still

namespace Fifth.Canon

variable {x : Band R} {y : Band S} {a : ℝ} {p : Slot → ℝ}

@[reckon_rule] theorem select_rel (g) (h : (P.nil p).rel a x y) :
    (P.nil p).rel a (select g x) (select g y) := by
  intro s
  rw [coeff_select, coeff_select]
  split
  · exact h s
  · exact .zero

@[reckon_rule] theorem select_pay (g) (h : (W.nil p).pay a x) :
    (W.nil p).pay a (select g x) :=
  select_rel (P := (W.silent 0).link) (y := x) g h

@[reckon_rule] theorem spin_rel (j) (h : (P.nil p).rel a x y) :
    (P.nil p).rel a (spin j x) (spin j y) := by
  intro s
  rw [coeff_spin, coeff_spin, ← zero_add (a + _)]
  apply RateLink.rel.mul _ (h s)
  simpa only [map_intCast] using P.rat' ↑(charge j s)

@[reckon_rule] theorem spin_pay (j) (h : (W.nil p).pay a x) :
    (W.nil p).pay a (spin j x) :=
  spin_rel (P := (W.silent 0).link) (y := x) j h

end Fifth.Canon

namespace Nil

variable [Fintype σ] {x : Nil σ R} {y : Nil σ S} {p : σ → ℝ} {a : ℝ}

@[reckon_rule] theorem chop_rel (h : (P.nil p).rel a x y) :
    (P.nil p).rel a x.chop y.chop := by
  classical
  intro s
  rw [coeff_chop, coeff_chop]
  split
  · exact .zero
  · exact h s

@[reckon_rule] theorem chop_pay (h : (W.nil p).pay a x) :
    (W.nil p).pay a x.chop :=
  chop_rel (P := (W.silent 0).link) (y := x) h

end Nil

@[reckon_rule slope]
theorem RateLink.Fields.ric {D : Diff (Fin 4) R} {E : Diff (Fin 4) S} {P : RateLink d D E}
    {x : Sheet R} {y : Sheet S} (h : P.Fields x y) :
    P.vec (2*d) (x.ric D) (y.ric E) := by
  intro i
  unfold Sheet.ric
  refine Raw.ricPhys.fee P 0 d h.metric ?_ (fun i j => (h.metric j).diff i)
    ?_ h.z ?_ i
  · rw [neg_zero]; exact h.u
  · intro i j k
    rw [two_mul, ← add_assoc]
    exact ((h.metric k).diff j).diff i
  · intro i j
    rw [two_mul]; exact (h.z j).diff i

attribute [reckon_rule] Worth.Slope.twist
attribute [reckon_unfold] Diff.Twist.freqAt

/-- When using a flat nil link, also make this rule available locally
if twisted derivatives should be inferred through it. Pass
`h.diff p` where h is the `Twists` hypothesis. -/
theorem RateLink.Twists.diff (h : P.Twists t u) (p : σ → ℝ)
    (a x y) (hx : (P.nil p).rel a x y) (i) :
    (P.nil p).rel (a+d) (t.diff i x) (u.diff i y) :=
  (h.link p).diff' i hx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
