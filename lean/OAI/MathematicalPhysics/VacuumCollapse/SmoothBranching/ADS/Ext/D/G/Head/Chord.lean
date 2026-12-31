module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.HeadRoll

/-!
# Chord calculus

Basic facts about the hard digits, slots, and lexical choices for the transition
waves. See ADS `dann`; F.C2. Also their parity and dependence on subsets of
the digits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Classical

open Ultra ZoomCalc DSL D.Geo DSL.Geo
open scoped Matrix

namespace Label
variable {R : Type} [Field R]

section
variable (k t u : Label R) (n : R)

@[simp] theorem full_castSucc (i : Fin 23) : k.full i.castSucc = k i := Fin.snoc_castSucc ..

theorem full_last : k.full (Fin.last 23) = 0 := Fin.snoc_last ..

@[simp] theorem full_23 : k.full 23 = 0 := full_last _

theorem full_add : (k+t).full = k.full + t.full := by
  funext i
  cases i using Fin.lastCases <;> simp

theorem full_smul : (n • k).full = n • k.full := by
  funext i
  cases i using Fin.lastCases <;> simp

theorem full_neg : (-k).full = -k.full := by simpa using full_smul k (-1)

theorem full_zero : (0 : Label R).full = 0 := by
  simpa using full_smul (R := R) 0 0

theorem atLast_add : k.atLast (t+u) = k.atLast t + k.atLast u := by
  unfold atLast
  split <;> simp [add_comm]

theorem atLast_smul : k.atLast (n • t) = n * k.atLast t := by
  unfold atLast
  split <;> simp

theorem atLast_neg : (-k).atLast (-t) = -k.atLast t := by
  simp [atLast]
  split <;> simp

theorem fill_add : k.fill (t+u) = k.fill t + k.fill u := by
  funext i
  simp [fill, full_add, atLast_add]
  abel

theorem fill_smul : k.fill (n • t) = n • k.fill t := by
  funext i
  simp [fill, full_smul, atLast_smul, mul_add]

theorem fill_neg : (-k).fill (-t) = -k.fill t := by
  funext i
  simp [fill, full_neg, atLast_neg, add_comm]

theorem fill_zero : k.fill 0 = 0 := by simpa using fill_smul k 0 0

theorem ofCounts_fill : ofCounts (k.fill t) = t := by
  funext i
  simp [ofCounts, fill]

theorem ofCounts_full : ofCounts k.full = k := by
  funext i
  simp [ofCounts]

theorem full_ofCounts (c : Fin 24 → R) (i : Fin 24) :
    (ofCounts c).full i = c i - c 23 := by
  cases i using Fin.lastCases
  · simp
  · rw [full_castSucc]; rfl

theorem ofCounts_eq {c d : Fin 24 → R} (eq : ofCounts c = ofCounts d) (i j : Fin 24) :
    c i - c j = d i - d j := by
  rw [← sub_sub_sub_cancel_right (c i) (c j) (c 23),
    ← full_ofCounts, ← full_ofCounts, eq, full_ofCounts, full_ofCounts,
    sub_sub_sub_cancel_right]

theorem ofCounts_add (c d : Fin 24 → R) :
    ofCounts (c+d) = ofCounts c + ofCounts d := by
  funext i
  simp [ofCounts]
  abel

theorem ofCounts_smul (c : Fin 24 → R) :
    ofCounts (n • c) = n • ofCounts c := by
  funext i
  simp [ofCounts, mul_sub]

variable (i : Fin 24)

theorem single_add (m : R) :
    single i (n+m) = single i n + single i m := by
  rw [single, single, single, ← ofCounts_add]
  exact congrArg _ <| funext fun j => by by_cases h : i = j <;> simp [h]

theorem single_mul (m : R) :
    single i (n*m) = n • single i m := by
  rw [single, single, ← ofCounts_smul]
  exact congrArg _ <| funext fun j => by by_cases h : i = j <;> simp [h]

theorem single_neg : single i (-n) = -single i n := by simpa using single_mul (-1) i n

theorem single_zero : single i (0 : R) = 0 := by simpa using single_mul (0 : R) i 0

theorem single_castSucc (j k : Fin 23) :
    single j.castSucc n k = if j = k then n else 0 := by
  unfold single ofCounts
  simp only [Fin.castSucc_inj, ite_eq_right (Fin.castSucc_ne_last _), sub_zero]

theorem single_last (k : Fin 23) : single 23 n k = -n := by
  have h : (23 : Fin 24) ≠ k.castSucc := Ne.symm (Fin.castSucc_ne_last k)
  simp [single, ofCounts, h]

theorem atLast_single :
    (single i n).atLast (single i n) = if i = 23 then n else 0 := by
  cases i using Fin.lastCases
  · simp [atLast, single_last]
  rename_i j
  have h : j.castSucc ≠ 23 := Fin.castSucc_ne_last j
  unfold atLast
  rw [ite_eq_right h]
  split
  · rename_i hh
    obtain ⟨z, hz⟩ := exists_ne j
    rw [← hh z, single_castSucc, ite_eq_right (Ne.symm hz), neg_zero]
  · rfl

theorem fill_single (j : Fin 24) :
    (single i n).fill (single i n) j = if i = j then n else 0 := by
  rw [fill, atLast_single, single, full_ofCounts, sub_add_cancel]

end
variable {n : R} {i : Fin 24} {k : Label R}

theorem single_ne (i : Fin 24) (hn : n ≠ 0) : single i n ≠ 0 := by
  intro h
  exact hn <| by simpa only [h, fill_zero, Pi.zero_apply, ite_true, eq_comm] using fill_single n i i

theorem sings_single (i : Fin 24) (hn : n ≠ 0) : (single i n).sings i :=
  ⟨single_ne i hn, by rw [fill_single, ite_eq_left rfl]⟩

theorem sings.fill (h : k.sings i) (j : Fin 24) :
    k.fill k j = if i = j then k.fill k i else 0 := by
  rw [h.2]
  simp [fill_single]

theorem sings.unit (h : k.sings i) : k.fill k i ≠ 0 := fun hn =>
  h.1 (h.2.trans (by rw [hn, single_zero]))

theorem sings.unique (h : k.sings i) {j : Fin 24} (g : k.sings j) : i = j := by
  by_contra nij
  exact g.unit (by rw [h.fill, ite_eq_right nij])

theorem sings.neg (h : k.sings i) : (-k).sings i := by
  refine ⟨neg_ne_zero.mpr h.1, ?_⟩
  rw [fill_neg, Pi.neg_apply, single_neg, ← h.2]

theorem sings_neg : (-k).sings i ↔ k.sings i :=
  ⟨fun h => neg_neg k ▸ h.neg, sings.neg⟩

theorem half_neg (n : R) : half (-n) = -half n := by
  funext i
  simp [half]
  split <;> simp

theorem half_zero : half (0 : R) = 0 := by
  funext i
  simp [half]

theorem full_half (n : R) (i : Fin 24) :
    (half n).full i = if i.val < 12 then n else 0 := by
  cases i using Fin.lastCases
  · simp
  · rw [full_castSucc]; rfl

theorem atLast_half (n : R) : (half n).atLast (half n) = 0 := by
  unfold atLast
  split
  · rename_i h
    rw [← h 12]
    simp [half]
  · rfl

theorem fill_half (n : R) (i : Fin 24) :
    (half n).fill (half n) i = if i.val < 12 then n else 0 := by
  rw [fill, atLast_half, add_zero, full_half]

theorem pair_iff : k.pair ↔ k ≠ 0 ∧ k = half (k 0) := decide_eq_true_iff

theorem pair_unit (h : k.pair) : k 0 ≠ 0 := by
  obtain ⟨hne, heq⟩ := pair_iff.mp h
  intro hn
  exact hne (heq.trans <| by rw [hn, half_zero])

theorem pair_half (hn : n ≠ 0) : (half n).pair := by
  have h : half n 0 = n := by simp [half]
  exact pair_iff.mpr ⟨fun h' => hn (h.symm.trans <| congrFun h' 0), by rw [h]⟩

theorem sings.no_pair (h : k.sings i) : k.pair = false := by
  apply Bool.eq_false_iff.mpr
  intro hp
  obtain ⟨j, hj, hij⟩ : ∃ j : Fin 24, j.val < 12 ∧ i ≠ j := by
    by_cases e : i = 0
    · exact ⟨1, by decide, by rw [e]; decide⟩
    · exact ⟨0, by decide, e⟩
  have a : k.fill k j = 0 := (h.fill j).trans (ite_eq_right hij)
  rw [(pair_iff.mp hp).2, fill_half, ite_eq_left hj] at a
  exact pair_unit hp a

theorem pair_neg : (-k).pair = k.pair := by
  rw [Bool.eq_iff_iff]
  simp [pair_iff, half_neg]

end Label

section
variable {ι : Type}

theorem select_spec (base : ι) {p : ι → Prop} (h : ∃ i, p i) : p (select p base) := by
  rw [select, dite_eq_left h]; exact h.choose_spec

theorem select_congr (base : ι) {p q : ι → Prop} (h : ∀ i, p i ↔ q i) :
    select p base = select q base := by rw [show p = q from funext fun i => propext (h i)]

variable [LinearOrder ι] {s : Finset ι}

theorem first_mem (base : ι) (h : s.Nonempty) : first s base ∈ s := by
  rw [first, dite_eq_left h]; exact Finset.min'_mem _ _

theorem first_le (base : ι) {i : ι} (h : i ∈ s) : first s base ≤ i := by
  rw [first, dite_eq_left (show s.Nonempty from ⟨_, h⟩)]
  exact Finset.min'_le _ _ h

theorem first_none (base : ι) (h : ¬ s.Nonempty) : first s base = base := by
  rw [first, dite_eq_right h]

theorem first_congr (a b : ι) (h : s.Nonempty) : first s a = first s b := by
  rw [first, first, dite_eq_left h, dite_eq_left h]

end

variable [Request] [Design] [Forecast] {m : Menu} {R : Type} [Field R]

namespace Hard

variable {d : Hard m R}

theorem play_iff : d.play ↔ d.knot ≠ 0 := decide_eq_true_iff

theorem mute_iff : d.play = false ↔ d.knot = 0 :=
  (Bool.eq_false_iff.trans (not_congr play_iff)).trans not_not

theorem play_zero : (0 : Hard m R).play = false := mute_iff.mpr rfl

theorem label_ne (h : d.play) : d.label ≠ 0 := by
  have a : ∃ p, d.knot p ≠ 0 := by
    by_contra! e
    exact play_iff.mp h (funext e)
  exact select_spec _ a

theorem pin_unit (h : d.play) : d.label d.pin ≠ 0 := by
  have a : ∃ i, d.label i ≠ 0 := by
    by_contra! e
    exact label_ne h (funext e)
  exact select_spec _ a

theorem sec_iff : d.sec ↔ d.label.sings d.vertex := decide_eq_true_iff

theorem sec_of_sings {i : Fin 24} (h : d.label.sings i) : d.sec :=
  sec_iff.mpr (select_spec _ ⟨i, h⟩)

theorem vertex_eq {i : Fin 24} (h : d.label.sings i) : d.vertex = i :=
  (sec_iff.mp (sec_of_sings h)).unique h

theorem label_single (h : d.sec) : d.label = Label.single d.vertex d.count :=
  (sec_iff.mp h).2

theorem count_ne (h : d.sec) : d.count ≠ 0 := (sec_iff.mp h).unit

theorem exc_iff : d.exc ↔ pole d.pool ∧ d.label.pair := Bool.and_eq_true_iff

theorem sec_normal (h : d.sec) : d.exc = false := by
  rw [exc, (sec_iff.mp h).no_pair, Bool.and_false]

theorem play_of_knot_ne {p : Pool m} (h : d.knot p ≠ 0) : d.play :=
  play_iff.mpr fun e => h (congrFun e p)

theorem play_of_sec (h : d.sec) : d.play := play_of_knot_ne (sec_iff.mp h).1

theorem play_of_exc (h : d.exc) : d.play :=
  play_of_knot_ne (Label.pair_iff.mp (exc_iff.mp h).2).1

section
variable (d : Hard m R)

theorem knot_neg : (-d).knot = -d.knot := rfl

theorem tick_neg : (-d).tick = -d.tick := rfl

theorem play_neg : (-d).play = d.play := by
  rw [Bool.eq_iff_iff, play_iff, play_iff, knot_neg, neg_ne_zero]

theorem pool_neg : (-d).pool = d.pool :=
  select_congr _ fun _ => neg_ne_zero

theorem label_neg : (-d).label = -d.label := by rw [label, pool_neg]; rfl

theorem pin_neg : (-d).pin = d.pin := by
  apply select_congr
  intro i
  simp [label_neg]

theorem slot_neg : (-d).slot = d.slot := by
  simp [slot, play_neg, pool_neg, label_neg, pin_neg]

theorem vertex_neg : (-d).vertex = d.vertex := by
  apply select_congr
  intro i
  rw [label_neg, Label.sings_neg]

theorem sec_neg : (-d).sec = d.sec := by
  rw [Bool.eq_iff_iff, sec_iff, sec_iff, label_neg, vertex_neg, Label.sings_neg]

theorem count_neg : (-d).count = -d.count := by
  rw [count, label_neg, Label.fill_neg, vertex_neg]
  rfl

theorem exc_neg : (-d).exc = d.exc := by
  rw [exc, pool_neg, label_neg, Label.pair_neg]
  rfl

end

section
variable {e : Hard m R} (h : d.knot = e.knot)
include h

theorem play_congr : d.play = e.play := by rw [play, h]; rfl

theorem pool_congr : d.pool = e.pool := by rw [pool, h]; rfl

theorem label_congr : d.label = e.label := by rw [label, h, pool_congr h]

theorem vertex_congr : d.vertex = e.vertex := by rw [vertex, label_congr h]; rfl

theorem sec_congr : d.sec = e.sec := by rw [sec, label_congr h, vertex_congr h]; rfl

theorem count_congr : d.count = e.count := by rw [count, label_congr h, vertex_congr h]; rfl

theorem exc_congr : d.exc = e.exc := by rw [exc, pool_congr h, label_congr h]; rfl

end

theorem teeth_zero : (0 : Hard m R).teeth := fun _ _ _ _ => ⟨rfl,rfl⟩

theorem teeth.add {e : Hard m R} (h : d.teeth) (g : e.teeth) : (d+e).teeth := by
  intro p hp i hi
  change d.knot p i + e.knot p i = 0 ∧ d.tick p i + e.tick p i = 0
  simp [h p hp i hi, g p hp i hi]

theorem teeth.neg (h : d.teeth) : (-d).teeth := fun p hp i hi =>
  ⟨neg_eq_zero.mpr (h p hp i hi).1, neg_eq_zero.mpr (h p hp i hi).2⟩

theorem unison_zero : (0 : Hard m R).Unison :=
  ⟨fun _ _ => rfl, fun _ _ => (mul_zero _).symm, teeth_zero⟩

theorem Unison.neg (u : d.Unison) : (-d).Unison where
  single p := by rw [pool_neg]; exact fun hp => neg_eq_zero.mpr (u.single _ hp)
  tick p i := by
    rw [slot_neg, tick_neg, Pi.neg_apply, Pi.neg_apply, u.tick, ← mul_neg]
    rfl
  teeth := u.teeth.neg

theorem Unison.tick_eq (u : d.Unison) (p : Pool m) :
    d.tick p = d.slot • d.knot p := funext (u.tick p)

theorem Unison.mute (u : d.Unison) (h : d.play = false) : d = 0 := by
  have e := mute_iff.mp h
  refine Prod.ext e ?_
  show d.tick = 0
  simp [funext_iff, u.tick, e]

theorem Unison.pool_eq (u : d.Unison) {p : Pool m} (h : d.knot p ≠ 0) : d.pool = p :=
  Eq.symm (by_contra fun ne => h (u.single p ne))

/-- The admissibility condition on a label for a pool (`solo` restriction). -/
def Fits (p : Pool m) (k : Label R) : Prop := solo p → ∀ i, i ≠ 0 → k i = 0

theorem teeth.fits (h : d.teeth) (p : Pool m) : Fits p (d.knot p) :=
  fun hp i hi => (h p hp i hi).1

theorem single_fits {p : Pool m} {i : Fin 24} (hi : i ∈ vertexSet p) (n : R) :
    Fits p (Label.single i n) := by
  intro hp j hj
  have e : i = (0 : Fin 23).castSucc := by simpa [vertexSet, hp] using hi
  rw [e, Label.single_castSucc, ite_eq_right (Ne.symm hj)]

theorem Fits.solo_label {p : Pool m} {k : Label R} (h : Fits p k) (hp : solo p) :
    k = Label.single 0 (k 0) := by
  funext i
  rw [show (0 : Fin 24) = (0 : Fin 23).castSucc from rfl, Label.single_castSucc]
  by_cases hi : i = 0
  · simp [hi]
  · rw [ite_eq_right (Ne.symm hi), h hp i hi]

theorem solo_sings (h : d.teeth) (a : d.play) (hp : solo d.pool) : d.label.sings 0 := by
  have e : d.label = Label.single 0 (d.label 0) := (h.fits _).solo_label hp
  have hn : d.label 0 ≠ 0 := fun hn => label_ne a (e.trans (by rw [hn, Label.single_zero]))
  rw [e]; exact Label.sings_single _ hn

theorem solo_sec (h : d.teeth) (a : d.play) (hp : solo d.pool) : d.sec :=
  sec_of_sings (solo_sings h a hp)

theorem vertex_mem (h : d.teeth) (a : d.play) : d.vertex ∈ vertexSet d.pool := by
  unfold vertexSet
  split
  · exact Finset.mem_singleton.mpr (vertex_eq (solo_sings h a ‹_›))
  · exact Finset.mem_univ _

section
variable (p : Pool m) (k l : Label R) (σ : R)

theorem knot_strike : (strike p k σ).knot p = k := ite_eq_left rfl

theorem knot_strike' {q : Pool m} (h : q ≠ p) : (strike p k σ).knot q = 0 := ite_eq_right h

theorem tick_strike (q : Pool m) :
    (strike p k σ).tick q = σ • (strike p k σ).knot q := rfl

theorem strike_zero : strike p 0 σ = 0 := by simp [strike, funext_iff]

theorem strike_add :
    strike p (k+l) σ = strike p k σ + strike p l σ := by
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;>
    by_cases h : q = p <;> simp [strike, h, funext_iff, mul_add]

theorem strike_neg : strike p (-k) σ = -strike p k σ :=
  eq_neg_of_add_eq_zero_left (by rw [← strike_add, neg_add_cancel, strike_zero])

variable {k} (hk : k ≠ 0)
include hk

theorem play_strike : (strike p k σ).play :=
  play_of_knot_ne (by rwa [knot_strike p])

theorem pool_strike : (strike p k σ).pool = p := by
  by_contra ne
  exact label_ne (play_strike p σ hk) (knot_strike' _ _ _ ne)

theorem label_strike : (strike p k σ).label = k := by
  rw [label, pool_strike p σ hk, knot_strike]

theorem slot_strike : (strike p k σ).slot = σ := by
  have a := play_strike p σ hk
  rw [slot, ite_eq_left a]
  exact (div_eq_iff (pin_unit a)).mpr rfl

end

theorem teeth_strike {p : Pool m} {k : Label R} (h : Fits p k) (σ : R) :
    (strike p k σ).teeth := by
  intro q hq i hi
  have hk : (strike p k σ).knot q i = 0 := by
    by_cases e : q = p
    · subst q; rw [knot_strike]; exact h hq i hi
    · rw [knot_strike' _ _ _ e]; rfl
  exact ⟨hk, by rw [tick_strike, Pi.smul_apply, hk, smul_zero]⟩

theorem unison_strike {p : Pool m} {k : Label R} (h : Fits p k) (σ : R) :
    (strike p k σ).Unison := by
  by_cases hk : k = 0
  · rw [hk, strike_zero]; exact unison_zero
  refine ⟨fun q => ?_, fun q i => ?_, teeth_strike h σ⟩
  · rw [pool_strike p σ hk]; exact knot_strike' _ _ _
  · rw [slot_strike p σ hk]; rfl

theorem Unison.eq_strike (u : d.Unison) : d = strike d.pool d.label d.slot := by
  have e : d.knot = (strike d.pool d.label d.slot).knot := by
    funext p
    by_cases h : p = d.pool
    · rw [h, knot_strike]
    · rw [knot_strike' _ _ _ h]; exact u.single _ h
  have g : d.tick = (strike d.pool d.label d.slot).tick := by
    funext p
    rw [u.tick_eq, e]; rfl
  exact Prod.ext e g

/-- Vertex multiple at a slot. -/
def strum (p : Pool m) (i : Fin 24) (n σ : R) : Hard m R :=
  strike p (Label.single i n) σ

theorem Unison.eq_strum (u : d.Unison) (a : d.sec) :
    d = strum d.pool d.vertex d.count d.slot := by
  rw [strum, ← label_single a]
  exact u.eq_strike

theorem unison_strum {p : Pool m} {i : Fin 24} (hi : i ∈ vertexSet p) (n σ : R) :
    (strum p i n σ).Unison := unison_strike (single_fits hi _) _

theorem strum_spec (p : Pool m) (i : Fin 24) {n : R} (hn : n ≠ 0) (σ : R) :
    let d := strum p i n σ
    d.pool = p ∧ d.slot = σ ∧ d.sec ∧ d.vertex = i ∧ d.count = n := by
  have hk := Label.single_ne i hn
  intro d
  have e : d.label = _ := label_strike p σ hk
  have a : d.label.sings i := e.symm ▸ Label.sings_single i hn
  refine ⟨pool_strike p σ hk, slot_strike p σ hk, sec_of_sings a, vertex_eq a, ?_⟩
  rw [count, vertex_eq a, e, Label.fill_single, ite_eq_left rfl]

end Hard

namespace Score

variable {s t : Score m R} {h : Hue m}

/-- Exceptional hard colors. -/
def halves (s : Score m R) := s.pegs.filter (fun h => (s.hard h).exc)

theorem mem_pegs : h ∈ s.pegs ↔ (s.hard h).play := by simp [pegs]

theorem mem_masks : h ∈ s.masks ↔ s.mask h ≠ 0 := by simp [masks]

theorem mem_horns : h ∈ s.horns ↔ h ∈ s.pegs ∧ (s.hard h).exc = false := by simp [horns]

theorem mem_halves : h ∈ s.halves ↔ (s.hard h).exc :=
  Finset.mem_filter.trans (and_iff_right_of_imp (fun e => mem_pegs.mpr (Hard.play_of_exc e)))

theorem horns_sub : s.horns ⊆ s.pegs := Finset.filter_subset ..

theorem halves_sub : s.halves ⊆ s.pegs := Finset.filter_subset ..

theorem halves_horns_disjoint : Disjoint s.halves s.horns :=
  Finset.disjoint_filter_filter_not _ _ _

theorem halves_union_horns : s.halves ∪ s.horns = s.pegs :=
  Finset.filter_union_filter_not_eq _ _

theorem pegs_card : s.halves.card + s.horns.card = s.pegs.card := by
  rw [← Finset.card_union_of_disjoint halves_horns_disjoint, halves_union_horns]

theorem play_iff : s.play ↔ s.pegs.Nonempty ∨ s.masks.Nonempty := decide_eq_true_iff

theorem mute_iff : s.play = false ↔ s.pegs = ∅ ∧ s.masks = ∅ := by simp [play]

theorem play_zero : (0 : Score m R).play = false := by
  rw [mute_iff, Finset.eq_empty_iff_forall_notMem, Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun _ h => by have := mem_pegs.mp h; exact Hard.play_iff.mp this rfl,
    fun _ h => mem_masks.mp h rfl⟩

theorem mute (u : ∀ h, (s.hard h).Unison) (a : s.play = false) : s = 0 := by
  obtain ⟨p, q⟩ := mute_iff.mp a
  funext h
  have g : (s.hard h).play = false := by
    rw [Bool.eq_false_iff, Ne, ← mem_pegs, p]; simp
  have f : s.mask h = 0 := by
    rw [← not_ne_iff, ← mem_masks, q]; simp
  exact Prod.ext ((u h).mute g) f

theorem sec_iff : s.sec ↔ s.pattern = .single ∧ (s.hard s.anchor).sec := by simp [sec]

theorem exc_iff : s.exc ↔ s.pattern = .single ∧ (s.hard s.anchor).exc := by simp [exc]

theorem sec_normal (h : s.sec) : s.exc = false := by
  rw [exc, Hard.sec_normal (sec_iff.mp h).2, Bool.and_false]

theorem anchor_horn (hp : s.horns.Nonempty) : s.anchor ∈ s.horns := first_mem _ hp

theorem anchor_le_horn (hp : h ∈ s.horns) : s.anchor ≤ h := first_le _ hp

theorem anchor_peg (hp : s.pegs.Nonempty) : s.anchor ∈ s.pegs := by
  by_cases n : s.horns.Nonempty
  · exact horns_sub (anchor_horn n)
  rw [anchor, first_none _ n]; exact first_mem _ hp

theorem anchor_le_peg (n : ¬ s.horns.Nonempty) (hp : h ∈ s.pegs) : s.anchor ≤ h := by
  rw [anchor, first_none _ n]
  exact first_le _ hp

theorem soft_iff : s.pattern = .soft ↔ s.pegs = ∅ := by
  unfold pattern
  rw [← Finset.card_eq_zero]
  split
  · simp [*]
  split_ifs <;> simp [*]

theorem not_soft_iff : s.pattern ≠ .soft ↔ s.pegs.Nonempty :=
  (not_congr soft_iff).trans Finset.nonempty_iff_ne_empty.symm

theorem single_card_iff : s.pattern = .single ↔ s.pegs.card = 1 := by
  unfold pattern
  split
  · simp [*]
  split_ifs <;> simp [*]

theorem anchor_of_singleton (p : s.pegs = {h}) : s.anchor = h := by
  have q := anchor_peg (s := s) (by simp [p]); simpa [p] using q

theorem single_iff : s.pattern = .single ↔ s.pegs = {s.anchor} := by
  rw [single_card_iff]
  refine ⟨?_, fun h => by rw [h, Finset.card_singleton]⟩
  rw [Finset.card_eq_one]
  rintro ⟨j,hp⟩
  rw [anchor_of_singleton hp, hp]

theorem choir_iff : s.pattern = .choir ↔ 1 < s.pegs.card ∧ s.horns = ∅ := by
  rw [← Finset.card_eq_zero]
  unfold pattern
  split_ifs <;> (constructor <;> intro) <;> first | contradiction | exact rfl | omega

theorem many_iff : s.pattern = .many ↔ 1 < s.horns.card := by
  have a := pegs_card (s := s)
  unfold pattern
  split_ifs <;> (constructor <;> intro) <;> first | contradiction | exact rfl | omega

theorem one_horn_iff : s.horns.card = 1 ↔ s.horns = {s.anchor} := by
  rw [Finset.card_eq_one]
  refine ⟨?_, fun h => ⟨_,h⟩⟩
  rintro ⟨j,hp⟩
  have q : s.anchor = j := Finset.mem_singleton.mp (hp ▸ anchor_horn (by simp [hp]))
  rw [q,hp]

theorem hinge_iff : s.pattern = .hinge ↔ s.horns = {s.anchor} ∧ s.halves.Nonempty := by
  have a := pegs_card (s := s)
  rw [← one_horn_iff, ← Finset.card_pos]
  unfold pattern
  split_ifs <;> (constructor <;> intro) <;> first | contradiction | exact rfl | omega

theorem anchor_soft (p : s.pattern = .soft) :
    s.anchor = first s.masks (defaultHue m) := by
  have n : ¬ s.pegs.Nonempty := fun hp => not_soft_iff.mpr hp p
  rw [anchor, first_none _ (fun hp => n (hp.mono horns_sub)), first_none _ n]

theorem anchor_mask (p : s.pattern = .soft) (a : s.play) : s.anchor ∈ s.masks := by
  rw [anchor_soft p]
  exact first_mem _ ((play_iff.mp a).resolve_left (fun hp => not_soft_iff.mpr hp p))

theorem anchor_le_mask (p : s.pattern = .soft) (hp : h ∈ s.masks) : s.anchor ≤ h := by
  rw [anchor_soft p]; exact first_le _ hp

theorem driver_none_iff : s.driver = none ↔ ∀ h ∈ s.masks, h = s.anchor := by
  simp [driver, Finset.Nonempty]

theorem driver_mem (d : s.driver = some h) : h ∈ s.masks ∧ h ≠ s.anchor := by
  unfold driver at d
  dsimp only at d
  split at d <;> cases d
  exact Finset.mem_filter.mp (Finset.min'_mem _ _)

theorem driver_le (d : s.driver = some h) {j : Hue m} (m : j ∈ s.masks)
    (n : j ≠ s.anchor) : h ≤ j := by
  unfold driver at d
  dsimp only at d
  split at d <;> cases d
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨m,n⟩)

section
variable (s : Score m R) (h : Hue m)

theorem hard_neg : (-s).hard h = -s.hard h := rfl

theorem mask_neg : (-s).mask h = -s.mask h := rfl

theorem pegs_neg : (-s).pegs = s.pegs := by simp [pegs, hard_neg, Hard.play_neg]

theorem masks_neg : (-s).masks = s.masks := by simp [masks, mask_neg]

theorem horns_neg : (-s).horns = s.horns := by simp [horns, pegs_neg, hard_neg, Hard.exc_neg]

theorem halves_neg : (-s).halves = s.halves := by simp [halves, pegs_neg, hard_neg, Hard.exc_neg]

theorem play_neg : (-s).play = s.play := by simp [play, pegs_neg, masks_neg]

theorem pattern_neg : (-s).pattern = s.pattern := by simp [pattern, pegs_neg, horns_neg]

theorem anchor_neg : (-s).anchor = s.anchor := by simp [anchor, horns_neg, pegs_neg, masks_neg]

theorem sec_neg : (-s).sec = s.sec := by simp [sec, pattern_neg, anchor_neg, hard_neg, Hard.sec_neg]

theorem exc_neg : (-s).exc = s.exc := by simp [exc, pattern_neg, anchor_neg, hard_neg, Hard.exc_neg]

theorem driver_neg : (-s).driver = s.driver := by simp [driver, masks_neg, anchor_neg]

end

/-- Agreement on the knots (not ticks or masks). -/
def Thread (s t : Score m R) : Prop :=
  ∀ h, (s.hard h).knot = (t.hard h).knot

namespace Thread
variable (e : s.Thread t)
include e

theorem pegs : s.pegs = t.pegs := by
  ext h
  rw [mem_pegs, mem_pegs, Hard.play_congr (e h)]

theorem halves : s.halves = t.halves := by
  ext h
  rw [mem_halves, mem_halves, Hard.exc_congr (e h)]

theorem horns : s.horns = t.horns := by
  ext h
  rw [mem_horns, mem_horns, e.pegs, Hard.exc_congr (e h)]

theorem pattern : s.pattern = t.pattern := by
  simp [Score.pattern, e.pegs, e.horns]

theorem anchor (p : s.pattern ≠ .soft) : s.anchor = t.anchor := by
  rw [Score.anchor, Score.anchor, ← e.pegs, ← e.horns]
  congr 1
  exact first_congr _ _ (not_soft_iff.mp p)

theorem sec : s.sec = t.sec := by
  by_cases p : s.pattern = .soft
  · simp [Score.sec, ← e.pattern, p]; rfl
  rw [Score.sec, e.pattern, e.anchor p, Hard.sec_congr (e _)]
  rfl

theorem exc : s.exc = t.exc := by
  by_cases p : s.pattern = .soft
  · simp [Score.exc, ← e.pattern, p]; rfl
  rw [Score.exc, e.pattern, e.anchor p, Hard.exc_congr (e _)]
  rfl

theorem play (hm : s.masks = t.masks) : s.play = t.play := by simp [Score.play, e.pegs, hm]

theorem anchor' (hm : s.masks = t.masks) : s.anchor = t.anchor := by
  simp [Score.anchor, e.horns, e.pegs, hm]

theorem driver (hm : s.masks = t.masks) : s.driver = t.driver := by
  simp [Score.driver, e.anchor' hm, hm]

end Thread

end Score

namespace Roll
open Score

variable (b : Roll m R)

theorem vote_congr {d e : Hard m R} (h : d.knot = e.knot) :
    b.vote d = b.vote e := by
  funext i
  simp [vote, Hard.label_congr h, Hard.pool_congr h]

theorem plane_congr {d e : Hard m R} (h : d.knot = e.knot) :
    b.plane d = b.plane e := by
  funext g
  simp [plane, b.vote_congr h, Hard.pool_congr h]

theorem yawHard_congr (j : Hue m) {d e : Hard m R} (h : d.knot = e.knot) :
    b.yawHard j d = b.yawHard j e := by
  funext c
  simp [yawHard, b.vote_congr h, Hard.pool_congr h, Hard.exc_congr h]

section
variable {s t : Score m R} (e : s.Thread t)
include e

theorem beta_congr : b.beta s = b.beta t := by simp [beta, e.pattern]

theorem pitchNormal_congr : b.pitchNormal s = b.pitchNormal t := by
  funext c
  unfold pitchNormal
  rw [e.horns]
  exact Finset.sum_congr rfl fun h _ => congrFun (b.yawHard_congr h (e h)) c

theorem pitchExc_congr : b.pitchExc s = b.pitchExc t := by
  funext c
  change ∑ h ∈ s.halves, b.yawHard h (s.hard h) c =
    ∑ h ∈ t.halves, b.yawHard h (t.hard h) c
  rw [e.halves]
  exact Finset.sum_congr rfl fun h _ => congrFun (b.yawHard_congr h (e h)) c

theorem base_congr (p : s.pattern ≠ .soft) : b.base s = b.base t := by
  unfold base
  rw [e.anchor p, ← e.pattern]
  split <;> first | rfl | contradiction

theorem model_congr : b.model s = b.model t := by
  funext g
  by_cases p : s.pattern = .soft
  · simp [model, ← e.pattern, p]
  unfold model
  rw [e.pattern, e.anchor p, b.pitchNormal_congr e, b.pitchExc_congr e,
    b.plane_congr (e _)]

theorem listen_congr (p : s.pattern ≠ .soft) : b.listen s = b.listen t := by
  funext c
  simp [listen, b.pitchNormal_congr e, b.pitchExc_congr e,
    e.horns, ← e.pegs, not_soft_iff.mp p]

end

theorem listen_soft {s : Score m R} (p : s.pattern = .soft) (c : R) :
    b.listen s c = s.mask s.anchor * b.listenMask s.anchor c := by
  simp [listen, horns, soft_iff.mp p]

theorem vote_neg (d : Hard m R) (i : Fin 24) :
    b.vote (-d) i = -b.vote d i := by
  simp [vote, Hard.label_neg, Hard.pool_neg, Label.full_neg]

theorem plane_neg (d : Hard m R) (g : Sym R) :
    b.plane (-d) g = -b.plane d g := by
  simp [plane, vote_neg, Hard.pool_neg]

omit [Request] [Design] [Forecast] in
theorem arc_neg (r : R) (z : Two R) (d : R) :
    arc (-r) (-z) d = -arc r z d := by
  funext i
  fin_cases i <;> simp [arc, neg_div, add_comm]

theorem yawHard_neg (h : Hue m) (d : Hard m R) (c : R) :
    b.yawHard h (-d) c = -b.yawHard h d c := by
  have j (r a : R) := arc_neg r 0 a
  simp only [neg_zero] at j
  simp only [yawHard, Hard.pool_neg, Hard.exc_neg, vote_neg,
    neg_smul, Finset.sum_neg_distrib, neg_div, arc_neg, j]
  split <;> rw [smul_neg]

variable (s : Score m R)

theorem beta_neg : b.beta (-s) = b.beta s := by simp [beta, pattern_neg]

theorem ratio_neg : b.ratio (-s) = b.ratio s := by
  simp [ratio, sec_neg, anchor_neg, hard_neg, Hard.pool_neg, Hard.vertex_neg, Hard.slot_neg]

theorem pitchNormal_neg (c : R) :
    b.pitchNormal (-s) c = -b.pitchNormal s c := by
  simp [pitchNormal, horns_neg, hard_neg, yawHard_neg]

theorem pitchExc_neg (c : R) :
    b.pitchExc (-s) c = -b.pitchExc s c := by
  simp [pitchExc, pegs_neg, hard_neg, Hard.exc_neg, yawHard_neg]

theorem listen_neg (c : R) : b.listen (-s) c = -b.listen s c := by
  simp only [listen, horns_neg, pegs_neg, anchor_neg, mask_neg,
    pitchNormal_neg, pitchExc_neg, Pi.neg_apply, mul_neg, neg_mul]
  split_ifs <;> rfl

theorem driver_neg : b.driver (-s) = -b.driver s := by
  simp only [driver, Score.driver_neg, anchor_neg, mask_neg, neg_mul]
  cases s.driver <;> simp

theorem base_neg :
    b.base (-s) = if s.pattern = .soft then -b.base s else b.base s := by
  unfold base
  rw [pattern_neg, anchor_neg, mask_neg]
  cases s.pattern <;> simp

theorem model_neg (g : Sym R) :
    b.model (-s) g = if s.pattern = .soft then b.model s g else -b.model s g := by
  simp only [model, pattern_neg, anchor_neg, hard_neg, plane_neg, pitchNormal_neg, pitchExc_neg]
  cases s.pattern <;> try rfl
  funext i
  fin_cases i <;> simp

/-! ## Phase linearity and the two representatives -/

abbrev Packet (R : Type) := R × Launch R × Sym R

variable (h : Hue m) (p : Pool m) (i : Fin 24) (u : Packet R)

section
variable (k t k' t' r : R)

theorem weight_add :
    b.weight h p i (k+k') (t+t') = b.weight h p i k t + b.weight h p i k' t' := by
  unfold weight
  ring

theorem weight_mul :
    b.weight h p i (r*k) (r*t) = r * b.weight h p i k t := by unfold weight; ring

theorem money_add :
    b.money h p (k+k') (t+t') = b.money h p k t + b.money h p k' t' := by
  simp [money, plot, add_smul, add_div, smul_sub]
  abel

theorem money_mul :
    b.money h p (r*k) (r*t) = r • b.money h p k t := by
  unfold money plot
  rw [smul_add, smul_comm r, smul_sub r, mul_div_assoc]
  simp only [mul_smul]

theorem money_zero : b.money h p 0 0 = 0 := by simp [money, plot]

theorem pen_add :
    b.pen h p i (k+k') (t+t') u = b.pen h p i k t u + b.pen h p i k' t' u := by
  simp [pen, weight_add, add_mul, mul_add]
  abel

theorem pen_mul :
    b.pen h p i (r*k) (r*t) u = r * b.pen h p i k t u := by
  unfold pen
  simp only [weight_mul, mul_smul, ← smul_add, Pi.smul_apply, smul_eq_mul]
  ring

theorem pen_zero : b.pen h p i 0 0 u = 0 := by simp [pen, weight]

theorem pen_neg : b.pen h p i (-k) (-t) u = -b.pen h p i k t u := by
  simpa using b.pen_mul h p i u k t (-1)

end

/-- The payment law. -/
def Balanced : Prop :=
  ∀ h p, solo p = false → ∀ k t (u : Packet R),
    ∑ i, b.pen h p i k t u = contract u.2.2 (b.money h p k t)

/-- Additive representative with arbitrary packet (for chart extensions). -/
def line : Hard m R →ₗ[R] R where
  toFun d := ∑ p, ∑ i ∈ vertexSet p,
    b.pen h p i ((d.knot p).full i) ((d.tick p).full i) u
  map_add' d e := by
    simp only [Hard.knot, Hard.tick, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, Label.full_add, pen_add, Finset.sum_add_distrib]
  map_smul' r d := by
    simp [Hard.knot, Hard.tick, Label.full_smul, pen_mul, Finset.mul_sum]

/-- Payment from changing representative using a prescribed knot. -/
def bill (k : Knots m R) : Hard m R →ₗ[R] Sym R where
  toFun d := ∑ p, b.money h p ((k p).atLast (d.knot p)) ((k p).atLast (d.tick p))
  map_add' d e := by
    simp [Hard.knot, Hard.tick, Label.atLast_add, money_add, Finset.sum_add_distrib]
  map_smul' r d := by
    simp [Hard.knot, Hard.tick, Label.atLast_smul, money_mul, Finset.smul_sum]

theorem music_line (d : Hard m R) (a : Coord R) :
    b.music h d a = b.line h (b.packet h a) d := rfl

variable (a : Coord R)

theorem song_neg (d : Hard m R) :
    b.song h (-d) a = - b.song h d a := by
  simp [song, vertex, Hard.knot, Hard.tick, Label.fill_neg, pen_neg]

theorem song_zero : b.song h 0 a = 0 := by
  simp [song, vertex, Hard.knot, Hard.tick, Label.fill_zero, pen_zero]

theorem song_strike (k : Label R) (σ : R) :
    b.song h (Hard.strike p k σ) a =
      ∑ i ∈ vertexSet p, k.fill k i * b.vertex h p i 1 σ a := by
  unfold song
  rw [Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold vertex
    rw [Hard.tick_strike, Hard.knot_strike, Label.fill_smul, Pi.smul_apply, smul_eq_mul,
      ← pen_mul, mul_one, mul_comm σ]
  · intro q _ ne
    simp [Hard.tick_strike, Hard.knot_strike' _ _ _ ne, Label.fill_zero, vertex, pen_zero]
  · simp

theorem line_strike (k : Label R) (σ : R) :
    b.line h u (Hard.strike p k σ) =
      ∑ i ∈ vertexSet p, k.full i * b.pen h p i 1 σ u := by
  simp only [line, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Hard.tick_strike, Hard.knot_strike, Label.full_smul, Pi.smul_apply, smul_eq_mul,
      ← pen_mul, mul_one, mul_comm σ]
  · intro q _ ne
    simp [Hard.tick_strike, Hard.knot_strike' _ _ _ ne, Label.full_zero, pen_zero]
  · simp

theorem song_strum (hi : i ∈ vertexSet p) (n σ : R) :
    b.song h (Hard.strum p i n σ) a = n * b.vertex h p i 1 σ a := by
  simp [Hard.strum, song_strike, Label.fill_single, hi]

theorem bill_strike (k : Knots m R) (l : Label R) (σ : R) :
    b.bill h k (Hard.strike p l σ) =
      ((k p).atLast l) • b.money h p 1 σ := by
  simp only [bill, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single p]
  · rw [Hard.tick_strike, Hard.knot_strike, Label.atLast_smul,
      ← money_mul, mul_one, mul_comm σ]
  · intro q _ ne
    simp [Hard.tick_strike, Hard.knot_strike' _ _ _ ne, Label.atLast, money_zero]
  · simp

theorem song_sec {d : Hard m R} (hu : d.Unison) (v : d.sec) :
    b.song h d a = d.count * b.vertex h d.pool d.vertex 1 d.slot a := by
  conv_lhs => rw [hu.eq_strum v]
  exact b.song_strum _ _ _ _ (Hard.vertex_mem hu.teeth (Hard.play_of_sec v)) _ _

end Roll

section
omit [Request] [Design] [Forecast]

theorem contract_zero (w : Sym R) : contract w 0 = 0 := by simp [contract]

theorem contract_add (w x y : Sym R) :
    contract w (x+y) = contract w x + contract w y := by
  simp [contract, mul_add, Finset.sum_add_distrib]

theorem contract_smul (w x : Sym R) (k : R) : contract w (k • x) = k * contract w x := by
  simp only [contract, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

end

namespace Roll.Balanced

variable {b : Roll m R}

theorem line_counts (bal : b.Balanced) (h : Hue m) {p : Pool m} (hp : solo p = false)
    (u : Packet R) (c : Fin 24 → R) (σ : R) :
    b.line h u (Hard.strike p (Label.ofCounts c) σ) =
      (∑ i, c i * b.pen h p i 1 σ u) - c 23 * contract u.2.2 (b.money h p 1 σ) := by
  have s : vertexSet p = Finset.univ := by simp [vertexSet, hp]
  rw [line_strike, s, ← bal h p hp 1 σ u, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [Label.full_ofCounts, sub_mul]

theorem song_pay (bal : b.Balanced) (h : Hue m) {d : Hard m R} (hu : d.Unison)
    (a : Coord R) :
    b.song h d a = b.music h d a +
      contract (b.packet h a).2.2 (b.bill h d.knot d) := by
  rw [music_line]
  conv =>
    lhs; rw [hu.eq_strike, song_strike]
  conv =>
    rhs; lhs; rw [hu.eq_strike, line_strike]
  conv =>
    rhs; rhs; rhs; arg 2; rw [hu.eq_strike]
  rw [bill_strike, contract_smul]
  simp only [Label.fill, vertex, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]

  cases hp : solo d.pool with
  | false =>
    have s : vertexSet d.pool = Finset.univ := by simp [vertexSet, hp]
    rw [s, bal _ _ hp]
  | true =>
    have e : d.label = Label.single 0 (d.label 0) := (hu.teeth.fits _).solo_label hp
    rw [show d.knot d.pool = d.label from rfl, e, Label.atLast_single,
      ite_eq_right (by decide : (0 : Fin 24) ≠ 23), zero_mul, zero_mul]

end Roll.Balanced

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head
