module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Depth.Layer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate.Ready

import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Depth.Endpoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate.PlateClear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Wide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Typebar
import OAI.NumberTheory.Langlands.FirstInk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Buds
import OAI.NumberTheory.Langlands.PrimeFact
import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds

/-!
# Sharp radix and thickness: first stage

We check the two criteria of `Endpoint` in pool coordinates at
a common precision. Using First's Tag calculus we can reduce these
to ideal inclusions on the nose. We then use the SP contact estimates:
compare the thicker and thinner generators via a full-color-word bound at
the *difference* of thicknesses.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Depth

open ArithmeticGeometry.Langlands

open OrdFrame Mixed Digit
open scoped Ac

/-! ## Ideal tests for the depths -/

section

open Filter

/-- Image of an ideal by multiplication. -/
def press {R : Type*} [CommRing R] (x : R) (I : Ideal R) : Ideal R :=
  Submodule.map (LinearMap.mulRight R x) I

variable {p : Nat.Primes} {F : GField}

/-- The scalar for a radix of rate s. -/
def stamp (p : Nat.Primes) (F : GField) (s : ℝ) (n : ℕ) : AinfOrder p F :=
  (p.val : AinfOrder p F) ^ ticks p s n

/-- The depth-cutting scalar. -/
def die (p : Nat.Primes) (F : GField) (D : ℝ) (n : ℕ) (u : ℝ) : AinfOrder p F :=
  boxScale p _ (roundDepth p n.factorial D u)

variable (o : OrdFrame) (thin thick : Header p F) (s : ℝ)

/-- Multiplying by the radix kills the grade in short durations. -/
def Lo (D : ℝ) : Prop :=
  ∀ᶠ n in o.U.f, ∀ u, press (stamp p F s n) (thin.I D n u) ≤ thick.I D n u

/-- Suffix test: cutting off depth D, any remaining duration E, lands in radix image on
the primal grade. D ≤ total. -/
def Hi (D total : ℝ) : Prop :=
  ∀ᶠ n in o.U.f, ∀ u, press (die p F D n u) (thin.I (total - D) n u) ≤
    thick.I total n u ⊔ press (stamp p F s n) (thin.I total n u)

end

/-! ## Contact bounds on the thickness difference -/

section

open Filter

section Algebra
variable {R : Type*} [CommRing R] {thin gap thick z s t : R}

lemma press_le {x y r : R} {I : Ideal R} (hl : x * r ∈ I) (hr : y * r ∈ I) :
    press r (boxPair x y) ≤ I :=
  Submodule.map_le_iff_le_comap.mpr ((boxPair_le _).mpr ⟨hl, hr⟩)

lemma lower (e : thick ∣ thin * gap) (h : z ∈ boxPair gap t) :
    press z (boxPair thin t) ≤ boxPair thick t :=
  press_le (boxPair_mono e dvd_rfl (boxPair_mul_mem _ h))
    (Ideal.mul_mem_right _ _ (boxPair_right _ _))

lemma upper (e : thick ∣ thin * gap) (h : s ∈ boxPair gap z) :
    press s (boxPair thin t) ≤ boxPair thick (t * s) ⊔ press z (boxPair thin (t * s)) := by
  refine press_le ?_ (Submodule.mem_sup_left (boxPair_right _ _))
  rw [mul_comm thin s]
  let I := boxPair thick (t * s) ⊔ press z (boxPair thin (t * s))
  have sub : press thin (boxPair gap z) ≤ I := by
    apply press_le
    · rw [mul_comm]
      exact Submodule.mem_sup_left (Ideal.mem_of_dvd _ e (boxPair_left _ _))
    · exact Submodule.mem_sup_right ⟨thin, boxPair_left _ _, mul_comm thin z⟩
  exact sub ⟨s, h, rfl⟩
end Algebra

variable {p : Nat.Primes} {F : GField} (ι : F →+* Cp p) (σ : Coat F)

local notation "T" => AinfOrder p F

abbrev gap : Profile F.G := .colored σ.band.lo σ.band.hi Set.univ σ.age

def beads (X : Profile F.G) (n : ℕ) (u : ℝ) : T :=
  word ι (rollN X p u n.factorial)

lemma header (X : Profile F.G) (D : ℝ) (n : ℕ) (u : ℝ) :
    (bar ι X).I D n u = boxPair (beads ι X n u) (die p F D n u) := by
  simp [Header.I, bar, slotIdeal, boxSlice, beads, die]

/-- The ceil of the gap suffices despite independent rounding. -/
lemma bridge (n : ℕ) (u : ℝ) :
    beads ι σ.thick.f n u ∣ beads ι σ.thin.f n u * beads ι (gap σ) n u := by
  have h : ⌈n.factorial * σ.high⌉₊ ≤
      ⌈n.factorial * σ.low⌉₊ + ⌈n.factorial * σ.age⌉₊ := by
    rw [show σ.high = σ.low + σ.age by unfold Coat.age; ring, mul_add]
    exact Nat.ceil_add_le ..
  rw [beads, beads, beads, ← word_add]
  apply word_dvd
  dsimp only [Coat.thick, Coat.thin, Coat.piece, gap]
  rw [rollN_bar _ _ _ _ _ (σ.nn.trans σ.le), rollN_bar _ _ _ _ _ σ.nn,
    rollN_bar _ _ _ _ Set.univ σ.age_nonneg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ =>
    (layer_mono k Set.Subset.rfl h).trans ?_
  rw [layer_add]
  exact add_le_add le_rfl (layer_mono k (Set.subset_univ _) le_rfl)

variable [BoxBranchAPI] (o : OrdFrame) {s : ℝ}

lemma low_contact {D : ℝ} (short : σ.band.len ≤ logP p) (hs : 0 ≤ s)
    (hn : 0 ≤ D) (h : D < σ.lower p s) :
    Lo o (bar ι σ.thin.f) (bar ι σ.thick.f) s D := by
  let C : Cover p (gap σ) := .short _ _ σ.age_nonneg short le_rfl
  have ht : D < (s - C.charge) * Real.exp C.x := by
    simp only [C, Cover.short, Cover.charge, Nat.cast_one, one_mul]
    rcases le_total 0 (s - σ.age * logP p) with k | k
    · rw [Coat.lower, max_eq_left k] at h
      exact h
    · rw [Coat.lower, max_eq_right k, zero_mul] at h
      exact (hn.not_gt h).elim
  filter_upwards [C.horizontal ι (o.trend_ticks p hs) ht] with n hn u
  have mem : stamp p F s n ∈ (bar ι (gap σ)).I D n u := hn u
  rw [header] at mem
  rw [header, header]
  exact lower (bridge ι σ n u) mem

/-- Full bud associated to p minus the depth p^k scale. -/
lemma hit_start (k : ℤ) :
    boxScale p T ((p.val : ℚ) ^ k) ∈ boxPair (bud ι k Set.univ) (p.val : T) := by
  have h := Ideal.mem_of_dvd _ (bud_univ ι k).dvd
    (boxPair_left _ (p.val : T))
  simpa using Ideal.sub_mem _ (boxPair_right _ _) h

lemma hit_upper (k : ℤ) (q m : ℕ) (d : ℚ)
    (h : ((q : ℚ) + m) * (p.val : ℚ) ^ k ≤ d) :
    boxScale p T d ∈ boxPair (bud ι k Set.univ ^ q) ((p.val : T) ^ m) := by
  rw [← List.prod_replicate, ← List.prod_replicate]
  have h0 : 0 ≤ (p.val : ℚ) ^ k := by positivity
  apply boxPair_upper _ _ h0
  · intro x hx y hy
    rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
    exact hit_start ι k
  · rw [List.length_replicate, List.length_replicate]
    exact le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) h0) h

lemma gap_upper {D : ℝ} (short : σ.band.len ≤ logP p)
    (hs : 0 ≤ s) (h : σ.upper p s < D) :
    ∀ᶠ n in o.U.f, ∀ u,
      die p F D n u ∈ boxPair (beads ι (gap σ) n u) (stamp p F s n) := by
  filter_upwards [(((o.trend_ticks p hs).add
    (o.trend_ceil p σ.age_nonneg)).right σ.band.upper).lt_depth h] with n hn u
  rw [beads, gap, word_bar _ _ _ _ _ σ.age_nonneg]
  rcases (hits p u σ.band.lo σ.band.hi).eq_empty_or_nonempty with e | ⟨k, hk⟩
  · rw [e, Finset.prod_empty, boxPair_one_left]; trivial
  rw [hit_only short hk, Finset.prod_singleton]
  apply hit_upper
  let t := ticks p s n
  let q := ⌈n.factorial * σ.age⌉₊
  suffices hh : ((q : ℝ) + t) * (p.val : ℝ) ^ k ≤ roundDepth p n.factorial D u by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hh
  apply le_of_mul_le_mul_left _ (Real.exp_pos u)
  rw [add_comm, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hits_pow hk).2 (by positivity)).trans (hn u).le

lemma high_contact {a b : ℝ} (short : σ.band.len ≤ logP p) (hs : 0 ≤ s)
    (ha : σ.upper p s < a) (hb : a ≤ b) :
    Hi o (bar ι σ.thin.f) (bar ι σ.thick.f) s a b := by
  have h0 := σ.ordered p hs
  have h := h0.1.trans (h0.2.trans ha.le)
  filter_upwards [gap_upper ι σ o short hs ha, depth_nonneg (o := o) (p := p) h,
    depth_nonneg (o := o) (p := p) (sub_nonneg.mpr hb)] with n hn hp hq u
  have e : die p F b n u = die p F (b - a) n u * die p F a n u := by
    rw [die, die, die, ← boxScale_add p T (hq u) (hp u), ← roundDepth_add,
      sub_add_cancel]
  rw [header, header, header, e]
  exact upper (bridge ι σ n u) (hn u)

end

/-! ## Ideal tests imply entry tests -/

section

open Filter
variable {p : Nat.Primes} {F : GField} {o : OrdFrame} {thin thick : Header p F} {s : ℝ}

local notation "T" => AinfOrder p F

lemma weight (m : Axes o) (n) (x : blot p F m n) (j) :
    (weightBar p F m (factor (Finsupp.single p s))).map n x j =
      x j * stamp p F s n := by
  simp only [weightBar, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply]
  rw [factor_single, nsmul_eq_mul, Nat.cast_pow, stamp, mul_comm]

lemma project (m : Axes o) (U : Width o)
    (I : ℕ → ℝ → Ideal T) (n : ℕ) (u : ℝ) :
    ink p F (m.ι n) (U.L n) (press (stamp p F s n) (I n u)) ≤
      (readInk m U I).project
        (Typebar.act (scaleOp (factor (Finsupp.single p s))) (Divides.refl U)) n u := by
  rintro _ ⟨x, hx, rfl⟩
  have : ∀ j, ∃ z ∈ I n u, z * stamp p F s n = x j := (mem_plate ..).mp hx
  choose z hz he using this
  refine ⟨_, write_mem _ _ z hz, ?_⟩
  change DA.loc _ _ (write _ _ _ _ z) = write _ _ _ _ x
  rw [(weightBar p F m _).act_write]
  congr 1
  exact funext fun j => (weight ..).trans (he j)

variable [Fire] [BoxBranchAPI] {L : Disk o p}
  (ht : L.Works thin) (hk : L.Works thick) (m : Axes o)
  {U : Width o} {a b : ℝ}
include ht hk

lemma Lo.entry (h : Lo o thin thick s b)
    (et : thin.Exact U (b - 0)) (ek : thick.Exact U (b - 0)) (hb : 0 ≤ b) :
    ((L.seg 0 b).map (rad F m U U (Finsupp.single p s))).push
      (L.entry thick m U 0 b) ≤ L.entry thin m U 0 b := by
  refine (weightBar p F m _).sends (Divides.refl U) (ht.tag m et hb) (hk.tag m ek hb) ?_
  rw [sub_zero]
  filter_upwards [h] with n hn u _ z hz j
  exact hn u ⟨z j, hz j, (weight ..).symm⟩

lemma Hi.entry (h : Hi o thin thick s a b)
    (et : thin.Exact U (b - 0)) (ek : thick.Exact U (b - 0))
    (ha : 0 ≤ a) (hb : a ≤ b) :
    ((L.W.win _).ch 0 b a b).push
      (L.entry thick m U 0 b ⊓
        ((L.seg 0 b).map (rad F m U U (Finsupp.single p s))).pull
          (L.entry thin m U 0 b)) ≤ L.entry thin m U a b := by
  have h0 := ha.trans hb
  -- Tag the would-be kernel in the thicker entry modulo the thinner.
  -- Ideal: thick plus radix times thin. Test against suffix via Tag.lc.
  have t := Disk.Tag.intersect _ _
    (Typebar.reps (scaleOp (factor (Finsupp.single p s))) (Divides.refl U))
    (ht.tag m et h0) (hk.tag m ek h0) h0
  refine (t.lc ha le_rfl (ht.tag m (et.shorter (by linarith)) hb)).mpr ?_
  apply ord_gap_zero
  rw [sub_zero, sub_zero]
  filter_upwards [h, depth_nonneg (o := o) (p := p) ha] with n hn hq u _
  change qshift _ (ink p F _ _ _) ≤ _
  rw [ink_qshift _ _ (hq u)]
  refine le_trans (ink_mono _ _ _ _ (hn u)) ?_
  rw [ink_sup]
  exact sup_le_sup le_rfl (project m U _ _ _)

end

/-! ## Reading kernel tests in pool coordinates -/

section

variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} {y : Yoke o T n}
    {σ : Coat (T.K n)} {g g' : Pairing σ} {p : Nat.Primes} {s : ℝ}

variable (l : Layer y g) (l' : Layer y g')
variable (v : FinPlace (T.K n)) {a b : ℝ} (hab : a ≤ b) {U : o.Width}

lemma deck (g : Pairing σ) :
    (y.pool v hab g.thick U).range = y.image σ.thick U v a b := by
  rw [y.pool_range, g.thick_eq]

lemma Layer.local_ker (hu : y.Focus v a b σ.thick U) :
    ((y.L.winAt v a b).map l.q).ker =
      (y.pool v hab g.thick U).pull (y.image σ.thin U v a b) := by
  have m := y.focus_monic v hab (c := g.thick) (by rwa [g.thick_eq])
  have e := y.pool_step v hab g.restrict (U := U) (.zero le_rfl)
  rw [y.rod_id, AF.map_aid, Mor.seq_aid] at e
  rw [l.win_ker, ← g.thin_eq, ← y.pool_range v hab g.thin U, e, Mor.range_seq, m.pull_push]

namespace Descends
variable {l l'} {f : Mor l.obj l'.obj}

lemma preker (d : Descends l l' p s f) (h : Step g g' s) (hu : y.Focus v a b σ.thick U) :
    let W := y.L.winAt v a b
    (W.map l.q).pull (W.map f).ker =
      (y.pool v hab g.thick U).pull
        ((W.map (y.rod U U (Finsupp.single p s))).pull (y.image σ.thin U v a b)) := by
  dsimp only
  rw [← Mor.ker_seq, d.win, Mor.ker_seq, l'.local_ker v hab hu, ← Mor.seq_pull,
    y.pool_rad v hab (h.fat p) (by rwa [g.thick_eq]), Mor.seq_pull]

include hab in
lemma low (d : Descends l l' p s f) (h : Step g g' s) (hu : y.Focus v a b σ.thick U)
    (test : ((y.L.winAt v a b).map (y.rod U U (Finsupp.single p s))).push
      (y.image σ.thick U v a b) ≤ y.image σ.thin U v a b) :
    (y.L.winAt v a b).map f = 0 := by
  apply (l.win_epic v a b).cancel.mp
  rw [Mor.seq_zero, ← Mor.range_le_ker_iff, ← Mor.push_top, Mor.push_le_iff,
    d.preker v hab h hu, ← Mor.push_le_iff, Mor.push_top, deck, ← Mor.push_le_iff]
  exact test

include hab in
lemma high (d : Descends l l' p s f) (h : Step g g' s)
    (ha : 0 ≤ a) (hu : y.Focus v 0 b σ.thick U) (ha' : y.Focus v a b σ.thick U)
    (test : ((y.L.win v (y.carrier U)).ch 0 b a b).push
      (y.image σ.thick U v 0 b ⊓
        ((y.L.winAt v 0 b).map (y.rod U U (Finsupp.single p s))).pull
          (y.image σ.thin U v 0 b)) ≤ y.image σ.thin U v a b) :
    ((y.L.win v l.obj).ch 0 b a b).push (((y.L.winAt v 0 b).map f).ker) = ⊥ := by
  have sq : (y.L.winAt v 0 b).map l.q ≫ₐ (y.L.win v l.obj).ch 0 b a b =
      (y.L.win v (y.slot g.thick)).ch 0 b a b ≫ₐ (y.L.winAt v a b).map l.q :=
    (((y.L.win v).map l.q).seg_nat ha le_rfl).symm
  rw [eq_bot_iff, Mor.push_le_iff, ← (l.win_epic v 0 b).pull_le_pull,
    d.preker v (ha.trans hab) h hu, ← Mor.seq_pull _ _ ⊥, sq, Mor.seq_pull,
    Mor.pull_bot, l.local_ker v hab ha', ← Mor.seq_pull _ _ (y.image σ.thin U v a b),
    ← y.pool_ch v (ha.trans hab) hab ha le_rfl, Mor.seq_pull, ← Mor.push_le_iff,
    Mor.push_pull, inf_comm, deck, ← Mor.push_le_iff]
  exact test

end Descends

end

/-! ## First stage satisfies Rule 5 -/

section

open Plate
variable [Fire] {o : OrdFrame} {B : Base} {T : PlaceTower} {C : GField → ℝ}
  {N : Sky o.kit B.R} [B.Regular] [N.Good] {P : Plate N T C}
  [N.Grouped] [BoxBranchAPI]

/-- Depth rules at every ready plate (apply on the same setup as the rest of
Outboard via `First.rigging`). See also `layer_exists`, `Step.descends`, `Rule.box`. -/
public theorem rule (r : P.Ready) (n : ℕ) (m : o.Axes) : Rule (r.board n m) := by
  intro σ p short s g g' h l l' f d
  apply d.sharp h
  · intro v hv b hb low
    subst p
    have ht := diskWorks v P σ.thin
    have hk := diskWorks v P σ.thick
    obtain ⟨U, et, ek⟩ := ((ht.good.larger (sub_nonneg.mpr hb)).and
      (hk.good.larger (sub_nonneg.mpr hb))).exists
    apply Descends.low v hb d h (r.focus m v hb ek)
    rw [r.board_image, r.board_image]
    exact Lo.entry ht hk m (low_contact _ σ o short h.nn hb low) et ek hb
  · intro v hv a b high hb
    subst p
    have ord := σ.ordered v.p h.nn
    have ha := (ord.1.trans ord.2).trans high.le
    have nn := sub_nonneg.mpr (ha.trans hb)
    have ht := diskWorks v P σ.thin
    have hk := diskWorks v P σ.thick
    obtain ⟨U, et, ek⟩ := ((ht.good.larger nn).and (hk.good.larger nn)).exists
    apply Descends.high v hb d h ha (r.focus m v (ha.trans hb) ek)
      (r.focus m v hb (ek.shorter (sub_le_sub_left ha _)))
    rw [r.board_image, r.board_image, r.board_image]
    exact Hi.entry ht hk m (high_contact _ σ o short h.nn high hb) et ek ha hb

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Depth
