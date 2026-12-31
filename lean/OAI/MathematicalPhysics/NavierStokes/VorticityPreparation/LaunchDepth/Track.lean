module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Theater
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PlayDefinition
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Regular
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.List
import OAI.Analysis.AsymptoticField.Hyperfinite.Timeline
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Alignment
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Memory

/-!
# Replay; winding on a track

* From single traversal playback to a positive schedule (`ReplayLaw`), using Play splicing.
  Collar the time intervals so there is never an issue at an endpoint.
* From schedule replays (and their placement in the theater) to timing the regular
  winding (`Track.Setup.laws`), cutting at its given pauses.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LaunchDepth
open Analysis.AsymptoticField Asymptotic.Wind Set
open scoped FastCol Asymptotic.Hyper

/-! ## Schedule splicing -/

namespace Deck

variable [Scale] {D : Deck} {W ε : ℝ} {r : 𝓡}

variable [Play.Laws]

variable {U V : Excursion.Schedule Excursion.Spot} {p : ℝ} {H i : Hyper ℕ}
  {a b c : Hyper (List Ang)}

namespace Can

variable (h : D.Can r U p H a b)
include h

section
omit [Play.Laws]

lemma length (hi : i < U.runs.n) : i < U.length := h.performs.runs_n ▸ hi

lemma atom (hi : i < U.runs.n) : D.s.fits (U.get i).atom.depth :=
  h.fits.mono (h.depth (h.length hi)).le

public lemma append (k : D.Can r V p H b c) : D.Can r (U ++ V) p H a c := by
  refine ⟨h.norm, h.fits, ?_, h.trace.append k.trace, h.performs.append k.performs⟩
  refine Hyper.upperDepth_iff.mpr fun e he => ?_
  exact (Hyper.mem_append.mp he).elim (Hyper.upperDepth_iff.mp h.upper _)
    (Hyper.upperDepth_iff.mp k.upper _)

lemma len_pos : 0 < ‖D.s.len H‖ := norm_pos_iff.mpr (D.s.len_pos h.fits).ne'

lemma collar_le (hi : i < U.runs.n) {x : 𝓡} (hx : ‖x‖ < p) :
    x ≤ U.runs.dur i / 3 := by
  have hd := U.runs.dur_pos hi
  by_contra! h'
  have hn := norm_mono (div_nonneg hd.le (by norm_num)) h'.le
  have : ‖(3 : 𝓡)‖ = 1 := by norm_num
  rw [norm_div, this, div_one] at hn
  exact hx.not_ge ((h.performs.runs_fits.le _ hi).trans hn)

end

variable (g : D.Law W ε)
include g

lemma twist (δ) :
    D.replay r δ U = (D.replay r 0 U).conj (.proper (-δ)) := by
  have e (t) :
      D.part r δ U (U.runs.idx t) = (D.part r 0 U (U.runs.idx t)).conj (.proper (-δ)) := by
    rw [part, part, (g.playback h.norm).conj δ (h.atom (U.runs.idx_lt t)),
      Play.conj_inTime]
  apply Play.ext <;> funext t <;> simp only [Play.conj, replay, Play.splice, Timeline.glue] <;>
    rw [e] <;> rfl

lemma part_good (δ) (hi : i < U.runs.n) :
    (D.part r δ U i).Good W ε (p * D.width) ‖D.s.len H‖⁻¹ univ := by
  have ha := (g.playback h.norm).good δ (h.atom hi)
  have hs := norm_pos_iff.mpr (D.s.len_pos (h.atom hi)).ne'
  exact (ha.space (inv_pos.mpr h.len_pos)
    (inv_anti₀ hs (D.s.norm_len_mono h.fits (h.depth (h.length hi)).le))).retime _
    h.performs.min h.performs.le (h.performs.runs_fits.le i hi)

lemma part_family (δ) : Play.Family (D.part r δ U) (Iio U.runs.n ×ˢ univ) := by
  have hz : ∀ i ∈ Iio U.runs.n, U.runs.dur i ≠ 0 := fun _ hi => (U.runs.dur_pos hi).ne'
  unfold part
  have ni : NearlyInternalOn (fun i => (U.get i).atom) (Iio U.runs.n) := by ni_hyper
  have f := (g.playback h.norm).family.reindex
    ((NearlyInternalOn.const δ).prod ni) (fun _ hi => h.atom hi)
  exact Play.family_inTime f
    ((U.runs.ni.mono Iio_subset_Iic_self).neg.div U.runs.niOn_dur hz)
    (U.runs.niOn_dur.inv hz)

lemma part_before (δ) (hi : i < U.runs.n) {t}
    (ht : t ∈ thicken p (Iic (U.runs.t i))) :
    (D.part r δ U i).Rest t (D.anchor r δ (U.get i).atom.src) := by
  obtain ⟨x, (hx : _ ≤ _), hd⟩ := ht
  apply Play.Rest.inTime
  apply (g.playback h.norm).before δ (h.atom hi)
  rw [← phase_expr, Timeline.phase, div_le_iff₀ (U.runs.dur_pos hi)]
  linarith [h.collar_le hi hd]

lemma part_after (δ) (hi : i < U.runs.n) {t}
    (ht : t ∈ thicken p (Ici (U.runs.t (i + 1)))) :
    (D.part r δ U i).Rest t (D.anchor r δ (U.get i).atom.dst) := by
  obtain ⟨x, (hx : _ ≤ _), hd⟩ := ht
  apply Play.Rest.inTime
  apply (g.playback h.norm).after δ (h.atom hi)
  rw [← phase_expr, Timeline.phase, le_div_iff₀ (U.runs.dur_pos hi)]
  rw [norm_sub_rev] at hd
  have := h.collar_le hi hd
  unfold Timeline.dur at *
  linarith

/-- Exact on collars: the trace condition identifies the two anchor maps. -/
lemma part_match (δ) : Play.Matches U.runs (D.part r δ U) p := by
  intro i hj t ht
  have hi : i < U.runs.n := (Hyper.lt_hsucc i).trans hj
  have ha := h.part_after g δ hi ⟨_, mem_Ici.mpr le_rfl, ht⟩
  have hb := h.part_before g δ hj ⟨_, mem_Iic.mpr le_rfl, ht⟩
  have e : (U.get i).atom.dst = (U.get (i + 1)).atom.src := by
    have hl := h.length hj
    have hw := h.trace
    transfer k [hw, hl]; exact hw.step hl
  rw [e] at ha
  exact (h.part_good g δ hi).same_rest (h.part_good g δ hj) ha hb

-- Collars usable for splicing have width p ≥ p * D.width (time budget).
lemma good (δ) :
    (D.replay r δ U).Good W ε (p * D.width) ‖D.s.len H‖⁻¹ univ := by
  have w := g.pulse.good
  have hp := mul_le_of_le_one_right h.performs.min.le w.time_le
  exact Play.good_splice (h.performs.mono (mul_pos h.performs.min w.time_pos) hp).runs_fits
    (fun _ hi => h.part_good g δ hi) (h.part_family g δ)
    (fun _ hj _ ht => h.part_match g δ _ hj _ (ht.trans_le hp))

lemma same (δ) (hi : i < U.runs.n) {t} (ht : t ∈ thicken p (U.runs.row i)) :
    (D.replay r δ U).Same (D.part r δ U i) t :=
  Play.splice_same h.performs.runs_fits (h.part_match g δ) hi ht

lemma replays : D.Replays W ε r U p H a b := by
  have hw := h.trace
  have hl := h.performs.pos
  refine ⟨h.good g, ?_, fun δ _ hi => h.same g δ (by rwa [h.performs.runs_n]), ?_, ?_⟩
  · rw [← univ_prod_univ, funext (h.twist g)]
    exact Play.family_conj ((h.good g 0).family_const _)
      (NearlyInternalOn.proper NearlyInternalOn.id.neg)
      (.const 1) (fun _ _ => norm_one)
  · intro δ t ht
    have e : (U.get 0).atom.src = a := by
      transfer i [hw, hl]; exact hw.src hl
    have hi := U.runs.pos
    rw [← h.performs.runs_start] at ht
    rw [← e]
    refine (h.same g δ hi (thicken_set_mono ?_ ht)).rest (h.part_before g δ hi ht)
    exact fun _ hx => U.runs.row_left_of_le hx
  · intro δ t ht
    let i := U.runs.last
    have hj : i + 1 = U.length := U.runs.last_add.trans h.performs.runs_n
    have e : (U.get i).atom.dst = b := by
      transfer k [hw, hj]; exact hw.dst hj
    rw [← h.performs.runs_stop] at ht
    rw [← e]
    refine (h.same g δ U.runs.last_lt (thicken_set_mono
      (fun _ hx => U.runs.row_right_of_ge hx) ht)).rest (h.part_after g δ U.runs.last_lt ?_)
    rw [U.runs.last_add]
    exact ht

lemma same_seg (δ) (hi : i < U.runs.n) {t} (ht : t ∈ thicken p (U.runs.seg i)) :
    (D.replay r δ U).Same (D.part r δ U i) t :=
  h.same g δ hi (thicken_set_mono U.runs.seg_row ht)

omit g [Play.Laws] in
lemma seg_exists {t} (ht : t ∈ thicken p (Icc 0 U.time)) :
    ∃ i, i < U.runs.n ∧ t ∈ thicken p (U.runs.seg i) :=
  ⟨_, U.runs.idx_lt t, U.runs.thicken_idx (by rwa [h.performs.runs_span])⟩

/-! ### Concatenating two schedules

Compatibility under concatenation: to recover either replay on its interval,
pick a covering segment, match both replays there to the local play; these are
identical up to time shift. (No need to identify the timeline selector as such.)
-/

lemma left (k : D.Can r V p H b c)
    (δ) {t} (ht : t ∈ thicken p (Icc 0 U.time)) :
    (D.replay r δ (U ++ V)).Same (D.replay r δ U) t := by
  obtain ⟨i, hi, hs⟩ := h.seg_exists ht
  have hl := h.length hi
  have hj : i < (U ++ V).runs.n := by
    rw [(h.append k).performs.runs_n]
    rw [Hyper.length_append]
    exact hl.trans_le le_self_add
  have e := h.performs.runs_left_t k.performs hl.le
  have f := h.performs.runs_left_t k.performs (Hyper.hsucc_le hl)
  have hs' : t ∈ thicken p ((U ++ V).runs.seg i) := by
    rw [Timeline.seg, e, f]; exact hs
  have a := (h.append k).same_seg g δ hj hs'
  have b := h.same_seg g δ hi hs
  rw [part, Timeline.dur, e, f, Hyper.get_append_inl hl] at a
  exact a.trans b.symm

omit h g [Play.Laws] in
private lemma shift_time {P Q : Play} {a b t s : 𝓡}
    (h : P.Same (Q.inTime (- (s + a) / b) b⁻¹) (s + t)) :
    (P.inTime s 1).Same (Q.inTime (-a / b) b⁻¹) t := by
  have e : -(s + a) / b + b⁻¹ * (s + t) = -a / b + b⁻¹ * t := by ring
  simpa only [Play.Same, Play.inTime, e, one_smul, one_mul] using h

lemma right (k : D.Can r V p H b c)
    (δ) {t} (ht : t ∈ thicken p (Icc 0 V.time)) :
    ((D.replay r δ (U ++ V)).inTime U.time 1).Same (D.replay r δ V) t := by
  obtain ⟨i, hi, hs⟩ := k.seg_exists ht
  have hl := k.length hi
  have hj : U.length + i < (U ++ V).runs.n := by
    rw [(h.append k).performs.runs_n]
    simpa using hl
  have e := h.performs.runs_right_t k.performs i
  have f := h.performs.runs_right_t k.performs (i + 1)
  rw [← add_assoc] at f
  have hs' : U.time + t ∈ thicken p ((U ++ V).runs.seg (U.length + i)) := by
    rw [Timeline.seg, e, f]
    obtain ⟨x, ⟨hx, hy⟩, hd⟩ := hs
    exact ⟨U.time + x, ⟨by simpa, by simpa⟩, by simpa⟩
  have a := (h.append k).same_seg g δ hj hs'
  rw [part, Timeline.dur, e, f, Hyper.get_append_inr, add_sub_add_left_eq_sub] at a
  exact (shift_time a).trans (k.same_seg g δ hi hs).symm

-- Compatibility between levels: the playback of a single traversal is
-- covariant, and running times are unchanged.
omit [Play.Laws] in
lemma prepend {l} (hl : D.s.fits (Hyper.length l)) (hoff : D.s.off l = 0) :
    D.replay r 0 (U.prependAll l) = (D.replay (r * D.s.size l.length) 0 U).pre
      (D.anchor r 0 l) (D.inv r 0 l) := by
  have e (i) (hi : i < U.runs.n) :
      D.part r 0 (U.prependAll l) i = (D.part (r * D.s.size l.length) 0 U i).pre
        (D.anchor r 0 l) (D.inv r 0 l) := by
    rw [part, (Hyper.get_prependAll _ (h.length hi)).2,
      g.aligned.play_prepend h.norm (h.atom hi) hl hoff, h.performs.runs_prependAll]
    rfl
  rw [replay, h.performs.runs_prependAll]
  apply Play.ext <;> funext t <;> simp only [replay, Play.splice, Timeline.glue] <;>
    rw [e _ (U.runs.idx_lt t)] <;> rfl

end Can

public lemma Law.replay (h : D.Law W ε) : D.ReplayLaw W ε where
  replays g := g.replays h
  twist g := g.twist h
  prepend g := g.prepend h
  left g k := g.left h k
  right g k := g.right h k

end Deck

/-! ## Track: accounting and cuts -/

namespace Track

variable [Scale] {c : Track} {W ε : ℝ} {i j : ℕ} {a b t : 𝓡}

def atTime (c : Track) (a t : 𝓡) := -a / c.β + c.β⁻¹ * t

/-- Cumulative through gate i, in the root coordinates
(as opposed to `deep i`, which would be played in the coordinates of that gate).
At the last gate this is exactly `whole`. -/
def upto (c : Track) (i : ℕ) :=
  (c.delay c.launch (c.D.replay (c.base i) 0 (c.L.deep i))).pre (c.anchor i) (c.inv i)

lemma delay_same {P Q : Play} (H : P.Same Q (atTime c a t)) :
    (c.delay a P).Same (c.delay a Q) t :=
  ⟨H.f, H.b, congrArg (c.β⁻¹ • ·) H.cmd⟩

lemma pre_same {P Q : Play} (H : P.Same Q t) (e v) :
    (P.pre e v).Same (Q.pre e v) t :=
  ⟨congrArg (· ∘ e) H.f, congrArg (v ∘ ·) H.b, H.cmd⟩

namespace Setup

variable (h : c.Setup W ε)
include h

lemma beta_pos : 0 < ‖c.β‖ := norm_pos_iff.mpr h.pos_β.ne'

omit h in
lemma affine (a t) : atTime c a t = c.β⁻¹ * (t - a) := by unfold atTime; ring

lemma near {t x : 𝓡} (ht : ‖t - x‖ < c.pause) :
    ‖c.β⁻¹ * (t - a) - c.β⁻¹ * (x - a)‖ < c.L.tick := by
  rw [← mul_sub, sub_sub_sub_cancel_right, norm_mul, norm_inv, inv_mul_lt_iff₀ h.beta_pos]
  exact ht

lemma before (ht : t ∈ thicken c.pause (Iic a)) :
    atTime c a t ∈ thicken c.L.tick (Iic 0) := by
  obtain ⟨_, hx, d⟩ := ht
  rw [affine]
  exact ⟨_, mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr h.pos_β).le
    (sub_nonpos.mpr hx), h.near d⟩

lemma after {u} (e : b = a + c.β * u) (ht : t ∈ thicken c.pause (Ici b)) :
    atTime c a t ∈ thicken c.L.tick (Ici u) := by
  obtain ⟨_, hx, d⟩ := ht
  rw [affine]
  refine ⟨_, ?_, h.near d⟩
  rw [mem_Ici, le_inv_mul_iff₀ h.pos_β, le_sub_iff_add_le', ← e]
  exact hx

lemma between {u} (e : b = a + c.β * u) (ht : t ∈ thicken c.pause (Icc a b)) :
    atTime c a t ∈ thicken c.L.tick (Icc 0 u) := by
  rw [affine]
  exact affine_thicken e h.pos_β le_rfl ht

lemma delay_good [Play.Laws] {P : Play} {r} (a)
    (g : P.Good W ε (c.L.tick * c.D.width) r univ) :
    (c.delay a P).Good W ε c.width r univ := by
  rw [width, pause, mul_assoc]
  exact g.retime _ h.beta_pos h.norm_β le_rfl

lemma anchor_end : c.anchor c.m = id := by
  rw [anchor, Nat.sub_self, Excursion.Loom.stem_zero]
  exact Deck.anchor_nil' h.frame.deck h.norm_r 0

lemma upto_end : c.upto c.m = c.whole := by
  have v : c.inv c.m = id := by
    have e (x) : c.inv c.m (c.anchor c.m x) = x :=
      Deck.inv_anchor h.norm_r 0 _ x
    rw [h.anchor_end] at e
    exact funext e
  rw [upto, h.anchor_end, v, base, Theater.base_last]
  rfl

omit h in
lemma start_zero : c.start 0 = c.launch := by
  rw [start, gate, date, Excursion.Loom.deep, add_sub_cancel_right]

omit h in
lemma start_end : c.gate i = c.start i + c.β * (c.L.short i).time := by
  rw [start, sub_add_cancel]

lemma gap {U : Excursion.Schedule Excursion.Spot} {p} (P : U.Performs p) (e : b = a + c.β * U.time) :
    a < b ∧ ‖b - a‖ = ‖c.β‖ := by
  rw [e, add_sub_cancel_left, norm_mul, P.norm, mul_one]
  exact ⟨lt_add_of_pos_right _ (mul_pos h.pos_β P.time_pos), rfl⟩

lemma gate_succ (hi : i < c.m) :
    c.gate (i + 1) = c.gate i + c.β * (c.L.join i).time := by
  rw [gate, h.frame.deep_time_succ hi, date, mul_add, ← add_assoc]; rfl

lemma launch (hi : i ≤ c.m) :
    c.launch < c.gate i ∧ ‖c.gate i - c.launch‖ = ‖c.β‖ :=
  h.gap (h.frame.can_deep h.norm_r hi).performs rfl

lemma start_gap (hi : i ≤ c.m) :
    c.start i < c.gate i ∧ ‖c.gate i - c.start i‖ = ‖c.β‖ :=
  h.gap (h.frame.can_short h.norm_r hi).performs start_end

lemma gate_gap (hi : i < j) (hj : j ≤ c.m) :
    c.gate i < c.gate j ∧ ‖c.gate j - c.gate i‖ = ‖c.β‖ := by
  have step {k} (hk : k < c.m) :=
    h.gap (h.frame.can_join h.norm_r hk).performs (h.gate_succ hk)
  induction j, hi using Nat.le_induction with
  | base => exact step hj
  | succ j hi ih =>
    obtain ⟨lt, e⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨lt', e'⟩ := step hj
    refine ⟨lt.trans lt', ?_⟩
    rw [← sub_add_sub_cancel _ (c.gate j),
      norm_add_of_nonneg (sub_nonneg.mpr lt'.le) (sub_nonneg.mpr lt.le), e', e, max_self]

lemma norm_base (i) : ‖c.base i‖ = 1 := h.frame.base_norm h.norm_r i

lemma anchor_step (hi : i < c.m) :
    c.anchor i = c.step i ∘ c.anchor (i + 1) ∧
    c.inv i = c.inv (i + 1) ∘ c.D.inv (c.base (i + 1)) 0 (c.L.stem 1) := by
  have h1 : c.m - (i + 1) ≤ c.m := Nat.sub_le ..
  have f := h.frame
  have m := f.fits_stem h1
  have n := f.fits_stem f.loom.passes
  unfold anchor inv
  rw [show c.m - i = c.m - (i + 1) + 1 by omega, Excursion.Loom.stem_add,
    f.deck.anchor_append h.pos_r.ne' m n (f.off_stem h1),
    f.deck.inv_append h.norm_r m n (f.off_stem h1), Excursion.Loom.length_stem]
  exact ⟨rfl, rfl⟩

omit h in
lemma rebase (Q : Play) (f u e v) :
    (c.delay a Q).pre (f ∘ e) (v ∘ u) = (c.delay a (Q.pre f u)).pre e v := rfl

-- Walking backwards from the end, identify the corresponding initial slice
-- of the whole play with `upto i`; what we use for the induction step is the
-- prefix identity (`deep_left`), which involves a base change from one gate's
-- frame of reference to the preceding one.
lemma same_upto (hi : i ≤ c.m)
    (ht : t ∈ thicken c.pause (Icc c.launch (c.gate i))) :
    c.whole.Same (c.upto i) t := by
  induction hi using Nat.decreasingInduction with
  | self => rw [h.upto_end]; exact .refl _ _
  | of_succ i hi ih =>
    have le := (h.gate_gap (Nat.lt_succ_self i) hi).1.le
    refine (ih (thicken_set_mono (Icc_subset_Icc_right le) ht)).trans ?_
    rw [upto, upto, (h.anchor_step hi).1, (h.anchor_step hi).2, rebase]
    have hs := pre_same (delay_same (h.frame.deep_left h.norm_r hi
      (h.between (b := c.gate i) rfl ht))) (c.anchor (i + 1)) (c.inv (i + 1))
    exact hs

lemma delay_join {P Q : Play} {d} (e : b = a + c.β * d)
    (H : (P.inTime d 1).Same Q (atTime c b t)) :
    (c.delay a P).Same (c.delay b Q) t := by
  have e : d + 1 * atTime c b t = atTime c a t := by
    rw [e, atTime, neg_add_rev, add_div, neg_div, mul_div_cancel_left₀ _ h.pos_β.ne']
    unfold atTime; ring
  simp only [Play.Same, Play.inTime, e, one_smul] at H
  exact ⟨H.1, H.2.1, congrArg (c.β⁻¹ • ·) H.2.2⟩

-- Similarly, on the complementary (join) interval we can read off exactly
-- the appropriately stationed, delayed, and anchored join playback.
lemma same_join (hi : i < c.m)
    (ht : t ∈ thicken c.pause (Icc (c.gate i) (c.gate (i + 1)))) :
    c.whole.Same ((c.join i).pre (c.anchor (i + 1)) (c.inv (i + 1))) t := by
  refine (h.same_upto hi (thicken_set_mono
    (Icc_subset_Icc_left (h.launch hi.le).1.le) ht)).trans ?_
  exact pre_same (h.delay_join rfl (h.frame.deep_right (h.norm_base (i + 1)) hi
    (h.between (h.gate_succ hi) ht))) _ _

lemma at_gate (hi : i ≤ c.m) (ht : ‖t - c.gate i‖ < c.pause) :
    c.whole.Rest t (c.anchor i) := by
  refine (h.same_upto hi ⟨_, right_mem_Icc.mpr (h.launch hi).1.le, ht⟩).rest ?_
  have hc : t ∈ thicken c.pause (Ici (c.gate i)) := ⟨_, mem_Ici.mpr le_rfl, ht⟩
  have hs := (h.frame.replays_deep (h.norm_base i) hi).after 0 (h.after rfl hc)
  rw [Deck.anchor_nil' h.frame.deck (h.norm_base i)] at hs
  exact (Play.Rest.inTime hs).pre _ _

lemma pair [Play.Laws] : c.PairLaws W ε := by
  have f := h.frame
  have g {i} := f.can_graft (i := i) (h.norm_base (i + 1))
  have j {i} := f.can_join (i := i) (h.norm_base (i + 1))
  have e (i) : c.gate i = c.start i + c.β * (c.L.graft i).time := by
    rw [Excursion.Loom.graft, Hyper.time_prependAll]
    exact start_end
  exact {
    long := fun hi => ((g hi).append (j hi)).performs
    long_gate := by
      intro i hi
      rw [h.gate_succ hi, e, Excursion.Loom.long, (g hi).performs.time_append' (j hi).performs,
        mul_add, add_assoc]
    pair_good := by
      intro i hi
      rw [← f.len_dcap]
      exact h.delay_good _ ((f.replay.replays ((g hi).append (j hi))).good 0)
    pair_left := by
      intro i t hi ht
      have hs := f.replay.left (g hi) (j hi) 0 (h.between (e i) ht)
      rw [Excursion.Loom.graft, f.replay.prepend (f.can_short (h.norm_base (i + 1)) hi.le)
        (f.fits_stem f.loom.passes) (f.off_stem f.loom.passes), Excursion.Loom.length_stem,
        Excursion.Loom.steps_one] at hs
      rw [short, (h.anchor_step hi).1, (h.anchor_step hi).2, rebase, base, f.base_eq _ hi]
      exact pre_same (delay_same hs) _ _
    pair_right := fun {i _} hi ht =>
      h.delay_join (e i) (f.replay.right (g hi) (j hi) 0 (h.between (h.gate_succ hi) ht))
  }

public lemma laws [Play.Laws] : c.Laws W ε := by
  have f := h.frame
  have d := f.replays_deep h.norm_r le_rfl
  have p := (f.can_deep h.norm_r le_rfl).performs
  have g := f.deck.pulse.good
  have hp := mul_pos h.beta_pos p.min
  have s {i : ℕ} := f.replays_short (h.norm_base i) (i := i)
  have j {i : ℕ} := f.replays_join (h.norm_base (i + 1)) (i := i)
  exact {
    toPairLaws := h.pair
    loom := f.laws
    pause_pos := hp
    pause_le := mul_le_of_le_one_right h.beta_pos.le p.le
    width_pos := mul_pos hp g.time_pos
    width_le := mul_le_of_le_one_right hp.le g.time_le
    start_zero := start_zero
    start_lt := fun hi => (h.start_gap hi).1
    norm_start := fun hi => (h.start_gap hi).2
    launch_lt := fun hi => (h.launch hi).1
    norm_launch := fun hi => (h.launch hi).2
    gate_lt := fun hi hj => (h.gate_gap hi hj).1
    norm_gate := fun hi hj => (h.gate_gap hi hj).2
    gate_succ := h.gate_succ
    base_m := Theater.base_last _ _
    base_pos := f.base_pos h.pos_r
    base_norm := h.norm_base
    base_step := fun hi => f.base_eq _ hi
    fits_steps := by
      intro k; induction k with
      | zero => rw [Excursion.Loom.steps_zero]; exact c.D.s.fits_zero
      | succ k ih => rw [Excursion.Loom.steps_succ]; exact ih.add f.fits_span
    norm_len := f.len_steps
    anchor_m := h.anchor_end
    anchor_step := fun hi => (h.anchor_step hi).1
    left := fun _ x => Deck.inv_anchor h.norm_r 0 _ x
    right := fun _ x => Deck.anchor_inv h.norm_r 0 _ x
    exterior := fun i _ hx => f.deck.anchor_fixes h.norm_r 0 (f.fits_stem (Nat.sub_le _ i)) hx
    whole := by
      rw [turns, Nat.sub_zero, ← f.len_cap]
      exact h.delay_good _ (d.good 0)
    before := by
      intro t ht; rw [anchor, Nat.sub_zero]
      exact Play.Rest.inTime (d.before 0 (h.before ht))
    after := by
      intro t ht; rw [← Deck.anchor_nil' f.deck h.norm_r 0]
      exact Play.Rest.inTime (d.after 0 (h.after rfl ht))
    at_gate := fun hi _ ht => h.at_gate hi ht
    short := by
      intro i hi; rw [← f.len_dcap]
      exact h.delay_good _ ((s hi).good 0)
    short_before := by
      intro i t hi ht; rw [← Deck.anchor_nil' f.deck (h.norm_base i) 0]
      exact Play.Rest.inTime ((s hi).before 0 (h.before ht))
    short_after := by
      intro i t hi ht; rw [← Deck.anchor_nil' f.deck (h.norm_base i) 0]
      exact Play.Rest.inTime ((s hi).after 0 (h.after start_end ht))
    join := by
      intro i hi; rw [← f.len_dcap]
      exact h.delay_good _ ((j hi).good 0)
    join_before := fun hi ht => Play.Rest.inTime ((j hi).before 0 (h.before ht))
    join_after := by
      intro i t hi ht; rw [← Deck.anchor_nil' f.deck (h.norm_base (i + 1)) 0]
      exact Play.Rest.inTime ((j hi).after 0 (h.after (h.gate_succ hi) ht))
    same_short := by
      intro t ht; rw [short, start_zero]
      have hs := h.same_upto (Nat.zero_le _) ht
      rw [upto, Excursion.Loom.deep] at hs
      exact hs
    same_join := h.same_join
  }

end Setup
end Track

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
