module

public import OAI.NumberTheory.Langlands.EN.UltraAPI
import OAI.NumberTheory.Langlands.EN.GeoBuild
import OAI.NumberTheory.Langlands.EN.GeoBasic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import OAI.NumberTheory.Langlands.EN.UltraProof.GeoOps
import OAI.NumberTheory.Langlands.LabLens.Cursor
import OAI.NumberTheory.Langlands.EN.Emit
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Recovery of relaxed height

For lower semicontinuous functions on a family of spaces, take their lower
ultralimit on the metric ultralimit: at each point, take the infimum of the
ultralimits of values on representing sequences. The infimum is attained,
and this new function is lower semicontinuous.

This does not need countable incompleteness of the ultrafilter.
At each index we choose a point meeting as many as possible of a nested
sequence of distance/value bounds; if arbitrarily deep bounds can be met,
all can simultaneously be met by lower semicontinuity.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.UltraProof

open _root_.Filter
open scoped NNReal Topology

public lemma tendsto_limit {I : Type} (u : Ultrafilter I) (f : I → EReal) :
    Tendsto f (u : Filter I) (𝓝 (limUnder (u : Filter I) f)) :=
  tendsto_nhds_limUnder ⟨_, (u.map f).le_nhds_lim⟩

lemma nested {Y : Type} [Nonempty Y] (p : ℕ → Y → Prop)
    (h : ∀ {m n}, m ≤ n → ∀ y, p n y → p m y)
    (complete : (∀ n, ∃ y, p n y) → ∃ y, ∀ n, p n y) :
    ∃ y, ∀ n, (∃ z, p n z) → p n y := by
  classical
  by_cases h' : ∀ n, ∃ y, p n y
  · obtain ⟨y, hy⟩ := complete h'
    exact ⟨y, fun n _ => hy n⟩
  have e := not_forall.mp h'
  generalize hm : Nat.find e = m
  have cut (n) (hn : ∃ z, p n z) : n < m := by
    by_contra! hh
    obtain ⟨z, hz⟩ := hn
    exact Nat.find_spec e ⟨z, h (by rwa [hm]) z hz⟩
  cases m with
  | zero => exact ⟨Classical.ofNonempty, fun n hn => ((Nat.not_lt_zero _) (cut n hn)).elim⟩
  | succ k =>
    obtain ⟨y, hy⟩ := not_not.mp (Nat.find_min e (show k < _ by omega))
    exact ⟨y, fun n hn => h (Nat.lt_succ_iff.mp (cut n hn)) y hy⟩


variable {I : Type} {u : Ultrafilter I} {s : I → ℝ≥0}
  {Xs : I → Type} [∀ i, PseudoMetricSpace (Xs i)] [∀ i, Zero (Xs i)]
  {X : Type} [MetricSpace X] [Zero X]
  (L : XUL u s Xs X) (fs : (i : I) → Xs i → EReal)

def relaxed (x : X) :=
  ⨅ xs, ⨅ (_ : L.Rep xs x), limUnder (u : Filter I) (fun i => fs i (xs i))

lemma relaxed_le {xs x} (hx : L.Rep xs x) :
    relaxed L fs x ≤ limUnder (u : Filter I) (fun i => fs i (xs i)) :=
  iInf₂_le xs hx

variable (hs : ∀ i, (0 : ℝ) < s i) (hf : ∀ i, LowerSemicontinuous (fs i))
include hs hf

lemma attainable (x : X) (b : EReal)
    (h : ∀ ε > 0, ∀ c > b, ∃ y, dist y x < ε ∧ relaxed L fs y < c) :
    ∃ xs, L.Rep xs x ∧ limUnder (u : Filter I) (fun i => fs i (xs i)) ≤ b := by
  obtain ⟨xs, hx⟩ := L.exists_rep x
  rcases eq_or_ne b ⊤ with rfl | hb
  · exact ⟨xs, hx, le_top⟩
  obtain ⟨δ, hδ, hδ', hδt⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨c, hc, hc', hct⟩ := exists_seq_strictAnti_tendsto' (lt_top_iff_ne_top.mpr hb)
  let p (i : I) (n : ℕ) (y : Xs i) := s i * dist y (xs i) ≤ δ n ∧ fs i y ≤ c n
  have pick (i : I) : ∃ y, ∀ n, (∃ z, p i n z) → p i n y := by
    let : Nonempty (Xs i) := ⟨xs i⟩
    refine nested (p i) (fun hmn _ h' =>
      ⟨h'.1.trans (hδ.antitone hmn), h'.2.trans (hc.antitone hmn)⟩) ?_
    refine fun hp => ⟨xs i, fun n => ⟨by rw [dist_self, mul_zero]; exact (hδ' n).le, ?_⟩⟩
    by_contra! hh
    obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp (hf i (xs i) _ hh)
    obtain ⟨m, hm, hm'⟩ := ((eventually_ge_atTop n).and
      (hδt.eventually (gt_mem_nhds (mul_pos (hs i) hε)))).exists
    obtain ⟨y, hy, hy'⟩ := hp m
    have hxy : dist y (xs i) < ε :=
      (mul_lt_mul_iff_right₀ (hs i)).mp (hy.trans_lt hm')
    exact (hy'.trans (hc.antitone hm)).not_gt (he hxy)
  choose ys hy using pick
  have hp (n) : ∀ᶠ i in (u : Filter I), p i n (ys i) := by
    obtain ⟨z, hz, hz'⟩ := h _ (hδ' n) _ (hc' n).1
    obtain ⟨zs, hz'⟩ := iInf_lt_iff.mp hz'
    obtain ⟨hrep, hz'⟩ := iInf_lt_iff.mp hz'
    filter_upwards [(hrep.dist hx).eventually (ge_mem_nhds hz),
      (tendsto_limit u _).eventually (ge_mem_nhds hz')] with i hi hi'
    exact hy i n ⟨_, hi, hi'⟩
  refine ⟨ys, hx.rep_iff.mpr ?_, ?_⟩
  · refine tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun i =>
      ha.trans_le (mul_nonneg (hs i).le dist_nonneg), fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := (hδt.eventually (gt_mem_nhds hε)).exists
    exact (hp n).mono fun _ hi => hi.1.trans_lt hn
  · exact ge_of_tendsto hct (Eventually.of_forall fun n =>
      le_of_tendsto (tendsto_limit u _) ((hp n).mono fun _ hi => hi.2))


lemma recover (x : X) :
    ∃ xs, L.Rep xs x ∧ Tendsto (fun i => fs i (xs i)) (u : Filter I) (𝓝 (relaxed L fs x)) := by
  obtain ⟨xs, hx, hx'⟩ := attainable L fs hs hf x (relaxed L fs x)
    (fun _ hε _ hc => ⟨x, by simpa only [dist_self] using hε, hc⟩)
  refine ⟨xs, hx, ?_⟩
  rw [← le_antisymm hx' (relaxed_le L fs hx)]
  exact tendsto_limit ..

lemma lsc_relaxed : LowerSemicontinuous (relaxed L fs) := by
  intro x b hb
  apply Metric.eventually_nhds_iff.mpr
  change ∃ ε > 0, ∀ ⦃y⦄, dist y x < ε → b < relaxed L fs y
  by_contra! h
  obtain ⟨xs, hx, hx'⟩ := attainable L fs hs hf x b (by
    intro ε hε c hc
    obtain ⟨y, hy, hy'⟩ := h ε hε
    exact ⟨y, hy, hy'.trans_lt hc⟩)
  exact ((relaxed_le L fs hx).trans hx').not_gt hb

end OAI.NumberTheory.Langlands.EN.UltraProof

/-!
# Existence of world ultralimits

With limiting weights and bounded (normalized) rate, the generic and local
geometry ultralimits assemble to a world by the lower-relaxed rule for height.
We also get lower semicontinuity of height.
-/

namespace OAI.NumberTheory.Langlands.EN.UltraProof

open Lab _root_.Filter
open scoped Topology

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K} {s : ULScale I} {V : Type}
  {Ws : (i : I) → World (F.K i) V} {W : World K V}

lemma solar_rate {G H : Geo K} (R : Solar G H) (A) : rate H A = rate G A := by
  have h₀ := R.norm (0 : State G A)
  rw [dist_self, dist_eq_zero] at h₀
  rw [rate_eq, rate_eq, ← R.norm (anchor G A 1), anchor, anchor, R.map_warm, h₀]

def heights (Ws : (i : I) → World (F.K i) V) (s : ULScale I)
    {A} (a : E.Cursor A) (i) (x : State (Ws i).gen (a.seq i)) :=
  (Ws i).height x / (s.H i : EReal)

lemma lsc [∀ i, WorldLaw (Ws i)] {A} (a : E.Cursor A) (i) :
    LowerSemicontinuous (heights Ws s a i) := by
  intro x b hb
  have e (y) : heights Ws s a i y > b ↔ (Ws i).height y > b * (s.H i : EReal) :=
    EReal.lt_div_iff (EReal.coe_pos.mpr (s.H_pos i)) (EReal.coe_ne_top _)
  exact (WorldLaw.height_lsc _ x _ ((e x).mp hb)).mono fun y => (e y).mpr


public theorem exists_world [∀ i, WorldLaw (Ws i)] (wt : V → ℝ)
    (h : RateBound E s (fun i => (Ws i).gen))
    (hw : ∀ v, Tendsto (fun i => (Ws i).wt v) F.U.f (𝓝 (wt v))) :
    ∃ W, Nonempty (WorldUL E s Ws W) ∧ W.wt = wt := by
  obtain ⟨G, L⟩ := h.exists_geo
  obtain ⟨L⟩ := L
  have hloc v : RateBound E s (fun i => (Ws i).loc v) := by
    intro A
    obtain ⟨c, hc⟩ := h A
    refine ⟨c, hc.mono fun i hi => ?_⟩
    rwa [solar_rate ((Ws i).sun v)]
  choose H hM using fun v => (hloc v).exists_geo
  let M v := (hM v).some
  choose R hR using fun v => exists_solar L (M v) (fun i => (Ws i).sun v)
  let W : World K V := {
    gen := G
    loc := H
    sun := R
    wt := wt
    height {A} := relaxed (L.space (E.base A)) (heights Ws s (E.base A))
  }
  refine ⟨W, ⟨{
    gen := L, loc := M, sun := hR, wt := hw
    height_le := ?_, recoverAt := ?_
  }⟩, rfl⟩
  · rintro A ⟨_, rfl⟩ xs x hx
    exact relaxed_le _ (heights Ws s (E.base A)) hx
  · rintro A ⟨_, rfl⟩ x
    exact recover (L.space (E.base A)) _ s.distFactor_pos (lsc _) x


public lemma height_lsc (L : WorldUL E s Ws W) [∀ i, WorldLaw (Ws i)] (A) :
    LowerSemicontinuous (fun x : State W.gen A => W.height x) := by
  let a := E.base A
  have e : (fun x : State W.gen A => W.height x) =
      relaxed (L.gen.space a) (heights Ws s a) := by
    funext x
    apply le_antisymm
    · obtain ⟨xs, hx, ht⟩ := recover (L.gen.space a) _ s.distFactor_pos (lsc a) x
      rw [← ht.limUnder_eq]
      exact L.height_le hx
    · obtain ⟨xs, hx, ht⟩ := L.recoverAt a x
      rw [← ht.limUnder_eq]
      exact relaxed_le _ (heights Ws s a) hx
  rw [e]
  exact lsc_relaxed _ _ s.distFactor_pos (lsc a)

end OAI.NumberTheory.Langlands.EN.UltraProof

/-!
# Algebraic axioms for ultralimit height

Upper estimates use recovery sequences of the arguments. For the reverse of
tensor additivity we need split-cost: take a recovery sequence for the output
and split it to get (not necessarily recovering) sequences for the factors.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN.UltraProof

open Lab _root_.Filter
open scoped Topology

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K} {s : ULScale I} {V : Type}
  {Ws : (i : I) → World (F.K i) V} {W : World K V}

/-- Scaled value convergence with limit not bottom. -/
structure Fee (F : LabelFamily I) (s : ULScale I) (ys : I → EReal) (y : EReal) : Prop where
  tendsto : Tendsto (fun i => ys i / (s.H i : EReal)) F.U.f (𝓝 y)
  ne_bot : y ≠ ⊥

lemma scale_pos (s : ULScale I) (i) : (0 : EReal) < (s.H i : EReal) :=
  EReal.coe_pos.mpr (s.H_pos i)

namespace Fee

variable {ys zs : I → EReal} {y z : EReal}

lemma add (hy : Fee F s ys y) (hz : Fee F s zs z) :
    Fee F s (fun i => ys i + zs i) (y + z) where
  tendsto := by
    have h := EReal.continuousAt_add (p := (y,z)) (.inr hz.ne_bot) (.inl hy.ne_bot)
    exact (h.tendsto.comp (hy.tendsto.prodMk_nhds hz.tendsto)).congr fun _ =>
      (EReal.add_div_of_nonneg_right (scale_pos ..).le).symm
  ne_bot := EReal.add_ne_bot_iff.mpr ⟨hy.ne_bot, hz.ne_bot⟩

lemma coe {ts : I → ℝ} {t} (ht : Tendsto (fun i => ts i / s.H i) F.U.f (𝓝 t)) :
    Fee F s (fun i => (ts i : EReal)) (t : EReal) :=
  ⟨EReal.tendsto_coe.mpr ht, EReal.coe_ne_bot _⟩


lemma sub_real (hy : Fee F s ys y) {ts : I → ℝ} {t}
    (ht : Tendsto (fun i => ts i / s.H i) F.U.f (𝓝 t)) :
    Fee F s (fun i => ys i - (ts i : EReal)) (y - (t : EReal)) := by
  have h := hy.add (coe (ts := fun i => -ts i) (by simp only [neg_div]; exact ht.neg))
  simpa only [EReal.coe_neg] using! h

lemma mul (hy : Fee F s ys y) {t : ℝ} (ht : 0 ≤ t) :
    Fee F s (fun i => (t : EReal) * ys i) ((t : EReal) * y) where
  tendsto := (EReal.Tendsto.const_mul hy.tendsto (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))).congr fun _ => EReal.mul_div ..
  ne_bot := (EReal.mul_ne_bot ..).mpr
    ⟨.inl (EReal.coe_ne_bot _), .inr hy.ne_bot, .inl (EReal.coe_ne_top _),
      .inl (EReal.coe_nonneg.mpr ht)⟩

lemma congr (hy : Fee F s ys y) (h : ∀ᶠ i in F.U.f, ys i = zs i) :
    Fee F s zs y :=
  ⟨hy.tendsto.congr' (h.mono fun i hi => by rw [hi]), hy.ne_bot⟩

lemma le (hy : Fee F s ys y) (hz : Fee F s zs z) (h : ∀ᶠ i in F.U.f, ys i ≤ zs i) :
    y ≤ z :=
  le_of_tendsto_of_tendsto hy.tendsto hz.tendsto <|
    h.mono fun i => EReal.div_le_div_right_of_nonneg (scale_pos s i).le

end Fee

variable (L : WorldUL E s Ws W) {A B : Lab K} {a : E.Cursor A}

lemma le_fee {xs x} (hx : L.gen.RepAt a xs x) {y}
    (hy : Fee F s (fun i => (Ws i).height (xs i)) y) : W.height x ≤ y :=
  (L.height_le hx).trans_eq hy.tendsto.limUnder_eq

variable [∀ i, WorldLaw (Ws i)]
include L

lemma height_nonneg (x : State W.gen A) : 0 ≤ W.height x := by
  obtain ⟨_, _, h⟩ := L.recover x
  exact ge_of_tendsto h (Eventually.of_forall fun i =>
    EReal.div_nonneg (WorldLaw.height_nonneg _) (scale_pos _ i).le)

lemma height_zero (A) : W.height (0 : State W.gen A) = 0 := by
  refine le_antisymm (le_fee L (L.gen.zero A) ⟨?_, by simp⟩) (height_nonneg L _)
  exact tendsto_const_nhds.congr fun _ => by rw [WorldLaw.height_zero, EReal.zero_div]

lemma exists_fee {xs x} (hx : L.gen.RepAt a xs x) :
    ∃ y, Fee F s (fun i => (Ws i).height (xs i)) y :=
  ⟨_, tendsto_limit _ _, ne_bot_of_le_ne_bot (by simp)
    ((height_nonneg L _).trans (L.height_le hx))⟩

lemma recover_fee (a : E.Cursor A) (x) :
    ∃ xs, L.gen.RepAt a xs x ∧ Fee F s (fun i => (Ws i).height (xs i)) (W.height x) :=
  let ⟨xs, hx, ht⟩ := L.recoverAt a x
  ⟨xs, hx, ht, ne_bot_of_le_ne_bot (by simp) (height_nonneg L x)⟩


private lemma height_push_le (e : Gate A B) (x) :
    W.height (push e x) ≤ W.height x := by
  obtain ⟨es, he⟩ := (E.base _).exists_map (E.base _) e.toMap
  obtain ⟨xs, hx, h⟩ := recover_fee L (E.base _) x
  refine le_fee L (hx.pushIfAt _ e es he) (h.congr ?_)
  filter_upwards [he.eventually_gate] with i hi
  obtain ⟨_, hi⟩ := hi
  rw [hi, pushIf_gate, WorldLaw.height_push]

lemma height_push (e : Gate A B) (x) :
    W.height (push e x) = W.height x :=
  le_antisymm (height_push_le L e x)
    (by simpa only [push_symm_push] using height_push_le L e.symm (push e x))

private lemma height_warm_le (x : State W.gen A) (t) :
    W.height (warm x t) ≤ W.height x := by
  obtain ⟨_, hx, h⟩ := recover_fee L (E.base _) x
  exact le_fee L (hx.warm (s.tendsto_T t))
    (h.congr (Eventually.of_forall fun _ => (WorldLaw.height_warm ..).symm))

lemma height_warm (x : State W.gen A) (t) :
    W.height (warm x t) = W.height x :=
  le_antisymm (height_warm_le L x t)
    (by simpa only [warm_neg] using height_warm_le L (warm x t) (-t))

private lemma height_dilate_le (x : State W.gen A) {t : ℝ} (ht : 0 < t) :
    W.height (dilate t x) ≤ (t : EReal) * W.height x := by
  obtain ⟨_, hx, h⟩ := recover_fee L (E.base _) x
  exact le_fee L (rep_dilate hx t)
    ((h.mul ht.le).congr (Eventually.of_forall fun _ => (WorldLaw.height_hom _ ht).symm))

lemma height_hom (x : State W.gen A) {t : ℝ} (ht : 0 < t) :
    W.height (dilate t x) = (t : EReal) * W.height x := by
  let := cone L.gen
  apply le_antisymm (height_dilate_le L x ht)
  have hi := inv_pos.mpr ht
  have h := height_dilate_le L (dilate t x) hi
  rw [dilate_dilate _ hi.le ht.le, inv_mul_cancel₀ ht.ne', one_dilate] at h
  have h' := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr ht.le)
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ht.ne', EReal.coe_one, one_mul] at h'

omit L in
private lemma split_height {W : World K V} [SplitCost W] (x : State W.gen (A.prod B)) :
    W.height (splitProj x) ≤ W.height x := by
  simpa only [World.localCost, baseCost, Finset.sum_empty, EReal.coe_zero, sub_zero] using
    SplitCost.le ∅ (fun _ => 0) (fun _ => isSplit_zero ..) x


lemma height_tens [∀ i, SplitCost (Ws i)] (x : State W.gen A) (y : State W.gen B) :
    W.height (x ⊗ₑ y) = W.height x + W.height y := by
  apply le_antisymm
  · obtain ⟨_, hx, hx'⟩ := recover_fee L (E.base _) x
    obtain ⟨_, hy, hy'⟩ := recover_fee L (E.base _) y
    exact le_fee L (hx.tens hy)
      ((hx'.add hy').congr (Eventually.of_forall fun _ => (WorldLaw.height_tens ..).symm))
  · obtain ⟨zs, hz, hz'⟩ := recover_fee L ((E.base _).prod (E.base _)) (x ⊗ₑ y)
    obtain ⟨hx, hy⟩ := rep_split _ _ hz
    rw [split_tens] at hx hy
    obtain ⟨_, hx'⟩ := exists_fee L hx
    obtain ⟨_, hy'⟩ := exists_fee L hy
    refine (add_le_add (le_fee L hx hx') (le_fee L hy hy')).trans
      ((hx'.add hy').le hz' (Eventually.of_forall fun i => ?_))
    rw [← WorldLaw.height_tens]
    exact split_height (zs i)

end OAI.NumberTheory.Langlands.EN.UltraProof
