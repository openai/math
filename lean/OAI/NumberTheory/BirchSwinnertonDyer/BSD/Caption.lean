module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Solid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Effects
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Clip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas.AtlasMore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# From comparison at larger width to metric comparison

Given the solid-under-levels formula (`Caption`) for the local points,
reduce a `Relay` comparison to exact comparison upstairs.
Then prove the required formulas and criteria for bodies linked to the atlas;
see `Link.panel`. This discharges the `Panel` hypothesis in `Displays`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H2.Atlas
open _root_.CategoryTheory CategoryTheory SharedCat H.Restrict P2 OrderDual

variable {L : Type*} [Category* L] [Preadditive L] {V : Type} {wt : V → ℝ}
variable {A : Atlas.{0} L wt} {B : ∀ X, Body (A.Emit X) wt}
variable {X Y : L} {v : V} {D : ℝ}

lemma Rate.bdd {f : Score (A.Emit X)} {C : ℝ} (hf : A.Rate f C) : f.Bounded :=
  ⟨0, 1, hf.nonneg, hf.le⟩

private lemma trace_eq {f : Score (A.Emit X)} {g : Score (A.Emit Y)}
    (hf : ∃ C, A.Rate f C) (hg : ∃ C, A.Rate g C)
    (e : ∀ s, 0 ≤ s → size (f.strict s) = size (g.strict s)) :
    f.trace = g.trace := by
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, hg⟩ := hg
  rw [Score.trace_layer hf.bdd.l1, Score.trace_layer hg.bdd.l1]
  congr 1
  ext t
  rcases le_or_gt t 0 with ht | ht
  · rw [_root_.ite_eq_left ht, _root_.ite_eq_left ht, Score.level_top_of_le hf.nonneg ht,
      Score.level_top_of_le hg.nonneg ht, sub_self, sub_self]
  · rw [_root_.ite_eq_right ht.not_ge, _root_.ite_eq_right ht.not_ge, sub_zero, sub_zero]
    refine tendsto_nhds_unique_of_eventuallyEq
      ((continuous_size.tendsto _).comp (f.tendsto_strict_left t))
      ((continuous_size.tendsto _).comp (g.tendsto_strict_left t)) ?_
    exact (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ht)).mono fun _ hs => e _ hs.le

private lemma size_reduce' (hd : 0 ≤ D) (x : A.Emit X) :
    size (A.reduce v D x) = D * size x := by
  rw [reduce, size_toDual, ← A.red_top v hd X,
    A.size_red v hd, A.size_red v hd, ← mul_sub, ← size_dual x]

lemma travel_mono (a : X ⟶ Y) : Monotone (A.travel v D a) :=
  fun _ _ h => Subobject.pull_mono _ h

lemma travel_le_iff (a : X ⟶ Y) (x : A.LocalEmit v D X) (y : A.LocalEmit v D Y) :
    A.travel v D a y ≤ x ↔ y ≤ toDual ((A.loc v D).push a x.ofDual) :=
  Subobject.push_le_iff_le_pull.symm

private lemma loss_mono (a : X ⟶ Y) :
    Monotone fun y => size y - size (A.travel v D a y) := by
  intro y z h
  have : dist (A.travel v D a z) (A.travel v D a y) ≤ dist z y :=
    dist_pull_le _ z.ofDual y.ofDual
  rw [dist_eq_size_sub h, dist_eq_size_sub (travel_mono a h)] at this
  linarith only [this]

/-- Local point displays a score. -/
structure Caption (f : Score (A.Emit X)) (D : ℝ) (x : (B X).L v) : Prop where
  solid : Solid D (fun s => (B X).red v D (f.strict s)) x
  value : vol x = D * f.trace

namespace Link

variable (l : A.Link B) {a : X ⟶ Y}

lemma carries {f : Score (A.Emit X)} {g : Score (A.Emit Y)}
    (h : A.Over a f g) (hd : 0 ≤ D)
    {x : A.LocalEmit v D X} {y : A.LocalEmit v D Y}
    (hx : Caption f D (l.loc v hd x)) (hy : Caption g D (l.loc v hd y)) :
    A.travel v D a y ≤ x := by
  rw [travel_le_iff, ← l.loc_le v hd, hy.solid.le_iff]
  intro s hs
  have hsd : D * s ∈ Set.Icc 0 D :=
    ⟨mul_nonneg hd hs.1, mul_le_of_le_one_right hd hs.2⟩
  obtain ⟨z, hz⟩ := l.onto v hd
    ⟨le_inf (hy.solid.nonneg s) (le_shift_self hsd.1 _),
     (hy.solid.under s hs).trans hy.solid.mem.2⟩
  rw [← hz, l.loc_le, ← travel_le_iff, ← l.loc_le v hd]
  refine le_trans (le_inf ?_ ?_) (hx.solid.under s hs)
  · rw [← l.loc_reduce v hd, l.loc_le]
    apply le_trans (b := A.travel v D a (A.reduce v D (g.strict s)))
    · refine travel_mono _ ((l.loc_le v hd).mp ?_)
      rw [l.loc_reduce, hz]
      exact inf_le_left
    · exact A.red_pull v hd a (h.carries s hs.1)
  · exact l.scalar v hd a hsd (hz.le.trans inf_le_right)

lemma le_carrier {f : Score (A.Emit Y)} {c : A.Emit Y} (hc : f.strict 0 ≤ c)
    (hd : 0 ≤ D) {y : A.LocalEmit v D Y}
    (hy : Caption f D (l.loc v hd y)) : y ≤ A.reduce v D c := by
  have h := hy.solid.over 0 (Set.left_mem_Icc.mpr zero_le_one)
  rw [mul_zero, shift_zero, sup_eq_left.mpr (hy.solid.nonneg 0),
    ← l.loc_reduce v hd, l.loc_le] at h
  exact h.trans (A.red_mono v hd hc)

private lemma dist_common {M η : ℝ} {x y z : (B X).L v}
    (hm : 0 ≤ M) (hd : 0 ≤ D) (hn : 0 ≤ η)
    (hx : x ≤ shift D 0) (hy : y ≤ shift D 0)
    (hz : 0 ≤ z) (hzx : z ≤ x) (hzy : z ≤ y)
    (e : vol x = vol y) (loss : 4 * (vol x - vol z) ≤ M * D * η ^ 2) :
    dist x y ≤ √M * D * η := by
  have hz' := monotone_shift D hz
  have h1 := dist_sq_le_vol hzx (hx.trans hz')
  have h2 := dist_sq_le_vol hzy (hy.trans hz')
  rw [← e] at h2
  apply le_trans (dist_triangle x z y)
  rw [dist_comm x]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hm]
  linarith only [h1, h2, sq_nonneg (dist z x - dist z y), mul_le_mul_of_nonneg_left loss hd]

include l in
theorem dist_le {f g : Score (A.Emit X)} {f' g' : Score (A.Emit Y)}
    {c : A.Emit Y} {η : ℝ}
    (h : A.Relay v D η a f g f' g' c)
    {x y : (B X).L v} {x' y' : (B Y).L v}
    (hx : Caption f D x) (hy : Caption g D y)
    (hx' : Caption f' D x') (hy' : Caption g' D y')
    (hxy : x' ≤ y') :
    dist x y ≤ √(size (⊤ : A.Emit X)) * D * η := by
  have hd := h.dur.le
  obtain ⟨p,rfl⟩ := l.onto v hd hx.solid.mem
  obtain ⟨q,rfl⟩ := l.onto v hd hy.solid.mem
  obtain ⟨r,rfl⟩ := l.onto v hd hx'.solid.mem
  obtain ⟨s,rfl⟩ := l.onto v hd hy'.solid.mem
  refine dist_common h.pos.le hd h.nn hx.solid.mem.2 hy.solid.mem.2
    (l.loc_mem v hd (A.travel v D a r)).1 ?_ ?_ ?_ ?_
  · exact (l.loc_le v hd).mpr (l.carries h.left hd hx hx')
  · exact (l.loc_le v hd).mpr <|
      (travel_mono a ((l.loc_le v hd).mp hxy)).trans (l.carries h.right hd hy hy')
  · rw [hx.value, hy.value, trace_eq h.left.small h.left.large h.left.equal,
      trace_eq h.left.large h.right.large h.equal,
      trace_eq h.right.small h.right.large h.right.equal]
  · rw [hx.value, trace_eq h.left.small h.left.large h.left.equal, ← hx'.value,
      l.vol_loc, l.vol_loc]
    refine le_trans (mul_le_mul_of_nonneg_left
      (loss_mono a (l.le_carrier h.carrier hd hx')) (by norm_num)) ?_
    beta_reduce
    rw [size_reduce' hd]
    exact h.deficit

end Link
end BSD.H2.Atlas

namespace BSD.H.Restrict.Body
open H2 CAT SharedCat P2 Set

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {V : Type} {wt : V → ℝ} (A : Body X wt)

private lemma clipχ {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : X) :
    A.χ x ⊓ shift t 0 = scale t (A.χ x) := by
  rcases ht with ⟨ht, ht1⟩
  apply A.score_injective
  rw [A.score_inf, A.score_const, A.score_scale, A.score_χ]
  ext a
  rw [Score.level_inf, Score.level_ind, Score.level_const, Score.scale_ind_level ht]
  split_ifs <;> simp <;> linarith

/-- A score is solid under its levels. -/
lemma solid_point {f : Score X} (hn : 0 ≤ f) (hu : f ≤ Score.const 1) :
    Solid 1 (fun s => A.χ (f.strict s)) (A.point f) := by
  have e := A.score_point (Score.Bounded.l2 ⟨0, 1, hn, hu⟩)
  refine ⟨zero_le_one, fun _ _ h => A.χ_le.mpr (f.antitone_strict h),
    fun s => (A.χ_ind _).nonneg, ⟨A.score_nonneg.mp (by rwa [e]),
    A.score_le_const.mp (by rwa [e])⟩, fun s hs => ?_, fun s hs => ?_⟩
  · rw [one_mul, clipχ A hs, ← A.score_le, A.score_scale, A.score_χ, e,
      Score.scale_ind_le_iff hs.1]
    exact ⟨hn, f.strict_le_level _⟩
  · rw [one_mul, ← A.score_le, A.score_sup, A.score_χ, A.score_const, e]
    intro a
    rw [Score.level_sup, Score.level_ind, Score.level_const]
    by_cases has : a ≤ s
    · simp [has]
    have ha : 0 < a := hs.1.trans_lt (not_le.mp has)
    rw [_root_.ite_eq_right has, _root_.ite_eq_right ha.not_ge, sup_bot_eq]
    by_cases ha1 : a ≤ 1
    · rw [_root_.ite_eq_left ha1]
      exact f.level_le_strict (not_le.mp has)
    · rw [Score.level_bot_of_lt hu (not_le.mp ha1)]
      exact bot_le

lemma cheap_of_levels {f : Score X} (hn : 0 ≤ f) (hu : f ≤ Score.const 1)
    {C : ℝ} (hs : ∀ s ∈ Icc (0:ℝ) 1, A.cost (f.strict s) ≤ ↑(size (f.strict s) * C)) :
    A.Cheap f C := by
  rw [Cheap, ← A.vol_point (Score.Bounded.l2 ⟨0, 1, hn, hu⟩)]
  exact (A.solid_point hn hu).cost_le (fun _ _ ht => clipχ A ht _) A.ar.isExpense
    (fun s h => by rw [A.χ_vol]; exact hs s h)

/-- Padding reduction by free prefix. -/
lemma pad_red (v : V) {d D : ℝ} (hd : 0 ≤ d) (h : d ≤ D) (x : X) :
    A.red v D x ⊔ shift d 0 = shift d (A.red v (D - d) x) := by
  rw [← A.spec_scale_ind, ← A.spec_scale_ind,
    ← A.spec_sup_const v ((Score.ind_L2 _).scale _),
    ← A.spec_shift v ((Score.ind_L2 _).scale _)]
  congr 1
  ext a
  rw [Score.level_sup, Score.scale_ind_level (hd.trans h), Score.level_const,
    Score.level_shift, Score.scale_ind_level (sub_nonneg.mpr h)]
  simp only [sub_nonpos, sub_le_sub_iff_right]
  rcases le_or_gt a d with ha|ha
  · simp [ha]
  · simp [ha.not_ge, (hd.trans_lt ha).not_ge]

lemma clip_le_pad (v : V) {D s t : ℝ}
    (hd : 0 ≤ D) (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1)
    {x y : X} (h : A.red v (D * (s-t)) x ≤ A.red v (D * (s-t)) y) :
    A.red v D x ⊓ shift (D*s) 0 ≤ A.red v D y ⊔ shift (D*t) 0 := by
  have h0 := mul_nonneg hd ht
  have h1 := mul_le_mul_of_nonneg_left hts hd
  have h2 := mul_le_of_le_one_right hd hs
  rw [A.red_crop v (h0.trans h1) h2]
  refine le_trans (le_sup_left (b := shift (D*t) 0)) ?_
  rw [A.pad_red v h0 h1, A.pad_red v h0 (h1.trans h2), shift_le_shift_iff]
  rw [mul_sub] at h
  exact h.trans (A.red_duration v (sub_le_sub h2 le_rfl) _)

end BSD.H.Restrict.Body

namespace BSD.H2.Atlas
open _root_.CategoryTheory CategoryTheory SharedCat H.Restrict P2 CAT

variable {L : Type*} [Category* L] [Preadditive L] {V : Type} {wt : V → ℝ}
variable {A : Atlas.{0} L wt} (B : ∀ X, Body (A.Emit X) wt)
variable {X Y : L} {v : V} {D : ℝ}

lemma caption {f : Score (A.Emit X)} (h : ∃ C, A.Rate f C) (hd : 0 ≤ D) :
    Caption f D ((B X).R v (scale D ((B X).point f))) := by
  obtain ⟨_, h⟩ := h
  exact ⟨((B X).solid_point h.nonneg h.le).spec _ hd, by
    rw [Solar.vol_map, vol_scale hd, (B X).vol_point h.bdd.l2]⟩

variable {B}

lemma Link.similar (l : A.Link B)
    {a : X ⟶ Y} {f g : Score (A.Emit X)} {f' g' : Score (A.Emit Y)}
    {c : A.Emit Y} {η : ℝ}
    (h : A.Relay v D η a f g f' g' c) :
    (B X).Similar f g v D η := by
  have hd := h.dur.le
  rw [Body.Similar, mul_comm (D*η), ← mul_assoc]
  refine l.dist_le h (caption B h.left.small hd) (caption B h.right.small hd)
    (caption B h.left.large hd) (caption B h.right.large hd)
    ((caption B h.left.large hd).solid.compare (caption B h.right.large hd).solid ?_)
  intro s t ht hts hs
  apply (B Y).clip_le_pad v hd ht hts.le hs
  have h0 := mul_nonneg hd (sub_nonneg.mpr hts.le)
  rw [← l.loc_reduce v h0, ← l.loc_reduce v h0, l.loc_le]
  exact h.compare s t ht hts hs

theorem Link.panel (l : A.Link B) (jump : V → ℝ) :
    A.Panel jump ((B X).effects jump) where
  weight _ := rfl
  jump _ := rfl
  similar h := l.similar h
  cheap hf := by
    refine (B X).cheap_of_levels hf.nonneg hf.le (fun s hs => ?_)
    rw [← Cost.enn_le_ofReal (mul_nonneg (size_nonneg _) hf.nn), ← l.ht]
    exact hf.bound s hs.1

end BSD.H2.Atlas

end OAI.NumberTheory.BirchSwinnertonDyer
