module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy.APIEnergyPrologue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastActionAPIEnergySharper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice

/-!
# The a priori continuance estimates

After putting together background hypotheses for the estimates,
we apply the compact-trial bound on each scale trial. This gives
uniqueness and persistence of physical histories. Then we prove
a small-dose propagation lemma and apply it to the shortest
histories. Together these give `Prologue`, needed to produce the
classical solution family. Compare ADS `xlocal` persistence and
short continuation.

Finally we recover the full state boot improvement from sharp
temporal bounds (`SharperPhysical`), by the window lemma on the
main interval and small-dose propagation through the final padding.
Compare ADS `ydegree`.

`Sparse` pertains to the post-diagonal regime. All the applications
here are in this regime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealLinear Ultra.Auction Ultra.Grow

section

open Set Ultra MeasureTheory Years
open Height hiding Control
open scoped FastInstances FastInstances.Normed ContDiff Years.TimePrice

/-- Uniform lower bound on the indices used for continuation. -/
lemma large [Request] [Design] : 13 ≤ D := by price []

/-! ## Background and history hypotheses (single trial) -/

section

variable [Request] [Design]

abbrev base [Moment] := Strip.time 6
abbrev inlet [Moment] := Strip.time (-1)
abbrev last [Moment] [Tempo] := fullT + 2*L

section

variable [Moment]

lemma buffer : inlet ≤ base - r2 ∧ base - r2 < base := by
  unfold inlet base Strip.time
  constructor <;> rlinear [r2_pos]

variable [Tempo]

lemma within : Icc (-L) last ⊆ active := Icc_subset_Icc
  (by rlinear [L_pos]) (by unfold last; rlinear [L_pos])

variable [Dial] [Fleet] [Strip.Seed] [Voyage] [StagePt] [RM.Primitive] [UIdx] [System]

/-- Hypotheses independent of the control and final time. -/
structure Setting : Prop where
  valid : ∀ w ∈ controlSet, Strip.Initial w
  cont : Strip.Family Strip.seed
  lead : -L+4 ≤ base
  thin : r2 ≤ 1
  full : 10 * L ≤ fullT
  bg : Background pump
  wall : ∀ p : ESU, p.1 ∈ active → ESU.z p = 0 → BackgroundWall pump p
  margin : ∀ p, 2 * N ^ (-kap) + ‖a pump p‖ ≤ band

namespace Setting

variable (s : Setting) {w : Control} {f g : History} {t : ℝ}
include s

lemma upper (h : OK w t f) : t ≤ last :=
  h.time.2.trans (add_le_add_left (duration_bounds h.control s.full).2 _)

lemma buffer_le : -L ≤ base - r2 := by rlinear [s.lead,s.thin]

lemma fits_pump (p : ESU) : ‖a pump p‖ ≤ band :=
  le_trans (le_add_of_nonneg_left (by have := N_pos; positivity)) (s.margin p)

lemma fits (h : OK w t f) (p) (hp : p ∈ iSlab (Icc (-L) t)) :
    ‖a f p‖ ≤ band := by
  have hm : ‖a f p - a pump p‖ ≤ 2 * N ^ (-kap) := h.low p hp
  exact (norm_le_norm_sub_add (a f p) (a pump p)).trans
    ((add_le_add_left hm _).trans (s.margin p))

lemma sound [API] (h : OK w t f) (p) (hp : p ∈ iSlab (Icc (base-r2) t)) :
    aligned p (a f p) ∧ pec p (Z f p) ∧ recoError f p = 0 ∧ dirError f p = 0 := by
  have ht : inlet < t := buffer.1.trans_lt (buffer.2.trans_le h.time.1)
  have hp' := s.buffer_le.trans hp.1.1
  exact API.book s.bg h.spine.toBook ht p ⟨⟨buffer.1.trans hp.1.1,hp.1.2⟩,hp.2⟩
    (s.fits h p ⟨⟨hp',hp.1.2⟩,hp.2⟩) (s.wall p (within ⟨hp',hp.1.2.trans (s.upper h)⟩))

lemma pec [API] (h : OK w t f) (p) (hp : p ∈ iSlab (Icc (base-r2) t)) :
    pec p ((Z f - Z pump) p) :=
  API.pec_sub (s.sound h p hp).2.1 (API.background s.bg p (s.fits_pump p)
    (s.wall p (within ⟨s.buffer_le.trans hp.1.1,hp.1.2.trans (s.upper h)⟩))).2

lemma pair [Recovery] (h : OK w t f) : BoundPair t f pump :=
  ⟨fun p hp => ⟨h.spine.good p hp,s.bg.good p⟩,
    phase_variation_of_book s.bg h.spine.toBook,
    (gauged_iff (h.spine.smooth.sub s.bg.smooth)).mp h.spine.gauged⟩

lemma compare [Recovery] (h : OK w t f) (h' : OK w t g) : BoundPair t f g := by
  have h₁ := s.pair h
  have h₂ := s.pair h'
  refine ⟨fun p hp => ⟨(h₁.good p hp).1,(h₂.good p hp).1⟩,?_,?_⟩
  · simpa using phase_variation_sub h₁.variation h₂.variation
  · simpa using halfGauged_sub h₁.variation.smooth h₂.variation.smooth h₁.gauge h₂.gauge

lemma seed_cm (hw : w ∈ controlSet) : Cm ESU ∞ (Strip.seed w) :=
  (s.valid w hw).book.smooth

lemma seed_res (h : OK w t f) :
    EqOn (residual f) (residual (Strip.seed w)) (iSlab (Iic base)) :=
  residual_congr h.spine.smooth (s.seed_cm h.control) (SlabLaw.thick_iSlab (by simp)) h.spine.agrees

lemma seed_paper (h : OK w t f) :
    EqOn (paper f) (paper (Strip.seed w)) (iSlab (Iic base)) :=
  graph_congr (h.spine.smooth.sub s.bg.smooth) ((s.seed_cm h.control).sub s.bg.smooth)
    (SlabLaw.thick_iSlab (by simp)) (fun _ hp => congrArg (· - _) (h.spine.agrees hp))

end Setting
end

end

/-! ## Classical trials -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma graph_zero : graph 0 = 0 := by
  rw [graph_eq, show a 0 = 0 from rfl]
  funext p
  have de : Ed (0 : ESU → Gap) p = 0 := by
    funext i
    exact congrFun (frDs_zero _ [i]) p
  rw [Function.comp_apply,de]
  exact map_zero scribe

section

variable {l r : ℝ} {u : ESU → E}

lemma dgood (h : Cm ESU ∞ u) (k : ℕ) : DGood k (iSlabVol (Icc l r)) u :=
  .of_iSlab isCompact_Icc (onBox h)

lemma cost_zero (h : EqOn u 0 (iSlab (Icc l r))) (k : ℕ) :
    cost k (Icc l r) u ≤ 0 := by
  unfold cost
  rw [dNorm_box_congr h]
  simp [dNorm, Ederivs, frDs_zero]

lemma cost_subinterval (h : Cm ESU ∞ u) {x y : ℝ} (hx : l ≤ x) (hy : y ≤ r) (k) :
    cost k (Icc x y) u ≤ cost k (Icc l r) u :=
  (dgood h k).dNorm_mono_measure (Measure.restrict_mono
    (show iSlab (Icc x y) ⊆ iSlab (Icc l r) from
      fun _ hp => ⟨Icc_subset_Icc hx hy hp.1,hp.2⟩) le_rfl)

lemma cost_cover (h : Cm ESU ∞ u) (s : ℝ) (k : ℕ) :
    cost k (Icc l r) u ≤ cost k (Icc l s) u + cost k (Icc s r) u := by
  apply le_trans _ ((dgood h k).dNorm_add_measure (dgood h k))
  apply ((dgood h k).add_measure (dgood h k)).dNorm_mono_measure
  apply le_trans _ (Measure.restrict_union_le (iSlab (Icc l s)) (iSlab (Icc s r)))
  apply Measure.restrict_mono _ le_rfl
  exact fun _ hp => (Icc_subset_Icc_union_Icc hp.1).imp
    (fun h => ⟨h,hp.2⟩) (fun h => ⟨h,hp.2⟩)

lemma cost_pump {v : ESU → E} (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v)
    (hz : EqOn u 0 (iSlab (Icc l r))) {x y} (hx : x ≤ l) (hy : r ≤ y) (k) :
    cost k (Icc l r) (u-v) ≤ cost k (Icc x y) v := by
  apply le_trans ((dgood hu k).dNorm_sub (dgood hv k))
  simpa using add_le_add (cost_zero hz k) (cost_subinterval hv hx hy k)

end

variable [Request] [Design]

section

variable [Moment] [Tempo] [Dial] [Fleet] [Strip.Seed] [Voyage]
variable [StagePt] [RM.Primitive] [UIdx] [System]

namespace Setting

variable (s : Setting) {w : Control} {f g : History} {t : ℝ}
include s

lemma same_res (h : OK w t f) (h' : OK w t g) :
    EqOn (residual f - residual g) 0 (iSlab (Icc (-L) t)) := by
  intro p hp
  apply sub_eq_zero.mpr
  rcases le_total p.1 base with l|r
  · exact ((s.seed_res h).trans (s.seed_res h').symm) ⟨l,hp.2⟩
  · have hp' : p ∈ iSlab (Icc inlet t) :=
      ⟨⟨(buffer.1.trans buffer.2.le).trans r,hp.1.2⟩,hp.2⟩
    rw [h.spine.actual p hp',h'.spine.actual p hp']

variable [API] [Recovery]

section
variable [Adapter.SplitAPI] [RM.LocalPWAPI]

lemma uniq (h : OK w t f) (h' : OK w t g) :
    EqOn f g (iSlab (Iic t)) := by
  have he := h.spine.agrees.trans h'.spine.agrees.symm
  have dcm := h.spine.smooth.sub h'.spine.smooth
  have zero : EqOn (V f g) 0 (iSlab (Iic base)) := by
    rw [← graph_zero]
    exact graph_congr dcm cm_const (SlabLaw.thick_iSlab (by simp))
      (fun _ hp => sub_eq_zero.mpr (he hp))
  let A := max (cost 15 (Icc (-L) t) g) (cost 12 (Icc (-L) t) (V f g))
  let x : Trial 12 (-L) base r2 (t-base) A :=
    { t, f, g, time := h.time.1
      duration := le_rfl
      smooth_f := h.spine.smooth
      smooth_g := h'.spine.smooth
      fits_f := s.fits h
      fits_g := s.fits h'
      pair := s.compare h h'
      align := fun p hp => (s.sound h p hp).1
      wall := fun p hp => API.pec_sub (s.sound h p hp).2.1 (s.sound h' p hp).2.1
      bg := le_max_left ..
      low := le_max_right ..
      price := 0
      pre := cost_zero (fun _ hp => zero ⟨hp.1.2,hp.2⟩) _
      res := cost_zero (s.same_res h h') _
      reco := cost_zero (fun p hp => sub_eq_zero.mpr
        ((s.sound h p hp).2.2.1.trans (s.sound h' p hp).2.2.1.symm)) _
      dir := cost_zero (fun p hp => sub_eq_zero.mpr
        ((s.sound h p hp).2.2.2.trans (s.sound h' p hp).2.2.2.symm)) _ }
  obtain ⟨C,-,hC⟩ := Trial.estimate le_rfl r2_pos s.thin s.lead (t-base) A
  have low : cost 13 (Icc (-L) t) (V f g) = 0 :=
    le_antisymm ((hC x).trans (mul_zero C).le) dNorm_nonneg
  intro p hp
  rcases le_total p.1 base with l|r
  · exact he ⟨l,hp.2⟩
  · obtain ⟨B,-,emb⟩ := RM.slabEstimates State 13 0
    have w : -L + 1/4 ≤ t := by rlinear [s.lead,h.time.1]
    have hp' : p ∈ iSlab (Icc (-L) t) :=
      ⟨⟨by rlinear [s.lead,r],hp.1⟩,hp.2⟩
    have le : ‖V f g p‖ ≤ B * cost 13 (Icc (-L) t) (V f g) :=
      (emb w).1.sup (onBox (graph_cm dcm)) (w := []) (by decide) hp'
    rw [low, mul_zero, norm_le_zero_iff] at le
    exact sub_eq_zero.mp (congrArg State.vals le)

end

omit s [Tempo] [Fleet] [Strip.Seed] [Voyage] [StagePt] [RM.Primitive]
    [UIdx] [System] [API] [Recovery] in
lemma initial_bound {F : Control → ESU → E} (h : Strip.Join F) (k : ℕ) :
    ∃ C, ∀ w ∈ controlSet, cost k (Icc (-L) base) (F w) ≤ C := by
  let I := Icc (-L) base
  have cn : Continuous (fun w : controlSet => cost k I (F w)) := by
    refine continuous_finsetSum _ (fun v _ =>
      Escape.continuous_lpNorm (SlabLaw.compact_half isCompact_Icc)
        (SlabLaw.ms_half measurableSet_Icc) ?_)
    refine (h v).comp' ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd).continuousOn (fun p hp => ?_)
    exact ⟨p.1.2,hp.2.1.2,hp.2.2⟩
  have := isCompact_iff_compactSpace.mp compact_controlSet
  obtain ⟨C,hC⟩ := (isCompact_range cn).bddAbove
  exact ⟨C,fun w hw => hC ⟨⟨w,hw⟩,rfl⟩⟩

omit [API] [Recovery] in
lemma residual_bound (k : ℕ) :
    ∃ C, ∀ w t f, OK w t f →
      cost k (Icc (-L) t) (residual f - residual pump) ≤ C := by
  obtain ⟨B,hB⟩ := initial_bound s.cont.residual k
  refine ⟨B + cost k (Icc (-L) last) (residual pump), fun w t f h => ?_⟩
  have hf := residual_cm h.spine.smooth
  have hg := residual_cm s.bg.smooth
  apply le_trans ((dgood hf k).dNorm_sub (dgood hg k))
  refine add_le_add ?_ (cost_subinterval hg le_rfl (s.upper h) _)
  apply le_trans (cost_cover hf base k)
  rw [← add_zero B]
  apply add_le_add
  · exact (dNorm_box_congr (fun _ hp => s.seed_res h ⟨hp.1.2,hp.2⟩)).le.trans
      (hB w h.control)
  · exact cost_zero (fun p hp => h.spine.actual p
      ⟨⟨(buffer.1.trans buffer.2.le).trans hp.1.1,hp.1.2⟩,hp.2⟩) _

variable [Adapter.SplitAPI] [RM.LocalPWAPI]

lemma step {k : ℕ} (hk : 12 ≤ k) (B : ℝ) :
    ∃ C, ∀ w t f, OK w t f →
      cost k (Icc (-L) t) (paper f) ≤ B →
      cost (k+1) (Icc (-L) t) (paper f) ≤ C := by
  obtain ⟨J,hJ⟩ := initial_bound s.cont.paper (k+1)
  obtain ⟨R,hR⟩ := s.residual_bound (k+1)
  let A := max (cost (k+3) (Icc (-L) last) pump) B
  let I := Icc (base-r2) last
  let P := max (max J R) (max (cost k I (recoError pump)) (cost k I (dirError pump)))
  obtain ⟨C,-,hC⟩ := Trial.estimate hk r2_pos s.thin s.lead (last-base) A
  refine ⟨C * P,fun w t f h low => ?_⟩
  have ht := s.upper h
  let x : Trial k (-L) base r2 (last-base) A :=
    { t, f, g := pump
      time := h.time.1
      duration := sub_le_sub_right ht _
      smooth_f := h.spine.smooth
      smooth_g := s.bg.smooth
      fits_f := s.fits h
      fits_g := fun p _ => s.fits_pump p
      pair := s.pair h
      align := fun p hp => (s.sound h p hp).1
      wall := s.pec h
      bg := le_max_of_le_left (cost_subinterval s.bg.smooth le_rfl ht _)
      low := le_max_of_le_right low
      price := P
      pre := le_max_of_le_left (le_max_of_le_left
        ((dNorm_box_congr (fun _ hp => s.seed_paper h ⟨hp.1.2,hp.2⟩)).le.trans (hJ w h.control)))
      res := le_max_of_le_left (le_max_of_le_right (hR _ _ _ h))
      reco := le_max_of_le_right (le_max_of_le_left (cost_pump
        (API.cm_recoError h.spine.smooth) (API.cm_recoError s.bg.smooth)
        (fun p hp => (s.sound h p hp).2.2.1) le_rfl ht _))
      dir := le_max_of_le_right (le_max_of_le_right (cost_pump
        (API.cm_dirError h.spine.smooth) (API.cm_dirError s.bg.smooth)
        (fun p hp => (s.sound h p hp).2.2.2) le_rfl ht _)) }
  exact hC x

lemma high (B : ℝ) (k : ℕ) :
    ∃ C, ∀ w t f, OK w t f →
      cost D (Icc (-L) t) (paper f) ≤ B →
      cost k (Icc (-L) t) (paper f) ≤ C := by
  induction k with
  | zero => exact ⟨B,fun _ _ _ _ h => le_trans (dNorm_order (Nat.zero_le D)) h⟩
  | succ k ih =>
    rcases le_or_gt (k+1) D with h|h
    · exact ⟨B,fun _ _ _ _ g => le_trans (dNorm_order h) g⟩
    obtain ⟨C,hC⟩ := ih
    obtain ⟨C',hC'⟩ := s.step (show 12 ≤ k by have := large; omega) C
    exact ⟨C',fun w t f ok g => hC' w t f ok (hC w t f ok g)⟩

end Setting
end

/-! ## Multi-window helpers -/

variable {k : ℕ} {r s t T n δ : Hy ℝ} {f : Hy History}

section

omit [Request] [Design]
variable {σ : Strength} {u : Hy (ESU → E)} {v : Box}

lemma Cost.jets {b : Hy ℝ} (hu : Smooth u) (h : b * Real.sqrt (v.r - v.l) ≺₀ n)
    (he : ∀ is : List (Fin 4), is.length ≤ k → Ev (∀ p ∈ v.S, ‖Ederivs is u p‖ ≤ b)) :
    Tiny v k u n :=
  .of_eds hu fun is hi => (Cap.ltwo ⟨b,.rfl,he is hi⟩ (hu.eds is)).save h

lemma Cost.four
    (h : ∀ r : Hy ℝ, Ev (t-3 ≤ r ∧ r ≤ t) → Cost σ (back 1 r) k u n) :
    Cost σ (long t) k u n := by
  have z (d : ℝ) (a : 0 ≤ d) (b : d ≤ 3) :
      Cost σ ⟨t-(d+1),t-d⟩ k u n := by
    simp only [← sub_sub]
    exact h _ (.of_forall ⟨sub_le_sub_left b _,sub_le_self _ a⟩)
  have a := z 0 le_rfl (by norm_num)
  have b := z 1 (by norm_num) (by norm_num)
  have c := z 2 (by norm_num) (by norm_num)
  have d := z 3 (by norm_num) le_rfl
  norm_num at a b c d
  exact ((d.glue c).glue b).glue a

abbrev center (t : ℝ) := t - 1/2

lemma center_box (t : ℝ) : Escape.box (center t) = Icc (t - 1) t := by
  unfold Escape.box center; rw [sub_add_cancel,sub_sub]; norm_num

lemma center_iff (l T t : ℝ) :
    center t ∈ Escape.centers l T ↔ l + 1 ≤ t ∧ t ≤ T := by
  unfold center Escape.centers
  rw [mem_Icc, sub_le_sub_iff_right, le_sub_iff_add_le, add_assoc]
  norm_num

lemma centers_all (l T : Hy ℝ) (p : Hy (ℝ → Prop)) :
    Ev (∀ q ∈ Escape.centers l T, p q) ↔
    ∀ t : Hy ℝ, Ev (l + 1 ≤ t ∧ t ≤ T) → Ev (p (center t)) := by
  rw [ev_forall]
  simp_rw [ev_imp]
  simp_rw [← center_iff]
  exact ⟨fun h _ => h _,fun h q => by simpa [center] using h (q+1/2)⟩

lemma Cost.discount (h : Tiny (back 1 t) k u n) (hn : Ev (0 ≤ n)) :
    Ev (cost k (Escape.box (center t)) u ≤ 1/2 * n) := by
  simp_rw [center_box]
  filter_upwards [hn,h.small (by norm_num : (0:ℝ) < 1/2)] with i hn h
  rw [abs_of_nonneg hn] at h
  exact (le_abs_self _).trans h

end

/-! ## Hyper-trials -/

abbrev slowAmp [Moment] := M ^ (0.4 : ℝ)

variable [Scene]

lemma length : 1 ≺ L := by price []

abbrev End (T t : Hy ℝ) := Ev (-L+1 ≤ t ∧ t ≤ T)

abbrev After (T t : Hy ℝ) := Ev (base ≤ t ∧ t ≤ T)

abbrev past (T : Hy ℝ) : Box := ⟨-L,T⟩

abbrev days (T : Hy ℝ) : Box := ⟨base-r2,T⟩

lemma End.box (h : End T t) : (back 1 t).Sub (past T) :=
  h.mono fun g => ⟨le_sub_iff_add_le.mpr g.1,g.2⟩

section

variable [Sparse]

lemma mild (hk : 12 ≤ k) : Mild k slowAmp :=
  ⟨hk,by price [],by price []⟩

lemma short_time (h : t ≲ L) : slowAmp * t ≺ 1 := by price [h]

lemma sizes : Ev (0 ≤ base ∧ base ≤ 1) := by
  unfold base Strip.time r0 r2
  price []

lemma thin : Ev (0 < r2 ∧ r2 ≤ 1) := by unfold r2; price []

lemma space : Ev (-L + 4 ≤ base) := by aprice [sizes,length, Ev.of_forall L_pos]

lemma After.box (h : After T t) : (long t).Sub (past T) :=
  (space.and h).mono fun g => ⟨le_sub_iff_add_le.mpr (g.1.trans g.2.1),g.2.2⟩

lemma After.shift (h : After T t) (g : Ev (t-3 ≤ r ∧ r ≤ t)) : End T r := by
  filter_upwards [space,h,g] with i sp h g
  exact ⟨by rlinear [sp,h.1,g.1], g.2.trans h.2⟩

lemma After.end (h : After T t) : End T t :=
  h.shift (.of_forall ⟨sub_le_self _ (by norm_num),le_rfl⟩)

omit [Sparse] in
lemma After.const : After base base := .of_forall ⟨le_rfl,le_rfl⟩

lemma slow_pump : M ^ (0.483 : ℝ) ≲ slowAmp := by price []

end

variable [Stage]

/-- Initial costs, through the strip end. -/
structure Advance (k : ℕ) (f : Hy History) (n : Hy ℝ) : Prop where
  pre : Tiny (past base) k (paper f) n
  res : Tiny (past base) k (residual f - residual pump) n

lemma Advance.pay (g : Advance k f n) (hn : n ≲ δ) : Advance k f δ :=
  ⟨g.pre.pay hn,g.res.pay hn⟩

variable [StageOK]

lemma pump_cm : Smooth pump :=
  StageOK.background.mono fun h => h.smooth

lemma pump_cost [Sparse] (k : ℕ) : Big (long t) k pump slowAmp :=
  .of_cap back_short pump_cm (fun is _ =>
    ⟨_,slow_pump,(StageOK.small is).mono fun h p _ => h p⟩)

variable [Pace] [Dial] [Fleet] [Strip.Seed] [Voyage] [RM.Primitive]

abbrev Run (w : Hy Control) (T : Hy ℝ) (f : Hy History) := Ev (OK w T f)

variable {w : Hy Control}

omit [StageOK] in
lemma Run.from_base (h : Run w T f) : After T base :=
  h.mono fun g => ⟨le_rfl,g.time.1⟩

omit [StageOK] in
lemma Run.cm (h : Run w T f) : Smooth f := h.mono fun g => g.spine.smooth

lemma Run.paper_cm (h : Run w T f) : Smooth (paper f) :=
  (h.cm.sub pump_cm).mono fun g => graph_cm g

lemma Run.res_cm (h : Run w T f) : Smooth (residual f - residual pump) :=
  Smooth.sub (h.cm.mono fun g => residual_cm g) (pump_cm.mono fun g => residual_cm g)

variable [Sparse] [Timing] [Strip.Basic] [StageActive] [System] [API]

lemma ready : Ev Setting := by
  have e : Ev (2 * N ^ (-kap) + ‖av‖ * M ^ (0.483 : ℝ) ≤ band) := by
    price [API.band_pos]
  filter_upwards [Strip.Basic.valid, Strip.Basic.cont, space, thin, Timing.full_ok,
    StageOK.background, StageActive.wall, StageOK.small [], e] with i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h e
  refine ⟨h₁,h₂.1,h₃,h₄.2,h₅,h₆,h₇, fun p => ?_⟩
  exact (add_le_add le_rfl ((av.le_opNorm (pump p)).trans
    (mul_le_mul_of_nonneg_left (h p) (norm_nonneg _)))).trans e

namespace Run

variable (h : Run w T f)
include h

lemma pair [Recovery] (ht : After T t) : Ev (BoundPair t f pump) := by
  filter_upwards [ready,h,ht] with i s h ht
  exact (s.pair h).earlier ht.2

lemma fits : Fits (past T) (a f) ∧ Fits (past T) (a pump) :=
  ⟨(ready.and h).mono fun g => g.1.fits g.2,
   ready.mono fun s p _ => s.fits_pump p⟩

lemma active : Ev ((days T).S ⊆ iSlab active) :=
  (ready.and h).mono fun g _ hp =>
    ⟨within ⟨g.1.buffer_le.trans hp.1.1,hp.1.2.trans (g.1.upper g.2)⟩,hp.2⟩

lemma brief : m * Real.sqrt ((days T).r - (days T).l) ≺₀ 1 := by
  have g : Ev ((days T).r - (days T).l ≤ fullT + 3*L) := by
    filter_upwards [ready,h] with i s h
    have e := s.upper h
    unfold last at e
    change T - (base - r2) ≤ _
    rlinear [e,s.buffer_le]
  price [Timing.full,g]

lemma pump_cost_aux (k : ℕ)
    {u v : Hy (ESU → E)} (hu : Smooth u) (hv : Smooth v)
    (hz : Ev (EqOn u 0 (days T).S))
    (he : ∀ is, Ev (∀ p ∈ iSlab Action.active, ‖Ederivs is v p‖ ≤ m ^ 4)) :
    Tiny (days T) k (u - v) (m ^ 3) := by
  have hz' : Tiny (days T) k u (m ^ 3) := Cost.zero.eqOn hu (hz.mono fun g => g.symm)
  exact hz'.sub (.jets hv (by ugrow [h.brief])
    (fun is _ => ((he is).and h.active).mono fun g p hp => g.1 p (g.2 hp)))

lemma actual_res (k : ℕ) :
    Tiny (days T) k (residual f - residual pump) (m ^ 3) :=
  h.pump_cost_aux k (h.cm.mono fun g => residual_cm g) (pump_cm.mono fun g => residual_cm g)
    (h.mono fun g p hp => g.spine.actual p ⟨⟨buffer.1.trans hp.1.1,hp.1.2⟩,hp.2⟩)
    (fun is => StageActive.error is 4)

lemma sound (k : ℕ) : Sound (days T) k f pump (m ^ 3) :=
  ⟨(ready.and h).mono fun g p hp => (g.1.sound g.2 p hp).1,
   (ready.and h).mono fun g => g.1.pec g.2,
   h.pump_cost_aux k (h.cm.mono fun g => API.cm_recoError g)
     (pump_cm.mono fun g => API.cm_recoError g)
     ((ready.and h).mono fun g p hp => (g.1.sound g.2 p hp).2.2.1)
     (fun is => (API.pumpError is 4).mono fun g p hp => (g p hp).1),
   h.pump_cost_aux k (h.cm.mono fun g => API.cm_dirError g)
     (pump_cm.mono fun g => API.cm_dirError g)
     ((ready.and h).mono fun g p hp => (g.1.sound g.2 p hp).2.2.2)
     (fun is => (API.pumpError is 4).mono fun g p hp => (g p hp).2)⟩

lemma residual_fee (ht : After T t) (hn : m ^ 3 ≲ n)
    (hr : Ev (t-4 ≤ base) → Tiny (past base) k (residual f - residual pump) n) :
    Tiny (long t) k (residual f - residual pump) n := by
  have hs := (h.actual_res k).pay hn
  have b : Ev (base-r2 ≤ base) := .of_forall buffer.2.le
  by_cases le : Ev (t-4 ≤ base)
  · refine (hr le).join hs ?_
    filter_upwards [ht.box,b] with i ht b p hp
    exact (le_total p base).imp (fun g => ⟨ht.1.trans hp.1,g⟩)
      (fun g => ⟨b.trans g,hp.2.trans ht.2⟩)
  · apply hs.shrink
    filter_upwards [ht,b,ev_not.mpr le] with i ht b g
    exact ⟨b.trans (le_of_not_ge g),ht.2⟩

end Run

/-! ## Incoming cost of the seed -/

lemma Run.advance (h : Run w T f) {b : Hy ℝ}
    (hb : b * Real.sqrt (base - -L) ≺₀ n)
    (hc : ∀ is : List (Fin 4), is.length ≤ k →
      Ev (∀ p ∈ iSlab (Iic base),
        ‖Ederivs is (paper (Strip.seed w)) p‖ ≤ b ∧
        ‖Ederivs is (residual (Strip.seed w) - residual pump) p‖ ≤ b)) :
    Advance k f n := by
  have hs : Smooth (Strip.seed w) := (ready.and h).mono fun g => g.1.seed_cm g.2.control
  have ps : Smooth (paper (Strip.seed w)) :=
    (hs.sub pump_cm).mono fun g => graph_cm g
  have rs : Smooth (residual (Strip.seed w) - residual pump) :=
    Smooth.sub (hs.mono fun g => residual_cm g) (pump_cm.mono fun g => residual_cm g)
  constructor
  · exact (Cost.jets (v := past base) ps hb (fun is hi =>
      (hc is hi).mono fun g p hp => (g p ⟨hp.1.2,hp.2⟩).1)).eqOn h.paper_cm
        ((ready.and h).mono fun g _ hp => (g.1.seed_paper g.2 ⟨hp.1.2,hp.2⟩).symm)
  · refine (Cost.jets (v := past base) rs hb (fun is hi =>
      (hc is hi).mono fun g p hp => (g p ⟨hp.1.2,hp.2⟩).2)).eqOn h.res_cm ?_
    filter_upwards [ready,h] with i s h p hp
    rw [Pi.sub_apply, Pi.sub_apply, s.seed_res h ⟨hp.1.2,hp.2⟩]

lemma gentle (k : ℕ) :
    ∃ c : ℝ, ∀ {w T f}, Run w T f → Ev (w.1 ≤ 1/2) →
      Advance k f (r2 * (m * M ^ c)) := by
  obtain ⟨c,hc⟩ := Strip.Basic.cost k
  refine ⟨c - 2, fun {w T f} h hw => h.advance (b := m * M ^ c) ?_ ?_⟩
  · unfold r2
    price [sizes]
  intro is hi
  filter_upwards [h,hw,hc,ready] with i h hw hc s p hp
  rw [(s.valid w h.control).quiet hw]
  have g := hc is hi w h.control p hp
  exact ⟨g.smooth,g.smooth_res⟩

lemma rough (k : ℕ) :
    ∃ c : ℝ, ∀ {w T f}, Run w T f → Advance k f (m⁻¹ ^ k * M ^ c) := by
  obtain ⟨c,hc⟩ := Strip.Basic.cost k
  refine ⟨c - 1, fun {w T f} h => h.advance (b := m⁻¹ ^ k * M ^ c) ?_ ?_⟩
  · price [sizes]
  intro is hi
  have le : Ev (m⁻¹ ^ is.length * M ^ c ≤ m⁻¹ ^ k * M ^ c) := by price [hi]
  filter_upwards [h,hc,le] with i h hc le p hp
  have g := hc is hi w h.control p hp
  exact ⟨g.actual.trans le,g.actual_res.trans le⟩

variable [Recovery] [Adapter.SplitAPI] [RM.LocalPWAPI]

/-! ## Small-dose continuation -/

/-- Propagate estimates through padding. Boot upper bound on
each long window, strict gain on entering and small residuals.
Compare the padding steps in `xlocal` and `ydegree`. -/
lemma Run.padding (h : Run w T f)
    (ht : After T t)
    (hr : Ev (base ≤ r ∧ r ≤ t))
    (hl : t - r ≲ L) (hk : 12 ≤ k)
    (hn : m ^ 2 ≲ n) (small : n ≲ slowAmp)
    (hd : Ev (0 < δ ∧ δ ≤ 1)) (hb : Ev (base-r2 ≤ r-δ))
    (boot : ∀ s : Hy ℝ, Ev (s ∈ Icc r t) → Big (long s) (k+1) (paper f) n)
    (inc : Tiny (long r) (k+1) (paper f) (δ*n))
    (res : Tiny (long t) (k+1) (residual f - residual pump) n) :
    Tiny (back 1 t) (k+1) (paper f) n := by
  apply table (mild hk) (short_time hl) hd (hr.mono fun g => g.2) (h.pair ht) inc res
  intro s hs
  have hs' : After T s := by
    filter_upwards [hs,hr,ht] with i hs hr ht
    exact ⟨hr.1.trans hs.1,hs.2.trans ht.2⟩
  have sub : (tail (r-δ) s).Sub (days T) :=
    (hb.and hs').mono fun g => ⟨g.1.trans (le_max_right ..),g.2.2⟩
  exact ⟨pump_cost _, boot s hs, ((boot s hs).down (Nat.le_succ _)).pay small,
    h.fits.1.shrink hs'.box,h.fits.2.shrink hs'.box,
    ((h.sound k).shrink sub).pay (by price [hn])⟩

lemma Run.start (h : Run w T f) (hw : Ev (w.1 = 0))
    (hk : 12 ≤ k)
    (hn : m ^ 2 ≲ n) (small : n ≲ slowAmp)
    (incoming : Advance (k+1) f (r2 * n))
    (boot : Ev (T = base ∨ Dose (k+1) n T (paper f)))
    (ht : End T t) :
    Tiny (back 1 t) (k+1) (paper f) n := by
  have inc := incoming.pay (show _ ≲ n by ugrow [thin])
  by_cases pre : Ev (t ≤ base)
  · exact inc.pre.shrink ((ht.and pre).mono fun g => ⟨le_sub_iff_add_le.mpr g.1.1,g.2⟩)
  have gt : Ev (base < t) := (ev_not.mpr pre).mono fun h => lt_of_not_ge h
  have late : After T t := (gt.and ht).mono fun g => ⟨g.1.le,g.2.2⟩
  have hl : t - base ≲ L := by
    have d : Ev (t ≤ 10 * L + 2 * L) := by
      filter_upwards [ht,h,hw] with i ht h hw
      simpa [duration,hw] using ht.2.trans h.time.2
    aprice [sizes,gt,d]
  apply h.padding late (gt.mono fun g => ⟨le_rfl,g.le⟩) hl hk hn small thin
    (.of_forall le_rfl) _ (incoming.pre.shrink After.const.box)
    (h.residual_fee late (by price [hn]) (fun _ => inc.res))
  intro s hs
  have hs' : After T s := (hs.and ht).mono fun g => ⟨g.1.1,g.1.2.trans g.2.2⟩
  refine Cost.four (fun r hr => h.paper_cm.big ?_)
  filter_upwards [hs'.shift hr,boot,gt,ht] with i hr b g ht
  rw [← center_box]
  exact b.resolve_left ((g.trans_le ht.2).ne') _ ((center_iff ..).mpr hr)

lemma start (k : ℕ) (hk : 12 ≤ k) :
    ∃ c : ℝ, Ev (∀ w T f, OK w T f → w.1 = 0 →
      let n := m * M ^ c
      T = base ∨ Dose (k+1) n T (paper f) → Dose (k+1) (n/2) T (paper f)) := by
  obtain ⟨c,hc⟩ := gentle (k+1)
  refine ⟨c,?_⟩
  dsimp only
  rw [ev_forall]; intro w; rw [ev_forall]; intro T; rw [ev_forall]; intro f
  rw [ev_imp, ev_imp, ev_imp]
  intro h hw boot
  unfold Dose
  refine (centers_all (-L) T
    (fun q => cost (k+1) (Escape.box q) (paper f) ≤ m * M ^ c / 2)).mpr ?_
  intro t ht
  have a := hc h (hw.mono fun g => g.le.trans (by norm_num))
  have p := Run.start h hw hk (by price []) (by price []) a boot ht
  simpa only [one_div, ← div_eq_inv_mul] using p.discount (by price [])

omit [Voyage] in
/-- The continuation contract, from the compact-trial and small-dose estimates. -/
theorem provider : Prologue where
  uniq := ready.mono fun s _ _ _ _ => s.uniq
  high := ready.mono fun s => s.high
  start k hk := by
    have d := large
    cases k with
    | zero => omega
    | succ k => exact start k (by omega)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Energy.provider

section

open Set Ultra MeasureTheory Years Escape
open Height hiding Control
open scoped FastInstances FastInstances.Normed ContDiff Years.TimePrice

/-! ## Prices in the reversal -/

variable [Request] [Design]

section
variable [Moment] [Horizon]

abbrev finish := tT + 2 * L
/-- Cut between the main estimate and the padding estimate. -/
abbrev cut := tT - 0.15 * L

/-- Reduced cost for incoming estimates. -/
def discount [Tempo] (t : ℝ) := priceD t / P t

end

variable [Scene] [Span] {t r : Hy ℝ}

abbrev Here (t : Hy ℝ) := Ev (t ∈ history)

lemma Here.parts (h : Here t) : Ev (-L ≤ t ∧ t ≤ tT + 2 * L) := h

lemma End.mid (h : End finish t) : Here (center t) := by
  filter_upwards [h] with i h
  unfold Energy.center
  change -L ≤ _ ∧ _ ≤ finish
  constructor <;> rlinear [h.1,h.2]

lemma End.here (h : End finish t) : Here t :=
  h.mono fun g => ⟨(le_add_of_nonneg_right zero_le_one).trans g.1,g.2⟩

lemma cut_le : Ev (cut ≤ finish) := by unfold cut finish; price []

lemma End.final (h : End cut t) : End Energy.finish t :=
  (h.and cut_le).mono fun g => ⟨g.1.1,g.1.2.trans g.2⟩

lemma After.final (h : After cut t) : After Energy.finish t :=
  (h.and cut_le).mono fun g => ⟨g.1.1,g.1.2.trans g.2⟩

variable [Sparse] [Pace] [Timing] [GoodSpan]

lemma pad : Ev (base + 1 ≤ cut) := by
  unfold cut
  price [sizes,Timing.tT_bounds]

lemma main_entry : After cut base :=
  pad.mono fun g => ⟨le_rfl,(le_add_of_nonneg_right zero_le_one).trans g⟩

omit [Sparse] in
lemma zero_here : Here 0 := by
  change Ev (-L ≤ 0 ∧ 0 ≤ tT + 2 * L)
  price [Timing.tT_bounds]

omit [Sparse] in
lemma target_here : Here tT := by
  change Ev (-L ≤ tT ∧ tT ≤ tT + 2 * L)
  price [Timing.tT_bounds]

omit [Sparse] in
lemma Here.slow_eq (h : Here t) : Ev (slow t = sigma * t) :=
  (h.and Timing.room).mono fun g => g.2.slow_eq (history_subset g.1)

lemma cost_drift (ht : Here t) (hr : Here r) (near : t-r ≲ L) :
    P t ≐ P r ∧ mu t ≐ mu r := by
  have d : slow t - slow r ≲ 1 := by
    have eq : Ev (slow t - slow r = sigma * (t-r)) :=
      (ht.slow_eq.and hr.slow_eq).mono fun h => by rw [h.1,h.2,mul_sub]
    price [eq,near,Timing.rates]
  have g : g ≲ 1 := by aprice [Timing.rates]
  unfold P mu
  aprice [d,g]

lemma price_drift (ht : Here t) (hr : Here r) (near : t-r ≲ L) :
    priceD t ≐ priceD r := by
  obtain ⟨p,u⟩ := cost_drift ht hr near
  unfold priceD
  aprice [p,u]

lemma high_freq (t : Hy ℝ) : 1 ≺ P t ∧ Ev (1 ≤ P t) := by price [Timing.P_lower t]

lemma price_floor (t : Hy ℝ) : m ^ 2 ≲ priceD t := by
  unfold priceD
  price [Timing.P_lower t, Timing.mu_lower t]

lemma discount_lt (t : Hy ℝ) : discount t ≺₀ priceD t := by
  unfold discount; ugrow [(high_freq t).1]

lemma gentle_le (c : ℝ) (t : Hy ℝ) : r2 * (m * M ^ c) ≲ discount t := by
  unfold discount priceD r2
  price [Timing.P_lower t,Timing.mu_lower t]

lemma rough_le (c : ℝ) (full : Ev (tT = fullT)) :
    m⁻¹ ^ D * M ^ c ≲ discount 0 := by
  have e : Ev (P 0 = N ^ b * m⁻¹) := by
    filter_upwards [Timing.full_P,full,zero_here.slow_eq] with i h g s
    rw [h g,s,mul_zero,neg_zero,Real.exp_zero,mul_one]
  unfold discount priceD
  price [e,Timing.mu_lower 0]

lemma late_price : priceD tT ≲ slowAmp := by
  have e : Ev (P tT = N ^ b * m ^ (-gam)) := target_here.slow_eq.mono fun h => by
    rw [P,h,sub_self,Real.exp_zero,mul_one]
  unfold priceD
  price [e,Timing.mu_upper tT]

lemma base_discount : discount 0 ≲ discount base := by
  have h := main_entry.final.end.here
  have g : 0-base ≲ L := by aprice [sizes,length]
  unfold discount
  ugrow [(cost_drift zero_here h g).1, price_drift zero_here h g]

omit [Sparse] [Span] [Pace] [Timing] [GoodSpan] in
lemma nearby {d : ℝ} (h : Ev (t-d ≤ r ∧ r ≤ t)) : r-t ≲ L := by aprice [h,length]

lemma centered (h : End finish t) : priceD t ≐ priceD (center t) :=
  price_drift h.here h.mid (by unfold center; aprice [length])

omit [Span] [Pace] [Timing] [GoodSpan] in
lemma point_save : N ^ (-kap) ≺ slowAmp := by price []

/-- The thin-case palette during the sharp part. -/
def fast (t n : Hy ℝ) : Grid where
  k := D-1
  hk := by have := large; omega
  q := P t
  A := slowAmp * P t
  α := slowAmp
  n := n
  freq := (high_freq t).2
  pos := by price []
  range := by price [(high_freq t).2]

variable {n : Hy ℝ}

lemma fast_top : (fast t n).top = D := Nat.sub_add_cancel D_pos

lemma fast_thin : (fast t n).α ≺ 1 := by change slowAmp ≺ 1; price []

lemma fast_lower : (fast t n).A ≺ (fast t n).q :=
  (show slowAmp * P t ≺ P t by price [])

lemma fast_freq : 1 ≺ (fast t n).q := (high_freq t).1

lemma sharp_low (t : Hy ℝ) (hn : discount t ≲ n) :
    mu t * P t ^ (0+40 : ℕ) ≲ (fast t n).α * (fast t n).rate 0 := by
  simp only [Grid.rate, fast_top]
  change _ ≲ slowAmp * (n / (slowAmp * P t * P t ^ D) * P t ^ 0)
  unfold discount priceD at hn
  price [hn,(high_freq t).2]

lemma sharp_save (t : Hy ℝ) {j : ℕ} (hj : j ≤ D) :
    mu t * P t ^ (j+40) ≺ priceD t := by
  unfold priceD; aprice [hj,(high_freq t).1]

/-! ## From bootstrap hypotheses to window bounds -/

structure SharpRun (u : Hy (ESU → State)) : Prop where
  cm : Smooth u
  point : Ev (∀ p ∈ iSlab history, ‖(u p).vals.a‖ + ‖u p‖/P p.1 ≤ N ^ (-kap))
  boot : Ev (∀ q ∈ times, cost D (box q) u ≤ priceD q)
  time : Ev (Sharper u)

namespace SharpRun

variable {u : Hy (ESU → State)} (h : SharpRun u)

omit [Sparse] in
lemma of_score (sm : Smooth u) (score : Ev (score u ≤ 1)) (ht : Ev (Sharper u)) :
    SharpRun u := by
  have bnd : Ev ((∀ q ∈ times, cost D (box q) u ≤ priceD q) ∧
      (∀ p ∈ iSlab history, ‖(u p).vals.a‖ + ‖u p‖/P p.1 ≤ N ^ (-kap))) := by
    filter_upwards [sm,score,Timing.room] with i sm score room
    have he (is : List (Fin 4)) : Cm ESU ∞ (Ederivs is u) :=
      fun p => (sm p).frDs ESU.isDFrame is (by
        rw [← WithTop.coe_natCast, ← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr le_top)
    simpa only [one_mul] using
      (score_le_iff _ room (fun is _ => (he is).continuous.continuousOn)).mp score
  obtain ⟨b,p⟩ := ev_and.mp bnd
  exact ⟨sm,p,b,ht⟩

include h

omit [Sparse] [Timing] [GoodSpan] in
lemma conn_le : Ev (∀ p ∈ iSlab history, ‖(u p).vals.a‖ ≤ N ^ (-kap)) :=
  h.point.mono fun g p hp => le_trans (le_add_of_nonneg_right
    (div_nonneg (norm_nonneg _) (P_pos _).le)) (g p hp)

omit [Timing] [GoodSpan] in
lemma cap_a (ht : After finish t) :
    Cap (long t) (fun p => (u p).vals.a) slowAmp :=
  (show Cap (past finish) _ _ from
    ⟨_,point_save.bound,h.conn_le⟩).shrink ht.box

lemma cap (ht : After finish t) :
    Cap (long t) u (slowAmp * P t) := by
  refine ⟨_,.rfl,?_⟩
  rw [ev_forall]; intro p; rw [ev_imp]; intro hp
  have g : Ev (p ∈ iSlab history) := (ht.box.and hp).mono fun g =>
    ⟨Icc_subset_Icc g.1.1 g.1.2 g.2.1,g.2.2⟩
  have near := cost_drift (g.mono fun g => g.1) ht.end.here
    (nearby (hp.mono fun g => g.1))
  have le : Ev (‖u p‖ ≤ N ^ (-kap) * P p.1) :=
    (g.and h.point).mono fun g => (div_le_iff₀ (P_pos _)).mp
      (le_trans (le_add_of_nonneg_left (norm_nonneg _)) (g.2 p g.1))
  aprice [le,near.1,point_save, (show Ev (0 < slowAmp) by price [])]

lemma high (ht : After finish t) : Big (long t) D u (priceD t) := by
  apply Cost.four
  intro r hr
  have e := ht.shift hr
  refine (h.cm.big ?_).pay ((centered e).2.trans (price_drift e.here ht.end.here (nearby hr)).1)
  filter_upwards [e,h.boot] with i e b
  rw [← center_box]
  exact b _ ((center_iff ..).mpr e)

lemma sharp (ht : After cut t) {j : ℕ} (hj : j ≤ D) :
    Big (long t) 0 (Ederivs (dt j) u) (mu t * P t ^ (j+40)) := by
  apply Cost.four
  intro r hr
  have e := ht.shift hr
  obtain ⟨p,m⟩ := cost_drift e.final.mid ht.final.end.here (by
    unfold center
    change (r-1/2)-t ≲ L
    exact nearby (d := 4) (by aprice [hr]))
  refine ((h.cm.eds _).big ?_).pay (m.1.mul (p.1.pow _))
  filter_upwards [e,h.time] with i e time
  rw [← center_box,cost,dNorm_zero]
  exact time _ ((center_iff ..).mpr e) j hj

end SharpRun

variable [Stage] [StageOK] {f : Hy History}

lemma SharpRun.ambient (h : SharpRun (paper f)) (ht : After cut t)
    (hn : discount t ≲ n)
    (hb : Big (long t) D (paper f) n) :
    Ambient (fast t n) (long t) f pump :=
  ⟨back_wide (by norm_num), back_short, pump_cost _, fast_top.symm ▸ hb,
   (h.sharp ht (Nat.zero_le _)).pay (sharp_low _ hn),
   h.cap ht.final, h.cap_a ht.final⟩

/-! ## Applying the estimates to the reversal -/

variable [StageActive] [Dial] [Fleet] [Strip.Seed] [Voyage] [RM.Primitive] [Strip.Basic]
  [System] [API] {w : Hy Control}

/-- Initial cost has room even in the rough case: then we have
full duration and the large price at time zero. -/
lemma Run.opens (h : Run w finish f) (course : Ev (tT = duration w)) :
    Advance D f (discount base) := by
  by_cases g : Ev (w.1 ≤ 1/2)
  · obtain ⟨c,hc⟩ := gentle D
    exact (hc h g).pay (gentle_le c base)
  obtain ⟨c,hc⟩ := rough D
  have full : Ev (tT = fullT) := (course.and (ev_not.mpr g)).mono fun g =>
    g.1.trans (duration_full (le_of_not_ge g.2))
  exact (hc h).pay ((rough_le c full).trans base_discount)

variable [Recovery] [Adapter.SplitAPI] [RM.LocalPWAPI]

section

variable (h : Run w finish f) (s : SharpRun (paper f)) (inc : Advance D f (discount base))
include h s inc

/-- Early window after base time: sharp bounds and the thin
window lemma. -/
lemma main_window (ht : After cut t) :
    Tiny (back 1 t) D (paper f) (priceD t) := by
  have he := ht.final
  have hm := s.ambient ht (discount_lt _).bound (s.high he)
  have ho : Ev (base ≤ t) := ht.mono fun g => g.1
  have drift (near : Ev (t-4 ≤ base)) : priceD base ≲ priceD t :=
    (price_drift main_entry.final.end.here he.end.here (nearby (near.and ho))).1
  have floor : m ^ 3 ≲ priceD t := by price [price_floor t]
  have sub : (tail base t).Sub (days finish) :=
    he.mono fun g => ⟨buffer.2.le.trans (le_max_right ..),g.2⟩
  rw [← fast_top (t := t) (n := priceD t)]
  apply window hm fast_lower (.inr fast_thin) (h.pair he) _ (h.fits.1.shrink he.box)
    (h.fits.2.shrink he.box) ho _ (((h.sound _).shrink sub).pay floor)
  · apply hm.temporal fast_thin fast_freq
    rw [fast_top]
    exact fun _ hj => (s.sharp ht hj).save (sharp_save t hj).little
  · rw [fast_top]
    exact h.residual_fee he floor (fun near =>
      inc.res.pay ((discount_lt _).bound.trans (drift near)))
  · intro near
    have ha := s.ambient main_entry .rfl (inc.pre.big.shrink After.const.box)
    exact (ha.incoming (.inr fast_thin) (discount_lt _)).pay (drift near)

lemma early (ht : End cut t) : Tiny (back 1 t) D (paper f) (priceD t) := by
  by_cases post : Ev (base ≤ t)
  · exact main_window h s inc (post.and (ht.mono fun g => g.2))
  have lt : Ev (t ≤ base) := (ev_not.mpr post).mono fun g => le_of_not_ge g
  have sub : (back 1 t).Sub (past base) :=
    (ht.and lt).mono fun g => ⟨le_sub_iff_add_le.mpr g.1.1,g.2⟩
  exact (inc.pre.shrink sub).pay ((discount_lt _).bound.trans
    (price_drift main_entry.final.end.here ht.final.here (by
      aprice [sizes,length,lt,ht.final.here.parts])).1)

/-- Late windows: small-dose propagation through the final padding. -/
lemma late (ht : Ev (cut ≤ t ∧ t ≤ finish)) : Tiny (back 1 t) D (paper f) (priceD t) := by
  have far : Ev (base + 4 ≤ cut) := by unfold cut; price [Timing.tT_bounds,sizes]
  have long_sub : (long t).Sub (days finish) := by
    filter_upwards [ht,far] with i ht far
    exact ⟨buffer.2.le.trans (le_sub_iff_add_le.mpr (far.trans ht.1)),ht.2⟩
  have d : t-cut ≲ L ∧ tT-t ≲ L := by
    unfold finish cut at *
    aprice [ht]
  have cb : Ev (base ≤ cut) := main_entry.mono fun g => g.2
  have he : After finish t := (cb.and ht).mono fun g => ⟨g.1.trans g.2.1,g.2.2⟩
  have tiny : priceD t ≲ slowAmp :=
    (price_drift target_here he.end.here d.2).2.trans late_price
  have buf : Ev (base-r2 ≤ cut-1) :=
    pad.mono fun g => buffer.2.le.trans (le_sub_iff_add_le.mpr g)
  have floor : m ^ 3 ≲ priceD t := by price [price_floor t]
  rw [← Nat.sub_add_cancel D_pos]
  apply h.padding he (cb.and (ht.mono fun g => g.1)) d.1 (by have := large; omega)
    (price_floor _) tiny (.of_forall ⟨zero_lt_one,le_rfl⟩) buf _ _
    (((h.actual_res _).shrink long_sub).pay floor)
  · rw [Nat.sub_add_cancel D_pos]
    intro r hr
    have hr' : Ev (cut ≤ r ∧ r ≤ t) := hr
    have after : After finish r := by
      filter_upwards [cb,ht,hr] with i cb ht hr
      exact ⟨cb.trans hr.1,hr.2.trans ht.2⟩
    exact (s.high after).pay (price_drift after.end.here he.end.here (by aprice [d.1,hr'])).1
  · simp only [Nat.sub_add_cancel D_pos, one_mul]
    refine Cost.four fun r hr => ?_
    have ec := After.shift (T := cut) (t := cut) (cb.mono fun g => ⟨g,le_rfl⟩) hr
    exact (early h s inc ec).pay
      (price_drift ec.final.here he.end.here (by aprice [d.1,hr,length])).1

lemma any_time (ht : End finish t) : Tiny (back 1 t) D (paper f) (priceD t) := by
  by_cases e : Ev (t ≤ cut)
  · exact early h s inc ((ht.mono fun g => g.1).and e)
  exact late h s inc ((ev_not.mpr e).and ht |>.mono fun g => ⟨le_of_not_ge g.1,g.2.2⟩)

end

lemma Run.cheaper (h : Run w finish f) (course : Ev (tT = duration w))
    (s : SharpRun (paper f)) : Ev (Cheaper (paper f)) := by
  refine (centers_all (-L) finish
    (fun q => cost D (box q) (paper f) ≤ 1/2 * priceD q)).mpr fun t ht => ?_
  exact ((any_time h s (h.opens course) ht).pay (centered ht).1).discount
    (.of_forall (priceD_pos _).le)

variable [Vessel] [Spine]

lemma improve [Shot] [GoodShot] [Primed] (sharp : Ev (Sharper phV)) :
    Ev (Cheaper phV) := by
  obtain ⟨eq,sp⟩ := ev_and.mp spine_actual
  have cm : Smooth (paper actual) :=
    (sp.and pump_cm).mono fun g => graph_cm (g.1.smooth.sub g.2)
  have s : SharpRun (paper actual) :=
    .of_score cm
      ((Primed.classical.and eq).mono fun g => by rw [← g.2]; exact g.1)
      ((sharp.and eq).mono fun g => by rw [← g.2]; exact g.1)
  have f : Ev (base ≤ finish) := main_entry.final.mono fun g => g.2
  have h : Run control finish actual := by
    filter_upwards [GoodShot.course, f, sp, s.conn_le] with i course f sp c
    exact ⟨course.1,⟨f,le_of_eq (congrArg (· + _) course.2)⟩,sp,fun p hp =>
      (c p hp).trans (le_mul_of_one_le_left
        (Real.rpow_nonneg N_pos.le _) (by norm_num))⟩
  exact ((h.cheaper (GoodShot.course.mono fun g => g.2) s).and eq).mono
    fun g => by rw [g.2]; exact g.1

omit [Span] [GoodSpan] [Voyage] in
/-- Temporal-to-spatial improvement, including late padding. -/
theorem recoveryProvider : SharperPhysical where
  improve := improve

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Energy.recoveryProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy
