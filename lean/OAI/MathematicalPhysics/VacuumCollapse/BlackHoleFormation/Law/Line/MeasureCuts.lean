module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line.MeasureVariants

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StepScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Reading both experiments

Once one knows the last chamber depth (to bounded error) from which
signals are obtained, the peak can be predicted in all variants. For
a lower bound, use late marked emissions at the cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped SmoothBranching.RealArith
open Filter Set Real
open scoped Topology

variable (l : Line)

public structure Cut {h} (S : Set (l.s h).M) (n : ℕ) (C : ℝ) : Prop where
  prior {p} : p ∈ late l.c.T → p 0 ≤ l.c.T * n - 2 * l.c.T → l.place h p ∈ S
  later {p} : p ∈ late l.c.T → l.place h p ∈ S → p 0 ≤ l.c.T * n + C
  upper {x} : x ∈ S → log (1 + |(l.s h).g.kretsch x|) ≤ 4 * l.L * n + C

/-- A common admissible cutoff for both experiments (visible at gap
exp(−d); signaling timelike by a fixed deadline of depth d). -/
@[expose] public def Cuts : Prop :=
  ∃ (n : ℝ → ℕ) (C : ℝ), map n atTop = atTop ∧
  ∀ᶠ d in atTop, |d - l.B (n d)| ≤ C ∧
    l.Cut (l.s (exp (-d))).sky.visible (n d) C ∧
    ∀ a u, l.depth 0 a u = d →
      l.Cut {x | (l.s 0).sky.sendsChron x (u, a)} (n d) C

variable {l}

public lemma band (g : l.Base) (cuts : l.Cuts) : l.Band := by
  obtain ⟨n, C, _, e⟩ := cuts
  let U := fun i : ℕ => l.c.T * i
  have s : PositiveSteps U := steps_linear g.period
  obtain ⟨A, cheap⟩ := g.steps.far s l.c.T C (2 * l.c.T)
  obtain ⟨B, dear⟩ := g.steps.far s C l.c.T C
  refine ⟨max A B, l.c.T, ?_⟩
  filter_upwards [e] with d h p hp
  have cut : Spot l.B U C d (U (n d)) :=
    ⟨n d, h.1, by simpa using (abs_nonneg _).trans h.1⟩
  have point := (spot_floor l.B g.period (g.period.trans hp.2).le).swap
  constructor
  · intro lo
    exact h.2.1.prior hp (le_sub_comm.mp (cheap point cut
      ((le_max_left ..).trans (le_sub_iff_add_le'.mpr lo))).le)
  · intro hi mem
    exact (dear cut point ((le_max_right ..).trans (le_sub_comm.mp hi))).not_ge
      (sub_le_iff_le_add'.mpr (h.2.1.later hp mem))

lemma positive (g : l.Base) : 0 < 4 * l.L :=
  mul_pos (by norm_num) (mul_pos g.rate g.period)

/-! ## Lower bounds via marks -/

section Marks
variable [Carrier.LevelAPI]

lemma marks (g : l.Base) (T : ℝ) :
    ∃ C, ∀ᶠ n : ℕ in atTop, ∀ i σ, ∃ t ∈ Ioo (l.beacon.a i) 0,
      let p := l.beacon.emit i t
      p ∈ late T ∧ p 0 ≤ l.c.T * n - 2 * l.c.T ∧
        4 * l.L * n - C ≤ logRead σ (l.g.kretsch p) := by
  let b := l.beacon.carrier
  choose err he using fun i σ =>
    (Carrier.levels (g.valuable.carried i) g.smooth g.rate g.period g.decay σ).2
  obtain ⟨M, top⟩ := (finite_range (Function.uncurry err)).bddAbove
  let C := M + 8 * l.L
  let Y := fun n : ℕ => exp (4 * l.L * n - C)
  have lim : Tendsto Y atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (positive g)))
  refine ⟨C, eventually_all.mpr fun i => eventually_all.mpr fun σ => ?_⟩
  have carrier := g.valuable.carried i
  have high := carrier.tip.comp (Carrier.levels carrier g.smooth g.rate g.period g.decay σ).1
  filter_upwards [lim.eventually (he i σ),
    (high.comp lim).eventually (eventually_gt_atTop T)] with n hn ht
  let t := (b i).mark l.g σ (Y n)
  have lg : log (Y n) = _ := log_exp _
  have bound : |4 * l.ρ * (l.beacon.emit i t) 0 - log (Y n)| ≤ M :=
    hn.2.trans (top ⟨(i, σ), rfl⟩)
  refine ⟨t, hn.1.1.1, ⟨carrier.emitter.mem _ hn.1.1.1, ht⟩, ?_, ?_⟩
  · unfold C L at lg
    exact le_of_not_gt fun hi => by rarith [lg, (abs_le.mp bound).2, hi * g.rate]
  · rw [← lg]
    exact log_le_log (exp_pos _) (le_add_of_nonneg_of_le zero_le_one
      (hn.1.1.2.ge.trans (le_max_left ..)))

end Marks

lemma logRead_le (σ : Option Bool) (K : ℝ) : logRead σ K ≤ log (1 + |K|) := by
  refine log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (le_max_right ..))
    (add_le_add_right (max_le ?_ (abs_nonneg _)) _)
  cases σ with
  | none => exact le_rfl
  | some b => cases b; exact neg_le_abs _; exact le_abs_self _

def Sharp (l : Line) (X : Set ℝ) (n : ℕ) (C : ℝ) : Prop :=
  X.Nonempty ∧ BddAbove X ∧ |sSup X - 4 * l.L * n| ≤ C

lemma scope_emit {h} (r : l.Ready h) (i : Option Bool) {t}
    (ht : t ∈ Ioo (l.beacon.a (i.getD true)) 0) :
    l.place h (l.beacon.emit (i.getD true) t) ∈ l.scope h i := by
  cases i with
  | none => trivial
  | some b =>
    have : t ∈ (l.s h).I b := by rwa [Solution.I, r.start]
    exact ⟨t, this, r.emit this⟩

/-- Apply to the cutoff, possibly restricting to a single direction.
The restriction still includes all eligible late chamber points. -/
lemma sharp [KAPI] [Carrier.LevelAPI] (g : l.Base) (T C : ℝ) :
    ∃ D ≥ C, ∀ᶠ n in atTop, ∀ h, l.Ready h →
      ∀ (S A : Set (l.s h).M), l.Cut S n C → A ⊆ S →
      (∀ p ∈ late T, l.place h p ∈ S → l.place h p ∈ A) →
      ∀ i σ, l.Sharp (l.logs A i σ) n D := by
  obtain ⟨M, hm⟩ := marks g (max T l.c.T)
  refine ⟨max C M, le_max_left .., ?_⟩
  filter_upwards [hm] with n m h r S A cut sub keep i σ
  obtain ⟨t, ht, ⟨ch, late⟩, early, high⟩ := m (i.getD true) σ
  obtain ⟨late, late'⟩ := max_lt_iff.mp late
  have eligible := keep _ ⟨ch, late⟩ (cut.prior ⟨ch, late'⟩ early)
  rw [← r.iso.kretsch_iso r.signal.spacetime ch] at high
  have inside : _ ∈ l.logs A i σ := mem_image_of_mem _ ⟨eligible, scope_emit r i ht⟩
  have bound : 4 * l.L * n + C ∈ upperBounds (l.logs A i σ) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (logRead_le ..).trans (cut.upper (sub hx.1))
  have lub := isLUB_csSup ⟨_, inside⟩ ⟨_, bound⟩
  exact ⟨⟨_, inside⟩, ⟨_, bound⟩, abs_le.mpr ⟨by
      rarith [high, lub.1 inside, le_max_right C M],
    (sub_le_iff_le_add'.mpr (lub.2 bound)).trans (le_max_left ..)⟩⟩

/-! ## Uniform cutoff estimates -/

section
variable [Lor.PathTheory] {h₀ T : ℝ} {θ : V 4 → ℝ}

lemma aim_subset {h} (r : l.Ready h) (a : Option (sph 2)) :
    l.aim h a ⊆ (l.s h).sky.visible := by
  cases a with
  | none => exact Subset.rfl
  | some _ =>
    rintro _ ⟨_, send⟩
    exact r.signal.visible_iff.mpr ⟨_, r.signal.sends send⟩

lemma aim_keep (e : l.Exact h₀ T θ) {h} (hh : h ∈ Icc 0 h₀) (a : Option (sph 2)) :
    ∀ p ∈ late T, l.place h p ∈ (l.s h).sky.visible → l.place h p ∈ l.aim h a := by
  intro p hp seen
  cases a with
  | none => exact seen
  | some a =>
    obtain ⟨_, f⟩ := e.first
    obtain ⟨_, least, _⟩ := f _ hp _ ⟨hh.1, (e.visible hp hh).mp seen⟩ a
    obtain ⟨_, lt, dom⟩ := Bondi.higher least.1.1
    exact ⟨_, (e.ready _ hh).signal.later least.1 lt dom⟩

variable [Lor.PushAPI]

lemma before_eq (r : l.Ready 0) (a : sph 2) (u : ℝ) :
    l.before a u = {x | (l.s 0).sky.sendsChron x (u, a)} := by
  ext x
  constructor
  · rintro ⟨_, lt, send⟩
    exact r.signal.later (r.signal.sends send) lt (by rw [r.complete]; trivial)
  · intro send
    have ev : ∀ᶠ v in 𝓝 u, (l.s 0).sky.sendsChron x (v, a) :=
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
        (r.signal.open_sendsChron send)
    exact ((eventually_mem_nhdsWithin (s := Iio u)).and (ev.filter_mono nhdsWithin_le_nhds)).exists

structure Report (l : Line) (d : ℝ) (n : ℕ) (C : ℝ) : Prop where
  cost : |d - l.B n| ≤ C
  hidden (a i σ) : l.Sharp (l.logs (l.aim (exp (-d)) a) i σ) n C
  deadline (a u) : l.depth 0 a u = d → ∀ i σ, l.Sharp (l.logs (l.before a u) i σ) n C

lemma reports [KAPI] [Carrier.LevelAPI] (g : l.Base) (e : l.Exact h₀ T θ)
    (cuts : l.Cuts) :
    ∃ (n : ℝ → ℕ) (C : ℝ), map n atTop = atTop ∧ ∀ᶠ d in atTop, l.Report d (n d) C := by
  obtain ⟨n, C, visits, trials⟩ := cuts
  obtain ⟨D, le, est⟩ := sharp g T C
  refine ⟨n, D, visits, ?_⟩
  have high : Tendsto n atTop atTop := visits.le
  filter_upwards [trials, high.eventually est,
    tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds e.positive)]
    with d t est' hd
  have hh : exp (-d) ∈ Icc 0 h₀ := ⟨(exp_pos _).le, hd⟩
  have r := e.ready _ hh
  have r₀ := e.ready _ (left_mem_Icc.mpr e.positive.le)
  refine ⟨t.1.trans le, fun a => est' _ r _ _ t.2.1 (aim_subset r a) (aim_keep e hh a), ?_⟩
  intro a u hu
  rw [before_eq r₀]
  exact est' _ r₀ _ _ (t.2.2 a u hu) Subset.rfl (fun _ _ => id)

end

/-! ## Deadlines -/

lemma Patch.Valid.error {p : l.Patch} (v : p.Valid) :
    ∃ C, ∀ᶠ d in atTop, ∀ w ∈ p.set, ∀ a u,
      p.First w (-exp (-d)) a u → |l.depth 0 a u - d| ≤ C := by
  obtain ⟨C, k⟩ := v.forward
  refine ⟨C, k.mono (fun _ t w hw a u hu => ?_)⟩
  obtain ⟨_, first, bound⟩ := t w hw a
  exact (IsLeast.unique first.2 hu.2) ▸ bound

lemma err_div {d y ε : ℝ} (hd : 0 < d) :
    |y/d - 1| ≤ ε ↔ |y - d| ≤ ε*d := by
  rw [← div_le_iff₀ hd, ← abs_of_pos hd, ← abs_div]
  simp [abs_of_pos hd, sub_div, hd.ne']

lemma Ready.round' (r : l.Ready 0) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d in atTop, ∀ a, |l.depth 0 a (d / l.kappa 0) - d| ≤ ε*d := by
  filter_upwards [r.round ε he, eventually_gt_atTop 0] with d e hd a
  exact (err_div hd).mp (e a)

lemma clock_time (r : l.Ready 0) {p : l.Patch} (v : p.Valid) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d in atTop, ∀ w ∈ p.set, ∀ a u,
      p.First w (-exp (-d)) a u → |l.kappa 0 * u / d - 1| ≤ ε := by
  obtain ⟨C, err⟩ := v.error
  let δ := min (ε/4) (1/4)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨M, round⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and (r.round' δ hp))
  filter_upwards [err, eventually_gt_atTop (M + δ*M + C), eventually_ge_atTop (C/δ),
    eventually_gt_atTop 0] with d near high hδ hd w hw a u hu
  have eq := abs_le.mp (near w hw a u hu)
  have late : M ≤ l.kappa 0 * u := (div_le_iff₀' r.kappa_pos).mp <|
    (r.depth a).1.le_iff_le.mp (by rarith [abs_le.mp ((round M le_rfl).2 a), eq, high])
  obtain ⟨pos, hi⟩ := round _ late
  have asym := abs_le.mp (hi a)
  rw [mul_div_cancel_left₀ _ r.kappa_pos.ne'] at asym
  have small : δ ≤ 1/4 := min_le_right ..
  have fee := (div_le_iff₀' hp).mp hδ
  have rough : l.kappa 0 * u ≤ 2*d := by rarith [eq, fee, asym, small * pos, small * hd]
  have half : δ ≤ ε/4 := min_le_left ..
  rw [err_div hd, abs_le]
  constructor <;> rarith [eq, fee, asym, rough * hp, half * hd, he * hd]

section FromReports

lemma MatchesPeak.mono {d C D S} (m : l.MatchesPeak d S C) (le : C ≤ D) :
    l.MatchesPeak d S D :=
  ⟨m.nonempty, m.bounded, m.close.trans le⟩

lemma Report.peak {d n C} (h : l.Report d n C) :
    |l.peak d - 4 * l.L * n| ≤ C := by
  rw [peak_is_variant]
  exact (h.hidden none none none).2.2

variable {n : ℝ → ℕ} {C : ℝ}

lemma deadlines (g : l.Base) (e : ∀ᶠ d in atTop, l.Report d (n d) C) :
    ∃ r > (0:ℝ), ∃ K N, ∀ᶠ d in atTop, ∀ a u, N ≤ l.depth 0 a u →
      ∀ i σ, l.MatchesPeak d (l.logs (l.before a u) i σ) (r * |l.depth 0 a u - d| + K) := by
  obtain ⟨r, hr, K, coarse⟩ := g.steps.coarse (steps_linear (positive g)) C
  obtain ⟨N, large⟩ := eventually_atTop.mp e
  refine ⟨r, hr, K, N, ?_⟩
  filter_upwards [e] with d ed a u high i σ
  have t := large _ high
  obtain ⟨ne, bd, height⟩ := t.deadline a u rfl i σ
  exact ⟨ne, bd, coarse ⟨_, ed.cost, ed.peak⟩ ⟨_, t.cost, height⟩⟩

lemma variants (g : l.Base) (ready : l.Ready 0)
    (e : ∀ᶠ d in atTop, l.Report d (n d) C)
    {p : l.Patch} (v : p.Valid) : l.Variants p := by
  obtain ⟨r, hr, K, N, late⟩ := deadlines g e
  refine ⟨?_, ?_, clock_time ready v⟩
  · obtain ⟨D, err⟩ := v.error
    refine ⟨max (C+C) (r*D + K), ?_⟩
    filter_upwards [late, e, err, eventually_ge_atTop (N+D)] with d est ed fee high S h
    cases h with
    | hidden a i σ =>
      obtain ⟨ne, bd, height⟩ := ed.hidden a i σ
      exact ⟨ne, bd, le_max_of_le_left ((abs_sub_le _ _ _).trans (add_le_add height
        ((abs_sub_comm ..).trans_le ed.peak)))⟩
    | clock w a u i σ hw stop =>
      have cost := fee w hw a u stop
      exact (est a u (by rarith [high, abs_le.mp cost]) i σ).mono
        (le_max_of_le_right (add_le_add_left (mul_le_mul_of_nonneg_left cost hr.le) _))
  · intro ε he
    have fee := ready.round' (ε/2/r) (by positivity)
    filter_upwards [late, fee, ready.round' (1/2) (by norm_num),
      eventually_ge_atTop (2*K/ε), eventually_ge_atTop (2*N)] with d est fine coarse high large S h
    obtain ⟨a, i, σ, rfl⟩ := h
    refine (est a _ (by rarith [abs_le.mp (coarse a), large]) i σ).mono ?_
    rarith [(div_le_iff₀ he).mp high, fine a * hr, div_mul_cancel₀ (ε/2) hr.ne' * d]

end FromReports

public lemma results [KAPI] [Carrier.LevelAPI] [Lor.PathTheory] [Lor.PushAPI]
    (g : l.Base) (c : l.Cuts) {h₀ T θ} (e : l.Exact h₀ T θ)
    {p : l.Patch} (v : p.Valid) : l.Regular ∧ l.Variants p := by
  obtain ⟨n, C, visits, r⟩ := reports g e c
  have scale : PeakScale (4*l.L) l.B l.peak :=
    ⟨n, visits,
      (Asymptotics.isBigO_one_iff ℝ).mpr ⟨C, r.mono fun _ => Report.peak⟩,
      (Asymptotics.isBigO_one_iff ℝ).mpr ⟨C, r.mono fun _ => Report.cost⟩⟩
  exact ⟨⟨g, scale⟩, variants g (e.ready _ (left_mem_Icc.mpr e.positive.le)) r v⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line
