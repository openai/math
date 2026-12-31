module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirKite

/-!
# Triangular-tent digit readings are dense

This file addresses the density step via Lipschitz rows (`RowAPI`) and
then rowwise minorants. See proof of T:digits.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air

open Real Set Filter Digit
open scoped Topology

namespace Flight

/-- The standard octave r = 1 to r = p, at zero heat. -/
def band (p : ℕ) [Fact p.Prime] : Range :=
  ⟨1, p, 0, zero_lt_one, by exact_mod_cast (Fact.out : p.Prime).one_lt, le_rfl⟩

variable {p : ℕ} [Fact p.Prime]

section Tents

private theorem tent (r : Range) (x h d : ℝ) (hh : 0 ≤ h) (hd : 0 < d)
    (hb : Metric.closedBall x d ⊆ Ioo r.lo r.hi) :
    ∃ w : Wave r, w.Kite ∧ w.h x = h ∧ (∀ y, w.h y ≤ h) ∧
      Function.support w.h ⊆ Metric.closedBall x d := by
  let k := h / d
  have hk : 0 ≤ k := div_nonneg hh hd.le
  let g y := max 0 (h - k * dist y x)
  have hs : Function.support g ⊆ Metric.closedBall x d := by
    intro y hy
    rw [Metric.mem_closedBall]
    by_contra! hy'
    have : h ≤ k * dist y x :=
      (div_mul_cancel₀ h hd.ne').symm.trans_le (mul_le_mul_of_nonneg_left hy'.le hk)
    exact hy (max_eq_left (sub_nonpos.mpr this))
  have hmul : LipschitzWith ⟨_, hk⟩ fun t : ℝ ↦ k * t := by
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hk, Real.dist_eq]
    exact le_refl _
  let w : Wave r := {
    h := g
    nonneg := fun _ ↦ le_max_left ..
    vanish := fun _ hy ↦ not_ne_iff.mp (fun hne ↦ hy (hb (hs hne)))
    lip := ⟨_, (LipschitzWith.const 0).max
      ((LipschitzWith.const h).sub (hmul.comp (LipschitzWith.dist_left x)))⟩
  }
  refine ⟨w, ⟨⟨x, h, k, hk, fun y ↦ rfl⟩, ?_⟩, ?_, fun y ↦ ?_, hs⟩
  · rw [Real.closedBall_eq_Icc] at hb hs
    have hlo : x - d ≤ x + d := (sub_le_self _ hd.le).trans (le_add_of_nonneg_right hd.le)
    exact ⟨_, _, (hb (left_mem_Icc.mpr hlo)).1, (hb (right_mem_Icc.mpr hlo)).2, hs⟩
  · change g x = h
    simp [g, hh]
  · exact max_le hh (sub_le_self _ (mul_nonneg hk dist_nonneg))

variable {f : ℝ → ℝ} {ε : ℝ}

/-- Approximate at one log-frequency u by an inscribed triangle in radius. -/
private theorem one (hf : Continuous f) (hn : ∀ v, 0 ≤ f v)
    (hs : Function.support f ⊆ Ioo (-logP p) 0) (hε : 0 < ε) (u : ℝ) :
    ∃ w : Wave (band p), w.Kite ∧ (∀ v, w.h (exp (-v)) ≤ f v) ∧
      f u < w.h (exp (-u)) + ε := by
  by_cases hu : f u < ε
  · obtain ⟨x, ha, hb⟩ := exists_between (band p).lt
    obtain ⟨d, hd, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ioo_mem_nhds ha hb)
    obtain ⟨w, hw, _, hle, _⟩ := tent (band p) x 0 d le_rfl hd hsub
    exact ⟨w, hw, fun v ↦ (hle _).trans (hn v),
      hu.trans_le (le_add_of_nonneg_left (w.nonneg _))⟩
  let x := exp (-u)
  let h := f u - ε / 2
  have hh : 0 < h := by unfold h; linarith
  have hh' : h < f u := sub_lt_self _ (half_pos hε)
  have hu' := hs (show u ∈ Function.support f from (hh.trans hh').ne')
  have hx : x ∈ Ioo 1 (p : ℝ) := by
    refine ⟨one_lt_exp_iff.mpr (neg_pos.mpr hu'.2), ?_⟩
    have hp : 0 < (p : ℝ) := (band p).pos.trans (band p).lt
    exact (exp_lt_exp.mpr (neg_lt.mpr hu'.1)).trans_eq (exp_log hp)
  have hm : {y | h < f (-log y)} ∈ 𝓝 x := by
    have hc : ContinuousAt (fun y ↦ f (-log y)) x :=
      hf.continuousAt.comp ((Real.continuousAt_log (exp_pos _).ne').neg)
    apply hc
    exact Ioi_mem_nhds (by simpa only [x, log_exp, neg_neg] using hh')
  obtain ⟨d, hd, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (isOpen_Ioo.mem_nhds hx) hm)
  obtain ⟨w, hw, hat, hle, hw'⟩ :=
    tent (band p) x h d hh.le hd (fun _ hy ↦ (hsub hy).1)
  refine ⟨w, hw, fun v ↦ ?_, ?_⟩
  · by_cases hv : w.h (exp (-v)) = 0
    · exact hv.le.trans (hn v)
    have : h < f (-log (exp (-v))) := (hsub (hw' hv)).2
    rw [log_exp, neg_neg] at this
    exact (hle _).trans this.le
  · change f u < w.h x + ε
    rw [hat]
    unfold h
    linarith

/-- Uniform approximation from below. -/
private theorem cover (hf : Continuous f) (hn : ∀ v, 0 ≤ f v)
    (hs : Function.support f ⊆ Ioo (-logP p) 0) (hε : 0 < ε) :
    ∃ ws : List (Wave (band p)),
      (∀ w ∈ ws, w.Kite ∧ ∀ v, w.h (exp (-v)) ≤ f v) ∧
      ∀ v ∈ Ioc (-logP p) 0, ∃ w ∈ ws, f v < w.h (exp (-v)) + ε := by
  choose w hw hle hlt using one hf hn hs hε
  let U u := {v | f v < (w u).h (exp (-v)) + ε}
  have ho (u) : IsOpen (U u) := isOpen_lt hf
    (((w u).lip.choose_spec.continuous.comp continuous_id.neg.rexp).add continuous_const)
  obtain ⟨s, hs⟩ := (isCompact_Icc (a := -logP p) (b := 0)).elim_finite_subcover U ho
    (fun v _ ↦ mem_iUnion.mpr ⟨v, hlt v⟩)
  refine ⟨s.toList.map w, List.forall_mem_map.mpr (fun u _ ↦ ⟨hw u, hle u⟩), fun v hv ↦ ?_⟩
  obtain ⟨u, hu, h⟩ := mem_iUnion₂.mp (hs (Ioc_subset_Icc_self hv))
  exact ⟨_, List.mem_map_of_mem (Finset.mem_toList.mpr hu), h⟩

end Tents

variable {D : Type} [AddCommGroup D] [Finite D] [PPower p D] [PeriodAPI]

private theorem mem_band {xs : List (Note p D Unit (band p))} {u}
    (hu : u ∈ Ioc (-logP p) 0) {y} :
    y ∈ lattice xs () u ↔ y ∈ std p _ ∧ ∀ n ∈ xs,
      locMap (n.row ()) y ∈ shift (n.w.h (exp (-u))) (std p _) := by
  unfold lattice Measurements.DigitPacket.lattice delta
  rw [show (packet xs ()).base = 0 from rfl, zero_mul, shift_zero, periodize_eq,
    mem_rows_iff]
  · simp only [packet, List.forall_mem_map, Note.atPoint]
  · rwa [show (packet xs ()).start = -logP p from rfl, neg_add_cancel]

variable {ε B : ℝ} {k : ℕ}

/-- Replace each Lipschitz row by finitely many copies with triangular
minorants as depths. On the slit of evaluation this weakens the row
constraints. After applying δ(ε), the new
lattice sits back inside the old: for each row we used *some* minorant which
approximates at this frequency, so one simultaneous shift suffices. -/
private theorem sandwich {rs : List (Row p D)}
    (h : ∀ r ∈ rs, r.k = k ∧ Profile (-logP p) 0 B ∅ r.depth) (hε : 0 < ε) :
    ∃ xs : List (Note p D Unit (band p)),
      (∀ n ∈ xs, n.k = k ∧ n.w.Kite) ∧
      (∀ u ∈ Ioc (-logP p) 0, rows rs u ≤ lattice xs () u) ∧
      (∀ u ∈ Ioc (-logP p) 0, delta ε (lattice xs ()) u ≤ rows rs u) := by
  have hs (r) (hr : r ∈ rs) : Function.support r.depth ⊆ Ioo (-logP p) 0 := by
    obtain ⟨_, _, h₁, h₂⟩ := (h r hr).2.support
    exact h₂.trans h₁
  choose! waves hw hlow using fun r hr ↦
    cover (h r hr).2.lip.choose_spec.continuous (h r hr).2.nonneg (hs r hr) hε
  let note (r : Row p D) (w : Wave (band p)) : Note p D Unit (band p) := ⟨r.k, fun _ ↦ r.f, w⟩
  let xs := rs.flatMap fun r ↦ (waves r).map (note r)
  have mem (n) : n ∈ xs ↔ ∃ r ∈ rs, ∃ w ∈ waves r, note r w = n := by
    simp only [xs, List.mem_flatMap, List.mem_map]
  refine ⟨xs, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨r, hr, w, hw', rfl⟩ := (mem n).mp hn
    exact ⟨(h r hr).1, (hw r hr w hw').1⟩
  · intro u hu y hy
    obtain ⟨hy, hrow⟩ := mem_rows_iff.mp hy
    refine (mem_band hu).mpr ⟨hy, fun n hn ↦ ?_⟩
    obtain ⟨r, hr, w, hw', rfl⟩ := (mem n).mp hn
    exact shift_anti ((hw r hr w hw').2 u) (hrow r hr)
  · intro u hu y hy
    let t := ε * exp (-u)
    have ht : ε ≤ t := le_mul_of_one_le_right hε.le (one_le_exp (neg_nonneg.mpr hu.2))
    change y ∈ shift t (lattice xs () u) at hy
    have hy₀ := shift_le (hε.le.trans ht) hy
    refine mem_rows_iff.mpr ⟨((mem_band hu).mp hy₀).1, fun r hr ↦ ?_⟩
    obtain ⟨w, hw', hlt⟩ := hlow r hr u hu
    have hn := (mem _).mpr ⟨r, hr, w, hw', rfl⟩
    have hsub : lattice xs () u ≤
        (shift (w.h (exp (-u))) (std p _)).comap (locMap r.f) :=
      fun _ hz ↦ ((mem_band hu).mp hz).2 _ hn
    replace hy := shift_mono hsub hy
    rw [← comap_shift, Submodule.mem_comap] at hy
    apply shift_anti _ (shift_shift_le _ _ _ hy)
    linarith only [ht, hlt]

private theorem rank_le {X Y : DShell p D} (hX : IsShell X) (hY : IsShell Y)
    (h : ∀ u ∈ Ioc (-logP p) 0, X u ≤ Y u)
    (h' : ∀ u ∈ Ioc (-logP p) 0, delta ε Y u ≤ X u) :
    (physical p D).rank Y X ≤ ε * (physical p D).mass := by
  let g := physical p D
  calc
    _ = g.cost X - g.cost Y :=
      (g.rank_comm ..).trans (g.rank_eq_cost_sub hX hY (gapOn_of_le hX hY h))
    _ ≤ g.cost (g.delta ε Y) - g.cost Y :=
      sub_le_sub_right (g.cost_le (hY.delta ε) hX (gapOn_of_le (hY.delta ε) hX h')) _
    _ = _ := by rw [g.cost_delta _ hY, add_sub_cancel_left]

variable [RowAPI] {U : DShell p D}

private theorem approx {q : ℚ} (hk : ∀ x : D, p ^ k • x = 0)
    (hq : 0 ≤ q) (hU : IsShell U) (hb : BDepth 0 (q * logP p) U (-logP p) 0)
    (hε : 0 < ε) :
    ∃ xs : List (Note p D Unit (band p)),
      (∀ n ∈ xs, n.k = k ∧ n.w.Kite) ∧
      BDepth 0 (q * logP p) (lattice xs ()) (-logP p) 0 ∧
      (physical p D).rank (lattice xs ()) U ≤ ε * (physical p D).mass + ε := by
  obtain ⟨rs, h, hr⟩ := RowFacts.dense hk hq hU hb finite_empty hε
  have hX : IsShell (rows rs) := rows_shell (fun r hr ↦ (h r hr).2.row_shell)
  obtain ⟨xs, hw, hlo, hhi⟩ := sandwich h hε
  have hY := Air.shell xs ()
  refine ⟨xs, hw, ?_, ((physical p D).rank_triangle hY hX hU).trans
    (add_le_add (rank_le hX hY hlo hhi) hr.le)⟩
  have hq' : 0 ≤ (q : ℝ) * logP p :=
    mul_nonneg (by exact_mod_cast hq) (logP_pos p).le
  intro u hu
  have hbX := rows_between hq' (fun r hr ↦ (h r hr).2.bound u)
  exact between_std_iff.mpr ⟨hbX.1.trans (hlo u hu), fun _ hy ↦ ((mem_band hu).mp hy).1⟩

/-- The density step of T:digits. Given k killing via p^k, we can use rows
of length k throughout. The convergence is in rank distance in a common
window, hence also in squared distance. -/
theorem dense (hk : ∀ x : D, p ^ k • x = 0) (hU : IsShell U)
    (hB : 0 ≤ B) (hb : BetweenOn 0 B U (-logP p) 0) :
    ∃ xs : ℕ → List (Note p D Unit (band p)),
      (∀ i, ∀ n ∈ xs i, n.k = k ∧ n.w.Kite) ∧
      (∃ C ≥ 0, BetweenOn 0 C U (-logP p) 0 ∧
        ∀ i, BetweenOn 0 C (lattice (xs i) ()) (-logP p) 0) ∧
      Tendsto (fun i ↦ (physical p D).rank (lattice (xs i) ()) U) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ (physical p D).dSq (lattice (xs i) ()) U) atTop (𝓝 0) := by
  obtain ⟨q, hq⟩ := exists_lt_depth p (B * exp (logP p))
  let C := q * logP p
  have hC : 0 ≤ C := (mul_nonneg hB (exp_pos _).le).trans hq.le
  have hq' : 0 ≤ q := by exact_mod_cast nonneg_of_mul_nonneg_left hC (logP_pos p)
  have hU' : BDepth 0 C U (-logP p) 0 :=
    (hb.bDepth le_rfl hB).mono (zero_mul _).ge (by rw [neg_neg]; exact hq.le)
  obtain ⟨ε, _, hε, hε'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose xs hw hb' hr using fun i ↦ approx hk hq' hU hU' (hε i)
  have bound {X : DShell p D} (h : BDepth 0 C X (-logP p) 0) :
      BetweenOn 0 C X (-logP p) 0 := by
    simpa only [exp_zero, mul_one] using h.betweenOn le_rfl hC
  let g := physical p D
  have hY (i) := Air.shell (xs i) ()
  have hr' : Tendsto (fun i ↦ g.rank (lattice (xs i) ()) U) atTop (𝓝 0) := by
    refine squeeze_zero (fun i ↦ g.rank_nonneg (hY i) hU) hr ?_
    simpa only [zero_mul, add_zero] using (hε'.mul_const g.mass).add hε'
  refine ⟨xs, hw, ⟨C, hC, bound hU', fun i ↦ bound (hb' i)⟩, hr', ?_⟩
  refine squeeze_zero (fun i ↦ g.dSq_nonneg (hY i) hU) (fun i ↦
    ((bound (hb' i)).window (hY i)).dSq_upper ((bound hU').window hU) hC) ?_
  simpa only [mul_zero] using hr'.const_mul (2 * (C - 0))

end Flight

theorem updraft [RowAPI] [PeriodAPI] : Updraft := by
  intro p _ D _ _ _ U B hU hB hb
  obtain ⟨k, hk⟩ := PPower.exists_kill (p := p) (D := D)
  obtain ⟨xs, hw, _, _, h⟩ := Flight.dense hk hU hB hb
  exact ⟨Flight.band p, (mul_one (p : ℝ)).symm, rfl, xs, fun i n hn ↦ (hw i n hn).2, h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air
