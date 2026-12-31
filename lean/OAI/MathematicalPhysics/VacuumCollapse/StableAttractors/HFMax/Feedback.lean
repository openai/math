module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Lower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Reset -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Feedback solver

Process even internally very long sources by iterating the single-slab
reset of `Reset` (template solver of EBad.2). Use constant weighted budget
through time T, then add extra slabs with exponentially diminishing budget
once the source has stopped. This permits cutting the output to zero,
incurring only a negligible residual.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax

open scoped Accelerate FastAdditive

set_option autoImplicit false

open scoped Price VDom

open Wave Set Filter

variable {ι : Type}

local notation "Zone" => (Set (X 4))

variable [Fintype ι]

-- begin internal

section
open Topology
open Fourth.Twin (single single_sub single_eq_zero)

variable {j n : ℕ}

/-! ### Deterministic iteration -/

section
variable {D : Zone} {A : LinearEq ι}
  {γ S T M W P s p ρ : ℝ} {f g : Field ι} {B : ℝ → ℝ}

private lemma Jets.zero (hp : 0 ≤ P) : Jets n γ P (0 : Field ι) := by
  intro x w _
  rw [show pds w (0 : Field ι) x = 0 from pds_zero w, norm_zero]
  exact mul_nonneg (Real.exp_pos _).le hp

private lemma Jets.splice {g' : Field ι}
    (hg : Jets n γ P g) (hg' : Jets n γ p g') (le : p ≤ P)
    (hz : Ends univ g s) (hq : Quiet univ g' (s+1)) :
    Jets n γ P (g+g') := by
  intro x w hw
  rcases le_or_gt (x 0) s with h | h
  · have he : g+g' =ᶠ[𝓝 x] g :=
      (hq.before (h.trans_lt (lt_add_one s))).mono fun y hy => by
        rw [Pi.add_apply, hy, Pi.zero_apply, add_zero]
    rw [pds_congr w he]
    exact hg x w hw
  · have he : g+g' =ᶠ[𝓝 x] g' :=
      (hz.after h).mono fun y hy => by rw [Pi.add_apply, hy, Pi.zero_apply, zero_add]
    rw [pds_congr w he]
    exact (hg' x w hw).trans (mul_le_mul_of_nonneg_left le (Real.exp_pos _).le)

-- Extra decay of budget once past time T.

private def decay (ρ T t : ℝ) := Real.exp (ρ * min (T-t) 0)

private lemma decay_le (hr : 0 < ρ) (T t : ℝ) : decay ρ T t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le (min_le_right ..))

-- Cannot fall faster than factor two per slab.

private lemma decay_half (hw : 0 < W) (hr : 0 < ρ) (rate : ρ * W = Real.log 2)
    {t : ℝ} (ht : t ≤ s+W) :
    decay ρ T s ≤ 2 * decay ρ T t := by
  rw [decay, decay, ← Real.exp_log (by norm_num : (0:ℝ) < 2),
    ← Real.exp_add, ← rate, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by price! only [ht, hw]) hr.le)

/-- Invariant: single accumulated control and a current endpoint time.
Energy spends budget B at endpoint, 2M times that in between.
The control through n derivatives spends MP. All after exponential weighting. -/
private structure Stage (D : Zone) (A : LinearEq ι) (j : ℕ)
    (γ M P : ℝ) (B : ℝ → ℝ) (n : ℕ) (f : Field ι) (S : ℝ)
    (g : Field ι) (s : ℝ) : Prop where
  src : Source univ g (S+1)
  ends : Ends univ g s
  jets : Jets n γ (M*P) g
  endpoint : y D j (ret D A (f-g)) s ≤ Real.exp (γ*s) * B s
  bound (t : ℝ) : t ≤ s → y D j (ret D A (f-g)) t ≤ Real.exp (γ*t) * (M*(2*B t))

private lemma Stage.request (h : Stage D A j γ M P B n f S g s) (hf : Source D f S) :
    Source D (f-g) S :=
  hf.sub_global h.src (le_add_of_nonneg_right zero_le_one)

-- Fixed-step iteration reaches any window of width W.

private lemma reach {goal : ℝ → Prop} (hw : 0 < W)
    (base : ∀ s ≤ S, goal s) (step : ∀ s ≥ S, goal s → goal (s+W))
    (R : ℝ) :
    ∃ s ∈ Icc R (R+W), goal s := by
  rcases le_total R S with h | h
  · exact ⟨R, ⟨le_rfl, le_add_of_nonneg_right hw.le⟩, base R h⟩
  refine arch_up (fun r => ∃ s ∈ Icc r (r+W), goal s) h hw
    ⟨S, ⟨le_rfl, le_add_of_nonneg_right hw.le⟩, base S le_rfl⟩ ?_
  rintro x y lo le _ width ⟨s, ⟨xs, up⟩, old⟩
  rcases le_total y s with ys | sy
  · exact ⟨s, ⟨ys, up.trans (add_le_add le le_rfl)⟩, old⟩
  · exact ⟨s+W, ⟨width.trans (add_le_add xs le_rfl), add_le_add sy le_rfl⟩,
      step s (lo.trans xs) old⟩

/-- Reach a stage near any prescribed time, with budget exponentially
decaying after T. -/
private lemma run
    (ha : Regular D A) (hw : 0 < W) (hm : 0 ≤ M) (hp : 0 < P)
    (hf : Source D f S) (hend : Ends D f T)
    (rule : Reset D A j γ W M n)
    (feed : ∀ t, M * h D (j-1) f t ≤ Real.exp (γ*t)*P)
    (hr : 0 < ρ) (rate : ρ * W = Real.log 2) (R : ℝ) :
    ∃ s ∈ Icc R (R+W), ∃ g,
      Stage D A j γ M P (fun t => decay ρ T t * P) n f S g s := by
  let B t := decay ρ T t * P
  have pos t : 0 < B t := mul_pos (Real.exp_pos _) hp
  have small t : B t ≤ P := mul_le_of_le_one_left hp.le (decay_le hr _ _)
  change ∃ s ∈ _, ∃ g, Stage D A j γ M P B n f S g s
  refine reach (S := S) hw ?_ ?_ R
  · intro s le
    have quiet t (ht : t ≤ s) : y D j (ret D A (f-0)) t = 0 := by
      rw [sub_zero]
      exact (hf.quiet_ret ha).y ha.domain (c_past (hf.solves ha).smooth) le_rfl (ht.trans le)
    refine ⟨0, ⟨fun _ _ => contDiffAt_const, fun _ _ _ => rfl⟩,
      fun _ _ _ => rfl, .zero (by positivity), ?_, fun t ht => ?_⟩
    · rw [quiet s le_rfl]
      have := pos s
      positivity
    · rw [quiet t ht]
      have := pos t
      positivity

  -- Append one slab; through s, the new retarded solution agrees
  -- on D with the old one, since we have delay.
  rintro s hle ⟨g, old⟩
  have half {t : ℝ} (le : t ≤ s+W) : B s ≤ 2 * B t := by
    unfold B
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (decay_half hw hr rate le) hp.le
  have cheap := mul_le_mul_of_nonneg_left (small s) hm
  have req := old.request hf
  obtain ⟨v, hv, ev, jv, bound, endpt⟩ := rule _ _ _ _ req hle (pos s) old.endpoint (by
    intro t ht
    rw [h_congr ha.domain (c_past req.smooth) le_rfl (g := f) (by
      intro x hx tx
      rw [Pi.sub_apply, old.ends x trivial (tx.symm ▸ ht.1), sub_zero])]
    rcases le_total s T with le | le
    · simpa [B, decay, min_eq_right (sub_nonneg.mpr le)] using feed t
    rw [h_vanish (fun x hx tx => hend x hx (tx.symm ▸ le.trans ht.1)), mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (pos s).le)
  rw [sub_sub] at bound endpt
  refine ⟨g+v, ⟨?_, ?_⟩, ?_, old.jets.splice jv cheap old.ends hv.quiet,
    endpt.trans (mul_le_mul_of_nonneg_left
      ((div_le_iff₀' (by norm_num)).mpr (half le_rfl)) (Real.exp_pos _).le), ?_⟩
  · exact fun x hx => (old.src.smooth x hx).add (hv.smooth x hx)
  · intro x hx tx
    rw [Pi.add_apply, old.src.quiet x hx tx, hv.quiet x hx (by price only [tx, hle]), add_zero]
  · intro x hx tx
    rw [Pi.add_apply, old.ends x hx (by price only [tx, hw]), ev x hx tx, add_zero]
  · intro t ht
    rcases le_total t s with le | le
    · rw [← sub_sub, (delayed ha req hle hv).2.2 t le]
      exact old.bound t le
    · exact (bound t ⟨le, ht⟩).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (half ht) hm) (Real.exp_pos _).le)

end

/-! ### Applying the iteration -/

variable {D : ℋ Zone} {A : ℋ (LinearEq ι)}
  {γ S T : ℋ ℝ} {K : Scale} {b x : ℝ} {f : ℋ (Field ι)}

private lemma decay_negl {ρ : ℝ} (hr : 0 < ρ) {t : ℋ ℝ}
    (ht : Ev (T + Real.log K.val ^ 2 ≤ t)) :
    K.Negl (decay ρ T t) := by
  intro _ b _
  evt [ht, K.log_tendsto.eventually (eventually_ge_atTop (-b / ρ))] with ht hl
  rw [decay, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.rpow_def_of_pos K.pos, Real.exp_le_exp]
  have := Real.log_pos K.one_lt
  linear_combination
    ρ * min_le_left (T-t) 0 + ρ * ht + (Real.log K.val) * ((div_le_iff₀ hr).mp hl)

private lemma budget {M : ℋ ℝ}
    (hd : Ev (D ⊆ Cyl.tube 1))
    (hf : (view K D γ).Low (j-1) b f) (hm : K.Bd 0 M) :
    ∃ P : ℋ ℝ, K.Bd b P ∧
      Ev (0 < P ∧ ∀ t, M * h D (j-1) f t ≤ Real.exp (γ*t)*P) := by
  have hh (t : ℋ ℝ) := h_low_through hd (hf.restrict view_past) (t := t) (Ev.all le_rfl)
  obtain ⟨P, hp, hr⟩ := sup_exp (I := univ) (p := fun t => M * h D (j-1) f t)
    (K := K) (b := b) (γ := γ) (fun t _ => by vdom [hm, hh t])
  exact ⟨P, hp, hr.mono fun h => ⟨h.1, fun _ => h.2 _ trivial⟩⟩

private lemma from_jets {g : ℋ (Field ι)} {B : ℋ ℝ} {k : ℋ ℕ}
    (hb : K.Bd b B) (hk : ∀ i, Ev (i ≤ k))
    (hg : Ev (COn ⊤ g univ ∧ Jets k γ B g)) :
    (view K univ γ).Band 0 0 b g := by
  refine View.band_slow_iff.mpr fun n => View.Low.intro (fun _ _ =>
    .of_ev (hg.mono fun h => (h.1 _ trivial).lower le_top)) ?_
  intro w _ x _
  have h : Ev (‖pds w g x‖ ≤ Real.exp (γ*x 0)*B) := by
    evt [hg, hk w.length] with hg le
    exact hg.2 x w le
  change K.g.Dom _ (Real.exp (γ*x 0)*K.val^b)
  vdom [h, hb]

variable [DecidableEq ι]

/-! ### Cutting at the tail -/

omit [Fintype ι] [DecidableEq ι] in
private lemma tail_zero {u : Field ι} {Z : ℝ} {x : X 4} (le : Z ≤ x 0) :
    cut (Z-4) 1 u =ᶠ[𝓝 x] 0 :=
  cut_after zero_lt_one (by price only [le]) _

-- Uniform energy gives full band via Restore; cut solution in the
-- negligible tail to meet the support target.

private lemma finish {Z : ℋ ℝ} {u : ℋ (Field ι)}
    (ready : ∀ k ≥ j, Stable D A k γ)
    (hu : Ev (Solves D A u f))
    (hr : Ev (Retarded D u)) (hz : Ev (Ends D f Z))
    (ha : (View.of K D).Band (j-4) x 0 A)
    (hf : (view K D γ).Band (j-4) x b f)
    (hy : ∀ t : ℋ ℝ, Ev (t ≤ Z) →
      K.g.Dom (y D j u t) (Real.exp (γ*t)*K.val^b))
    (tail : ∀ (a : ℝ) (t : ℋ ℝ), Ev (t ∈ Icc (Z-4) Z) →
      K.g.Dom (y D j u t) (Real.exp (γ*t)*K.val^a)) :
    (view K D γ).Band (j-2) x b (cut (Z-4) 1 u) ∧
      (view K D γ).Null (f - single A (cut (Z-4) 1 u)) := by
  have hs := ready _ le_rfl
  have hj := hs.order
  have ha' : (View.of K (past D Z)).Band (j-4) x 0 A :=
    ha.restrict (view_past (γ := γ)).bare
  have ub := restore ready (hu.mono fun h => h.past) hr ha' (hf.restrict view_past) hy
  have vb := cut_band zero_lt_one ub (Z-4)
  have full : (view K D γ).Band (j-2) x b (cut (Z-4) 1 u) := by
    intro n p (hp : Ev (p ∈ D))
    rcases Ev.or_iff.mp (Ev.all (le_total (p 0) Z)) with le | le
    · exact vb n p (hp.and le)
    · exact Gauge.Sym.zero.congr (le.mono fun h => tail_zero h)

  -- On the whole past up through Z, this edit to the solution is
  -- negligible in values, thus by regularity renewal in all derivatives.
  have delta : (view K (past D Z) γ).Null (u - cut (Z-4) 1 u) := by
    refine hs.reg_past.null (ub.sub vb).cap ?_
    intro a p (hp : Ev (p ∈ past D Z))
    rcases Ev.or_iff.mp (Ev.all (le_total (p 0) (Z-4))) with le | le
    · apply Gauge.Dom.zero.congr
      evt [le]
      rw [Pi.sub_apply, (cut_before zero_lt_one le u).self_of_nhds, sub_self]
    · have sob : ordinary.Dom (u p) (y D j u (p 0)) :=
        value_y hs.geom (hu.mono fun h => h.past.smooth) hp (by omega)
      have sm := tail a (p 0) (le.and (hp.mono fun h => h.2))
      have χ : K.g.Dom (veil (Z-4) 1 p) 1 := by
        simpa using! (veil_band (d := View.all K _) (n := 0) (x := 0)
          (Z-4) zero_lt_one (Ev.all (le_refl 1))).low.bd p trivial
      change K.g.Dom (u p - veil (Z-4) 1 p • u p) (Real.exp (γ*p 0)*K.val^a)
      vdom [sob, sm, χ]

  refine ⟨full, hs.reg_view.null (hf.cap.sub (full.cap.single ha.cap)) ?_⟩
  intro a p (hp : Ev (p ∈ D))
  rcases Ev.or_iff.mp (Ev.all (le_total (p 0) Z)) with le | le
  · refine ((delta.single ha'.cap).bd a p (hp.and le)).congr ?_
    evt [hu, hp]
    rw [single_sub A ((hu.smooth _ hp).lower le_top)
      (((cut_c zero_lt_one hu.smooth) _ hp).lower le_top), hu.eqn hp]
    rfl
  · apply Gauge.Dom.zero.congr
    evt [hp, hz, le]
    rw [Pi.sub_apply, hz _ hp le, single_eq_zero A (tail_zero le), sub_self]

end

-- end internal

/-! ### Feedback -/

variable [DecidableEq ι]
  {D : ℋ Zone} {A : ℋ (LinearEq ι)} {j : ℕ} {γ T : ℋ ℝ}
  {K : Scale} {x b : ℝ} {f : ℋ (Field ι)}

/-- Solve on a template up to a slow, delayed control and negligible remainder
(`EBad.2`). The forcing can have arbitrarily long duration. -/
public theorem feedback {S : ℋ ℝ} (ready : ∀ k ≥ j, Stable D A k γ)
    (ha : (View.of K D).Band (j+5) x 0 A)
    (hf : (view K D γ).Band (j-1) x b f)
    (hi : Ev (COn ⊤ f D ∧ Quiet D f S ∧ Ends D f T)) :
    ∃ u g : ℋ (Field ι),
      Ev (COn ⊤ u univ ∧ COn ⊤ g univ ∧ Quiet univ u S ∧ Quiet univ g (S+1) ∧
        Ends univ u (T + Real.log K.val ^ 3) ∧ Ends univ g (T + Real.log K.val ^ 3)) ∧
      (view K D γ).Band (j-2) x b u ∧
      (view K univ γ).Band 0 0 b g ∧
      (view K D γ).Null (f - Fourth.Twin.single A u - g) := /-impl-/ by
  -- Choose slab parameters and iterate to a stopping time Z.
  have hs := ready j le_rfl
  have hi : Ev (Source D f S ∧ Ends D f T) :=
    hi.mono fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  obtain ⟨W, width, M, k, dm, hk, rule⟩ := hs.reset ha.low
  have hw : 0 < W := by price only [width]
  obtain ⟨P, dp, feed⟩ := budget hs.sub hf.low dm
  let ρ := Real.log 2 / W
  have hr : 0 < ρ := div_pos (Real.log_pos (by norm_num)) hw
  obtain ⟨Z, hZ⟩ := Ev.exists_iff.mp
    ((((hs.reg.and hi).and rule).and feed).mono fun ⟨⟨⟨ha, hf⟩, hw'⟩, feed⟩ =>
      run ha hw (zero_le_one.trans hw'.1) feed.1 hf.1 hf.2 hw'.2 feed.2
        hr (div_mul_cancel₀ _ hw.ne') (T + Real.log K.val ^ 2 + 4))
  obtain ⟨times, ex⟩ := Ev.and_iff.mp hZ
  obtain ⟨g, h⟩ := Ev.exists_iff.mp ex

  -- Read energy through Z, including a negligible tail.
  let v : ℋ (Field ι) := ret D A (f-g)
  have bound {a : ℝ} (t : ℋ ℝ) (ht : Ev (t ≤ Z)) (cheap : K.Bd (a-b) (decay ρ T t)) :
      K.g.Dom (y D j v t) (Real.exp (γ*t) * K.val ^ a) := by
    refine (y_of_le ((h.and ht).mono fun h => h.1.bound t h.2)).trans ?_
    vdom [dm, dp, cheap]
  have hy (t : ℋ ℝ) (ht : Ev (t ≤ Z)) :
      K.g.Dom (y D j v t) (Real.exp (γ*t)*K.val^b) := by
    refine bound t ht ?_
    vdom [Ev.all (decay_le hr T t), Ev.all (show 0 < decay ρ T t from Real.exp_pos _)]
  have tail (a : ℝ) (t : ℋ ℝ) (ht : Ev (t ∈ Icc (Z-4) Z)) :
      K.g.Dom (y D j v t) (Real.exp (γ*t)*K.val^a) := by
    refine bound t (ht.mono fun h => h.2) (decay_negl hr ?_ _)
    evt [times, ht]
    price only [times.1, ht.1]

  -- Cut solution v.
  have hv : Ev (Solves D A v (f-g) ∧ Source univ v S) := by
    evt [hi, h, hs.reg] with hi h ha
    exact ⟨(h.request hi.1).solves ha, (h.request hi.1).output ha⟩
  have bg : (view K univ γ).Band 0 0 b g :=
    from_jets (B := M*P) (by vdom [dm, dp]) hk
      (h.mono fun h => ⟨h.src.smooth, h.jets⟩)
  have bf : (view K D γ).Band (j-4) x b (f-g) :=
    (hf.lower (by omega)).sub (bg.of_slow.restrict (fun _ _ => ⟨Ev.all (mem_univ _), .refl⟩))
  have ends : Ev (Ends D (f-g) Z) := by
    evt [hi, h, times]
    intro p hp le
    rw [Pi.sub_apply, hi.2 _ hp (by price only [le, times.1]), h.ends _ trivial le, sub_self]
  obtain ⟨solve, src⟩ := Ev.and_iff.mp hv
  obtain ⟨band, null⟩ := finish ready solve
    (src.mono fun s => ⟨S, s.quiet.restrict (subset_univ _)⟩)
    ends (ha.lower (by omega)) bf hy tail

  refine ⟨cut (Z-4) 1 v, g, ?_, band, bg, null.congr (Ev.all (sub_right_comm ..))⟩
  evt [h, times, src, K.log_tendsto.eventually (eventually_ge_atTop (5+W))]
    with h times src hl
  have le : Z ≤ T + Real.log K.val ^ 3 := by
    have hsq := one_le_pow₀ (by price only [hl, hw] : 1 ≤ Real.log K.val) (n := 2)
    linear_combination times.2 + (4+W)*hsq + (Real.log K.val ^ 2)*hl
  refine ⟨cut_c zero_lt_one src.smooth, h.src.smooth, ?_, h.src.quiet,
    fun _ _ ht => (tail_zero (le.trans ht)).self_of_nhds, h.ends.later le⟩
  intro p hp ht
  rw [cut, src.quiet p hp ht, smul_zero]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax
