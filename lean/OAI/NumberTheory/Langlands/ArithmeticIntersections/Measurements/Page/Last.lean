module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Recovery
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.Subdivisions

/-!
# Last-digit cost on a patch

The sole remaining cost comes from upgrading the last polynomial.
First assume a uniform credit over a patch, then refine by lower steps
of the already achieved depth.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page

open Filter MeasureTheory Reading VerticalSystem
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
variable {N : Type} [Nontrivial N] [VerticalSystem]
local notation "R" => AinfC p
variable {a : Apt N} {t : ℝ} {r : Reading p X} {f : Plane → ℝ}

variable {w : Window p N} {L : Type} [Finite L] [Nonempty L] {s : w.State L} {x : L → X}

section
omit [Nontrivial N] [VerticalSystem] [Nonempty L]

lemma gap_sup (y z : w.State L) : w.gap s (y ⊔ z) ≤ w.gap s y + w.gap s z :=
  (w.gap_sup_increment ..).trans (add_le_add le_rfl (State.gapLim_mono le_sup_left le_rfl))

lemma gap_family {ι : Type} [Fintype ι] (y : ι → w.State L) :
    w.gap s (⨆ i, y i) ≤ ∑ i, w.gap s (y i) := by
  have e : ⨆ i, y i = (Finset.univ.sup y) := by simp [Finset.sup_eq_iSup]
  rw [e]
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty,Finset.sum_empty]
    exact (show w.gap s ⊥ = 0 from State.Free.of_le bot_le).le
  | insert i a h ih =>
    rw [Finset.sup_insert,Finset.sum_insert h]
    exact (gap_sup ..).trans (add_le_add le_rfl ih)

lemma gap_via (y : w.State L) {z : w.State L} (h : w.Free (s ⊔ y) z) :
    w.gap s z ≤ w.gap s y :=
  (h.gapLim_right _).trans_eq (State.gapLim_sup ..)

end

variable [VerticalSystem.Law] [DigitLaws] [ProfileAPI]

variable {k : ℕ} {y : X → AinfC p} {d : Patch}

lemma uniform (hx : w.Held s (0,t) x)
    (hprev : ∀ q ∈ d.cell, ENNReal.ofReal d.b ≤ (w.spectrum s).profile a t x (digit k y) q)
    {v} (hv : v ∈ Set.Icc 0 d.b)
    (hcur : ∀ q ∈ d.cell, ENNReal.ofReal v ≤ (w.spectrum s).profile a t x (digit (k+1) y) q) :
    w.gap s (w.pull x (w.test a t (digit (k+1) y) d.depth)) ≤
      (ENNReal.ofReal d.b - ENNReal.ofReal v) * Λ Plane d.cell := by
  obtain ⟨h,hr⟩ := (ready p (k+1) d.b).exists
  obtain ⟨z,hcl⟩ := exists_close h (k+1) y
  let u (i) : w.State L :=
    fun n => (upgrade (w.c n) (program p X d.chart h (k+1) i) a t z (rate p h i * d.b)).pull x
  refine (gap_via (u k) ?_).trans ?_
  · have hu (i) (hi : i < k + 1) : w.Free (s ⊔ u k) (u i) := by
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi
      · exact State.Free.of_le le_sup_right
      have g : w.Free s (u i) :=
        (free_upgrade_iff w.hU).mpr ⟨w.held_iff.mp hx,
          (decode _ _ _ hx hcl (Nat.le_succ k) hr).mp hprev i hi⟩
      exact g.mono le_sup_left le_rfl
    have hx' := hx.mono (State.Free.of_le (le_sup_left (b:=u k)))
    rw [window_perfect _ _ (valid_digit ..),d.accepts]
    exact ⟨hx',(decode _ _ _ hx' hcl le_rfl hr).mpr
      (fun i hi => detect_upgrade w.hU (hu i hi))⟩
  · have g := (decode _ _ _ hx hcl le_rfl (hr.mono hv.2)).mp hcur k (Nat.lt_succ_self k)
    refine (gap_upgrade (hU:=w.hU) (w.held_iff.mp hx) g _).trans_eq ?_
    rw [← mul_sub, ENNReal.ofReal_mul (rate_pos ..).le, ENNReal.ofReal_sub _ hv.1,
      mul_comm (ENNReal.ofReal (rate p h k)), mul_assoc]
    exact congrArg (_ * ·) (panel_mass ..)

lemma refined_step (hx : w.Held s (0,t) x)
    (hprev : ∀ q ∈ d.cell, ENNReal.ofReal d.b ≤ (w.spectrum s).profile a t x (digit k y) q)
    {u} (hu : hull u ≤ (w.spectrum s).profile a t x (digit (k+1) y)) :
    w.gap s (w.pull x (w.test a t (digit (k+1) y) d.depth)) ≤
      ∫⁻ q, d.val q - hull u q ∂Λ Plane := by
  obtain ⟨v,hv,hr⟩ := subdivide d.cell d.nn u
  let e (i : v) : Patch := ⟨d.chart.sub (hv.le_of_mem i.property),d.b,d.nn⟩
  let z (i) := w.pull x (w.test a t (digit (k+1) y) (e i).depth)
  let s' := s ⊔ ⨆ i, z i
  refine (gap_via (⨆ i, z i) ?_).trans ((gap_family z).trans ?_)
  · rw [window_perfect _ _ (valid_digit ..)]
    refine ⟨hx.mono (State.Free.of_le le_sup_left),
      (w.spectrum s').profile_glue (valid_digit ..) d.isDepth ?_⟩
    rw [ae_Λ]
    filter_upwards [hv.cover] with q hq
    by_cases h : q ∈ d.cell
    · obtain ⟨i,hi,hqi⟩ := hq h
      let j : v := ⟨i,hi⟩
      have g : w.Free s' (z j) := State.Free.of_le ((le_iSup z j).trans le_sup_right)
      rw [d.on h]
      exact ((e j).accepts .. |>.mp ((window_perfect _ _ (valid_digit ..) (e j) w s' x).mp g)).2 q hqi
    · simp [d.off h]
  · have hm (i : v) : MeasurableSet (i.val : Set Plane) := i.val.isOpen.measurableSet
    have hd (i j : v) (h : i ≠ j) : Disjoint (i.val : Set Plane) (j.val : Set Plane) :=
      Set.disjoint_left.mpr fun _ h1 h2 =>
        h (Subtype.ext (hv.unique i.property j.property h1 h2))
    refine le_trans ?_ (setLIntegral_le_lintegral (⋃ i : v, (i.val : Set Plane)) _)
    rw [lintegral_iUnion hm hd,tsum_fintype]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨r,hri,he⟩ := hr i.val i.property
    have hsub := hv.le_of_mem i.property
    refine (uniform (d:=e i) hx (fun q hq => hprev q (hsub hq))
      hri (fun q hq => (he q hq).le.trans ((min_le_right ..).trans (hu q)))).trans_eq ?_
    change _ * Λ Plane ↑i.val = _
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun (hm i) (fun q hq => ?_)
    rw [he q hq,Patch.val,d.on (hsub hq)]
    change ENNReal.ofReal d.b - _ = _
    simp [tsub_min]

lemma last (hx : w.Held s (0,t) x)
    (hprev : ∀ q ∈ d.cell, ENNReal.ofReal d.b ≤ (w.spectrum s).profile a t x (digit k y) q) :
    w.gap s (w.pull x (w.test a t (digit (k+1) y) d.depth)) ≤
      ∫⁻ q, d.val q - (w.spectrum s).profile a t x (digit (k+1) y) q ∂Λ Plane := by
  obtain ⟨u,hu⟩ := exists_wave ((w.spectrum s).profile_lsc a t x (valid_digit (k+1) y))
  have hi : (∫⁻ q, d.val q - 0 ∂Λ Plane) ≠ ∞ := by
    have eq : d.val = (d.cell : Set Plane).indicator (fun _ => ENNReal.ofReal d.b) := by
      funext q
      by_cases h : q ∈ (d.cell : Set Plane)
      · rw [Patch.val,d.on h,Set.indicator_of_mem h]
      · rw [Patch.val,d.off h,Set.indicator_of_notMem h,ENNReal.ofReal_zero]
    simp only [eq,tsub_zero,lintegral_indicator d.cell.isOpen.measurableSet,setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top d.chart.mass_lt.ne
  have h := hu.deficit (b:=d.val) (g:=fun _ => 0) (Measure.AbsolutelyContinuous.refl _)
    d.isDepth.measurable_ofReal measurable_const (fun _ => ENNReal.ofReal_ne_top) hi
  simp only [max_eq_right zero_le] at h
  exact ge_of_tendsto' h (fun n => refined_step hx hprev (hu.le n))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page
