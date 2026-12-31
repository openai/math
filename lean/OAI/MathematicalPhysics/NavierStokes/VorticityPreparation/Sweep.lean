module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Play
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Delivery

/-! # Sweep a grid of lens loops

Chain the motions at a grid of longitude shifts and/or axis choices,
with equal durations as in Paper I's calibration construction.
The key effect on measurements depending only on the instantaneous
map (not e.g. velocity): after time integration it's just as if we
averaged over the grid *at each time*.
-/

open OAI.Analysis.Fourier.Quadrature OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric

namespace VorticityPreparation.Quads

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {f : ℝ → E}

lemma norm_avg_le {B : ℝ} (h : ∀ t, ‖f t‖ ≤ B) : ‖Trapezoidal.avg n f‖ ≤ B := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [Trapezoidal.avg] using (norm_nonneg _).trans (h 0)
  rw [Trapezoidal.avg, norm_smul, Real.norm_of_nonneg
    (by positivity), inv_mul_le_iff₀ (by positivity)]
  simpa using norm_sum_le_of_le Finset.univ (f := fun k : Fin n => f ((k : ℝ) / n))
    (n := fun _ => B) (fun _ _ => h _)

lemma avg_const (hn : 0 < n) (x : E) : Trapezoidal.avg n (fun _ => x) = x := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp [Trapezoidal.avg, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, this]

lemma avg_sub (n : ℕ) (f g : ℝ → E) :
    Trapezoidal.avg n (fun t => f t - g t) = Trapezoidal.avg n f - Trapezoidal.avg n g := by
  simp [Trapezoidal.avg, Finset.sum_sub_distrib, smul_sub]

lemma avg_mono {f g : ℝ → ℝ} (h : ∀ s, f s ≤ g s) : Trapezoidal.avg n f ≤ Trapezoidal.avg n g := by
  simp only [Trapezoidal.avg, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => h _)) (by positivity)

lemma avg_smul (n : ℕ) (a : ℝ) (f : ℝ → E) :
    Trapezoidal.avg n (fun t => a • f t) = a • Trapezoidal.avg n f := by
  simp only [Trapezoidal.avg, ← Finset.smul_sum]
  exact smul_comm _ _ _

lemma avg_smul_const (n : ℕ) (f : ℝ → ℝ) (x : E) :
    Trapezoidal.avg n (fun t => f t • x) = Trapezoidal.avg n f • x := by
  simp only [Trapezoidal.avg, ← Finset.sum_smul, smul_assoc]

lemma avg_comm (m n : ℕ) (f : ℝ → ℝ → E) :
    Trapezoidal.avg m (fun t => Trapezoidal.avg n (f t)) =
      Trapezoidal.avg n (fun s => Trapezoidal.avg m (fun t => f t s)) := by
  simp only [Trapezoidal.avg, ← Finset.smul_sum]
  rw [Finset.sum_comm, smul_comm]

lemma continuous_avg {f : ℝ → ℝ → E} (hc : ∀ s, Continuous (f s)) :
    Continuous (fun t => Trapezoidal.avg n (fun s => f s t)) :=
  continuous_const.smul (continuous_finsetSum _ (fun _ _ => hc _))

lemma avg_intervalIntegral {f : ℝ → ℝ → E} (hc : ∀ s, Continuous (f s)) (a b : ℝ) :
    Trapezoidal.avg n (fun s => ∫ t in a..b, f s t) =
      ∫ t in a..b, Trapezoidal.avg n (fun s => f s t) := by
  rw [Trapezoidal.avg, ← intervalIntegral.integral_finsetSum
    (fun _ _ => (hc _).intervalIntegrable ..),
    ← intervalIntegral.integral_smul]
  rfl

end VorticityPreparation.Quads

namespace VorticityPreparation.LocalizedVorticity.Lens

variable {E : Type} [NormedAddCommGroup E]

/-- Observation of the motion, depending only on the instantaneous
map on a certain set. -/
structure Sensor (A : Set R3) (f : Motion → ℝ → E) : Prop where
  continuous (F) : Continuous (f F)
  local_eq {F G : Motion} {t u} : EqOn (F t) (G u) A → f F t = f G u

namespace Sensor

open intervalIntegral
variable [NormedSpace ℝ E] {A : Set R3} {f : Motion → ℝ → E} {a b : ℝ} {F G : Motion}

lemma retime_part (h : Sensor A f) (hab : a < b)
    (he : ∀ t ∈ Icc a b, EqOn (F t) (G ((t - a) / (b - a))) A)
    {c : ℝ} (hc : c ∈ Icc a b) :
    ∫ t in a..c, f F t = (b - a) • ∫ t in (0 : ℝ)..(c - a) / (b - a), f G t := by
  calc
    _ = ∫ t in a..c, f G ((t - a) / (b - a)) := integral_congr (by
      rw [uIcc_of_le hc.1]
      exact fun t ht => h.local_eq (he _ ⟨ht.1, ht.2.trans hc.2⟩))
    _ = _ := by
      rw [integral_comp_sub_right (fun t => f G (t / (b - a))),
        integral_comp_div (f G) (sub_pos.mpr hab).ne', sub_self, zero_div]

lemma retime (h : Sensor A f) (hab : a < b)
    (he : ∀ t ∈ Icc a b, EqOn (F t) (G ((t - a) / (b - a))) A) :
    ∫ t in a..b, f F t = (b - a) • ∫ t in (0 : ℝ)..1, f G t := by
  rw [h.retime_part hab he ⟨hab.le, le_rfl⟩, div_self (sub_pos.mpr hab).ne']

end Sensor

open Quads

open intervalIntegral in
/-- A signal of a given strength at least on tip is detectable by integration. -/
lemma Loop.integral_tip {f : ℝ → ℝ} {a : ℝ} (hc : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (ht : ∀ t ∈ Loop.tip, a ≤ f t) :
    1 / 10 * a ≤ ∫ t in (0 : ℝ)..1, f t := by
  rw [show (1 / 10 : ℝ) = 11 / 20 - 9 / 20 by norm_num, ← smul_eq_mul, ← integral_const]
  refine (integral_mono_on (by norm_num) intervalIntegrable_const
    (hc.intervalIntegrable ..) ht).trans ?_
  exact integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
    (.of_forall hn) (hc.intervalIntegrable ..)

/-- Loop with a control budget for use in the prescription rig. -/
structure ClosedLoop (r : Rig) (P : ℝ) (F : Motion) : Prop where
  sealed : r.Seal P F
  endpoint : F 1 = id

section chain

private structure Splice (T : ℕ → ℝ) (M : ℕ → Motion) (n : ℕ) (F : Motion) : Prop where
  slot (j) : j < n → ∀ t ∈ Icc (T j) (T (j + 1)), F t = M j ((t - T j) / (T (j + 1) - T j))
  before (t) : t ≤ T 0 → F t = id
  after (t) : T n ≤ t → F t = id

variable {p : Cell} {r : Rig}

lemma ClosedLoop.mono {P Q : ℝ} {F : Motion} (h : ClosedLoop r P F) (hr : r.Good p) (hpq : P ≤ Q) :
    ClosedLoop r Q F :=
  ⟨Rig.Seal.mono hr h.sealed hpq, h.endpoint⟩

private theorem splice {T : ℕ → ℝ} {M : ℕ → Motion} {n : ℕ} {P Q : ℝ}
    (hr : r.Good p) (hp : 1 ≤ P) (hq : 1 ≤ Q)
    (h0 : 0 ≤ T 0) (h1 : T n ≤ 1)
    (hd : ∀ j < n, Q⁻¹ ≤ T (j + 1) - T j)
    (hm : ∀ j < n, ClosedLoop r P (M j)) :
    ∃ F, ClosedLoop r (P * Q) F ∧ Splice T M n F := by
  have hc : Motion.IsChain T M n :=
    ⟨fun j hj => sub_pos.mp ((inv_pos.mpr (zero_lt_one.trans_le hq)).trans_le (hd j hj)),
      fun j hj => (hm j hj).sealed.move⟩
  have he : ∀ j ≤ n, ∀ t, Motion.endpoints M j t = id := by
    intro j hj t
    induction j with
    | zero => rfl
    | succ j ih =>
      funext x
      rw [Motion.endpoints, Motion.trans_apply, ih (by omega), Motion.freeze_apply,
        (hm j hj).endpoint]; rfl
  refine ⟨_, ⟨Rig.Seal.chain hr hp hq h0 h1 hd (fun j hj => (hm j hj).sealed), ?_⟩, ?_⟩
  · exact (hc.after h1).trans (he n le_rfl 1)
  · refine ⟨?_, fun _ => hc.before, fun t ht => (hc.after ht).trans (he n le_rfl t)⟩
    intro j hj t ht
    rw [hc.on hj ht]
    funext x
    rw [Motion.trans_apply, he j hj.le]; rfl

end chain

variable {p : Cell} {r : Rig} {P : ℝ}

structure GridTour (M : ℝ → Motion) (n : ℕ) (F : Motion) : Prop where
  visit (t : ℝ) : ∃ s u, F t = M s u
  measure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {A : Set R3} {f : Motion → ℝ → E} :
    Sensor A f →
    ∫ t in (0 : ℝ)..1, f F t = ∫ t in (0 : ℝ)..1, Trapezoidal.avg n (fun s => f (M s) t)

theorem gridTour {M : ℝ → Motion} {n : ℕ}
    (hr : r.Good p) (hn : 0 < n) (hm : ∀ s, ClosedLoop r P (M s)) :
    ∃ F, ClosedLoop r (P * n) F ∧ GridTour M n F := by
  let T (j : ℕ) : ℝ := j / n
  have hd (j : ℕ) : T (j + 1) - T j = (n : ℝ)⁻¹ := by simp [T, add_div]
  have hi (j : ℕ) : T j < T (j + 1) := by rw [← sub_pos, hd]; positivity
  have h0 : 0 = T 0 := by simp [T]
  have h1 : 1 = T n := (div_self (by positivity)).symm
  obtain ⟨F, hF, ht⟩ := splice (M := M ∘ T) hr ((hm 0).sealed.one_le)
    (show 1 ≤ (n : ℝ) by exact_mod_cast hn)
    h0.le h1.ge (fun j _ => (hd j).ge) (fun j _ => hm _)
  refine ⟨F, hF, ?_, ?_⟩
  · intro t
    rcases Motion.chain_cases T n t with h | h | ⟨j, hj, h⟩
    · exact ⟨0, 1, by rw [ht.before t h, (hm 0).endpoint]⟩
    · exact ⟨0, 1, by rw [ht.after t h, (hm 0).endpoint]⟩
    · exact ⟨T j, _, ht.slot j hj t h⟩
  · intro E _ _ A f hf
    calc
      _ = ∫ t in T 0..T n, f F t := by rw [← h0, ← h1]
      _ = _ := by
        rw [← intervalIntegral.sum_integral_adjacent_intervals
          (fun _ _ => (hf.continuous F).intervalIntegrable ..),
          ← avg_intervalIntegral (fun s => hf.continuous (M s)), Trapezoidal.avg,
          ← Fin.sum_univ_eq_sum_range, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have h := hf.retime (hi j)
          (fun t ht' _ _ => congrFun (ht.slot j j.isLt t ht') _)
        rw [hd] at h
        exact h

/-- Sweep over choices of axes and longitude shifts. -/
structure Sweep (L : Loop) (axes : ℝ → Axes) (m n : ℕ) (F : Motion) : Prop where
  visit (t : ℝ) : ∃ s σ u, F t = L.run (axes s) σ u
  measure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {A : Set R3} {f : Motion → ℝ → E} :
    Sensor A f →
    ∫ t in (0 : ℝ)..1, f F t =
      ∫ t in (0 : ℝ)..1, Trapezoidal.avg m
        (fun s => Trapezoidal.avg n (fun σ => f (L.run (axes s) σ) t))

section

variable {L : Loop} {k : Kind} {R S : ℝ} {axes : ℝ → Axes} {m n : ℕ}

theorem exists_sweep (hr : r.Good p) (hl : L.Sound p r k R S P)
    (ha : ∀ s, Proper (axes s)) (hm : 0 < m) (hn : 0 < n) :
    ∃ F, ClosedLoop r (S * n * m) F ∧ Sweep L axes m n F := by
  choose M hM ht using fun s => gridTour (M := L.run (axes s)) hr hn
    (fun σ => ⟨hl.path _ (ha s) σ, hl.closed _ (ha s) σ⟩)
  obtain ⟨F, hF, h⟩ := gridTour hr hm hM
  refine ⟨F, hF, ?_, ?_⟩
  · intro t
    obtain ⟨s, v, hv⟩ := h.visit t
    obtain ⟨σ, u, hu⟩ := (ht s).visit v
    exact ⟨s, σ, u, hv.trans hu⟩
  · intro E _ _ A f hf
    rw [h.measure hf, ← avg_intervalIntegral (fun s => hf.continuous (M s)),
      ← avg_intervalIntegral (fun s => continuous_avg
        (fun σ => hf.continuous (L.run (axes s) σ)))]
    exact congrArg (Trapezoidal.avg m) (funext fun s => (ht s).measure hf)

lemma Sweep.view {F G : Motion} {t u : ℝ} {A : Set R3} {P' : ℝ}
    (h : Sweep L axes m n F)
    (hp : StrokeSize p) (hl : L.Sound p r k R S P) (ha : ∀ s, Proper (axes s))
    (hP : P ≤ P') (hA : A ⊆ closedBall 0 R) (he : G t = F u) :
    ∃ q : Depth, q.View p k P' A G t r.side := by
  obtain ⟨s, σ, v, hv⟩ := h.visit u
  exact ⟨_, Depth.View.view_mono hp (hl.view _ (ha s) σ v) hP hA (he.trans hv)⟩

end

/-- Two loops compressed into consecutive slots. -/
structure LoopPair (W S : Motion) (d e : ℝ) (F : Motion) : Prop where
  d_pos : 0 < d
  e_pos : 0 < e
  fit : d + e = 1
  first : ∀ t ≤ d, F t = W (t / d)
  last : ∀ t, d ≤ t → F t = S ((t - d) / e)

variable {W S F : Motion} {d e : ℝ}

theorem exists_pair {Q : ℝ} (hr : r.Good p)
    (hw : ClosedLoop r P W) (hs : ClosedLoop r P S) (hq : 1 ≤ Q)
    (hd : Q⁻¹ ≤ d) (he : Q⁻¹ ≤ e) (hfit : d + e = 1) :
    ∃ F, ClosedLoop r (P * Q) F ∧ LoopPair W S d e F := by
  have h := inv_pos.mpr (zero_lt_one.trans_le hq)
  have hd' := h.trans_le hd
  have he' := h.trans_le he
  let T : ℕ → ℝ
    | 0 => 0
    | 1 => d
    | _ => d + e
  let M : ℕ → Motion
    | 0 => W
    | _ => S
  have hdur : ∀ j < 2, Q⁻¹ ≤ T (j + 1) - T j := by
    rintro (_ | _ | j) hj
    · simpa [T] using hd
    · simpa [T] using he
    · omega
  obtain ⟨F, hF, hf⟩ := splice (n := 2) (M := M) hr hw.sealed.one_le hq
    (show 0 ≤ T 0 from le_rfl)
    (show T 2 ≤ 1 from hfit.le) hdur (by rintro (_ | j) _; exact hw; exact hs)
  refine ⟨F, hF, hd', he', hfit, ?_, ?_⟩
  · intro t ht
    rcases le_total t 0 with h0 | h0
    · rw [hf.before _ h0, hw.sealed.move.start _ (div_nonpos_of_nonpos_of_nonneg h0 hd'.le)]
    · simpa [T, M] using hf.slot 0 (by decide) t ⟨h0, ht⟩
  · intro t ht
    rcases le_total t (d + e) with h2 | h2
    · simpa [T, M] using hf.slot 1 (by decide) t ⟨ht, h2⟩
    · have : 1 ≤ (t - d) / e := (one_le_div he').mpr (le_sub_iff_add_le'.mpr h2)
      rw [hf.after _ h2, hs.sealed.move.stop _ this, hs.endpoint]

namespace LoopPair

open intervalIntegral
variable [NormedSpace ℝ E] {A : Set R3} {f : Motion → ℝ → E}

lemma measure_first (h : LoopPair W S d e F) (hf : Sensor A f) :
    ∫ t in (0 : ℝ)..d, f F t = d • ∫ t in (0 : ℝ)..1, f W t := by
  rw [hf.retime (G := W) h.d_pos, sub_zero]
  intro t ht
  rw [h.first t ht.2, sub_zero, sub_zero]
  exact fun _ _ => rfl

lemma measure (h : LoopPair W S d e F) (hf : Sensor A f) :
    ∫ t in (0 : ℝ)..1, f F t =
      d • (∫ t in (0 : ℝ)..1, f W t) +
      e • (∫ t in (0 : ℝ)..1, f S t) := by
  have hi := (hf.continuous F).intervalIntegrable (μ := MeasureTheory.volume)
  have he := sub_eq_of_eq_add' h.fit.symm
  rw [← integral_add_adjacent_intervals (hi _ d) (hi ..),
    h.measure_first hf, hf.retime (G := S) (sub_pos.mp (h.e_pos.trans_eq he.symm)), he]
  intro t ht
  rw [h.last t ht.1, he]
  exact fun _ _ => rfl

end LoopPair

end VorticityPreparation.LocalizedVorticity.Lens

end

end OAI.MathematicalPhysics.NavierStokes
