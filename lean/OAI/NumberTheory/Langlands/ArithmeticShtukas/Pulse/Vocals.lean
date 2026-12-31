module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.PitchAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Regret
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.AugCost
import OAI.NumberTheory.Langlands.EN.Solar.SolarJ
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.CubeOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Parts
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Voice
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.WatchOps

/-!
# Recovery from bounded regret
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN _root_.Filter Topology

variable {K : LabelKit} {V : Type} {W : World K V} {A : Lab K}

/-- Rays emanating from zero with speed σ. We don't stipulate value at 0. -/
structure Fan (z : ℝ → ∀ i, State (W.loc i) A) (σ : ℝ) : Prop where
  norm {t} (ht : 0 < t) (i) : dist (z t i) 0 = t*σ
  step {s t} (hs : 0 < s) (hst : s ≤ t) (i) : dist (z s i) (z t i) ≤ (t-s)*σ

variable [Fintype V] [WorldLaw W]
open WorldLaw

lemma score_valid : (choir W.wt).Valid W.wt := choir_valid wt_nonneg

lemma regret_nonneg (z : ∀ i, State (W.loc i) A) : 0 ≤ regret W z :=
  sub_nonneg.mpr ((W.goodHeight A).norm_hn_aug score_valid z)

lemma continuous_regret {X : Type*} [TopologicalSpace X] {z : X → ∀ i, State (W.loc i) A}
    (hz : ∀ i, Continuous fun x => z x i) : Continuous fun x => regret W (z x) :=
  (continuous_finsetSum _ fun i _ => continuous_const.mul ((hz i).dist continuous_const)).sub
    (((W.goodHeight A).continuous_hn_aug score_valid hz).dist continuous_const)

namespace Fan

variable {z : ℝ → ∀ i, State (W.loc i) A} {σ : ℝ} (h : Fan z σ)
variable {s t : ℝ}

include h in
lemma mono (hs : 0 < s) (hst : s ≤ t) : regret W (z s) ≤ regret W (z t) := by
  have aux (a b c d : ℝ) : a - b ≤ c - d ↔ d - b ≤ c - a := by
    constructor <;> intro <;> linarith
  rw [regret, regret, aux, ← Finset.sum_sub_distrib]
  calc
    _ ≤ dist (combine W (z s)) (combine W (z t)) := by
      rw [dist_comm (combine W (z s)) (combine ..)]
      exact sub_le_iff_le_add.mpr (dist_triangle ..)
    _ ≤ _ := (show dist (combine W (z s)) (combine W (z t)) ≤ ∑ i, W.wt i * dist (z s i) (z t i)
      from W.dist_minimizer_le score_valid _ _).trans <| Finset.sum_le_sum fun i _ => by
        rw [← mul_sub, h.norm (hs.trans_le hst), h.norm hs, ← sub_mul]
        exact mul_le_mul_of_nonneg_left (h.step hs hst i) (wt_nonneg i)

/-- Champion budget tests at all shorter times. -/
def deficit (W : World K V) (σ : ℝ) (z : ℝ → ∀ i, State (W.loc i) A)
    (s : ℝ) (x : State W.gen A) (i : V) : ℝ :=
  s * σ ^ 2 - (W.sun i).J x (z s i)

structure Champion (W : World K V) (σ : ℝ) (z : ℝ → ∀ i, State (W.loc i) A)
    (B s : ℝ) (x : State W.gen A) : Prop where
  norm : dist x 0 ≤ σ
  cost : W.height x ≤ ↑(2*σ*B - ∑ i, W.wt i * deficit W σ z s x i)

variable {x : State W.gen A}

omit [Fintype V] in
include h in
lemma deficit_nonneg (hx : dist x 0 ≤ σ) (hs : 0 < s) (i) : 0 ≤ deficit W σ z s x i := by
  rw [deficit, sub_nonneg]
  exact ((le_abs_self _).trans ((W.sun i).abs_J ..)).trans <|
    (mul_le_mul_of_nonneg_right hx dist_nonneg).trans_eq (by rw [h.norm hs]; ring)

omit [Fintype V] [WorldLaw W] in
include h in
lemma deficit_shorten (hs : 0 < s) (hst : s ≤ t) (i) :
    deficit W σ z s x i ≤ s/t * deficit W σ z t x i := by
  have ht := hs.trans_le hst
  have nn : 0 ≤ s/t := by positivity
  have le := (div_le_one ht).mpr hst
  have e : z s i = interp 0 (z t i) (s/t) := by
    apply eq_interp nn le
    · rw [h.norm hs, dist_comm, h.norm ht]
      exact le_of_eq (by field_simp)
    · refine (h.step hs hst i).trans_eq ?_
      rw [dist_comm, h.norm ht]
      field_simp
  have H := (W.sun i).J_interp_right x 0 (z t i) nn le
  rw [← e, Solar.J_zero_right, mul_zero, zero_add] at H
  rw [deficit, deficit, mul_sub, ← mul_assoc, div_mul_cancel₀ _ ht.ne']
  gcongr

variable {B : ℝ}

omit [WorldLaw W] in
lemma champion_iff :
    Champion W σ z B s x ↔ dist x 0 ≤ σ ∧
      W.cost (choir W.wt) (z s) x ≤ ↑(2*σ*B - (∑ i, W.wt i) * s * σ ^ 2 : ℝ) := by
  change _ ↔ _ ∧ W.height x - ↑(∑ i, W.wt i * (W.sun i).J x (z s i)) ≤ _
  rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
      ← EReal.coe_add, show ∀ a b c : ℝ, a - b + c = a - (b - c) by intros; ring, mul_assoc (∑ i, W.wt i), Finset.sum_mul,
      ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact ⟨fun a => ⟨a.norm, a.cost⟩, fun a => ⟨a.1,a.2⟩⟩

lemma closed : IsClosed {x | Champion W σ z B s x} := by
  simp_rw [champion_iff]
  exact (isClosed_le (continuous_id.dist continuous_const) continuous_const).inter
    ((W.good_cost score_valid _).lsc.isClosed_preimage _)

include h in
lemma shorten (hx : Champion W σ z B t x) (hs : 0 < s) (hst : s ≤ t) :
    Champion W σ z B s x where
  norm := hx.norm
  cost := hx.cost.trans <| EReal.coe_le_coe <| sub_le_sub_left
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((h.deficit_shorten hs hst i).trans <| mul_le_of_le_one_left
        (h.deficit_nonneg hx.norm (hs.trans_le hst) i)
        ((div_le_one (hs.trans_le hst)).mpr hst)) (wt_nonneg i)) _

def star (W : World K V) (z : ℝ → ∀ i, State (W.loc i) A) (s : ℝ) :=
  dilate (((∑ i, W.wt i)*s)⁻¹) (combine W (z s))

private lemma optics {L n : ℝ} (hL : 0 < L) (nn : 0 ≤ n)
    (lo : 0 ≤ L*σ - n) (hi : L*σ - n ≤ B) :
    L⁻¹ * n ≤ σ ∧ L⁻¹ * -(n^2) ≤ 2*σ*B - L*σ^2 := by
  rw [inv_mul_le_iff₀ hL, inv_mul_le_iff₀ hL]
  exact ⟨by linarith, by
    nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ L*σ by linarith), sq_nonneg (L*σ-n)]⟩

variable (wp : 0 < ∑ i, W.wt i) (bound : ∀ t, 0 < t → regret W (z t) ≤ B)
include h wp bound

lemma star_champion (hs : 0 < s) : Champion W σ z B s (star W z s) := by
  have p := mul_pos wp hs
  rw [champion_iff, star, dist_dilate_zero _ (by positivity),
      (W.good_cost score_valid _).hom _ (by positivity), (W.isHN score_valid (z s)).value,
      ← EReal.coe_mul, EReal.coe_le_coe_iff]
  have e : regret W (z s) = (∑ i, W.wt i) * s * σ - dist (combine W (z s)) 0 := by
    simp [regret, h.norm hs, ← Finset.sum_mul, mul_assoc]
  exact optics p dist_nonneg (e ▸ regret_nonneg _) (e ▸ bound s hs)

lemma tight (hs : 0 < s) (hx : Champion W σ z B s x) :
    dist x (star W z s) ^ 2 ≤ 4*σ*B / ((∑ i, W.wt i)*s) := by
  have a := (W.isHN score_valid (z s)).support x |>.trans ((champion_iff.mp hx).2)
  have p := mul_pos wp hs
  rw [dist_sq_eq]
  calc
    _ ≤ σ^2 + σ^2 + 2*((2*σ*B - (∑ i, W.wt i)*s*σ^2) / ((∑ i, W.wt i)*s)) := by
      rw [sub_eq_add_neg, ← mul_neg]
      refine add_le_add (add_le_add (pow_le_pow_left₀ dist_nonneg hx.norm _)
        (pow_le_pow_left₀ dist_nonneg (h.star_champion wp bound hs).norm _)) ?_
      rw [star, pairing_dilate_right _ _ (by positivity), ← mul_neg,
        div_eq_inv_mul]
      rw [EReal.coe_le_coe_iff] at a
      gcongr
    _ = _ := by field_simp; ring

lemma champion_all : ∃ x, ∀ s > 0, Champion W σ z B s x := by
  have tail (s) (hs : 0 < s) : ∀ᶠ t in atTop, Champion W σ z B s (star W z t) := by
    filter_upwards [eventually_ge_atTop s] with t hst
    exact h.shorten (h.star_champion wp bound (hs.trans_le hst)) hs hst
  have c : Cauchy (map (star W z) atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε he
    have g : Tendsto (fun s => 4*σ*B / ((∑ i, W.wt i)*s)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop wp)
    obtain ⟨s,hs,small⟩ := ((eventually_gt_atTop (0 : ℝ)).and (g.eventually
      (gt_mem_nhds (show 0 < (ε/2)^2 by positivity)))).exists
    have tight' (x) (hx : Champion W σ z B s x) : dist x (star W z s) < ε/2 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) ((h.tight wp bound hs hx).trans_lt small)
    exact ⟨{x | Champion W σ z B s x}, tail s hs, fun x hx y hy =>
      (dist_triangle_right x y (star W z s)).trans_lt <| by
        simpa using add_lt_add (tight' x hx) (tight' y hy)⟩
  exact ⟨_, fun s hs => closed.mem_of_tendsto (f := star W z) c.le_nhds_lim (tail s hs)⟩

omit wp in
lemma recover [Nonempty V] (pos : ∀ i, 0 < W.wt i) :
    ∃ x, W.height x ≤ ↑(2*σ*B : ℝ) ∧ ∀ i, ∀ s > 0, W.sun i (dilate s x) = z s i := by
  obtain ⟨x,hx⟩ := h.champion_all
    (Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty) bound
  have n := (hx 1 zero_lt_one).norm
  have nn {s} (hs : 0 < s) (i) : 0 ≤ W.wt i * deficit W σ z s x i :=
    mul_nonneg (pos i).le (h.deficit_nonneg n hs i)
  refine ⟨x, (hx 1 zero_lt_one).cost.trans <| EReal.coe_le_coe <| sub_le_self _
    (Finset.sum_nonneg fun i _ => nn zero_lt_one i), ?_⟩
  intro i s hs
  have zero : deficit W σ z s x i ≤ 0 := by
    have f : Tendsto (fun t => s/t * (2*σ*B/W.wt i)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := s)).div_atTop tendsto_id |>.mul_const (2*σ*B/W.wt i)
    refine ge_of_tendsto f ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    have tp := hs.trans_le ht
    refine (h.deficit_shorten hs ht i).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [le_div_iff₀' (pos i)]
    refine (Finset.single_le_sum (fun j _ => nn tp j) (Finset.mem_univ i)).trans ?_
    exact sub_nonneg.mp (EReal.coe_nonneg.mp ((height_nonneg x).trans (hx t tp).cost))
  have hi := (W.sun i).J_le_pairing (dilate s x) (z s i)
  rw [Solar.J_dilate _ _ _ hs.le, pairing, Solar.norm, dist_dilate_zero _ hs.le, h.norm hs] at hi
  have sq : (s * dist x 0)^2 ≤ (s*σ)^2 := by gcongr
  rw [deficit] at zero
  apply dist_eq_zero.mp
  nlinarith

end Fan

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Regularity and score continuity
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period
open Real MeasureTheory _root_.Filter Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

variable {V : Finset (Post E)} {j : Post E}
variable {J : Finset κ} {a : κ} {t : ℝ}

namespace Scene

lemma MonitorAt.pitch (m : s.Monitor z j.2) (J a r x) :
    (s.pitch J a r x).Monitor z j.2 :=
  (m.translate _).translate _

lemma MonitorAt.cube (m : s.Monitor z j.2) (J r) : (s.cube J r).Monitor z j.2 :=
  m.translate _

end Scene

namespace Arena

variable (D : Arena E)

lemma radius_nn : 0 ≤ D.radius s := sqrt_nonneg _

lemma radius_translate (s : Scene ι E κ) (x) : D.radius (s.translate x) = D.radius s := by
  simp [radius,Scene.translate,Scene.change]

lemma radius_cube (s : Scene ι E κ) (J r) : D.radius (s.cube J r) = D.radius s :=
  D.radius_translate ..

lemma radius_pitch (s : Scene ι E κ) (J a r x) : D.radius (s.pitch J a r x) = D.radius s :=
  (D.radius_cube ..).trans (D.radius_translate ..)

variable [D.Good]

lemma radius_sq : (D.radius s)^2 = D.w * s.S.total :=
  sq_sqrt (mul_nonneg Good.pos.le s.S.total_nonneg)

variable [Panel]

lemma voiced (j) (m : s.Monitor z j.2) (ht : 0 ≤ t) :
    D.Says s j z t (D.voice s z t j) :=
  let k := D.booth j m.1
  Classical.epsilon_spec (k.spoken ht (k.rings_even (m.even le_rfl) ht))

lemma voice_size (j) (m : s.Monitor z j.2) (ht : 0 ≤ t) :
    dist (D.voice s z t j) 0 = t * D.radius s := by
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg ht D.radius_nn), mul_pow, radius_sq]
  exact (D.booth j m.1).voice_norm (m.even le_rfl) ht (D.voiced j m ht)

lemma vocals_fan (ms : ∀ j ∈ V, s.Monitor z j.2) :
    Fan (W := D.minor V) (D.vocals s z V) (D.radius s) where
  norm h i := D.voice_size i (ms _ i.property) h.le
  step h le i := by
    have m := ms _ i.property
    rw [dist_comm, ← sq_le_sq₀ dist_nonneg
      (mul_nonneg (sub_nonneg.mpr le) D.radius_nn), mul_pow, radius_sq]
    exact (D.booth i m.1).voice_dist h.le le (D.voiced _ m (h.le.trans le)) (D.voiced _ m h.le)

lemma voice_cube_dist (j) (m : s.Monitor z j.2) (ht : 0 ≤ t)
    (J) {x y : Dice κ} {δ} (le : dist x y ≤ δ) :
    dist (D.voice (s.cube J x) z t j) (D.voice (s.cube J y) z t j) ≤ t * edge κ D.w δ :=
  (D.booth j (m.cube J x).1).edge_spoken (s.near_cube J le) ht
    (D.voiced _ (m.cube J x) ht) (D.voiced _ (m.cube J y) ht)

lemma voice_cube_cont (j) (m : s.Monitor z j.2) (ht : 0 < t) (J) :
    Continuous (fun x => D.voice (s.cube J x) z t j) := by
  rw [Metric.continuous_iff]
  intro x ε he
  obtain ⟨δ,p,l⟩ := small_edge κ D.w (div_pos he ht)
  exact ⟨δ,p, fun _ h => (D.voice_cube_dist j m ht.le J h.le).trans_lt ((lt_div_iff₀' ht).mp l)⟩

variable [D.MinorLaw]

omit [D.Good] [Panel] in
lemma score_nn (s : Scene ι E κ) (z : Watch s.Λ A) (V) (t) : 0 ≤ D.score s z V t :=
  regret_nonneg _

lemma score_cube_cont (ms : ∀ j ∈ V, s.Monitor z j.2) (ht : 0 < t) (J) :
    Continuous (fun r => D.score (s.cube J r) z V t) :=
  continuous_regret fun i => D.voice_cube_cont i (ms _ i.property) ht J

lemma score_pitch_cont (ms : ∀ j ∈ V, s.Monitor z j.2) (ht : 0 < t) (J a x) :
    Continuous (fun r => D.score (s.pitch J a r x) z V t) :=
  D.score_cube_cont (s := s.tune a x) (z := z) (fun _ h => (ms _ h).translate _) ht J

open Classical Function

omit [Panel] in
private lemma resample {f : Dice κ → ℝ} (hf : Continuous f) (a : κ) :
    ∫ x, ∫ r, f (update r a x) = ∫ r, f r := by
  let g (p : unitInterval × Dice κ) := update p.2 a p.1
  have hg : Continuous g := (continuous_update (A := fun _ => unitInterval) a).comp continuous_swap
  have hm : (volume.prod volume).map g = volume := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    have e : g ⁻¹' Set.univ.pi s = s a ×ˢ Set.univ.pi (update s a Set.univ) := by
      ext p
      simp [g,Set.mem_pi,update_apply]
      grind
    rw [Measure.map_apply hg.measurable (.univ_pi hs), e, Measure.prod_prod]
    change _ * Measure.pi _ _ = _
    rw [Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), update_self, measure_univ,
        one_mul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun _ h => by rw [update_of_ne
      (Finset.mem_erase.mp h).1])
  calc
    _ = ∫ p, f (g p) ∂volume.prod volume :=
      (integral_prod _ ((hf.comp hg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
    _ = _ := by rw [← integral_map hg.aemeasurable hf.aestronglyMeasurable, hm]

omit [Panel] [D.MinorLaw] [D.Good] in
lemma score_pitch_cube (ha : a ∉ J) (x : unitInterval) (r) :
    D.score (s.pitch J a r x) z V t =
    D.score (s.cube (insert a J) (update r a x)) z V t := by
  have h : Pi.single a (x : ℝ) + roll J r = roll (insert a J) (update r a x) := by
    ext b
    by_cases hb : b = a <;> simp [roll_apply,hb,ha]
  unfold Scene.pitch Scene.cube Scene.tune
  rw [← h]
  exact congrArg (fun S => D.score (s.change S) z V t) (Sheet.translate_add ..).symm

lemma continuous_score_pitch (ms : ∀ j ∈ V, s.Monitor z j.2) (ht : 0 < t) (ha : a ∉ J) :
    Continuous (fun p : unitInterval × Dice κ => D.score (s.pitch J a p.2 p.1) z V t) := by
  simp_rw [D.score_pitch_cube ha]
  exact (D.score_cube_cont ms ht _).comp ((continuous_update
    (A := fun _ => unitInterval) a).comp continuous_swap)

lemma integral_score_pitch (ms : ∀ j ∈ V, s.Monitor z j.2) (ht : 0 < t) (ha : a ∉ J) :
    (∫ x : unitInterval, ∫ r, D.score (s.pitch J a r x) z V t) =
      ∫ r, D.score (s.cube (insert a J) r) z V t := by
  simp_rw [D.score_pitch_cube ha]
  exact resample (D.score_cube_cont ms ht _) _

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
