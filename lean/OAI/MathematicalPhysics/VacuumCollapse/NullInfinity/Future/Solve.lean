module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Future.API
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.FutureMargin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Threshold
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueLayout
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.TrimMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Box
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MiddleReference
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge

/-!
# Construct the development (II.B future)

In the sequence proof of openness, fix the reference deck. Use
`Strip.AcceptsOptical` for stability in both regions, choosing
gate labels by the moving-trim theorem (after middle evolution).
These choices combine to give a Canopy, including exact agreement
as physical metrics across the gate.

The graph in this trim application needn't move: just a constant
section radius. Inverted it gives exactly the edge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Future

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter Topology SmoothBranching.Middle
open scoped _root_.ContDiff Matrix.Norms.Elementwise

section Estimates

open MeasureTheory SmoothBranching.PDE
open scoped ENNReal

/-!
## Sobolev data estimates for the exterior stability theorem

Package the dyadic costs in a (small and) square summable envelope for
rescaled jets. For the real-scale
condition we write a real scale as dyadic times a ratio in a fixed
positive compact interval; the smooth convergence can be checked
where the ratio converges.
-/

def rate (n : ℕ) : ℝ := (1 / 2) ^ n

theorem rate_pos (n) : 0 < rate n := pow_pos (by norm_num) _

structure Approaches (r : ℕ → ℝ) (e : ℕ → Data) (d : Data) : Prop where
  width (n) : r n < 1/10
  initial (n) : Initial (r n) (e n)
  close (n) : exteriorSq (e n - d) ≤ ENNReal.ofReal (rate n ^ 2 * (rate n / 2))

/-- Get a convergent sequence on a *fixed* deck while preserving
an individual margin for each datum. -/
def Prepared (B : Base) (r : ℕ → ℝ) (e : ℕ → Data) : Prop :=
  ∃ z, Starts B 750 z ∧ WideTail B 750 z ∧ Strip.SquareTail B z ∧
    ∀ᶠ n in atTop, ∃ s ∈ Ioo (max 0 (r n)) (1/10), EqOn (z n) (e n) (exterior s)

variable {r : ℕ → ℝ} {d : Data} {B : Base} {e : ℕ → Data}

/-! ## Envelope -/

lemma series : Summable rate :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- A single positive sequence majorizing the normalized costs for the whole sequence. -/
lemma envelope {f : ℕ → ℕ → ℝ≥0∞}
    (hf : ∀ n, ∑' i, f n i ≤ ENNReal.ofReal (rate n ^ 2 * (rate n / 2))) :
    ∃ a : ℕ → ℝ, (∀ i, 0 < a i ∧ a i ≤ 1) ∧ (Summable fun i => a i ^ 2) ∧
      ∀ n i, f n i ≤ ENNReal.ofReal ((2 * rate n * a i)^2) := by
  let w n := ENNReal.ofReal (rate n ^ 2)
  have pos n : w n ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (rate_pos n))).ne'
  have fin n : w n ≠ ⊤ := ENNReal.ofReal_ne_top
  let g i := ∑' n, f n i / w n
  have hg : ∑' i, g i ≤ 1 := by
    unfold g
    rw [ENNReal.tsum_comm]
    have e : ∑' n, ENNReal.ofReal (rate n / 2) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => (half_pos (rate_pos n)).le) (series.div_const _), tsum_div_const]
      unfold rate
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [← e]
    refine ENNReal.tsum_le_tsum fun n => ?_
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    rw [← div_eq_mul_inv, ENNReal.div_le_iff (pos n) (fin n)]
    exact (hf n).trans_eq (by rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm, div_eq_mul_inv])
  let a i := √(((g i).toReal + rate i) / 2)
  have p i := half_pos (add_pos_of_nonneg_of_pos (ENNReal.toReal_nonneg (a := g i)) (rate_pos i))
  have sq i : a i ^ 2 = ((g i).toReal + rate i) / 2 := Real.sq_sqrt (p i).le
  have v i := (ENNReal.le_tsum i).trans hg
  refine ⟨a, fun i => ⟨Real.sqrt_pos.2 (p i), ?_⟩, ?_, fun n i => ?_⟩
  · have h : (g i).toReal ≤ 1 := by simpa using ENNReal.toReal_mono (by simp) (v i)
    have h' : rate i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact Real.sqrt_le_one.mpr (by linarith only [h, h'])
  · simp_rw [sq]
    exact ((ENNReal.summable_toReal (ne_top_of_le_ne_top (by simp) hg)).add series).div_const _
  · have hi : f n i / w n ≤ g i :=
      ENNReal.le_tsum (f := fun k => f k i / w k) n
    rw [ENNReal.div_le_iff (pos n) (fin n)] at hi
    refine hi.trans ?_
    calc
      _ = ENNReal.ofReal ((g i).toReal * (rate n ^ 2)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
          (ne_top_of_le_ne_top (by simp) (v i))]
      _ ≤ _ := by
        have h : (g i).toReal ≤ 4 * a i ^ 2 := by
          rw [sq]
          linarith only [ENNReal.toReal_nonneg (a := g i), rate_pos i]
        exact ENNReal.ofReal_le_ofReal
          ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring))

/-! ## Box estimate -/

lemma ring_ext {i} {y} (hy : y ∈ ringZone i) :
    (2 ^ i : ℝ) • y ∈ exterior (1/10) := by
  have lo : 1/10 < rad y :=
    lt_of_le_of_lt (by split <;> norm_num) hy.1
  change 1/10 < rad _
  rw [rad_smul, abs_of_pos (by positivity)]
  exact lo.trans_le (le_mul_of_one_le_left (rad_nonneg _) (one_le_pow₀ (by norm_num)))

lemma available (i) : IsOpen (ringZone i) := isOpen_Ioo.preimage continuous_rad

lemma exteriorSq_congr {d d' : Data} (h : EqOn d d' (exterior (1/10))) :
    exteriorSq d = exteriorSq d' := by
  refine tsum_congr fun i => setLIntegral_congr_fun (available i).measurableSet (fun y hy => ?_)
  have eq : weighted d (2^i) =ᶠ[𝓝 y] weighted d' (2^i) := by
    filter_upwards [(available i).eventually_mem hy] with x hx
    simp only [weighted, Pi.smul_apply, Data.zoom, Data.h, Data.k, h (ring_ext hx)]
  simp only [WideNorm.energy, fun n => (eq.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]

local notation "co" => ((800 : ℕ) : ℕ∞ω)

structure Problem (r : ℕ → ℝ) (d : Data) (e : ℕ → Data) (a : ℕ → ℝ) : Prop where
  cd : ContDiff ℝ co d
  seq : Approaches r e d
  range : ∀ i, 0 < a i ∧ a i ≤ 1
  summable : Summable fun i => a i ^ 2
  bound : ∀ n i, cost (e n - d) i ≤ ENNReal.ofReal ((2 * rate n * a i)^2)

variable {a : ℕ → ℝ} (p : Problem r d e a)
include p

lemma cdWeighted (n) {i y} (hy : y ∈ ringZone i) :
    ContDiffAt ℝ co (weighted (e n - d) (2 ^ i)) y :=
  contDiffAt_const.smul (Data.contDiffAt_zoom
    (((p.seq.initial n _ ((p.seq.width n).trans (ring_ext hy))).1.of_le (by decide)).sub
      p.cd.contDiffAt))

def zone (i : ℕ) : Set (V 3) :=
  {y | rad y ∈ Ioo (if i = 0 then 1/10 else 1/2) (7/4)}

-- Push a box outwards. This gets uniformity even at radii approaching the edge.

omit p in
lemma push {i} {y} (hy : y ∈ zone i) :
    ∃ v w, y ∈ Icc v w ∧ (∀ j, (1/16 : ℝ) ≤ w j - v j) ∧ Icc v w ⊆ ringZone i := by
  let v j := if y j < 0 then y j - 1/16 else y j
  let w j := v j + 1/16
  refine ⟨v, w, ⟨?_, ?_⟩, fun j => by unfold w; linarith, ?_⟩
  · intro j; unfold v; split <;> linarith
  · intro j; unfold w v; split <;> linarith
  intro z hz
  have coord j : y j * y j ≤ z j * z j ∧ ‖(z - y) j‖ ≤ 1/16 := by
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have h := And.intro (hz.1 j) (hz.2 j)
    unfold w v at h
    split at h <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith [h.1, h.2]
  have b : rad (z - y) ≤ 2 * (1/16) :=
    (rad_le _).trans (mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num))
      ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j => (coord j).2)
      (norm_nonneg _) (by norm_num))
  exact ⟨hy.1.trans_le (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => (coord j).1)),
    by linarith [rad_sub_rad_le z y, hy.2]⟩

lemma estimate (n i) :
    CBall 758 (zone i) (weighted (e n - d) (2 ^ i)) (400 * rate n * a i) := by
  rw [show 400 * rate n * a i = 200 * (2 * rate n * a i) by ring]
  have hnn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 200)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (rate_pos n).le) (p.range i).1.le)
  refine ⟨hnn, ?_, fun y hy => jnorm_le_iff.mpr fun j hj => ?_⟩
  · exact fun y hy => (cdWeighted p n ⟨hy.1, hy.2.trans (by norm_num)⟩).of_le (by decide)
  obtain ⟨v, w, hy, width, sub⟩ := push hy
  apply le_of_sq_le_sq _ hnn
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  apply (Box.bound (by norm_num) width (fun _ hz => cdWeighted p n (sub hz)) hy (by omega)).trans
  rw [mul_pow (200 : ℝ), ENNReal.ofReal_mul (sq_nonneg _)]
  refine mul_le_mul' ?_ ((lintegral_mono_set sub).trans (p.bound n i))
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

local notation "order" => ((758 : ℕ) : ℕ∞ω)

/-! ## Change of scale -/

omit p in
lemma weight_mul (f : Data) {D : ℝ} (hD : 0 ≤ D) (Q w : ℝ) (y : V 3) :
    √Q • (((w • weighted f D) (Q • y)).1, Q • ((w • weighted f D) (Q • y)).2) =
      (w • weighted f (D * Q)) y := by
  apply Prod.ext
  · change √Q • w • √D • (f _).1 = w • √(D * Q) • (f _).1
    simp only [Real.sqrt_mul hD, smul_smul]
    ring_nf
  · change √Q • Q • w • √D • D • (f _).2 = w • √(D * Q) • (D * Q) • (f _).2
    simp only [Real.sqrt_mul hD, smul_smul]
    ring_nf

lemma ratio {I : Type} {l : Filter I} {N : I → ℕ} (h : Tendsto N l atTop)
    (M : I → ℕ) (w : I → ℝ) (hw : ∃ C, ∀ᶠ i in l, |w i| * a (M i) ≤ C)
    {q} {D : I → ℝ} (t : Tendsto (fun i => D i / 2 ^ M i) l (𝓝 q))
    {x S} (nh : S ∈ 𝓝 (q • x)) (hs : ∀ᶠ i in l, S ⊆ zone (M i)) :
    TendsCAt order l (fun i => w i • weighted (e (N i) - d) (D i)) 0 x := by
  have c := tendsCAt_const (n := order) (x := x) t
  have small : Shrinks (CBall 758 S) l (fun i => w i • weighted (e (N i) - d) (2 ^ M i)) := by
    obtain ⟨C, hw⟩ := hw
    have lim := (((series.tendsto_atTop_zero.const_mul 400).mul_const C).comp h)
    rw [mul_zero, zero_mul] at lim
    refine Shrinks.of_eventually ?_ lim
    filter_upwards [hs, hw] with i hs hw
    refine (((estimate p _ _).restrict hs).smul _).mono ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hw (mul_nonneg (by norm_num) (rate_pos _).le)
  have f := (c.smul tendsCAt_id).andThen (small.cBall_tendsCAt nh)
  refine ((tendsCAt_const t.sqrt).smul (f.fst.prodMk (c.smul f.snd))).congr
    (.of_forall fun w => ?_) (.of_forall fun _ => ?_)
  · rw [weight_mul _ (by positivity), mul_div_cancel₀ _ (by positivity)]
  · change √q • ((0 : Mat 3 3), q • (0 : Mat 3 3)) = 0
    rw [smul_zero, Prod.mk_zero_zero, smul_zero]

/-! ## Fixed-scale coverage -/

omit p in
lemma normalize {x b : ℝ} (hp : 0 < b) (hx : b ≤ x) :
    ∃ i : ℕ, x / 2 ^ i ∈ Icc b (2 * b) := by
  obtain ⟨i, lo, hi⟩ := exists_nat_pow_near ((one_le_div hp).mpr hx)
    (by norm_num : (1 : ℝ) < 2)
  rw [le_div_iff₀ hp, mul_comm] at lo
  rw [div_lt_iff₀ hp, pow_succ, mul_assoc, mul_comm] at hi
  exact ⟨i, (le_div_iff₀ (by positivity)).mpr lo,
    (div_le_iff₀ (by positivity)).mpr hi.le⟩

omit p in
lemma cover {x} (hx : 1/10 < rad x) :
    ∃ i, ((1 / 2 ^ i : ℝ) • x) ∈ zone i := by
  rcases lt_or_ge (rad x) (4/5) with h | h
  · use 0
    simpa [zone] using And.intro hx (h.trans (by norm_num : (4 : ℝ)/5 < 7/4))
  obtain ⟨i, hi⟩ := normalize (by norm_num) h
  use i
  rw [zone, mem_ofPred_eq, rad_smul, abs_of_pos (by positivity),
    div_mul_eq_mul_div, one_mul]
  exact ⟨lt_of_lt_of_le (by split <;> norm_num) hi.1, hi.2.trans_lt (by norm_num)⟩

omit p in
lemma weight_one (f : Data) : weighted f 1 = f := by
  rw [weighted, Real.sqrt_one, one_smul]
  funext y
  rw [Data.zoom, one_smul, one_smul]

lemma exterior_tends : TendsCOn order atTop e d (exterior (1/10)) := by
  intro x hx
  obtain ⟨i, hi⟩ := cover hx
  have hop : IsOpen (zone i) := isOpen_Ioo.preimage continuous_rad
  have f := ratio p tendsto_id (fun _ => i) (fun _ => 1)
    ⟨_, .of_forall fun _ => le_refl _⟩ (D := fun _ => 1)
    tendsto_const_nhds (hop.mem_nhds hi) (.of_forall fun _ => subset_rfl)
  simp only [weight_one, id_eq, one_smul] at f
  refine (f.add (p.cd.contDiffAt.of_le (by decide)).tendsCAt).congr ?_ ?_
  · exact .of_forall fun _ => sub_add_cancel _ _
  · exact .of_forall fun _ => zero_add _

/-! ## The tail annulus -/

omit p in
lemma divergent {I : Type} (u : Ultrafilter I) {D : I → ℝ}
    (h : Tendsto D u atTop) {b : ℝ} (hb : 0 < b) :
    ∃ (M : I → ℕ) (q : ℝ), q ∈ Icc b (2 * b) ∧
      Tendsto (fun i => D i / 2 ^ M i) u (𝓝 q) := by
  choose! M hM using fun i (hi : b ≤ D i) => normalize hb hi
  have he := (h.eventually (eventually_ge_atTop b)).mono hM
  obtain ⟨q, hq, lim⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc
    (u.map _) (le_principal_iff.mpr he)
  exact ⟨M, q, hq, lim⟩

section
variable {z : ℕ → Data} {m s : ℝ} (g : DeckGood B m d s)
    (hz : ∀ᶠ n in atTop, EqOn (z n) (e n) (exterior (1/10)))
include g hz

lemma tail (w : ℝ → ℝ) (hw : ∀ b : ℝ, 0 < b → ∃ C, ∀ (m : ℕ) (R : ℝ),
      R / 2^m ∈ Icc (b/2) (3*b) → |w R| * a m ≤ C) :
    TendsCOn 750 (atTop ×ˢ atTop)
      (fun i : ℕ × ℝ => w i.2 • weighted (z i.1 - Coord.sliceData B.gm 0) i.2) 0 {x | x ≠ 0} := by
  intro x hx
  suffices TendsCAt order (atTop ×ˢ atTop)
      (fun i : ℕ × ℝ => w i.2 • weighted (e i.1 - d) i.2) 0 x by
    refine (this.of_le (by decide)).congr ?_ .rfl
    have t : Tendsto (fun i : (ℕ × ℝ) × V 3 => rad (i.1.2 • i.2))
        ((atTop ×ˢ atTop) ×ˢ 𝓝 x) atTop :=
      rad_scaled (tendsto_snd.comp tendsto_fst) tendsto_snd hx
    filter_upwards [(tendsto_fst.comp tendsto_fst).eventually hz,
      g.ok.tail_lt t B.hi, t.eventually (eventually_gt_atTop (1/10))] with i he hi hr
    dsimp only [Function.comp_apply] at he
    simp only [weighted, Pi.smul_apply, Data.zoom, Data.h, Data.k, Pi.sub_apply,
      he hr, g.data hi]
  apply TendsCAt.of_ultrafilter
  intro u hu
  have hr := rad_pos_iff.mpr hx
  have hb : 0 < (4/5) / rad x := by positivity
  obtain ⟨M, q, hq, t⟩ := divergent u (tendsto_snd.mono_left hu) hb
  have band_mem : rad (q • x) ∈ Icc (4/5) (8/5) := by
    rw [rad_smul, abs_of_pos (hb.trans_le hq.1)]
    refine ⟨(div_le_iff₀ hr).mp hq.1, (le_div_iff₀ hr).mp ?_⟩
    exact hq.2.trans_eq (by ring)
  obtain ⟨C, hc⟩ := hw _ hb
  have near : rad ⁻¹' Ioo (1/2) (7/4) ∈ 𝓝 (q • x) :=
    continuous_rad.continuousAt (isOpen_Ioo.mem_nhds
      ⟨by linarith [band_mem.1], by linarith [band_mem.2]⟩)
  refine ratio p (tendsto_fst.mono_left hu) M _ ⟨C, ?_⟩ t near
    (.of_forall fun _ _ hy =>
      ⟨lt_of_le_of_lt (by split <;> norm_num) hy.1, hy.2⟩)
  exact (t.eventually (Icc_mem_nhds
    ((half_lt_self hb).trans_le hq.1)
    (hq.2.trans_lt (by gcongr; norm_num)))).mono fun _ => hc _ _

lemma wide : WideTail B 750 z := by
  have v := tail p g hz (fun _ => 1) fun _ _ => ⟨1, fun m _ _ => by simpa using (p.range m).2⟩
  simp only [one_smul] at v
  exact v

open Real

lemma square : Strip.SquareTail B z := by
  obtain ⟨A, hi, h⟩ := Strip.Envelope.create (fun m => -log (2^m)) a p.range p.summable
  refine ⟨A, hi, ?_⟩
  simp only [Strip.enhanced, div_eq_inv_mul, mul_smul]
  refine tail p g hz (fun t => (A.f (-log t))⁻¹) fun b hb => ?_
  let L := log (b / 2)
  let H := log (3 * b)
  let c := max (-L) H
  refine ⟨exp (c/512), fun m R hR => ?_⟩
  have mpos : (0 : ℝ) < 2^m := by positivity
  have qpos := (half_pos hb).trans_le hR.1
  have lo := log_le_log (half_pos hb) hR.1
  have hi := log_le_log qpos hR.2
  have Rpos := (div_pos_iff_of_pos_right mpos).mp qpos
  rw [log_div Rpos.ne' mpos.ne'] at lo hi
  rw [abs_of_pos (inv_pos.mpr (A.pos _)), inv_mul_le_iff₀ (A.pos _)]
  exact (h m).trans (A.bound
    (by linarith only [lo, show -L ≤ c from le_max_left ..])
    (by linarith only [hi, show H ≤ c from le_max_right ..]))

end
omit p

theorem prepare [SecondAPI] [Constraint.API] [Seeley.Theory]
    {t} (hd : Outer 3900 t d) (ht : t < 1/10) :
    ∃ b ∈ Ico t (1/10), ∀ {B m r e}, DeckGood B m d b → Approaches r e d → Prepared B r e := by
  have hd' : Outer (750+8) t d := {hd with cd := hd.cd.of_le (by decide)}
  obtain ⟨b, hb, repair⟩ := hd'.uniform ht
  refine ⟨b, hb, ?_⟩
  intro B m r e g h
  obtain ⟨a, ha, hsum, bound⟩ := envelope h.close
  have prob := Problem.mk (hd.cd.of_le (by decide)) h ha hsum bound
  have hc := (series.tendsto_atTop_zero.const_mul 400).mul_const (a 0)
  rw [mul_zero, zero_mul] at hc
  obtain ⟨s, v, hs, hv, hi⟩ := Reach.extend (hd'.mono ht.le) h.width
    (fun n x hx => ⟨(h.initial n _ hx).1.of_le (by decide), (h.initial n _ hx).2⟩)
    (exterior_tends prob) hc (fun n =>
      mul_pos (mul_pos (by norm_num) (rate_pos n)) (ha 0).1) (fun n x hx => by
        have est := estimate prob n 0
        rw [pow_zero, weight_one] at est
        exact est.bound x ⟨ite_eq_left rfl ▸ hx.1, hx.2.trans (by norm_num)⟩)
  obtain ⟨z, hz, hi'⟩ := repair hs hv (hi.mono fun _ hn =>
    ⟨⟨(le_max_left ..).trans_lt hn.1.1, hn.1.2⟩, hn.2.1⟩)
  have he : ∀ᶠ n in atTop, s n ∈ Ioo (max 0 (r n)) (1/10) ∧
      EqOn (z n) (e n) (exterior (s n)) :=
    (hi.and hi').mono fun _ hn => ⟨hn.1.1, fun x hx => (hn.2.2 x hx).trans (hn.1.2.2 x hx)⟩
  have he' : ∀ᶠ n in atTop, EqOn (z n) (e n) (exterior (1/10)) :=
    he.mono fun _ hn _ hx => hn.2 (hn.1.2.trans hx)
  refine ⟨z, ⟨?_, ?_⟩, wide prob g he', square prob g he', he.mono fun _ hn => ⟨_, hn⟩⟩
  · exact hi'.mono fun _ hn _ hx => hn.1.vac _ (g.domain hx)
  · exact fun x hx => (hz x trivial).congr (.of_forall fun _ => rfl)
      (((g.ok.region_open _).eventually_mem hx).mono fun _ hy => (g.data hy).symm)

end Estimates

/-! ## Trimming around the fixed edge; full two-chart development -/

open SmoothBranching.Glue SmoothBranching.World SmoothBranching.World.Panel

namespace JoinProof

def sphere : RadGraph where
  r p := sectionRadius p.2

lemma trim {s : ℝ} (hs : s < 1/10) :
    ∃ u : Trim, u.Good ∧ u.Covers sphere ∧ labels u.ann ⊆ exterior s := by
  have edge : radiusAt 1 < 5/32 := by
    change 1/8 * Real.exp (1/100) < 5/32
    have h := Real.add_one_le_exp (-(1/100))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
    linarith only [h]
  have near : ∀ᶠ r : ℝ in 𝓝[>] (5/32), r ∈ Ioo (5/32) stop ∧ s < 1 / (64 * r) := by
    have c : ContinuousAt (fun r : ℝ => 1 / (64 * r)) (5/32) := by fun_prop (disch := norm_num)
    exact Eventually.and (Ioo_mem_nhdsGT (by norm_num [stop]))
      (c.continuousWithinAt.tendsto.eventually (lt_mem_nhds (hs.trans_le (by norm_num))))
  obtain ⟨r, hr, b⟩ := near.exists
  let u : Trim := { r := fun _ => r }
  refine ⟨u, ⟨continuousOn_const, fun _ _ => ⟨edge.trans hr.1, hr.2.le⟩⟩,
    (fun _ _ _ _ => ⟨edge, hr.1⟩), ?_⟩
  rintro x (hx | ⟨y, hy, rfl⟩)
  · exact hs.trans_le (le_trans (by norm_num [rim]) (radClock_nonneg.mp hx))
  change tx 0 y ∈ u.ann at hy
  have lo : rim ≤ rad y := by simpa using hy.1.2.1
  have hi : rad y ≤ r := by simpa using (sub_nonpos.mp hy.2)
  change s < rad _
  rw [Attach.rad_invert (by linarith [radClock_nonneg.mpr lo])]
  have := rim_pos.trans_le lo
  exact b.trans_le (by gcongr)

lemma signs {A hi} (h : FrontLabel sphere A hi) (z) :
    (A z ≤ 0 ↔ 1/10 ≤ rad z) ∧ (A z < 0 ↔ 1/10 < rad z) := by
  by_cases hz : z = 0
  · subst z
    have c := h.pos.trans h.radial.center
    rw [rad_zero]
    exact ⟨iff_of_false c.not_ge (by norm_num), iff_of_false c.not_gt (by norm_num)⟩
  have hd := rad_dir hz
  let x := invert (sectionRadius (dir z) • dir z)
  have e : A x = 0 := h.zero _ hd
  have eh : A x ≤ hi := e.le.trans h.pos.le
  have dir_eq : dir z = dir x := by
    rw [dir_invert, dir_smul (by unfold sectionRadius; norm_num), dir_dir]
  have rad_eq : rad x = 1/10 := by
    have eq := Attach.lip_edge (f := sectionRadius) hd (sectionRadius_bounds _).1.le
    exact (sub_eq_zero.mp eq).trans (by norm_num [sectionRadius])
  rw [← rad_eq, ← e]
  exact ⟨h.radial.dir_le eh dir_eq, h.radial.dir_lt eh dir_eq⟩

end JoinProof

open JoinProof

variable {B : Base} {m r : ℝ} {d : Data}

lemma sequence [ReferenceAPI] [Eikonal.API]
    (g : DeckGood B m d r) {f e} (a : Prepared B f e) {δ} (p : 0 < δ) :
    ∀ᶠ n in atTop, ∃ c : Canopy, c.G = B.G ∧ Charts (f n) (e n) c ∧
      c.last < B.low ∧ Strip.Close B.G B.low B.h c.h δ := by
  obtain ⟨z, start, wide, sq, matchData⟩ := a
  have chooseTrim : ∀ᶠ n in atTop, ∃ u : Trim, u.Good ∧ u.Covers sphere ∧
      labels u.ann ⊆ exterior (f n) ∧ EqOn (z n) (e n) (labels u.ann) := by
    filter_upwards [matchData] with n h
    obtain ⟨s, hs, eq⟩ := h
    obtain ⟨u, hu, hc, sub⟩ := trim hs.2
    exact ⟨u, hu, hc, fun _ hx => ((le_max_right ..).trans_lt hs.1).trans (sub hx), eq.mono sub⟩
  have : Nonempty Trim := ⟨.full⟩
  have pick {P : ℕ → Trim → Prop} (h : ∀ᶠ n in atTop, ∃ u, P n u) :
      ∃ u : ℕ → Trim, ∀ᶠ n in atTop, P n (u n) :=
    ⟨fun n => Classical.epsilon (P n), h.mono fun _ hn => Classical.epsilon_spec hn⟩
  obtain ⟨u₀, hu₀⟩ := pick chooseTrim
  have ok : B.Ok 1 750 := g.ok.of_le (by decide) (by decide)
  have tail := ReferenceAPI.end_static (by decide) ok g.tail
  obtain ⟨u, run, trace, continueFar⟩ := g.accepts ok tail start wide sq
  obtain ⟨Z, side, labels, cuts⟩ := TrimMove.trim (k := 600) (by decide) (by decide)
    (by decide) ok g.opt run (G := fun _ => sphere)
    (fun _ _ => contDiffAt_const.tendsCAt) (wide := u₀)
    (hu₀.mono fun _ h => h.1) (hu₀.mono fun _ h => h.2.1)
    (.of_forall fun _ => continuousOn_const)
  obtain ⟨h, F, reach, far⟩ := continueFar labels
  obtain ⟨_, _, _, _, reach⟩ := reach
  obtain ⟨ε, M, hp, hpM, _, run⟩ := run
  filter_upwards [hu₀, trace, labels.mark, cuts, run, reach, far δ p]
    with n hu₀ trace mark cuts run out far
  obtain ⟨t, s, hs, cut, δ, opt⟩ := cuts
  let c : Canopy :=
    { G := B.G, m := u n, side := side n, last := t,
      len := 1, Z := Z n, bridge := F n, h := h n }
  have inc : B.box 1 B.mid ⊆ B.slab 1 B.mid ε := Base.box_subset hp
  have hc : c.Ok 220 := by
    refine Canopy.ok (B := B) rfl ok.gap (ok.mid_hi.trans ok.radial.center).le cut
      zero_lt_one (out.2.worldReady (by decide) (by decide) cut.low) ?_
      ⟨M, hpM, fun _ hp => (run _ (inc hp)).2.1⟩ (mark.of_le (by decide)) ?_
    · exact fun _ hp => ((ok.slab_open _ _).eventually_mem (inc hp)).mono
        fun _ hq => (run _ hq).1.of_le (by decide)
    · rw [show c.len = 1 from rfl, one_pow, one_smul]
      intro z hz hl
      have j := far.1 z hz hl
      exact ⟨j.1, j.2.of_le (by decide)⟩
  have sub : c.start ⊆ B.region B.mid := by
    intro z hz
    change B.A z < _
    simpa only [sp_tx] using cut.sub (tx 0 z) ⟨le_rfl, zero_le_one⟩ hz
  have dom : c.start ⊆ Panel.labels (u₀ n).ann :=
    fun _ hx => labels_mono hs ((cut.bottom_le _).mp hx)
  refine ⟨c, rfl, ?_, cut.low, far.2.2⟩
  refine ⟨hc, rfl, opt.pos.trans opt.small,
    dom.trans hu₀.2.2.1, (trace.mono sub).trans (hu₀.2.2.2.mono dom),
    fun z => (signs opt.front z).1, fun z => (signs opt.front z).2, opt.front.radial,
    ?_, ?_, ⟨δ, opt.pos, ?_⟩, B.low, cut.low, far.2.1⟩
  · have cl : IsClosed (middleFace c) :=
      (isClosed_Icc.preimage (continuous_apply 0)).inter (isClosed_eq cut.cont continuous_const)
    exact opt.compact.of_isClosed_subset cl fun _ hp =>
      ⟨hp.1, (abs_eq_zero.mpr hp.2).trans_le opt.pos.le⟩
  · intro p hp
    have hh := (abs_eq_zero.mpr hp.2).trans_le opt.pos.le
    exact ⟨opt.cd p hp.1 hh, opt.optical p hp.1 hh⟩
  · intro p hp
    obtain ⟨z, rfl⟩ : ∃ z, tx 1 z = p := ⟨sp p, by rw [← hp.1, tx_sp]⟩
    rw [(hc.joins z hp.2).gate.self_of_nhds, t_eq_L, sp_tx]
    exact opt.gate z hp.2

public theorem stability [Realization] [DeckAPI] [ReferenceAPI] [Eikonal.API]
    [SecondAPI] [Constraint.API] [Seeley.Theory]
    {L : Reference} {f} (c : L.Future 4000 d f) :
    Stable L d f := by
  -- Extend the reference data to have actual vacuum margin.
  have edge {x} : x ∈ Reference.exterior ↔ 1/10 ≤ rad x := by
    rw [Reference.exterior, mem_ofPred, Reference.α, sub_nonneg,
      sq_le_sq₀ (by norm_num) (rad_nonneg x)]
  have old : Outer (3900+8) (1/10) d :=
    ⟨c.cd_data.of_le (by decide), c.valid, fun _ hx => c.constraints (edge.mpr hx.le)⟩
  obtain ⟨s, hs, d', hd, eq⟩ := old.thicken
  have margin {x} (hx : x ∈ Reference.exterior) :=
    continuous_rad.continuousAt.eventually (lt_mem_nhds (hs.2.trans_le (edge.mp hx)))
  have le : (3900 : ℕ∞ω) ≤ 4000 := by decide
  have c' : L.Future 3900 d' f :=
    { c with
      cd_τ := c.cd_τ.of_le le
      fields := fun hx => (c.fields hx).mono fun _ h =>
        ⟨h.lor, h.metric.of_le le, h.omega.of_le le, h.divided.of_le le⟩
      initial := fun hx hr => (c.initial hx hr).trans (eq _ (edge.mp hx)).symm
      cd_data := hd.cd
      valid := hd.valid
      constraints := fun hx => hd.vac _ (margin hx).self_of_nhds
      static := fun x hx => (eq _ (by linarith [c.size])).trans (c.static x hx)
      regular := fun hx => (c.regular hx).mono fun _ h => h.of_le le }
  -- Reserve a margin to which we will be able to extend perturbations.
  obtain ⟨b, hb, prep⟩ := prepare hd hs.2
  obtain ⟨h, Y, T, ref, decks⟩ := DeckAPI.refDeck c'
    (fun _ hx => (margin hx).mono fun _ hy => hd.vac _ hy)
    ⟨hs.1.le.trans hb.1, hb.2⟩
  refine ⟨_, _, _, ref, ?_⟩
  filter_upwards [decks] with G deck
  obtain ⟨lt, B, rfl, g, rfl, hi⟩ := deck
  refine ⟨lt, _, ((g.ok.low_mid.trans g.ok.mid_hi).le.trans hi), fun δ p => ?_⟩
  by_contra! m
  choose r hr e he cl fail using fun n =>
    m _ (mul_pos (sq_pos_of_pos (rate_pos n)) (half_pos (rate_pos n)))
  have ha : Approaches r e d' := by
    refine ⟨hr, he, fun n => (le_of_eq (exteriorSq_congr ?_)).trans (cl n)⟩
    intro x hx
    simp [eq x (le_of_lt hx)]
  obtain ⟨n, C, id, k, l, close⟩ := (sequence g (prep g ha) p).exists
  obtain ⟨Y, f, P, D, s⟩ := Realization.solution k (he n)
  exact fail n C Y f P D id s l close

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Future
