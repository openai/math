module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Tower.Board

/-!
# Cell observations along the idèle horizon
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

open Langlands
open Langlands.EN Langlands.Lab SensorSample _root_.NumberField Real
open _root_.Filter Topology

variable {F : GField} {γ : Additive (PicZero F)} {W : WorldF F}

def Need (E : ℝ) := 10 + 32*(14*√E+1)^2

structure Station (F : GField) (γ : Additive (PicZero F)) where
  E : ℝ
  pos : 0 < E
  sys : SensorSample.System FinPlace.Split γ E (Need E)

lemma station [HaveSensorSamples] (hg : γ ≠ 0) : Nonempty (Station F γ) := by
  obtain ⟨E,pos,has⟩ := HaveSensorSamples.obtain_system FinPlace.Split
    (by filter_upwards [eventually_degreeOne,
          (FinPlace.eventually_absRamIdx F).degreeOne] with v h h' using
          FinPlace.split_iff.mpr ⟨h,h'⟩) γ hg
  obtain ⟨sys⟩ := has (Need E)
  exact ⟨E,pos,sys⟩

def cell (b : ℝ) (z : Z F) : Band where
  lo := b
  hi := b + z.1

lemma cell_len (b : ℝ) (z : Z F) : (cell b z).len = z.1 :=
  add_sub_cancel_left ..

lemma horizon_add (u : Z F) : Tendsto (· + u) (horizon F) (horizon F) :=
  tendsto_comap_iff.mpr <| tendsto_atTop_add_const_right _ u.1 tendsto_comap

namespace Station
variable (S : Station F γ)

def signal (Q : Query W) (b : ℝ) (z : Z F) : State W.gen S.sys.V.lab :=
  Q.output (S.sys.S z) (cell b z)

def shift : Z F := (0,S.sys.k • γ)

structure Calm (z : Z F) : Prop where
  age : 0 ≤ z.1
  card : log (Nat.card (S.sys.S z).A) ≤ z.1 + S.sys.R + 1
  house : ∀ i, house ((S.sys.S z).y i : F) ≤ exp (z.1 / F.d + S.sys.C)
  lit (b) : Lit (S.sys.S z).y (cell b z)

lemma calm : ∀ᶠ z in horizon F, S.Calm z := by
  have h : Tendsto (Prod.fst : Z F → ℝ) (horizon F) atTop := tendsto_comap
  filter_upwards [S.sys.normal, h.eventually (eventually_ge_atTop 0)]
  rintro z ⟨card,house,w,hs,r⟩ hz
  exact ⟨hz,card,house, fun b => (ready (cell_len b z) (by rwa [cell_len]) hs r).lit⟩

def amplitude := √(S.sys.R+1) + 2 * √(log (Nat.card S.sys.V))

lemma amp_nonneg : 0 ≤ S.amplitude := by unfold amplitude; positivity

def feeScale (K : ℝ) := S.sys.C + |K| + 1

lemma scale_pos (K : ℝ) : 0 < S.feeScale K := by
  have := S.sys.C_pos
  unfold feeScale; positivity

variable {Q : Query W} {K : ℝ} (k : Q.Good K) [Standard W]
include k

lemma signal_size {z} (h : S.Calm z) (b) :
    dist (Q.report (S.sys.S z) (cell b z)) 0 ≤ √(S.sys.R+1) := by
  apply le_sqrt_of_sq_le
  rw [k.report_size (h.lit b), cell_len]
  linarith [h.card]

lemma size {z} (h : S.Calm z) (b) :
    dist (S.signal Q b z) 0 ≤ S.amplitude :=
  (output_size ..).trans ((S.signal_size k h b).trans (le_add_of_nonneg_right (by positivity)))

lemma fits {z} (h : S.Calm z) (b) :
    Tower.Fits (Q.report (S.sys.S z) (cell b z)) S.amplitude := by
  apply Tower.fits
  unfold amplitude
  gcongr
  exact S.signal_size k h b

omit [Standard W] in
lemma priceAt {z} (h : S.Calm z) (b) {j : ℝ} (hj : 1 ≤ j)
    {A : Letter} {y : A → 𝓞 F} (l : Lit y (cell b z))
    (hy : ∀ i, house (y i : F) ≤ exp (z.1 / F.d + S.sys.C * j)) :
    W.height (Q.q y (cell b z)) ≤ ↑(exp (b + z.1) * (S.feeScale K * j)) := by
  have := S.sys.C_pos
  have := h.age
  have : 0 ≤ j := by linarith
  refine (k.house l (by positivity) hy).trans (EReal.coe_le_coe ?_)
  rw [cell_len]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  unfold feeScale
  nlinarith [abs_nonneg K, le_abs_self K]

omit [Standard W] in
lemma price {z} (h : S.Calm z) (b) :
    W.height (Q.q (S.sys.S z).y (cell b z)) ≤ ↑(exp (b + z.1) * S.feeScale K) := by
  simpa using S.priceAt k h b le_rfl (h.lit b) (by simp only [mul_one]; exact h.house)

lemma height {z} (h : S.Calm z) (b) :
    W.height (S.signal Q b z) ≤ ↑(exp (b + z.1) * S.feeScale K) :=
  (output_height ..).trans (S.price k h b)

variable [ReadingComparisonResults]

lemma near {ε : ℝ} (he : 0 < ε) : ∀ᶠ δ in 𝓝 (0 : Z F),
    ∀ᶠ z in horizon F, ∀ b, dist (S.signal Q b z) (S.signal Q b (z+δ)) ≤ ε := by
  let η := (ε / 7)^2
  have hy : 0 < η := by unfold η; positivity
  obtain ⟨U,hU,u⟩ := S.sys.near η hy
  filter_upwards [hU,(continuous_fst.abs.tendsto (0 : Z F)).eventually
    (ge_mem_nhds (show |(0 : Z F).1| < η by simpa))] with δ hδ small
  filter_upwards [S.calm,(horizon_add δ).eventually S.calm,u] with z hz hz' hzU b
  obtain ⟨a,m⟩ := hzU _ hδ
  unfold signal
  rw [← k.output_unit (hz.lit b) a]
  refine (k.output_shift (I := cell b z) (J := cell b (z+δ)) ((hz.lit b).unit a) (hz'.lit b) m rfl ?_).trans ?_
  · rw [cell_len, cell_len, Prod.fst_add, sub_add_cancel_left, abs_neg]
    exact small
  · rw [sqrt_sq (show 0 ≤ ε/7 by positivity)]; linarith

lemma away : ∀ᶠ z in horizon F, ∀ b, 1 ≤ dist (S.signal Q b z) (S.signal Q b (z+S.shift)) := by
  filter_upwards [S.calm,(horizon_add S.shift).eventually S.calm,S.sys.separate]
  rintro z hz hz' ⟨u,w,hs,h,card,d,d',m⟩ b
  have e : cell b (z+S.shift) = cell b z := by simp [shift,cell]
  rw [signal,signal,e]
  exact k.output_separation (cell_len b z) (by rw [cell_len]; exact hz.age)
    hs h hz.card card d d' m (e ▸ hz'.lit b) S.sys.output S.sys.le_R

end Station

/-- Per-cell time. -/
def tickAt (b : ℝ) (z : Z F) (w : FinPlace F) := exp (b + z.1) * log w.q / 8

lemma tick_pos (b : ℝ) (z : Z F) (w : FinPlace F) : 0 < tickAt b z w := by
  have := log_pos (show 1 < (w.q:ℝ) by exact_mod_cast w.one_lt_q)
  unfold tickAt; positivity

def Octave (j : ℝ) (w : FinPlace F) : Prop :=
  w.q = w.p.val ∧ log w.q ∈ Set.Icc j (2*j)

lemma eventually_octave : ∀ᶠ j in atTop, ∀ w : FinPlace F, Octave j w → w.Split := by
  let s : Set (FinPlace F) := {w | w.absRamIdx ≠ 1}
  have h : s.Finite := FinPlace.eventually_absRamIdx F
  obtain ⟨b,hb⟩ := (h.image (fun w => log w.q)).bddAbove
  filter_upwards [eventually_gt_atTop b] with j hj w hw
  exact FinPlace.split_iff.mpr ⟨hw.1, by
    by_contra he
    exact hj.not_ge (hw.2.1.trans (hb ⟨w,he,rfl⟩))⟩

namespace Station
variable (S : Station F γ)

structure ShiftOK (j : ℝ) : Prop where
  high : 1 ≤ j
  split (w : FinPlace F) : Octave j w → w.Split
  link (a : FinPlace F → ℕ) (ε : ℝ) : 0 < ε → ∀ᶠ z in horizon F,
    ∃ (B : Letter) (d : B → 𝓞 F),
      (∀ i g, house (((S.sys.S z).y i + d g : 𝓞 F) : F) ≤ exp (z.1 / F.d + S.sys.C*j)) ∧
      ∀ w : FinPlace F, w.Split → log w.q ∈ Set.Icc j (2*j) →
        (S.sys.S z).Power (S.sys.S (z + (a w) • Δ w)) z.1 B d w (a w) ε

lemma shiftOK : ∀ᶠ j in atTop, S.ShiftOK j := by
  filter_upwards [eventually_ge_atTop 1, eventually_octave (F := F), S.sys.translate]
    with j h g f using ⟨h,g,f⟩

def cap (K : ℝ) := Tower.cap S.amplitude (S.feeScale K * F.d * 8)

def weights (Q : Query W) (b : ℝ) (z : Z F) :=
  Tower.weights (Q.report (S.sys.S z) (cell b z))

def loss (Q : Query W) (b : ℝ) (z : Z F) (w : FinPlace F) (n : ℕ) :=
  let t := tickAt b z w
  dist (flow w t (S.signal Q b z)) (flow w t (S.signal Q b (z + n • Δ w))) / t

variable {Q : Query W} {K : ℝ} (k : Q.Good K) [Standard W]
include k

lemma weights_le {z} (h : S.Calm z) (b i) :
    |S.weights Q b z i| ≤ 2 * S.amplitude ^ 2 :=
  (S.fits k h b).weights_le i

lemma steps [ReadingComparisonResults] {j} (h : S.ShiftOK j)
    {s : Finset (FinPlace F)} (hs : ∀ w ∈ s, Octave j w)
    (a : FinPlace F → ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in horizon F, ∀ b,
      Steps s (S.cap K) ε
        (fun i w => S.weights Q b z i - S.weights Q b (z + a w • Δ w) i)
        (fun w => S.loss Q b z w (a w)) := by
  let η := (ε/6)^2
  have high : ∀ᶠ z in horizon F, ∀ w ∈ s, S.Calm (z + a w • Δ w) :=
    (eventually_all_finset _).mpr fun _ _ => (horizon_add _).eventually S.calm
  have fd : 0 < (F.d:ℝ) := by exact_mod_cast F.d_pos
  have hj : 0 < j := lt_of_lt_of_le one_pos h.high
  have hp := S.scale_pos K
  filter_upwards [S.calm,high,h.link a η (by unfold η; positivity)]
  rintro z l u ⟨B,d,hd,power⟩ b
  let p := 1/F.d * (exp (b+z.1) * j / 8)
  have e : S.feeScale K * F.d * 8 * p = exp (b+z.1) * (S.feeScale K * j) := by
    unfold p; field_simp
  refine Tower.window k.toLaws (tick_pos b z) (p := p) (by unfold p; positivity) ?_
    (by positivity) (η := η) ?_ (l.lit b) (S.fits k l b) (z := d) ?_ ?_
    (fun w => S.sys.S (z + a w • Δ w)) (fun w => cell b (z+a w • Δ w)) ?_
  · intro w hw
    rw [Standard.wt W (h.split w (hs w hw)), tickAt]
    unfold p
    gcongr
    exact (hs _ hw).2.1
  · unfold η
    rw [sqrt_sq (by positivity)]; linarith
  · rw [e]
    apply (S.price k l b).trans (EReal.coe_le_coe ?_)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le h.high) (exp_pos _).le
  · rw [e]
    exact S.priceAt k l b h.high ((l.lit b).pad d) fun (i,g) => hd i g
  · intro w hw
    have hi := u w hw
    refine ⟨hi.lit b,S.fits k hi b, ?_⟩
    have ho := hs w hw
    have σ := h.split w ho
    apply power_link k.toLaws (hi.lit b) (a := a w) σ
    · rw [cell_len]; exact power _ σ ho.2
    · rw [cell_len]; exact l.age
    · rfl
    · simp [cell,Δ,add_assoc]
    · have ht := tick_pos b z w
      constructor
      · positivity
      · change _ ≤ log w.q * exp (b+z.1)
        unfold tickAt at *
        linarith

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
