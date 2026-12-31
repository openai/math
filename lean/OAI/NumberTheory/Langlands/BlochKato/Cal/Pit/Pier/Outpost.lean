module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Vault

/-!
# Medium post

Belt crossing a bounded arc with an axis pool.
All forward jumps quoted on outputs.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.Filter Pump Topology

namespace Outpost

def slope (k) := grain half k / deep k

lemma slope_pos (k) : 0 < slope k := div_pos (grain_pos ..) (deep_pos _)

lemma slope_limit : Tendsto slope home.f (𝓝 0) :=
  ((grain_tiny half (by norm_num : (0:ℝ) < 0.405) le_rfl).lower
    (y := slope) (.of_forall fun k =>
      ⟨(slope_pos k).le, div_le_self (grain_pos ..).le
        (Real.one_le_exp_iff.mpr (by positivity))⟩)).limit

lemma slope_M : home.M 0.407 (fun k => (slope k)⁻¹) :=
  ((deep_M.weaken (by norm_num : (0.4049:ℝ) ≤ 0.407)).mul (grain_M half)).congr
    (.of_forall fun _ => by beta_reduce; rw [slope,inv_div,div_eq_mul_inv])

variable (μ : Mission) (x : ℝ)

abbrev front := (localPath μ x).run
abbrev pole := (localWave μ).pole μ false half
abbrev rear (n) := (output μ (Peak.onward x n)).run

def price := Real.sqrt (4 / flat μ (tinyWidth μ))

lemma front_outer :
    ∀ᶠ k in home.f, ∀ z ∈ (front μ x k).zone, slope k ≤ Real.exp (-pitch μ z) :=
  (slope_limit.eventually (ge_mem_nhds (by positivity : 0 < Real.exp (-x)/2))).mono
    fun _ h _ m => h.trans ((front μ x _).stop' m)

lemma rear_inner (n) :
    ∀ᶠ k in home.f, ∀ z ∈ (rear μ x n k).zone, Real.exp (-pitch μ z) ≤ slope k := by
  filter_upwards [(((Peak.onward x n).immense μ).nm slope_M).limit.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with k h
  intro z m
  refine ((rear μ x n k).stop m).trans ?_
  have a : Real.exp (-(rear μ x n k).x) / slope k ≤ 1/2 := by
    rw [Real.exp_neg,div_eq_mul_inv]
    exact h
  linarith [(div_le_iff₀ (slope_pos _)).mp a]

variable {k : ℕ}

lemma relay {z} (h : slope k ≤ Real.exp (-pitch μ z)) :
    (front μ x k).foot (slope k) z + (pole μ k).foot (slope k) = small k := by
  rw [foot_outer _ h rfl]
  change slope k * deep k + 1 * grain half k = small k
  rw [slope, div_mul_cancel₀ _ (deep_pos _).ne']
  unfold grain
  change 1/2 * small k + 1 * (1/2 * small k) = _
  ring

lemma fee :
    small k ^ 2 = (price μ)^2 * ((front μ x k).T * (pole μ k).b) * slope k := by
  have p := flat_pos μ (tinyWidth μ)
  have q := deep_pos k
  rw [price,Real.sq_sqrt (by positivity),(tile μ x).T μ]
  change _ = _ * (deep k * flat μ (tinyWidth μ) * (1/2 * small k)) *
    (1/2 * small k / deep k)
  field_simp
  norm_num

lemma local_center : (localWave μ).center μ k = stride k :=
  Peak.low_center ..

lemma rear_center (n) :
    (rear μ x n k).x = x + ↑(n+1 : ℕ) * (localWave μ).center μ k := by
  rw [local_center]
  exact Peak.onward_center ..

lemma size (N : ℕ) :
    ∀ᶠ k in home.f, ∀ p ∈ ((localWave μ).pool μ k).s, (p.val:ℝ)^N ≤ EE 0.4105 k := by
  filter_upwards [(localWave μ).site μ,
    (wave_top (by norm_num : (0:ℝ) < 0.41)).eventually (eventually_ge_atTop 1),
    wave_gap (by norm_num : (0.41:ℝ) < 0.4105) (N * 2)] with k s h d
  intro p m
  have a : logPrime p ≤ 2 * stride k := by
    apply (s.inside m).2.trans
    rw [local_center]
    change 1 ≤ stride k at h
    linarith [(tinyWidth μ).small]
  have b : (N:ℝ) * logPrime p ≤ wave 0.4105 k :=
    (mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ N)).trans
      (by rw [← mul_assoc]; exact d)
  have e : Real.exp (logPrime p) = (p.val : ℝ) := Real.exp_log (by
    exact_mod_cast p.prop.pos)
  rw [← e,← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr b

end Outpost

namespace Outpost

variable {μ : Mission} (K : Keyboard μ) (x : ℝ)

abbrev hoop := (localPath μ x).hoop K
abbrev axis : Bands K.toKit.drum := fun k => (pole μ k).band
abbrev belts : Belts (hoop K x).band (axis K) :=
  fun k => tower (front μ x k) (pole μ k) (slope k) true

lemma valid : Valid (belts K x) (yard 0.405) := by
  unfold Valid
  filter_upwards [(tile μ x).framed μ, front_outer μ x, (tile μ x).tall μ,
    (localWave μ).pole_hot μ false half le_rfl] with k f d t g
  refine tower_valid _ f (slope_pos k) rfl ?_ (budget _ t g)
  intro z m
  change 1 / slope k * (route (slope k) z / Real.exp (pitch μ z)) = 1
  rw [route_outer (d _ m),mul_div_cancel_right₀ _ (Real.exp_pos _).ne',
    div_mul_cancel₀ _ (slope_pos k).ne']

lemma reverse : ∀ᶠ k in home.f, (belts K x k).Reverse (yard 0.405 k) :=
  ((tile μ x).reverse μ).mono fun _ h => h _ _ rfl

lemma lit : (localPath μ x).Lit K (belts K x) :=
  .of_forall fun _ => tower_caught

lemma shared : (localWave μ).Shared K (belts K x) := fun _ => rfl

variable {n : ℕ}

lemma passage (h : n+1 ≤ maximum μ) :
    Passage K (belts K x) (localPath μ x) (output μ (Peak.onward x n))
      (localWave μ) (n+1 : ℕ) where
  lit := lit K x
  shared := shared K x
  revisit := by
    filter_upwards [(localWave μ).site μ] with k s
    refine tower_revisit (o := rear μ x n k) (fun z m p d => ?_)
    rw [Arc.win,rear_center,Int.cast_natCast]
    exact Width.plus (tiny_fits μ h) m (s.inside d)
  bias := by
    change (0 : ℤ) = (0 : ℤ) * _ + 0
    rw [zero_mul,zero_add]

lemma third (h : n+1 ≤ maximum μ) :
    ∀ᶠ k in home.f, (belts K x k).Third (rear μ x n k).band (rear μ x n k).find (price μ) := by
  filter_upwards [(tile μ x).framed μ, front_outer μ x,
    (target μ (Peak.onward x n)).outer μ true ordinary, (passage K x h).revisit,
    rear_inner μ x n] with k f a g d b
  refine tower_third
    (tower_enough _ f (slope_pos k) (Real.sqrt_nonneg _)
      (fun _ m => (relay μ x (a _ m)).le) (fee μ x).le)
    g.frame d (fun _ m => (foot_inner _ (b _ m)).trans (grain_one k))

def coupon (h : n+1 ≤ maximum μ) :
    Playbill (belts K x) ((output μ (Peak.onward x n)).hoop K)
      (Follows (n+1) ((localWave μ).chime μ) (localPath μ x).voice) where
  c := (output μ (Peak.onward x n)).find K
  quotes := Quotes.third _ (third K x h)
  seen := (passage K x h).follows

end Outpost

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
