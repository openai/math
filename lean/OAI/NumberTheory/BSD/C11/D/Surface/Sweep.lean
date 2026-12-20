module

public import OAI.NumberTheory.BSD.C11.D.Surface.Compare
public import OAI.NumberTheory.BSD.C11.D.Surface.Clean
public import OAI.NumberTheory.BSD.C11.D.Surface.Lower

/-!
# Sampling and sweeping

Scale charges into repeated labels at covering order N. Calculate
limits of lower and upper terms. Choose the vertical schedule. Define
the expected sweep step value. Only for clean samples do we use surface
estimates; define sample step value as zero for other samples.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
namespace OAI.NumberTheory.BSD.C11.D.Surface

open Filter
open scoped Topology BigOperators

variable {ι T : Type} [Fintype ι] [AddCommGroup T] [Sites T]

lemma N_positive (m : ℕ+) : (0 : ℝ) < N m := Nat.cast_pos.mpr (N_pos m)

lemma grid_card (T : Type) [AddCommGroup T] [Sites T] (m : ℕ+) :
    Fintype.card (grid T m) = N m ^ 4 := by
  rw [card_grid, N, ← pow_mul]

/-! ## Schedule -/

section

variable (T)

/-- Enumerate verticals in the grid up to the size of the grid. -/
def pole (m : ℕ+) (k : ℕ) : grid T m :=
  if h : k < Fintype.card (grid T m) then (Fintype.equivFin _).symm ⟨k,h⟩ else 0

def rail (m : ℕ+) (k : ℕ) : T := pole T m k

open Classical in
def first (m : ℕ+) (k : ℕ) : Finset T :=
  (Finset.range k).image (rail T m)

variable {T} {m : ℕ+}

lemma rail_inj {j k : ℕ} (hj : j < N m ^ 4) (hk : k < N m ^ 4)
    (e : rail T m j = rail T m k) : j = k := by
  have h : pole T m j = pole T m k := Subtype.ext e
  rw [← grid_card T m] at hj hk
  rw [pole, pole, dite_eq_left hj, dite_eq_left hk] at h
  exact congrArg Fin.val ((Fintype.equivFin _).symm.injective h)

variable (T)

open Classical in
lemma rail_mem_first {j k : ℕ} (h : j < k) :
    rail T m j ∈ first T m k :=
  Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr h, rfl⟩

lemma rail_notMem_first {k : ℕ} (hk : k < N m ^ 4) :
    rail T m k ∉ first T m k := by
  classical
  intro h
  obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
  rw [Finset.mem_range] at hj
  exact hj.ne (rail_inj (hj.trans hk) hk e)

lemma first_card {k : ℕ} (hk : k ≤ N m ^ 4) :
    (first T m k).card = k := by
  classical
  rw [first, Finset.card_image_iff.mpr, Finset.card_range]
  exact fun _ hj _ hj' => rail_inj ((Finset.mem_range.mp hj).trans_le hk)
    ((Finset.mem_range.mp hj').trans_le hk)

end

lemma eventually_stops (B : ℕ) :
    ∀ᶠ m in deep, stops B m ≤ N m ^ 4 := by
  filter_upwards [tendsto_N.eventually (eventually_ge_atTop (2 * B))] with m hm
  calc
    _ ≤ N m * N m := Nat.mul_le_mul_right _ hm
    _ = N m ^ 2 := (sq _).symm
    _ ≤ N m ^ 4 := pow_le_pow_right₀ (N_pos m) (by decide)

/-! ## Replication -/

namespace Pack

variable {L : Type*} (p : Pack ι L)

def count (m : ℕ+) (i : ι) : ℕ := ⌊(m : ℕ)^2 * p.w i⌋₊

abbrev Tags (m : ℕ+) := Σ i, Fin (p.count m i)

def slope (m : ℕ+) (j : p.Tags m) := p.r j.1
def cutAt (m : ℕ+) (j : p.Tags m) := p.U j.1

def weight (m : ℕ+) (i : ι) : ℝ := p.count m i / (N m : ℝ)

omit [Fintype ι] in
lemma count_def (m : ℕ+) (i : ι) : p.count m i = ⌊(N m : ℝ) * p.w i⌋₊ := by
  simp [count,N]

omit [Fintype ι] in
lemma weight_le (m : ℕ+) (i : ι) : p.weight m i ≤ p.w i := by
  rw [weight, count_def, div_le_iff₀ (N_positive m), mul_comm (p.w i)]
  exact Nat.floor_le (mul_nonneg (N_positive m).le (p.nonneg _))

omit [Fintype ι] in
lemma tendsto_weight (i : ι) :
    Tendsto (fun m => p.weight m i) deep (𝓝 (p.w i)) := by
  simp_rw [weight, count_def, mul_comm _ (p.w i)]
  exact (tendsto_nat_floor_mul_div_atTop (p.nonneg i)).comp tendsto_N_real

lemma rep_sum (m : ℕ+) (f : ι → ℝ) :
    (∑ j : p.Tags m, f j.1) = (N m : ℝ) * ∑ i, p.weight m i * f i := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, weight,
    ← mul_assoc, mul_div_cancel₀ _ (N_positive m).ne']

lemma rep_sum_le (m : ℕ+) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ j : p.Tags m, f j.1) ≤ (N m : ℝ) * ∑ i, p.w i * f i := by
  rw [p.rep_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (p.weight_le ..) (hf i)) (N_positive m).le

def mass := ∑ i, p.w i

lemma mass_nonneg : 0 ≤ p.mass := Finset.sum_nonneg fun _ _ => p.nonneg _

lemma card_tags_le (m : ℕ+) :
    (Fintype.card (p.Tags m) : ℝ) ≤ N m * p.mass := by
  simpa only [mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    using p.rep_sum_le m (fun _ => 1) (fun _ => zero_le_one)

lemma tendsto_card_tags :
    Tendsto (fun m => (Fintype.card (p.Tags m) : ℝ) / N m) deep (𝓝 p.mass) := by
  have t : Tendsto (fun m => ∑ i, p.weight m i) deep (𝓝 p.mass) :=
    tendsto_finsetSum _ fun i _ => p.tendsto_weight i
  refine t.congr fun m => (eq_div_iff (N_positive m).ne').mpr ?_
  rw [mul_comm]
  simpa using (p.rep_sum m (fun _ => 1)).symm

def spin := ∑ i, p.w i * (p.r i : ℝ)^2

lemma slope_sq_le (m : ℕ+) :
    (∑ j, (p.slope m j : ℝ)^2) ≤ N m * p.spin :=
  p.rep_sum_le m (fun i => (p.r i : ℝ)^2) fun _ => sq_nonneg _

variable [RankLat L]

lemma cost_le (m : ℕ+) (Y : L) :
    (∑ j, (p.slope m j : ℝ)^2 * len (Y ⊓ p.cutAt m j)) ≤ N m * p.cost Y := by
  simp only [cost, mul_assoc]
  exact p.rep_sum_le m (fun i => (p.r i : ℝ)^2 * len (Y ⊓ p.U i))
    fun _ => mul_nonneg (sq_nonneg _) (len_nonneg _)

omit [RankLat L] in
private lemma rep_double (m : ℕ+) (f : ι → ι → ℝ) :
    (∑ j : p.Tags m, ∑ k : p.Tags m, f j.1 k.1) =
      (N m : ℝ)^2 * ∑ i, ∑ j, p.weight m i * p.weight m j * f i j := by
  simp_rw [p.rep_sum m (f _)]
  rw [← Finset.mul_sum, sq, mul_assoc]
  congr 1
  rw [p.rep_sum m (fun i => ∑ j, p.weight m j * f i j)]
  simp only [Finset.mul_sum, mul_assoc]

variable {X : Type} [AddCommGroup X]

/-- Finite lower bound from mesh at multiplier m. -/
def floorVal (d : X → Degree L) (e : X → X → ℝ) (x y : X) (B : ℕ) (m : ℕ+) : ℝ :=
  (N m : ℝ)^2 * base d e x y B +
    bonus (p.slope m) (pay d x y m B (p.slope m)) (p.cutAt m)

lemma tendsto_floorVal (d : X → Degree L) (e : X → X → ℝ) (x y : X) (B : ℕ) :
    Tendsto (fun m => p.floorVal d e x y B m / (N m : ℝ)^2) deep
      (𝓝 (p.lower d e x y B)) := by
  let u i := single d x y B (p.r i) (p.U i)
  let v i j := ((p.r i : ℝ) - p.r j)^2 * len (p.U i ⊓ p.U j)
  let g (w : ι → ℝ) := base d e x y B + (∑ i, w i * u i) +
    (∑ i, ∑ j, w i * w j * v i j) / 2
  have eg : p.lower d e x y B = g p.w := by
    simp only [lower,singles,cross,g,u,v,mul_assoc]
  rw [eg]
  have hg : Tendsto (fun m => g (p.weight m)) deep (𝓝 (g p.w)) :=
    (tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ =>
      (p.tendsto_weight i).mul_const (u i))).add
        ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          ((p.tendsto_weight i).mul (p.tendsto_weight j)).mul_const (v i j)).div_const 2)
  refine hg.congr fun m => (eq_div_iff (pow_ne_zero _ (N_positive m).ne')).mpr ?_
  simp only [floorVal, bonus, pairBonus, pay, slope, cutAt]
  rw [← Finset.mul_sum, p.rep_sum m u, p.rep_double m v]
  dsimp only [g]
  ring

end Pack

/-! ## Good samples -/

namespace Pack

variable {L : Type*} (p : Pack ι L) (T)

/-- Samples are intercepts. -/
abbrev Samples (m : ℕ+) := p.Tags m → grid T m

variable {T} {p} {m : ℕ+}

def raw (s : p.Samples T m) (j : p.Tags m) : T := s j

def Good (B : ℕ) (s : p.Samples T m) : Prop :=
  Clean (p.slope m) (raw s) (first T m (stops B m))

variable (T) (p) [DecidableEq ι]

def success (B : ℕ) (m : ℕ+) : ℝ :=
  𝔼 s : p.Samples T m, ind (Good B s)

lemma tendsto_success (B : ℕ) : Tendsto (p.success T B) deep (𝓝 1) := by
  let fail m := 𝔼 s : p.Samples T m, ind (¬Good B s)
  suffices h : Tendsto fail deep (𝓝 0) by
    rw [← sub_zero (1 : ℝ)]
    refine (tendsto_const_nhds.sub h).congr fun m => sub_eq_iff_eq_add.mpr ?_
    dsimp only [success, fail]
    rw [← Finset.expect_add_distrib, ← Fintype.expect_const (ι := p.Samples T m) (1 : ℝ)]
    refine Finset.expect_congr rfl fun s _ => ?_
    by_cases hs : Good B s
    · rw [ind_true hs, ind_false (not_not.mpr hs), add_zero]
    · rw [ind_true hs, ind_false hs, zero_add]
  obtain ⟨R,hR⟩ := (Set.finite_range (fun i => (p.r i).natAbs)).bddAbove
  have hr m (j : p.Tags m) : |p.slope m j| ≤ R := by
    rw [← Int.natCast_natAbs, Int.ofNat_le]
    exact hR ⟨j.1,rfl⟩
  let D := p.mass * ((p.mass + 2 * B) * (p.mass * (2 * R)^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_N_real.const_div_atTop D)
    (Eventually.of_forall fun m => Finset.expect_nonneg fun _ _ => ind_nonneg _) ?_
  filter_upwards [eventually_stops B] with m hm
  refine (prob_dirty (grid T m) (p.slope m) (first T m (stops B m)) R (hr m)).trans ?_
  rw [first_card _ hm, grid_card]
  dsimp only [stops]
  push_cast
  have hp := N_positive m
  have hn := p.mass_nonneg
  have hd : D / (N m : ℝ) = (N m * p.mass) *
      (((N m * p.mass + 2 * B * N m) * ((N m * p.mass) * (2 * R)^2)) /
        (N m : ℝ)^4) := by
    unfold D
    field_simp
  rw [hd]
  have := p.card_tags_le m
  gcongr

/-- With high probability, graphs don't hit earlier poles at the
horizontal slice. Uniform in slice and step. -/
lemma eventually_avoid (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in deep, ∀ k ≤ stops B m, ∀ z : T,
      (𝔼 s : p.Samples T m,
        ind (¬Avoid (p.slope m) (raw s) (first T m k) z)) ≤ ε := by
  let D := p.mass * (2 * B)
  have h := ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_N_real).const_div_atTop D
  filter_upwards [eventually_stops B, h.eventually (ge_mem_nhds hε)] with m hm h' k hk z
  refine (prob_hit (grid T m) (p.slope m) (first T m k) z).trans (le_trans ?_ h')
  rw [first_card _ (hk.trans hm), grid_card]
  dsimp only [Function.comp]
  have hp := N_positive m
  have hn := p.mass_nonneg
  have hd : D / (N m : ℝ)^2 =
      N m * p.mass * ((stops B m : ℝ) / (N m : ℝ)^4) := by
    unfold D stops
    push_cast
    field_simp
  rw [hd]
  push_cast
  have := p.card_tags_le m
  gcongr

end Pack

/-! ## Sweeping a family of meshes -/

variable {C : Stage} [C.Full] {V : C.Obj} {X : Type} [AddCommGroup X]
open Pack

/-- A run fixed at one width, with meshes provided for all multipliers. -/
structure Run (A : Atlas T X V) (x y : X) (p : Pack ι V.Cut) (B : ℕ) where
  frame (m : ℕ+) : Frame A x y m B (p.slope m)

namespace Run

variable {A : Atlas T X V} {x y : X} {p : Pack ι V.Cut} {B : ℕ}
variable (R : Run A x y p B) {m : ℕ+}

/-- Vertical face at step k. -/
def face (m : ℕ+) (k : ℕ) :=
  (R.frame m).ver (rail T m k)

/-- Step value is based on the wall. -/
def block (k : ℕ) (s : p.Samples T m) : (R.face m k).row.W.Cut :=
  (R.frame m).wall (raw s) (p.cutAt m) (first T m k) (rail T m k)

def zone (s : p.Samples T m) :=
  (R.frame m).zone (raw s) (p.cutAt m)

/-- Normalized expected rank, filtered to successes. -/
def step [DecidableEq ι] (m : ℕ+) (k : ℕ) : ℝ :=
  (𝔼 s : p.Samples T m, ind (Good B s) * len (R.block k s)) / N m

/-- Horizontal detection after all steps. -/
def Detect (m : ℕ+) : Prop :=
  ∀ z, ((R.frame m).hor z).row.test (first T m (stops B m)) ⊥ = ⊥

lemma sum_block (s : p.Samples T m) (hd : R.Detect m) :
    (∑ k ∈ Finset.range (stops B m), len (R.block k s)) = len (R.zone s) := by
  classical
  let g k := len ((R.frame m).stop (raw s) (p.cutAt m) (first T m k))
  have h k : len (R.block k s) = g k - g (k+1) := by
    simp only [block, g, first, Finset.range_add_one, Finset.image_insert]
    exact Mesh.len_wall ..
  simp_rw [h]
  rw [Finset.sum_range_sub']
  dsimp only [g]
  rw [(R.frame m).stop_eq_bot _ _ _ hd, len_bot, sub_zero]
  simp [first, Mesh.stop_empty, zone]

variable [DecidableEq ι]

/-- Successful lower bounds give a limiting total lower bound. -/
lemma total (d : X → Degree V.Cut) (e : X → X → ℝ)
    (hd : ∀ᶠ m in deep, R.Detect m)
    (h : ∀ m (s : p.Samples T m), Good B s →
      p.floorVal d e x y B m ≤ len (R.zone s)) :
    ∀ a < p.lower d e x y B, ∀ᶠ m in deep,
      a ≤ (∑ k ∈ Finset.range (stops B m), R.step m k) / N m := by
  intro a ha
  have t := (p.tendsto_success T B).mul (p.tendsto_floorVal d e x y B)
  rw [one_mul] at t
  filter_upwards [hd, t.eventually (le_mem_nhds ha)] with m hm ha'
  refine le_trans ha' ?_
  change p.success T B m * (_ / (N m : ℝ)^2) ≤ _
  unfold step
  rw [← Finset.sum_div, div_div, ← sq, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [← Finset.expect_sum_comm, success, Finset.expect_mul]
  refine Finset.expect_le_expect fun s _ => ?_
  rw [← Finset.mul_sum, R.sum_block s hm]
  by_cases hs : Good B s
  · exact mul_le_mul_of_nonneg_left (h m s hs) (ind_nonneg _)
  · rw [ind_false hs, zero_mul, zero_mul]

def shortfall (m : ℕ+) (k : ℕ) (Y : V.Cut) : ℝ :=
  𝔼 s : p.Samples T m, gap (R.block k s) ((R.face m k).row.thru Y)

lemma step_bound (k : ℕ) (hk : k < stops B m) (Y : V.Cut)
    (score : V.Cut → ℝ) (hn : 0 ≤ score Y + B * len Y)
    (hb : ∀ J : Finset T, (J.card : ℤ) = ∑ j, (p.slope m j)^2 →
      len ((R.face m k).row.thru Y ⊓ (R.face m k).row.test J ⊥) ≤
      N m * (score Y + B * len Y)) :
    R.step m k ≤ (R.shortfall m k Y) / N m + p.profile score B Y := by
  have hp := N_positive m
  rw [step, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne',
    mul_comm, shortfall,
    ← Fintype.expect_const (ι := p.Samples T m) ((N m : ℝ) * _),
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ => ?_
  rw [profile, mul_add]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl (p.cost_le m Y)))
  by_cases hs : Good B s
  · rw [ind_true hs, one_mul]
    exact (R.frame m).wall_bound (raw s) (p.cutAt m) (first T m k) (rail T m k)
      (hs.2 _ (rail_mem_first T hk)) Y _ hb
  · rw [ind_false hs, zero_mul]
    exact add_nonneg (gap_nonneg ..) (add_nonneg (mul_nonneg hp.le hn)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (len_nonneg _)))

lemma shortfall_top (m : ℕ+) (k : ℕ) : R.shortfall m k ⊤ = 0 := by
  simp [shortfall, Row.thru_top, gap_eq]

end Run
end OAI.NumberTheory.BSD.C11.D.Surface
