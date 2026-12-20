module

public import OAI.NumberTheory.BSD.C14.Cost.Purse
public import OAI.NumberTheory.ShaFiniteness.Direct.Metric
import OAI.NumberTheory.BSD.C14.Cost.Spread
import OAI.NumberTheory.ShaFiniteness.Flags.MixRead

@[expose] public section
noncomputable section

universe u
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {ι : Type} [Fintype ι]

lemma OAI.NumberTheory.ShaFiniteness.Blocks.mix_indic {L : Type*} [RankLat L]
    (b : Blocks L ι) (U : ι → L) :
    b.mix (fun i => indic (U i)) = indic (b.glue U) := by
  apply cut_ext; intro t
  simp only [Blocks.cut_mix, indic, cut_ind]
  split_ifs
  · exact b.split_top
  · rfl
  · exact b.split_bot

namespace OAI.NumberTheory.BSD.C14

@[simp] lemma blocksUnit_glue {L : Type*} [RankLat L] (U : Unit → L) :
    (blocksUnit L).glue U = U () := by simp [blocksUnit, Blocks.glue]

@[simp] lemma blocksUnit_mix {L : Type*} [RankLat L] (x : Unit → F L) :
    (blocksUnit L).mix x = x () := by
  apply cut_ext; intro t; rw [Blocks.cut_mix, blocksUnit_glue]

variable {σ : Type u} {B : Bank σ}
  {b : Blocks B.L ι} {g : ι → Gate} {Z S T : Finset (Addr σ)}
  {w : Finset ℕ} {x y : B.X} {X : B.L} {s t : ℝ}

/-! ### Independent blocks -/

namespace Bank

variable (B)

lemma here_glue (hb : ∀ i, B.Here Z (b.block i)) {U : ι → B.L} (h : ∀ i, B.Here Z (U i)) :
    B.Here Z (b.glue U) :=
  B.here_iSup fun i => (hb i).inf (h i)

lemma on_mix (hb : ∀ i, B.Here Z (b.block i)) {x : ι → B.X} (h : ∀ i, B.On Z (x i)) :
    B.On Z (b.mix x) := by
  intro t; rw [Blocks.cut_mix]
  exact B.here_glue hb (fun i => h i t)

lemma move_mix (b : Blocks B.L ι) (r : Rename σ)
    (hr : ∀ i, B.rename r (b.block i) = b.block i) (x : ι → B.X) :
    B.move r (b.mix x) = b.mix (fun i => B.move r (x i)) :=
  b.push_mix _ hr _

lemma act_mix (b : Blocks B.L ι) (g : Gate)
    (hg : ∀ i, B.gate g (b.block i) = b.block i) (x : ι → B.X) :
    B.act g (b.mix x) = b.mix (fun i => B.act g (x i)) :=
  b.push_mix _ hg _

lemma sum_len_block (b : Blocks B.L ι) :
    ∑ i, len (b.block i) = 1 := b.mass.trans B.total_eq

lemma sum_len_block_mul (b : Blocks B.L ι) (a : ℝ) :
    ∑ i, len (b.block i) * a = a := by rw [← Finset.sum_mul, B.sum_len_block, one_mul]

lemma sum_len_block_mul_le (b : Blocks B.L ι) {a : ι → ℝ} {c : ℝ} (h : ∀ i, a i ≤ c) :
    ∑ i, len (b.block i) * a i ≤ c :=
  (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (len_nonneg _)).trans_eq
    (B.sum_len_block_mul b c)

variable (hb : ∀ i, B.Here Z (b.block i)) (hd : Disjoint Z S)
include hb hd

lemma len_glue {U : ι → B.L} (hU : ∀ i, B.Here S (U i)) :
    len (b.glue U) = ∑ i, len (b.block i) * len (U i) := by
  rw [b.len_glue]
  exact Finset.sum_congr rfl fun i _ => (hb i).len_inf (hU i) hd

lemma split (h : B.Here S X) : b.Split X := by
  refine eq_of_len_eq (b.glue_le (fun _ => inf_le_right)) ?_
  rw [B.len_glue hb hd (fun _ => h), B.sum_len_block_mul]

lemma fits (hx : B.On S x) : b.Fits x :=
  fun t => B.split hb hd (hx t)

lemma gap_glue {U V : ι → B.L} (hU : ∀ i, B.Here S (U i)) (hV : ∀ i, B.Here S (V i)) :
    gap (b.glue U) (b.glue V) = ∑ i, len (b.block i) * gap (U i) (V i) := by
  simp only [gap, b.glue_inf, B.len_glue hb hd hU, B.len_glue hb hd
    (fun i => (hU i).inf (hV i)), mul_sub, Finset.sum_sub_distrib]

lemma dist_glue {U V : ι → B.L} (hU : ∀ i, B.Here S (U i)) (hV : ∀ i, B.Here S (V i)) :
    dist (b.glue U) (b.glue V) = ∑ i, len (b.block i) * dist (U i) (V i) := by
  simp only [dist_eq_d1, d1_eq, B.gap_glue hb hd hU hV, B.gap_glue hb hd hV hU, mul_add,
    Finset.sum_add_distrib]

lemma gap_mix {x y : ι → B.X} (hx : ∀ i, B.On S (x i)) (hy : ∀ i, B.On S (y i)) :
    gap (b.mix x) (b.mix y) = ∑ i, len (b.block i) * gap (x i) (y i) := by
  simp_rw [← integral_gap_cut, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (integrable_gap_cut ..).const_mul (len (b.block i)))]
  refine integral_congr_ae (.of_forall fun t => ?_)
  beta_reduce
  rw [b.cut_mix, b.cut_mix]
  exact B.gap_glue hb hd (fun i => hx i t) (fun i => hy i t)

lemma len_mix {x : ι → B.X} (hx : ∀ i, B.On S (x i)) :
    len (b.mix x) = ∑ i, len (b.block i) * len (x i) := by
  have len' (z : B.X) : len z = gap z 0 - gap 0 z := by
    rw [gap, gap, len_zero, inf_comm]; ring
  simp_rw [len' (b.mix x), fun i => len' (x i), mul_sub, Finset.sum_sub_distrib]
  rw [← B.gap_mix hb hd hx (fun _ => B.on_zero _),
    ← B.gap_mix hb hd (fun _ => B.on_zero _) hx, b.fits_zero.mix_const]

lemma d1_mix {x y : ι → B.X} (hx : ∀ i, B.On S (x i)) (hy : ∀ i, B.On S (y i)) :
    d1 (b.mix x) (b.mix y) = ∑ i, len (b.block i) * d1 (x i) (y i) := by
  simp only [d1_eq, B.gap_mix hb hd hx hy, B.gap_mix hb hd hy hx, mul_add,
    Finset.sum_add_distrib]

lemma mix_cadd_left {y : ι → B.X} (hx : B.On S x) (hy : ∀ i, B.On S (y i)) :
    b.mix (fun i => cadd x (y i)) = cadd x (b.mix y) := by
  rw [b.mix_cadd (fun _ => B.fits hb hd hx) (fun i => B.fits hb hd (hy i)),
    (B.fits hb hd hx).mix_const]

end Bank

/-! ### Cost -/

namespace Purse.Sound

variable {p : Purse B} (hp : p.Sound)
include hp

lemma weigh_bot : p.weigh ⊥ = 0 := hp.weigh_neutral B.neutral.bot_mem
lemma weigh_top : p.weigh ⊤ = 0 := hp.weigh_neutral B.neutral.top_mem

private lemma weigh_chargeLip : ChargeLip p.weigh 1 :=
  ChargeLip.one hp.weigh_bot hp.weigh_lip

lemma continuous_weigh : Continuous p.weigh :=
  hp.weigh_chargeLip.continuous

lemma cost_nonneg (x) : 0 ≤ p.cost x :=
  spread_nonneg_of_forall_cut _ hp.weigh_top (fun _ => hp.weigh_nonneg _)

lemma cost_neutral (nx : B.Neutral x) : p.cost x = 0 :=
  spread_zero_of_forall_cut _ hp.weigh_top (fun t => hp.weigh_neutral (nx t))

lemma cost_zero : p.cost 0 = 0 := hp.cost_neutral B.neutral_zero

lemma cost_indic (X) : p.cost (indic X) = p.weigh X :=
  spread_ind (X := B.X) hp.weigh_bot _

lemma cost_dil (hs : 0 ≤ s) (x) : p.cost (dil s x) = s * p.cost x :=
  spread_dil hp.weigh_bot hs x

lemma cost_shift (x s) : p.cost (shift x s) = p.cost x :=
  spread_shift_of_top hp.weigh_top x s

lemma cost_lip (x y) : |p.cost x - p.cost y| ≤ d1 x y :=
  (hp.weigh_chargeLip.spread_lip x y).trans_eq (one_mul _)

lemma continuous_cost : Continuous p.cost :=
  hp.weigh_chargeLip.continuous_spread (X := B.X)

lemma cost_move (r x) : p.cost (B.move r x) = p.cost x := by
  apply spread_congr_levels _ _ rfl
  intro t; rw [B.cut_move, hp.weigh_rename]

lemma cost_act (g x) : p.cost (B.act g x) = p.cost x := by
  apply spread_congr_levels _ _ rfl
  intro t; rw [B.cut_act, hp.weigh_gate]

/-! ### Cost after shifts -/

section
variable (b g)

lemma turn_nonneg (x) : 0 ≤ p.turn b g x := hp.cost_nonneg _

lemma turn_zero : p.turn b g 0 = 0 := by
  simp only [turn, Bank.act_zero]
  rw [b.fits_zero.mix_const, hp.cost_zero]

lemma turn_indic (X) :
    p.turn b g (indic X) = p.weigh (b.glue (fun i => B.gate (g i) X)) := by
  simp only [turn, Bank.act_indic, b.mix_indic, hp.cost_indic]

lemma turn_shift (x s) : p.turn b g (shift x s) = p.turn b g x := by
  simp only [turn, Bank.act_shift, ← b.shift_mix, hp.cost_shift]

lemma turn_dil (hs : 0 ≤ s) (x) : p.turn b g (dil s x) = s * p.turn b g x := by
  simp only [turn, Bank.act_dil, ← b.dil_mix, hp.cost_dil hs]

lemma continuous_turn : Continuous (p.turn b g) :=
  hp.continuous_cost.comp (b.continuous_mix.comp (continuous_pi (fun i =>
    (B.isometry_act (g i)).continuous)))

/-- Prepending a common gate action fixing the blocks. -/
lemma turn_left_mul (a : Gate) (ha : ∀ i, B.gate a (b.block i) = b.block i) (x) :
    p.turn b (fun i => a * g i) x = p.turn b g x := by
  simp only [turn, B.act_mul, ← B.act_mix b a ha, hp.cost_act]

/-- Renaming addresses, assumed to preserve the decomposition. -/
lemma turn_rename (r : Rename σ) (hr : ∀ i, B.rename r (b.block i) = b.block i) (x) :
    p.turn b (fun i => Gate.rename r.bit.toEmbedding (g i)) (B.move r x) =
      p.turn b g x := by
  simp only [turn, ← B.move_act, ← B.move_mix b r hr, hp.cost_move]

lemma turn_lip_fits (hg : ∀ i, B.gate (g i) (b.block i) = b.block i)
    (hx : b.Fits x) (hy : b.Fits y) :
    |p.turn b g x - p.turn b g y| ≤ d1 x y := by
  refine (hp.cost_lip _ _).trans_eq ?_
  simp only [d1_eq, ← call_zero, ← displ_call]
  have H (x y) := b.displ_mix_push (fun i => B.gate (g i)) hg (fun _ => x) (fun _ => y)
  unfold Bank.act
  rw [H, H, hx.mix_const, hy.mix_const]

end

open scoped unitInterval

variable (hb : p.Sector Z b) (hg : ∀ i, (g i).On w) (hw : Disjoint Z (bits w))
  (hzs : Disjoint Z S) (hzt : Disjoint Z T) (hst : Disjoint S T) (hX : B.Here T X)
  (hx : B.On S x) (nx : B.Neutral x) (hy : B.On S y) (ny : B.Neutral y)

section
include hb hg hw hzs hx hy

lemma turn_lip : |p.turn b g x - p.turn b g y| ≤ d1 x y :=
  hp.turn_lip_fits _ _ (fun i => (hb.here i).gate_fix (hg i) hw.symm)
    (B.fits hb.here hzs hx) (B.fits hb.here hzs hy)

include hzt hst hX nx ny

lemma turn_add' :
    p.turn b g (cadd (cadd x y) (indic X)) ≤
      p.turn b g (cadd x (indic X)) + p.turn b g y := by
  simpa using hp.turn_add hb hg hw hzs hzt hst hX hx nx hy ny zero_le_one le_rfl

lemma turn_chord (u : I) :
    p.turn b g (cadd (chord x y u) (indic X)) ≤
      (1 - (u : ℝ)) * p.turn b g (cadd x (indic X)) +
         (u : ℝ) * p.turn b g (cadd y (indic X)) := by
  have L := sub_nonneg.mpr u.prop.2
  rw [chord_eq_cadd, ← hp.turn_dil b g L, ← hp.turn_dil b g u.prop.1,
    dil_cadd, dil_cadd]
  simpa using hp.turn_add hb hg hw hzs hzt hst hX (hx.dil (1 - u)) (nx.dil _)
    (hy.dil u) (ny.dil _) L u.prop.1
end

/-! ### Cancellation -/

lemma turn_blocksUnit (g x) :
    p.turn (blocksUnit B.L) g x = p.cost x := by
  rw [turn, blocksUnit_mix, hp.cost_act]

include hst hX hx nx

include hy ny in
private lemma cost_chord (u : I) :
    p.cost (cadd (chord x y u) (indic X)) ≤
      (1 - (u : ℝ)) * p.cost (cadd x (indic X)) +
         (u : ℝ) * p.cost (cadd y (indic X)) := by
  simpa only [hp.turn_blocksUnit] using hp.turn_chord hp.sector_blocksUnit
    (w := ∅) (g := fun _ => 1) (fun _ => Gate.on_one _) (by simp) (by simp) (by simp)
    hst hX hx nx hy ny u

/-- Halve variance by taking midpoint with an independent replica. -/
private lemma halve (h0 : len x = 0) :
    ∃ S' z, Disjoint S' T ∧ B.On S' z ∧ B.Neutral z ∧ len z = 0 ∧
      size z ^ 2 = size x ^ 2 / 2 ∧
      p.cost (cadd z (indic X)) ≤ p.cost (cadd x (indic X)) := by
  obtain ⟨r, hr, hd⟩ := Rename.exists_fresh hst (S ∪ T)
  obtain ⟨hs,ht⟩ := Finset.disjoint_union_right.mp hd
  let u : I := ⟨1/2, by constructor <;> norm_num⟩
  have h₁ := hx.mono (Finset.subset_union_left (s₂ := r.map S))
  have h₂ := (hx.move r).mono (Finset.subset_union_right (s₁ := S))
  have h₃ := Finset.disjoint_union_left.mpr ⟨hst, ht⟩
  refine ⟨_, _, h₃, h₁.chord h₂ u, nx.chord (nx.move r) u, ?_, ?_, ?_⟩
  · simp [len_chord, h0]
  · rw [size_sq_chord, dist_sq_eq, B.pair_eq hs.symm hx (hx.move r), h0, B.size_move]
    dsimp [u]; ring
  · apply (hp.cost_chord h₃ hX h₁ nx h₂ (nx.move r) u).trans_eq
    have hm := hp.cost_move r (cadd x (indic X))
    rw [B.move_cadd, (Bank.on_indic.mpr hX).move_fix hr] at hm
    rw [hm]; ring

private lemma cost_lower_bound (h0 : len x = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : δ ≤ p.cost (indic X) - p.cost (cadd x (indic X))) (n : ℕ) :
    2^n * δ^2 ≤ size x ^ 2 := by
  induction n generalizing S x with
  | zero =>
    rw [pow_zero, one_mul]
    apply pow_le_pow_left₀ hδ (h.trans _)
    apply (le_abs_self _).trans ((hp.cost_lip _ _).trans _)
    apply (d1_le ..).trans_eq
    rw [B.rate_eq, Real.sqrt_one, one_mul, dist_comm, dist_cadd_right]
  | succ n ih =>
    obtain ⟨_, _, hz, hz', nz, lz, sz, cz⟩ := hp.halve hst hX hx nx h0
    specialize ih hz hz' nz lz (h.trans (sub_le_sub_left cz _))
    rw [sz] at ih
    rw [pow_succ', mul_assoc]
    linarith only [ih]

private lemma cost_lower (h0 : len x = 0) :
    p.cost (indic X) ≤ p.cost (cadd x (indic X)) := by
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (size x ^ 2 / (p.cost (indic X) - p.cost (cadd x (indic X))) ^ 2) one_lt_two
  rw [div_lt_iff₀ (pow_pos (sub_pos.mpr h) _)] at hn
  exact hn.not_ge (hp.cost_lower_bound hst hX hx nx h0 (sub_nonneg.mpr h.le) le_rfl n)

lemma cost_cancel :
    p.cost (cadd x (indic X)) = p.weigh X := by
  rw [← hp.cost_indic]
  apply le_antisymm
  · simpa [hp.turn_blocksUnit, hp.cost_neutral nx] using hp.turn_add' hp.sector_blocksUnit
      (w := ∅) (g := fun _ => 1) (fun _ => Gate.on_one _) (by simp) (by simp) (by simp)
      hst hX (B.on_zero _) B.neutral_zero hx nx
  · simpa only [cadd_shift_left, hp.cost_shift] using
      hp.cost_lower hst hX (hx.shift (-len x)) (nx.shift _) (by simp [len_shift, B.rate_eq])

end Purse.Sound
end OAI.NumberTheory.BSD.C14
