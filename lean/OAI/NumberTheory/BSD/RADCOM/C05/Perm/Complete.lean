module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Service
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Walsh
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Selection
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SignSoft
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.OrbitSign
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Clearance

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Permutations
open scoped BigOperators
open Real PermCharge
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Sheet OAI.NumberTheory.BSD.RADCOM.Sep
open Finset
variable {n g h D : ℕ}
local notation "I" => Positions g h

/-! `ptest`, `btest` are the two sign families we request small motion for.
`rateA`, `rateB` check the sizes and corresponding bounds. -/

abbrev ATests (g h : ℕ) := Select g h × Signs (Positions g h)
abbrev Bits (g n : ℕ) := Fin g × Fin (nbits n)
abbrev BTests (g h n : ℕ) := Select g h × (Bits g n → ZMod 2)

variable (L : Layout n g h D)

def ptest (a : ATests g h) (i : Fin D) :=
  parity (L.finalPerm a.1 i) a.2

def bit (s : Select g h) (i : Fin D) (j : Bits g n) : ZMod 2 :=
  L.label i (j.1,s j.1) j.2

def btest (a : BTests g h n) (i : Fin D) : ZMod 2 :=
  ∑ j, a.2 j * bit L a.1 i j

theorem card_select (g h : ℕ) :
    Fintype.card (Select g h) ≤ 2^Fintype.card (Slots g h) := by
  simpa [Select, Slots, mul_comm g h, pow_mul] using
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := h)).le g)

theorem cardA (g h : ℕ) :
    Fintype.card (ATests g h) ≤ 2^(5*Fintype.card (Slots g h)) := by
  unfold ATests
  rw [Fintype.card_prod]
  apply (Nat.mul_le_mul_right _ (card_select g h)).trans
  simp [Signs, Positions, ZMod.card, count, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

include L in
theorem cardB :
    Fintype.card (BTests g h n) ≤ 2^(9*bits n*g) := by
  unfold BTests
  rw [Fintype.card_prod]
  apply (Nat.mul_le_mul_right _ (card_select g h)).trans
  rw [Fintype.card_fun, show Fintype.card (Bits g n) = g * nbits n by simp [Bits]]
  simp [ZMod.card, Slots, nbits, ← pow_add]
  refine Nat.pow_le_pow_right (by decide) ?_
  calc
    _ ≤ g * bits n + g * (8 * bits n) := Nat.add_le_add_right (Nat.mul_le_mul_left g L.bits_ge) _
    _ = _ := by ring

theorem rate_le {k m N : ℕ} (z b : ℕ) (d : 2 ≤ D) (hd : D = 2^N) (hk : 0 < k)
    (small : k ≤ 2^m) (pos : 0 < z) (lo : b ≤ z) (hi : z ≤ n) (mul : z * m ≤ b * N) :
    k ≤ D ∧ z * rateSq D n k ≤ 1 + (b : ℝ) := by
  constructor
  · rw [hd]
    exact small.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_mul_le_mul_left (mul.trans (Nat.mul_le_mul_right _ lo)) pos))
  unfold rateSq
  rw [mul_add]
  apply add_le_add
  · rw [eps, mul_one_div]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hi.trans (Nat.le_succ n))
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ (log_pos (by exact_mod_cast (show 1 < D from d)))).mpr
    have a : log k ≤ log ((2:ℝ)^m) := log_le_log (by positivity) (by exact_mod_cast small)
    apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg z)).trans
    rw [hd]
    push_cast
    rw [log_pow, log_pow, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast mul) (log_pos (by norm_num)).le

section Rates

variable [NeZero h]
include L

theorem rateA (d : 2 ≤ D) :
    Fintype.card (ATests g h) ≤ D ∧
    n * rateSq D n (Fintype.card (ATests g h)) ≤ 641 := by
  have hn : 640 ≤ n := by have := L.plenty; have := L.large; omega
  convert rate_le n 640 d L.rows Fintype.card_pos (cardA g h) (by omega) hn (le_refl n) ?_
    using 1
  · norm_num
  · apply (Nat.mul_le_mul_right _ L.bits_lower).trans
    exact le_of_eq (by ring)

theorem rateB (d : 2 ≤ D) :
    Fintype.card (BTests g h n) ≤ D ∧
    h * rateSq D n (Fintype.card (BTests g h n)) ≤ 10 := by
  have hh := L.large
  have hn := L.plenty
  convert rate_le h 9 d L.rows Fintype.card_pos (cardB L) (by omega) (by omega)
    (show h ≤ n by omega) ?_ using 1
  · norm_num
  · simp [Slots]; exact le_of_eq (by ring)

end Rates

/-! `clean` softens for all selected event signs. Thus low deletion influence
by the soft projection cost inequality. It gives the shift estimate first
off diagonal; diagonal events then follow by subtraction. -/

abbrev Keys (g h : ℕ) := Fin g × Slots g h

def keys (g h : ℕ) : List (Keys g h) := univ.toList

def marker (s : Select g h) (k : Keys g h) (i : Fin D) : ZMod 2 :=
  if L.π i (k.1, s k.1) = k.2 then 0 else 1

variable {C : Sheet} [C.Length] [C.Complete] (S : C.Stack (Fin D))
variable (x : S.total.Flag)

def clean (s : Select g h) : S.total.Flag :=
  S.soften (slack g h) (marker L s) (keys g h) x

theorem simple_clean (sx : Simple x) (s) : Simple (clean L S x s) :=
  S.simple_soften _ _ _ _ sx

variable [NeZero g] [NeZero h]

theorem cap_clean (cap : InCap (-0.5) 0.5 x) (s) :
    InCap (-0.5) 0.5 (clean L S x s) :=
  S.soften_inCap _ _ _ (slack_pos g h).le cap

theorem low_clean (cap : InCap (-0.5) 0.5 x) :
    LowInfluence S (S.total.rk / slack g h) (clean L S x) := by
  refine ⟨fun s i => S.soften (slack g h) (marker L s)
    ((keys g h).filter (fun k => k.1 != i)) x, ?_, ?_⟩
  · intro i s t eq
    apply S.soften_congr
    intro k hk
    have ne : k.1 ≠ i := by simpa using (List.mem_filter.mp hk).2
    funext j
    rw [marker, marker, eq _ ne]
  · intro s
    apply (le_div_iff₀' (slack_pos g h)).mpr
    refine (S.soften_deletion _ _ x (slack_pos g h).le Prod.fst).trans
      ((sub_le_self _ (sq_nonneg _)).trans ?_)
    apply (pow_le_pow_left₀ (size_nonneg x) cap.size_le_sqrt 2).trans
    rw [rate_F]
    change (0.5 * √S.total.rk)^2 ≤ S.total.rk
    rw [mul_pow, sq_sqrt S.total.rk_nonneg]
    linarith only [S.total.rk_nonneg]

theorem shift_clean (nt : C.NoTwo) (s : Select g h) (u v : I) (t) :
    (S.diagInd {i | L.finalPerm s i u = v}).map ((clean L S x s).atCut t) ≤
      (clean L S x s).atCut (t - slack g h) := by
  let z := clean L S x s
  let e (v) := S.diagInd {i | L.finalPerm s i u = v}
  have nn := (slack_pos g h).le
  have aux (v) (ne : u ≠ v) : (e v).map (z.atCut t) ≤ z.atCut (t - slack g h) := by
    dsimp only [e]
    rcases L.offdiag s ne with h0 | ⟨⟨j, p⟩, sel, q, he⟩
    · rw [h0, S.diagInd_empty, Arr.map_le_iff]
      intro y hy
      simp
    · rw [mem_selected] at sel
      change s j = p at sel
      subst p
      have bound : S.signFlag (marker L s (j,q)) z ≤ shift z (slack g h) :=
        S.signFlag_soften_le _ _ _ nn (by simp [keys])
      rw [he]
      simpa [marker] using (S.signFlag_le_shift nt _ _ nn).mp bound t
  by_cases hne : u ≠ v
  · exact aux _ hne
  obtain rfl := not_ne_iff.mp hne
  apply Arr.map_le_iff.mpr
  intro y hy
  have sum : ∑ j, e j y = y := S.sum_diagInd_apply _ (z.atCut_le _ hy)
  change e u y ∈ z.atCut (t - slack g h)
  rw [← add_sum_erase _ _ (mem_univ u)] at sum
  rw [eq_sub_of_add_eq sum]
  refine Cut.sub_mem _ (atCut_antitone z (sub_le_self t nn) hy) (Cut.sum_mem _ ?_)
  intro v hv
  exact Arr.map_le_iff.mp (aux _ (Ne.symm (mem_erase.mp hv).1)) _ hy

/-! If `btest` motion is small then there is a nearby flag with all selected
event signs fixing it (use that `bit` determines `marker`). So `clean` alters
x little. In particular the large sign displacement survives on average. -/

theorem dist_clean (nt : C.NoTwo) (s : Select g h) :
    dist x (clean L S x s)^2 ≤
      4 * 𝔼 w, S.dispSign x (btest L (s, w)) ^ 2 := by
  obtain ⟨y, dy, fix⟩ := S.exists_signFixed_bits x (bit L s)
  have eq : clean L S y s = y := by
    apply S.soften_fix _ _ _ (slack_pos g h).le
    intro k _
    apply S.signFlag_of_separates nt
    intro i j ne
    apply fix
    intro he
    apply ne
    have hb : L.label i (k.1, s k.1) = L.label j (k.1, s k.1) :=
      funext fun b => congrFun he (k.1, b)
    rw [marker, marker, ← L.spec, ← L.spec j, hb]
  calc
    _ ≤ (2 * dist x y)^2 := by
      apply pow_le_pow_left₀ dist_nonneg
      refine (dist_triangle_right _ _ y).trans ?_
      rw [two_mul]
      apply add_le_add le_rfl
      calc
        _ = dist (clean L S x s) (clean L S y s) := by rw [eq]
        _ ≤ _ := S.dist_soften ..
    _ = 4 * dist x y ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left dy (by norm_num)

theorem width_clean (nt : C.NoTwo) (cap : InCap (-0.5) 0.5 x)
    (a : Fin D → ZMod 2) (s : Select g h) :
    S.dispSign x a ^ 2 ≤ 2 * S.width (clean L S x s) (signVec a) +
      32 * 𝔼 w, S.dispSign x (btest L (s, w)) ^ 2 := by
  let z := clean L S x s
  have cz := cap_clean L S x cap s
  have dz : S.dispSign z a ^ 2 ≤ S.width z (signVec a) := by
    have b := dist_sq_cap cz ((S.via_signFlag a).inCap cz)
    rw [show (0.5:ℝ) - -0.5 = 1 by norm_num, one_mul, ← S.width_sign nt] at b
    exact b
  calc
    _ ≤ (S.dispSign z a + 2 * dist x z)^2 :=
      pow_le_pow_left₀ (S.dispSign_nonneg ..) (S.dispSign_le ..) _
    _ ≤ 2 * S.dispSign z a ^ 2 + 8 * dist x z ^ 2 := by
      linarith only [sq_nonneg (S.dispSign z a - 2 * dist x z)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left dz (by norm_num))
      (by dsimp only [z]; linarith only [dist_clean L S x nt s])

theorem avg_width_clean (nt : C.NoTwo) (cap : InCap (-0.5) 0.5 x)
    (a : Fin D → ZMod 2)
    (large : 0.00005 ^ 2 * S.total.rk ≤ S.dispSign x a ^ 2)
    (small : h * (𝔼 j, S.dispSign x (btest L j) ^ 2) ≤ 10 * S.total.rk) :
    S.total.rk / 10^10 ≤ 𝔼 s, S.width (clean L S x s) (signVec a) := by
  have b := le_expect univ_nonempty (fun s _ => width_clean L S x nt cap a s)
  rw [expect_add_distrib, ← mul_expect, ← mul_expect, ← expect_product',
    univ_product_univ] at b
  let E := 𝔼 j, S.dispSign x (btest L j) ^ 2
  have sm : 10^16 * E ≤ 10 * S.total.rk :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast L.large : (10:ℝ)^16 ≤ h)
      (expect_nonneg fun _ _ => sq_nonneg _)) small
  change S.dispSign x a ^ 2 ≤ _ + 32 * E at b
  linarith only [S.total.rk_nonneg, sm, large, b]

/-! Put together with the slot selection argument, and scale by √n. -/

variable (s : Select g h)

def candidate : PermObj C (Fin D) I :=
  ⟨S, L.finalPerm s, dil (√n) (clean L S x s)⟩

variable [NeZero n]

theorem candidate_shift (nt : C.NoTwo) :
    (candidate L S x s).Shift (shiftRate h * √n / √(Fintype.card I)) := by
  rw [Fintype.card_fin, mul_div_right_comm]
  have pn : 0 < √(n:ℝ) := sqrt_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos _))
  intro u v t
  dsimp only [candidate, PermObj.event, OAI.NumberTheory.ShaFiniteness.F.atCut]
  rw [cut_dil pn, cut_dil pn, sub_div, mul_div_cancel_right₀ _ pn.ne']
  exact shift_clean L S x nt s u v _

omit [NeZero g] [NeZero h] in
theorem pooled_candidate :
    (candidate L S x s).pooledWidth n = n * finalWidth L S s (clean L S x s) := by
  have pn : 0 < √(n:ℝ) := sqrt_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos _))
  rw [finalWidth, mul_expect]
  apply expect_congr rfl
  intro z _
  have e : (fun i => pooled (L.finalPerm s i) z) = (√n) • fullCharge L s z := by
    funext i
    simp [fullCharge, mul_div_cancel₀ _ pn.ne']
  dsimp only [candidate]
  rw [S.width_dil pn.le, e, S.width_smul, abs_of_pos pn, ← mul_assoc, mul_self_sqrt]
  positivity

omit [NeZero g] [NeZero h] [NeZero n] in
theorem avg_dispersion_candidate :
    (𝔼 s, (candidate L S x s).dispersion) ≤
      n * 𝔼 j, S.dispSign x (ptest L j)^2 := by
  unfold PermObj.dispersion
  rw [← expect_product', univ_product_univ, mul_expect]
  apply expect_le_expect
  intro j _
  let a := ptest L j
  change S.dispSign (dil (√n) (clean L S x j.1)) a ^ 2 ≤ n * S.dispSign x a ^ 2
  rw [S.dispSign_eq, (S.via_signFlag a).map_dil, dist_dil (sqrt_nonneg _),
    mul_pow, sq_sqrt (Nat.cast_nonneg _), ← S.dispSign_eq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (S.dispSign_nonneg ..) (S.dispSign_soften ..) _

theorem one_le_shiftRate (h : ℕ) [NeZero h] : 1 ≤ shiftRate h := by
  apply one_le_pow₀
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (by exact_mod_cast (NeZero.pos h : 1 ≤ h))

theorem select_candidate (nt : C.NoTwo) (pos : 0 < S.total.rk)
    (sx : Simple x) (cap : InCap (-0.5) 0.5 x)
    (a : Fin D → ZMod 2)
    (large : 0.00005 ^ 2 * S.total.rk ≤ S.dispSign x a ^ 2)
    (sp : n * (𝔼 j, S.dispSign x (ptest L j) ^ 2) ≤ 1000 * S.total.rk)
    (sb : h * (𝔼 j, S.dispSign x (btest L j) ^ 2) ≤ 10 * S.total.rk) :
    ∃ s, (candidate L S x s).GoodSep (shiftRate h) (1 / clipRate h) n := by
  obtain ⟨s, w, d⟩ := select_good L S _ (low_clean L S x cap) (cap_clean L S x cap) a
    (avg_width_clean L S x nt cap a large sb)
    (fun s => (candidate L S x s).dispersion) (fun _ => expect_nonneg fun _ _ => sq_nonneg _)
    ((avg_dispersion_candidate L S x).trans sp)
  refine ⟨s, ⟨pos, (simple_clean L S x sx s).dil _, ?_, d, ?_⟩, candidate_shift L S x s nt⟩
  · have b : √n * 0.5 ≤ shiftRate h * √n := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((by norm_num : (0.5:ℝ) ≤ 1).trans (one_le_shiftRate _))
        (sqrt_nonneg _)
    exact ((cap_clean L S x cap s).dil (sqrt_nonneg _)).mono (by simpa using b) b
  · rw [pooled_candidate, mul_comm _ (n : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)

variable [C.Linear ℚ] {D₀ : ℕ → ℕ}

include L in
theorem produce (sep : CatSep D₀ C) (big : D₀ n ≤ D) (d : 2 ≤ D) :
    ∃ Q : PermObj C (Fin D) I,
      Q.GoodSep (shiftRate h) (1 / clipRate h) n ∧ ∀ i, 0 < (Q.X.part i).rk := by
  have nlarge : 1000 ≤ n := by have := L.large; have := L.plenty; omega
  obtain ⟨cp, rp⟩ := rateA L d
  obtain ⟨cb, rb⟩ := rateB L d
  obtain ⟨A, x, one, sx, cap, sp, sb, a, large⟩ :=
    three sep nlarge big d L.rows (ptest L) (btest L) cp cb
  have part (i) : ((row A D).part i).rk = 1 := one
  have rk : (row A D).total.rk = D := by simp [Stack.rk_total, one]
  have pos : 0 < (row A D).total.rk := by
    rw [rk]
    exact_mod_cast (show 0 < D by omega)
  rw [← rk] at large
  refine (select_candidate L _ x (C.noTwo_of_linear ℚ) pos sx cap a large ?_ ?_).elim fun s good =>
    ⟨_, good, fun i => (part i).symm ▸ zero_lt_one⟩
  · refine (mul_le_mul_of_nonneg_left sp (Nat.cast_nonneg _)).trans ?_
    rw [rk, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (rp.trans (by norm_num)) (Nat.cast_nonneg _)
  · refine (mul_le_mul_of_nonneg_left sb (Nat.cast_nonneg _)).trans ?_
    rw [rk, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right rb (Nat.cast_nonneg _)

theorem result (sep : CatSep D₀ C) : HasPerm C := by
  obtain ⟨h, hh⟩ : ∃ h : ℕ, 10^16 ≤ h := ⟨_, le_rfl⟩
  have : NeZero h := ⟨by omega⟩
  refine ⟨_, one_le_shiftRate h, 1 / clipRate h, one_div_pos.mpr (clipRate_pos h), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (64*h)] with n hn
  obtain ⟨g, D, pg, d, ⟨L⟩⟩ := exists_layout n h hh hn (D₀ n)
  have : NeZero n := ⟨by omega⟩
  have : NeZero g := ⟨pg.ne'⟩
  exact ⟨_, count_pos g h, Fin D, inferInstance, produce L sep (le_of_max_le_left d)
    (le_of_max_le_right d)⟩

public theorem permService : PermService where
  hasPerm := result

end OAI.NumberTheory.BSD.RADCOM.Permutations
