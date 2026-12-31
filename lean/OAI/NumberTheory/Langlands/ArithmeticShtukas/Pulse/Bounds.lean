module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Motion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Link

/-!
# Band bounds and the prime lag link
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period _root_.NumberField
open Matrix.GeneralLinearGroup

variable {ι κ J E : Type} [Field E] [NumberField E]

namespace Bands

variable (B : Bands ι κ J) [Fintype κ]

def size : ℝ := ∑ a, (|B.lo a| + |B.hi a|)

lemma size_nonneg : 0 ≤ B.size :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma le_size (a) : |B.lo a| + |B.hi a| ≤ B.size :=
  Finset.single_le_sum (f := fun a => |B.lo a| + |B.hi a|)
    (fun _ _ => by positivity) (Finset.mem_univ _)

lemma len_le {t : J → ℝ} (ht : ∀ j, 0 ≤ t j) (a) :
    (B.sheet t).len a ≤ B.size + ((B.block a).map t).getD 0 := by
  have : 0 ≤ ((B.block a).map t).getD 0 := by cases B.block a <;> simp [ht]
  refine max_le ?_ (add_nonneg B.size_nonneg this)
  simp only [sheet]
  linarith [B.le_size a, le_abs_self (B.hi a), neg_le_abs (B.lo a)]

variable {B} in
lemma Good.forward {t : J → ℝ} (h : B.Good) (ht : ∀ j, B.size ≤ t j) : B.Forward t := by
  intro a
  simp only [sheet]
  cases he : B.block a
  · simpa using h.static a he
  · rename_i j
    change B.lo a ≤ B.hi a + t j
    linarith [B.le_size a, neg_le_abs (B.hi a), le_abs_self (B.lo a), ht j]


open Classical in
/-- Multiplicities express sums over bands compactly. -/
lemma mult_sum [Fintype J] {R : Type*} [Semiring R] (t : J → R) (i : ι) :
    ∑ j, t j * B.mult j i =
      ∑ a, if B.color a = i then ((B.block a).map t).getD 0 else 0 := by
  simp only [mult, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : B.color a = i
  · cases B.block a <;> simp [h]
  · simp [h]

set_option backward.isDefEq.respectTransparency.types false in
lemma mass_ge [Fintype J] (t : J → ℝ) (i : ι) :
    ∑ j, t j * B.mult j i ≤ B.size + (B.sheet t).mass i := by
  rw [mult_sum, size, Sheet.mass, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun a _ => ?_)
  simp only [sheet, Sheet.len]
  split
  · have := le_max_left ((B.hi a + ((B.block a).map t).getD 0) - B.lo a) 0
    linarith [le_abs_self (B.lo a), neg_le_abs (B.hi a)]
  · positivity

set_option backward.isDefEq.respectTransparency.types false in
lemma sheet_mult [DecidableEq ι] (t) (j : J) :
    (B.sheet t).mult {a | B.block a = some j} = fun i => (B.mult j i : ℤ) := by
  funext
  rw [Sheet.mult, mult, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [Set.mem_ofPred_eq, sheet]
  split_ifs <;> simp_all

end Bands

namespace BandData

variable [Fintype ι] [DecidableEq ι]
variable (D : BandData ι κ J E)

open Digit

lemma before [Fintype κ] {t : ℝ} (ht : 0 ≤ t) (x : J → Idele E)
    (hx : ∀ j, clocks x j ≤ t) :
    (D.scene x).Before (D.bands.size + t) := by
  intro a
  have h : D.bands.hi a ≤ D.bands.size := by
    linarith [D.bands.le_size a, le_abs_self (D.bands.hi a), abs_nonneg (D.bands.lo a)]
  apply add_le_add h
  cases D.bands.block a <;> simp [ht, hx]


variable {D} [DecidableEq J] [Fintype κ] [Fintype J] [IsGalois ℚ E]

set_option backward.isDefEq.respectTransparency.types false in
lemma shrink_split {p : Nat.Primes} (v : AbovePrime E p) (hv : v.val.ramIdx ℚ = 1)
    (hs : v.val.arFrob ℚ = 1) (j : J) (t) :
    D.shrink (Pi.single j 1) v 1 = (D.bands.sheet t).mult {a | D.bands.block a = some j} := by
  rw [Bands.sheet_mult]
  funext
  simp [shrink, ← v.order_arFrob hv, hs, Pi.single_apply]


set_option backward.isDefEq.respectTransparency.types false in
/-- The lag link at a split sector. -/
lemma Suited.link {S} (h : D.Suited S) {p : Nat.Primes} (hp : p ∉ S)
    (v : AbovePrime E p) (hs : v.val.arFrob ℚ = 1)
    (x y) (j : J) (hx : D.bands.size ≤ clocks x j)
    {T δ} (hd : 0 ≤ δ)
    (hT : T ≤ logP p.val * Real.exp (clocks x j - D.bands.size))
    (hc : ∀ k, |clocks y k - (clocks x k + (if k = j then logP p.val else 0))| ≤ δ)
    (hu : classes (shift v (Pi.single j 1) * y / x) ∈ D.small δ) :
    Scene.Link (D.scene x) (D.scene y) v T δ := by
  obtain ⟨g,hg⟩ := hu x _ rfl
  refine ⟨g,{a | D.bands.block a = some j}, h.good_scene hp v _, h.good_scene hp v _,
    hs, hg.lines, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hg.arch
    rw [h.toValid.real_shift] at this
    exact this
  · intro q hq hqp
    let r : Nat.Primes := ⟨q,hq.out⟩
    have := hg.finite r
    rw [h.toValid.fin_shift _ _ _ _ (fun he => hqp (congrArg Subtype.val he))] at this
    exact this

  · have hv := (h.base hp v).unram
    have := h.toValid.matches_shift v (Pi.single j 1) v hv 1 (one_smul _ _) y
    rw [shrink_split _ hv hs _ (clocks x)] at this
    unfold Lines.Matches at *
    exact this.trans ((D.lines.same_chart v).mpr (hg.finite p).symm)
  · refine ⟨rfl, fun a => ?_, fun a => ?_⟩
    · simpa only [scene, sheet, Bands.sheet, Sheet.lengthen, sub_self, abs_zero]
    · simp only [scene, sheet, Bands.sheet, Sheet.lengthen, Set.mem_ofPred_eq]
      cases D.bands.block a with
      | none => simpa
      | some k =>
        by_cases e : k = j
        · simpa [e, add_assoc] using hc k
        · simpa [e] using hc k
  · intro a ha
    change D.bands.block a = _ at ha
    simp [scene, sheet, Bands.sheet, ha]
    linarith [D.bands.le_size a, neg_le_abs (D.bands.hi a), le_abs_self (D.bands.lo a)]
  · intro a ha
    refine hT.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (logP_pos _).le)
    change D.bands.block a = _ at ha
    simp [scene, sheet, Bands.sheet, ha]
    linarith [D.bands.le_size a, neg_le_abs (D.bands.hi a), abs_nonneg (D.bands.lo a)]

end BandData

namespace Sheet

lemma hits_bound (S : Sheet ι κ) (a) {P u : ℝ} (hp : 0 < P) {f k : ℤ} (hf : 0 < f)
    {m : ℕ} (hlen : S.len a ≤ f * P * m) (N : Finset ℤ)
    (hb : ∀ n ∈ N, u + n * P ∈ S.band a) (h : ∀ n ∈ N, n % f = k) :
    N.card ≤ m := by
  rcases N.eq_empty_or_nonempty with rfl | hn
  · simp
  let l := N.min' hn
  have hl : l ∈ N := Finset.min'_mem N hn
  have eq (n) (hn : n ∈ N) : k + f * (n/f) = n :=
    (h n hn ▸ Int.emod_add_mul_ediv n f)
  have he : (Finset.Ico (l/f) (l/f + m)).card = m := by rw [Int.card_Ico]; omega
  rw [← he]
  refine Finset.card_le_card_of_injOn (· / f) (fun n hn => Finset.mem_Ico.mpr ⟨?_,?_⟩) ?_
  · exact Int.ediv_le_ediv hf (N.min'_le _ hn)
  · have hnf : n - l < f * m := by
      rw [← Int.cast_lt (R := ℝ), Int.cast_sub, Int.cast_mul, Int.cast_natCast,
        ← mul_lt_mul_iff_left₀ hp]
      linarith [(hb n hn).2, (hb l hl).1, (le_max_left _ _).trans hlen]
    rw [← mul_lt_mul_iff_right₀ hf]
    linarith [eq n hn, eq l hl]
  · intro n hn n' hn' (e : n / f = n' / f)
    exact (eq n hn).symm.trans (by rw [e, eq n' hn'])

open Classical in
lemma times_le_blocks [Fintype κ] (S : Sheet ι κ) {P} (hp : 0 < P) (θ : Equiv.Perm ι)
    {f : ℕ} (hf : 0 < f) (ht : θ ^ f = 1)
    (m : κ → ℕ) (hlen : ∀ a, S.len a ≤ f * P * m a) (u i) :
    S.times P θ u i ≤
      ∑ k ∈ Finset.range f, ∑ a, if S.color a = (θ ^ k)⁻¹ i then m a else 0 := by
  suffices ∀ N : Finset ℤ, ∑ n ∈ N, S.turn P θ n u i ≤
      ∑ k ∈ Finset.range f, ∑ a, if S.color a = (θ ^ k)⁻¹ i then m a else 0 by
    rw [times, finsum_def]
    split
    · exact this _
    · exact Nat.zero_le _
  intro N
  have hfp : (0 : ℤ) < f := Int.natCast_pos.mpr hf
  let k (n : ℤ) := (n % f).toNat
  have he (n) : n % f = k n := (Int.toNat_of_nonneg (Int.emod_nonneg _ hfp.ne')).symm
  have hk (n) (_ : n ∈ N) : k n ∈ Finset.range f := by
    rw [Finset.mem_range, ← Int.ofNat_lt, ← he]
    exact Int.emod_lt_of_pos _ hfp
  rw [← Finset.sum_fiberwise_of_maps_to hk]
  unfold turn count
  refine Finset.sum_le_sum (fun l _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

  split
  · refine S.hits_bound a (u := u) (k := l) hp hfp ?_ _ ?_ ?_
    · simpa using hlen a
    · exact fun _ hy => (Finset.mem_filter.mp hy).2.2
    · intro y hy
      rw [he, (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2]
  rename_i h
  rw [Nat.le_zero, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy, hc, -⟩ := Finset.mem_filter.mp hy
  rw [← Int.emod_add_mul_ediv y f, he, (Finset.mem_filter.mp hy).2, zpow_add, zpow_mul,
    zpow_natCast, zpow_natCast, ht, one_zpow, mul_one] at hc
  exact h hc

end Sheet

namespace Bands

variable [Fintype κ] [Fintype J] [Nonempty J]

lemma Good.test {B : Bands ι κ J} (h : B.Good)
    {P} (hp : 0 < P) (θ : Equiv.Perm ι) {f : ℕ} (hf : 0 < f) (ht : θ ^ f = 1)
    (t : J → ℝ) (ht0 : ∀ j, 0 ≤ t j)
    (m : J → ℕ) (hm : ∀ j, t j ≤ f * P * m j)
    (C : ℕ) (hc : B.size + 1 ≤ f * P * C)
    (ρ : Equiv.Perm ι) (S : Sheet ι κ)
    (hcol : ∀ a, S.color a = ρ (B.color a))
    (hlen : ∀ a, S.len a ≤ (B.sheet t).len a + 1) (u i) :
    S.times P θ u i ≤ ∑ j, ∑ k ∈ Finset.range f,
      (m j + Fintype.card κ * C) * B.mult j ((θ ^ k * ρ)⁻¹ i) := by
  classical
  let visit a := ((B.block a).map m).getD 0
  refine (S.times_le_blocks hp θ hf ht (fun a => visit a + C) (fun a => ?_) u i).trans ?_
  · have he : ((B.block a).map t).getD 0 ≤ f * P * visit a := by
      unfold visit
      cases B.block a with
      | none => simp
      | some j => exact hm j
    rw [Nat.cast_add]
    linarith [hlen a, B.len_le ht0 a]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_le_sum (fun k _ => ?_)
  let b := (θ ^ k * ρ)⁻¹ i
  calc
    _ ≤ ∑ a, ((if B.color a = b then visit a else 0) + C) := by
      refine Finset.sum_le_sum (fun a _ => ?_)
      split
      · rename_i ha
        have e : B.color a = b := by
          apply ρ.injective
          unfold b
          rw [mul_inv_rev, Equiv.Perm.mul_apply, ← hcol, ha]
          simp
        rw [ite_eq_left e]
      · exact Nat.zero_le _
    _ = ∑ j, m j * B.mult j b + Fintype.card κ * C := by
      have t : ∑ j, m j * B.mult j b = _ := (by simpa using B.mult_sum m b)
      rw [t, Finset.sum_add_distrib]
      simp [visit]
    _ ≤ _ := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      refine add_le_add le_rfl ?_
      let j := Classical.arbitrary J
      refine le_trans (Nat.le_mul_of_pos_right _ (h.pos j b)) ?_
      exact Finset.single_le_sum (f := fun j => Fintype.card κ * C * B.mult j b)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

end Bands

namespace BandData

open Digit

variable [Fintype ι] [DecidableEq ι]

lemma atP_ext {Λ Λ' : Period ι} (p : ℕ) [Fact p.Prime]
    (hr : Λ'.real = Λ.real) (hf : ∀ q [Fact q.Prime], q ≠ p → Λ'.fin q = Λ.fin q) :
    Λ.atP (Λ'.fin p) = Λ' := by
  have he {x y : Period ι} (hx : x.real = y.real) (hy : x.fin = y.fin) : x = y := by
    cases x; cases y; simpa using And.intro hx hy
  refine he (by rw [real_atP, hr]) ?_
  funext q hq
  by_cases e : q = p
  · subst q
    rw [fin_atP]
  · rw [fin_atP_of_ne _ _ e, hf q e]

lemma blocks (size L : ℝ) (hL : 0 < L) (r : ℕ) :
    ∃ B : ℝ, ∀ t : J → ℝ, (∀ j, 0 ≤ t j) →
      ∃ (m : J → ℕ) (C : ℕ), (∀ j, t j ≤ L * m j) ∧ size + 1 ≤ L * C ∧
        ∀ j, |t j - L * ((m j : ℝ) + r * C)| ≤ B := by
  let C := ⌈(size+1)/L⌉₊
  have b (x : ℝ) : x ≤ L * ⌈x/L⌉₊ := (div_le_iff₀' hL).mp (Nat.le_ceil _)
  refine ⟨L * (1 + r * C), fun t ht => ⟨fun j => ⌈t j / L⌉₊, C, fun j => b _, b _, fun j => ?_⟩⟩
  have e : L * (⌈t j / L⌉₊ - 1 : ℝ) < t j :=
    (lt_div_iff₀' hL).mp (sub_lt_iff_lt_add.mpr
      (Nat.ceil_lt_add_one (div_nonneg (ht j) hL.le)))
  rw [abs_le]
  constructor
  · linarith
  · have : 0 ≤ L * ((r : ℝ) * C) := by positivity
    linarith [b (t j)]

variable {D : BandData ι κ J E}
variable [Fintype κ] [Fintype J] [Nonempty J] [IsGalois ℚ E]

/-- Find the monitor screen by backing all the clocks up at a suitable slot.
Needed also after conjugating colors and after arbitrary translations. -/
lemma Suited.monitor {S} (h : D.Suited S) {p : Nat.Primes} (hp : p ∉ S)
    (v : AbovePrime E p) (σ : Gal(E/ℚ)) :
    ∃ B, ∀ x, (∀ j, 0 ≤ clocks x j) →
      ∃ y, (∀ j, |clocks y j| ≤ B) ∧
        (D.period x).atP ((D.period y).fin p.val) = D.period y ∧
        ((D.scene x).recolor σ).Large v ((D.period y).fin p.val) 1 := by
  let w : AbovePrime E p := ⟨σ⁻¹ • v.val, by
    rw [FinPlace.smul_def, FinPlace.p_restrict, v.property]⟩
  have he : σ • w.val = v.val := smul_inv_smul _ _
  have hf := v.val.inertiaDeg_pos ℚ
  have hv := (h.base hp v).unram
  let L := v.val.inertiaDeg ℚ * logP p.val
  obtain ⟨B,b⟩ := blocks (J := J) D.bands.size L
    (mul_pos (Nat.cast_pos.mpr hf) (logP_pos _)) (Fintype.card κ)
  refine ⟨B, fun x hx => ?_⟩
  obtain ⟨m,C,hm,hc,hb⟩ := b _ hx
  let n : J → ℤ := fun j => m j + Fintype.card κ * C
  refine ⟨shift w n * x, fun j => ?_, atP_ext _ (h.toValid.real_shift _ _ _) ?_, ?_⟩
  · have ew : w.val.inertiaDeg ℚ = v.val.inertiaDeg ℚ := FinPlace.inertiaDeg_smul ..
    rw [clocks_mul, clocks_shift _ _ (h.base hp w).unram, ew, add_comm, ← sub_eq_add_neg,
      mul_comm ((n j : ℤ) : ℝ)]
    simpa [n] using hb j
  · intro q hq e
    exact h.toValid.fin_shift _ _ _ ⟨q,hq.out⟩ (fun a => e (congrArg Subtype.val a))
  intro S' col len u _
  change D.lines.Within v ((D.period x).fin p.val) _ _
  refine (h.toValid.matches_shift w n v hv σ he x).within.mono (h.good_scene hp v x).splits ?_
  intro i
  let θ := D.lines.perm (v.val.arFrob ℚ)
  change (S'.times (logP p.val) θ u i : ℤ) ≤ _
  have ht : θ ^ v.val.inertiaDeg ℚ = 1 := by
    rw [← v.order_arFrob hv]
    unfold θ
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have := h.good.test (logP_pos p.val) θ hf ht _ hx m hm C hc (D.lines.perm σ) S'
    (fun _ => (congrFun col _).symm) len u i
  apply Int.ofNat_le.mpr this |>.trans
  simp [shrink, n, θ]

end BandData
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
