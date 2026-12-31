module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Lobe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.RadiusPi
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Lane

/-!
# Mixing finite arrays on rectangular lobes

With a family of finite-stage radii in each row, build product predicates and use
`lobe` for their transfer up to QP slack and clearing denominators.
`Fielding.diag` and `Fielding.mix` give stability under integer scaling (with
radius cost) and mixing (QP budget), respectively.
Part of P9 TP IPC.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Billow
open Filter

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}}
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module (src n).R (V n)]
    {I J : ℕ → Type}

variable (src V I) in
/-- Cell model: each row has a submodule of the stage with its radius predicate. -/
structure Fielding where
  W : ∀ n, I n → Submodule (src n).R (V n)
  P : ∀ n, I n → ℝ → Set (V n)

namespace Fielding

variable (a : Fielding src V I)

def R (n : ℕ) (i : I n) (t : ℝ) : Set (a.W n i) := Subtype.val ⁻¹' a.P n i t

abbrev box (n : ℕ) := Point.Lane.box (a.W n)

abbrev band (n : ℕ) (t : ℝ) : Set (I n → V n) := {x | ∀ i, x i ∈ a.P n i t}

abbrev lobe (T : Transfer src κ) := T.lobe a.box a.band

structure Good (C : ℝ) : Prop where
  finite : ∀ᶠ n in uf.f, Finite (I n)
  cell : ∀ᶠ n in uf.f, ∀ i, ∃ v, Radius (src n) (mg n) v C (a.R n i)
  gauge : Gauge src (restricted a.box a.band)

variable {a} {b : Fielding src V J}
    {T : Transfer src κ} {x : T.lanes (fun n (_ : I n) => V n)}
    {y : T.lanes (fun n (_ : J n) => V n)}
    {r s : HR}

private theorem scales
    (ha : Gauge src (restricted a.box a.band))
    (hb : Gauge src (restricted b.box b.band))
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (l : ℕ → ℝ) (hl : ∀ᶠ n in uf.f, 1 ≤ l n) (hc : QP (uf.cls l * r / s))
    (hx : x ∈ a.lobe T r)
    (h : ∀ᶠ ω in T.env, T.rep x ω ∈ a.box (T.idx ω) →
      T.rep y ω ∈ b.box (T.idx ω) ∧ ∀ (z : ℤ) (t : ℝ), 1 ≤ t →
        z • T.rep x ω ∈ a.band (T.idx ω) t →
        z • T.rep y ω ∈ b.band (T.idx ω) (l (T.idx ω) * t)) :
    y ∈ b.lobe T s := by
  have hx' := (T.mem_submodule).mp (T.lobe_le a.box a.band r hx)
  have hy : y ∈ T.submodule b.box :=
    (T.mem_submodule).mpr (by filter_upwards [h,hx'] with _ hn hx using (hn hx).1)
  refine T.lobe_read ha hb hy hl ?_ hr hs hc
    (div_mul_cancel₀ _ (by positivity : s ≠ 0)).ge hx
  obtain ⟨_, _, -, hb⟩ := hb
  filter_upwards [T.eventually_iff.mp hl, h, hx', T.eventually_iff.mp hb] with ω hl h hx hb z t ht hxz
  let yz : b.box (T.idx ω) := ⟨z • T.rep y ω, zsmul_mem (h hx).1 _⟩
  refine (Point.Force.zero ?_).mono zero_le_one
  intro m
  exact hb.stable (one_le_mul_of_one_le_of_one_le hl ht) m (x := yz) ((h hx).2 z t ht hxz)

variable {C : ℝ}

theorem diag (ha : a.Good C) (hC : 1 ≤ C)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (k : ℕ → ℤ)
    (hk : QP (uf.cls (fun n => (k n : ℝ)) * r / s))
    (q : ∀ n, I n → ℤ) (hq : ∀ᶠ n in uf.f, ∀ i, |q n i| ≤ k n)
    (hx : x ∈ a.lobe T r)
    {y : T.lanes (fun n (_ : I n) => V n)}
    (he : ∀ᶠ ω in T.env, ∀ i, T.rep y ω i = q _ i • T.rep x ω i) :
    y ∈ a.lobe T s := by
  by_cases hp : ∀ᶠ n in uf.f, 1 ≤ k n
  swap
  · have hz : y = 0 := by
      have hp' : ∀ᶠ n in uf.f, ¬1 ≤ k n :=
        (UFrame.Transfer.not_rule uf fun i => 1 ≤ k i).mp hp
      apply T.ext
      filter_upwards [T.eventually_iff.mp hp', T.eventually_iff.mp hq, he,
        T.rep_zero (X := fun n => I n → V n)] with ω hk hq he hz
      rw [hz]
      funext i
      have := (abs_le.mp (hq i))
      rw [he, show q _ i = 0 by omega, zero_smul, Pi.zero_apply]
    rw [hz]; exact zero_mem _
  refine scales ha.gauge ha.gauge hr hs (fun n => C * (k n : ℝ)) ?_ ?_ hx ?_
  · exact hp.mono fun n hn => one_le_mul_of_one_le_of_one_le hC (by exact_mod_cast hn)
  · have hm : uf.cls (fun n => C * (k n : ℝ)) = uf.std C * uf.cls (fun n => (k n : ℝ)) := by
      ultra with n; rfl
    rw [hm, mul_assoc, mul_div_assoc]
    exact QP.mul (qp_std _) hk
  · filter_upwards [T.eventually_iff.mp hp, T.eventually_iff.mp hq, he, T.eventually_iff.mp ha.cell]
      with ω hp hq he hcell hx
    have hx' := (Point.Lane.mem _).mp hx
    refine ⟨(Point.Lane.mem _).mpr (fun i => by rw [he]; exact zsmul_mem (hx' i) _), ?_⟩
    intro z t ht hxi i
    rw [Pi.smul_apply, he, smul_comm]
    obtain ⟨_,hr⟩ := hcell i
    let u : a.W (T.idx ω) i := ⟨z • T.rep x ω i, zsmul_mem (hx' i) _⟩
    have hu : u ∈ a.R _ i t := hxi i
    change q _ i • u ∈ a.R _ i _
    have hp' : (1:ℝ) ≤ k (T.idx ω) := by exact_mod_cast hp
    by_cases hz : q (T.idx ω) i = 0
    · rw [hz, zero_smul]
      exact hr.mono le_rfl
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hp') ht) hr.zero
    have hpz : (1:ℝ) ≤ |(q (T.idx ω) i : ℝ)| := by
      exact_mod_cast Int.one_le_abs hz
    have hi : |(q (T.idx ω) i : ℝ)| ≤ (k (T.idx ω) : ℝ) := by exact_mod_cast hq i
    exact hr.mono
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hpz) ht)
      (by gcongr) (hr.zsmul ht _ hz hu)

private theorem budget (hC : 1 ≤ C) (f : ℕ → ℝ) (hf : QP' f) :
    ∃ l : ℕ → ℕ, (∀ n, f n ≤ 2 ^ l n) ∧ QP' (fun n => C ^ l n * (C * 2 ^ l n)) := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 2 by norm_num)
  have h (n) : ∃ i : ℕ, f n ≤ 2 ^ i ∧ (2:ℝ) ^ i ≤ 2 * (|f n| + 1) := by
    obtain ⟨i,lo,hi⟩ := exists_nat_pow_near (show (1:ℝ) ≤ |f n| + 1 by simp) (show (1:ℝ) < 2 by norm_num)
    refine ⟨i+1, ?_, ?_⟩
    · linarith [le_abs_self (f n)]
    · rw [pow_succ']; gcongr
  choose l hlo hhi using h
  have h2 : QP' (fun n => (2:ℝ) ^ l n) := by
    apply QP.mono (QP.mul (qp_std 2) (QP.add (show QP |uf.cls f| by simpa [QP] using hf) qp_one))
    · ultra with n; positivity
    · ultra with n; exact hhi n
  refine ⟨l, hlo, QP.mono
    (QP.mul (QP.pow h2 m) (QP.mul (qp_std C) h2)) ?_ ?_⟩
  · ultra with n; positivity
  · ultra with n
    rw [← pow_mul, mul_comm (l n) m, pow_mul]
    gcongr

theorem mix (ha : a.Good C) (hb : b.Good C) (hC : 1 ≤ C) (hr : 1 ≤ r)
    (k : ℕ → ℤ) (hk : QP' (fun n => (k n : ℝ)))
    (q : ∀ n, J n → I n → ℤ)
    (hq : ∀ᶠ n in uf.f, ∀ j, (∑ᶠ i, |q n j i|) ≤ k n ∧
      ∀ i, q n j i ≠ 0 → a.W n i = b.W n j ∧ a.P n i = b.P n j)
    (hx : x ∈ a.lobe T r)
    (he : ∀ᶠ ω in T.env, ∀ j, T.rep y ω j = ∑ᶠ i, q _ j i • T.rep x ω i) :
    y ∈ b.lobe T r := by
  obtain ⟨l, hlo, hqp⟩ := budget hC _ hk
  refine scales ha.gauge hb.gauge hr hr (fun n => C ^ l n * (C * 2 ^ l n)) ?_ ?_ hx ?_
  · exact Eventually.of_forall fun n =>
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC)
        (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num)))
  · rwa [mul_div_cancel_right₀ _ (by positivity : r ≠ 0)]
  · filter_upwards [T.eventually_iff.mp ha.finite, T.eventually_iff.mp hb.cell, T.eventually_iff.mp hq, he]
      with ω fin hc hq he hx
    let : Fintype (I (T.idx ω)) := Fintype.ofFinite _
    have hy (j i) (hne : q _ j i ≠ 0) : T.rep x ω i ∈ b.W _ j := by
      rw [← ((hq j).2 i hne).1]
      exact (Point.Lane.mem _).mp hx _
    constructor
    · refine (Point.Lane.mem _).mpr fun j => ?_
      rw [he, finsum_eq_sum_of_fintype]
      refine sum_mem fun i _ => ?_
      by_cases h : q _ j i = 0
      · rw [h, zero_smul]; exact zero_mem _
      exact zsmul_mem (hy _ _ h) _
    intro z t ht hxi j
    obtain ⟨_,hrad⟩ := hc j
    have hsum : (∑ᶠ i, |(q _ j i : ℝ)|) ≤ 2 ^ l (T.idx ω) := by
      refine le_trans ?_ (hlo _)
      simpa [finsum_eq_sum_of_fintype] using
        (Int.cast_le (R := ℝ)).mpr (hq j).1
    obtain ⟨u,hu,hu'⟩ := hrad.sparse ht (b.W _ j).subtype (x := z • T.rep x ω) hsum (by
      intro i hi
      refine ⟨⟨_, zsmul_mem (hy j i hi) z⟩, ?_, rfl⟩
      change _ ∈ b.P _ j t
      rw [← ((hq j).2 i hi).2]
      exact hxi i)
    have hm : (z • T.rep y ω) j = (b.W _ j).subtype u := by
      rw [hu', Pi.smul_apply, he, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm z _ _
    rw [hm]
    exact hu

end Fielding
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Billow
