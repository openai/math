module

public import OAI.NumberTheory.Langlands.Cyc.Chamber
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Family
import OAI.NumberTheory.Langlands.Cyc.Potential
import OAI.NumberTheory.Langlands.TeichMul
import OAI.NumberTheory.Langlands.Witt.FrameZPow
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
# Scalar interpolation along chamber widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cyc

open Langlands


open Langlands.LatticeModifications FieldSetup Langlands.AG
open Langlands.BLine hiding Disk
open Finset

variable {p : Nat.Primes} {Z : Type} {r : Subring (Z → FrameC p)}
local notation "A" => AinfC p
local notation "ι" => algebraMap A (FrameC p)

/-- An analytic Teichmuller element of specified lower-bound on depth,
sharp at the center. -/
def Tracks (r : Subring (Z → FrameC p)) (c : Z) (d : Z → ℝ) : Prop :=
  ∃ f : Z → O p,
    (fun z => ι (WittVector.teichmuller p.val (f z))) ∈ r ∧
    (∀ z, ‖f z‖ ≤ Real.exp (-d z)) ∧ ‖f c‖ = Real.exp (-d c)

variable {c : Z} {d : Z → ℝ}

lemma Tracks.times (h : Tracks r c d) (n : ℕ) : Tracks r c (fun z => n * d z) := by
  obtain ⟨f, hf, hb, hc⟩ := h
  refine ⟨fun z => f z ^ n, ?_, fun z => ?_, ?_⟩
  · simp_rw [map_pow]
    exact pow_mem hf n
  · rw [norm_pow_eq, neg_mul_eq_mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb _) _
  · rw [norm_pow_eq, hc, neg_mul_eq_mul_neg, Real.exp_nat_mul]

lemma Tracks.root (hr : Scope.UniformRing r) (n : ℕ)
    (h : Tracks r c (fun z => (p : ℝ)^n * d z)) : Tracks r c d := by
  obtain ⟨f, hf, hb, hc⟩ := h
  let g z := (pfrobEquiv (O p) p.val ^ (-(n : ℤ))) (f z)
  have eq z : ‖g z‖ ^ p.val ^ n = ‖f z‖ := by
    unfold g
    rw [← norm_pow_eq, ← Witt.pfrobEquiv_pow_apply, zpow_neg, zpow_natCast]
    exact congrArg norm ((pfrobEquiv (O p) p.val ^ n).apply_symm_apply _)
  have hp : p.val ^ n ≠ 0 := pow_ne_zero _ p.prop.ne_zero
  refine ⟨g, ?_, fun z => ?_, ?_⟩
  · simp_rw [g, ← Witt.frob_zpow_teichmuller, ← Witt.Frame.frob_zpow_algebraMap]
    exact hr.turn hf _
  · apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le hp).mp
    rw [eq, ← Real.exp_nat_mul, Nat.cast_pow, mul_neg]
    exact hb _
  · apply pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le hp |>.mp
    rw [eq, ← Real.exp_nat_mul, Nat.cast_pow, mul_neg]
    exact hc



private lemma lift_div {x : O p} {D : ℝ} (hx : Real.exp (-D) ≤ ‖x‖) {a : A}
    (ha : a ∈ ideal p D) : WittVector.teichmuller p.val x ∣ a := by
  rw [ideal, Witt.mem_bracket] at ha
  have : ∀ i, x ∣ a.digit i := by
    intro i
    apply unitBall.dvd_iff_norm_le.mpr
    refine le_trans ?_ hx
    rw [← pRad_log (p := p.val)]
    exact ha i
  choose y hy using this
  obtain ⟨b, hb⟩ := WittVector.exists_digit (p := p.val) y
  refine ⟨b, WittVector.ext_digit fun i => ?_⟩
  rw [WittVector.digit_teichmuller_mul, hb]
  exact hy _

private lemma reg_prod {I : Type*} [Fintype I] (f : I → Z → O p)
    (hf : ∀ i, (fun z => ι (WittVector.teichmuller p.val (f i z))) ∈ r) :
    (fun z => ι (WittVector.teichmuller p.val (∏ i, f i z))) ∈ r := by
  have e : (fun z => ι (WittVector.teichmuller p.val (∏ i, f i z))) =
      ∏ i, (fun z => ι (WittVector.teichmuller p.val (f i z))) := by
    funext z; rw [map_prod, map_prod, Finset.prod_apply]
  rw [e]
  exact prod_mem (fun i _ => hf _)

lemma Tracks.sum {I : Type*} [Fintype I] {d : I → Z → ℝ}
    (h : ∀ i, Tracks r c (d i)) : Tracks r c (fun z => ∑ i, d i z) := by
  choose f hf hb hc using h
  refine ⟨fun z => ∏ i, f i z, ?_, fun z => ?_, ?_⟩
  · exact reg_prod f hf
  · rw [norm_prod, ← sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hb _ _)
  · rw [norm_prod, ← sum_neg_distrib, Real.exp_sum]; simp_rw [hc]



def HasLinear (r : Subring (Z → FrameC p)) (x : Z → K p) : Prop :=
  ∀ a : O p, (fun z => ι (WittVector.teichmuller p.val (clip (x z) - a))) ∈ r

lemma Spring.tracks (hr : Scope.UniformRing r) {x : Z → K p}
    (hx : ∀ z, Good (x z)) (hl : HasLinear r x) (s : Spring p (x c)) :
    Tracks r c (fun z => s.pot.u (pt (x z))) := by
  have band z : pt (x z) ∈ band p.val 0 :=
    (pt_mem_band le_rfl).mpr ⟨hx z, (hx z).vpos⟩
  have sv : (scale p.val).v (pt (x c)) = v (x c) := (scale_v _).trans depth_pt
  have uc : s.pot.u (pt (x c)) = v (x c) := by
    rw [s.pot.off _ (band _) (sv.trans_lt s.deep).ne, sv, min_eq_left s.deep.le]
  obtain ⟨N, hN⟩ := exists_multiple s.cap s.good.vpos
  apply Tracks.root hr N
  let b (j : Fin (p.val-1)) (i : Fin (p.val^N)) : O p :=
    ⟨Cyc.pole s.pole j i.val, (pole_norm s.good.disk ..).trans_le s.good.disk.norm_lt.le⟩
  let f z := ∏ j, ∏ i, (clip (x z) - b j i)
  have nf z : ‖f z‖ = ∏ j, ∏ i : Fin (p.val ^ N), dist (x z) (Cyc.pole s.pole j i.val) := by
    simp_rw [f, norm_prod, dist_eq_norm]
    conv_rhs => rw [← (hx z).disk.clip_val]
    rfl


  have exp (y : ℝ) : Real.exp (-((p : ℝ)^N * y)) = Real.exp (-y) ^ p.val ^ N := by
    rw [← Real.exp_nat_mul, Nat.cast_pow, mul_neg]
  refine ⟨f, reg_prod _ (fun j => reg_prod _ (fun i => hl _)), fun z => ?_, ?_⟩
  · rw [exp, nf, ← contact_iff_prod s.good (hx z).disk N
      ((s.pot.le _ (band _)).trans hN)]
    exact s.contact _ (hx _)
  have smaller : ‖s.pole‖ < ‖x c‖ := by
    by_contra! h
    have : Real.exp (-v (x c)) ≤ Real.exp (-v s.pole) := by
      rw [(hx c).exp, s.good.exp]
      exact pow_le_pow_left₀ (norm_nonneg _) h _
    exact (Real.exp_lt_exp.mpr (neg_lt_neg s.deep)).not_ge this
  have distEq j i : dist (x c) (Cyc.pole s.pole j i) = ‖x c‖ := by
    have : dist 0 (Cyc.pole s.pole j i) < dist (x c) 0 := by
      rwa [dist_zero_left, dist_zero_right, pole_norm s.good.disk]
    rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ this.ne',
      max_eq_left this.le, dist_zero_right]
  rw [nf, exp, uc, (hx c).exp]
  simp [distEq, ← pow_mul, Nat.mul_comm]


lemma Tracks.interpolate (hr : Scope.UniformRing r) (h : Tracks r c d)
    (hd : ∀ z, 0 ≤ d z) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    {a : A} (ha : a ∈ ideal p (v * d c)) :
    ∃ f : Z → A, f c = a ∧ (fun z => ι (f z)) ∈ r ∧ ∀ z, f z ∈ ideal p (u * d z) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (v-u))
    (show (1 : ℝ) < p by exact_mod_cast p.prop.one_lt)
  let b := (p : ℝ)^n
  have bp : 0 < b := pow_pos (Nat.cast_pos.mpr p.prop.pos) _
  let m := ⌈u * b⌉₊
  have lo : u ≤ (m:ℝ)/b := (le_div_iff₀ bp).mpr (Nat.le_ceil _)
  have hi : (m:ℝ)/b ≤ v := by
    have : 1 < b * (v-u) := (div_lt_iff₀ (by linarith)).mp hn
    apply (div_le_iff₀ bp).mpr
    exact le_of_lt ((Nat.ceil_lt_add_one (mul_nonneg hu bp.le)).trans (by linarith))
  have h' : Tracks r c (fun z => m / b * d z) := by
    apply Tracks.root hr n
    convert h.times m using 1
    funext z
    change b * (m / b * d z) = _
    rw [← mul_assoc, mul_div_cancel₀ _ bp.ne']
  obtain ⟨g, hgr, hgb, hgc⟩ := h'

  have : Real.exp (-(v * d c)) ≤ ‖g c‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hi (hd c)))).trans_eq hgc.symm
  obtain ⟨x, hx⟩ := lift_div this ha
  refine ⟨fun z => WittVector.teichmuller p.val (g z) * x, hx.symm, ?_, fun z => ?_⟩
  · simp_rw [map_mul]
    exact mul_mem hgr (hr.const _)
  · refine Ideal.mul_mem_right _ _ (teich_mem.mpr ((hgb z).trans ?_))
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right lo (hd z)))

namespace Chamber
variable {T δ D : ℝ} {target : Set (K p)} {x : Z → K p}

lemma width_pos {o : K p} (H : Chamber o target T δ D)
    (z) (hz : z ∈ H.openSet) : 0 < H.width z := by
  obtain ⟨b,hb,_,hb'⟩ := H.bounded
  exact hb.trans (hb' z hz).1


lemma interpolate (hr : Scope.UniformRing r) (H : Chamber (x c) target T δ D)
    (hx : ∀ z, pt (x z) ∈ H.openSet) (hl : HasLinear r x)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    {a : A} (ha : a ∈ ideal p (T * v)) :
    ∃ f : Z → A, f c = a ∧ (fun z => ι (f z)) ∈ r ∧
      ∀ z, f z ∈ ideal p (H.width (pt (x z)) * u) := by
  have good z : Good (x z) := by
    obtain ⟨_, hb, sub⟩ := H.banded
    exact ((pt_mem_band hb.le).mp (sub (hx z))).1
  let d z := ∑ i, (H.spring i).pot.u (pt (x z))
  have ht : Tracks r c d :=
    Tracks.sum (d := fun i z => (H.spring i).pot.u (pt (x z)))
      (fun i => (H.spring i).tracks hr good hl)
  have hd z : 0 ≤ d z :=
    nonneg_of_mul_nonneg_right ((H.formula _).symm ▸ (H.width_pos _ (hx z)).le) H.positive
  have hac : a ∈ ideal p (v * H.coeff * d c) := by
    rw [mul_assoc, ← H.formula, H.center, mul_comm]
    exact ha
  obtain ⟨f, he, hf, hf'⟩ := ht.interpolate hr hd
    (mul_nonneg hu H.positive.le) (mul_lt_mul_of_pos_right huv H.positive) hac
  refine ⟨f, he, hf, fun z => ?_⟩
  rw [mul_comm, H.formula, ← mul_assoc]
  exact hf' z

end Chamber
end OAI.NumberTheory.Langlands.Cyc
