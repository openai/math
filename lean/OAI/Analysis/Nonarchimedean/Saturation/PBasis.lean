module

public import OAI.Analysis.Nonarchimedean.Saturation.Subfield
public import OAI.Analysis.Nonarchimedean.Saturation.Ultrapower
public import OAI.RingTheory.Frobenius.OrthonormalBasis
import OAI.RingTheory.Frobenius.Completion

/-!
# Saturation and p-bases

Bounds on coefficients show that a finite p-basis of a complete field remains a
p-basis in its metric ultrapower.

Consider a descending sequence of subfields stable under diagonalization. A
p-basis orthonormal in the intersection satisfies each weaker coefficient bound
eventually in the sequence. Otherwise a diagonal sequence of counterexamples
would contradict orthonormality in the intersection.
-/

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.Analysis.Nonarchimedean Ultraproduct

namespace OAI.Analysis.Nonarchimedean.Saturation

open Filter

local notation "U" => Filter.hyperfilter ℕ

variable {p : ℕ} {ι : Type*} [Finite ι]

universe u

/-- Polynomial norm estimates transfer along a norm-approximable inclusion. -/
public theorem HasNormApproximation.monomialBound {E Ω : Type u} [NormedField E] [NormedField Ω]
    {j : E →+* Ω} (h : HasNormApproximation j) {x : ι → E} {c : ℝ} (hx : PMonomialBound p x c) :
    PMonomialBound p (j ∘ x) c := by
  obtain ⟨A, _, i, f, g, F, hg, hf, hs, hF, lim⟩ := h
  intro d e
  choose a ha using fun e ↦ hs (d e)
  have H : ‖g (a e ^ p * pMonomial (i ∘ x) e)‖ ≤ c * ‖g (pSum p (i ∘ x) a)‖ := by
    refine le_of_tendsto_of_tendsto' (lim _) ((lim _).const_mul c) fun m ↦ ?_
    simp only [map_mul, map_pow, map_pMonomial, map_pSum, Function.comp_apply, hf]
    exact hx (f m ∘ a) e
  simpa only [map_mul, map_pow, map_pMonomial, map_pSum, Function.comp_def, ha, hg] using H

section Transfer

variable {E : Type*} [NormedField E]

private theorem represents_sum {c : ℕ → (ι → Fin p) → E}
    {d : (ι → Fin p) → Ultraproduct U (fun _ => E)}
    (x : ι → E) (h : ∀ e, Represents (fun n => c n e) (d e)) :
    Represents (fun n => pSum p x (c n)) (pSum p (fun i => Ultraproduct.diagonal U E (x i)) d) := by
  let := Fintype.ofFinite (ι → Fin p)
  simp only [pSum_eq, ← map_pMonomial]
  exact Represents.sum fun e _ => ((h e).pow _).mul (Ultraproduct.diagonal_represents ..)

variable [Fact p.Prime] [CharP E p] [CompleteSpace E] {x : ι → E}

private theorem ultrapower_pBasis (h : IsPBasis p x) :
    IsPBasis p (fun i => Ultraproduct.diagonal U E (x i)) := by
  choose δ hδ hcoeff using h.independent.coeff_bound
  constructor
  · have := charP_of_injective_ringHom (Ultraproduct.diagonal U E).toRingHom.injective p
    refine (isPIndependent_iff ..).mpr fun d hd => funext fun e => ?_
    have hsum := represents_sum (c := fun n e => (d e).rep n) x fun _ => (d _).represents
    rw [hd] at hsum
    change d e = 0
    by_contra hne
    have hle := le_of_tendsto_of_tendsto (((d e).represents.norm.pow p).mul_const (δ e))
      hsum.norm (Eventually.of_forall fun n => hcoeff e (fun e => (d e).rep n))
    exact (mul_pos (pow_pos (norm_pos_iff.mpr hne) p) (hδ e)).not_ge (hle.trans_eq norm_zero)
  · intro y
    let c n := h.coeff (y.rep n)
    have hc n : pSum p x (c n) = y.rep n := h.pSum_coeff _
    obtain ⟨a, ha⟩ := y.represents.bounded
    have hb e : EventuallyNormBounded U (fun n => c n e) := by
      refine Saturation.DiagonalStable.bounded_of_pow (q := p) (c := a / δ e)
        (ha.mono fun n hn => (le_div_iff₀ (hδ e)).mpr ((hcoeff _ _).trans ?_))
      rwa [hc]
    choose d hd using fun e => (hb e).exists_rep
    exact ⟨d, (represents_sum x hd).eq y.represents (Eventually.of_forall hc)⟩

public theorem IsMetricUltrapower.pBasis {Ω : Type*} [NormedField Ω] {j : E →+* Ω}
    (h : IsMetricUltrapower j) (hx : IsPBasis p x) :
    IsPBasis p (j ∘ x) := by
  obtain ⟨e, he⟩ := h
  simpa only [Function.comp_def, he] using (ultrapower_pBasis hx).map e ⟨e.injective, e.surjective⟩

end Transfer

variable {Z : Type*} [NormedField Z] {s : Saturation Z}

public theorem IsDiagonal.pSum_const
    (x : ι → Z) {a : ℕ → (ι → Fin p) → Z} {d : (ℕ → ℕ) → (ι → Fin p) → Z}
    (h : ∀ e, s.IsDiagonal (fun n => a n e) (fun i => d i e)) :
    s.IsDiagonal (fun n => pSum p x (a n)) (fun i => pSum p x (d i)) := by
  let := Fintype.ofFinite (ι → Fin p)
  simp only [pSum_eq]
  exact IsDiagonal.sum fun e => ((h e).pow _).mul (IsDiagonal.const _)

variable [NeZero p]

private theorem failure {x : ι → Z} {c : ℝ} (hx : ∀ i, ‖x i‖ = 1)
    (hc : 1 < c) (hp : ¬ PMonomialBound p x c) :
    ∃ a, c * ‖pSum p x a‖ ≤ 1 ∧ (∀ e, ‖a e‖ ≤ 1) ∧ ∃ e, ‖a e‖ = 1 := by
  unfold PMonomialBound at hp
  push Not at hp
  obtain ⟨a, e, he⟩ := hp
  rw [norm_mul, norm_pow, norm_pMonomial_eq_one hx, mul_one] at he
  obtain ⟨m, hm⟩ := Finite.exists_max (fun e => ‖a e‖)
  have hm' := he.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hm e) _)
  have hpos : 0 < ‖a m‖ := lt_of_pow_lt_pow_left₀ p (norm_nonneg _) (by
    rw [zero_pow (NeZero.ne p)]
    exact lt_of_le_of_lt (by positivity) hm')
  refine ⟨(a m)⁻¹ • a, ?_, fun j => ?_, m, ?_⟩
  · rw [pSum_smul, norm_mul, norm_pow, norm_inv, inv_pow, mul_left_comm,
      inv_mul_le_iff₀ (pow_pos hpos p), mul_one]
    exact hm'.le
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_one]
    exact hm j
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_cancel₀ hpos.ne']

/-- An orthonormal p-basis at the intersection is eventually nearly orthonormal. -/
public theorem DiagonalStable.iInf_pMonomialBound
    {D : ℕ → Subfield Z} {b : ι → ↑(⨅ n, D n)} {c : ℝ}
    (h : ∀ n, s.DiagonalStable (D n)) (hD : Antitone D)
    (hb : IsOrthonormalPBasis p b) (hc : 1 < c) :
    ∀ᶠ n in atTop, PMonomialBound p (Subfield.inclusion (iInf_le D n) ∘ b) c := by
  let b' n := Subfield.inclusion (iInf_le D n) ∘ b
  by_contra hn
  have hfail (n) : ¬ PMonomialBound p (b' n) c := fun hp =>
    hn ((eventually_ge_atTop n).mono fun k hk =>
      PMonomialBound.of_map (Subfield.inclusion (hD hk)) (fun _ => rfl) hp)
  choose a ha ha' ha'' using fun n => failure (x := b' n) hb.unit hc (hfail n)
  choose d hd using fun e => s.exists_diagonal (x := fun n => a n e)
    ⟨1, Eventually.of_forall fun n => ha' n e⟩
  let C := ⨅ n, D n
  have hd' : ∀ᶠ i in s.filter, ∀ e, d e i ∈ C :=
    eventually_all.mpr fun e => DiagonalStable.mem_iInf h hD (hd e) (fun n => (a n e).property)
  let b₀ j := (b j : Z)
  have hsum : s.IsDiagonal (fun n => pSum p b₀ (fun e => a n e))
      (fun i => pSum p b₀ (fun e => d e i)) := IsDiagonal.pSum_const _ hd
  obtain ⟨i, hi, hi', hi''⟩ := (hd'.and (hsum.norm.and
    (eventually_all.mpr fun e => (hd e).norm))).exists
  let w e : C := ⟨_, hi e⟩
  have hwn : c * ‖pSum p b w‖ ≤ 1 := by
    change c * ‖C.subtype _‖ ≤ 1
    rw [map_pSum]
    refine le_of_tendsto (hi'.const_mul c) (Eventually.of_forall fun n => ?_)
    have hle : c * ‖(D n).subtype (pSum p (b' n) (a n))‖ ≤ 1 := ha n
    rw [map_pSum] at hle
    exact hle
  have hw : ‖pSum p b w‖ < 1 := by
    by_contra! hge
    exact hc.not_ge ((le_mul_of_one_le_right (by positivity) hge).trans hwn)
  have he : ∀ᶠ n in U, ∀ e, ‖a n e‖ < 1 := by
    refine eventually_all.mpr fun e => (hi'' e).eventually (gt_mem_nhds ?_)
    rw [← one_pow p] at hw
    exact lt_of_pow_lt_pow_left₀ p zero_le_one
      ((le_norm_pSum hb.unit hb.bound w e).trans_lt hw)
  obtain ⟨n, hn⟩ := he.exists
  obtain ⟨e, he⟩ := ha'' n
  exact (hn e).ne he

end OAI.Analysis.Nonarchimedean.Saturation
