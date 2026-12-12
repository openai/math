module

public import OAI.NumberTheory.EffectiveVojta.Transfer.ExpansionBounds
public import OAI.NumberTheory.EffectiveVojta.Transfer.JacobianGain

/-!
# From full to truncated penalties via an expansion

Choose one auxiliary target to round away all finite-place log terms in shifted
coordinates, up to small error; for the auxiliary coordinate itself we only pay
the one-step penalty (up to small error).
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

namespace Truncate

/-- Given costs `c a` and local eligibility conditions (`d a` nonpositive),
select a cost `f` that pointwise agrees with some eligible `c a`. It matters
that the new cost still belongs to the internal cost space. -/
theorem selectCost {A : Type} [Fintype A] [Nonempty A]
    (c d : A → M.Cost .rat) (hc : ∀ a, 0 ≤ c a)
    (hd : ∀ v, ∃ a, d a v ≤ 0) :
    ∃ f : M.Cost .rat, ∀ v, ∃ a, d a v ≤ 0 ∧ f v = c a v := by
  choose m hm using fun a => M.exists_mask (c a) (d a)
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun a => c a - m a), fun v => ?_⟩
  simp only [Cost.sup'_apply, Cost.sub_apply]
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a => c a v - m a v)
  rcases le_or_gt (d a v) 0 with h|h
  · exact ⟨a, h, by rw [ha, hm a, ite_eq_right (not_lt.mpr h), sub_zero]⟩
  · obtain ⟨b, hb⟩ := hd v
    refine ⟨b, hb, le_antisymm ?_ ?_⟩
    · rw [ha, hm a, ite_eq_left h, sub_self]
      exact (Cost.nonneg_iff (M := M) (K := .rat)).mp (hc _) v
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ b))
      rw [hm b, ite_eq_right (not_lt.mpr hb), sub_zero]

variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I] (P : Menu h I A)

theorem mass [Fintype A] {g : M.Cost .rat}
    (hg : ∀ v, ∃ a, g v ≤ M.logAbs (P.j a) v - penalty (P.y a) v) :
    ∃ f : M.Cost .rat, (∀ v, 0 ≤ f v) ∧ Modest H (M.mean f) ∧
      ∀ v, ∃ a, g v ≤ M.logAbs (P.j a) v - penalty (P.y a) v ∧ f v = full (P.y a) v := by
  have : Nonempty A := ⟨P.base⟩
  let c (a) := full (P.y a)
  have hc (a) : 0 ≤ c a := full_nonneg _
  let d (a) := g - (M.logAbs (P.j a) - penalty (P.y a))
  obtain ⟨f, hf⟩ := selectCost c d hc (by simpa only [d, Cost.sub_apply, sub_nonpos] using hg)
  have hf0 (v) : 0 ≤ f v := by
    obtain ⟨a, -, e⟩ := hf v
    rw [e]
    exact (Cost.nonneg_iff (M := M) (K := .rat)).mp (hc a) v
  refine ⟨f, hf0, ?_, by simpa only [d, c, Cost.sub_apply, sub_nonpos] using hf⟩

  have hle : f ≤ ∑ a, c a := Cost.le_iff.mpr fun v => by
    obtain ⟨a, -, e⟩ := hf v
    rw [e]
    exact Cost.le_iff.mp (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ a)) v
  refine Modest.of_le ?_ (M.mean_nonneg ((Cost.nonneg_iff (M := M) (K := .rat)).mpr hf0))
    (M.mean_mono hle)
  simp only [mean_sum]
  exact Modest.sum fun a _ =>
    Modest.of_le
      (Modest.sum (fun i _ => (Limited.ofNat 2).mul_modest (P.modest a i)))
      (M.mean_nonneg (hc _)) (mean_full_le _)

abbrev box (N : ℕ) := Set.Icc (-(N : ℤ)) N

lemma box_nonempty (N : ℕ) : Nonempty (box N) := ⟨⟨0, by simp, by simp⟩⟩

def expand (N : ℕ) : Expansion P Unit (I → box N) where
  key _ _ := ()
  n p i := p.2 i
  w _ _ := 1
  w_ne _ _ := one_ne_zero
  w_mem _ _ := one_mem _
  w_mod _ _ := one_mem _

lemma move (v : M.Place .rat) {x r : M.Q} (hx : x ≠ 0) (hr : r ≠ 0) (n : ℤ) :
    M.logAbs (x * r ^ n) v = M.logAbs x v + n * M.logAbs r v := by
  rw [M.logAbs_mul hx (zpow_ne_zero _ hr), Cost.add_apply,
    M.logAbs_apply (r ^ n), M.logAbs_apply r, map_zpow₀]
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, M.log_pow]
  | negSucc n =>
      rw [zpow_negSucc, M.log_inv, M.log_pow, Int.cast_negSucc, Nat.cast_succ, neg_mul]

variable [Finishing M] {N : ℕ}

omit [M.NumberFieldTheory .rat] in
/-- Small internal integer coefficients are standard. -/
lemma in_box {n : M.Z} (lo : -(N : M.Z) ≤ n) (hi : n ≤ N) :
    ∃ z : box N, (z.val : M.R) = M.ofInt n := by
  have hl : Limited (M.ofInt n : M.R) := by
    refine (Limited.natCast N).neg.of_le_of_le (Limited.natCast N) ?_ ?_
    · simpa [M.ofInt_neg] using M.ofInt_le.mpr lo
    · simpa using M.ofInt_le.mpr hi
  obtain ⟨z, rfl⟩ := Finishing.integer hl
  rw [← Int.cast_natCast (R := M.Z), ← Int.cast_neg, Int.cast_le] at lo
  rw [← Int.cast_natCast (R := M.Z), Int.cast_le] at hi
  exact ⟨⟨z, lo, hi⟩, (M.ofInt_intCast _).symm⟩

lemma auxiliary (hN : 0 < N) {f : M.Cost .rat} (hf : ∀ v, 0 ≤ f v) :
    ∃ r : M.Q, r ≠ 0 ∧ M.height r ≤ M.mean f ∧
      ∀ v a, f v = full (P.y a) v →
        ∃ b, full ((expand P N).coords (fun _ => r) (a, b)) v ≤
          penalty (P.y a) v + ((Fintype.card I + 1 : M.R) / N) * f v := by
  obtain ⟨r, hr, hh, hs⟩ := AuxiliaryLaws.rounding f hf N (Nat.cast_pos.mpr hN)
  simp only [ofInt_natCast] at hs
  refine ⟨r, hr, hh, fun v a he => ?_⟩
  by_cases hv : v.IsInf
  · have : Nonempty (box N) := box_nonempty N
    refine ⟨Classical.ofNonempty, ?_⟩
    rw [full_inf _ hv, he, full_inf _ hv, mul_zero, add_zero]
    exact (Cost.nonneg_iff (M := M) (K := .rat)).mp (penalty_nonneg _) v

  obtain ⟨h1, h2, h3⟩ := hs v hv
  have hd : |M.logAbs r v| ≤ penalty (P.y a) v + f v / N := by
    rw [penalty_apply _ v]
    split
    · rename_i hz
      simp [full_fin _ hv, hz] at he
      simpa [he] using h1
    · exact h2

  have shift (i : I) : ∃ z : box N, |M.logAbs (P.y a i * r ^ z.val) v| ≤ f v / N := by
    have hi : |M.logAbs (P.y a i) v| ≤ f v := by
      rw [he, full_fin _ hv]
      exact Finset.single_le_sum (f := fun i => |M.logAbs (P.y a i) v|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    obtain ⟨n, hlo, hhi, hn⟩ := h3 _ hi
    obtain ⟨z, ez⟩ := in_box hlo hhi
    exact ⟨z, by rwa [move v (P.y_ne _ _) hr, ez]⟩
  choose b hb using shift
  refine ⟨b, ?_⟩
  rw [full_fin _ hv, Fintype.sum_sum_type]
  simp only [expand, Expansion.coords, Expansion.z, Sum.elim_inl, Sum.elim_inr, one_mul,
    Fintype.sum_unique]
  refine (add_le_add (Finset.sum_le_sum (fun i _ => hb i)) hd).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

end Truncate

open Truncate
variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I]

/-- Mean gain bound with one-step penalty. -/
public theorem truncated [Finishing M] [Fintype A] (hb : FullBound h False) (P : Menu h I A)
    (g : M.Cost .rat)
    (hg : ∀ v, ∃ a, g v ≤ M.logAbs (P.j a) v - penalty (P.y a) v) :
    Minor H (M.mean g) := by
  obtain ⟨f, hf, hm, he⟩ := mass P hg
  let C₀ : M.R := Fintype.card I + 1
  have hC : Limited C₀ := (Limited.natCast _).add Limited.one
  refine minor_of_error h (hC.mul_modest hm) fun N hN => ?_
  obtain ⟨r, hr, hh, hs⟩ := auxiliary P hN hf
  have : Nonempty (box N) := box_nonempty _
  have ev : Minor H (M.mean (g - (C₀ / N) • f)) := by
    refine (expand P N).compare hb (r := fun _ => r)
      (fun _ => hr) (fun _ => hm.of_le (M.height_nonneg _) hh) False.elim ?_
    intro v
    obtain ⟨a, ha, ea⟩ := he v
    obtain ⟨b, hcost⟩ := hs v a ea
    refine ⟨(a, b), ?_⟩
    rw [Cost.sub_apply, Cost.smul_apply]
    change _ ≤ M.logAbs (P.j a) v - _
    unfold C₀
    linarith only [ha, hcost]
  simpa only [mean_sub, mean_smul, div_mul_eq_mul_div] using ev

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
