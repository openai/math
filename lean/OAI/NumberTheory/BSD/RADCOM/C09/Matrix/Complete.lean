module
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.Saturation
import OAI.NumberTheory.BSD.RADCOM.HMat.Reduce
import OAI.NumberTheory.BSD.RADCOM.HMat.LDL
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Quaternion Topology Classical


namespace Sky

variable {G : QGroup} {a n : ℕ}
variable (S : Sky G a) [S.CenterLaw]
variable {I : Type} [Finite I]

theorem center_scalar (d : ℝ) : S.center 0 (.scalar d) = max (a * d) 0 :=
  S.center_subsingleton _ ()

theorem center_zero_aug (D : HMat I) (d : ℝ) :
    S.center 0 (D.aug 0 d) = S.center 0 D * max (a * d) 0 := by
  rw [HMat.aug, ← Edges.block_zero, S.center_block, S.center_scalar]

theorem sat_zero_aug (D : HMat I) {d : ℝ} (hd : 0 ≤ d) :
    S.Sat (D.aug 0 d) (.inr ()) := by
  rw [sat_iff]
  intro s hs
  rw [aug_add_wdiag_inr, center_zero_aug, center_zero_aug, max_eq_left (by positivity),
    max_eq_left (by positivity), ← Edges.aug_zero, S.without_aug_inr]
  have ha : 0 < (a : ℝ) := by exact_mod_cast Basic.pos' S
  rw [mul_add, mul_div_cancel₀ _ ha.ne']
  ring

theorem sat_smul_one {d : ℝ} (hd : 0 ≤ d) (i : I) :
    S.Sat (d • (1 : HMat I)) i := by
  apply (S.sat_select _ (eraseEquiv i) (.inr ())).mp
  have e : (d • (1 : HMat I)).select (eraseEquiv i) =
      (d • (1 : HMat {j // j ≠ i})).aug 0 d := by
    rw [HMat.smul_select, HMat.select, HMat.one_push]
    apply HMat.ext
    rw [HMat.mat_smul, HMat.mat_cov, QMat.select_mul_adj (eraseEquiv i).injective,
      HMat.aug, HMat.scalar_eq_smul]
    hmat
  rw [e]
  exact S.sat_zero_aug _ hd

theorem sat_block_inr {D : HMat I} {i : I} (h : S.Sat D i)
    {J : Type} [Finite J] (D' : HMat J) :
    S.Sat (D'.block 0 D) (.inr i) := by
  apply (S.sat_select _ (Equiv.sumComm I J) (.inl i)).mp
  rw [HMat.select_sumComm_block, QMat.adj_zero]
  exact S.sat_block_inl h _

private theorem split_auxiliary (ih : S.Through n) (hn : 2 ≤ n)
    (D : HMat I) (x : QCol I) (j : I) (d : ℝ)
    (h : (D.aug x d).PosDef)
    (hd : ∀ i, i ≠ j → D i j = 0)
    (hx : ∀ i, i ≠ j → x i () = 0) :
    S.Sat (D.aug x d) (.inr ()) := by
  let e := (Equiv.sumAssoc {r // r ≠ j} Unit Unit).symm.trans
    (Equiv.sumCongr (eraseEquiv j) (Equiv.refl Unit))
  let B := (HMat.scalar (D.diagonal j)).aug (QMat.scalar (x j ())) d
  have hd' (i) (hi : i ≠ j) : D j i = 0 := by
    rw [← HMat.star_apply, hd i hi, star_zero]
  have he : (D.aug x d).select e = (cutMat D j).block 0 B := by
    apply HMat.ext_apply
    rintro (i|⟨⟩|⟨⟩) (k|⟨⟩|⟨⟩) <;>
      simp [e, cutMat, B]
    · exact hd i i.2
    · exact hx i i.2
    · exact hd' k k.2
    · exact hx k k.2
  apply (S.sat_select _ e (.inr (.inr ()))).mp
  have hp := h.select e.injective
  rw [he] at hp ⊢
  have hb := hp.lr
  rw [HMat.lr_block] at hb
  exact S.sat_block_inr (ih (by simpa) _ hb _) _

private theorem propagate_pair (ih : S.Through n) (hn : Nat.card I ≤ n+1)
    {D : HMat I} (hpd : D.PosDef) {i j : I} (hij : i ≠ j)
    (h : S.Sat D i) (x : QCol I)
    (hd : ∀ k, k ≠ i → k ≠ j → D k j = 0)
    (hx : ∀ k, k ≠ i → k ≠ j → x k () = 0) :
    S.Sat (D + x.cov) j := by
  have hp := hpd.of_le (le_add_of_nonneg_right x.cov_nonneg)
  refine S.sat_switch ih hn hp (i := i) ?_ j
  let j' : {k // k ≠ i} := ⟨j, hij.symm⟩
  by_cases hn' : 2 ≤ n
  · let t := (cutMat D i)⁻¹.quad (cutCol x i) + 1
    have hp0 : ((cutMat D i).aug (cutCol x i) t).PosDef :=
      (HMat.posDef_aug_iff ..).mpr
        ⟨hpd.select Subtype.val_injective, lt_add_of_pos_right _ zero_lt_one⟩
    have ht : 0 < t := HMat.posDef_scalar.mp hp0.lr
    have ha : 0 < (a : ℝ) := by exact_mod_cast Basic.pos' S
    refine S.sat_propagate h x (mul_nonneg ht.le ha.le) (fun u hu => ?_)
    rw [mul_div_cancel_right₀ _ ha.ne']
    have hle : D ≤ D + u • x.cov :=
      le_add_of_nonneg_right (smul_nonneg hu.1.le x.cov_nonneg)
    refine S.split_auxiliary ih hn' _ _ j' _ (hp0.of_le ?_) ?_ ?_
    · exact (HMat.block_le_block _).mpr ⟨HMat.select_mono _ hle, le_rfl⟩
    · intro k hk
      have hj : (k : I) ≠ j := fun he => hk (Subtype.ext he)
      rw [cutMat, HMat.select_apply]
      simp [QMat.col_mul_row_apply, j', hd k k.2 hj, hx k k.2 hj]
    · intro k hk
      simpa [cutCol] using hx k k.2 (fun he => hk (Subtype.ext he))
  · have : Subsingleton {k // k ≠ i} :=
      Finite.card_le_one_iff_subsingleton.mp (by have := card_cut i; omega)
    apply S.sat_propagate_two hpd h x hij
    intro r
    by_cases hr : r = i
    · exact .inl hr
    exact .inr (congrArg Subtype.val (Subsingleton.elim ⟨r,hr⟩ j'))

private def Good (x : QCol I) : Prop :=
  ∀ B : HMat I, B.PosDef → ∃ d : ℝ, ∀ D : HMat I, B ≤ D →
    (D.aug x d).PosDef ∧ S.Sat (D.aug x d) (.inr ())

private theorem propagate_good {D : HMat I} (hpd : D.PosDef) {i : I}
    (h : S.Sat D i) (x : QCol I) (hg : S.Good (cutCol x i)) :
    S.Sat (D + x.cov) i := by
  obtain ⟨d, hd⟩ := hg (cutMat D i) (hpd.select Subtype.val_injective)
  have hd' : 0 < d := HMat.posDef_scalar.mp (hd _ le_rfl).1.lr
  have ha : 0 < (a : ℝ) := by exact_mod_cast Basic.pos' S
  refine S.sat_propagate h x (mul_nonneg hd'.le ha.le) (fun u hu => ?_)
  rw [mul_div_cancel_right₀ _ ha.ne']
  exact (hd _ (HMat.select_mono _ (le_add_of_nonneg_right
    (smul_nonneg hu.1.le x.cov_nonneg)))).2

private theorem good_zero : S.Good (0 : QCol I) := by
  intro B hB
  refine ⟨1, fun D h => ⟨?_, S.sat_zero_aug _ zero_le_one⟩⟩
  rw [HMat.posDef_aug_iff, HMat.quad_zero]
  exact ⟨hB.of_le h, zero_lt_one⟩

private def Single (x : QCol I) (i : I) : Prop := ∀ k, k ≠ i → x k () = 0

omit [S.CenterLaw] in
private theorem good_add {p x : QCol I} {i : I} (hp : S.Good p) (hx : Single x i)
    (step : ∀ (D : HMat I) (d : ℝ), (D.aug p d).PosDef →
      S.Sat (D.aug p d) (.inr ()) →
      ∀ y : QCol (I ⊕ Unit), Single y.top i →
      S.Sat (D.aug p d + y.cov) (.inr ())) :
    S.Good (p+x) := by
  intro B hB
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, 0 < t ∧ (B - (t • x).cov).PosDef := by
    have c : Continuous (fun t : ℝ => B - (t • x).cov) := by fun_prop
    have lim : Tendsto (fun t : ℝ => B - (t • x).cov) (𝓝[>] 0) (𝓝 B) := by
      simpa using ((c.tendsto 0).mono_left nhdsWithin_le_nhds :
        Tendsto _ (𝓝[>] (0:ℝ)) _)
    exact (eventually_mem_nhdsWithin.and (lim.eventually hB.eventually)).exists
  obtain ⟨d, hd⟩ := hp _ ht'
  refine ⟨d + t⁻¹^2, fun D h => ?_⟩
  obtain ⟨hpd, hs⟩ := hd _ (sub_le_sub_right h _)
  let y := (t • x).vcat (t⁻¹ • (1 : QMat Unit Unit))
  have e : D.aug (p+x) (d + t⁻¹^2) =
      (D - (t • x).cov).aug p d + y.cov := by
    unfold HMat.aug y
    simp only [HMat.scalar_eq_smul]
    hmat [ht.ne']
  rw [e]
  refine ⟨hpd.of_le (le_add_of_nonneg_right y.cov_nonneg), step _ _ hpd hs _ ?_⟩
  intro k hk
  simp [y, hx k hk]

private theorem good_single (ih : S.Through n) (hn : Nat.card I ≤ n)
    (x : QCol I) (i : I) (hx : Single x i) :
    S.Good x := by
  rw [← zero_add x]
  refine S.good_add S.good_zero hx (fun D d hpd hs y hy => ?_)
  have hn' : Nat.card (I ⊕ Unit) ≤ n+1 := by simpa
  refine S.propagate_pair ih hn' hpd (i := .inl i) (by simp)
    (S.sat_switch ih hn' hpd hs _) y ?_ ?_
  · rintro (k | ⟨⟩) <;> simp
  · rintro (k | ⟨⟩)
    · exact fun h _ => hy k (by simpa using h)
    · simp

private theorem good_add_single (ih : S.Through n) (hn : Nat.card I ≤ n)
    {p x : QCol I} {i : I} (hp : S.Good p) (hx : Single x i) :
    S.Good (p+x) := by
  refine S.good_add hp hx (fun D d hpd hs y hy => S.propagate_good hpd hs y ?_)
  refine S.good_single ih (by rwa [← Nat.card_congr (eraseProbe I)]) _
    (eraseProbe I i) ?_
  intro k
  obtain ⟨k, rfl⟩ := (eraseProbe I).surjective k
  intro hk
  simpa [cutCol] using hy k (by simpa using hk)

private theorem good_any (ih : S.Through n) (hn : Nat.card I ≤ n)
    (x : QCol I) : S.Good x := by
  let := Fintype.ofFinite I
  rw [← QMat.one_mul x, ← QMat.diagId_univ, QMat.diagId_eq_sum, QMat.sum_mul]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact S.good_zero
  | insert i s hi ih' =>
    rw [Finset.sum_insert hi, add_comm]
    refine S.good_add_single ih hn (i := i) ih' ?_
    intro k hk
    simp [QMat.mul_assoc, QMat.col_mul_row_apply, QMat.unitCol_apply, hk]

theorem through_all (n : ℕ) : S.Through n := by
  induction n with
  | zero =>
    intro K _ hn D _ i
    have := card_cut i
    omega
  | succ n ih =>
    intro K _ hn D h i
    obtain ⟨d, hd, hle⟩ := h.exists_pos_lower
    rw [show D = d • 1 + (D - d • 1) by abel]
    refine HMat.nonneg_cov_induction (fun B => S.Sat (d • 1 + B) i)
      ?_ (fun B hb hs x => ?_) (sub_nonneg.mpr hle)
    · rw [add_zero]
      exact S.sat_smul_one hd.le i
    · rw [← add_assoc]
      exact S.propagate_good
        ((HMat.posDef_one.smul hd).of_le (le_add_of_nonneg_right hb)) hs x
        (S.good_any ih (by have := card_cut i; omega) _)

theorem sat_nonneg {D : HMat I} (h : 0 ≤ D) (i) : S.Sat D i := by
  have hc := closure_minimal (s := {D : HMat I | D.PosDef})
    (fun D hd => S.through_all _ le_rfl D hd i) (S.isClosed_sat i)
  rw [HMat.closure_posDef] at hc
  exact hc h

theorem center_aug_of_nonneg {D : HMat I} {x : QCol I} {d : ℝ} (h : 0 ≤ D.aug x d) :
    S.center 0 (D.aug x d) = (d * a) * S.center 0 D - S.rate 0 D x := by
  have hd : 0 ≤ d := HMat.diagonal_nonneg h (.inr ())
  have ha : 0 < (a : ℝ) := by exact_mod_cast Basic.pos' S
  have e := mul_div_cancel_right₀ d ha.ne'
  simpa only [e] using S.center_aug_of_sat D x (mul_nonneg hd ha.le)
    (by rw [e]; exact S.sat_nonneg h _)

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
