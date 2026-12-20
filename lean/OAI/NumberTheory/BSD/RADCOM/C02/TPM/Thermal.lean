module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Basic
public import OAI.NumberTheory.HeckeWeil.T.Norm.Op

/-!
# RC to HW.T local norm bridge

ℓ¹ costs at infinity via snowflaked absolute value.
Builds on RC/HW.T.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.HeckeWeil.T

variable {S X Y K : Type} [Field K]

namespace OAI.NumberTheory.RankCircuits.Config.Flavor

variable (v : Flavor K) (t : ℕ+)

lemma c : (v.tariff t).c = if v.na then 0 else 1 / (t : ℝ) := by
  simp only [Tariff.c, tariff_arch, ite_not]
  cases v
  · rfl
  · rfl
  · change 2 / (t : ℝ) / 2 = 1 / (t : ℝ)
    ring

lemma scalar (a : v.L) :
    (v.tariff t).scalar a = scaleBot (v.k / (t : ℝ)) (logBot (v.av a)) := by
  by_cases ha : a = 0
  · simp [ha]
  unfold Tariff.scalar Tariff.charge
  rw [logBot_of_ne_zero ((v.tariff t).abv.pos ha).ne', scaleBot_coe,
    logBot_of_ne_zero (v.av.pos ha).ne', scaleBot_coe]
  cases v
  · have e : trivAV ℂ a = 1 := ite_eq_right ha
    change (↑(1 * Real.log (trivAV ℂ a)) : WithBot ℝ) =
      ↑(0 / (t : ℝ) * Real.log (trivAV ℂ a))
    simp [e]
  · rfl
  · change ℂ at a
    change (↑(2 / (t : ℝ) * Real.log (Real.sqrt ‖a‖)) : WithBot ℝ) =
      ↑(1 / (t : ℝ) * Real.log ‖a‖)
    rw [Real.log_sqrt (norm_nonneg _)]
    congr 1; ring

def raw (T : X → v.L) := if v.na then ⨆ x, v.av (T x) else ∑ᶠ x, v.av (T x)

lemma raw_nn (T : X → v.L) : 0 ≤ v.raw T := by
  unfold raw
  split
  · exact Real.iSup_nonneg fun _ => v.av.nonneg _
  · exact finsum_nonneg fun _ => v.av.nonneg _

lemma abv (a : v.L) : (v.tariff t).abv a =
    if v.na then v.av a else Real.sqrt (v.av a) := by cases v <;> rfl

lemma F (T : X → v.L) : (v.tariff t).F T =
    if v.na then v.raw T else Real.sqrt (v.raw T) := by
  simp only [Tariff.F, Tariff.magnitude, tariff_arch, ite_not, Function.comp_apply, abv, raw]
  split
  · rfl
  · simp only [Real.sq_sqrt (v.av.nonneg _)]

lemma mass_rep {T : X → v.L} {a : v.L} (h : v.raw T = v.av a) :
    (v.tariff t).mass T = (v.tariff t).scalar a := by
  rw [Tariff.mass, F, Tariff.scalar, abv, h]

lemma rep_av [Finite X] (T : X → v.L) : ∃ a, v.raw T = v.av a := by
  by_cases hn : v.na
  · unfold raw; rw [ite_eq_left hn]
    rcases isEmpty_or_nonempty X with hem | hne
    · exact ⟨0, by simp⟩
    let := Fintype.ofFinite X
    obtain ⟨x,-,hx⟩ := Finset.exists_max_image Finset.univ (fun x => v.av (T x))
      Finset.univ_nonempty
    exact ⟨T x, ciSup_eq_of_forall_le_of_forall_lt_exists_gt
      (fun y => hx y (Finset.mem_univ _)) (fun _ e => ⟨x,e⟩)⟩
  · have h := v.raw_nn T
    generalize v.raw T = r at *
    cases v
    · exact (hn rfl).elim
    · exact (hn rfl).elim
    · refine ⟨(r:ℂ), ?_⟩
      exact (Complex.norm_real _ |>.trans (by simp [abs_of_nonneg h])).symm

lemma tariff_mass [Finite X] {T : X → v.L} (hT : T ≠ 0) :
    (v.tariff t).mass T = ↑(v.k / (t : ℝ) * v.mass T) := by
  obtain ⟨a,ha⟩ := v.rep_av T
  have m := v.mass_rep t ha
  have : a ≠ 0 := by rintro rfl; simp [hT] at m
  rw [m, scalar, logBot_of_ne_zero (v.av.pos this).ne', scaleBot_coe, ← ha]
  rfl

lemma column_iff [Fintype X] (T : X → v.L) (a : v.L) :
    ColumnBound v.av v.na (v.av a) T ↔ (v.tariff t).mass T ≤ (v.tariff t).scalar a := by
  rw [Tariff.mass, Tariff.scalar, Tariff.charge_le_charge _ ((v.tariff t).F_nonneg _)
    ((v.tariff t).abv.nonneg _), F, abv, raw]
  unfold ColumnBound
  split
  · exact ⟨fun h => Real.iSup_le h (v.av.nonneg _), fun h x =>
      (le_ciSup (Finite.bddAbove_range _) x).trans h⟩
  · rw [Real.sqrt_le_sqrt_iff (v.av.nonneg _), finsum_eq_sum_of_fintype]

lemma scalar_sum [Fintype X] (f : X → v.L) :
    (v.tariff t).scalar (∑ x, f x) ≤ (v.tariff t).mass f := by
  by_cases hn : v.na
  · rw [Tariff.mass_eq]
    simpa [c, hn] using (v.tariff t).scalar_sum f
  rw [Tariff.scalar, Tariff.mass, Tariff.charge_le_charge _ ((v.tariff t).abv.nonneg _)
    ((v.tariff t).F_nonneg _), abv, F, raw, ite_eq_right hn, ite_eq_right hn, ite_eq_right hn,
    finsum_eq_sum_of_fintype]
  exact Real.sqrt_le_sqrt (v.av.sum_le Finset.univ f)

lemma mass_sum [Fintype X] [Finite Y] (f : X → Y → v.L) :
    (v.tariff t).mass (∑ x, f x) ≤ soft (v.tariff t).c (fun x => (v.tariff t).mass (f x)) := by
  let := Fintype.ofFinite Y
  simp_rw [Tariff.mass_eq, Finset.sum_apply]
  rw [soft_comm]
  exact soft_mono (v.tariff t).c_nonneg fun y => by
    simpa only [Tariff.mass_eq] using v.scalar_sum t (fun x => f x y)

lemma fee_le_iff [Finite X] [Finite Y] (A : Matrix Y X v.L) (b) :
    (v.tariff t).feeOp A ≤ b ↔ ∀ x, (v.tariff t).mass (fun y => A y x) ≤ b := by
  classical
  let := Fintype.ofFinite X
  rw [Tariff.feeOp_le]
  constructor
  · intro h x
    have e : mv A (Pi.single x 1) = fun y => A y x := funext fun _ => by simp
    simpa [e, Tariff.mass_single] using h (Pi.single x 1)
  intro h T
  have e : mv A T = ∑ x, T x • (fun y => A y x) := by
    ext; simp [mv_apply, mul_comm]
  rw [e, (v.tariff t).mass_eq T, ← soft_add_const]
  refine (v.mass_sum t _).trans (soft_mono (v.tariff t).c_nonneg fun x => ?_)
  rw [Tariff.mass_smul]
  exact add_le_add le_rfl (h x)

lemma exists_fee [Finite X] [Finite Y] (A : Matrix Y X v.L) :
    ∃ a, (v.tariff t).feeOp A = (v.tariff t).scalar a := by
  rcases isEmpty_or_nonempty X with hem|hne
  · exact ⟨0, by rw [Tariff.scalar_zero]; exact bot_unique ((v.fee_le_iff ..).mpr isEmptyElim)⟩
  let := Fintype.ofFinite X
  obtain ⟨x,-,h⟩ := Finset.exists_max_image Finset.univ
    (fun x => (v.tariff t).mass fun y => A y x) Finset.univ_nonempty
  obtain ⟨a,ha⟩ := v.rep_av fun y => A y x
  exact ⟨a,(le_antisymm ((v.fee_le_iff ..).mpr (fun z => h z (Finset.mem_univ _)))
    ((v.fee_le_iff ..).mp le_rfl x)).trans (v.mass_rep t ha)⟩

lemma local_fee [Finite X] [Finite Y] (p : QPrice S v.av v.na (v.k / (t : ℝ)))
    {L : Layout S X} {M : Layout S Y} {A : Matrix Y X v.L} (h : IsLocal L M A) (T) :
    p.val M (mv A T) ≤ p.val L T + (v.tariff t).feeOp A := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨a,ha⟩ := v.exists_fee t A
  rw [ha, scalar, add_comm]
  have hs : (L.prod M).Local (M.prod L) Prod.swap := fun _ _ _ g => ⟨g.2, g.1⟩
  refine p.bounded_kernel (f := fun i => A i.2 i.1) a (Layout.Pure.pull h hs)
    (fun x => (v.column_iff t ..).mpr ((v.fee_le_iff ..).mp ha.le x)) ?_
  intro y; simp [mv_apply, mul_comm]

lemma kernel [Fintype X] [Fintype Y] {L : Layout S X} {M : Layout S Y}
    {T : X → v.L} {U : Y → v.L} {f : X × Y → v.L}
    (hf : (L.prod M).Pure f) (hi : ∀ x, ColumnBound v.av v.na 1 (fun y => f (x,y)))
    (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    ∃ A, IsLocal L M A ∧ (v.tariff t).feeOp A ≤ 0 ∧ mv A T = U := by
  have hs : (M.prod L).Local (L.prod M) Prod.swap := fun _ _ _ g => ⟨g.2, g.1⟩
  refine ⟨Matrix.of fun y x => f (x,y), hf.pull hs,
    (v.fee_le_iff ..).mpr fun x => ?_, ?_⟩
  · rw [← Tariff.scalar_one (v.tariff t), ← v.column_iff, map_one]
    exact hi x
  · ext; simp [mv_apply, h, mul_comm]

end OAI.NumberTheory.RankCircuits.Config.Flavor
