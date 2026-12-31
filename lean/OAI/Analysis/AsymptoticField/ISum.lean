module

public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.KSet
public import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.Growth
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Summation on hyperinteger ranges

All intervals closed. Under the near-internality hypothesis on the summand,
the sum defined by a primitive is well-defined and computed by summing on
integer representatives. We provide both primitive-based and representative-based API.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField
open Set
open scoped FastCol

variable [Scale]

/-! ## Branching on and cutting down integer intervals -/

theorem kSet_irange {a b : 𝓡} : KSet (irange a b) := by
  obtain ⟨A, ha⟩ := mem_cInt_iff.mp (cceil_mem a)
  obtain ⟨B, hb⟩ := mem_cInt_iff.mp (cfloor_mem b)
  let s (i : ℕ) : Set ℝ := {x | ∃ k ∈ Finset.Icc (A i) (B i), (k : ℝ) = x}
  have hit (u : RepresentativeSequence ℝ) (hu : Ev i, u i ∈ s i) :
    ∃ x ∈ irange a b, Represents u x := by
    obtain ⟨I, hi⟩ := holds_exists.mp hu
    obtain ⟨x, hx, r⟩ := exists_mem_irange ha hb (holds_and.mp hi).1
    exact ⟨x, hx, r.congr (holds_and.mp hi).2⟩
  refine ⟨s, fun u h => (hit u h).imp (fun _ => And.right), ?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨I, hi⟩ := mem_cInt_iff.mp h.1
    exact ⟨_, holds_exists.mpr ⟨I, holds_and.mpr
      ⟨(mem_irange_iff_ev ha hb hi).mp h, holds_of_all fun _ => rfl⟩⟩, hi⟩
  · rintro ⟨u, hu, r⟩
    obtain ⟨y, hy, r'⟩ := hit u hu
    rwa [r.eq r']

namespace NearlyInternalOn

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀] [Model Y Y₀] {a b : X → 𝓡} {f g : X → Y} {S : Set X}

theorem int_le (ha : NearlyInternalOn a S) (hb : NearlyInternalOn b S)
    (ai : ∀ x ∈ S, a x ∈ cInt) (bi : ∀ x ∈ S, b x ∈ cInt) :
    NearlyInternalOn (fun x => a x ≤ b x) S := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  refine ⟨fun i x => ⌊A i x + 1 / 2⌋ ≤ ⌊B i x + 1 / 2⌋, fun x z hz hx => ?_⟩
  exact represents_prop_iff.mpr ((repInt_round (ha hz hx) (ai _ hz)).le_iff
    (repInt_round (hb hz hx) (bi _ hz)))

theorem int_lt (ha : NearlyInternalOn a S) (hb : NearlyInternalOn b S)
    (ai : ∀ x ∈ S, a x ∈ cInt) (bi : ∀ x ∈ S, b x ∈ cInt) :
    NearlyInternalOn (fun x => a x < b x) S := by
  simpa only [not_le] using (hb.int_le ha bi ai).not

theorem int_eq (ha : NearlyInternalOn a S) (hb : NearlyInternalOn b S)
    (ai : ∀ x ∈ S, a x ∈ cInt) (bi : ∀ x ∈ S, b x ∈ cInt) :
    NearlyInternalOn (fun x => a x = b x) S := by
  simp_rw [le_antisymm_iff]
  exact (ha.int_le hb ai bi).and (hb.int_le ha bi ai)

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

lemma ite_int_eq (ha : NearlyInternalOn a S) (hb : NearlyInternalOn b S)
    (ai : ∀ x ∈ S, a x ∈ cInt) (bi : ∀ x ∈ S, b x ∈ cInt)
    (hf : NearlyInternalOn f {x ∈ S | a x = b x}) (hg : NearlyInternalOn g {x ∈ S | a x ≠ b x}) :
    NearlyInternalOn (fun x => if a x = b x then f x else g x) S :=
  (ha.int_eq hb ai bi).ni_ite .mv hf hg

lemma ite_int_le (ha : NearlyInternalOn a S) (hb : NearlyInternalOn b S)
    (ai : ∀ x ∈ S, a x ∈ cInt) (bi : ∀ x ∈ S, b x ∈ cInt)
    (hf : NearlyInternalOn f {x ∈ S | a x ≤ b x}) (hg : NearlyInternalOn g {x ∈ S | ¬a x ≤ b x}) :
    NearlyInternalOn (fun x => if a x ≤ b x then f x else g x) S :=
  (ha.int_le hb ai bi).ni_ite .mv hf hg

end NearlyInternalOn

section
variable {a b i j : 𝓡}

theorem irange_mono (ha : a ≤ i) (hb : j ≤ b) : irange i j ⊆ irange a b :=
  fun _ h => ⟨h.1, ha.trans h.2.1, h.2.2.trans hb⟩

theorem irange_here (hi : i ∈ irange a (b - 1)) : i ∈ irange a b :=
  irange_mono le_rfl (sub_le_self _ zero_le_one) hi

theorem irange_succ (hi : i ∈ irange a (b - 1)) : i + 1 ∈ irange a b :=
  ⟨add_mem hi.1 (one_mem _), hi.2.1.trans (le_add_of_nonneg_right zero_le_one),
    le_sub_iff_add_le.mp hi.2.2⟩

theorem irange_pred (ha : a ∈ cInt) (hi : i ∈ irange a b) (lt : a < i) :
    i - 1 ∈ irange a (b - 1) :=
  ⟨sub_mem hi.1 (one_mem _), le_sub_iff_add_le.mpr ((cInt_succ_le_iff ha hi.1).mpr lt),
    sub_le_sub hi.2.2 le_rfl⟩

end

section Main
variable {a b : 𝓡} {A B : RepresentativeSequence ℤ}
theorem mem_irange_succ {k : 𝓡} (hk : k ∈ irange a b) :
    k ∈ irange (cceil a) (cfloor b + 1) ∧ k + 1 ∈ irange (cceil a) (cfloor b + 1) := by
  have hlo := (cceil_le hk.1).mpr hk.2.1
  have hhi := (le_cfloor hk.1).mpr hk.2.2
  exact ⟨⟨hk.1, hlo, hhi.trans (lt_add_one _).le⟩, add_mem hk.1 (one_mem _),
    hlo.trans (lt_add_one _).le, add_le_add_left hhi _⟩

theorem mem_irange_sub_one {k a b : 𝓡} (hb : b ∈ cInt) :
    k ∈ irange a (b - 1) ↔ k ∈ cInt ∧ a ≤ k ∧ k < b := by
  rw [mem_irange]
  exact and_congr_right fun hk =>
    and_congr Iff.rfl (le_sub_iff_add_le.trans (cInt_succ_le_iff hk hb))

/-! ## Counting -/

/-- Number of terms. -/
def isize (a b : 𝓡) : 𝓡 := max (cfloor b + 1 - cceil a) 0

theorem isize_nonneg (a b : 𝓡) : 0 ≤ isize a b := le_max_right ..

theorem isize_int {m n : 𝓡} (hm : m ∈ cInt) (hn : n ∈ cInt) (h : m ≤ n + 1) :
    isize m n = n + 1 - m := by
  rw [isize, cfloor_eq_self hn, cceil_eq_self hm, max_eq_left (sub_nonneg.mpr h)]

theorem isize_half_open (ha : a ∈ cInt) (hb : b ∈ cInt) (hab : a ≤ b) :
    isize a (b - 1) = b - a := by
  rw [isize_int ha (sub_mem hb (one_mem _)) (by simpa), sub_add_cancel]

theorem isize_zero {n : 𝓡} (hn : n ∈ cInt) (hp : 0 ≤ n) :
    isize 0 (n - 1) = n := by
  rw [isize_half_open cInt.zero_mem hn hp, sub_zero]

theorem represents_isize (ha : RepInt A (cceil a)) (hb : RepInt B (cfloor b)) :
    Represents (fun i => ((Finset.Icc (A i) (B i)).card : ℝ)) (isize a b) := by
  have key (z : ℤ) : (z.toNat : ℝ) = max (z : ℝ) 0 := by norm_cast; omega
  simpa [Int.card_Icc, key,
    isize] using ((Represents.add hb Represents.one).sub ha).max Represents.zero

theorem norm_isize_centered {R : 𝓡} (h : 1 ≤ R) :
    ‖isize (-R) R‖ ≤ ‖R‖ := by
  have b : isize (-R) R ≤ 3 * R := by
    unfold isize
    apply max_le
    · linear_combination cfloor_le R + le_cceil (-R) + h
    · positivity
  simpa using norm_mono (isize_nonneg _ _) b

/-! ## Building sums on representatives -/

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {f g : 𝓡 → E}

/-- Represent a family on integer indices. -/
def RepOnInt (F : ∀ i, ℤ → E₀ i) (f : 𝓡 → E) (s : Set 𝓡) : Prop :=
  ∀ ⦃k⦄, k ∈ s → ∀ ⦃I⦄, RepInt I k → Represents (fun i => F i (I i)) (f k)

omit [NormedAddCommGroup E] [NormedSpace 𝓡 E] in
theorem niOn_irange_iff : NearlyInternalOn f (irange a b) ↔ ∃ F, RepOnInt F f (irange a b) := by
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨fun i k => F i k, fun _ hk _ => hF hk⟩
  · rintro ⟨F, hF⟩
    exact ⟨fun i x => F i ⌊x + 1 / 2⌋, fun _ _ hk h => hF hk (repInt_round h hk.1)⟩

section Representatives
variable [∀ i, SeminormedAddCommGroup (E₀ i)] [∀ i, NormedSpace ℝ (E₀ i)] [ModelNorm E E₀]
variable {F : ∀ i, ℤ → E₀ i}

/-- Descend a function on integer representatives; moderate outputs
suffice since the labels are discrete. -/
theorem exists_repOnInt
    {G : ∀ i, ℤ → E₀ i} {s : Set 𝓡}
    (h : ∀ j ∈ s, ∀ J, RepInt J j → PolyGrowth (fun i => G i (J i))) :
    ∃ g : 𝓡 → E, RepOnInt G g s := by
  have key j (hj : j ∈ s) : ∃ x : E, ∀ J, RepInt J j → Represents (fun i => G i (J i)) x := by
    by_cases e : ∃ I, RepInt I j
    · obtain ⟨I, hI⟩ := e
      obtain ⟨x, hx⟩ := poly_iff_represents (X := E) |>.mp (h j hj I hI)
      exact ⟨x, fun J hJ => hx.congr (((hI.eq_iff hJ).mp rfl).mono fun i => congrArg (G i))⟩
    · exact ⟨0, fun J hJ => (e ⟨J, hJ⟩).elim⟩
  choose! g hg using key
  exact ⟨g, fun j hj J => hg j hj J⟩

private theorem empty_sum (ha : RepInt A (cceil a)) (hb : RepInt B (cfloor b))
    (h : cfloor b < cceil a) (F : ∀ i, ℤ → E₀ i) :
    Represents (fun i => ∑ j ∈ Finset.Icc (A i) (B i), F i j) (0 : E) ∧
    cfloor b + 1 ≤ cceil a := by
  refine ⟨Represents.zero.congr ?_, (cInt_succ_le_iff hb.mem ha.mem).mpr h⟩
  filter_upwards [(hb.lt_iff ha).mp h] with i hi
  simp [Finset.Icc_eq_empty_of_lt hi]

/-- Finitary triangle inequality passed to the quotient. Both
to construct primitives (partial sums are moderate) and for uniqueness
(even polynomially many rapid errors, controlled
uniformly, still tend rapidly to zero). -/
private theorem sum_bound (ha : RepInt A (cceil a)) (hb : RepInt B (cfloor b))
    (hF : RepOnInt F f (irange a b)) :
    ∃ s : E, Represents (fun i => ∑ j ∈ Finset.Icc (A i) (B i), F i j) s ∧
      ∀ M, (∀ k ∈ irange a b, ‖f k‖ ≤ M) → ‖s‖ ≤ ‖isize a b‖ * M := by
  rcases lt_or_ge (cfloor b) (cceil a) with he | hne
  · obtain ⟨hs, lem⟩ := empty_sum (E := E) ha hb he F
    refine ⟨0, hs, fun _ _ => ?_⟩
    rw [isize, max_eq_right (sub_nonpos.mpr lem), norm_zero, norm_zero, zero_mul]
  have h : Ev i, ∃ k ∈ Finset.Icc (A i) (B i), ∀ j ∈ Finset.Icc (A i) (B i), ‖F i j‖ ≤ ‖F i k‖ := by
    have he := (ha.le_iff hb).mp hne
    internal i
    exact Finset.exists_max_image _ _ (Finset.nonempty_Icc.mpr he)
  rw [holds_exists] at h
  obtain ⟨K, hK⟩ := h
  obtain ⟨k, hk, hrep⟩ := exists_mem_irange ha hb (holds_and.mp hK).1
  have key : Ev i, ‖∑ j ∈ Finset.Icc (A i) (B i), F i j‖ ≤
      ‖((Finset.Icc (A i) (B i)).card : ℝ) • F i (K i)‖ := by
    filter_upwards [hK] with i hi
    refine (norm_sum_le_of_le _ hi.2).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, norm_smul, Real.norm_eq_abs, Nat.abs_cast]
  have hm := (represents_isize ha hb).smul (hF hk hrep)
  obtain ⟨s, hs⟩ := (poly_iff_represents (X := E)).mp (hm.poly.mono key)
  refine ⟨s, hs, fun M hM => (hs.norm_le_norm_of_ev hm key).trans ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hM k hk) (norm_nonneg _)

private theorem represents_diff {k : 𝓡} {K : RepresentativeSequence ℤ}
    (hF : RepOnInt F f (irange (cceil a) (cfloor b + 1)))
    (hk : k ∈ irange a b) (hK : RepInt K k) :
    Represents (fun i => F i (K i + 1) - F i (K i)) (f (k + 1) - f k) :=
  (hF (mem_irange_succ hk).2 (hK.add RepInt.one)).sub (hF (mem_irange_succ hk).1 hK)

section
omit [Scale]

variable {D : Type} [AddCommGroup D]

private theorem sum_pred (f : ℤ → D) {a b : ℤ} (h : a ≤ b) :
    (∑ i ∈ Finset.Ico a (b + 1), f i) = f b + ∑ i ∈ Finset.Ico a b, f i := by
  rw [Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_insert_right h, Finset.sum_insert (by simp)]

private theorem sum_diff (f : ℤ → D) {a b : ℤ} (h : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (f (i + 1) - f i)) = f b - f a := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b hb ih => rw [sum_pred _ hb, ih, sub_add_sub_cancel]

end

private theorem exists_primitive (hf : NearlyInternalOn f (irange a b)) : ∃ s, HasISum a b f s := by
  obtain ⟨A, ha⟩ := mem_cInt_iff.mp (cceil_mem a)
  obtain ⟨F, hF⟩ := niOn_irange_iff.mp hf
  let G i j := ∑ k ∈ Finset.Ico (A i) j, F i k
  obtain ⟨g, hG⟩ : ∃ g : 𝓡 → E, RepOnInt G g (irange (cceil a) (cfloor b + 1)) := by
    refine exists_repOnInt fun j hj J hJ => ?_
    -- Just the partial interval through j - 1.
    have hi := sub_le_iff_le_add.mpr hj.2.2
    have hF' : RepOnInt F f (irange a (j - 1)) :=
      fun _ hk => hF ⟨hk.1, hk.2.1, hk.2.2.trans (hi.trans (cfloor_le b))⟩
    have hb : RepInt (J - 1) (cfloor (j - 1)) := by
      rw [cfloor_eq_self (sub_mem hj.1 (one_mem _))]
      exact hJ.sub RepInt.one
    obtain ⟨_, hs, _⟩ := sum_bound ha hb hF'
    simpa only [Pi.sub_apply, Pi.one_apply, Finset.Icc_sub_one_right_eq_Ico, G] using hs.poly
  refine ⟨_, g, niOn_irange_iff.mpr ⟨G, hG⟩, fun k hk => ?_, rfl⟩
  obtain ⟨K, hK⟩ := mem_cInt_iff.mp hk.1
  refine ((represents_diff hG hk hK).congr ?_).eq (hF hk hK)
  filter_upwards [(ha.le_iff hK).mp (mem_irange_succ hk).1.2.1] with i hi
  dsimp [G]
  rw [sum_pred _ hi, add_sub_cancel_right]

/-- The sum computed by any NI primitive is represented by the
actual finite sums on representatives. -/
theorem HasISum.rep {s : E} (h : HasISum a b f s)
    (ha : RepInt A (cceil a)) (hb : RepInt B (cfloor b))
    (hF : RepOnInt F f (irange a b)) :
    Represents (fun i => ∑ j ∈ Finset.Icc (A i) (B i), F i j) s := by
  obtain ⟨g, hg, hgf, rfl⟩ := h
  obtain ⟨G, hG⟩ := niOn_irange_iff.mp hg
  rcases lt_or_ge (cfloor b) (cceil a) with h | h
  · obtain ⟨hs, le⟩ := empty_sum (E := E) ha hb h F
    rwa [max_eq_right le, sub_self]
  have h' := h.trans (le_add_of_nonneg_right zero_le_one)
  rw [max_eq_left h']
  have hL := hG ⟨ha.mem, le_rfl, h'⟩ ha
  have hR := hG ⟨(hb.add RepInt.one).mem, h', le_rfl⟩ (hb.add RepInt.one)
  -- Sum the error, a representative of zero on the entire range.
  let R i j := F i j - (G i (j + 1) - G i j)
  have err : RepOnInt R (fun _ => (0 : E)) (irange a b) :=
    fun k hk _ hK => by
      rw [← sub_self (f k)]
      exact (hF hk hK).sub (hgf k hk ▸ represents_diff hG hk hK)
  obtain ⟨e, he, small⟩ := sum_bound ha hb err
  obtain rfl : e = 0 := by simpa using small 0 (fun _ _ => norm_zero.le)
  rw [← zero_add (g _ - g _)]
  refine (he.add (hR.sub hL)).congr ?_
  filter_upwards [(ha.le_iff hb).mp h] with i hi
  simp only [R, Pi.add_apply, Pi.one_apply]
  rw [Finset.sum_sub_distrib, ← Finset.Ico_add_one_right_eq_Icc,
    sum_diff _ (hi.trans (lt_add_one _).le), sub_add_cancel]

theorem RepOnInt.isum (hF : RepOnInt F f (irange a b))
    (ha : RepInt A (cceil a)) (hb : RepInt B (cfloor b)) :
    Represents (fun i => ∑ j ∈ Finset.Icc (A i) (B i), F i j) (isum a b f) :=
  (Classical.epsilon_spec (exists_primitive (niOn_irange_iff.mpr ⟨F, hF⟩))).rep ha hb hF

end Representatives

/-! ## Characterization by primitive -/

omit [NormedSpace 𝓡 E] in
theorem isum_congr (h : Set.EqOn f g (irange a b)) : isum a b f = isum a b g := by
  suffices HasISum a b f = HasISum a b g by unfold isum; rw [this]
  unfold HasISum
  funext s
  apply propext
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ =>
    forall_congr' fun _ => imp_congr_right fun hk => by rw [h hk]

omit [NormedSpace 𝓡 E] in
theorem isum_round (a b : 𝓡) (f : 𝓡 → E) :
    isum (cceil a) (cfloor b) f = isum a b f := by
  unfold isum HasISum
  simp only [cceil_eq_self (cceil_mem a), cfloor_eq_self (cfloor_mem b),
             irange_round]

variable [ModelVectorSpace E E₀]

theorem NearlyInternalOn.hasISum (hf : NearlyInternalOn f (irange a b)) :
    HasISum a b f (isum a b f) := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := E) (Z₀ := E₀)
  exact Classical.epsilon_spec (exists_primitive hf)

theorem HasISum.niOn {s : E} (h : HasISum a b f s) : NearlyInternalOn f (irange a b) := by
  obtain ⟨g, hg, hgf, _⟩ := h
  have h1 := hg.comp (NearlyInternalOn.id.add (NearlyInternalOn.const 1))
    (fun _ hk => (mem_irange_succ hk).2)
  exact (h1.sub (hg.mono fun _ hk => (mem_irange_succ hk).1)).congr fun k hk => (hgf k hk).symm

theorem HasISum.isum_eq {s : E} (h : HasISum a b f s) : isum a b f = s := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := E) (Z₀ := E₀)
  obtain ⟨A, ha⟩ := mem_cInt_iff.mp (cceil_mem a)
  obtain ⟨B, hb⟩ := mem_cInt_iff.mp (cfloor_mem b)
  obtain ⟨F, hF⟩ := niOn_irange_iff.mp h.niOn
  exact (hF.isum ha hb).eq (h.rep ha hb hF)

/-- Compute the sum via any NI primitive (see also
`isum_half_open_of_primitive` for ranges of the form [a, b)). -/
theorem isum_of_primitive {g : 𝓡 → E}
    (hg : NearlyInternalOn g (irange (cceil a) (cfloor b + 1)))
    (h : ∀ k ∈ irange a b, g (k + 1) - g k = f k) :
    isum a b f = g (max (cfloor b + 1) (cceil a)) - g (cceil a) :=
  HasISum.isum_eq ⟨g, hg, h, rfl⟩

/-! ## Identities and bounds -/

theorem isum_const (a b : 𝓡) (x : E) :
    isum a b (fun _ => x) = isize a b • x := by
  rw [isum_of_primitive (NearlyInternalOn.id.smul (NearlyInternalOn.const x)) (by simp [add_smul])]
  rw [← sub_smul, ← max_sub_sub_right]
  simp [isize]

@[simp] theorem isum_zero (a b : 𝓡) : isum a b (fun _ => (0 : E)) = 0 := by
  rw [isum_const, smul_zero]

theorem isum_empty (h : irange a b = ∅) : isum a b f = 0 := by
  rw [← isum_zero a b]
  apply isum_congr
  simp [h]

theorem isum_singleton (ha : a ∈ cInt) : isum a a f = f a := by
  have : Set.EqOn f (fun _ => f a) (irange a a) := fun k hk =>
    congrArg f (le_antisymm hk.2.2 hk.2.1)
  rw [isum_congr this, isum_const]
  simp [isize, cceil_eq_self ha, cfloor_eq_self ha]

theorem isum_add (hf : NearlyInternalOn f (irange a b)) (hg : NearlyInternalOn g (irange a b)) :
    isum a b (fun k => f k + g k) = isum a b f + isum a b g := by
  obtain ⟨F, hF, hFf, hFs⟩ := hf.hasISum
  obtain ⟨G, hG, hGg, hGs⟩ := hg.hasISum
  rw [isum_of_primitive (hF.add hG) (fun k hk => by rw [← hFf k hk, ← hGg k hk]; abel)]
  rw [← hFs, ← hGs]
  abel

section Map
variable {D : Type} {D₀ : ℕ → Type} [Model D D₀]
variable [NormedAddCommGroup D] [NormedSpace 𝓡 D] [ModelVectorSpace D D₀]

theorem isum_map (hf : NearlyInternalOn f (irange a b)) {L : E → D} (hL : NearlyInternal L)
    (hsub : ∀ x y, L (x - y) = L x - L y) :
    isum a b (fun k => L (f k)) = L (isum a b f) := by
  obtain ⟨F, hF, hFf, hFs⟩ := hf.hasISum
  rw [isum_of_primitive (hL.after hF) (fun k hk => by rw [← hsub, hFf k hk])]
  rw [← hsub, hFs]

theorem isum_linear [FiniteDimensional 𝓡 E] (hf : NearlyInternalOn f (irange a b)) (L : E →ₗ[𝓡] D) :
    isum a b (fun k => L (f k)) = L (isum a b f) :=
  isum_map hf (NearlyInternalOn.id.linear _) (map_sub _)

end Map

theorem isum_smul (hf : NearlyInternalOn f (irange a b)) (x : 𝓡) :
    isum a b (fun k => x • f k) = x • isum a b f :=
  isum_map hf ((NearlyInternalOn.const x).smul NearlyInternalOn.id) (smul_sub _)

theorem isum_neg (hf : NearlyInternalOn f (irange a b)) :
    isum a b (fun k => -f k) = -isum a b f :=
  isum_map hf NearlyInternalOn.id.neg (by intros; abel)

theorem isum_sub (hf : NearlyInternalOn f (irange a b)) (hg : NearlyInternalOn g (irange a b)) :
    isum a b (fun k => f k - g k) = isum a b f - isum a b g := by
  simp only [sub_eq_add_neg, isum_add hf hg.neg, isum_neg hg]

/-- The triangle inequality bound, with *full* count cost (not
a maximum as for externally finite sums). -/
theorem norm_isum_bound (hf : NearlyInternalOn f (irange a b)) {M : ℝ}
    (h : ∀ k ∈ irange a b, ‖f k‖ ≤ M) :
    ‖isum a b f‖ ≤ ‖isize a b‖ * M := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := E) (Z₀ := E₀)
  obtain ⟨A, ha⟩ := mem_cInt_iff.mp (cceil_mem a)
  obtain ⟨B, hb⟩ := mem_cInt_iff.mp (cfloor_mem b)
  obtain ⟨F, hF⟩ := niOn_irange_iff.mp hf
  obtain ⟨s, hs, bnd⟩ := sum_bound ha hb hF
  rw [(hF.isum ha hb).eq hs]
  exact bnd M h

theorem isum_nonneg {f : 𝓡 → 𝓡} (hf : NearlyInternalOn f (irange a b))
    (h : ∀ k ∈ irange a b, 0 ≤ f k) :
    0 ≤ isum a b f := by
  obtain ⟨A, ha⟩ := mem_cInt_iff.mp (cceil_mem a)
  obtain ⟨B, hb⟩ := mem_cInt_iff.mp (cfloor_mem b)
  obtain ⟨F, hF⟩ := niOn_irange_iff.mp hf
  have hG : RepOnInt (fun i j => max 0 (F i j)) f (irange a b) :=
    fun _ hk _ hK => by simpa [max_eq_right (h _ hk)] using Represents.zero.max (hF hk hK)
  exact Represents.zero.le (hG.isum ha hb)
    (holds_of_all fun _ => Finset.sum_nonneg fun _ _ => le_max_left ..)

theorem isum_mono {f g : 𝓡 → 𝓡} (hf : NearlyInternalOn f (irange a b))
    (hg : NearlyInternalOn g (irange a b))
    (h : ∀ k ∈ irange a b, f k ≤ g k) :
    isum a b f ≤ isum a b g := by
  rw [← sub_nonneg, ← isum_sub hg hf]
  exact isum_nonneg (hg.sub hf) fun _ hk => sub_nonneg.mpr (h _ hk)

/-! ## Splitting intervals -/

theorem isum_append {m : 𝓡} (hm : m ∈ cInt) (ha : cceil a ≤ m + 1) (hb : m ≤ cfloor b)
    (hf : NearlyInternalOn f (irange a b)) :
    isum a m f + isum (m + 1) b f = isum a b f := by
  obtain ⟨F, hF, hFf, e⟩ := hf.hasISum
  have m' := cceil_eq_self (add_mem hm (one_mem _))
  have lo := le_trans (le_cceil a) ha
  have hi := le_trans hb (cfloor_le b)
  have hb' := add_le_add_left hb 1
  rw [← e, isum_of_primitive (g := F), isum_of_primitive (g := F),
      cfloor_eq_self hm, m', max_eq_left ha, max_eq_left hb', max_eq_left (ha.trans hb')]
  · rw [add_comm, sub_add_sub_cancel]
  · rw [m']; exact hF.mono (irange_mono ha le_rfl)
  · exact fun k hk => hFf k (irange_mono lo le_rfl hk)
  · rw [cfloor_eq_self hm]; exact hF.mono (irange_mono le_rfl hb')
  · exact fun k hk => hFf k (irange_mono le_rfl hi hk)

theorem isum_head (ha : a ∈ cInt) (hab : a ≤ b) (hf : NearlyInternalOn f (irange a b)) :
    isum a b f = f a + isum (a + 1) b f := by
  rw [← isum_append ha (by rw [cceil_eq_self ha]; linarith) ((le_cfloor ha).mpr hab) hf,
    isum_singleton ha]

theorem isum_last (hb : b ∈ cInt) (hab : a ≤ b) (hf : NearlyInternalOn f (irange a b)) :
    isum a b f = isum a (b - 1) f + f b := by
  rw [← isum_append (sub_mem hb (one_mem _)) (by simpa using (cceil_le hb).mpr hab)
    (by rw [cfloor_eq_self hb]; linarith) hf, sub_add_cancel, isum_singleton hb]

/-! ## Half-open ranges -/

section

variable (ha : a ∈ cInt) (hb : b ∈ cInt) (hab : a ≤ b)

include ha hb hab

/-- A half-open range version of the primitive characterization. -/
theorem niOn_and_isum_half_open {x : E} :
    (NearlyInternalOn f (irange a (b - 1)) ∧ isum a (b - 1) f = x) ↔
    ∃ g : 𝓡 → E, NearlyInternalOn g (irange a b) ∧
      (∀ k ∈ irange a (b - 1), g (k + 1) - g k = f k) ∧ g b - g a = x := by
  have : NearlyInternalOn f _ ∧ isum a (b - 1) f = x ↔ HasISum a (b - 1) f x :=
    ⟨by rintro ⟨hf, rfl⟩; exact hf.hasISum, fun h => ⟨h.niOn, h.isum_eq⟩⟩
  rw [this, HasISum, cfloor_eq_self (sub_mem hb (one_mem _)), cceil_eq_self ha,
    sub_add_cancel, max_eq_left hab]

theorem isum_half_open_of_primitive {g : 𝓡 → E} (hg : NearlyInternalOn g (irange a b))
    (h : ∀ k ∈ irange a (b - 1), g (k + 1) - g k = f k) :
    isum a (b - 1) f = g b - g a :=
  ((niOn_and_isum_half_open ha hb hab).mpr ⟨g, hg, h, rfl⟩).2

theorem isum_succ_sub (hf : NearlyInternalOn f (irange a b)) :
    NearlyInternalOn (fun k => f (k + 1) - f k) (irange a (b - 1)) ∧
    isum a (b - 1) (fun k => f (k + 1) - f k) = f b - f a :=
  (niOn_and_isum_half_open ha hb hab).mpr ⟨f, hf, fun _ _ => rfl, rfl⟩

theorem norm_sub_le_of_forall_succ_le {A : ℝ} (hf : NearlyInternalOn f (irange a b))
    (h : ∀ k ∈ irange a (b - 1), ‖f (k + 1) - f k‖ ≤ A) :
    ‖f b - f a‖ ≤ ‖b - a‖ * A := by
  obtain ⟨hg, hs⟩ := isum_succ_sub ha hb hab hf
  simpa only [hs, isize_half_open ha hb hab] using norm_isum_bound hg h

variable {f : 𝓡 → 𝓡}

theorem irange_increase (nf : NearlyInternalOn f (irange a b))
    (hf : ∀ i ∈ irange a (b - 1), f i ≤ f (i + 1)) : f a ≤ f b := by
  obtain ⟨hg, hs⟩ := isum_succ_sub ha hb hab nf
  rw [← sub_nonneg, ← hs]
  exact isum_nonneg hg fun _ hi => sub_nonneg.mpr (hf _ hi)

theorem irange_decrease (nf : NearlyInternalOn f (irange a b))
    (hf : ∀ i ∈ irange a (b - 1), f (i + 1) ≤ f i) : f b ≤ f a :=
  neg_le_neg_iff.mp (irange_increase ha hb hab nf.neg fun _ hi => neg_le_neg (hf _ hi))

end

/-! ## Parameters -/

section NI
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {S : Set X} {f : X → 𝓡 → E}

/-- Variable-range summation preserves near-internality when the *rounded*
endpoints are nearly-internal. -/
theorem NearlyInternalOn.isum_var {a b : X → 𝓡}
    (hf : NearlyInternalOn (Function.uncurry f) {p | p.1 ∈ S ∧ p.2 ∈ irange (a p.1) (b p.1)})
    (ha : NearlyInternalOn (fun x => cceil (a x)) S)
      (hb : NearlyInternalOn (fun x => cfloor (b x)) S) :
    NearlyInternalOn (fun x => isum (a x) (b x) (f x)) S := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := E) (Z₀ := E₀)
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  obtain ⟨F, hF⟩ := hf
  refine ⟨fun i x => ∑ j ∈ Finset.Icc ⌊A i x + 1 / 2⌋ ⌊B i x + 1 / 2⌋, F i (x, j), ?_⟩
  intro x z hz hx
  have h : RepOnInt (fun i j => F i (x i, j)) (f z) (irange (a z) (b z)) :=
    fun _ hk _ hK => hF ⟨hz, hk⟩ (hx.prod hK)
  exact h.isum (repInt_round (hA hz hx) (cceil_mem _)) (repInt_round (hB hz hx) (cfloor_mem _))

@[fun_prop] theorem NearlyInternalOn.isum
    (hf : NearlyInternalOn (fun p : X × 𝓡 => f p.1 p.2) (S ×ˢ irange a b)) :
    NearlyInternalOn (fun x => isum a b (f x)) S :=
  isum_var hf (const _) (const _)

end NI

/-- Find primitives with joint NI dependence. -/
theorem exists_isum_primitive {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {S : Set X} {g : X → 𝓡 → E}
    (hg : NearlyInternalOn (fun p : X × 𝓡 => g p.1 p.2) (S ×ˢ irange a b)) :
    ∃ F : 𝓡 → X → E, NearlyInternalOn (fun p : 𝓡 × X => F p.1 p.2)
        (irange (cceil a) (cfloor b + 1) ×ˢ S) ∧
      ∀ t ∈ S, ∀ k ∈ irange a b, F (k + 1) t - F k t = g t k := by
  let F (k) (t : X) := isum a (k - 1) (g t)
  refine ⟨F, ?_, ?_⟩
  · unfold F
    apply NearlyInternalOn.isum_var _ (NearlyInternalOn.const _)
    · exact (NearlyInternalOn.id.fst.sub (NearlyInternalOn.const 1)).congr fun p hp =>
        cfloor_eq_self (sub_mem hp.1.1 (one_mem _))
    · exact hg.comp (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd) fun p hp =>
        ⟨hp.1.2, hp.2.1, hp.2.2.1, hp.2.2.2.trans
          ((sub_le_iff_le_add.mpr hp.1.1.2.2).trans (cfloor_le _))⟩
  · intro t ht k hk
    have h : NearlyInternalOn (g t) (irange a k) :=
      (hg.holdLeft ht).mono (irange_mono le_rfl hk.2.2)
    simp only [F, add_sub_cancel_right, isum_last hk.1 hk.2.1 h, add_sub_cancel_left]

end Main

/-! ## Fubini -/

section

variable {I Y Z : Type} {I₀ Y₀ Z₀ : ℕ → Type}
variable [Model I I₀] [Model Y Y₀] [Model Z Z₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
variable [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]
variable {T : Set I} {L : (I → Y) → Z}

theorem isNIFunctional_isum (a b : 𝓡) : IsNIFunctional (Y := Y) (irange a b) (isum a b) where
  congr := isum_congr
  add := isum_add
  smul := isum_smul
  ni := NearlyInternalOn.isum

/-- Hyperfinite summation commutes with any NI functional. -/
theorem IsNIFunctional.comm_isum (h : IsNIFunctional T L) {a b : 𝓡} {f : 𝓡 → I → Y}
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (irange a b ×ˢ T)) :
    isum a b (fun k => L (f k)) = L (fun i => isum a b (fun k => f k i)) := by
  obtain ⟨F, hF, step⟩ := exists_isum_primitive (g := fun i k => f k i) hf.swapPair
  rw [isum_of_primitive (h.ni hF)]
  · refine Eq.trans ?_ (h.congr (fun i hi =>
      (isum_of_primitive (hF.holdRight hi) (step i hi)).symm))
    rcases le_total (cfloor b + 1) (cceil a) with hab | hab
    · simp only [max_eq_right hab, sub_self, h.zero]
    rw [max_eq_left hab]
    exact (h.sub
      (hF.holdLeft ⟨add_mem (cfloor_mem _) (one_mem _), hab, le_rfl⟩)
      (hF.holdLeft ⟨cceil_mem _, le_rfl, hab⟩)).symm
  · intro k hk
    obtain ⟨hk₀, hk₁⟩ := mem_irange_succ hk
    rw [← h.sub (hF.holdLeft hk₁) (hF.holdLeft hk₀)]
    exact h.congr fun i hi => step i hi k hk

end

variable {a b : 𝓡} {E : Type} {E₀ : ℕ → Type}
variable [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

/-- Commutation of two hyperfinite sums. -/
theorem isum_comm {g : 𝓡 → 𝓡 → E} {c d : 𝓡}
    (hg : NearlyInternalOn (Function.uncurry g) (irange a b ×ˢ irange c d)) :
    isum a b (fun k => isum c d (g k)) =
    isum c d (fun l => isum a b (fun k => g k l)) := by
  exact (isNIFunctional_isum c d).comm_isum (f := g) hg

/-! ## Finite support -/

lemma isum_eq_single {f : 𝓡 → E} {i : 𝓡} (hi : i ∈ irange a b)
    (h : ∀ k ∈ irange a b, k ≠ i → f k = 0) :
    isum a b f = f i := by
  have lo := (cceil_le hi.1).mpr hi.2.1
  have up : i < cfloor b + 1 :=
    lt_of_le_of_lt ((le_cfloor hi.1).mpr hi.2.2) (lt_add_one _)
  rw [isum_of_primitive (g := fun k => if k ≤ i then 0 else f i)]
  · rw [max_eq_left (lo.trans up.le), ite_eq_right up.not_ge, ite_eq_left lo, sub_zero]
  · exact NearlyInternalOn.ite_int_le .id (.const _) (fun _ hk => hk.1) (fun _ _ => hi.1)
      (.const _) (.const _)
  · intro k hk
    rcases lt_trichotomy k i with l | e | g
    · rw [ite_eq_left l.le, ite_eq_left ((cInt_succ_le_iff hk.1 hi.1).mpr l), sub_zero, h k hk l.ne]
    · rw [e, ite_eq_left le_rfl, ite_eq_right (lt_add_one i).not_ge, sub_zero]
    · rw [ite_eq_right g.not_ge, ite_eq_right (g.trans (lt_add_one _)).not_ge,
        sub_self, h k hk g.ne']

lemma isum_finsetSum {ι : Type} {f : ι → 𝓡 → E} {s : Finset ι}
    (hf : ∀ i ∈ s, NearlyInternalOn (f i) (irange a b)) :
    isum a b (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, isum a b (f i) := by
  exact (isNIFunctional_isum a b).sum hf

lemma isum_eq_finite {f : 𝓡 → E} {s : Finset 𝓡}
    (hs : ∀ i ∈ s, i ∈ irange a b)
    (h : ∀ k ∈ irange a b, k ∉ s → f k = 0) :
    isum a b f = ∑ i ∈ s, f i := by
  let g (i k : 𝓡) := if k = i then f i else 0
  have eq : EqOn f (fun k => ∑ i ∈ s, g i k) (irange a b) := by
    intro k hk
    simp only [g, Finset.sum_ite_eq]
    split_ifs with h'
    · rfl
    · exact h k hk h'
  rw [isum_congr eq, isum_finsetSum]
  · exact Finset.sum_congr rfl fun i hi =>
      (isum_eq_single (hs i hi) (fun _ _ he => ite_eq_right he)).trans (ite_eq_left rfl)
  · exact fun i hi => NearlyInternalOn.ite_int_eq .id (.const _)
      (fun _ hk => hk.1) (fun _ _ => (hs i hi).1) (.const _) (.const _)

lemma isum_eq_fintype {ι : Type} [Fintype ι] {f : 𝓡 → E} {g : ι → 𝓡}
    (hg : ∀ i, g i ∈ irange a b) (hi : Function.Injective g)
    (h : ∀ k ∈ irange a b, (∀ i, k ≠ g i) → f k = 0) :
    isum a b f = ∑ i, f (g i) := by
  rw [isum_eq_finite (s := Finset.univ.image g), Finset.sum_image hi.injOn]
  · intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    exact hg i
  · exact fun k hk ht => h k hk fun i he =>
      ht (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, he.symm⟩)

lemma le_isum {i : 𝓡} {f : 𝓡 → 𝓡} (hf : NearlyInternalOn f (irange a b))
    (h : ∀ j ∈ irange a b, 0 ≤ f j) (hi : i ∈ irange a b) : f i ≤ isum a b f := by
  calc
    f i = isum a b (fun j => if j = i then f j else 0) :=
      ((isum_eq_single hi (fun _ _ n => ite_eq_right n)).trans (ite_eq_left rfl)).symm
    _ ≤ _ := by
      refine isum_mono (NearlyInternalOn.ite_int_eq .id (.const _)
        (fun _ hj => hj.1) (fun _ _ => hi.1) (hf.mono fun _ hj => hj.1) (.const _)) hf ?_
      intro j hj
      split
      · exact le_rfl
      · exact h j hj

/-! ## Extending periods -/

open Function

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {v : X} {f : X → E} {k : 𝓡}

theorem shift_cInt {y : E} (hf : NearlyInternal f)
    (hp : ∀ x, f (x + v) = f x + y) (hk : k ∈ cInt) (x) :
    f (x + k • v) = f x + k • y := by
  let g (t : 𝓡) := f (x + t • v) - t • y
  have n : NearlyInternal g :=
    (hf.after ((NearlyInternalOn.const _).add (NearlyInternalOn.id.smul (.const _)))).sub
    (NearlyInternalOn.id.smul (.const _))
  have step t : g (t + 1) - g t = 0 := by
    simp only [g, add_smul, one_smul, ← add_assoc, hp, add_sub_add_right_eq_sub, sub_self]
  have h {i j} (hi : i ∈ cInt) (hj : j ∈ cInt) (l : i ≤ j) : g j = g i := by
    rw [← sub_eq_zero, ← isum_half_open_of_primitive hi hj l (n.mono (subset_univ _))
      (f := fun _ => 0) (fun t _ => step t), isum_zero]
  have e : g k = g 0 := (le_total 0 k).elim (h cInt.zero_mem hk)
    fun l => (h hk cInt.zero_mem l).symm
  simpa [g] using sub_eq_iff_eq_add.mp e

/-- Periods in any direction. -/
theorem periodic_cInt_smul (hf : NearlyInternal f) (hp : Periodic f v) (hk : k ∈ cInt) :
    Periodic f (k • v) := fun x => by
  simpa using shift_cInt (y := 0) hf (fun x => (hp x).trans (add_zero _).symm) hk x
end

section
variable {f : 𝓡 → E} {k P : 𝓡}

/-- Periodicity extends to multiples by arbitrary hyperintegers for NI functions. -/
theorem periodic_cInt (hf : NearlyInternal f) (hp : Function.Periodic f P) (hk : k ∈ cInt) :
    Periodic f (k * P) := periodic_cInt_smul hf hp hk

theorem periodic_cInt_one (hf : NearlyInternal f) (hp : Periodic f 1) (hk : k ∈ cInt) :
    Periodic f k := by
  simpa using periodic_cInt hf hp hk

theorem exists_Ico_period (hf : NearlyInternal f) (hp : Function.Periodic f P) (hP : 0 < P)
    (a x : 𝓡) : ∃ y ∈ Ico a (a + P), f x = f y := by
  exact ⟨_, sub_iquot_mul_mem hP x a, ((periodic_cInt hf hp (iquot_mem _ _)).sub_eq x).symm⟩

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → 𝓡) → E} {p k : ι → 𝓡}

/-- Extend separate periodicity to simultaneous offsets. -/
theorem periodic_cInt_pi (hf : NearlyInternal f) (hp : ∀ i, Periodic f (Pi.single i (p i)))
    (hk : ∀ i, k i ∈ cInt) :
    Periodic f (k * p) := by
  conv_rhs => rw [← Finset.univ_sum_single (k * p)]
  refine Finset.sum_induction _ _ (fun _ _ => Periodic.add_period)
    (periodic_with_period_zero _) (fun i _ => ?_)
  rw [Pi.mul_apply, ← smul_eq_mul, Pi.single_smul]
  exact periodic_cInt_smul hf (hp i) (hk i)

theorem periodic_cInt_pi_one (hf : NearlyInternal f) (hp : ∀ i, Periodic f (Pi.single i 1))
    (hk : ∀ i, k i ∈ cInt) :
    Periodic f k := by
  simpa only [mul_one] using periodic_cInt_pi (p := 1) hf hp hk

end AsymptoticField

end

end OAI.Analysis
