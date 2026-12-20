module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Curve.Step
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Random.Exchange

/-!
# Balancing the evaluations

Take the random tested space, with some twist, and evaluate at a
deterministic site (or a sampled site). Balance means: the image is
close to a chosen random cut, independent of the site (for sampled site,
we just bound the gap in one direction).

By omitting tests at zero we can apply exchange to zero-site evals,
which then control all evaluations via slides. By choosing a window
where the expected eval length barely changes, we get balance for
some twist in a prescribed degree band.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid
open C11EC Sheet SectCode OAI.NumberTheory.HeckeWeil.AR Rand Filter

variable {C : Sheet} [C.Linear KB] {V : C.Ob}
  {I Λ ι : Type} [Fintype I]
  (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)
  (F : ι → C.Cut)

local notation "S" => g.sec A x

/-- Evaluation after random tests. -/
def seen (H : Twist) (b : Ω ι) (z : Γ) : C.Cut :=
  (S H).valAt ((S H).tests b F) z

local notation "X" => g.seen A x F

lemma seen_le_full (H b z) : X H b z ≤ V.full := valAt_le_full ..

variable [C.Length] [C.Complete]

lemma seen_sample (H b i) : X H b (b i) ≤ F i := by
  exact ((le_tests_iff ..).mp le_rfl).2 i

section mark

private def cloud (H : Twist) (b : Ω ι) : C.Cut :=
  (S H).tests (fun i : {i // b i ≠ 0} ↦ b i) (fun i ↦ F i)

private def mark (H : Twist) (b : Ω ι) : C.Cut :=
  (S H).valAt (g.cloud A x F H b) 0

local notation "Z" => g.mark A x F

private lemma cloud_iff (H b Y) :
    Y ≤ g.cloud A x F H b ↔
      Y ≤ (S H).obj.full ∧ ∀ i, b i ≠ 0 → (S H).valAt Y (b i) ≤ F i := by
  rw [cloud, le_tests_iff, Subtype.forall]; rfl

private lemma cloud_spec (H b) :
    let Y := g.cloud A x F H b
    Y ≤ (S H).obj.full ∧ ∀ i, b i ≠ 0 → (S H).valAt Y (b i) ≤ F i :=
  (g.cloud_iff ..).mp le_rfl

variable [C.Reg] [Finite Λ] [CodeFacts]
  {H G : Twist}

lemma seen_mono (h : H.deg + 2 ≤ G.deg) (b z) :
    X H b z ≤ X G b z ∧ len ((S H).tests b F) ≤ len ((S G).tests b F) := by
  obtain ⟨Y,hy,l,e,ez⟩ := g.boost_cut A x h ((S H).tests_le_full b F) z
  have sub := ((S G).le_tests_iff b F).mpr
    ⟨hy, fun i ↦ (e _).trans (g.seen_sample A x F H b i)⟩
  exact ⟨ez.symm.trans_le ((S G).valAt_mono sub z), l.symm.trans_le (len_mono sub)⟩

/-- Include in mark if conducting all tests except possibly at zero and w. -/
private lemma to_mark (h : H.deg + 3 ≤ G.deg) {Y : C.Cut} (hy : Y ≤ (S H).obj.full)
    (c : Ω ι) (w : Γ) (hc : ∀ i, c i ≠ 0 → c i ≠ w → (S H).valAt Y (c i) ≤ F i) :
    (S H).valAt Y 0 ≤ Z G c := by
  classical
  let T := ({w} : Finset Γ).erase 0
  have l : H.deg + T.card + 2 ≤ G.deg := by
    have : T.card ≤ 1 := (Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp)
    omega
  obtain ⟨D,hD,sub,h0⟩ := Twist.step_except T l (Finset.notMem_erase _ _)
  obtain ⟨Y',hy',-,e,on,off⟩ := g.step_cut A x hD hy
  rw [← off 0 h0]
  refine (S G).valAt_mono ((g.cloud_iff ..).mpr ⟨hy',fun i hi ↦ ?_⟩) _
  by_cases he : c i = w
  · rw [on _ (sub (Finset.mem_erase.mpr ⟨hi,Finset.mem_singleton.mpr he⟩))]
    exact bot_le
  · exact (e _).trans (hc i hi he)

private lemma mark_mono (h : H.deg + 3 ≤ G.deg) (b) : Z H b ≤ Z G b :=
  let s := g.cloud_spec A x F H b
  g.to_mark A x F h s.1 b 0 (fun i h _ ↦ s.2 i h)

variable [Fintype ι]

private lemma le_mark (h : H.deg + 3 ≤ G.deg) (b) (p : Pivot ι) :
    X H b (p.site b) ≤ Z G (p.slide Finset.univ b) := by
  obtain ⟨Y,hy,-,e⟩ := g.move_cut A x H (p.site b) ((S H).tests_le_full b F)
  rw [seen, ← add_zero (p.site b), ← e]
  refine g.to_mark A x F (by simpa) hy _ (p.site b) (fun i _ hi ↦ ?_)
  have ne : p ≠ .sample i := by
    rintro rfl
    simp [Pivot.slide, Pivot.site] at hi
  rw [e, Pivot.slide, ite_eq_left (And.intro (Finset.mem_univ i) ne), add_sub_cancel]
  exact g.seen_sample A x F H b i

private lemma mark_le (h : H.deg + 2 ≤ G.deg) (z) :
    ∀ᶠ b in sure, Z H ((Pivot.fixed z).slide Finset.univ b) ≤ X G b z := by
  filter_upwards [eventually_all.mpr fun i : ι ↦ sure_ne i z] with b hb
  let c := (Pivot.fixed z).slide Finset.univ b
  have ec i : c i = -z + b i := by simp [c, Pivot.slide, Pivot.site]; abel
  have s := g.cloud_spec A x F H c
  obtain ⟨Y,hy,-,e⟩ := g.move_cut A x H (-z) s.1
  obtain ⟨W,hw,-,ew,ez⟩ := g.boost_cut A x (G := G) (by simpa) hy z
  rw [e, neg_add_cancel] at ez
  refine ez.symm.trans_le ((S G).valAt_mono ((le_tests_iff ..).mpr ⟨hw,fun i ↦ (ew _).trans ?_⟩) z)
  rw [e, ← ec]
  exact s.2 i (by simpa only [ec, ne_eq, neg_add_eq_zero] using (hb i).symm)

omit [Fintype ι] in
private lemma mark_exchange (d : ℤ) :
    Exchange (fun k ↦ Z (Twist.std (d + k * 3))) V.full where
  le _ _ := valAt_le_full ..
  mono := monotone_nat_of_le_succ fun _ b ↦ g.mark_mono A x F (by simp; omega) b
  erase i b a := by
    have s := g.cloud_spec A x F (Twist.std (d + i * 3)) b
    refine valAt_mono _ ((g.cloud_iff ..).mpr ⟨s.1,fun j hj ↦ ?_⟩) _
    have ne : j ≠ a := by rintro rfl; exact hj (blank_spec b j).1
    rw [(blank_spec ..).2 j ne] at hj ⊢
    exact s.2 j hj
  restore i b a := by
    have s := g.cloud_spec A x F (Twist.std (d + i * 3)) (blank b a)
    refine g.to_mark A x F (by simp; omega) s.1 b (b a) (fun j h0 ha ↦ ?_)
    have ne : j ≠ a := fun e ↦ ha (congrArg _ e)
    rw [← (blank_spec b a).2 j ne] at h0 ⊢
    exact s.2 j h0

end mark

variable [Fintype ι]

structure Balance (H : Twist) (Y : Ω ι → C.Cut) (err : ℝ) : Prop where
  le (b) : Y b ≤ V.full
  high (p : Pivot ι) : 𝖤 (fun b ↦ gap (X H b (p.site b)) (Y b)) ≤ err
  low (z) : 𝖤 (fun b ↦ gap (Y b) (X H b z)) ≤ err

variable [C.Reg] [Finite Λ] [CodeFacts]

omit [CodeFacts] in
private lemma small_rise (f : ℕ → ℝ) {q : ℕ} (hq : 0 < q) {a : ℝ} (h : f q - f 0 ≤ a) :
    ∃ k < q, f (k+1) - f k ≤ a / q := by
  by_contra! bad
  have := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hq.ne')
    (fun _ hk ↦ bad _ (Finset.mem_range.mp hk))
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity)] at this
  exact this.not_ge h

lemma balance (d : ℝ) (m q : ℕ) (hm : 0 < m) (hq : 0 < q) :
    ∃ (H : Twist) (Y : Ω ι → C.Cut),
      d ≤ H.deg ∧ (H.deg : ℝ) ≤ d + 6*m*q ∧
      g.Balance A x F H Y ((1 + Fintype.card ι / (m : ℝ)^2) * (len V.full / q)) := by
  let Z t := g.mark A x F (Twist.std t)
  have l t b : Z t b ≤ V.full := valAt_le_full ..
  let r (k : ℕ) := ⌊d⌋ + 6*(m:ℤ)*k
  let f k := 𝖤 (fun b ↦ len (Z (r k) b))
  have up : f q ≤ len V.full := law.le_const (bdd_len (l _)) fun _ ↦ len_mono (l ..)
  have lo : 0 ≤ f 0 := law.ge_const (bdd_len (l _)) fun _ ↦ Cut.len_nonneg _
  obtain ⟨k,hk,small⟩ := small_rise f hq ((sub_le_self _ lo).trans up)
  have e : r k + ((m+m : ℕ) : ℤ) * 3 = r (k+1) := by unfold r; push_cast; ring
  have est := fun p ↦ (g.mark_exchange A x F (r k)).estimate p m hm
  simp only [Nat.cast_zero, zero_mul, add_zero, e] at est
  have s := mul_le_mul_of_nonneg_left small
    (by positivity : 0 ≤ (1 + Fintype.card ι / (m : ℝ)^2))
  refine ⟨Twist.std (r k + 3), Z (r k), ?_, ?_, l _, fun p ↦ ?_, fun z ↦ ?_⟩
  · simp only [Twist.deg_std,r]
    push_cast
    linarith [Int.lt_floor_add_one d, show (0:ℝ) ≤ 6*m*k from by positivity]
  · simp only [Twist.deg_std,r]
    push_cast
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith [Int.floor_le d, mul_le_mul_of_nonneg_left
      (show (k:ℝ)+1 ≤ q from by exact_mod_cast hk) (Nat.cast_nonneg m)]
  · refine le_trans ?_ ((est p).1.trans s)
    exact law.mono (bdd_gap fun _ ↦ seen_le_full ..) (bdd_gap fun _ ↦ l _ _)
      fun _ ↦ gap_mono_left (g.le_mark A x F (by simp only [Twist.deg_std]; omega) _ _) _
  · refine le_trans ?_ ((est (.fixed z)).2.trans s)
    exact avg_mono (bdd_gap (l _)) (bdd_gap (l _)) ((g.mark_le A x F (by simp) z).mono
      fun _ h ↦ gap_anti_right _ h)

end OAI.NumberTheory.BSD.RADCOM.C11.Grid
