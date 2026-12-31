module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Layer
import Mathlib.MeasureTheory.Integral.Layercake
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Staircase estimate

A one-dimensional averaging lemma with *one budget for all steps of
the offset grid together*. The energy density need not be shown integrable.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Stair

open MeasureTheory

section Path
variable {L : Type} [CompleteLattice L]

/-- Partial path ending at top, with labels decreasing from at most t. -/
private def Tail (P : ℝ → L → L → Prop) (w : L → L → ℝ) (t : ℝ) (x : L) (e : ℝ) : Prop :=
  ∃ (n : ℕ) (c : Fin (n+1) → L) (r : Fin n → ℝ),
    c 0 = x ∧ c (Fin.last n) = ⊤ ∧ Antitone r ∧ (∀ i, r i ≤ t) ∧
    (∀ i : Fin n, c i.castSucc ≤ c i.succ ∧ P (r i) (c i.castSucc) (c i.succ)) ∧
    ∑ i : Fin n, w (c i.castSucc) (c i.succ) = e

variable {P : ℝ → L → L → Prop} {w : L → L → ℝ}
  {t : ℝ} {x : L} {e : ℝ}

private lemma trivial_tail : Tail P w t ⊤ 0 :=
  ⟨0, fun _ => ⊤, Fin.elim0, rfl, rfl, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, by simp⟩

private lemma Tail.mono (h : Tail P w t x e) {u} (hu : t ≤ u) : Tail P w u x e := by
  obtain ⟨n,c,r,a,b,g,h,j,k⟩ := h
  exact ⟨n,c,r,a,b,g,fun i => (h i).trans hu,j,k⟩

private lemma Tail.cons (h : Tail P w t x e) {y} (hy : y ≤ x ∧ P t y x) :
    Tail P w t y (w y x + e) := by
  obtain ⟨n,c,r,rfl,hc,hr,hm,hp,rfl⟩ := h
  refine ⟨n+1, Fin.cons y c, Fin.cons t r, rfl, hc, ?_, ?_, ?_, ?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => le_rfl
    · exact fun _ => hm _
    · exact fun h => ((Fin.succ_pos _).not_ge h).elim
    · exact fun h => hr (Fin.succ_le_succ_iff.mp h)
  · intro i; cases i using Fin.cases
    · exact le_rfl
    · exact hm _
  · intro i; cases i using Fin.cases
    · exact hy
    · exact hp _
  · rw [Fin.sum_univ_succ]
    rfl

private lemma prepend {m : ℕ} (q : Fin (m+1) → L)
    (hq : ∀ i : Fin m, q i.castSucc ≤ q i.succ ∧ P t (q i.castSucc) (q i.succ))
    (h : Tail P w t (q (Fin.last m)) e) :
    Tail P w t (q 0) ((∑ i : Fin m, w (q i.castSucc) (q i.succ)) + e) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Fin.sum_univ_succ, add_assoc _ _ e]
    exact (ih (fun i => q i.succ) (fun i => hq i.succ) h).cons (hq 0)

end Path

private lemma sum_int {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  simp_rw [← Finset.sum_apply]
  exact IntervalIntegrable.sum s h

private lemma averaging {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b)
    {s : ℕ → ℝ} {δ B : ℝ} {N : ℕ} (hδ : 0 ≤ δ) (hs : ∀ i, s (i+1) = s i + δ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) δ, ∑ i ∈ Finset.range N, f (s i + t) ≤ B) :
    ∫ t in s 0..s N, f t ≤ δ * B := by
  have hi (i) : IntervalIntegrable (fun t => f (s i + t)) volume 0 δ := by
    simpa using (hf (s i) (δ + s i)).comp_add_left (s i)
  have hi' : IntervalIntegrable (fun t => ∑ i ∈ Finset.range N, f (s i + t)) volume 0 δ := by
    exact sum_int (Finset.range N)
      (f := fun i t => f (s i + t)) (fun i _ => hi i)
  have u := intervalIntegral.integral_mono_on hδ hi' intervalIntegrable_const h
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_finsetSum (f := fun i t => f (s i + t)) (fun i _ => hi i)] at u
  rw [← intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hf _ _)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) u
  rw [intervalIntegral.integral_comp_add_left, add_zero, hs]

variable {L H : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Regularity needed to use averaging; available via LayerBound. -/
structure Ready (d : L → H) (x : Score2 L) : Prop where
  bounded : x.Bounded
  integrable (a b : ℝ) : IntervalIntegrable (fun t => d (x.ge t)) volume a b
  eq {a b} : a ≤ b → x.InRange a b → layer d x = window d a b x

variable {m : ℕ}

def Budget (P : ℝ → L → L → Prop) (d : L → H) (B : ℝ) : Prop :=
  ∀ {n} (C : FlagChain L n) (r : Fin n → ℝ), Antitone r →
    (∀ i, P (r i) (C.lo i) (C.hi i)) → pathEnergy d C ≤ B

structure Good (P : ℝ → L → L → Prop) (d : L → H) (z : Fin (m+1) → Score2 L)
    (δ B : ℝ) : Prop where
  pos : 0 < δ
  ready (j) : Ready d (z j)
  shift (u) : (z (Fin.last m)).ge (u + δ) = (z 0).ge u
  step (u) (i : Fin m) : (z i.castSucc).ge u ≤ (z i.succ).ge u ∧
    P u ((z i.castSucc).ge u) ((z i.succ).ge u)
  budget : Budget P d B

variable {P : ℝ → L → L → Prop} {d : L → H} {z : Fin (m+1) → Score2 L}
  {δ B : ℝ} (g : Good P d z δ B)

private def cost (d : L → H) (x y : L) := ‖d y - d x‖ ^ 2 / (rk y - rk x)

include g

omit [CutOK L] in
private lemma stack (s : ℕ → ℝ) (hs : ∀ i, s (i+1) = s i + δ) (N : ℕ)
    (h0 : (z (Fin.last m)).ge (s 0) = ⊤)
    (h1 : (z (Fin.last m)).ge (s N) = ⊥) :
    ∑ k ∈ Finset.range N, ∑ i : Fin m, cost d
      ((z i.castSucc).ge (s k)) ((z i.succ).ge (s k)) ≤ B := by
  let e k := ∑ i : Fin m, cost d ((z i.castSucc).ge (s k)) ((z i.succ).ge (s k))
  have tail (n) : Tail P (cost d) (s n) ((z (Fin.last m)).ge (s n))
      (∑ k ∈ Finset.range n, e k) := by
    induction n with
    | zero =>
      rw [h0, Finset.range_zero, Finset.sum_empty]
      exact trivial_tail
    | succ n ih =>
      rw [hs, g.shift, Finset.sum_range_succ, add_comm _ (e n)]
      exact (prepend (fun j => (z j).ge (s n)) (g.step _) ih).mono
        (le_add_of_nonneg_right g.pos.le)
  obtain ⟨n,c,r,hc,ct,hr,_,hp,he⟩ := tail N
  let C : FlagChain L n :=
    ⟨c, Fin.monotone_iff_le_succ.mpr (fun i => (hp i).1), hc.trans h1, ct⟩
  change ∑ k ∈ Finset.range N, e k ≤ _
  rw [← he]
  exact g.budget C r hr (fun i => (hp i).2)

omit [CutOK L] in
private lemma averaged (f : Fin m → ℝ → ℝ)
    (hf : ∀ i a b, IntervalIntegrable (f i) volume a b)
    (hc : ∀ i u, f i u ≤ cost d ((z i.castSucc).ge u) ((z i.succ).ge u)) :
    ∃ a b : ℝ, a ≤ b ∧ (∀ j, (z j).InRange a b) ∧
      (∑ i, ∫ u in a..b, f i u) ≤ δ * B := by
  choose a b h using fun j => (g.ready j).bounded
  obtain ⟨A,hA⟩ := (Set.finite_range a).bddBelow
  obtain ⟨D,hD⟩ := (Set.finite_range b).bddAbove
  let s (n : ℕ) := A - δ + n * δ
  obtain ⟨N,hN⟩ := exists_nat_gt ((D - (A - δ)) / δ)
  have s0 : s 0 + δ ≤ A := by simp [s]
  have sN : D < s N := by unfold s; linarith only [(div_lt_iff₀ g.pos).mp hN]
  have hs i : s (i+1) = s i + δ := by unfold s; push_cast; ring
  have hr (u v) (hu : u ≤ A) (hv : D ≤ v) j : (z j).InRange u v :=
    ⟨(Score.constant_mono (hu.trans (hA (Set.mem_range_self j)))).trans (h j).1,
     (h j).2.trans (Score.constant_mono ((hD (Set.mem_range_self j)).trans hv))⟩
  have e : s 0 ≤ s N := by simpa [s] using mul_nonneg (Nat.cast_nonneg (α := ℝ) N) g.pos.le
  refine ⟨s 0,s N,e,hr _ _ (by linarith only [s0,g.pos]) sN.le, ?_⟩
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hf i _ _)]
  apply averaging (fun _ _ => sum_int _ (fun i _ => hf i _ _)) g.pos.le hs
  intro t ht
  refine (Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun i _ => hc i _))).trans ?_
  apply stack g (fun k => s k + t)
  · intro k; rw [hs]; ring
  · rw [Score.ge_eq_top]
    exact (hr _ D (by linarith only [ht.2,s0]) le_rfl _).1
  · refine bot_unique ((Score.ge_le_gt _ (show D < s N + t by linarith only [ht.1,sN])).trans ?_)
    exact ((Score.gt_eq_bot ..).mpr (hr A D le_rfl le_rfl _).2).le

omit g in
lemma mean_window (x : Score2 L) {a b} (hab : a ≤ b) (hx : x.InRange a b) :
    ∫ u in a..b, rk (x.ge u) = x.mean - rk (⊤ : L) * a := by
  have i : Integrable (fun t => t) x.law := x.l2.l1
  have j : Integrable (fun t => t-a) x.law := i.sub (integrable_const a)
  have h := Score.ae_mem_iff.mpr hx
  have e := j.integral_eq_integral_Ioc_meas_le (M := b-a)
    (h.mono fun _ ht => sub_nonneg.mpr ht.1)
    (h.mono fun _ ht => sub_le_sub ht.2 le_rfl)
  rw [integral_sub i (integrable_const _), integral_const, Score.law_real_univ,
    smul_eq_mul, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hab)] at e
  have u := intervalIntegral.integral_comp_add_right (a := 0) (b := b-a)
    (fun t => rk (x.ge t)) a
  rw [zero_add, sub_add_cancel] at u
  rw [Score.mean, e, ← u]
  exact intervalIntegral.integral_congr (fun t _ => by
    rw [← Score.law_real_Ici]
    exact congrArg x.law.real (Set.ext fun s => show t+a ≤ s ↔ t ≤ s-a from le_sub_iff_add_le.symm))

omit g [CutOK L] [NormedSpace ℝ H] in
private lemma dual_le_cost (s : ℝ) {x y : L} (h : x ≤ y) :
    2*s * ‖d y-d x‖ - s^2 * (rk y-rk x) ≤ cost d x y := by
  rcases h.eq_or_lt with rfl|h
  · simp [cost]
  rw [cost, le_div_iff₀ (sub_pos.mpr (rk_strictMono h))]
  nlinarith only [sq_nonneg (s * (rk y-rk x) - ‖d y-d x‖)]

private lemma weighted (s : Fin m → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∑ i : Fin m, (2 * s i * ‖layer d (z i.succ) - layer d (z i.castSucc)‖ -
      s i^2 * ((z i.succ).mean - (z i.castSucc).mean)) ≤ δ * B := by
  have v (j) a b : IntervalIntegrable (fun u => rk ((z j).ge u)) volume a b :=
    (rk_mono.comp_antitone (z j).ge_antitone).intervalIntegrable
  let f (i : Fin m) u :=
    2 * s i * ‖d ((z i.succ).ge u) - d ((z i.castSucc).ge u)‖ -
    s i^2 * (rk ((z i.succ).ge u) - rk ((z i.castSucc).ge u))
  have i1 (i : Fin m) a b := (((g.ready i.succ).integrable a b).sub
    ((g.ready i.castSucc).integrable ..)).norm.const_mul (2 * s i)
  have i2 (i : Fin m) a b := ((v i.succ a b).sub (v i.castSucc ..)).const_mul (s i^2)
  obtain ⟨a,b,hab,hz,hh⟩ := averaged g f (fun i _ _ => (i1 i ..).sub (i2 i ..))
    (fun i u => dual_le_cost _ (g.step u i).1)
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hh
  dsimp [f]
  rw [intervalIntegral.integral_sub (i1 i ..) (i2 i ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (v ..) (v ..),
    mean_window _ hab (hz _), mean_window _ hab (hz _), sub_sub_sub_cancel_right,
    (g.ready _).eq hab (hz _), (g.ready _).eq hab (hz _), window, window,
    add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub ((g.ready _).integrable ..) ((g.ready _).integrable ..)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hab)
    (mul_nonneg zero_le_two (hs _))) le_rfl

/-- Staircase inequality, with squares normalized by step in *mean*. -/
lemma Good.energy :
    ∑ i : Fin m, ‖layer d (z i.succ) - layer d (z i.castSucc)‖ ^ 2 /
      ((z i.succ).mean - (z i.castSucc).mean) ≤ δ * B := by
  have hp (i : Fin m) : 0 ≤ (z i.succ).mean - (z i.castSucc).mean :=
    sub_nonneg.mpr (Score.mean_monotone (z _).l2.l1 (z _).l2.l1 (fun u => (g.step u i).1))
  let s (i : Fin m) := ‖layer d (z i.succ)-layer d (z i.castSucc)‖ /
    ((z i.succ).mean - (z i.castSucc).mean)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    (weighted g s (fun i => div_nonneg (norm_nonneg _) (hp i)))
  unfold s
  generalize ‖(_ : H)‖ = t
  generalize (z i.succ).mean - (z i.castSucc).mean = r
  by_cases hr : r = 0
  · simp [hr]
  field_simp; ring

end OAI.NumberTheory.Langlands.BlochKato.HS.Stair
