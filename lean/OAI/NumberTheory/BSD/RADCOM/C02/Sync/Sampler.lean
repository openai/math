module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Slope
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit

/-!
# Finite mixtures and ultrafilter sampling

For final rooms, approximate local mean by a finite uniform average
(sample points chosen greedily against summed square error). For
the auxiliary room, a single sample by the sign of the excesses.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

open OAI.NumberTheory.RankCircuits
open scoped BigOperators

namespace FiniteMean

variable {α β : Type*} (M : Mean α)

private lemma draw {f : α → ℝ} (bd : Mean.Bounded f) (c : ℝ) (h : M.avg f < c) :
    ∃ x, f x ≤ c := by
  by_contra! bad
  exact h.not_ge (M.ge_const bd (fun x => (bad x).le))

private lemma greedy (s : Finset β) (f : β → α → ℝ)
    (bd : ∀ b, Mean.Bounded (f b)) (zero : ∀ b, M.avg (f b) = 0) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ g : Fin n → α, (∑ b ∈ s, (∑ i, f b (g i))^2) ≤ n*C := by
  choose B hB using (fun b => bd b)
  let D := ∑ b ∈ s, B b ^ 2
  refine ⟨1+D, ?_⟩
  intro n
  induction n with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    let t b := ∑ i, f b (g i)
    obtain ⟨x, hx⟩ := draw M (Mean.Bounded.sum (s := s)
      (fun b _ => (bd b).const_mul (2*t b))) 1 (by simp [zero])
    refine ⟨Fin.cons x g, ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul]
    refine le_trans ?_ (add_le_add hg (add_le_add hx (le_refl D)))
    unfold D
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b _ => ?_)
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change (f b x + t b)^2 ≤ (t b)^2 + _
    linarith [sq_le_sq.mpr ((hB b x).trans (le_abs_self _))]

lemma approximate (s : Finset β) (f : β → α → ℝ) (bd : ∀ b, Mean.Bounded (f b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Slots) (g : J → α), ∀ b ∈ s, (𝔼 i, f b (g i)) ≤ M.avg (f b) + ε := by
  obtain ⟨C, h⟩ := greedy M s (fun b x => f b x - M.avg (f b))
    (fun b => (bd b).sub (.const _)) (by intro b; simp)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C/ε^2))
  have pos := (max_lt_iff.mp hn).1
  have : NeZero n := ⟨(by exact_mod_cast pos : 0 < n).ne'⟩
  obtain ⟨g, hg⟩ := h n
  refine ⟨Slots.of (Fin n), g, fun b hb => ?_⟩
  have e := (Finset.single_le_sum (fun i _ => sq_nonneg _) hb).trans hg
  change (𝔼 i : Fin n, f b (g i)) ≤ _
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀' pos, mul_add,
    ← sub_le_iff_le_add']
  apply le_of_sq_le_sq _ (by positivity)
  rw [Finset.sum_sub_distrib] at e
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  refine e.trans ?_
  rw [mul_pow, sq (n : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((div_lt_iff₀ (by positivity)).mp (max_lt_iff.mp hn).2).le pos.le

end FiniteMean

variable {F : Frame} [Copies F] {A : F}

structure Check (S : Signals F) where
  A : F
  z : Broadcast S A
  m : Cue A
  t : ℝ
  pos : 0 < t

abbrev Dial (S : Signals F) := ℕ × Finset (Check S)

open scoped Classical
def station (S : Signals F) : Ultrafilter (Dial S) := Ultrafilter.of atTop

variable {S : Signals F}

lemma depth : Tendsto Prod.fst (station S : Filter (Dial S)) atTop := by
  refine tendsto_atTop.2 fun n => ?_
  refine Ultrafilter.of_le _ ?_
  exact (eventually_ge_atTop (n, ∅)).mono (fun _ h => h.1)

lemma included (b : Check S) : ∀ᶠ k in (station S : Filter (Dial S)), b ∈ k.2 := by
  refine Ultrafilter.of_le _ ?_
  exact (eventually_ge_atTop (0, {b})).mono (fun _ h => h.2 (Finset.mem_singleton_self b))

open OAI.NumberTheory.Transcendence.Schanuel.CAT UL in
instance : Free (station S) := ⟨_, depth⟩

def tol (k : Dial S) : ℝ := 1 / ((k.1:ℝ) + 1)

lemma tol_pos (k : Dial S) : 0 < tol k := by unfold tol; positivity

lemma tol_small : Tendsto tol (station S : Filter (Dial S)) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp depth

variable {P : Type} {ν : P → ℝ} {R : Rhythm ν}

abbrev error (r : R.Beat → Room S) (s : ℕ → ℝ) (b : Check S) :=
  excess r s b.z b.m b.t

/-- Finite sample list at each place at each dial setting. -/
structure SampleTable (R : Rhythm ν) (S : Signals F) where
  J (v : P) (k : Dial S) : Slots
  j (v k) : J v k → R.Sample k.1 v

abbrev SampleTable.beat (p : SampleTable R S) (v : P) (k : Dial S) (j : p.J v k) : R.Beat :=
  ⟨k.1, v, p.j v k j⟩

def SampleTable.err (p : SampleTable R S) (r : R.Beat → Room S)
    (b : Check S) (v : P) (k : Dial S) : ℝ :=
  𝔼 j, error r R.rate b (p.beat v k j)

variable [Fintype P]
abbrev net (S : Signals F) : Filter (Dial S) := station S

/-- Correct slope and budget estimates on the limit of the sample list. -/
def SampleTable.Good (p : SampleTable R S) (r : R.Beat → Room S) : Prop :=
  ∀ (b : Check S) (c : P → ℝ), (∀ v, Tendsto (p.err r b v) (net S) (𝓝 (c v))) →
    (∀ v, 0 ≤ c v) ∧ (∑ v, ν v * c v) ≤ b.z.cost

variable [Nonempty P] {r : R.Beat → Room S}
variable (hr : Clear r) (tr : R.Transfers r)
include hr tr

lemma pool_exists : ∃ p : SampleTable R S, p.Good r := by
  choose J j avg using fun v (k : Dial S) =>
    FiniteMean.approximate (R.mean k.1 v) k.2
      (fun b i => error r R.rate b ⟨k.1, v, i⟩)
      (fun b => (excess_bounded hr _ _ R.pos b.pos).comp _) (tol_pos k)
  let p : SampleTable R S := ⟨J, j⟩
  refine ⟨p, fun b c hc => ⟨fun v => ?_, ?_⟩⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [← sub_le_iff_le_add, zero_sub]
    refine ge_of_tendsto (hc v) ((depth.eventually
      (excess_lower hr b.z b.m R.pos b.pos (rate_small R) hε)).mono (fun k hk => ?_))
    rw [← Fintype.expect_const (ι := p.J v k) (-ε)]
    exact Finset.expect_le_expect (fun _ _ => hk v _)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have e := excess_upper hr tr b.z b.m R.pos (tail_ratio R) b.pos
      ((b.z.cost + ε) / R.mass)
      (by rw [one_mul]; exact div_lt_div_of_pos_right (by linarith) R.mass_pos)
    have fixed (v : P) : Tendsto (fun k => p.err r b v k - tol k) (net S) (𝓝 (c v)) := by
      simpa using (hc v).sub tol_small
    refine le_of_tendsto (tendsto_finsetSum _ (fun v _ => (fixed v).const_mul (ν v))) ?_
    filter_upwards [included b, depth.eventually e] with k inc hk
    rw [Rhythm.avg, div_le_div_iff_of_pos_right R.mass_pos] at hk
    exact le_trans (Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add.mpr (avg v k b inc)) (R.wt_pos v).le)) hk

private lemma single (s : Finset (Check S)) {ε : ℝ} (he : 0 < ε) :
    ∃ a : R.Beat, ∀ b ∈ s, |error r (medium R) b a| ≤ ε := by
  let δ := ε / (1 + 2 * s.card : ℝ)
  have pd : 0 < δ := by unfold δ; positivity
  have eq : ε = δ + s.card * (δ+δ) := by unfold δ; field_simp; ring
  have ed : δ ≤ ε := by rw [eq]; exact le_add_of_nonneg_right (by positivity)
  have e : ∀ᶠ i in atTop, ∀ b ∈ s,
      (∀ v j, -δ ≤ error r (medium R) b ⟨i, v, j⟩) ∧ R.avg i (error r (medium R) b) ≤ δ :=
    s.eventually_all.mpr (fun b _ =>
      (excess_lower hr b.z b.m (medium_pos R) b.pos (medium_small R) pd).and
        (excess_upper hr tr b.z b.m (medium_pos R) (medium_ratio R) b.pos δ (by simpa)))
  obtain ⟨i, hi⟩ := e.exists
  by_contra! bad
  let g b a := error r (medium R) b a + δ
  have bd (b) : Mean.Bounded (g b) :=
    (excess_bounded hr b.z b.m (medium_pos R) b.pos).add (.const _)
  have gAvg (b) (hb : b ∈ s) : (R.globalMean i).avg (g b) ≤ δ+δ := by
    rw [show g b = fun a => _ + δ from rfl, Mean.add, Mean.const]
    exact add_le_add (hi b hb).2 le_rfl
  have low : ε ≤ (R.globalMean i).avg (fun a => ∑ b ∈ s, g b a) := by
    rw [← R.avg_const i ε]
    refine R.avg_mono _ (.const _) (Mean.Bounded.sum (fun b _ => bd b)) ?_
    rintro ⟨_, v, j⟩ rfl
    obtain ⟨b, hb, h⟩ := bad ⟨_, v, j⟩
    refine le_trans ?_ (Finset.single_le_sum
      (fun y hy => neg_le_iff_add_nonneg.mp ((hi y hy).1 v j)) hb)
    rcases lt_abs.mp h with h|h <;> linarith [(hi b hb).1 v j]
  rw [Mean.sum] at low
  have high := Finset.sum_le_sum gAvg
  simp only [Finset.sum_const, nsmul_eq_mul] at high
  linarith

lemma select : ∃ a : Dial S → R.Beat, ∀ b : Check S,
    Tendsto (fun k => error r (medium R) b (a k)) (net S) (𝓝 0) := by
  choose a ha using fun k => single hr tr k.2 (tol_pos k)
  refine ⟨a, fun b => squeeze_zero_norm' ((included b).mono (fun k hk => ?_)) tol_small⟩
  rw [Real.norm_eq_abs]
  exact ha k b hk

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
