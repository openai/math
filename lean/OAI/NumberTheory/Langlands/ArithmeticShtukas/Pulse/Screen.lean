module

public import OAI.NumberTheory.Langlands.PulseScene
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Parts
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Uniform
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Whole

/-!
# Screen tests

For fixed sheets up to translation and a bounded length margin,
a fixed power of p suffices at all good sectors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Digit LatticeModifications Period

variable {ι E κ : Type} [Fintype ι] [DecidableEq ι]
  [Field E] [NumberField E]
  {p : Nat.Primes} {v : AbovePrime E p}
  {g b b' : GL ι ℚ_[p.val]}

local notation "P" => logP p.val

namespace Lines

open Matrix.GeneralLinearGroup

lemma Within.smaller {L : Lines ι E} {k : ι → ℤ} (h : L.Within v g b k)
    (le : lat b' ≤ lat b) : L.Within v g b' k := by
  have hw : Whole ((L.chart v b)⁻¹ * L.chart v b') := by
    rwa [chart, chart, mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv,
      ← map_mul, whole_map _ (norm_algebraMap' _), ← lat_le_iff_whole]
  unfold Within at *
  simpa [mul_assoc] using h.mul hw

lemma matches_uniform (L : Lines ι E) (v : AbovePrime E p)
    (g : GL ι ℚ_[p.val]) (m : ℕ) :
    L.Matches v g (uniform p.val ι ^ m * g) (fun _ => m) := by
  let a := pUnit p v.val.Comp
  have e : map (algebraMap ℚ_[p.val] v.val.Comp) (uniform p.val ι) = scalar ι a := by
    apply Units.ext
    change Matrix.map _ _ = Matrix.scalar ι (p.val : v.val.Comp)
    rw [map_natCast, uniform_val]
    exact map_natCast ((algebraMap ℚ_[p.val] v.val.Comp).mapMatrix (m := ι)) _
  simp only [Matches, chart, map_mul, map_pow, e, zpow_natCast]
  rw [← map_pow (scalar ι), ← mul_assoc (L.loc v), ← scalar_commute, mul_assoc]
  exact Same.refl _

end Lines

variable [IsGalois ℚ E] [Fintype κ]

namespace Scene

open Analysis.Langlands

variable {s : Scene ι E κ} {r : ℝ}

lemma Screen.le (h : s.Screen v b) (good : s.Good v) :
    lat b ≤ lat (s.Λ.fin p.val) := by
  rw [lat_le_iff_whole, ← s.L.within_zero v]
  exact (h 0 ⟨neg_neg_of_pos (logP_pos _), le_rfl⟩).mono good.splits
    fun _ => Int.natCast_nonneg _

lemma Large.screen (h : s.Large v b r) (hr : 0 ≤ r) : s.Screen v b :=
  h _ rfl (fun _ => le_add_of_nonneg_right hr)

lemma Screen.smaller (h : s.Screen v b) (le : lat b' ≤ lat b) : s.Screen v b' :=
  fun _ hu => (h _ hu).smaller le

lemma Screen.mono {κ' : Type} [Fintype κ'] {S : Sheet ι κ'}
    (h : s.Screen v b) (good : s.Good v) (le : S.count ≤ s.S.count) :
    (s.change S).Screen v b :=
  fun _ hu => (h _ hu).mono good.splits fun _ =>
    Int.ofNat_le.mpr (Sheet.times_mono _ _ (logP_pos _) le _ _)

lemma Large.smaller (h : s.Large v b r) (le : lat b' ≤ lat b) : s.Large v b' r :=
  fun _ hc hl => (h _ hc hl).smaller le

lemma Large.adjust {r' : ℝ} {S : Sheet ι κ} (h : s.Large v b r)
    (hc : s.S.color = S.color) (hl : ∀ i, S.len i + r' ≤ s.S.len i + r) :
    (s.change S).Large v b r' :=
  fun _ hc' hl' => h _ (hc.trans hc') (fun i => (hl' i).trans (hl i))

lemma Large.near {r' δ : ℝ} {S : Sheet ι κ} (h : s.Large v b r)
    (hn : s.S.Near S δ) (le : 2 * δ + r' ≤ r) :
    (s.change S).Large v b r' :=
  h.adjust hn.1 (fun i => by linarith [hn.symm.len i])

lemma Large.translate (h : s.Large v b r) (x : κ → ℝ) :
    (s.translate x).Large v b r :=
  h.adjust rfl (by simp)

lemma screen_uniform (good : s.Good v) {m : κ → ℕ}
    (h : ∀ i, s.S.len i ≤ m i * P) :
    s.Screen v (uniform p.val ι ^ (∑ i, m i) * s.Λ.fin p.val) := by
  intro u _
  apply (s.L.matches_uniform ..).within.mono good.splits
  intro i
  apply Int.ofNat_le.mpr
  apply le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  rw [s.S.sum_times _ (logP_pos _)]
  exact Finset.sum_le_sum fun j _ => turns_card_le (logP_pos _) _ ((s.S.span_le j).trans (h j))

omit [IsGalois ℚ E] [Fintype κ] in
lemma Good.change {κ' : Type} (h : s.Good v) (S : Sheet ι κ') :
    (s.change S).Good v :=
  ⟨h.unram,h.splits⟩

lemma exists_large_uniform (s : Scene ι E κ) (r : ℝ) :
    ∃ n : ℕ, ∀ {p : Nat.Primes} (v : AbovePrime E p), s.Good v →
      s.Large v (uniform p.val ι ^ n * s.Λ.fin p.val) r := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  choose m hm using fun i => exists_nat_ge ((s.S.len i + r) / Real.log 2)
  refine ⟨∑ i, m i, fun {p} v good S _ hl =>
    screen_uniform (good.change S) fun i => (hl i).trans ?_⟩
  refine ((div_le_iff₀ h2).mp (hm i)).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) ?_) (Nat.cast_nonneg _))
  exact_mod_cast p.property.two_le

end Scene
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
