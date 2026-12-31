module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gentle

/-!
# Pixel: choosing shifts by packing

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

open Set Filter Real Topology

structure PackShift where
  w : ℝ
  load : ℝ
  gap : ℕ → ℝ
  cost : ℝ → ℕ → ℝ
  tends : Tendsto gap atTop (𝓝 0)
  pack (n) {m : ℕ} (s : Fin m → ℝ) (hs : ∀ i, s i ∈ Icc 0 w)
      (sep : Pairwise fun i j => gap n ≤ |s i - s j|) :
    ∑ i, cost (s i) n ≤ load

namespace PackShift
variable (p : PackShift)

def Thin (u : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ n, p.cost u n < ε

def fat (ε : ℝ) : Set ℝ :=
  {u | u ∈ Icc 0 p.w ∧ ∀ n, ε ≤ p.cost u n}

lemma cheap {m n : ℕ} {ε : ℝ} (h : p.load < m * ε)
    (s : Fin m → ℝ) (hs : ∀ i, s i ∈ Icc 0 p.w)
    (sep : Pairwise fun i j => p.gap n ≤ |s i - s j|) :
    ∃ i, p.cost (s i) n < ε := by
  by_contra! hh
  apply h.not_ge
  simpa using (Finset.sum_le_sum (fun i _ => hh i)).trans (p.pack n s hs sep)

lemma finite_fat {ε} (hε : 0 < ε) : (p.fat ε).Finite := by
  obtain ⟨m,hm⟩ := exists_nat_gt (p.load / ε)
  by_contra inf
  let s : Fin m → p.fat ε := fun i => Set.Infinite.natEmbedding _ inf i
  have inj : Function.Injective s := fun _ _ e =>
    Fin.ext ((Set.Infinite.natEmbedding _ inf).injective e)
  have he : ∀ᶠ n in atTop, ∀ i j, i ≠ j → p.gap n ≤ |(s i).val - (s j).val| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun ne => p.tends.eventually (ge_mem_nhds ?_)
    exact abs_pos.mpr (sub_ne_zero.mpr (fun h => ne (inj (Subtype.ext h))))
  obtain ⟨n,h⟩ := he.exists
  obtain ⟨i,hi⟩ := p.cheap (n := n) ((div_lt_iff₀ hε).mp hm) (fun i => (s i).val)
    (fun i => (s i).prop.1) (fun _ _ => h _ _)
  exact hi.not_ge ((s i).prop.2 n)

lemma thin {a b} (ha : 0 ≤ a) (hb : b ≤ p.w) (h : a < b) :
    ∃ u ∈ Ioo a b, p.Thin u := by
  have c : (⋃ n : ℕ, p.fat (1 / (n+1))).Countable :=
    countable_iUnion (fun n => (p.finite_fat (by positivity)).countable)
  by_contra! hh
  have cc : (Ioo a b).Countable := by
    apply c.mono
    intro u hu
    specialize hh u hu
    unfold Thin at hh
    push Not at hh
    obtain ⟨ε,hε,he⟩ := hh
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    exact mem_iUnion.mpr ⟨n, ⟨ha.trans hu.1.le, hu.2.le.trans hb⟩,
      fun k => hn.le.trans (he k)⟩
  have := cc.measure_zero MeasureTheory.volume
  rw [volume_Ioo,ENNReal.ofReal_eq_zero] at this
  linarith

lemma select {m : ℕ} {ε : ℝ} (hg : 0 < p.gap 0)
    (hm : m * (2 * p.gap 0) ≤ p.w) (he : p.load < m * ε) :
    ∃ u, p.cost u 0 < ε ∧ p.Thin u := by
  let a (i : Fin m) := (i.val:ℝ) * (2 * p.gap 0)
  have ha (i) : 0 ≤ a i := by unfold a; positivity
  have hb (i) : a i + p.gap 0 ≤ p.w := by
    have : (i.val:ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    unfold a; nlinarith
  choose s hs ht using fun i => p.thin (ha i) (hb i) (by linarith)
  have sep (i j : Fin m) (h : i < j) : p.gap 0 ≤ s j - s i := by
    have step : a i + 2*p.gap 0 ≤ a j := by
      have : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
      unfold a; nlinarith
    linarith [(hs i).2,(hs j).1]
  have spl : Pairwise fun i j => p.gap 0 ≤ |s i - s j| := by
    intro i j ne
    rcases ne.lt_or_gt with h|h
    · rw [abs_sub_comm]; exact (sep i j h).trans (le_abs_self _)
    · exact (sep j i h).trans (le_abs_self _)
  obtain ⟨i,hi⟩ := p.cheap he s
    (fun i => ⟨(ha i).trans (hs i).1.le,(hs i).2.le.trans (hb i)⟩) spl
  exact ⟨_,hi,ht i⟩

end PackShift

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
