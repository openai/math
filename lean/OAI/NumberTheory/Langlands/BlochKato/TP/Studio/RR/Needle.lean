module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Mint.Bite

/-!
Remote probes of arbitrary total width in a Nip class.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Set Filter Topology

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- Time threshold. -/
def After (X : Anchor K) (t : ℝ) : Prop := ∀ x, 0 < X x → t < x.1.toAdd

namespace After
variable {X : Anchor K} {s t : ℝ}

theorem mono (h : After X t) (le : s ≤ t) : After X s := fun _ hx => le.trans_lt (h _ hx)

theorem bound_right (X : Anchor K) :
    ∃ d, ∀ z : TimeGroup K, After (X.right z) (z.1.toAdd - d) := by
  obtain ⟨d, hn⟩ := X.support_time
  refine ⟨d+1, fun z x hx => ?_⟩
  rw [Anchor.right_apply] at hx
  have := (abs_le.mp (hn _ hx.ne')).1
  simp at this
  linarith

theorem apart (X : Anchor K) (hx : 0 ≤ X) :
    ∃ t, ∀ Y : Anchor K, 0 ≤ Y → After Y t → X ⊓ Y = 0 := by
  obtain ⟨t, hn⟩ := X.support_time
  refine ⟨t, fun Y hy ha => le_antisymm (fun x => ?_) (le_inf hx hy)⟩
  by_contra h
  obtain ⟨p,q⟩ := lt_min_iff.mp (not_le.mp h)
  exact (ha _ q).not_ge ((le_abs_self _).trans (hn _ p.ne'))

end After

variable [T2Space K] [HaveEdgeGeometry]

theorem mintSeed {U} (hu : U ∈ 𝓝 (1 : TimeGroup K)) {h : ℝ} (hh : 0 < h) :
    ∃ X, Mint X ∧ 0 < Anchor.width X ∧
      (∀ x, X x ≤ h) ∧ ∀ x, 0 < X x → x ∈ U := by
  obtain ⟨f, hf, _, pos, near⟩ := (HaveEdgeGeometry.geom K).symmetric hu
  obtain ⟨X, hx, wx, eq⟩ := Mint.of_gentle hf
  obtain ⟨C, hc⟩ := X.bdd
  have hcp : 0 < C+1 := by linarith [(abs_nonneg _).trans (hc 1)]
  have div := div_pos hh hcp
  refine ⟨_, hx.times div.le, ?_, fun x => ?_, fun x ha => near _ ?_⟩
  · rw [map_smul, smul_eq_mul, wx]
    exact mul_pos div pos
  · refine (mul_le_mul_of_nonneg_left (show X x ≤ C+1 by
      linarith [(le_abs_self _).trans (hc x)]) div.le).trans ?_
    exact le_of_eq (div_mul_cancel₀ _ hcp.ne')
  · rw [← eq]
    exact pos_of_mul_pos_right ha div.le

variable (K) in
theorem Mint.generate {w} (hw : 0 ≤ w) : ∃ X : Anchor K, Mint X ∧ Anchor.width X = w := by
  obtain ⟨X, hx, wx, _⟩ := mintSeed (K := K) univ_mem one_pos
  refine ⟨_, hx.times (div_nonneg hw wx.le), ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ wx.ne']

theorem nipSmall {U} (hu : U ∈ 𝓝 (1 : TimeGroup K)) {h : ℝ} (hh : 0 < h) :
    ∃ d > 0, ∀ w : ℝ, 0 ≤ w → w ≤ d → ∀ z : TimeGroup K,
      ∃ X, Mint X ∧ Nip U h z X ∧ Anchor.width X = w ∧
        ∀ x, 0 < X x → |x.1.toAdd - z.1.toAdd| < 1 := by
  have hm : U ∩ {x | |x.1.toAdd| < 1} ∈ 𝓝 (1 : TimeGroup K) :=
    inter_mem hu ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp))
  obtain ⟨X, hx, wx, b, near⟩ := mintSeed hm hh
  refine ⟨_, wx, fun w wn wl z => ?_⟩
  obtain ⟨Y, hy, le, eq⟩ := hx.thin wn wl
  refine ⟨_, hy.right z, ⟨(hy.right z).nn, fun x => ?_, fun x h => ?_⟩, by simpa, ?_⟩
  · exact (le (x * z⁻¹)).trans (b _)
  · exact (near _ (h.trans_le (le (x * z⁻¹)))).1
  · intro x h
    simpa [sub_eq_add_neg] using (near _ (h.trans_le (le (x * z⁻¹)))).2

theorem needles {U} (hu : U ∈ 𝓝 (1 : TimeGroup K)) {h w : ℝ} (hh : 0 < h) (hw : 0 ≤ w) (d : ℝ) :
    ∃ (n : ℕ) (X : Fin n → Anchor K), (∑ i, Anchor.width (X i)) = w ∧
      (Pairwise fun i j => X i ⊓ X j = 0) ∧
      ∀ i, 0 < Anchor.width (X i) ∧ After (X i) d ∧
        ∃ z, Nip U h z (X i) ∧ d < z.1.toAdd := by
  rcases hw.eq_or_lt with he|hw
  · exact ⟨0, Fin.elim0, by simp [← he], fun {i} => i.elim0, fun i => i.elim0⟩
  obtain ⟨r, hr, small⟩ := nipSmall hu hh
  obtain ⟨n, hn⟩ := exists_nat_gt (w/r)
  have np := (div_pos hw hr).trans hn
  have le := ((div_lt_iff₀ np).mpr (show w < r*n by rw [mul_comm]; exact (div_lt_iff₀ hr).mp hn)).le
  let z (i : Fin n) : TimeGroup K := (.ofAdd (d + 2 * i.val + 1), 1)
  have high (i) : d + 1 ≤ (z i).1.toAdd := by dsimp [z]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
  choose X m nip eq bd using fun i => small _ (div_pos hw np).le le (z i)
  refine ⟨n, X, ?_, ?_, fun i => ⟨by rw [eq]; exact div_pos hw np,
    fun x h => ?_, _, nip i, by linarith [high i]⟩⟩
  · simp only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ w np.ne']
  · suffices p : ∀ i j : Fin n, i < j → X i ⊓ X j = 0 by
      intro i j ne
      rcases ne.lt_or_gt with lt|lt
      · exact p i j lt
      · rw [inf_comm]; exact p j i lt
    intro i j lt
    have l : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from lt)
    refine le_antisymm (fun x => ?_) (le_inf (m i).nn (m j).nn)
    by_contra h
    obtain ⟨a,b⟩ := lt_min_iff.mp (not_le.mp h)
    have g : (z i).1.toAdd + 2 ≤ (z j).1.toAdd := by dsimp [z]; linarith
    linarith [(abs_lt.mp (bd i _ a)).2, (abs_lt.mp (bd j _ b)).1]
  · linarith [(abs_lt.mp (bd i _ h)).1, high i]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
