module

public import OAI.Analysis.Langlands.Energy.BoxLaw
public import OAI.Analysis.Langlands.Energy.MeshLaw
import OAI.MeasureTheory.Langlands.BoundaryBasic

/-!
# Geometric control operations
-/

public section

open OAI.MeasureTheory.Langlands OAI.NumberTheory.Langlands

namespace OAI.Analysis.Langlands.Energy

open Set _root_.MeasureTheory TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
    {α β : Type*} {f : TimeGroup G → α} {g : TimeGroup G → β} {b b' : ℝ}

namespace Control

lemma mono (h : Control f b) (hle : b ≤ b') : Control f b' :=
  ⟨h.nonneg.trans hle, fun x _ hr hr' => (h.bound x hr hr').trans (by gcongr)⟩

lemma coarsen (h : Control f b) (hr : ∀ z w, f z = f w → g z = g w) :
    Control g b := by
  refine ⟨h.nonneg, fun x r h₁ h₂ => (measure_mono ?_).trans (h.bound x h₁ h₂)⟩
  rintro z ⟨hz, w, hw, ne⟩
  exact ⟨hz, w, hw, mt (hr w z) ne⟩

lemma const (a : α) : Control (fun _ : TimeGroup G => a) 0 :=
  ⟨le_rfl, by simp [unstable]⟩

lemma prodMk (hf : Control f b) (hg : Control g b') :
    Control (fun z => (f z, g z)) (max b b' + 1) := by
  refine ⟨add_nonneg (le_max_of_le_left hf.nonneg) zero_le_one, fun x r hr hr' => ?_⟩
  have hs : unstable (fun z => (f z, g z)) x r ⊆ unstable f x r ∪ unstable g x r := by
    rintro z ⟨hz, w, hw, ne⟩
    by_cases e : f w = f z
    · exact .inr ⟨hz, w, hw, fun e' => ne (Prod.ext e e')⟩
    · exact .inl ⟨hz, w, hw, e⟩
  apply (measure_mono hs).trans
  apply (measure_union_le ..).trans
  apply (add_le_add
    ((hf.mono (le_max_left b b')).bound x hr hr')
    ((hg.mono (le_max_right b b')).bound x hr hr')).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← add_mul, ← mul_two, Real.exp_add]
  gcongr
  linarith [Real.add_one_le_exp 1]

lemma pi {ι : Type*} [Fintype ι] {α : ι → Type*} {f : (i : ι) → TimeGroup G → α i}
    {d : ℝ} (hf : ∀ i, Control (f i) b) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hcard : Fintype.card ι ≤ Real.exp d) :
    Control (fun z i => f i z) (b + d) := by
  refine ⟨add_nonneg hb hd, fun x r hr hr' => ?_⟩
  have hs : unstable (fun z i => f i z) x r ⊆ ⋃ i, unstable (f i) x r := by
    rintro z ⟨hz, w, hw, ne⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    exact mem_iUnion.mpr ⟨i, hz, w, hw, hi⟩
  apply (measure_mono hs).trans
  apply (measure_iUnion_le ..).trans
  rw [tsum_fintype]
  apply (Finset.sum_le_sum (fun i _ => (hf i).bound x hr hr')).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_comm b d, Real.exp_add, mul_assoc]
  gcongr

lemma of_thin {C : Set G} (h : ThinBoundary C (Real.exp b) 1) :
    Control (fun z : TimeGroup G => z.2 ∈ C) b := by
  refine ⟨Real.one_le_exp_iff.mp h.one_le, fun x r hr _ => ?_⟩
  have hs : unstable (fun z : TimeGroup G => z.2 ∈ C) x r ⊆
      (Multiplicative.toAdd ⁻¹' Icc x (x+1)) ×ˢ boundaryTube C r := by
    rintro z ⟨hz, w, ⟨-, X, hX, he⟩, ne⟩
    refine ⟨hz, boundaryTube_of_change X hX ?_⟩
    rw [he, Prod.snd_mul, Prod.snd_inv, mul_inv_cancel_left]
    exact fun hi => ne (propext hi.symm)
  apply (measure_mono hs).trans
  rw [kappa, Measure.prod_prod,
    preserving_toAdd.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, one_mul]
  have hb := h.bound hr
  rw [measureReal_def, Real.rpow_one] at hb
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal hb)

lemma of_clopen {C : Set G} (h : IsClopen C) :
    Control (fun z : TimeGroup G => z.2 ∈ C) 0 :=
  of_thin (by simpa using ThinBoundary.of_clopen h zero_lt_one)

end Control

lemma Patch.control {C b : ℝ} {x : G} (P : Patch G C b x) :
    Control (fun z : TimeGroup G => z.2 ∈ P.region) (C * b) :=
  Control.of_thin P.thin

/-- Simultaneous complexity of all cells in a mesh partition. -/
lemma thinMesh_control (M : ThinMesh G) (n : ℕ) :
    Control (fun (z : TimeGroup G) i => z.2 ∈ M.cell n i)
      (2 * ((n : ℝ) + 1) * Real.log M.A) := by
  let b : ℝ := ((n : ℝ) + 1) * Real.log M.A
  have hb : 0 ≤ b := mul_nonneg (by positivity) (Real.log_nonneg M.one_le_A)
  have he : Real.exp b = M.A ^ (n+1) := by
    dsimp [b]
    rw [← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_log (by linarith [M.one_le_A])]
  rw [mul_assoc, two_mul]
  exact Control.pi (fun i => Control.of_thin (by rw [he]; exact M.thin n i))
    hb hb (by rw [Fintype.card_fin]; exact (M.bound n).trans_eq he.symm)

end OAI.Analysis.Langlands.Energy

/-! ## From mesh control laws to the box law -/

namespace OAI.Analysis.Langlands.Energy

open Set
open scoped ENNReal

lemma IsBox.piece {G G₀ : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [Group G₀] [TopologicalSpace G₀] {p : G →ₜ* G₀} {x ℓ a s f} (hf : IsBox p x ℓ a s f) :
    Piece (fun z => p z.2 ∈ s) ∅ x ℓ a f := by
  refine ⟨⟨hf.le, fun z h => (hf.support z h).1⟩, fun z w e h₁ hle h₂ _ => .inl ?_⟩
  by_cases h : p z.2 ∈ s
  · rw [hf.eq z ⟨h₁, hle.trans_lt h₂⟩ h,
        hf.eq w ⟨h₁.trans_le hle, h₂⟩ (e.mp h)]
  · exact (show f z = 0 from by_contra fun hn => h (hf.support z hn).2).trans
      (show f w = 0 from by_contra fun hn => h (e.mpr (hf.support w hn).2)).symm

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
         {G₀ : Type} [Group G₀] [TopologicalSpace G₀]
         [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
         [IsCompactLie G₀] [MeasurableSpace G₀] [BorelSpace G₀]

private lemma length_scale {ℓ : ℝ} (h : 0 < ℓ) (h' : ℓ ≤ 1) :
    1 ≤ 2 * Real.log (2 / ℓ) ∧ Real.exp (-(2 * Real.log (2 / ℓ))) ≤ ℓ := by
  have hm := Real.log_nonpos h.le h'
  have ht := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  rw [Real.log_div (by norm_num) h.ne', ← Real.le_log_iff_exp_le h]
  constructor <;> linarith

lemma BoxLaw.of_budgets {E : Profile G → ℝ≥0∞} {p : G →ₜ* G₀} {C : ℝ}
    (hC : 0 ≤ C) (hm : MeshLaw E p C)
    (hs : ∀ B γ, ∃ D : ℝ, 0 ≤ D ∧ ∀ ⦃s⦄, ThinBoundary s B γ →
      MeshBudget E (fun z => p z.2 ∈ s) 0 D) :
    BoxLaw E p where
  regular := by
    rintro s x ℓ a f ⟨B, γ, h⟩ hf hℓ
    obtain ⟨_, -, hb⟩ := hs B γ
    exact ⟨(hb h).jordan hf.piece hℓ, (hb h).finite hf.piece hℓ⟩
  box B γ := by
    obtain ⟨D, hD, hb⟩ := hs B γ
    refine ⟨2*D, by positivity, fun s x ℓ a f h hf hℓ hle => ?_⟩
    obtain ⟨hn, hlo⟩ := length_scale hℓ hle
    apply le_trans ((hb h).pay_one ((f.nonneg 1).trans (hf.le 1))
      hf.piece hle hn (by simpa using (Real.exp_pos _).le) hlo)
    exact le_of_eq (by ring)
  mesh M x ℓ a pos le := by
    let k := 2 * Real.log (2 / ℓ)
    obtain ⟨hk, hlo⟩ : 1 ≤ k ∧ Real.exp (-k) ≤ ℓ := length_scale pos le
    have hk₀ : 0 ≤ k := by linarith
    have hA := Real.log_nonneg M.one_le_A
    refine ⟨C * (2 * Real.log M.A + k) * Real.exp x * a^2 * ℓ,
      by positivity, fun n f hf => ?_⟩
    have ha : 0 ≤ a := by
      obtain ⟨i, _⟩ := mem_iUnion.mp
        (show (1 : G₀) ∈ ⋃ i, M.cell n i from by rw [M.cover]; trivial)
      exact ((f i).nonneg 1).trans ((hf i).le 1)
    refine ((hm.budget (thinMesh_control M n)).pay ha
      (fun i => (hf i).piece.refine (fun z w h => congrFun h i)) ?_ le hk
      (by simpa using (Real.exp_pos k).le) hlo).trans ?_
    · intro i j hij z hz
      exact by_contra fun hz' => disjoint_left.mp (M.pairwise n hij)
        ((hf i).support z hz).2 ((hf j).support z hz').2
    · have hn : k ≤ ((n:ℝ)+1) * k :=
        le_mul_of_one_le_left hk₀ (by have hz := Nat.cast_nonneg (α := ℝ) n; linarith)
      calc
        _ ≤ C * (2 * ((n:ℝ)+1) * Real.log M.A + ((n:ℝ)+1) * k)
             * Real.exp x * a^2 * ℓ := by gcongr
        _ = _ := by ring

end OAI.Analysis.Langlands.Energy
