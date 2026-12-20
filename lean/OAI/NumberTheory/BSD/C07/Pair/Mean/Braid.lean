module
public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.C14.Dual.NCylinderDefs
import OAI.NumberTheory.BSD.C03.Nary
import OAI.NumberTheory.BSD.C14.Dual.NCylinder
import OAI.NumberTheory.BSD.C14.Dual.Strict
import OAI.NumberTheory.BSD.C14.Dual.BundleTensor
import OAI.NumberTheory.RankCircuits.Cash

public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.AC.Bundle
variable {A : AC} [A.Tensor] {B D : A.Bundle}
  {ι : Type*} {x : ι → B.DCut} {y : ι → D.DCut}
  {F G : ℝ}

section

private lemma braid_fin
    (xc : ∀ i j, x i ≤ x j ∨ x j ≤ x i)
    (hx : ∀ i, B.cost (x i) ≤ F) (hy : ∀ s : Finset ι, D.cost (s.sup y) ≤ G)
    (s : Finset ι) (u : B.DCut) (hu : ∀ i ∈ s, u ≤ x i) :
    (B ⊗ᵦ D).cost (s.sup fun i => x i ⊗ᵈ y i) ≤
      (len (s.sup y) * F + B.rank * G - len u * (G - D.fee (s.sup y)) : ℝ) := by
  classical
  induction s using Finset.induction_on_min_value (fun i => len (x i)) generalizing u with
  | empty =>
    have hn : 0 ≤ G := by simpa using hy ∅
    simp only [Finset.sup_empty, cost_bot, len_bot, zero_mul, zero_add, fee_bot, sub_zero]
    have hl : len u ≤ B.rank := (len_le_total u).trans_eq (DCut.total_dcut _)
    exact WithTop.coe_nonneg.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hl hn))
  | insert i s _ hlen ih =>
    -- The first factors are a chain; add rectangle with smallest width last.
    have le (j) (hj : j ∈ s) : x i ≤ x j := (xc i j).elim (fun h => h)
      (fun h => (eq_of_len h (hlen j hj)).ge)
    obtain ⟨g0, h0⟩ := cost_le_coe.mp (ih (x i) le)
    obtain ⟨g1, h1⟩ := cost_le_coe.mp (hx i)
    obtain ⟨g2, h2⟩ := cost_le_coe.mp (hy (insert i s))
    rw [Finset.sup_insert] at g2 h2

    -- Intersection is rectangular if we also include the previous height in
    -- the last rectangle. Submodularity then measures the cost of the upgrade.
    let z := s.sup fun j => x j ⊗ᵈ y j
    have hsub : x i ⊗ᵈ s.sup y ≤ z := by
      simp only [Finset.sup_eq_iSup, DCut.tens_iSup]
      exact iSup₂_le fun j hj =>
        (DCut.tens_mono (le j hj) le_rfl).trans (Finset.le_sup (f := fun j => x j ⊗ᵈ y j) hj)
    have hov : x i ⊗ᵈ (y i ⊔ s.sup y) ⊓ z = x i ⊗ᵈ s.sup y := by
      have hz : z ≤ (⊤ : B.DCut) ⊗ᵈ s.sup y :=
        Finset.sup_le fun j hj => DCut.tens_mono le_top (Finset.le_sup hj)
      refine le_antisymm ((inf_le_inf_left _ hz).trans ?_)
        (le_inf (DCut.tens_mono le_rfl le_sup_right) hsub)
      rw [← DCut.inf_tens_inf, inf_top_eq, inf_eq_right.mpr le_sup_right]
    have hm := (B ⊗ᵦ D).fee_submod (g1.tens g2) g0
    rw [hov, B.fee_tens D g1 (cost_le_coe.mp (hy s)).1, B.fee_tens D g1 g2] at hm
    rw [Finset.sup_insert, Finset.sup_insert,
      show _ ⊔ z = x i ⊗ᵈ (y i ⊔ s.sup y) ⊔ z by
        rw [DCut.tens_sup, sup_assoc, sup_eq_right.mpr hsub]]
    refine cost_le_coe.mpr ⟨(g1.tens g2).sup g0, ?_⟩
    cash only [hm, h0, h1, h2, len_mono (hu i (by simp)),
      len_mono (le_sup_right (a := y i) (b := s.sup y))]

/-- Cost of any join of rectangles where left factors form a chain. On the
right, a cost bound is needed on arbitrary finite joins among the factors. -/
theorem cost_braid_left
    (xc : ∀ i j, x i ≤ x j ∨ x j ≤ x i) (hF : 0 ≤ F)
    (hx : ∀ i, B.cost (x i) ≤ (B.rank * F : ℝ))
    (hy : ∀ s : Finset ι, D.cost (s.sup y) ≤ (D.rank * G : ℝ)) :
    (B ⊗ᵦ D).cost (⨆ i, x i ⊗ᵈ y i) ≤ ((B ⊗ᵦ D).rank * (F + G) : ℝ) := by
  let z i := x i ⊗ᵈ y i
  have he : (⨆ i, x i ⊗ᵈ y i) = ⨆ s : Finset ι, s.sup z :=
    le_antisymm (iSup_le fun i => le_iSup_of_le ({i} : Finset ι) (by simp [z]))
      (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup _ i)
  rw [he, rank_tens]
  refine (cost_closed _ _).mem_of_tendsto
    (tendsto_atTop_iSup (f := fun s : Finset ι => s.sup z) fun _ _ h => Finset.sup_mono h)
    (.of_forall fun s =>
      (braid_fin xc hx hy s ⊥ (fun _ _ => bot_le)).trans (WithTop.coe_le_coe.mpr ?_))
  have hl : len (s.sup y) ≤ D.rank := (len_le_total _).trans_eq (DCut.total_dcut _)
  rw [len_bot, zero_mul, sub_zero]
  cash only [mul_le_mul_of_nonneg_right hl (mul_nonneg B.rank_nonneg hF)]

/-- Cost of any join of rectangles with the factors forming chains. -/
theorem cost_braid
    (xc : ∀ i j, x i ≤ x j ∨ x j ≤ x i) (yc : ∀ i j, y i ≤ y j ∨ y j ≤ y i)
    (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hx : ∀ i, B.cost (x i) ≤ (B.rank * F : ℝ))
    (hy : ∀ i, D.cost (y i) ≤ (D.rank * G : ℝ)) :
    (B ⊗ᵦ D).cost (⨆ i, x i ⊗ᵈ y i) ≤ ((B ⊗ᵦ D).rank * (F + G) : ℝ) := by
  refine cost_braid_left xc hF hx ?_
  intro s
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simpa only [Finset.sup_empty, cost_bot, WithTop.coe_nonneg] using mul_nonneg D.rank_nonneg hG
  obtain ⟨i, hi, hlen⟩ := Finset.exists_max_image s (fun i => len (y i)) hs
  have he : s.sup y = y i :=
    le_antisymm (Finset.sup_le fun j hj =>
      (yc j i).elim (fun h => h) (fun h => (eq_of_len h (hlen j hj)).ge))
      (Finset.le_sup hi)
  rw [he]
  exact hy i

end

/-- N-ary braid cost bound. -/
theorem cost_braid_tensor {κ : Type*} [Fintype κ]
    (B : κ → A.Bundle) {f : κ → ℝ}
    (x : ι → ∀ j, (B j).DCut)
    (hf : ∀ j, 0 ≤ f j)
    (xc : ∀ i i' j, x i j ≤ x i' j ∨ x i' j ≤ x i j)
    (hx : ∀ i j, (B j).cost (x i j) ≤ ((B j).rank * f j : ℝ)) :
    (tensor B).cost (⨆ i, DCut.tensor (x i)) ≤ ((tensor B).rank * ∑ j, f j : ℝ) := by
  classical
  induction n : Fintype.card κ using Nat.strong_induction_on generalizing κ ι with
  | h n₀ ih =>
    cases isEmpty_or_nonempty κ
    · cases isEmpty_or_nonempty ι
      · rw [iSup_of_empty, cost_bot]; simp
      have hm := (tensorEmpty B).mass_eq.trans mass_unit
      simp_rw [DCut.tensor_eq_iInf, iInf_of_empty]
      rw [iSup_const, cost_top, hm]; simp
    let j := Classical.ofNonempty (α := κ)
    let J := {k : κ // k ≠ j}
    let C (k : J) := B k
    have lt : Fintype.card J < n₀ := n ▸ Fintype.card_subtype_lt (not_not.mpr (Eq.refl j))
    let y (i : ι) := DCut.tensor (fun k : J => x i k)
    let e := tensorSplit j B
    have he : (⨆ i, DCut.tensor (x i)) = e.fiber.hom.dmap (⨆ i, x i j ⊗ᵈ y i) := by
      rw [e.fiber.hom.dgc.l_iSup]
      refine iSup_congr fun i => ?_
      unfold e y
      rw [tensorSplit_fiber, ← dcomap_tensorSplit_tensor, Obj.Iso.dmap_dcomap]
    rw [he, e.cost_dmap, e.rank_eq, Fintype.sum_eq_add_sum_subtype_ne _ j]
    refine cost_braid_left (fun i i' => xc i i' j) (hf j) (fun i => hx i j) ?_
    intro s
    rw [Finset.sup_eq_iSup, iSup_subtype']
    exact ih _ lt C (fun (i : s) k => x i k) (fun k => hf k)
      (fun i i' k => xc i i' k) (fun i k => hx i k) rfl

private lemma dep_extend {α β : Type*} {P : β → Type*}
    {g : α → β} (hg : Function.Injective g) (x : ∀ i, P (g i)) (d : ∀ j, P j) :
    ∃ y : ∀ j, P j, (∀ i, y (g i) = x i) ∧ (∀ j ∉ Set.range g, y j = d j) := by
  classical
  let cast' (i j) (e : g i = j) : P j := e ▸ x i
  refine ⟨fun j => if h : j ∈ Set.range g then cast' _ _ h.choose_spec else d j,
    fun i => ?_, fun _ h => dite_eq_right h⟩
  have h : g i ∈ Set.range g := ⟨i,rfl⟩
  dsimp only
  rw [dite_eq_left h]
  exact (show ∀ i' (e : g i' = g i), cast' i' (g i) e = x i from
    fun i' e => by obtain rfl := hg e; rfl) _ _

/-- Variant for a subset of factors. -/
theorem cost_braid_cyl {κ η : Type*} [Fintype κ] [Finite η]
    (B : η → A.Bundle) {f : κ → ℝ} {g : κ → η} (hg : Function.Injective g)
    (x : ι → ∀ j, (B (g j)).DCut)
    (hf : ∀ j, 0 ≤ f j)
    (xc : ∀ i i' j, x i j ≤ x i' j ∨ x i' j ≤ x i j)
    (hx : ∀ i j, (B (g j)).cost (x i j) ≤ ((B (g j)).rank * f j : ℝ))
    (hb : ∀ k ∉ Set.range g, (B k).mass ≤ 0) :
    (tensor B).cost (⨆ i, ⨅ j, dcyl (fun k => (B k).fiber) (g j) (x i j)) ≤
      ((tensor B).rank * ∑ j, f j : ℝ) := by
  let := Fintype.ofFinite η
  choose y yg y0 using fun i =>
    dep_extend (P := fun k => (B k).DCut) hg (x i) (fun _ => ⊤)
  obtain ⟨h, he, h0⟩ := dep_extend (P := fun _ => ℝ) hg f (fun _ => 0)
  have hy (i) : (⨅ j, dcyl (fun k => (B k).fiber) (g j) (x i j)) = DCut.tensor (y i) := by
    rw [DCut.tensor_eq_iInf]
    simp_rw [← yg i]
    refine le_antisymm (le_iInf fun k => ?_) (le_iInf fun j => iInf_le _ (g j))
    by_cases hk : k ∈ Set.range g
    · obtain ⟨j,rfl⟩ := hk
      exact iInf_le _ j
    · rw [y0 i k hk, dcyl_top]; exact le_top
  simp_rw [hy]
  rw [Fintype.sum_of_injective g hg f h h0 (fun j => (he j).symm)]
  refine cost_braid_tensor B y (fun k => ?_) (fun i l k => ?_) (fun i k => ?_)
  all_goals
    by_cases hk : k ∈ Set.range g
    · obtain ⟨j,rfl⟩ := hk
      simp only [yg, he]
      first | exact hf _ | exact xc _ _ _ | exact hx _ _
    · simp [fun i => y0 i k hk, h0 k hk, hb k hk]

end OAI.NumberTheory.BSD.AC.Bundle
