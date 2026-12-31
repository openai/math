module

public import OAI.NumberTheory.Langlands.ArrayLensFocus
public import OAI.NumberTheory.Langlands.ArrayWalsh
public import OAI.NumberTheory.Langlands.BiproductWidth
import OAI.NumberTheory.Langlands.WidthSignCore
import OAI.NumberTheory.Langlands.Score.WidthBounds

/-!
# Width for array manipulations
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Score bipro

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
  {I J K : Type*} [Finite I] [Finite J] [Finite K]

namespace ArrayLens

theorem flag_charge (p : ArrayLens I J) (x : I → ℝ) :
    p.flag (charge (fun _ => E) x) = charge (fun _ => E) (x ∘ p.get) := by
  apply ext_array
  intro t y
  simp
  constructor
  · intro h j hj
    simpa using h j (p.get j) hj
  · intro h j i hi
    exact h _ (by simpa)

theorem npair_flag [Nonempty J] (p : ArrayLens I J) (F G : Score (Sb (copies I E))) :
    (p.flag F).npair (p.flag G) = F.npair G :=
  (Sb.tileHom E p.cut).npair_mapScore (by simp) ..

theorem width_flag [Nonempty J] (p : ArrayLens I J) (F : Score (Sb (copies I E)))
    (x : I → ℝ) :
    (p.flag F).width (x ∘ p.get) = F.width x := by
  rw [width, ← flag_charge, npair_flag, show -(x ∘ p.get) = (-x) ∘ p.get from rfl,
    ← flag_charge, npair_flag]
  rfl

theorem group_charge (e : J ≃ I × K) (x : I → ℝ) :
    (charge (fun _ => E) (x ∘ (splitLeft e).get)).group e =
      charge (fun _ => copies K E) x := by
  apply ext_array₂
  intro t y
  simp
  constructor
  · intro h i hi k; simpa [hi] using h (e.symm (i, k))
  · intro h i hi; exact h _ hi _

set_option backward.isDefEq.respectTransparency.types false in
theorem width_group (F : Score (Sb (copies J E))) (e : J ≃ I × K) (x : I → ℝ) :
    (F.group e).width x = F.width (x ∘ (splitLeft e).get) := by
  rw [width, width, ← group_charge e x, ← group_charge e (-x)]
  simp [Score.group]
  rfl

theorem width_focus (p : ArrayLens I J) (F : Score (Sb (copies J E))) (x : I → ℝ) :
    (p.focus F).width x = F.width (x ∘ p.get) :=
  width_group F p.cutLeft x

theorem width_other [Nonempty J] {F : Score (Sb (copies J E))} (hf : F.L2) (x : I → ℝ) :
    ((right I J).flag F).width (x ∘ (left I J).get) = 0 := by
  rw [flag_right, show (left I J) = splitLeft (Equiv.refl _) from rfl,
    ← width_group, replicate, group_tile]
  exact direct_width (G := fun _ => F) (fun _ => hf) x

theorem Apart.width_eq_zero [Nonempty J] [Nonempty K]
    {p : ArrayLens I K} {q : ArrayLens J K} (h : p.Apart q)
    {F : Score (Sb (copies J E))} (hf : F.L2) (x : I → ℝ) :
    (q.flag F).width (x ∘ p.get) = 0 := by
  have i := width_flag h.pair ((right I J).flag F) (x ∘ (left I J).get)
  rwa [← flag_trans, h.right_pair, width_other hf] at i

end ArrayLens

variable [QLinear C] {F : Score (Sb (copies I E))}

theorem MatIso.IsSign.width {g : MatIso I I} (h : g.IsSign) (hf : F.L1) :
    ∃ x : I → ℝ, (∀ i, |x i| ≤ 1) ∧ F.moved1 g = F.width x := by
  classical
  let := Fintype.ofFinite I
  let s : Set I := {i | g.mat i i = 1}
  refine ⟨_, ?_, nd1_eq_width s (g.iso E) hf ?_⟩
  · intro i; split <;> simp
  intro i y
  rw [iso_hom, scalar_apply, proj_tuple, Finset.sum_eq_single i]
  · rcases h.1 i with a|a <;> simp [s, a]
    norm_num
  · intro j _ hj; rw [h.2 _ _ (Ne.symm hj), zero_smul]
  · simp

theorem Walsh.switch_width {n : ℕ} (h : Nat.card I = 2^n) (hf : F.L1) :
    ∃ x : I → ℝ, (∀ i, |x i| ≤ 1) ∧
      F.switch1 ≤ 3 * F.width x + 8 * F.moved1 (Walsh.wave h) := by
  obtain ⟨g, hg, hi⟩ := Walsh.switch1_le h hf
  obtain ⟨x, hx, he⟩ := hg.width hf
  exact ⟨x, hx, he ▸ hi⟩

end OAI.NumberTheory.Langlands
