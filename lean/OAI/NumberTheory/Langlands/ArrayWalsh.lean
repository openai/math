module

public import OAI.NumberTheory.Langlands.Score.ArrayMotion
public import OAI.NumberTheory.Langlands.AbelWalsh
import OAI.NumberTheory.Langlands.Score.NormalizedD1

/-!
# Swap by three binary additions

Bounds the switch (in either norm) by the max motion of a
character-sign and the motion of a Walsh matrix. The switch₁
estimate is used for tails; character-sign motion there is a width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MatIso

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
  {I J : Type*} [Finite I] [Finite J]

namespace Score

variable (F : Score (Sb (copies I E)))

def switch1 : ℝ := (F.replicate I).nd1 (F.tile (Equiv.prodComm I I))

theorem switch1_nonneg : 0 ≤ F.switch1 := nd1_nonneg ..

theorem InRange.switch_sq {F : Score (Sb (copies I E))} {a b : ℝ} (h : F.InRange a b) :
    F.switch ^ 2 ≤ (b-a) * F.switch1 :=
  (h.replicate I).nd2_sq_le (h.tile _)

theorem L1.replicate {F : Score (Sb (copies I E))} (h : F.L1) (J : Type*) [Finite J] :
    (F.replicate J).L1 :=
  h.mapScore (Sb.tileHom E (Equiv.refl (J × I)))

variable [QLinear C]

def moved1 (g : MatIso I I) : ℝ := F.nd1 (g.act F)

theorem L1.act {F : Score (Sb (copies I E))} (h : F.L1) (g : MatIso I J) :
    (g.act F).L1 :=
  h.mapScore (g.iso E).rankHom

set_option backward.isDefEq.respectTransparency.types false in
theorem nd1_act (G : Score (Sb (copies I E))) (g : MatIso I J) :
    (g.act F).nd1 (g.act G) = F.nd1 G := by simp [act]

theorem switch1_act (g : MatIso I J) : (g.act F).switch1 = F.switch1 := by
  let e := Equiv.prodComm I I
  let d := Equiv.prodComm J J
  have h : (g.kronecker g).pull e d = g.kronecker g := by
    ext; simp [e, d, mul_comm]
  rw [switch1, switch1, ← kronecker_act_replicate g g F,
    ← kronecker_act_tile g g F e d, h, nd1_act]

theorem moved1_nonneg (g : MatIso I I) : 0 ≤ F.moved1 g := nd1_nonneg ..

theorem moved1_inv (g : MatIso I I) : F.moved1 g⁻¹ = F.moved1 g := by
  rw [inv_def, moved1, ← nd1_act _ _ g, act_symm_act, nd1_comm]; rfl

theorem moved1_replicate [Nonempty J] (g : MatIso J J) (h : MatIso I I) :
    (F.replicate J).moved1 (g.kronecker h) = F.moved1 h := by
  rw [moved1, kronecker_act_replicate]
  exact (Sb.tileHom E (Equiv.refl (J × I))).nd1_mapScore (by simp) ..

theorem moved1_pull (e : I ≃ J) (g : MatIso J J) :
    F.moved1 (g.pull e e) = ((ofEquiv e).act F).moved1 g := by
  rw [pull_eq, moved1, trans_act, trans_act, ofEquiv_symm,
    ← nd1_act _ _ (ofEquiv e), act_symm_act]
  rfl

variable {F}

theorem moved1_le_moved2 (hf : F.L2) (g : MatIso I I) : F.moved1 g ≤ F.moved2 g :=
  nd1_le_nd2 hf (hf.act _)

theorem moved1_mul (hf : F.L1) (g h : MatIso I I) :
    F.moved1 (g*h) ≤ F.moved1 g + F.moved1 h := by
  have i := nd1_triangle hf (hf.act g) ((hf.act h).act g)
  rw [nd1_act, ← mul_act] at i
  exact i

set_option backward.isDefEq.respectTransparency.types false in
omit [QLinear C] in
theorem nd1_direct_avg {A : Type*} [Fintype A] {F G : A → Score (Sb E)}
    (hf : ∀ i, (F i).L1) (hg : ∀ i, (G i).L1) :
    (direct F).nd1 (direct G) = (∑ i, (F i).nd1 (G i)) / Nat.card A := by
  simp only [nd1, d1_direct hf hg, Sb.rk_top, ← Finset.sum_div]
  rw [copies.len_eq, div_mul_eq_div_div_swap]

theorem moved1_blocks {A : Type*} [Fintype A] (hf : F.L1) (g : A → MatIso I I) :
    (F.replicate A).moved1 (MatIso.blocksProd g) =
      (∑ i, F.moved1 (g i)) / Nat.card A := by
  let e := Equiv.refl (A × I)
  have he : (blocksProd g).pull e e = blocksProd g := MatIso.ext rfl
  rw [← he, show F.replicate A = packProd (fun _ => F) e from (packProd_const ..).symm,
    moved1, blocksProd_act_packProd, packProd, packProd, RankHom.nd1_mapScore _ (by simp)]
  exact nd1_direct_avg (fun _ => hf) (fun _ => hf.act _)

end Score

namespace Walsh

variable (ι : Type*) [Finite ι]

theorem shear_swap :
    ofEquiv (Equiv.prodComm ..) =
      ofEquiv (shear ι) * ofEquiv (opposite ι) * ofEquiv (shear ι) := by
  rw [mul_def, mul_def, ← ofEquiv_trans, ← ofEquiv_trans]
  congr 1
  ext ⟨x,y⟩ i <;> simp [opposite, shear, xor]
  cases x i <;> cases y i <;> rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem shear_blocks :
    ofEquiv (shear ι) = blocksProd (fun u => ofEquiv (shift u)) := by
  classical
  ext ⟨x,y⟩ ⟨a,b⟩
  by_cases h : x = a <;>
    simp [mat_ofEquiv_apply, mat_blocksProd_apply, shear, h]

private theorem conjugate_bound {G : Type*} [Group G] (p : G → ℝ)
    (hm : ∀ x y, p (x*y) ≤ p x + p y) (hi : ∀ x, p x⁻¹ = p x)
    {w x y} (e : w*x = y*w) :
    p y ≤ p x + 2 * p w ∧ p x ≤ p y + 2 * p w := by
  have h := hm (y*w) w⁻¹
  have i := hm w⁻¹ (w*x)
  rw [mul_inv_cancel_right, ← e, hi] at h
  rw [inv_mul_cancel_left, e, hi] at i
  constructor <;> linarith [hm w x, hm y w]

private theorem bound (p : MatIso (ι → Bool) (ι → Bool) → ℝ)
    (q : MatIso ((ι → Bool) × (ι → Bool)) ((ι → Bool) × (ι → Bool)) → ℝ)
    (pm : ∀ x y, p (x*y) ≤ p x + p y) (pi : ∀ x, p x⁻¹ = p x)
    (qm : ∀ x y, q (x*y) ≤ q x + q y) (qi : ∀ x, q x⁻¹ = q x)
    (rep : ∀ x, q (x.kronecker x) = p x)
    (block : ∀ g, ∃ u, q (blocksProd g) ≤ p (g u)) :
    ∃ u, q (ofEquiv (Equiv.prodComm ..)) ≤
      3 * p (walshSign u) + 8 * p (walsh ι) := by
  let w := walsh ι
  let s := ofEquiv (shear ι)
  let a := ofEquiv (opposite ι)
  have i := (conjugate_bound q qm qi
    (show w.kronecker w * s = a * w.kronecker w from shear_walsh ι)).1
  rw [rep] at i
  obtain ⟨u, hu⟩ := block (fun u => ofEquiv (shift u))
  rw [← shear_blocks] at hu
  refine ⟨u, ?_⟩
  rw [shear_swap]
  linarith [(conjugate_bound p pm pi (walsh_mul_shift u)).2, qm s a, qm (s*a) s]

private lemma avg_pick {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    ∃ x, (∑ y, f y) / Nat.card X ≤ f x := by
  obtain ⟨x, -, h⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨x, (div_le_iff₀' (by exact_mod_cast Nat.card_pos)).mpr ?_⟩
  simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum h

open Score

variable [QLinear C] {ι} {F : Score (Sb (copies (ι → Bool) E))}

theorem bound1 (hf : F.L1) :
    ∃ u, F.switch1 ≤ 3 * F.moved1 (walshSign u) + 8 * F.moved1 (walsh ι) := by
  let := Fintype.ofFinite (ι → Bool)
  simp only [switch1, tile_eq, Equiv.prodComm_symm, ← ofEquiv_act]
  exact bound _ _ _ (moved1_mul hf) (moved1_inv F)
    (moved1_mul (hf.replicate _)) (moved1_inv _) (fun _ => moved1_replicate ..)
    (by intro g; simp_rw [moved1_blocks hf]; exact avg_pick _)

theorem bound2 (hf : F.L2) :
    ∃ u, F.switch ≤ 3 * F.moved2 (walshSign u) + 8 * F.moved2 (walsh ι) := by
  let := Fintype.ofFinite (ι → Bool)
  simp only [switch, tile_eq, Equiv.prodComm_symm, ← ofEquiv_act]
  apply bound _ _ _ (moved2_mul hf) (moved2_symm F)
    (moved2_mul (hf.replicate _)) (moved2_symm _) (fun _ => moved2_replicate ..)
  intro g
  obtain ⟨u, hu⟩ := avg_pick (fun u => F.moved2 (g u)^2)
  refine ⟨u, le_of_sq_le_sq ?_ (moved2_nonneg ..)⟩
  rw [moved2_blocks hf]
  exact hu

end Walsh

namespace MatIso

def IsSign (g : MatIso I I) : Prop :=
  (∀ i, g.mat i i = 1 ∨ g.mat i i = -1) ∧ (∀ i j, i ≠ j → g.mat i j = 0)

end MatIso

namespace Walsh

variable {n : ℕ} (h : Nat.card I = 2^n)

set_option backward.isDefEq.respectTransparency.types false in
def encode (h : Nat.card I = 2^n) : I ≃ (Fin n → Bool) := by
  letI := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card] at h
  exact Fintype.equivOfCardEq (by simp [h])

def wave : MatIso I I := (walsh (Fin n)).pull (encode h) (encode h)

def phase (u : Fin n → Bool) : MatIso I I :=
  (walshSign u).pull (encode h) (encode h)

theorem sign_phase (u) : (phase h u).IsSign := by
  constructor
  · intro i
    simp [phase, mat_walshSign]
    apply sq_eq_one_iff.mp
    rw [sq, chi_self]
  intro i j hij
  simp [phase, mat_walshSign, hij]

open scoped Classical in
def tests : Finset (MatIso I I) := insert (wave h) (Finset.univ.image (phase h))

set_option backward.isDefEq.respectTransparency.types false in
theorem card_tests : (tests h).card ≤ 2^n + 1 := by
  classical
  unfold tests
  refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_image_le.trans ?_) _)
  simp

open Score

variable [QLinear C] {F : Score (Sb (copies I E))}

theorem switch1_le (hf : F.L1) :
    ∃ g : MatIso I I, g.IsSign ∧
      F.switch1 ≤ 3 * F.moved1 g + 8 * F.moved1 (wave h) := by
  obtain ⟨u, hu⟩ := bound1 (hf.act (ofEquiv (encode h)))
  refine ⟨phase h u, sign_phase h _, ?_⟩
  rw [phase, wave, moved1_pull, moved1_pull]
  rwa [switch1_act] at hu

theorem switch_test (hf : F.L2) :
    ∃ g ∈ tests h, F.switch ≤ 11 * F.moved2 g := by
  classical
  obtain ⟨u, hu⟩ := bound2 (hf.act (ofEquiv (encode h)))
  have i : F.switch ≤ 3 * F.moved2 (phase h u) + 8 * F.moved2 (wave h) := by
    rw [phase, wave, moved2_pull, moved2_pull]
    rwa [switch_act, ofEquiv_act] at hu
  rcases le_total (F.moved2 (wave h)) (F.moved2 (phase h u)) with j|j
  · refine ⟨phase h u, ?_, by linarith⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact ⟨wave h, Finset.mem_insert_self .., by linarith⟩

end OAI.NumberTheory.Langlands.Walsh
