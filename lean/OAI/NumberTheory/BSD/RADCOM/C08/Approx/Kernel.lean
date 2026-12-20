module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.CutFacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

namespace Kernel

/-- Deterministic cap propagation for a Bernoulli recursion on two disjoint
sets of row constraints. -/
theorem propagate {t : ℕ} (m : Finset (Fin t) → Finset (Fin t) → ℝ)
    {c b u κ : ℝ} (ht : 0 < (t : ℝ))
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : b = (t : ℝ)*c) (hu : 0 ≤ u)
    (hκ : 0 < κ) (large : 1 ≤ κ^2*t)
    (base : ∀ s, m ∅ s ≤ max (b-s.card) 0 * u)
    (step : ∀ k i, i ∉ k → ∀ s, Disjoint (insert i k) s →
      m (insert i k) s ≤ (1-c)*m k s + c*m k (insert i s)) :
    m Finset.univ ∅ ≤ κ * (t*u) := by
  let z := κ*t
  have hz : 0 < z := mul_pos hκ ht
  have spin (k s) (hd : Disjoint k s) :
      2*z*m k s ≤ ((b-s.card-k.card*c)^2 + k.card*c*(1-c) + z^2)*u := by
    induction k using Finset.induction_on generalizing s with
    | empty =>
      refine (mul_le_mul_of_nonneg_left (base s) (by positivity)).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hu
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, add_zero]
      rcases max_choice (b-s.card) 0 with h|h
      · rw [h]
        linarith only [sq_nonneg (b-s.card-z)]
      · rw [h, mul_zero]
        positivity
    | @insert i k hi ih =>
      refine (mul_le_mul_of_nonneg_left (step k i hi s hd) (by positivity)).trans ?_
      obtain ⟨hn, hd⟩ := Finset.disjoint_insert_left.mp hd
      have e := add_le_add
        (mul_le_mul_of_nonneg_left (ih s hd) (sub_nonneg.mpr hc'))
        (mul_le_mul_of_nonneg_left (ih _ (Finset.disjoint_insert_right.mpr ⟨hi, hd⟩)) hc)
      convert e using 1
      · ring
      · rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hn]
        push_cast
        ring
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2*z)
  refine (spin Finset.univ ∅ (by simp)).trans ?_
  rw [← mul_assoc κ, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hu
  simp only [hb, Finset.card_empty, Nat.cast_zero, sub_zero, Finset.card_univ,
    Fintype.card_fin, sub_self]
  have hc'' : c*(1-c) ≤ 1 := by linarith only [sq_nonneg (c-1/2)]
  dsimp [z]
  linarith only [mul_le_mul_of_nonneg_right large ht.le, mul_le_mul_of_nonneg_left hc'' ht.le]

variable {R : Type*} [Ring R] [Lab R] {t b h : ℕ}

/-- Cost of the remaining exact checks filling MDS cells. -/
theorem mds_bound (C : Code R t b h) (hb : b ≤ t)
    (s : Finset (Fin t)) (U W : Cut R)
    (hu : U ≤ im C.code)
    (hs : ∀ i ∈ s, U ≤ ker (C.cell i))
    (hw : U ≤ W)
    (hw' : W.Local {h}ᶜ) :
    mass U ≤ max ((b : ℝ)-s.card) 0 * ((t : ℝ)⁻¹ * mass W) := by
  obtain ⟨v, hv, hv'⟩ : ∃ v : Finset (Fin t), s ⊆ v ∧ v.card = max b s.card := by
    apply Finset.exists_superset_card_eq (le_max_right ..)
    exact max_le (by simpa) (Finset.card_le_univ _)
  have he : U ⊓ (v \ s).inf (fun i => ker (C.cell i)) = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    apply Cut.mem_bot.mpr
    refine C.mds v (by rw [hv']; exact le_max_left ..) x
      ((mem_im_idem C.code_idem).mp (hu hx.1)) ?_
    intro i hi
    apply mem_ker.mp
    by_cases h : i ∈ s
    · exact hs _ h hx.1
    · exact Cut.mem_inf_finset.mp hx.2 i (Finset.mem_sdiff.mpr ⟨hi, h⟩)
  refine (U.mass_inf_kers (v \ s) C.cell).trans ?_
  have card : ((v \ s).card : ℝ) = max ((b : ℝ)-s.card) 0 := by
    rw [Finset.card_sdiff_of_subset hv, Nat.cast_sub (Finset.card_le_card hv), hv',
      Nat.cast_max, ← max_sub_sub_right, sub_self]
  rw [he, mass_bot, zero_add, ← card]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  refine (out.mono _ hw).trans ?_
  rw [out.local_mul hw' (C.loc i) disjoint_compl_right, C.mass, Fintype.card_fin]

theorem bound (C : Code R t b h) (W : Cut R)
    (u : R) (probe : Fin t → R)
    (hrow : ∀ i, As (C.cell i) u (probe i))
    (away : Fin t → Set ℕ)
    (hc : ∀ i, h ∈ away i)
    (hpair : ∀ i j, i ≠ j → On (away i) (probe j))
    (hw : ∀ i, W.Local (away i))
    (hw' : W.Local {h}ᶜ)
    (rate : ∀ i (Z : Cut R), Z.Local (away i) →
      (b / (t : ℝ)) * mass Z ≤ out (probe i) Z)
    {κ : ℝ} (ht : 0 < t) (hb : b ≤ t)
    (hκ : 0 < κ) (large : 1 ≤ κ^2*t) :
    mass (W ⊓ im C.code ⊓ ker u) ≤ κ * mass W := by
  let edge i := probe i * C.cell i
  let Z := W ⊓ im C.code
  let cut (k s : Finset (Fin t)) :=
    Z ⊓ k.inf (fun i => ker (edge i)) ⊓ s.inf (fun i => ker (C.cell i))
  have he : Z ⊓ ker u ≤ cut Finset.univ ∅ := by
    simp only [cut, Finset.inf_empty, inf_top_eq]
    refine le_inf inf_le_left (inf_le_right.trans (Finset.le_inf ?_))
    intro i _ x hx
    unfold edge
    rw [mem_ker, ← (hrow i).comm.eq, ← (hrow i).eq,
      mul_assoc, mem_ker.mp hx, mul_zero]
  refine (mass_mono he).trans ?_
  have hp : 0 < (t : ℝ) := by exact_mod_cast ht
  have bdy (s : Finset (Fin t)) :
      mass (cut ∅ s) ≤ max ((b : ℝ)-s.card) 0 * ((t : ℝ)⁻¹ * mass W) :=
    mds_bound C hb s (cut ∅ s) W
      (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (fun _ hi => inf_le_right.trans (Finset.inf_le hi))
      (inf_le_left.trans (inf_le_left.trans inf_le_left)) hw'
  refine (propagate (c := b / (t : ℝ)) (fun k s => mass (cut k s)) hp
    (by positivity) ((div_le_one hp).mpr (by exact_mod_cast hb))
    (mul_div_cancel₀ _ hp.ne').symm
    (mul_nonneg (by positivity) (mass_nn W))
    hκ large bdy ?_).trans (by rw [mul_inv_cancel_left₀ hp.ne'])
  intro k i hi s _
  have ht' := Set.singleton_subset_iff.mpr (hc i)
  have ne : (away i).Nonempty := ⟨_, hc i⟩
  have cell j := (C.loc j).mono ht'
  have hz : Z.Local (away i) :=
    (hw i).inf (C.code_loc.mono ht').im ne
  have hl : (cut k s).Local (away i) :=
    (hz.inf (Cut.local_inf_finset ne (fun j hj =>
      ((hpair i j (by rintro rfl; contradiction)).mul (cell j)).ker ne)) ne).inf
        (Cut.local_inf_finset ne (fun j _ => (cell j).ker ne)) ne
  have key : (b / (t : ℝ)) * out (C.cell i) (cut k s) ≤ out (edge i) (cut k s) := by
    unfold edge
    rw [out.mul]
    exact rate i _ (hl.map (cell i))
  have h1 : cut (insert i k) s = cut k s ⊓ ker (edge i) := by
    simp only [cut, Finset.inf_insert]; ac_rfl
  have h2 : cut k (insert i s) = cut k s ⊓ ker (C.cell i) := by
    simp only [cut, Finset.inf_insert]; ac_rfl
  rw [h1, h2, eq_sub_of_add_eq (out.nullity _ _), eq_sub_of_add_eq (out.nullity _ _)]
  linarith only [key]

end Kernel
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
